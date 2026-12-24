import Glaze.Game.Proof.Honest.Tools
import Glaze.Game.Proof.Honest.Shares
/-! # The honest run: the steps of one party, for any way to answer its calls -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {Z : Type}

abbrev State (Γ : Setting) := Public × Ledger Γ × Vault Γ
abbrev Table (Γ : Setting) := (y : Bytes ⊕ Ora Γ) → Hashes Γ y
abbrev Host (Γ : Setting) (Z : Type) := (y : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Z → PMF (Two (Hashes Γ) Ask.Ans y × Z)
abbrev Listed := Entry × Measure (Vec 257)
abbrev Drawn := (ℤ × Measure (Vec 257)) × Pair
def Table.H (g : Table Γ) (x : Bytes) : Out := g (.inl x)
def Table.G (g : Table Γ) (z : Ora Γ) : z.Ans := g (.inr z)
/-- One step of party `i`, where `A` answers its calls. -/
def step (A : Host Γ Z) (i : Party Γ.ρ) (x : Command (types Γ) ⊕ In Γ) (s : State Γ) (z : Z) : PMF (Said Γ × State Γ × Z) :=
  (lawWith (under A (operate s.1 i)) (control s.1 i 0 x s.2.1) (s.2.2, z)).map fun r => (r.1.1, (s.1, r.1.2, r.2.1), r.2.2)
theorem step_eq (A : Host Γ Z) (i x s z) : (lawWith A ((scheme Γ).step i 0 x () s) z).map (fun r => (r.1.1.1, r.1.2, r.2)) = step A i x s z := by
  simp only [lawWith_map, lawWith_serve', PMF.map_comp]; rfl

/-- What is fixed when the blocks begin: key, deal, pair keys, tag, entries, twists and shares of the coins. -/
structure Plan (Γ : Setting) where
  (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (t : Dig)
  (e : Party Γ.ρ → ℕ → Listed) (ω : ℕ → Party Γ.ρ → Twist Γ.R) (u : ℕ → Party Γ.ρ → Score)
variable (g : Table Γ) (J : Job Γ) (P : Plan Γ)
/-- The secrets that no step of a block changes. -/
structure Holds (i : Party Γ.ρ) (s : State Γ) : Prop where
  pub : s.1 = P.k
  approved : s.2.1.approved 0 = some J.M
  key : s.2.2.key = P.d.heldBy i
  pair : s.2.2.pair = fun l => P.K (min i l) (max i l)
  listed : ∀ n < J.B * Γ.ρ.K, s.2.2.listed (J.id, n) = some (P.e i n)
/-- Block `b` is in the stage `a`, and the later blocks are fresh. -/
def At (i : Party Γ.ρ) (b : ℕ) (a : Stage Γ) (s : State Γ) : Prop := Holds J P i s ∧
  ∃ f, s.2.1.pools J.id = some ⟨J.S, J.B, some P.t, f⟩ ∧ f b = a ∧ ∀ b', b < b' → f b' = .fresh
def Drew (b : ℕ) (sd : B32) (y : Block Γ Drawn) (s : State Γ) : Prop :=
  s.2.2.seed (J.id, b) = sd ∧ ∀ n, s.2.2.drawn (J.id, number b n) = some (y n)
def Hashing (A : Host Γ Z) (z : Z) : Prop := ∀ y, A (.inl y) z = .pure (g y, z)
/-- The calls that read a value of the plan. -/
structure Serves (A : Host Γ Z) (i : Party Γ.ρ) (z : Z) : Prop where
  hash : Hashing g A z
  twist : ∀ n < J.B * Γ.ρ.K, ∃ w, A (.inr (.twist J.id n)) z = .pure (some w, z) ∧ w i = P.ω n i
  share : ∀ n < J.B * Γ.ρ.K, A (.inr (.share J.id n)) z = .pure (some (P.u n i), z)
def mu : Bytes := muAt g.H P.k.pk J.M
def content (b : ℕ) (cms : Party Γ.ρ → Dig) (sums : Block Γ (Pad 10)) : Dig :=
  g.G (.content J.id P.t b (mu g J P) (fun j => if j ∈ J.S then some (cms j) else none) sums)
def picks (b : ℕ) (seeds : Party Γ.ρ → B32) (sums : Block Γ (Pad 10)) (n : Fin Γ.ρ.K) : Option Pick :=
  pickAt g.H Γ.rules P.k (mu g J P) (sums n - ∑ j ∈ J.S, g.G (.cellPad J.id j b (seeds j) n))
def nonces (i : Party Γ.ρ) (b : ℕ) : PMF (Block Γ Drawn) :=
  each _ fun n => committed Γ.ρ P.k.1.2 (Γ.Δ.rest P.d J.S i) (P.e i (number b n)) (P.ω (number b n) i)
def scores (i : Party Γ.ρ) (b : ℕ) (c : Block Γ (Option Pick)) (y : Block Γ Drawn) : PMF (Block Γ ℤ) :=
  each _ fun n => (c n).elim (pure 0) fun p => scored Γ.ρ (Γ.Δ.rest P.d J.S i) (P.e i (number b n)).1.κ (y n).1.2 p.c
def sent (i : Party Γ.ρ) (b : ℕ) (c : Block Γ (Option Pick)) (θ : Block Γ ℤ) : Block Γ Score :=
  fun n => (c n).elim 0 fun _ => P.u (number b n) i + θ n
def response (i : Party Γ.ρ) (n : ℕ) (ct : Dig) (c : Chal) (y : Drawn) : Response :=
  modq y.2.1 + timesShare (Γ := Γ) c ((P.d.heldBy i).share J.S i) +
    ∑ l ∈ J.S.erase i, if i < l then g.G (.mask (P.K (min i l) (max i l)) ct n) else -g.G (.mask (P.K (min i l) (max i l)) ct n)

variable {g J P} {A : Host Γ Z} {i : Party Γ.ρ} {b : ℕ} {s : State Γ} {z : Z} {k : Public} {v : Vault Γ} {sd : B32} {y : Block Γ Drawn}
theorem number_lt (hb : b < J.B) (n : Fin Γ.ρ.K) : number b n < J.B * Γ.ρ.K :=
  lt_of_lt_of_le (Nat.add_lt_add_left n.2 _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb)
theorem At.next {a} (h : At J P i b a s) : At J P i (b + 1) .fresh s :=
  let ⟨h, f, e, _, l⟩ := h; ⟨h, f, e, l _ (by omega), fun _ lt => l _ (by omega)⟩
theorem At.staged {f a v} (h : Holds J P i s) (l : ∀ b', b < b' → f b' = .fresh) (key : v.key = s.2.2.key) (pair : v.pair = s.2.2.pair)
    (listed : v.listed = s.2.2.listed) : At J P i b a (s.1, s.2.1.staged J.id ⟨J.S, J.B, some P.t, f⟩ b a, v) :=
  ⟨⟨h.pub, h.approved, key.trans h.key, pair.trans h.pair, listed ▸ h.listed⟩, update f b a, update_self .., update_self ..,
    fun b' lt => (update_of_ne lt.ne' ..).trans (l b' lt)⟩
theorem call_ora (h : Hashing g A z) (x : Ora Γ) : lawWith A (ora x) z = .pure (g.G x, z) := (lawWith_call ..).trans (h _)
theorem call_ask (x : Ask Γ) : lawWith A (ask x) z = A (.inr x) z := lawWith_call ..
theorem op_hash (h : Hashing g A z) (x : Bytes) : lawWith (under A (operate k i)) (op (.hash x)) (v, z) = .pure (g.H x, v, z) := by
  simp only [op, lawWith_call, under, operate, lawWith_map, h _, PMF.pure_map]; rfl
theorem op_ora (h : Hashing g A z) (x : Ora Γ) : lawWith (under A (operate k i)) (op (.ora x)) (v, z) = .pure (g.G x, v, z) := by
  simp only [op, lawWith_call, under, operate, lawWith_map, call_ora h, PMF.pure_map]

theorem op_ask {β : Type} {x : Op Γ} {p : Calls Γ x.Ans} (e : operate k i x v = (·, v) <$> p) :
    lawWith (under A (operate k i)) (op x) (v, z) = (lawWith A p z).map fun r => (r.1, v, r.2) := by
  simp only [op, lawWith_call, under, e, lawWith_map, PMF.map_comp]; rfl

theorem step_commit (h : Serves g J P A i z) (hb : b < J.B) (hs : At J P i b .fresh s) :
    Cpl (fun r y => ∃ sd, r.1 = .commit (g.G (.padCommit J.id i b sd)) (fun n => cells (image P.k.1.2 (y n).2) + g.G (.cellPad J.id i b sd n)) ∧
      At J P i b (.committed (g.G (.padCommit J.id i b sd))) r.2.1 ∧ Drew J b sd y r.2.1 ∧ r.2.2 = z)
      (step A i (.inr (.commit J.id b)) s z) (nonces J P i b) := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  simp only [step, control, e, a, hb, ne_eq, reduceCtorEq, not_false_eq_true, and_self, if_true, op, lawWith_call_seq, under, operate,
    lawWith_sample_seq, PMF.map_bind, PMF.bind_bind]
  refine Cpl.draw_left _ fun sd _ => ?_
  rw [lawWith_seq, call_ora h.hash, PMF.pure_bind, lawWith_seq, lawWith_each_still _ _ (fun n => (committed Γ.ρ P.k.1.2 (Γ.Δ.rest P.d J.S i)
    (P.e i (number b n)) (P.ω (number b n) i)).map fun d => (some d, cells (image P.k.1.2 d.2) + g.G (.cellPad J.id i b sd n))) z fun n => ?_]
  · simp only [← Subgaussian.pi_eq_each, Subgaussian.pi_map, PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def, lawWith_pure,
      PMF.pure_map, PMF.pure_bind, nonces]
    refine (Cpl.self _).bind_left ?_
    rintro y _ ⟨rfl, -⟩
    refine Coupled.pure ⟨sd, rfl, At.staged hs l rfl rfl rfl, ⟨update_self .., fun n => ?_⟩, rfl⟩
    have ex : ∃ m : Fin Γ.ρ.K, (J.id, number b n) = (J.id, number b m) := ⟨n, rfl⟩
    have : ex.choose = n := Fin.ext (Nat.add_left_cancel (congrArg Prod.snd ex.choose_spec)).symm
    simp only [dif_pos ex, this]
  · obtain ⟨w, hw, wi⟩ := h.twist _ (number_lt hb n)
    rw [lawWith_seq, call_ask, hw, PMF.pure_bind]
    simp only [hs.listed _ (number_lt hb n), wi, hs.key, rest_heldBy, hs.pub, PMF.map_comp]
    rw [lawWith_sample_seq]
    exact congrArg _ (funext fun d => by rw [lawWith_seq, call_ora h.hash, PMF.pure_bind]; rfl)
theorem step_reveal {cms sums} (h : Hashing g A z) (hs : At J P i b (.committed (cms i)) s) (hd : Drew J b sd y s) :
    ∃ s', step A i (.inr (.reveal J.id b cms sums)) s z = .pure (.seed sd, s', z) ∧
      At J P i b (.bound ⟨J.M, cms, sums⟩ (content g J P b cms sums)) s' ∧ Drew J b sd y s' := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  refine ⟨_, ?_, At.staged hs l rfl rfl rfl, hd⟩
  simp only [step, control, e, a, hs.approved, if_true, hs.pub]
  rw [lawWith_seq, (reads_still _ _).digest (op_hash h), PMF.pure_bind, lawWith_seq, op_ora h, PMF.pure_bind]
  simp only [op, lawWith_call_seq, under, operate, lawWith_pure, PMF.pure_map, PMF.pure_bind, hd.1, content, mu]
  rfl
theorem read_steer (h : Hashing g A z) (m : Bytes) (x : Pad 10) :
    lawWith (under A (operate k i)) (steer k m x) (v, z) = .pure ((pickAt g.H Γ.rules k m x).map (·.c), v, z) := by
  have r := reads_still (under A (operate k i)) (v, z)
  have := r.map (Option.map (·.c)) (r.steered (op_hash h) Γ.rules k m x)
  simp only [steered, map_bind, map_pure, Option.map_map] at this
  exact this
theorem read_oras {β : Type} [Zero β] (h : Hashing g A z) (S : Finset (Party Γ.ρ)) (f : Party Γ.ρ → Code Γ β) (w : Party Γ.ρ → β)
    (e : ∀ j, lawWith (under A (operate k i)) (f j) (v, z) = .pure (w j, v, z)) :
    lawWith (under A (operate k i)) (forMembers S 0 f) (v, z) = .pure (fun j => if j ∈ S then w j else 0, v, z) :=
  (reads_still _ _).members fun j _ => e j
theorem step_score {cms sums seeds ct} (h : Serves g J P A i z) (hb : b < J.B) (hs : At J P i b (.bound ⟨J.M, cms, sums⟩ ct) s)
    (hd : Drew J b sd y s) (opens : ∀ j ∈ J.S, g.G (.padCommit J.id j b (seeds j)) = cms j) :
    let c := picks g J P b seeds sums
    Cpl (fun r θ => r.1 = .scores (sent P i b c θ) ∧ At J P i b (.scored ct (fun n => (c n).map (·.c)) (sent P i b c θ)) r.2.1 ∧
      Drew J b sd y r.2.1 ∧ r.2.2 = z) (step A i (.inr (.score J.id b seeds)) s z) (scores J P i b c y) := by
  intro c
  obtain ⟨hs, f, e, a, l⟩ := hs
  simp only [step, control, e, a]
  rw [lawWith_seq, read_oras h.hash _ _ (fun j => g.G (.padCommit J.id j b (seeds j))) fun j => op_ora h.hash _, PMF.pure_bind,
    if_pos fun j hj => (if_pos hj).trans (opens j hj), lawWith_seq, (reads_still _ _).digest (op_hash h.hash), PMF.pure_bind, lawWith_seq]
  erw [lawWith_each_still (β := Option Chal × Score) _ _ (fun n => ((c n).elim (pure 0) fun p =>
      scored Γ.ρ (Γ.Δ.rest P.d J.S i) (P.e i (number b n)).1.κ (y n).1.2 p.c).map fun θ : ℤ =>
        ((c n).map (·.c), (c n).elim 0 fun _ => P.u (number b n) i + θ)) _ fun n => ?_]
  · simp only [← Subgaussian.pi_eq_each, Subgaussian.pi_map, scores]
    erw [PMF.bind_map, PMF.bind_map, PMF.map_bind]
    refine (Cpl.self _).bind_left ?_
    rintro θ _ ⟨rfl, -⟩
    exact Cpl.map_left (Coupled.pure ⟨rfl, At.staged hs l rfl rfl rfl, hd, rfl⟩)
  · erw [lawWith_seq, read_oras h.hash _ _ (fun j => g.G (.cellPad J.id j b (seeds j) n)) fun j => op_ora h.hash _, PMF.pure_bind,
      lawWith_seq, read_steer h.hash, PMF.pure_bind]
    dsimp only
    rw [sum_congr rfl fun j hj => if_pos hj, hs.pub]
    change lawWith _ ((fun x : Score => ((c n).map (·.c), x)) <$> ((c n).map (·.c)).elim _ _) _ = _
    cases c n with
    | none =>
      change PMF.pure _ = PMF.map _ (PMF.map _ (PMF.pure _))
      rw [PMF.pure_map, PMF.pure_map]; rfl
    | some p =>
      change lawWith _ ((fun x : Score => (some p.c, x)) <$> call (R := Op.Ans) (.score J.id J.S (number b n) p.c)) _ = _
      erw [lawWith_map, lawWith_call]
      simp only [under, operate]
      rw [lawWith_seq, call_ask, h.share _ (number_lt hb n), PMF.pure_bind]
      simp only [hs.listed _ (number_lt hb n), hd.2 n, lawWith_map, lawWith_sample, PMF.map_comp, hs.key, rest_heldBy]
      rfl
theorem step_prove {ct c o n os p z'} {ok : Bool} (hs : At J P i b (.scored ct c o) s) (hd : Drew J b sd y s) (hc : c n = some p)
    (own : os i = o n) (win : Γ.ρ.InWindow (∑ j ∈ J.S, os j))
    (h : A (.inr (.prove J.id (number b n) ct p (o n) (y n).1.1)) z = .pure (ok, z')) :
    ∃ s', step A i (.inr (.prove J.id b n os)) s z = .pure (if ok then .proved ct n (o n) else .refused, s', z') ∧
      At J P i b (if ok then .proved ct n p os else .used) s' ∧ Drew J b sd y s' := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  refine ⟨_, ?_, At.staged hs l rfl rfl rfl, hd⟩
  simp only [step, control, e, a, hc, own, win, and_self, if_true]
  rw [lawWith_seq, op_ask (β := Unit) rfl, call_ask, hd.2, Option.elim_some, h, PMF.pure_map, PMF.pure_bind]
  cases ok <;> exact PMF.pure_map ..
theorem step_prove' {ct c o n os p} (hs : At J P i b (.scored ct c o) s) (hd : Drew J b sd y s) (hc : c n = some p)
    (own : os i = o n) (win : Γ.ρ.InWindow (∑ j ∈ J.S, os j)) : ∀ r ∈ (step A i (.inr (.prove J.id b n os)) s z).support,
    ∃ ok : Bool, (ok, r.2.2) ∈ (A (.inr (.prove J.id (number b n) ct p (o n) (y n).1.1)) z).support ∧
      r.1 = (if ok then .proved ct n (o n) else .refused) ∧ At J P i b (if ok then .proved ct n p os else .used) r.2.1 ∧ Drew J b sd y r.2.1 := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  simp only [step, control, e, a, hc, own, win, and_self, if_true]
  rw [lawWith_seq, op_ask (β := Unit) rfl, call_ask, hd.2, Option.elim_some, PMF.bind_map, PMF.map_bind]
  intro r hr
  obtain ⟨⟨ok, z'⟩, h, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  cases ok <;> obtain ⟨_, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> cases (PMF.mem_support_pure_iff ..).1 m <;>
    exact ⟨_, h, rfl, At.staged hs l rfl rfl rfl, hd⟩
theorem step_answer {ct c n os} (h : Hashing g A z) (hs : At J P i b (.proved ct n c os) s) (hd : Drew J b sd y s)
    (checks : ∀ j ∈ J.S.erase i, A (.inr (.check J.id (number b n, j, ct, c, os j))) z = .pure (true, z)) :
    ∃ s', step A i (.inr (.answer J.id b)) s z = .pure (.response (response g J P i (number b n) ct c (y n)), s', z) ∧
      At J P i b .used s' := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  refine ⟨_, ?_, At.staged hs l rfl rfl rfl⟩
  simp only [step, control, e, a]
  rw [lawWith_seq, (reads_still (under A (operate s.1 i)) (s.2.2, z)).members (S := J.S.erase i) (v := fun _ => true)
    (f := fun j => op (.check J.id (number b n, j, ct, c, os j))) fun j hj => by
      rw [op_ask (β := Unit) rfl, call_ask, checks j hj, PMF.pure_map], PMF.pure_bind, if_pos (by simp)]
  simp only [op, lawWith_call_seq, under, operate, masks, bind_assoc, pure_bind]
  rw [lawWith_seq, (reads_still A z).members (S := J.S.erase i) (f := fun l => ora (.mask (s.2.2.pair l) ct (number b n)))
    (v := fun l => g.G (.mask (s.2.2.pair l) ct (number b n))) fun l _ => call_ora h _]
  simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map, hd.2 n, Option.elim_some, hs.key, hs.pair, response]
  congr 4
  exact sum_congr rfl fun l hl => by rw [if_pos hl, hs.pair]

/-! ## Approval and the pool -/
theorem step_sign {r : Threshold.Request (types Γ)} (h : r.share = holding s.1) : step A i (.inl (.sign r)) s z =
    .pure (.done, (s.1, { s.2.1 with approved := update s.2.1.approved 0 (some r.msg) }, s.2.2), z) := by
  simp only [step, control, h, if_true, lawWith_pure, PMF.pure_map]
/-- The draws of a pool, by the number of the attempt. -/
def numbered {n : ℕ} {β : Type} (d : Fin n → β) (m : ℕ) : Option β := if h : m < n then some (d ⟨m, h⟩) else none
theorem step_join {id S B} (new : s.2.1.pools id = none) (hi : i ∈ S) (ls : Γ.Δ.listed S) : step A i (.inr (.join id S B)) s z =
    (A (.inr (.join id S B)) z).bind fun r => if r.1 = true then
      (each (B * Γ.ρ.K) fun _ => listed (Γ.Δ.shape (Γ.Δ.rest s.2.2.key S i))).bind fun d => if ∀ n, (d n).1.Fits then
        (A (.inr (.enter id fun n => (numbered d n).map (·.1))) r.2).map fun r' => (.done, (s.1,
          { s.2.1 with pools := update s.2.1.pools id (some { set := S, blocks := B }) },
          { s.2.2 with listed := fun x => if x.1 = id then numbered d x.2 else s.2.2.listed x }), r'.2)
      else .pure (.refused, s, r.2) else .pure (.refused, s, r.2) := by
  simp only [step, control, new, hi, ls, and_self, if_true, op, lawWith_call_seq, under, operate]
  rw [lawWith_seq, call_ask]
  simp only [PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun r => ?_)
  split_ifs with ok
  · simp only [lawWith_sample_seq, PMF.map_bind, PMF.bind_bind]
    refine congrArg _ (funext fun d => ?_)
    have : (∀ n, ∀ e ∈ numbered d n, e.1.Fits) ↔ ∀ n, (d n).1.Fits :=
      ⟨fun h n => h n _ (by simp [numbered]), fun h n e m => by
        unfold numbered at m; split_ifs at m <;> cases m; exact h _⟩
    change PMF.bind (PMF.map _ (lawWith A (if ∀ n, ∀ e ∈ numbered d n, e.1.Fits then _ else _) _)) _ = _
    rw [this]
    split_ifs
    · rw [lawWith_seq, call_ask]
      simp only [lawWith_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_map, PMF.pure_bind, if_true]
      rfl
    · simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind]; exact PMF.pure_map ..
  · simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind]; exact PMF.pure_map ..
theorem step_ready {id p t} (e : s.2.1.pools id = some p) (new : p.tag = none) (h : A (.inr (.tag id)) z = .pure (some t, z)) :
    step A i (.inr (.ready id)) s z =
      .pure (.done, (s.1, { s.2.1 with pools := update s.2.1.pools id (some { p with tag := some t }) }, s.2.2), z) := by
  simp only [step, control, e]
  rw [lawWith_seq, op_ask (β := Unit) rfl, call_ask, h, PMF.pure_map, PMF.pure_bind, lawWith_pure, PMF.pure_map]
  simp [new]

end Glaze.Game.Run
