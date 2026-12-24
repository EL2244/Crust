import Ml87.Glaze.Centred.Game.Proof.Honest.Steps
import Ml87.Glaze.Groups.Proof.Honest.Tools
import Ml87.Glaze.Groups.Proof.Honest.Shares
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Steps` for keys on small groups.
/-! # The honest run of the joined form: the steps of one party, for any way to answer its calls -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest Glaze.Game.Run
open Finset hiding image
variable {Γ : Setting} {Z : Type}

abbrev State (Γ : Setting) := Public × Ledger Γ × Vault Γ
abbrev Table (Γ : Setting) := (y : Bytes ⊕ Ora Γ) → Hashes Γ y
abbrev Host (Γ : Setting) (Z : Type) := (y : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Z → PMF (Two (Hashes Γ) Ask.Ans y × Z)
abbrev Item := Entry × Measure (Vec 257)
instance : Inhabited Item := ⟨⟨0, 0, 0, 0, 0⟩, 0⟩
def Table.H (g : Table Γ) (x : Bytes) : Out := g (.inl x)
def Table.G (g : Table Γ) (z : Ora Γ) : z.Ans := g (.inr z)
/-- One step of party `i`, where `A` answers its calls. -/
def step (A : Host Γ Z) (i : Party Γ.ρ) (x : Command (types Γ) ⊕ In Γ) (s : State Γ) (z : Z) : PMF (Said Γ × State Γ × Z) :=
  (lawWith (under A (operate s.1 i)) (control s.1 i 0 x s.2.1) (s.2.2, z)).map fun r => (r.1.1, (s.1, r.1.2, r.2.1), r.2.2)
theorem step_eq (A : Host Γ Z) (i x s z) : (lawWith A ((scheme Γ).step i 0 x () s) z).map (fun r => (r.1.1.1, r.1.2, r.2)) = step A i x s z := by
  simp only [lawWith_map, lawWith_serve', PMF.map_comp]; rfl

/-- What is fixed when the blocks begin: key, deal, pair keys, tag, entries, the toss of each block, and the shares of coins and links. `test i n` is the distribution of the test of
member `i` on attempt `n`, and `checked` says that the checks at Answer pass. -/
structure Plan (Γ : Setting) where
  (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (t : Dig)
  (e : Party Γ.ρ → ℕ → Item) (ω : ℕ → Party Γ.ρ → Spin Γ.R) (u : ℕ → Party Γ.ρ → Score) (ℓ : ℕ → Party Γ.ρ → Four)
  (test : Party Γ.ρ → ℕ → PMF Bool) (checked : Prop)
variable (g : Table Γ) (J : Job Γ) (P : Plan Γ)
/-- One value for each attempt of a block of the job. -/
abbrev Tries (α : Type) := Fin J.B.K → α
/-- The secrets that no step of a block changes. -/
structure Holds (i : Party Γ.ρ) (s : State Γ) : Prop where
  pub : s.1 = P.k
  approved : s.2.1.approved 0 = some J.M
  key : s.2.2.key = P.d.heldBy i
  pair : s.2.2.pair = fun l => P.K (min i l) (max i l)
  listed : ∀ n < J.B.size, s.2.2.listed (J.id, n) = some (P.e i n)
/-- Block `b` is in the stage `a`, and the later blocks are fresh. -/
def At (i : Party Γ.ρ) (b : ℕ) (a : Stage Γ) (s : State Γ) : Prop := Holds J P i s ∧
  ∃ f, s.2.1.pools J.id = some ⟨J.S, J.B, some P.t, f⟩ ∧ f b = a ∧ ∀ b', b < b' → f b' = .fresh
def Drew (b : ℕ) (sd : B32) (y : Tries J Drawn) (s : State Γ) : Prop :=
  s.2.2.seed (J.id, b) = sd ∧ ∀ n : Fin J.B.K, s.2.2.drawn (J.id, J.B.number b n) = some (y n)
def Hashing (A : Host Γ Z) (z : Z) : Prop := ∀ y, A (.inl y) z = .pure (g y, z)
/-- The calls that read a value of the plan. -/
structure Serves (A : Host Γ Z) (i : Party Γ.ρ) (z : Z) : Prop where
  hash : Hashing g A z
  spin : ∀ b < J.B.blocks, ∃ w, A (.inr (.spin J.id b)) z = .pure (some w, z) ∧ w i = P.ω b i
  share : ∀ n < J.B.size, A (.inr (.share J.id n)) z = .pure (some (P.u n i), z)
  link : ∀ n < J.B.size, ∃ x, A (.inr (.link J.id (n / 4))) z = .pure (some x, z) ∧ x.2 i = P.ℓ (n / 4) i
def mu : Bytes := muAt g.H P.k.pk J.M
/-- The tree over the padded sums, and the digest `e` for the seeds. -/
def tree (b : ℕ) (sums : Block Γ (Pad 11)) : HashTree Dig :=
  grown (fun l r => g.G (.sumTree l r)) J.B.depth (padWith 0 fun n : Fin J.B.K => g.G (.sumLeaf J.id b n (sums n)))
def binding (b : ℕ) (cms : Party Γ.ρ → Dig) (sums : Block Γ (Pad 11)) : Dig := g.G (.bound (g.G (.padsListed (onSet J.S cms))) (tree g J b sums).top)
def content (b : ℕ) (e : Dig) : Dig := g.G (.content J.id P.t b J.S (mu g J P) e)
def picks (b : ℕ) (seeds : Party Γ.ρ → B32) (sums : Block Γ (Pad 11)) (n : Fin J.B.K) : Option Pick :=
  pickAt g.H J.B.rules P.k (mu g J P) (sums n - ∑ j ∈ J.S, g.G (.cellPad J.id j b (seeds j) n))
/-- What a member keeps of a sent seed. -/
def kept (x : Dig) : Option (Dig × Chal) := if Fit (sampleInBall (g.H (List.ofFn x))) then some (x, sampleInBall (g.H (List.ofFn x))) else none
def nonces (i : Party Γ.ρ) (b : ℕ) : PMF (Tries J Drawn) :=
  each _ fun n => committed J.B.line P.k.1.2 (Γ.Δ.rest P.d J.S i) (P.e i (J.B.number b n)) ((P.ω b i).at n)
def scores (i : Party Γ.ρ) (b : ℕ) (c : Tries J (Option (Dig × Chal))) (y : Tries J Drawn) : PMF (Tries J ℤ) :=
  each _ fun n => (c n).elim (pure 0) fun p => scored J.B.line (Γ.Δ.rest P.d J.S i) (P.e i (J.B.number b n)).1.κ (y n).1.2 p.2
def sent (i : Party Γ.ρ) (b : ℕ) (c : Tries J (Option (Dig × Chal))) (θ : Tries J ℤ) : Block Γ Score :=
  padWith 0 fun n => (c n).elim 0 fun _ => P.u (J.B.number b n) i + θ n
/-- The padded cells that a member sends at Commit. -/
def cellsSent (i : Party Γ.ρ) (b : ℕ) (sd : B32) (y : Tries J Drawn) : Block Γ (Pad 11) :=
  padWith 0 fun n : Fin J.B.K => cells (image P.k.1.2 (y n).2) + g.G (.cellPad J.id i b sd n)
def response (i : Party Γ.ρ) (label : Dig) (c : Chal) (y : Drawn) : Response :=
  modp y.2.1 + timesShare (Γ := Γ) c ((P.d.heldBy i).share J.S i) + signed J.S i fun l => g.G (.mask (P.K (min i l) (max i l)) label)

variable {g J P} {A : Host Γ Z} {i : Party Γ.ρ} {b : ℕ} {s : State Γ} {z : Z} {k : Public} {v : Vault Γ} {sd : B32} {y : Tries J Drawn}
theorem kept_pick {R k m x p} (h : pickAt g.H R k m x = some p) : kept g p.seed = some (p.seed, p.c) := by
  rw [kept, ← (fit_of_pick h).2, if_pos (fit_of_pick h).1]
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
theorem op_ask {x : Op Γ} {β : Type} {p : Calls Γ β} {f : β → x.Ans} (e : operate k i x v = (fun a => (f a, v)) <$> p) :
    lawWith (under A (operate k i)) (op x) (v, z) = (lawWith A p z).map fun r => (f r.1, v, r.2) := by
  simp only [op, lawWith_call, under, e, lawWith_map, PMF.map_comp]; rfl

theorem step_commit (h : Serves g J P A i z) (hb : b < J.B.blocks) (hs : At J P i b .fresh s) :
    Cpl (fun r y => ∃ sd, r.1 = .commit (g.G (.padCommit J.id i b sd)) (cellsSent g J P i b sd y) ∧
      At J P i b .committed r.2.1 ∧ Drew J b sd y r.2.1 ∧ r.2.2 = z) (step A i (.inr (.commit J.id b)) s z) (nonces J P i b) := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  obtain ⟨w, hw, wi⟩ := h.spin b hb
  simp only [step, control, e, a, hb, ne_eq, reduceCtorEq, not_false_eq_true, and_self, if_true, op, lawWith_call_seq, under, operate,
    lawWith_sample_seq, PMF.map_bind, PMF.bind_bind]
  refine Cpl.draw_left _ fun sd _ => ?_
  rw [lawWith_seq, call_ora h.hash, PMF.pure_bind, lawWith_seq, call_ask, hw, PMF.pure_bind, lawWith_seq,
    lawWith_each_still _ _ (fun n => (committed J.B.line P.k.1.2 (Γ.Δ.rest P.d J.S i)
    (P.e i (J.B.number b n)) ((P.ω b i).at n)).map fun d => (some d, cells (image P.k.1.2 d.2) + g.G (.cellPad J.id i b sd n))) z fun n => ?_]
  · simp only [← Subgaussian.pi_eq_each, Subgaussian.pi_map, PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def, lawWith_pure,
      PMF.pure_map, PMF.pure_bind, nonces]
    refine (Cpl.self _).bind_left ?_
    rintro y _ ⟨rfl, -⟩
    refine Coupled.pure ⟨sd, rfl, At.staged hs l rfl rfl rfl, ⟨update_self .., fun n => ?_⟩, rfl⟩
    have ex : ∃ m : Fin J.B.K, (J.id, J.B.number b n) = (J.id, J.B.number b m) := ⟨n, rfl⟩
    have : ex.choose = n := Fin.ext (Nat.add_left_cancel (congrArg Prod.snd ex.choose_spec)).symm
    simp only [dif_pos ex, this]
  · simp only [hs.listed _ (number_lt hb n), wi, hs.key, rest_heldBy, hs.pub, PMF.map_comp]
    rw [lawWith_sample_seq]
    exact congrArg _ (funext fun d => by rw [lawWith_seq, call_ora h.hash, PMF.pure_bind]; rfl)
theorem step_reveal {e} (h : Hashing g A z) (hs : At J P i b .committed s) (hd : Drew J b sd y s) :
    ∃ s', step A i (.inr (.reveal J.id b e)) s z = .pure (.seed sd, s', z) ∧
      At J P i b (.bound ⟨J.M, mu g J P, e, content g J P b e, sd⟩) s' ∧ Drew J b sd y s' := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  refine ⟨_, ?_, At.staged hs l rfl rfl rfl, hd⟩
  simp only [step, control, e, a, hs.approved, if_true, hs.pub]
  rw [lawWith_seq, (reads_still _ _).digest (op_hash h), PMF.pure_bind, lawWith_seq, op_ora h, PMF.pure_bind]
  simp only [op, lawWith_call_seq, under, operate, lawWith_pure, PMF.pure_map, PMF.pure_bind, hd.1, content, mu]
  rfl
theorem step_score {w x} (h : Serves g J P A i z) (hb : b < J.B.blocks) (hs : At J P i b (.bound w) s) (hd : Drew J b sd y s) :
    let c : Tries J _ := fun n => kept g (x n)
    Cpl (fun r θ => r.1 = .scores (sent J P i b c θ) ∧ At J P i b (.scored w (padWith none c) (sent J P i b c θ)) r.2.1 ∧
      Drew J b sd y r.2.1 ∧ r.2.2 = z) (step A i (.inr (.score J.id b x)) s z) (scores J P i b c y) := by
  intro c
  obtain ⟨hs, f, e, a, l⟩ := hs
  simp only [step, control, e, a]
  rw [lawWith_seq]
  erw [lawWith_each_still (β := Option (Dig × Chal) × Score) _ _ (fun n => ((c n).elim (pure 0) fun p =>
      scored J.B.line (Γ.Δ.rest P.d J.S i) (P.e i (J.B.number b n)).1.κ (y n).1.2 p.2).map fun θ : ℤ =>
        (c n, (c n).elim 0 fun _ => P.u (J.B.number b n) i + θ)) _ fun n => ?_]
  · simp only [← Subgaussian.pi_eq_each, Subgaussian.pi_map, scores]
    erw [PMF.bind_map, PMF.bind_map, PMF.map_bind]
    refine (Cpl.self _).bind_left ?_
    rintro θ _ ⟨rfl, -⟩
    exact Cpl.map_left (Coupled.pure ⟨rfl, At.staged hs l rfl rfl rfl, hd, rfl⟩)
  · erw [lawWith_seq, op_hash h.hash, PMF.pure_bind]
    simp only [c, kept]
    generalize sampleInBall (g.H (List.ofFn (x n))) = a
    split_ifs
    · erw [lawWith_map, lawWith_call]
      simp only [under, operate]
      rw [lawWith_seq, call_ask, h.share _ (number_lt hb n), PMF.pure_bind]
      simp only [hs.listed _ (number_lt hb n), hd.2 n, lawWith_map, lawWith_sample, PMF.map_comp, hs.key, rest_heldBy]
      erw [PMF.map_comp]; rfl
    · change PMF.pure _ = PMF.map _ (PMF.map _ (PMF.pure _))
      rw [PMF.pure_map, PMF.pure_map]; rfl
theorem read_steer (h : Hashing g A z) (R : Rules) (m : Bytes) (x : Pad 11) :
    lawWith (under A (operate k i)) (steer R k m x) (v, z) = .pure ((pickAt g.H R k m x).map (·.seed), v, z) := by
  have r := reads_still (under A (operate k i)) (v, z)
  rw [pickAt, Option.map_map]
  exact r.bind (r.each fun _ => op_hash h _) (r.bind (r.each fun _ => r.map _ (op_hash h _)) (r.pure _))
theorem read_rebound (h : Hashing g A z) (t f) (sums : Block Γ (Pad 11)) (seeds) (n : Fin J.B.K) :
    lawWith (under A (operate k i)) (rebound J.id ⟨J.S, J.B, t, f⟩ b n (sums n) ((tree g J b sums).path J.B.depth n) seeds) (v, z) =
      .pure (some (binding g J b (fun j => g.G (.padCommit J.id j b (seeds j))) sums), v, z) := by
  have r := reads_still (under A (operate k i)) (v, z)
  have c := reads_climb r (node := fun l r => op (.ora (.sumTree l r))) (fun _ _ => op_ora h _) J.B.depth
    (padWith 0 fun n : Fin J.B.K => g.G (.sumLeaf J.id b n (sums n))) (n.2.trans_le (Nat.le_pow_clog one_lt_two _))
  rw [padWith_coe] at c
  refine r.bind (reads_members r fun _ _ => op_ora h _) (r.bind (op_ora h _) (r.bind (op_ora h _) (r.bind c ?_)))
  rw [onSet_ite]
  exact r.map _ (op_ora h _)
theorem step_prove {c o os p sums seeds ct} {n : Fin J.B.K} (h : Serves g J P A i z) (hb : b < J.B.blocks) (hs : At J P i b (.scored
      ⟨J.M, mu g J P, binding g J b (fun j => g.G (.padCommit J.id j b (seeds j))) sums, ct, seeds i⟩ c o) s) (hd : Drew J b sd y s)
    (hp : picks g J P b seeds sums n = some p) (hc : c n = some (p.seed, p.c)) (own : os i = o n) (win : J.B.line.InWindow (∑ j ∈ J.S, os j)) :
    let ℓ := P.ℓ (J.B.number b n / 4) i
    ∃ F : Bool → State Γ, (∀ ok, At J P i b (if ok then .proved ct n (p.seed, p.c) os ℓ else .used) (F ok) ∧ Drew J b sd y (F ok)) ∧
      step A i (.inr (.prove J.id b n (sums n) ((tree g J b sums).path J.B.depth n) seeds os)) s z =
        (A (.inr (.prove J.id ⟨J.B.number b n, i, ct, (p.seed, p.c), os i, ℓ⟩ (y n).1.1)) z).map fun r =>
          (if r.1 = true then .proved ℓ else .refused, F r.1, r.2) := by
  intro ℓ
  obtain ⟨hs, f, e, a, l⟩ := hs
  obtain ⟨x, hx, xi⟩ := h.link _ (number_lt hb n)
  refine ⟨_, fun ok => ⟨At.staged hs l rfl rfl rfl, hd⟩, ?_⟩
  simp only [step, control, e, a, n.2, if_true]
  rw [lawWith_seq, read_rebound h.hash, PMF.pure_bind, lawWith_seq, reads_members (reads_still _ (s.2.2, z)) (f := fun j => op (.ora (.cellPad J.id j b (seeds j) n)))
    (v := fun j => g.G (.cellPad J.id j b (seeds j) n)) fun j _ => op_ora h.hash _, PMF.pure_bind, lawWith_seq, read_steer h.hash, PMF.pure_bind]
  dsimp only
  rw [sum_congr rfl fun j hj => if_pos hj, hs.pub, show pickAt _ _ _ _ _ = _ from hp, hc, Option.elim_some, if_pos ⟨rfl, trivial, own, win, rfl⟩, lawWith_map]
  simp only [op, lawWith_call, under, operate]
  rw [lawWith_seq, call_ask, hx, PMF.pure_bind, lawWith_map, call_ask]
  simp only [Option.elim_some, PMF.map_comp]
  rw [xi, hd.2 n, ← own]
  refine congrArg (PMF.map · _) (funext ?_)
  rintro ⟨_ | _, _⟩ <;> rfl
theorem step_answer {ct x os ls u} {n : Fin J.B.K} {c : Party Γ.ρ → Bool} (h : Hashing g A z) (hs : At J P i b (.proved ct n x os (ls i)) s) (hd : Drew J b sd y s)
    (link : A (.inr (.link J.id (J.B.number b n / 4))) z = .pure (some (∑ j ∈ J.S, ls j, u), z))
    (checks : ∀ j ∈ before J.S i, A (.inr (.check J.id ⟨J.B.number b n, j, ct, x, os j, ls j⟩)) z = .pure (c j, z)) :
    ∃ s', step A i (.inr (.answer J.id b ls)) s z = .pure (if ∀ j ∈ before J.S i, c j then
      .response (response g J P i (g.G (.label ct n (onSet J.S os) (onSet J.S ls))) x.2 (y n)) else .refused, s', z) ∧ At J P i b .used s' := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  refine ⟨_, ?_, At.staged hs l rfl rfl rfl⟩
  simp only [step, control, e, a]
  rw [lawWith_seq, op_ask rfl, call_ask, link, PMF.pure_map, PMF.pure_bind, lawWith_seq,
    reads_members (reads_still (under A (operate s.1 i)) (s.2.2, z)) (S := before J.S i) (v := c)
    (f := fun j => op (.check J.id ⟨J.B.number b n, j, ct, x, os j, ls j⟩)) fun j hj => by
      rw [op_ask rfl, call_ask, checks j hj, PMF.pure_map], PMF.pure_bind]
  by_cases all : ∀ j ∈ before J.S i, c j
  · rw [if_pos all, if_pos ⟨trivial, rfl, fun j => by dsimp only; split_ifs with m; exacts [all j m, rfl]⟩, lawWith_seq, op_ora h, PMF.pure_bind]
    simp only [op, lawWith_call_seq, under, operate, masks]
    generalize g.G (.label ..) = x
    rw [lawWith_seq, lawWith_map, reads_members (reads_still A z) (f := fun l => ora (.mask (s.2.2.pair l) x)) (v := fun l => g.G (.mask (s.2.2.pair l) x))
      fun l _ => call_ora h _]
    simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map, hd.2 n, Option.elim_some, hs.key, response, signed_ite]
    rw [hs.pair]
  · rw [if_neg all, if_neg fun c => all fun j m => by simpa only [if_pos m] using c.2.2 j, lawWith_pure, PMF.pure_map]

/-! ## Approval and the pool -/
theorem step_sign {r : Threshold.Request (types Γ)} (h : r.share = holding s.1) : step A i (.inl (.sign r)) s z =
    .pure (.done, (s.1, { s.2.1 with approved := update s.2.1.approved 0 (some r.msg) }, s.2.2), z) := by
  simp only [step, control, h, if_true, lawWith_pure, PMF.pure_map]
theorem step_join {id S B} (new : s.2.1.pools id = none) (hi : i ∈ S) (ls : Γ.Δ.listed S B.row) : step A i (.inr (.join id S B)) s z =
    (A (.inr (.join id S B)) z).bind fun r => if r.1 = true then
      (each B.size fun _ => listed (Γ.Δ.shape B.row (Γ.Δ.rest s.2.2.key S i))).bind fun d =>
        (A (.inr (.enter id fun n => (numbered d n).map fun e => ⟨e.1, 0, 0⟩)) r.2).map fun r' => (.done, (s.1,
          { s.2.1 with pools := update s.2.1.pools id (some { set := S, order := B }) },
          { s.2.2 with listed := fun x => if x.1 = id then numbered d x.2 else s.2.2.listed x }), r'.2)
      else .pure (.refused, s, r.2) := by
  simp only [step, control, new, hi, ls, and_self, if_true, op, lawWith_call_seq, under, operate]
  rw [lawWith_seq, call_ask]
  simp only [PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun r => ?_)
  split_ifs with ok
  · simp only [lawWith_sample_seq, PMF.map_bind, PMF.bind_bind]
    refine congrArg _ (funext fun d => ?_)
    rw [lawWith_seq, call_ask]
    simp only [lawWith_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_map, PMF.pure_bind, if_true]
    rfl
  · simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind]; exact PMF.pure_map ..
theorem step_ready {id p t} (e : s.2.1.pools id = some p) (new : p.tag = none) (h : A (.inr (.tag id)) z = .pure (some t, z)) :
    step A i (.inr (.ready id)) s z =
      .pure (.done, (s.1, { s.2.1 with pools := update s.2.1.pools id (some { p with tag := some t.1 }) }, s.2.2), z) := by
  simp only [step, control, e]
  rw [lawWith_seq, op_ask rfl, call_ask, h, PMF.pure_map, PMF.pure_bind, lawWith_pure, PMF.pure_map]
  simp [new]
theorem step_unready {id p} (e : s.2.1.pools id = some p) (h : A (.inr (.tag id)) z = .pure (none, z)) :
    step A i (.inr (.ready id)) s z = .pure (.refused, s, z) := by
  simp only [step, control, e]
  rw [lawWith_seq, op_ask rfl, call_ask, h, PMF.pure_map, PMF.pure_bind, lawWith_pure, PMF.pure_map]
  simp

end Glaze.Game.Joined.Run
