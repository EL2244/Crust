import Nunatak.Whole.Bound.Statement
import Nunatak.Engine.Keygen.Proof.Bind.Rare
import Nunatak.Whole.Proof.Calls
import Nunatak.Engine.Keygen.Witness.Field
/-! # Opened instances, and the sizes of the terms

A forger that opens one instance of the pair that it names wins only if the check failed to bind, which costs a collision of the
digest or two equal fresh strings. A forger that opens both instances never wins. These bounds are on wins that count, so they do
not show that an instance refuses a message: `Witness.Replay` shows that. -/
noncomputable section
namespace Nunatak.Whole.Bound.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Bind (draws chance_eq Inv Unbound Collides play_inv law_leaves host_next note_at at_note
  host_length isStart isDeliver openAt third_facts peer_of)
open Nunatak.Whole.Bytes (Both)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 2000
variable {G : FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Engine.Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat)
  (dg : Bind.Digest G κ) (H : Bytes → Out) (C : Engine.Wire.Code F M L)

/-- The runs of the game. -/
abbrev State (G : FieldQ) (κ : Keygen.Kem) (L L' : ℕ) := Bind.Runs G κ (Raw L) L'
/-- The instance of party j in run a is opened. -/
def Marked (a : ℕ) (j : Party) (s : State G κ L L') : Prop := ∃ r, s[a]? = some r ∧ r.note.opened j
theorem inv_stays (p : Bind.Adversary G κ (Raw L) α) {s : State G κ L L'} (t : Inv c s) :
    Leaves (fun y => Inv c y.2 ∧ s.length ≤ y.2.length ∧ ∀ a j, Marked a j s → Marked a j y.2)
      (p.serve (Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) s) :=
  leaves_serve (Inv := fun u => Inv c u ∧ s.length ≤ u.length ∧ ∀ a j, Marked a j s → Marked a j u) (fun x u hu =>
    leaves_mono (Bind.leaves_and (host_next c D nm Mac prf expandA dg (W := fun _ => True) (leaves_all (fun _ => trivial) _) x)
      (host_length c D nm Mac prf expandA dg _ x u)) fun y ⟨n, l⟩ => ⟨n.inv hu.1, by have := hu.2.1; omega, fun a j m => by
        obtain ⟨r, er, o⟩ := hu.2.2 a j m
        obtain ⟨r', er', g⟩ := (n.tidy fun r hr => (hu.1 r hr).1).2 a r er
        exact ⟨r', er', g.opened j o⟩⟩) p ⟨t, le_rfl, fun _ _ => id⟩
theorem opens_marks {a : ℕ} {j : Party} (hj : j ≠ c) {s : State G κ L L'} (l : a < s.length) :
    Leaves (fun y => Marked a j y.2) (Bind.hostOn c D nm Mac prf expandA dg (fun _ => draws) (.inr (.opens a j)) s) := by
  simp only [Bind.hostOn, List.getElem?_eq_getElem l, if_neg hj]
  exact ⟨_, List.getElem?_set_self l, update_self ..⟩
theorem guard_cases (x : BindCall G κ L) : guard x = call x ∨ ∃ r, guard x = pure r := by
  rcases x with x | ρ | _ | _ | _ | _ | _
  case inr.share => exact .inr ⟨_, rfl⟩
  case inr.batch => exact .inr ⟨_, rfl⟩
  all_goals exact .inl rfl
theorem guarded (o : BindCall G κ L → Bool) : Guarded (paired G κ L c) o := fun _ x => by
  show (guard x).Calls o _
  rcases guard_cases x with h | ⟨r, h⟩ <;> rw [h]
  exacts [Prog.Calls.call x, trivial]

variable [EarlyRule] (strong : Bool)
/-- With all pairs counted, the event is the win. -/
theorem chance_univ (B : Forger (paired G κ L c) F M (.plain H expandA)) : chance c e e' Fw D nm Mac prf expandA dg H C strong Set.univ B =
    Bind.chance c D nm Mac prf expandA dg (Wins c) (outside c e e' Fw expandA H C strong B) := by
  simp only [chance, Set.mem_univ, and_true]
theorem outside_eq (B : Forger (paired G κ L c) F M (.plain H expandA)) : outside c e e' Fw expandA H C strong B =
    B.first.via guard >>= fun r => (r.1, ·) <$> after c e e' Fw H expandA C strong r.1 (B.two r.1 r.2) := by
  have h : B.one = (·, []) <$> B.first.via guard := serve_still guard B.first []
  rw [outside, h, bind_map_left]
theorem outside_calls {o : BindCall G κ L → Bool} (h₁ : ∀ k i, o (.inr (.share k i)) = false)
    (h₂ : ∀ k i p x, o (.inr (.batch k i p x)) = false) (h₃ : ∀ k i, o (.inr (.link k i)) = false)
    (B : Forger (paired G κ L c) F M (.plain H expandA)) {m : ℕ} (h : B.KeyCalls o m) :
    (outside c e e' Fw expandA H C strong B).Calls o m :=
  first_calls (guarded c o) (ι := Nunatak.Key × Bool) B.first [] (f := fun i b => B.rest b.2 i.1 i.2)
    (fun b _ hb => (after_calls c e e' Fw H expandA C ⟨fun _ _ => .call_zero (h₁ ..) 0, fun _ _ _ _ => .call_zero (h₂ ..) 0,
      fun _ _ => Prog.Calls.map (.call_zero (h₃ ..) 0)⟩ strong b.1.1 fun pk t =>
        two_calls B _ _ pk t (guarded c o _) (hb (pk, t))).map) fun i => h i.1 i.2
omit [EarlyRule] in
/-- A win beside an opened instance of the pair shows a check that did not bind. -/
theorem unbound_of {s : State G κ L L'} (t : Inv c s) {y : ℕ × Prop} {j : Party} (hj : j ≠ c) (m : Marked (pairAt c y.1 j) j s)
    (h : Wins c y (s.map Bind.Run.note)) :
    Unbound c (s.map Bind.Run.note) ∧ ¬ Marked (pairAt c y.1 (third j c)) (third j c) s := by
  obtain ⟨-, i, n, en, pa, no, op⟩ := h
  obtain ⟨r, er, rfl⟩ := note_at en
  obtain ⟨u, eu, o⟩ := m
  have hi := (((t r (List.mem_of_getElem? er)).2 i).2 _ pa).1
  have ne : j ≠ i := by
    rintro rfl
    exact no (Option.some.inj (eu.symm.trans er) ▸ o)
  obtain rfl := peer_of i j c hi hj ne
  refine ⟨⟨_, i, _, _, en, pa, fun a => op _ _ ((a _).2 rfl) (at_note eu) o⟩, ?_⟩
  rw [(third_facts i c hi).2.2]
  rintro ⟨v, ev, x⟩
  exact no (Option.some.inj (ev.symm.trans er) ▸ x)
/-- A win beside an opened instance of the pair costs a check that did not bind. -/
theorem wins_marked (B : Forger (paired G κ L c) F M (.plain H expandA)) {n : ℕ} (hn : B.KeyCalls Bind.isStart n) :
    Bind.chance c D nm Mac prf expandA dg (fun y N => Wins c y N ∧ ∃ j ≠ c, ∃ m, N[pairAt c y.1 j]? = some m ∧ m.opened j)
      (outside c e e' Fw expandA H C strong B) ≤ collides c e e' Fw D nm Mac prf expandA dg H C strong B + n ^ 2 / 2 ^ 255 := by
  refine le_trans ?_ (Bind.binds G κ _ L' D nm Mac prf expandA c dg _ _ n
    ((outside_calls c e e' Fw expandA H C strong (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) B hn).of_le
      (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h)))
  rw [chance_eq, chance_eq]
  refine Env.pr_mono_map _ _ fun y hy h => ?_
  obtain ⟨w, j, hj, m, en, o⟩ := h
  obtain ⟨r, er, rfl⟩ := note_at en
  exact (unbound_of c (law_leaves _ (play_inv c D nm Mac prf expandA dg _ _) y hy) hj ⟨r, er, o⟩ w).1
/-- **One opened instance, in any run and stage.** Take a forger with at most `n` runs that opens an instance of the pair that it names, but
with chance at most `ε`. It wins at most with `ε`, the chance of a collision of the digest and `n² / 2^255`. -/
theorem opened_any (B : Forger (paired G κ L c) F M (.plain H expandA)) {n : ℕ} (hn : B.KeyCalls Bind.isStart n) {ε : ℝ}
    (h : 1 - ε ≤ Bind.chance c D nm Mac prf expandA dg (fun y N => ∃ j ≠ c, ∃ m, N[pairAt c y.1 j]? = some m ∧ m.opened j)
      (outside c e e' Fw expandA H C strong B)) :
    chance c e e' Fw D nm Mac prf expandA dg H C strong Set.univ B ≤
      ε + (collides c e e' Fw D nm Mac prf expandA dg H C strong B + n ^ 2 / 2 ^ 255) := by
  have a := wins_marked c e e' Fw D nm Mac prf expandA dg H C strong B hn
  rw [chance_eq] at a h
  rw [chance_univ, chance_eq]
  generalize (outside c e e' Fw expandA H C strong B).serve (Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) [] = p at a h ⊢
  let O (y : (ℕ × Prop) × State G κ L L') : Prop :=
    ∃ j ≠ c, ∃ m, (y.2.map Bind.Run.note)[pairAt c y.1.1 j]? = some m ∧ m.opened j
  have s₁ := Env.pr_le_add_of_imp (Env.random Keygen.Call.law) p (A := fun y => Wins c y.1 (y.2.map Bind.Run.note))
    (B := fun y => ¬ O y) (C := fun y => Wins c y.1 (y.2.map Bind.Run.note) ∧ O y) fun y _ w =>
      (Classical.em (O y)).symm.imp_right fun x => ⟨w, x⟩
  have s₂ := (Env.random Keygen.Call.law).pr_not (O <$> p)
  rw [Functor.map_map] at s₂
  linarith
theorem lost_of_marked (B : Forger (paired G κ L c) F M (.plain H expandA)) {n : ℕ} (hn : B.KeyCalls Bind.isStart n) {j : Party} (hj : j ≠ c)
    (h : Leaves (fun y => y.1.2 → Marked (pairAt c y.1.1 j) j y.2)
      ((outside c e e' Fw expandA H C strong B).serve (Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) [])) :
    chance c e e' Fw D nm Mac prf expandA dg H C strong Set.univ B ≤
      collides c e e' Fw D nm Mac prf expandA dg H C strong B + n ^ 2 / 2 ^ 255 := by
  refine le_trans ?_ (wins_marked c e e' Fw D nm Mac prf expandA dg H C strong B hn)
  rw [chance_univ, chance_eq, chance_eq]
  refine Env.pr_mono_map _ _ fun y hy w => ?_
  obtain ⟨r, er, o⟩ := law_leaves _ h y hy w.1
  exact ⟨w, j, hj, _, at_note er, o⟩
/-- **Two opened instances, in any runs and stages.** A win never counts if both instances of the pair that the forger names are
opened. -/
theorem opened_both (B : Forger (paired G κ L c) F M (.plain H expandA)) :
    Bind.chance c D nm Mac prf expandA dg (fun y N => Wins c y N ∧ ∀ j ≠ c, ∃ m, N[pairAt c y.1 j]? = some m ∧ m.opened j)
      (outside c e e' Fw expandA H C strong B) = 0 := by
  obtain ⟨h1, h2, -, t1, -⟩ := Control.parties c
  rw [chance_eq]
  refine le_antisymm ((Env.pr_mono_map _ _ (B := fun _ => False) fun y hy h => ?_).trans_eq ?_) (Env.pr_nonneg _ _)
  · obtain ⟨w, b⟩ := h
    have m (j) (hj : j ≠ c) : Marked (pairAt c y.1.1 j) j y.2 := by
      obtain ⟨_, en, o⟩ := b j hj
      obtain ⟨r, er, rfl⟩ := note_at en
      exact ⟨r, er, o⟩
    exact (unbound_of c (law_leaves _ (play_inv c D nm Mac prf expandA dg _ _) y hy) h1 (m _ h1) w).2 (t1 ▸ m _ h2)
  · rw [Env.Pr, Env.law_map, ← mean_ind_true, mean_map]; simp [ind]
/-- A first stage that starts a run after the part p₀, opens the instances of the parties in l in run 0 after the part p₁, and names
the pair k after the part p₂. -/
def opener {τ₀ τ₁ σ : Type} (ρ : Roles) (l : List Party) (k : ℕ) (p₀ : Bind.Adversary G κ (Raw L) τ₀)
    (p₁ : τ₀ → Bind.Adversary G κ (Raw L) τ₁)
    (p₂ : τ₁ → List (Option (PState G κ × (Party → κ.Coins))) → Bind.Adversary G κ (Raw L) σ) :
    Bind.Adversary G κ (Raw L) (ℕ × σ) := do
  let t₀ ← p₀
  ask (.start ρ)
  let t₁ ← p₁ t₀
  let shown ← l.mapM fun j => ask (.opens 0 j)
  (k, ·) <$> p₂ t₁ shown
theorem opener_marks {τ₀ τ₁ σ : Type} (ρ : Roles) (l : List Party) (hl : ∀ j ∈ l, j ≠ c) (k : ℕ) (p₀ : Bind.Adversary G κ (Raw L) τ₀)
    (p₁ : τ₀ → Bind.Adversary G κ (Raw L) τ₁) (p₂ : τ₁ → _ → Bind.Adversary G κ (Raw L) σ) (rest) :
    Leaves (fun y => y.1.1 = k ∧ ∀ j ∈ l, Marked 0 j y.2) ((outside c e e' Fw expandA H C strong
      ⟨σ, opener ρ l k p₀ p₁ p₂, rest⟩).serve (Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []) := by
  have all (l : List Party) (hl : ∀ j ∈ l, j ≠ c) (s : State G κ L L') (t : Inv c s) (z : 0 < s.length) :
      Leaves (fun y => Inv c y.2 ∧ ∀ j ∈ l, Marked 0 j y.2) (((l.mapM fun j => ask (.opens 0 j)).via guard).serve
        (Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) s) := by
    induction l generalizing s with
    | nil => exact ⟨t, nofun⟩
    | cons j l ih =>
      simp only [List.mapM_cons, via_bind, serve_seq]
      refine leaves_bind (Bind.leaves_and (inv_stays c D nm Mac prf expandA dg _ t) (P' := fun y => Marked 0 j y.2) ?_)
        fun y ⟨⟨a, b, _⟩, m⟩ => leaves_bind (Bind.leaves_and (ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) y.2 a (by omega))
          (inv_stays c D nm Mac prf expandA dg _ a)) fun z ⟨⟨a', m'⟩, _, _, k⟩ => ⟨a', fun i hi => ?_⟩
      · simp only [ask, via_call, guard, serve_call]
        exact opens_marks c D nm Mac prf expandA dg (hl j List.mem_cons_self) z
      · rcases List.mem_cons.1 hi with rfl | hi
        exacts [k _ _ m, m' i hi]
  rw [outside_eq]
  simp only [opener, via_bind, serve_seq, bind_assoc, via_map, serve_map, bind_map_left]
  refine leaves_bind (inv_stays c D nm Mac prf expandA dg _ nofun) fun y₀ h₀ => ?_
  refine leaves_bind (Bind.leaves_and (inv_stays c D nm Mac prf expandA dg _ h₀.1) (P' := fun y => 0 < y.2.length) ?_)
    fun y₁ h₁ => ?_
  · simp only [ask, via_call, guard, serve_call]
    exact leaves_mono (host_length c D nm Mac prf expandA dg _ (.inr (.start ρ)) y₀.2) fun y hy => hy ▸ Nat.succ_pos _
  refine leaves_bind (inv_stays c D nm Mac prf expandA dg _ h₁.1.1) fun y₂ h₂ => ?_
  refine leaves_bind (all l hl _ h₂.1 (h₁.2.trans_le h₂.2.1)) fun y₃ h₃ => ?_
  refine leaves_bind (inv_stays c D nm Mac prf expandA dg _ h₃.1) fun y₄ h₄ => ?_
  exact leaves_map _ (leaves_mono (inv_stays c D nm Mac prf expandA dg _ h₄.1) fun y₅ h₅ =>
    ⟨rfl, fun j hj => h₅.2.2 _ _ (h₄.2.2 _ _ (h₃.2 j hj))⟩)
/-- An instance of `opened_any`, with the party and the pair fixed ahead: the forger opens the instance of party `j` in run 0 on every
path of its first stage, and names a pair with that instance. -/
theorem opened_one {τ₀ τ₁ σ : Type} (ρ : Roles) {j : Party} (hj : j ≠ c) {k : ℕ} (hk : pairAt c k j = 0)
    (p₀ : Bind.Adversary G κ (Raw L) τ₀) (p₁ : τ₀ → Bind.Adversary G κ (Raw L) τ₁) (p₂ : τ₁ → _ → Bind.Adversary G κ (Raw L) σ)
    (rest) (n : ℕ) :
    let B : Forger (paired G κ L c) F M (.plain H expandA) := ⟨σ, opener ρ [j] k p₀ p₁ p₂, rest⟩
    B.KeyCalls Bind.isStart n → chance c e e' Fw D nm Mac prf expandA dg H C strong Set.univ B ≤
      collides c e e' Fw D nm Mac prf expandA dg H C strong B + n ^ 2 / 2 ^ 255 := fun hn =>
  lost_of_marked c e e' Fw D nm Mac prf expandA dg H C strong _ hn hj (leaves_mono
    (opener_marks c e e' Fw D nm Mac prf expandA dg H C strong ρ [j] (by simpa) k p₀ p₁ p₂ rest) fun y hy _ => by
      rw [hy.1, hk]; exact hy.2 j List.mem_cons_self)
/-- An instance of `opened_both`: a forger that opens both instances of run 0 in its first stage, one after the other, and names
that pair never wins. -/
theorem opened_lost {τ₀ τ₁ σ : Type} (ρ : Roles) (p₀ : Bind.Adversary G κ (Raw L) τ₀) (p₁ : τ₀ → Bind.Adversary G κ (Raw L) τ₁)
    (p₂ : τ₁ → _ → Bind.Adversary G κ (Raw L) σ) (rest) :
    chance c e e' Fw D nm Mac prf expandA dg H C strong Set.univ ⟨σ, opener ρ [c + 1, c + 2] 0 p₀ p₁ p₂, rest⟩ = 0 := by
  obtain ⟨h1, h2, -, t1, -⟩ := Control.parties c
  have h := opener_marks c e e' Fw D nm Mac prf expandA dg H C strong ρ [c + 1, c + 2] (by simp [h2]) 0 p₀ p₁ p₂ rest
  have z (j : Party) : pairAt c 0 j = 0 := ite_self _
  refine le_antisymm ?_ (by rw [chance_univ, chance_eq]; exact Env.pr_nonneg _ _)
  rw [chance_univ, chance_eq]
  refine (Env.pr_mono_map _ _ (B := fun _ => False) fun y hy w => ?_).trans_eq ?_
  · obtain ⟨a, b⟩ := law_leaves _ h y hy
    refine (unbound_of c (law_leaves _ (play_inv c D nm Mac prf expandA dg _ _) y hy) h1 ?_ w).2 ?_
    · rw [a, z]; exact b _ List.mem_cons_self
    · rw [a, z, t1]; exact b _ (by simp)
  · rw [Env.Pr, Env.law_map, ← mean_ind_true, mean_map]; simp [ind]
omit [EarlyRule] in
/-- **The two terms of the binding** at `2^128` calls, `2^64` deliveries and `2^20` runs. A number is below `n²` exactly if it names runs
below `n`, and each pair of runs has a number. -/
theorem sizes : ((2 : ℝ) ^ 128 + 301 * 2 ^ 64) ^ 2 / 2 ^ 512 < 1 / 2 ^ 255 ∧ ((2 : ℝ) ^ 20) ^ 2 / 2 ^ 255 = 1 / 2 ^ 215 ∧
    (∀ (c : Party) (n k : ℕ), k < n ^ 2 ↔ ∀ i, pairAt c k i < n) ∧ ∀ (c : Party) (a b : ℕ), pairAt c (Nat.pair a b) = Bind.pair c a b := by
  refine ⟨by norm_num, by norm_num, fun c n k => ?_, fun c a b => by simp [pairAt, Nat.unpair_pair]⟩
  have a : (∀ i, pairAt c k i < n) ↔ max k.unpair.1 k.unpair.2 < n := by
    refine ⟨fun h => max_lt ?_ ?_, fun h i => ?_⟩
    · simpa [pairAt, Bind.pair] using h (c + 1)
    · simpa [pairAt, Bind.pair] using h c
    · unfold pairAt Bind.pair
      split
      exacts [(le_max_left _ _).trans_lt h, (le_max_right _ _).trans_lt h]
  have l := Nat.max_sq_add_min_le_pair k.unpair.1 k.unpair.2
  have u := Nat.pair_lt_max_add_one_sq k.unpair.1 k.unpair.2
  rw [Nat.pair_unpair] at l u
  rw [a]
  exact ⟨fun h => lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by omega), fun h => u.trans_le (Nat.pow_le_pow_left h 2)⟩
omit [EarlyRule] in
theorem two_keys (F : Field₂) (b : Budget) : 2 * keyTerm b ≤ slipBound F b := by
  have h1 : 0 ≤ roundSound F := by
    unfold roundSound
    generalize Finset.range (slotCap + 1) = S
    positivity
  have h2 : 0 ≤ dealerTerm F b := by unfold dealerTerm; positivity
  have h3 : 0 ≤ signerTerm F b := by
    unfold signerTerm
    generalize hiddenSound F = S
    positivity
  simp only [slipBound, kindBound]
  have : (0 : ℝ) ≤ b.runs ^ 2 / 2 ^ 257 := by positivity
  have : (0 : ℝ) ≤ b.names * (65 * b.names + 64 * b.starts) / 2 ^ 512 := by positivity
  have : (0 : ℝ) ≤ b.parts / 2 ^ 256 := by positivity
  have : (0 : ℝ) ≤ b.bodies / Fintype.card F.E := by positivity
  linarith
omit [EarlyRule] in
/-- **The engine's terms in the sum over all pairs**, at `2^59` joins, adoptions and dealer's answers and `2^128` calls of the digest or the
MAC: at least `2^-26` at `2^20` runs, and at least 1 at `2^33` runs. This is a floor and gives no upper bound. -/
theorem slips (F : Field₂) (b : Budget) (m r : ℕ) (h₁ : b.requests = 2 ^ 59) (h₂ : b.keys = 2 ^ 128) :
    1 / 2 ^ 26 ≤ ∑ _k ∈ pairs Set.univ (2 ^ 20), engineLoss F b m r ∧ 1 ≤ ∑ _k ∈ pairs Set.univ (2 ^ 33), engineLoss F b m r := by
  have ge (n : ℕ) : (n : ℝ) ^ 2 * (2 * keyTerm b) ≤ ∑ _k ∈ pairs Set.univ n, engineLoss F b m r := by
    rw [show pairs Set.univ n = Finset.range (n ^ 2) by simp [pairs], Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
    refine mul_le_mul_of_nonneg_left ((two_keys F b).trans ?_) (by positivity)
    unfold engineLoss Engine.Wire.linkLoss
    have : (0 : ℝ) ≤ m / 2 ^ 256 + (r + 2 * m) ^ 2 / 2 ^ 512 := by positivity
    have : (0 : ℝ) ≤ b.reads / 2 ^ 304 := by positivity
    linarith
  refine ⟨le_trans ?_ (ge _), le_trans ?_ (ge _)⟩ <;> (unfold keyTerm; rw [h₁, h₂]; norm_num)
omit [EarlyRule] in
/-- **Key generation's statistical term** at the design's field and the counts that the bounds pass on, times `2^40` pairs, lies between
`2^-80` and `2^-78`. -/
theorem slack_pairs :
    let x := ((2 : ℝ) ^ 20) ^ 2 * slack Keygen.Witness.design 1 (2 ^ 64 + 2) ((2 ^ 128 + 301 * 2 ^ 64) + 301 * (2 ^ 64 + 2))
    1 / 2 ^ 80 ≤ x ∧ x ≤ 1 / 2 ^ 78 := by
  unfold slack
  rw [Keygen.Witness.design_card.1]
  norm_num [q]
omit [EarlyRule] in
/-- **Arithmetic for the leading terms**, at `2^128` calls, `N = 2^64` signing requests, 181 bits for a hard problem and an advantage linear in
the work. With the factor `2^35` the stock forger's terms sum to `2^22` at `2^20` runs and to 1 at `2^9` runs. The terms of MLWE number
between `2^105` and `2^106` at `2^20` runs, and pass `2^52`. With no factor and 257 bits for MLWE, both kinds sum to less than `2^-12`. -/
theorem leading : ((2 : ℝ) ^ 20) ^ 2 * (2 ^ 128 * 2 ^ 35 / 2 ^ 181) = 2 ^ 22 ∧ ((2 : ℝ) ^ 9) ^ 2 * (2 ^ 128 * 2 ^ 35 / 2 ^ 181) = 1 ∧
    (2 ^ 105 ≤ 3 * (2 ^ 20) ^ 2 * 2 ^ 64 ∧ 4 * (2 ^ 20) ^ 2 * 2 ^ 64 = 2 ^ 106) ∧
    (2 ^ 52 : ℝ) ≤ (2 ^ 20) ^ 2 * (3 * 2 ^ 64) * (2 ^ 128 / 2 ^ 181) ∧
    ((2 : ℝ) ^ 20) ^ 2 * (2 ^ 128 / 2 ^ 181) + (2 ^ 20) ^ 2 * (4 * 2 ^ 64) * (2 ^ 128 / 2 ^ 257) < 1 / 2 ^ 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
omit [EarlyRule] in
/-- **The premise on the digest is met** by the random oracle and by every fixed function. -/
theorem one_call : (∀ ρ hs, (Bind.byOracle (G := G) (κ := κ) ρ hs).Calls (fun _ => true) 1) ∧
    ∀ f ρ hs, (Bind.byFunction (G := G) (κ := κ) f ρ hs).Calls (fun _ => true) 1 :=
  ⟨fun _ _ => Prog.Calls.call _, fun _ _ _ => trivial⟩
end Nunatak.Whole.Bound.Witness
