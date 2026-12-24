import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.LiftedLaw
import Common.Hops.Proof.PassTop
import Quantum.Lift.Main
/-! # The adversary under the code above ML-KEM -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Lifting
open Classical Common Function Common.Hop Shared.Games Moulin.Proof
open MoulinHelped.Adaptive.OnBytes.Linking (Rg.reads)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β : Type} {U : Upper G α}

/-- What UpperShape says of oracle calls. -/
structure Shape (U : Upper G α) : Prop where
  pair : ∀ key y s, U.host (.fn (.prf key (label "pair") y)) s = .ask (.inl (.ask key y)) fun u => .ret (u, s)
  other : ∀ x s, x.isOra → (∀ key y, x ≠ .fn (.prf key (label "pair") y)) → ∃ f, Law.Plain Sum.isRight f 2 ∧ U.host x s = (·, s) <$> f
theorem host_msg (x : ByteMove G) (s : U.σ) (h : ¬ x.isOra) : (toRing U).host x s = (U.host x s).via (spread U) := by
  cases x <;> first | rfl | exact absurd rfl h
theorem host_prf (key w y : Bytes) (s : U.σ) : (toRing U).host (.fn (.prf key w y)) s =
    if w = label "pair" then .ask (.inl (.ask key y)) fun u => .ret (u, s)
    else .ask (.inr (.inr (s, ⟨.fn (.prf key w y), rfl⟩))) fun u => .ret (u, s) := rfl
theorem host_pair (key y : Bytes) (s : U.σ) :
    (toRing U).host (.fn (.prf key (label "pair") y)) s = .ask (.inl (.ask key y)) fun u => .ret (u, s) := (host_prf ..).trans (if_pos rfl)
theorem host_other (x : ByteMove G) (s : U.σ) (h : x.isOra) (ne : ∀ key y, x ≠ .fn (.prf key (label "pair") y)) :
    (toRing U).host x s = .ask (.inr (.inr (s, ⟨x, h⟩))) fun u => .ret (u, s) := by
  cases x with
  | ora z => rfl
  | fn f =>
    cases f with
    | prf key w y => exact (host_prf ..).trans (if_neg fun e => ne key y (by rw [e]))
    | _ => rfl
  | _ => exact absurd h Bool.false_ne_true
theorem pointwise {a : RingCall G ⊕ Side U → Bool} (h : ∀ y, queried y → a y) : Law.Pointwise ByteMove.isOra a 1 (toRing U).host := fun x s o => by
  by_cases e : ∃ key y, x = .fn (.prf key (label "pair") y)
  · obtain ⟨key, y, rfl⟩ := e
    exact ⟨.ask (.inl (.ask key y)) .ret, ⟨h _ rfl, one_pos, fun _ => trivial⟩, host_pair ..⟩
  · exact ⟨.ask (.inr (.inr (s, ⟨x, o⟩))) .ret, ⟨h _ rfl, one_pos, fun _ => trivial⟩, host_other x s o fun key y q => e ⟨key, y, q⟩⟩

/-! ## Counts -/
section Counts
variable {Q Q' Z Z₀ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type}
theorem spends_less {c c' : Q → Bool} (h : ∀ x, c x → c' x) {p : Prog Q R β} {P P' : β → ℕ → Prop} {n n' : ℕ} (u : Law.Spends c' p n P) (l : n ≤ n')
    (up : ∀ a m m', m ≤ m' → P a m → P' a m') : Law.Spends c p n' P' := by
  induction p generalizing n n' with
  | ret a => exact up a n n' l u
  | draw q k ih => exact fun b m => ih b (u b m) l
  | ask x k ih =>
    have e : (c x).toNat ≤ (c' x).toNat := by
      have := h x; revert this; cases c x <;> cases c' x <;> simp
    exact ⟨e.trans (u.1.trans l), fun r => ih r (u.2 r) (by omega)⟩
theorem mine_less {I I' α' : Type} (L : Layer I R α I' R' α') (o : Q → Bool) {c c' : Q' ⊕ L.Z → Bool} (h : ∀ x, c x → c' x) {p : Prog Q R α} {s : L.σ}
    {n n' : ℕ} (u : L.Mine o c' p s n) (l : n ≤ n') : L.Mine o c p s n' := by
  induction p generalizing s n n' with
  | ret a => exact Law.calls_iff.2 (spends_less h (Law.calls_iff.1 u) l fun _ _ _ _ _ => trivial)
  | draw q k ih => exact fun b m => ih b (u b m) l
  | ask x k ih =>
    unfold Layer.Mine at u ⊢
    split_ifs at u ⊢
    · exact fun r => ih r (u r) l
    · exact spends_less h u l fun r _ _ l' v => ih r.1 v l'
/-- The program makes no call below. -/
def Inside (p : Prog (Q ⊕ Z) (Two R V) β) : Prop := Law.Calls Sum.isLeft p 0
theorem inside_bind {γ : Type} {p : Prog (Q ⊕ Z) (Two R V) β} {f : β → Prog (Q ⊕ Z) (Two R V) γ} (h : Inside p) (h' : ∀ b, Inside (f b)) :
    Inside (p >>= f) := calls_add (m := 0) h h'
theorem inside_right {p : Prog (Q ⊕ Z) (Two R V) β} (h : Inside p) : Inside (right (V₀ := V₀) p) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask y k ih => rcases y with y | z; exacts [absurd h.1 (by simp), ⟨le_rfl, fun r => ih r (h.2 r)⟩]
theorem inside_via (p : Prog Z V β) : Inside (p.via fun y => (.ask (.inr y) .ret : Prog (Q ⊕ Z) (Two R V) (V y))) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask y k ih => exact ⟨le_rfl, ih⟩
theorem inside_inner {I I' α' Q'' : Type} {R'' : Q'' → Type} (L : Layer I R' α I' R'' α') {p : Prog (Q' ⊕ Z₀) (Two R' V₀) β} (h : Inside p) (s : L.σ) :
    Inside (p.serve (L.inner V₀) s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m) s
  | ask y k ih => rcases y with y | z; exacts [absurd h.1 (by simp), ⟨le_rfl, fun r => ih r (h.2 r) s⟩]
theorem inside_last {I I' I'' α' α'' Q'' : Type} {R'' : Q'' → Type} {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''}
    (h : ∀ a s, Inside (L.last a s)) (h' : ∀ a s, Inside (L'.last a s)) (a s) : Inside ((L.comp L').last a s) :=
  inside_bind (inside_inner L' (h ..) _) fun _ => inside_right (h' ..)
end Counts
theorem last_inside (k : Kit G) (last : α → Stand G → X Bool) (a s) : Inside ((upper k last).last a s) :=
  inside_last (L := above k last) (L' := safe k false) (inside_last (L := wire k α) (L' := (vault false _ α).comp (core last)) (fun _ _ => trivial)
    (inside_last (L := vault false _ α) (L' := core last) (fun _ _ => trivial) fun _ _ => inside_via _)) (fun _ _ => trivial) a s
theorem first_pure (k : Kit G) (last : α → Stand G → X Bool) : ∀ i, ∃ s₀, (upper k last).first i = pure (i, s₀) := fun _ => ⟨_, rfl⟩
variable {a : RingCall G ⊕ Side U → Bool} (h₁ : ∀ y, a (.inl y) → Rg.reads y) (h₂ : ∀ z, a (.inr (.inl z)) = false)
include h₁ h₂ in
theorem spends_spread {p : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β} {P P' : β → ℕ → Prop} {n n' : ℕ}
    (u : Law.Spends (onBelow Rg.reads) p n P) (l : n ≤ n') (up : ∀ b m m', m ≤ m' → P b m → P' b m') : Law.Spends a (p.via (spread U)) n' P' := by
  induction p generalizing n n' with
  | ret b => exact up b n n' l u
  | draw q k ih => exact fun b m => ih b (u b m) l
  | ask y k ih =>
    rcases y with y | z
    · have e : (a (.inl y)).toNat ≤ (Rg.reads y).toNat := by
        have := h₁ y; revert this; cases a (.inl y) <;> cases Rg.reads y <;> simp
      have u₁ : (Rg.reads y).toNat ≤ n := u.1
      exact ⟨e.trans (u₁.trans l), fun r => ih r (u.2 r) (by show n - (Rg.reads y).toNat ≤ _; omega)⟩
    · exact ⟨by rw [h₂]; exact Nat.zero_le _, fun r => ih r (u.2 r) (by rw [h₂]; exact l)⟩
include h₂ in
theorem calls_spread {p : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β} (u : Inside p) : Law.Calls a (p.via (spread U)) 0 := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b m => ih b (u b m)
  | ask y k ih =>
    rcases y with y | z
    · exact absurd u.1 (by simp)
    · exact ⟨by rw [h₂]; exact le_rfl, fun r => by rw [Nat.zero_sub]; exact ih r (u.2 r)⟩
include h₁ h₂ in
theorem own_of_mine {p : Prog (ByteMove G) ByteMove.Reply α} {s : U.σ} {n n' : ℕ} (u : U.Mine ByteMove.isOra (onBelow Rg.reads) p s n) (l : n ≤ n') :
    Law.Own ByteMove.isOra a (toRing U).host p s n' := by
  induction p generalizing s n n' with
  | ret b => trivial
  | draw q k ih => exact fun b m => ih b (u b m) l
  | ask x k ih =>
    unfold Layer.Mine at u
    split_ifs at u with o
    · exact Eq.mpr (if_pos o) fun r => ih r (u r) l
    · refine Eq.mpr (if_neg o) ?_
      rw [host_msg x s o]; exact spends_spread h₁ h₂ u l fun r _ _ l' v => ih r.1 v l'
theorem weigh_inside {o' : RingCall G → Bool} {f : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β} {n m j : ℕ}
    (h : Law.Plain Sum.isRight f n) (l : n ≤ m) : Weigh o' j f m := by
  induction f generalizing n m with
  | ret b => trivial
  | draw q k ih => exact h
  | ask y k ih => rcases y with y | z; exacts [absurd h.1 (by simp), ⟨h.2.1.trans_le l, fun r => ih r (h.2.2 r) (by omega)⟩]
theorem profile (sh : Shape U) {o' : RingCall G → Bool} (h : ∀ key y, o' (.ask key y)) : U.Profile ByteMove.isOra o' (max · 2) := fun x s o => by
  by_cases e : ∃ key y, x = .fn (.prf key (label "pair") y)
  · obtain ⟨key, y, rfl⟩ := e
    exact ⟨.ask (.inl (.ask key y)) .ret, sh.pair .., fun j => ⟨h .., le_max_left .., fun _ => trivial⟩⟩
  · obtain ⟨f, pl, q⟩ := sh.other x s o fun key y q => e ⟨key, y, q⟩
    exact ⟨f, q, fun j => weigh_inside pl (le_max_right ..)⟩
theorem theirs_calls (sh : Shape U) {A : ByteAdversary G α} {n : ℕ} (u : U.Own ByteMove.isOra (onBelow Rg.reads) A n) (pk) :
    Law.Calls (· matches .theirs ..) (U.run A pk) n := by
  have h : ∀ x : RingCall G ⊕ U.Z, onBelow (fun y => !(!(y matches .theirs ..))) x → onBelow Rg.reads x := by
    rintro (y | z)
    · cases y <;> simp [Rg.reads]
    · exact id
  have := Pass.sends_layer (L := U) (A := A) (profile sh (o' := fun y => !(y matches .theirs ..)) fun _ _ => rfl) (m := n)
    (fun i => spends_less h (u i) le_rfl fun y _ _ l v => mine_less U _ h v l) pk
  simpa only [Bool.not_not] using this

/-! ## The other oracles -/
/-- Calls of ML-KEM get no answer. -/
def alone (U : Upper G α) : (y : RingCall G ⊕ U.Z) → Prog U.Z U.V (Two RingCall.Reply U.V y) | .inl y => pure y.idle | .inr z => .ask z .ret
/-- The answer to a call of the environment. -/
def routine (U : Upper G α) : (y : Side U) → Prog U.Z U.V (Side.Reply U y)
  | .inl z => .ask z .ret
  | .inr (s, x) => Prod.fst <$> (U.host x.1 s).via (alone U)
theorem answer_eq : Side.answer U = fun y _ => (·, ()) <$> routine U y := by
  funext y t
  rcases y with z | ⟨s, x⟩
  · rfl
  · simp only [Side.answer, routine, Functor.map_map]
    congr 2
theorem plain_idle {f : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β} {n : ℕ} (h : Law.Plain Sum.isRight f n) :
    Law.Plain (fun _ => true) (f.via (alone U)) n := by
  induction f generalizing n with
  | ret b => trivial
  | draw q k ih => exact h
  | ask y k ih => rcases y with y | z; exacts [absurd h.1 (by simp), ⟨rfl, h.2.1, fun r => ih r (h.2.2 r)⟩]
theorem routine_other {x : ByteMove G} {s : U.σ} (o : x.isOra) {f} (q : U.host x s = (·, s) <$> f) :
    routine U (.inr (s, ⟨x, o⟩)) = f.via (alone U) := by
  show Prod.fst <$> (U.host x s).via _ = _
  rw [q, Hop.via_map, Functor.map_map]; exact id_map' _
theorem tabled (sh : Shape U) : Quantum.Tabled (side U) Sum.isRight := by
  refine (Quantum.Lift.lift.1.2.2 _ _ _ _ _ (Env.random U.ν) (Side.answer U) () Sum.isRight (fun _ => true) 2).2
    ((Quantum.Lift.lift.1.1 _ _ _).2 _) fun y t o => ?_
  rcases y with z | ⟨s, x, ox⟩
  · cases o
  · refine ⟨routine U (.inr (s, ⟨x, ox⟩)), ?_, by rw [answer_eq]⟩
    by_cases e : ∃ key y, x = .fn (.prf key (label "pair") y)
    · obtain ⟨key, y, rfl⟩ := e
      rw [routine_other ox (f := .ask (.inl (.ask key y)) .ret) (sh.pair ..)]; trivial
    · obtain ⟨f, pl, q⟩ := sh.other x s ox fun key y q => e ⟨key, y, q⟩
      rw [routine_other ox q]; exact plain_idle pl
end MoulinHelped.Adaptive.OnBytes.Superposed.Lifting
