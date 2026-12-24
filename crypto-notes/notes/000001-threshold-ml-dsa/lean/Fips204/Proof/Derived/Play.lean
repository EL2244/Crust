import Fips204.Proof.Derived.Plain
import Fips204.Proof.Derived.Generic
import Common.Hops.Proof.On
/-! # One program for all games of the step

The game is written once, over five routines: the forger's calls of H, the honest algorithms' public reads of H, the start
(which gives rho and a token for ExpandS), the opening of a request (which gives a token for ExpandMask), and the read of a
cell under a token. Each game of the step is this program with its own routines. The signer answers at most N requests. -/
noncomputable section
namespace Fips204.Derived.Hops
open Common Function
variable {Q Q' Tok Tok' : Type} {A : Q → Type} {A' : Q' → Type} {N : ℕ}

/-- The 64 bytes of mu, rho' or rho''. -/
abbrev Name := Fin 64 → Fin 256
structure Ops (Q : Type) (A : Q → Type) (N : ℕ) (Tok : Type) where
  (ask look : Bytes → Prog Q A Long) (start : Prog Q A (Rho × Tok))
  (opn : Fin N → Name → Prog Q A Tok) (cell : Tok → ℕ → Prog Q A Long)
/-- The key with the answer that holds tr, if KeyGen ended, and the log of requests. -/
abbrev St := Option (Core × Long) × List (Bytes × Option Bytes)
abbrev Key := Bytes × Vector R 6
abbrev Reply : Bytes ⊕ Bytes → Type := Two (fun _ => Long) fun _ => Option Bytes

variable (strong : Option Bool) (full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (o : Ops Q A N Tok)
def shownKey (c : Core) : Key := (c.pk, if full then c.t0 else Vector.replicate 6 (Vector.replicate 256 0))
def firstN : Prog Q A (Key × St) := o.start >>= fun x => each 11 (fun r => o.cell x.2 r) >>= fun es =>
  (coreOf G b x.1 es).elim (pure (([], Vector.replicate 6 (Vector.replicate 256 0)), none, [])) fun c =>
    o.look c.pk >>= fun t => pure (shownKey full c, some (c, t), [])
def signN (c : Core) (t : Long) (j : Fin N) (M : Bytes) : Prog Q A (Option Bytes) :=
  o.look (first t 64 ++ M) >>= fun om => o.opn j (bytesAt 0 64 om) >>= fun tok =>
    attemptsN b o.look (o.cell tok) c.A ((modq c.s1).map ntt) ((modq c.s2).map ntt) ((modq c.t0).map ntt) (first om 64)
      b.tries 0 >>= fun r => pure (r.map fun v => sigEncode ml65 v.1 (centre v.2.1) v.2.2)
def answerN (s : St) (M : Bytes) : Prog Q A (Option Bytes) :=
  s.1.elim (pure none) fun k => if h : s.2.length < N then signN b o k.1 k.2 ⟨_, h⟩ M else pure none
def hostN : (x : Bytes ⊕ Bytes) → St → Prog Q A (Reply x × St)
  | .inl y, s => (·, s) <$> o.ask y
  | .inr M, s => (fun r => (r, s.1, (M, r) :: s.2)) <$> answerN b o s M
/-- The verdict. With strong = none it is the forger's own word on a message that was not sent. -/
def verdict (a : Bytes × Bytes) (log : List (Bytes × Option Bytes)) (v : Option Bool) : Prop :=
  strong.elim (a.2 = [1] ∧ a.1 ∉ log.map Prod.fst) fun strong =>
    v = some true ∧ if strong then (a.1, some a.2) ∉ log else a.1 ∉ log.map Prod.fst
open Classical in
def lastN (a : Bytes × Bytes) (s : St) : Prog Q A Bool := s.1.elim (pure false) fun k =>
  (fun v => decide (verdict strong a s.2 v)) <$>
    verifyP G b o.look k.1.pk a.1 a.2
def playN (B : RealForger) : Prog Q A Bool := Hop.play (firstN full G b o) (hostN b o) (lastN strong G b o) B

/-! ## Routines that stand for other routines -/
section Same
variable {n : ℕ} {α : Type}
theorem same_each {f f' : Fin n → Prog Q A α} (e : ∀ i, (f i).Same (f' i)) : (each n f).Same (each n f') := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (e 0).bind fun _ => (ih fun i => e i.succ).left _
theorem same_of_map {β γ : Type} {p : Prog Q A α} {p' : Prog Q A β} {f : α → β} (e : (f <$> p).Same p')
    {k : α → Prog Q A γ} {k' : β → Prog Q A γ} (e' : ∀ a, (k a).Same (k' (f a))) : (p >>= k).Same (p' >>= k') :=
  (Prog.Same.right p e').trans ((Prog.Same.of_eq (bind_map_left ..).symm).trans (e.left k'))
variable {b} (h : (x : Q) → Prog Q' A' (A x))
theorem attemptsN_same {pub : Bytes → Prog Q A Long} {pub' : Bytes → Prog Q' A' Long} {cell : ℕ → Prog Q A Long}
    {cell' : ℕ → Prog Q' A' Long} (e : ∀ y, ((pub y).via h).Same (pub' y)) (e' : ∀ i, ((cell i).via h).Same (cell' i))
    (M s1 s2 t0 mu) (n kappa : ℕ) :
    ((attemptsN b pub cell M s1 s2 t0 mu n kappa).via h).Same (attemptsN b pub' cell' M s1 s2 t0 mu n kappa) := by
  induction n generalizing kappa with
  | zero => exact .refl _
  | succ n ih =>
    simp only [attemptsN, attemptN, via_bind, via_each, via_pure]
    refine Prog.Same.bind ((same_each fun _ => e' _).bind fun _ => (e _).bind fun _ => (e _).left _) ?_
    rintro (_ | _ | a)
    exacts [.refl _, ih _, .refl _]
theorem verifyP_same {pub : Bytes → Prog Q A Long} {pub' : Bytes → Prog Q' A' Long}
    (e : ∀ y, ((pub y).via h).Same (pub' y)) (pk M s) : ((verifyP G b pub pk M s).via h).Same (verifyP G b pub' pk M s) := by
  simp only [verifyP, via_bind, via_pure]
  exact (e _).bind fun _ => (e _).bind fun _ => (e _).bind fun _ => (e _).left _
variable {o} {o' : Ops Q' A' N Tok'} (f : Tok → Tok')
/-- The routines o, read through h and with tokens read through f, are the routines o'. -/
structure Stands (o : Ops Q A N Tok) (o' : Ops Q' A' N Tok') : Prop where
  ask : ∀ y, ((o.ask y).via h).Same (o'.ask y)
  look : ∀ y, ((o.look y).via h).Same (o'.look y)
  start : (Prod.map id f <$> o.start.via h).Same o'.start
  opn : ∀ j mu, (f <$> (o.opn j mu).via h).Same (o'.opn j mu)
  cell : ∀ t i, ((o.cell t i).via h).Same (o'.cell (f t) i)
variable {h f}
theorem Stands.play (e : Stands h f o o') (b : Bound) (B : RealForger) :
    ((playN strong full G b o B).via h).Same (playN strong full G b o' B) := by
  rw [playN, Hop.via_play]
  refine Prog.Same.bind ?_ fun y => Prog.Same.bind (Prog.Same.serve_host _ (fun x s => ?_) _) fun r => ?_
  · simp only [firstN, via_bind, via_each]
    refine same_of_map e.start fun x => (same_each fun _ => e.cell _ _).bind fun es => ?_
    show Prog.Same _ ((coreOf G b x.1 es).elim _ _)
    cases coreOf G b x.1 es with
    | none => exact .refl _
    | some c => exact (Prog.Same.of_eq (via_bind ..)).trans ((e.look _).left _)
  · cases x with
    | inl y => exact (Prog.Same.of_eq (via_map ..)).trans ((e.ask y).map _)
    | inr M =>
      refine (Prog.Same.of_eq (via_map ..)).trans (Prog.Same.map ?_ _)
      obtain ⟨_ | k, log⟩ := s
      · exact .refl _
      simp only [answerN, Option.elim_some]
      split
      · simp only [signN, via_bind, via_pure]
        exact (e.look _).bind fun _ => same_of_map (e.opn _ _) fun t => (attemptsN_same h e.look (e.cell t) _ _ _ _ _ _ _).left _
      · exact .refl _
  · obtain ⟨a, _ | k, log⟩ := r
    · exact .refl _
    · exact (Prog.Same.of_eq (via_map ..)).trans ((verifyP_same G h e.look _ _ _).map _)
end Same

/-! ## Counts -/
section Counts
/-- No secret read has a point of such a length. -/
def Safe (y : Bytes) : Prop := y.length ≠ 34 ∧ y.length ≠ 66 ∧ y.length ≠ 128
variable {m : Q → Bool} {a c : ℕ} {o}
/-- A public read makes at most a marked calls, and none at a safe point. An opening makes at most c, and nothing else any. -/
structure Costs (m : Q → Bool) (a c : ℕ) (o : Ops Q A N Tok) : Prop where
  look : ∀ y, (o.look y).Calls m a
  safe : ∀ y, Safe y → (o.look y).Calls m 0
  start : o.start.Calls m 0
  opn : ∀ j mu, (o.opn j mu).Calls m c
  cell : ∀ t i, (o.cell t i).Calls m 0
theorem safe_of {y : Bytes} {n : ℕ} (h : y.length = n) (hn : n ≠ 34 ∧ n ≠ 66 ∧ n ≠ 128 := by decide) : Safe y := by
  subst h; exact hn
variable (e : Costs m a c o)
include e
theorem Costs.first : (firstN full G b o).Calls m 0 := by
  refine e.start.bind (b := 0) fun x => Prog.Calls.bind_le (b := 0) (.each fun _ => e.cell _ _) (fun es => ?_) (by simp)
  cases coreOf G b x.1 es with
  | none => trivial
  | some k => exact (e.safe _ (safe_of k.pk_length)).bind (b := 0) fun _ => trivial
theorem Costs.attempts (t : Tok) (M s1 s2 t0) {mu : Bytes} (hm : mu.length = 64) (n kappa : ℕ) :
    (attemptsN b o.look (o.cell t) M s1 s2 t0 mu n kappa).Calls m 0 := by
  induction n generalizing kappa with
  | zero => trivial
  | succ n ih =>
    refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind_le (b := 0) (.each fun _ => e.cell _ _) (fun ms =>
      (e.safe _ (safe_of (commit_length hm _))).bind (b := 0) fun _ =>
        (e.safe _ (safe_of (length_first _ _))).bind (b := 0) fun _ => trivial) (by simp)) ?_
    rintro (_ | _ | x)
    exacts [trivial, ih _, trivial]
theorem Costs.answer (s : St) (M : Bytes) : (answerN b o s M).Calls m (if s.2.length < N then a + c else 0) := by
  obtain ⟨_ | k, log⟩ := s
  · trivial
  simp only [answerN, Option.elim_some]
  split
  swap
  · trivial
  refine (e.look _).bind fun om => (e.opn _ _).bind (b := 0) fun t => Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => trivial
  exact e.attempts b t _ _ _ _ (length_first _ _) _ _
theorem Costs.last (x : Bytes × Bytes) (s : St) : (lastN strong G b o x s).Calls m (2 * a) := by
  obtain ⟨_ | k, log⟩ := s
  · trivial
  refine Prog.Calls.map (Prog.Calls.bind_le (b := a + (a + 0)) (e.safe _ (safe_of k.1.pk_length)) (fun _ =>
    (e.look _).bind fun _ => (e.look _).bind fun _ => Prog.Calls.bind (a := 0) (b := 0) (e.safe _ (safe_of (n := 832) ?_))
      fun _ => trivial) (by omega))
  rw [List.length_append, length_first, w1Encode_length]
theorem Costs.play (hask : ∀ y, (o.ask y).Calls m 0) (B : RealForger) :
    (playN strong full G b o B).Calls m (N * (a + c) + 2 * a) := by
  refine Prog.Calls.bind_le (b := N * (a + c) + 2 * a) (e.first full G b) (fun y => Prog.Calls.mono (calls_serve
    (fun s : St => (N - s.2.length) * (a + c)) (fun x s => ?_) (fun r => e.last strong G b r.1 r.2) _ _) ?_) (by omega)
  · cases x with
    | inl y => exact ⟨0, Nat.zero_le _, (hask y).map, leaves_map _ fun _ => by simp⟩
    | inr M =>
      have k : (if s.2.length < N then a + c else 0) + (N - (s.2.length + 1)) * (a + c) ≤ (N - s.2.length) * (a + c) := by
        split
        · rw [show N - s.2.length = N - (s.2.length + 1) + 1 by omega, add_mul, one_mul, add_comm]
        · rw [show N - (s.2.length + 1) = N - s.2.length by omega, zero_add]
      exact ⟨_, (Nat.le_add_right _ _).trans k, (e.answer b s M).map, leaves_map _ fun _ => k⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
end Counts

/-! ## Places that are read once -/
section Once
variable {ι β α γ : Type} (tag : ι → ℕ × Option ℕ) {o : Ops (Q ⊕ ι) (Two A fun _ => β) N Tok}
/-- The places with the tag (h, none) serve the token number h, and those with the tag (h, some i) its cell i. -/
structure Slots (o : Ops (Q ⊕ ι) (Two A fun _ => β) N Tok) : Prop where
  ask : ∀ y, Once (o.ask y) ∅
  look : ∀ y, Once (o.look y) ∅
  start : Once o.start (tag ⁻¹' {(0, none)}) ∧
    Leaves (fun x => ∀ i < 65536, Once (o.cell x.2 i) (tag ⁻¹' {(0, some i)})) o.start
  opn : ∀ (j : Fin N) mu, Once (o.opn j mu) (tag ⁻¹' {((j : ℕ) + 1, none)}) ∧
    Leaves (fun t => ∀ i < 65536, Once (o.cell t i) (tag ⁻¹' {((j : ℕ) + 1, some i)})) (o.opn j mu)
/-- The cells of token h from number i on. -/
def onward (h i : ℕ) : Set ι := {x | ∃ j, i ≤ j ∧ tag x = (h, some j)}
variable {tag}
theorem once_each {g : ℕ → Prog (Q ⊕ ι) (Two A fun _ => β) α} {h : ℕ} (n i : ℕ)
    (hg : ∀ j < i + n, Once (g j) (tag ⁻¹' {(h, some j)})) {k : (Fin n → α) → Prog (Q ⊕ ι) (Two A fun _ => β) γ}
    (hk : ∀ v, Once (k v) (onward tag h (i + n))) : Once (each n (fun r => g (i + r)) >>= k) (onward tag h i) := by
  induction n generalizing i with
  | zero => exact hk _
  | succ n ih =>
    have e : (fun r : Fin n => g (i + (r.succ : ℕ))) = fun r : Fin n => g (i + 1 + r) :=
      funext fun r => by rw [Fin.val_succ, Nat.add_right_comm, Nat.add_assoc]
    rw [each_succ, e]
    simp only [Prog.bind_eq, Prog.bind_assoc, Prog.pure_eq, Prog.bind_ret_left]
    refine (hg i (by omega)).seq (fun x hx => ⟨i, le_rfl, hx⟩) fun a =>
      (ih (i + 1) (fun j hj => hg j (by omega)) fun v => by rw [Nat.add_right_comm, Nat.add_assoc]; exact hk _).mono ?_
    rintro x ⟨j, hj, hx⟩
    exact ⟨⟨j, by omega, hx⟩, fun hx' => by have := hx.symm.trans hx'; simp at this; omega⟩
variable (e : Slots tag o)
include e
theorem Slots.attempts {cell : ℕ → Prog (Q ⊕ ι) (Two A fun _ => β) Long} {h : ℕ}
    (hc : ∀ i < 65536, Once (cell i) (tag ⁻¹' {(h, some i)})) (M s1 s2 t0 mu) (n kappa : ℕ) (hn : kappa + 5 * n ≤ 65536) :
    Once (attemptsN b o.look cell M s1 s2 t0 mu n kappa) (onward tag h kappa) := by
  induction n generalizing kappa with
  | zero => trivial
  | succ n ih =>
    simp only [attemptsN, attemptN, Prog.bind_eq, Prog.bind_assoc, Prog.pure_eq, Prog.bind_ret_left]
    refine once_each 5 kappa (fun j hj => hc j (by omega)) fun ms => (e.look _).free fun _ => (e.look _).free fun oc => ?_
    rcases (ballOf b oc).bind _ with _ | _ | x
    exacts [trivial, ih _ (by show kappa + 5 + _ ≤ _; omega), trivial]
theorem Slots.play (hb : b.tries ≤ 13107) (B : RealForger) : Once (playN strong full G b o B) Set.univ := by
  have row (h : ℕ) : onward tag h 0 ⊆ {x | (tag x).1 = h} \ tag ⁻¹' {(h, none)} := by
    rintro x ⟨j, -, hx⟩
    exact ⟨congrArg Prod.fst hx, fun hx' => by have := hx.symm.trans hx'; simp at this⟩
  refine Once.bind (S := {x | (tag x).1 = 0}) ?_ (Set.subset_univ _) (Leaves.imp' (P := fun y : Key × St => y.2.2 = []) ?_ fun y hy =>
    (Once.serve (fun s : St => {x | s.2.length < (tag x).1}) (fun x s => ?_) (fun r => ?_) _ _).mono ?_)
  · refine e.start.1.bind (fun x hx => congrArg Prod.fst hx) (e.start.2.imp' fun x hx => Once.mono ?_ (row 0))
    simpa only [Nat.zero_add] using once_each (g := o.cell x.2) 11 0 (fun j hj => hx j (by omega)) fun es => by
      cases coreOf G b x.1 es with
      | none => trivial
      | some c => exact (e.look _).free fun _ => trivial
  · refine leaves_bind _ fun x => leaves_bind _ fun es => ?_
    cases coreOf G b x.1 es with
    | none => exact rfl
    | some c => exact leaves_bind _ fun _ => rfl
  · cases x with
    | inl y => exact ⟨∅, Set.empty_subset _, (e.ask y).map _, leaves_map _ fun _ => by simp⟩
    | inr M =>
      refine ⟨{x | (tag x).1 = s.2.length + 1}, fun x hx => by simp at hx ⊢; omega, Once.map ?_ _,
        leaves_map _ fun _ x hx => by simp at hx ⊢; omega⟩
      obtain ⟨_ | k, log⟩ := s
      · trivial
      simp only [answerN, Option.elim_some]
      split
      swap
      · trivial
      refine (e.look _).free fun om => (e.opn _ _).1.bind (fun x hx => congrArg Prod.fst hx)
        ((e.opn _ _).2.imp' fun t ht => Once.mono (Once.seq (e.attempts b ht _ _ _ _ _ _ 0 (by omega)) subset_rfl
          fun _ => trivial) (row _))
  · obtain ⟨a, _ | k, log⟩ := r
    · trivial
    · refine Once.map ?_ _
      unfold verifyP
      exact (e.look _).free fun _ => (e.look _).free fun _ => (e.look _).free fun _ => (e.look _).free fun _ => trivial
  · intro x hx
    simp only [hy, List.length_nil, Set.mem_ofPred_eq] at hx
    exact ⟨trivial, hx.ne'⟩
end Once

end Fips204.Derived.Hops
