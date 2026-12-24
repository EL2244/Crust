import Nunatak.Engine.Proof.Posterior.Views
/-! # The box without its table

A host that answers the questions to the box without the table: the first answer and each half are uniform on their shapes,
and the signing fields come from their law given the view. In the form that keeps, it draws all hidden values of a name
when its batch joins and stores them as a *copy*. The table, given what this host showed, is uniform among the tables that
pass the test of each name (`Test`): the copy, if there is one, and else the view. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws
open scoped ENNReal
variable {F : Field₂} {M : EtaMac}
attribute [local instance] sidEq

/-- The hidden values of the names that joined, in the form that keeps. -/
abbrev Copies (M : EtaMac) := Sid → Option (Omega M)
/-- The pieces of nonces that the copies hold. -/
def copyNonces (cp : Copies M) : Sid → Fin cap → NoncePiece := fun s n => ((cp s).map fun ω => ω.1.nonce n).getD 0
section
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
/-- The law of the first answer. -/
def firstLaw (A : Mat) (D : Known F M) : PMF (Tags M × ((s : Side) → Halves s)) :=
  (unif (Tags M × ((s : Side) → Halves s))).map fun x => ((D.setting A 0 0).shapeTags x.1, (D.setting A 0 0).shapeDealt x.2)
/-- The law of a half. -/
def halfLaw (A : Mat) (D : Known F M) (o : ℕ) : PMF (Opening .commit) :=
  (unif (Opening .commit)).map ((D.setting A 0 0).shapeOpening o)
end
/-- The tags and dealt halves in the view of a name. -/
def Book.seen (b : Book F M) (s : Sid) : Tags M × ((s : Side) → Halves s) :=
  ((b.view s).map fun V => (V.U, V.h)).getD (Classical.arbitrary _)
/-- The law of the hidden values of a batch that joins, given its view and the copies. -/
def keptLaw (A : Mat) (D : Known F M) (cp : Copies M) (g : ℕ → Vec 5 (ZMod 8)) (m t : List (Opening .commit))
    (y : Tags M × ((s : Side) → Halves s)) : PMF (Omega M) :=
  given (unif (Omega M)) fun ω => (D.setting A (copyNonces cp) g).Cons t m.length y.1 y.2 m (ω.toward D.i)
/-- The law of the signing fields of a batch that joins, at the opened values. -/
def freshLaw (A : Mat) (D : Known F M) (m t : List (Opening .commit)) (held : Sid → Fin cap → Option NoncePiece)
    (U : Tags M) : PMF (Fields M) :=
  (D.setting A (fun s n => (held s n).getD 0) 0).kernel ((D.setting A 0 0).gView m t) U ((D.setting A 0 0).wView m t)

/-- **The box without its table.** -/
def late (A : Mat) (keeps : Bool) : (x : Question F M) → Book F M × Copies M → PMF (x.Reply × (Book F M × Copies M))
  | .first D, u => (firstLaw A D).map fun y => (y, (u.1.note A (.first D) y, u.2))
  | .half D g m t o, u => (halfLaw A D o).map fun y => (y, (u.1.note A (.half D g m t o) y, u.2))
  | .join D g m t held, u =>
    if keeps then (keptLaw A D u.2 g m t (u.1.seen D.sid)).map fun ω =>
      (ω.1, (u.1.note A (.join D g m t held) ω.1, update u.2 D.sid (some ω)))
    else (freshLaw A D m t held (u.1.seen D.sid).1).map fun y => (y, (u.1.note A (.join D g m t held) y, u.2))
  | .free s, u =>
    if keeps then (unif (Omega M)).map fun ω => (ω.1, (u.1.note A (.free s) ω.1, update u.2 s (some ω)))
    else (unif (Fields M)).map fun y => (y, (u.1.note A (.free s) y, u.2))
  | .peek, u => (unif (Sid → Omega M)).map fun y => (y, (u.1.note A .peek y, u.2))

/-- The table gives the view. -/
def View.Cons (A : Mat) (V : View F M) (T : Sid → Omega M) : Prop :=
  (V.D.setting A (nonces T) V.gOld).Cons V.t V.m.length V.U V.h V.m ((T V.D.sid).toward V.D.i)
/-- The test of one name: the table holds the copy, if there is one, and else gives the view, if there is one. -/
def Test (A : Mat) (u : Book F M × Copies M) (s : Sid) (T : Sid → Omega M) : Prop :=
  match u.2 s with
  | some ω => T s = ω
  | none => ∀ V, u.1.view s = some V → V.Cons A T
/-- The table passes the test of each name. -/
def Passes (A : Mat) (u : Book F M × Copies M) (T : Sid → Omega M) : Prop := ∀ s, Test A u s T

/-- What holds of the host without its table while its book is not spoiled. -/
structure Sound (A : Mat) (keeps : Bool) (u : Book F M × Copies M) : Prop where
  views : ∀ s V, u.1.view s = some V → V.D.sid = s ∧ V.D.rq.plan.Ok ∧ V.m.length ≤ V.D.total ∧
    V.m.length ≤ V.t.length + 1 ∧ (u.1.out s ≠ none → V.m.length = V.D.total)
  ranked : ∃ rank, Ranked u.1.view rank
  met : ∃ T, Passes A u T
  opened : ∀ T, Passes A u T → ∀ s V, u.1.view s = some V → u.1.out s ≠ none → ∀ n : Fin cap, n.val < V.D.rq.plan.fresh →
    Nunatak.gOf (V.D.pieces s n (nonces T s n)) = V.opened A n
  copies : ∀ s, if keeps then (u.2 s).map (·.1) = u.1.out s else u.2 s = none

variable {A : Mat} {keeps : Bool} {u u' : Book F M × Copies M}

theorem note_spoiled (b : Book F M) (x : Question F M) (y : x.Reply) :
    (b.note A x y).spoiled ↔ b.spoiled ∨ ¬ InOrder A b x := by cases x <;> rfl

/-- The name that a question is about. -/
def Question.name : Question F M → Sid
  | .first D | .half D .. | .join D .. => D.sid
  | .free s => s
  | .peek => 0
theorem note_view_ne (b : Book F M) (x : Question F M) (y : x.Reply) {s : Sid} (hs : s ≠ x.name) :
    (b.note A x y).view s = b.view s := by
  cases x <;> simp only [Book.note, Question.name] at hs ⊢ <;> rw [update_of_ne hs]
theorem note_out_ne (b : Book F M) (x : Question F M) (y : x.Reply) {s : Sid} (hs : s ≠ x.name) :
    (b.note A x y).out s = b.out s := by
  cases x <;> simp only [Book.note, Question.name] at hs ⊢ <;> rw [update_of_ne hs]

theorem late_book {x : Question F M} {r} (hr : r ∈ (late A keeps x u).support) : r.2.1 = u.1.note A x r.1 := by
  cases x <;> simp only [late] at hr <;> (try split at hr) <;>
    (obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; rfl)

theorem test_none {s : Sid} (h : u.2 s = none) (T) : Test A u s T ↔ ∀ V, u.1.view s = some V → V.Cons A T := by
  unfold Test; rw [h]
theorem test_some {s : Sid} {ω} (h : u.2 s = some ω) (T) : Test A u s T ↔ T s = ω := by
  unfold Test; rw [h]
theorem test_view {s : Sid} {V} (h : u.2 s = none) (hv : u.1.view s = some V) (T) : Test A u s T ↔ V.Cons A T := by
  rw [test_none h, hv]; simp
theorem test_congr {s : Sid} (hv : u'.1.view s = u.1.view s) (hc : u'.2 s = u.2 s) (T) : Test A u' s T ↔ Test A u s T := by
  unfold Test; rw [hv, hc]

theorem Sound.copy_none (I : Sound A keeps u) {s : Sid} (h : u.1.out s = none) : u.2 s = none := by
  have := I.copies s
  cases keeps
  · simpa using this
  · simpa [h] using this

theorem Ranked.ne {view : Sid → Option (View F M)} {rank} (h : Ranked view rank) {s V} (hv : view s = some V) :
    ∀ x ∈ V.D.rq.plan.old, x.1 ≠ s := fun x hx e => by have := h s V hv x hx; rw [e] at this; omega

theorem setting_update (D : Known F M) (g) (T : Sid → Omega M) {j : Sid} (hj : ∀ x ∈ D.rq.plan.old, x.1 ≠ j) (ω) :
    D.setting A (nonces (update T j ω)) g = D.setting A (nonces T) g :=
  setting_congr A D g fun x hx => by simp [nonces, hj x hx]

theorem Sound.ignores (I : Sound A keeps u) {rank} (hr : Ranked u.1.view rank) (i j : Sid) (hij : i ≠ j)
    (h : rank i ≤ rank j) : Ignores (Test A u i) j := by
  intro T ω
  unfold Test
  split
  · rw [update_of_ne hij]
  · refine propext (forall₂_congr fun V hV => ?_)
    unfold View.Cons
    rw [setting_update V.D _ T (fun x hx e => by have := hr i V hV x hx; rw [e] at this; omega), (I.views i V hV).1,
      update_of_ne hij]

theorem mean_toward (i : Signer) (φ : Hidden M → ℝ≥0∞) :
    mean (unif (Omega M)) (fun ω => φ (ω.toward i)) = mean (unif (Hidden M)) φ := by
  rw [← map_toward i, mean_map]

theorem Sound.masses (hN : Setting.Next F M) (I : Sound A keeps u) :
    ∃ c : Sid → ℝ≥0∞, ∀ j T, mean (unif (Omega M)) (fun ω => ind (Test A u j (update T j ω))) = c j := by
  obtain ⟨rank, hr⟩ := I.ranked
  refine ⟨fun j => mean (unif (Omega M)) fun ω => ind (Test A u j (update (Classical.arbitrary _) j ω)), fun j T => ?_⟩
  cases hc : u.2 j with
  | some ω₀ => simp only [test_some hc, update_self]
  | none =>
    cases hv : u.1.view j with
    | none => simp only [test_none hc, hv]; simp
    | some V =>
      have hs := (I.views j V hv).1
      have key (T : Sid → Omega M) : mean (unif (Omega M)) (fun ω => ind (Test A u j (update T j ω))) =
          mass (V.D.setting A (nonces T) V.gOld) V.t V.U V.h V.m := by
        unfold mass
        rw [← mean_toward V.D.i]
        refine mean_congr _ fun ω _ => ind_congr ?_
        rw [test_view hc hv]
        unfold View.Cons
        rw [setting_update V.D _ T (hr.ne hv), hs, update_self]
      beta_reduce
      rw [key, key]
      exact mass_old hN A V.D (I.views j V hv).2.1 (hs ▸ hr.ne hv) _ _ _ _ _ _ _ (I.views j V hv).2.2.1

theorem Sound.ne (I : Sound A keeps u) : (unif (Sid → Omega M)).toOuterMeasure {T | Passes A u T} ≠ 0 := by
  obtain ⟨T, hT⟩ := I.met
  exact event_ne_zero_iff.2 ⟨T, hT, PMF.mem_support_uniformOfFintype T⟩

/-- The law of a value shown, given all tests. -/
theorem Sound.law (hN : Setting.Next F M) (I : Sound A keeps u) {rank} (hr : Ranked u.1.view rank) {Y : Type} (k : Sid)
    (f : (Sid → Omega M) → Y) (m : PMF Y) (hf : ∀ j, j ≠ k → rank k ≤ rank j → Ignores f j)
    (hk : ∀ T, (∀ j, rank j < rank k → Test A u j T) →
      (given (unif (Omega M)) fun ω => Test A u k (update T k ω)).map (fun ω => f (update T k ω)) = m) :
    (given (unif (Sid → Omega M)) (Passes A u)).map f = m := by
  obtain ⟨c, hc⟩ := I.masses hN
  exact law_shown redraws_unif rank (Test A u) c k f m (I.ignores hr) hc hf hk I.ne

/-- The tests after a step on the name `k`. -/
theorem passes_iff (k : Sid) {T} {Q : Prop} (hv : ∀ s, s ≠ k → u'.1.view s = u.1.view s) (hc : ∀ s, s ≠ k → u'.2 s = u.2 s)
    (hk : (∀ s, s ≠ k → Test A u s T) → (Test A u' k T ↔ Test A u k T ∧ Q)) : Passes A u' T ↔ Passes A u T ∧ Q := by
  constructor
  · intro h
    have h1 : ∀ s, s ≠ k → Test A u s T := fun s hs => (test_congr (hv s hs) (hc s hs) T).1 (h s)
    obtain ⟨a, b⟩ := (hk h1).1 (h k)
    exact ⟨fun s => if hs : s = k then hs ▸ a else h1 s hs, b⟩
  · rintro ⟨h, b⟩ s
    by_cases hs : s = k
    · exact hs ▸ (hk fun s _ => h s).2 ⟨h k, b⟩
    · exact (test_congr (hv s hs) (hc s hs) T).2 (h s)
end Nunatak.Engine.Posterior
