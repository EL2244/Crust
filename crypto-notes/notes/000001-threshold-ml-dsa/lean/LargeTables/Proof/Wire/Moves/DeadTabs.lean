import LargeTables.Proof.Wire.Moves.Sim

/-! # Tables that agree off the streams of dead bodies -/
noncomputable section
namespace LargeTables.Wire.Moves.Dead
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal coupled_seq coupled_maps coupled_binds)
open MoulinCores.Wire.Locks (Reads)
open scoped ENNReal

section General
variable {Z W : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} [AddCommGroup W]
theorem left_alone {α : Type} {A : Z → Prop} {q : Prog Z V α} (h : Reads A q) {T : Tab V} :
    ∀ r ∈ (lawWith (ro ν) q T).support, ∀ z, ¬ A z → r.2 z = T z := by
  induction q generalizing T with
  | ret a => intro r hr z _; rw [mem_lawWith_pure.1 hr]
  | draw l k ih =>
    intro r hr z n
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b) r hr z n
  | ask y k ih =>
    intro r hr z n
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [ih b.1 (h.2 _) r hr z n, (mem_ro _ hb).1, update_of_ne (show z ≠ y from fun e => n (e ▸ h.1))]
/-- Reads at distinct points, where those that meet D are new on both sides and move by d. -/
theorem each_shift {n : ℕ} (z : Fin n → Z) (inj : Injective z) (D : Fin n → Prop) (d : Fin n → W) (rd : Fin n → Prog Z V W)
    (one : ∀ i (T T' : Tab V), (if D i then T (z i) = none ∧ T' (z i) = none else T (z i) = T' (z i)) →
      Coupled (fun r r' => r'.1 = r.1 + d i ∧ (∀ c ≠ z i, r.2 c = T c ∧ r'.2 c = T' c) ∧ (¬ D i → r.2 (z i) = r'.2 (z i))) 1 0
        (lawWith (ro ν) (rd i) T) (lawWith (ro ν) (rd i) T')) (T T' : Tab V)
    (h : ∀ i, if D i then T (z i) = none ∧ T' (z i) = none else T (z i) = T' (z i)) :
    Coupled (fun r r' => (∀ i, r'.1 i = r.1 i + d i) ∧ (∀ c, (∀ i, c ≠ z i) → r.2 c = T c ∧ r'.2 c = T' c) ∧ ∀ i, ¬ D i → r.2 (z i) = r'.2 (z i)) 1 0
      (lawWith (ro ν) (each n rd) T) (lawWith (ro ν) (each n rd) T') := by
  induction n generalizing T T' with
  | zero => exact Coupled.pure ⟨fun i => i.elim0, fun _ _ => ⟨rfl, rfl⟩, fun i => i.elim0⟩
  | succ n ih =>
    rw [each, lawWith_seq, lawWith_seq]
    refine coupled_seq (one 0 T T' (h 0)) ?_
    rintro ⟨a, K⟩ ⟨a', K'⟩ ⟨e, off, same⟩
    have ne (i : Fin n) : z i.succ ≠ z 0 := fun c => Fin.succ_ne_zero i (inj c)
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (ih (fun i => z i.succ) (inj.comp (Fin.succ_injective _)) (fun i => D i.succ) (fun i => d i.succ) (fun i => rd i.succ)
      (fun i => one i.succ) K K' fun i => ?_) ?_
    · have := h i.succ
      rwa [← (off _ (ne i)).1, ← (off _ (ne i)).2] at this
    rintro ⟨b, L⟩ ⟨b', L'⟩ ⟨e', off', same'⟩
    refine Coupled.pure ⟨fun i => ?_, fun c hc => ?_, fun i hi => ?_⟩
    · cases i using Fin.cases with
      | zero => exact e
      | succ i => exact e' i
    · have a₁ := off' c fun i => hc i.succ
      have a₂ := off c (hc 0)
      exact ⟨a₁.1.trans a₂.1, a₁.2.trans a₂.2⟩
    · cases i using Fin.cases with
      | zero =>
        have a₁ := off' (z 0) fun i => (ne i).symm
        exact a₁.1.trans ((same hi).trans a₁.2.symm)
      | succ i => exact same' i hi
end General

variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B B' : Rec R} {U U' : Set (KeyAt p)} {T T' : Cells R}
/-- The stream of a body that was sent after a position that passes. -/
def Gone (B : Rec R) (c : Cell R) : Prop :=
  ∃ v i j J, c = .spot (.body v i j) ∧ j ∈ B.who (.release v) ∧ B.bases v.list = some J ∧ ∃ k < i.val, J.Passes v k
/-- If the cell is the stream of a body, the body was sent or all its keys are open. -/
def Marked (B : Rec R) (U : Set (KeyAt p)) (c : Cell R) : Prop :=
  ∀ v i j, c = .spot (.body v i j) → j ∈ B.who (.release v) ∨ ∀ k ∈ (Spot.body v i j).keys, k ∈ U
structure Tabs (B : Rec R) (U : Set (KeyAt p)) (T T' : Cells R) : Prop where
  off : ∀ c, ¬ Gone B c → T c = T' c
  drawn : ∀ c, T' c ≠ none → Marked B U c
/-- The record has grown. -/
def Later (B B' : Rec R) : Prop := (∀ l j, j ∈ B.who l → j ∈ B'.who l) ∧ ∀ l J, B.bases l = some J → B'.bases l = some J
theorem Gone.mono {c} (h : Gone B c) (l : Later B B') : Gone B' c :=
  let ⟨v, i, j, J, e, a, b, k⟩ := h; ⟨v, i, j, J, e, l.1 _ _ a, l.2 _ _ b, k⟩
theorem Marked.mono {c} (h : Marked B U c) (l : Later B B') (u : U ⊆ U') : Marked B' U' c :=
  fun v i j e => (h v i j e).imp (l.1 _ _) fun a k m => u (a k m)
theorem Tabs.mono (h : Tabs B U T T') (l : Later B B') (u : U ⊆ U') : Tabs B' U' T T' :=
  ⟨fun c n => h.off c fun g => n (g.mono l), fun c n => (h.drawn c n).mono l u⟩
theorem Tabs.reads {α : Type} (h : Tabs B U T T') {q : OnCells R α} (r : Reads (fun c => ¬ Gone B c ∧ Marked B U c) q) :
    Coupled (fun x x' => x.1 = x'.1 ∧ Tabs B U x.2 x'.2) 1 0 (law q T) (law q T') := by
  refine (Thin.same_on r fun c a => h.off c a.1).mono ?_ le_rfl le_rfl
  rintro x x' ⟨⟨e, a, b⟩, m⟩
  have b' := left_alone r x' m
  refine ⟨e, fun c n => ?_, fun c n => ?_⟩
  · by_cases k : ¬ Gone B c ∧ Marked B U c
    · exact a c k
    · rw [b c k, b' c k]; exact h.off c n
  · by_cases k : ¬ Gone B c ∧ Marked B U c
    · exact k.2
    · exact h.drawn c (b' c k ▸ n)
/-- The cell is no stream of a body. -/
def NoBody (c : Cell R) : Prop := ∀ v i j, c ≠ .spot (.body v i j)
theorem NoBody.safe {c} (h : NoBody c) : ¬ Gone B c ∧ Marked B U c :=
  ⟨fun ⟨v, i, j, _, e, _⟩ => h v i j e, fun v i j e => (h v i j e).elim⟩
theorem reads_mono {Z α : Type} {V : Z → Type} {A A' : Z → Prop} (i : ∀ z, A z → A' z) {q : Prog Z V α} (h : Reads A q) : Reads A' q := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨i z h.1, fun v => ih v (h.2 v)⟩
theorem Tabs.plain {α : Type} (h : Tabs B U T T') {q : OnCells R α} (r : Reads NoBody q) :
    Coupled (fun x x' => x.1 = x'.1 ∧ Tabs B U x.2 x'.2) 1 0 (law q T) (law q T') := h.reads (reads_mono (fun _ a => a.safe) r)
theorem later_sent {j l J chals} (a : B.Allows C (.send j l J chals)) : Later B (B.sent C j l J chals) := by
  refine ⟨fun l' j' m => Rare.mem_who.2 (.inl m), fun l' J' e => ?_⟩
  cases l with
  | list l =>
    show update B.bases l (some J) l' = some J'
    rw [update_apply]; split_ifs with c
    · subst c; rcases a.2.2.2.2.2.2.2.2.2 with x | x <;> rw [x] at e
      · cases e
      · exact e
    · exact e
  | _ => exact e

/-- A call of Hash reads no dead stream. -/
theorem reads_allTrue (l : List (KeyAt p × R.K)) : Reads NoBody (allTrue l) := by
  induction l with
  | nil => trivial
  | cons g l ih => exact ⟨fun _ _ _ => nofun, fun _ => ih.bind fun _ => trivial⟩
theorem reads_hash {S : Side R} (g : Good C B S.opened) (z : Hash R) :
    Reads (fun c => ¬ Gone B c ∧ Marked B S.opened c) (second C C' (.hash z) S) := by
  have plain : Reads (fun c => ¬ Gone B c ∧ Marked B S.opened c) (cell (.table (.hash z))) := ⟨NoBody.safe fun _ _ _ => nofun, fun _ => trivial⟩
  simp only [second]
  split_ifs with sh
  swap; exact plain.map _
  split
  · exact plain.map _
  rename_i none
  refine (reads_mono (fun _ a => a.safe) (reads_allTrue _)).bind fun b => ?_
  split_ifs
  swap; exact plain.map _
  refine Reads.map _ ⟨?_, fun _ => trivial⟩
  have all := List.find?_eq_none.1 none
  rcases z with _ | _ | ⟨v, i, j, k⟩
  · exact NoBody.safe fun _ _ _ => nofun
  · exact NoBody.safe fun _ _ _ => nofun
  have next (n : ℕ) (hn : n < i.val) : (⟨.next, home v n, n, j⟩ : KeyAt p) ∈ S.opened := by
    have len : n < k.2.length := (show k.2.length = i from sh) ▸ hn
    simpa using all (⟨.next, home v n, n, j⟩, k.2[n]) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(k.2[n], n), List.mem_zipIdx_iff_getElem?.2 (by simp [len]), rfl⟩))
  refine ⟨fun ⟨v', i', j', J, e, _, b, n, hn, ps⟩ => ?_, fun v' i' j' e => .inr fun c m => ?_⟩
  · cases e; exact g.dead b ps j (next n hn)
  · cases e
    rcases List.mem_cons.1 m with rfl | m
    · simpa using all _ List.mem_cons_self
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 m
      exact next n (List.mem_range.1 hn)

end LargeTables.Wire.Moves.Dead
