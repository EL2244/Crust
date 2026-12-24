import Aggregate.Statement.QuantumBuilt
import Quantum.Extract.Proof.Exact
import Quantum.Extract.Proof.CellsSlot
/-! # The named program keeps the counts, and its databases stay small -/
noncomputable section
namespace Aggregate.Quantum
open Classical Common Function _root_.Quantum Matrix
open _root_.Quantum.Extract (DB onDB onOwn part look measuring empty Within Thin)
variable {C V W : Type} [Fintype C] [LinearOrder C] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W] {K : ℕ}
  {Q α β : Type} {A : Q → Type}

/-- A program with plain layers alone has no other layer. -/
theorem Counts.spends {p : Program C V W K Q A α} {q d n : ℕ} (hp : Counts p q d n) (ok : Prog Q A V → Prop) (t e : ℕ) :
    Spends ok p q d n t e := by
  induction p generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b ⟨hp.1 b, hp.2 b hb⟩
  | ask x k ih => exact ⟨hp.2.1, fun r => ih r ⟨hp.1 r, hp.2.2 r⟩⟩
  | act m op k ih => exact ⟨hp.2.1.trans (Extract.one_eq _ _), fun i => ih i ⟨hp.1 i, hp.2.2 i⟩⟩
  | layer l f k ih =>
    rw [Spends, if_pos (funext hp.1.1)]
    exact ⟨hp.2.2.1, hp.2.2.2.1, ih ⟨hp.1.2, hp.2.2.2.2⟩⟩
theorem spends_of_counts {p : Program C V W K Q A α} {q d n : ℕ} (hp : Counts p q d n) : Spends ⊥ p q d n 0 0 := hp.spends _ 0 0
variable (out : α → (C → Option V) → DB C V → β) {ok : Prog Q A V → Prop} {p : Program C V W K Q A α} {q d n t e : ℕ}
/-- The named program keeps the other layers, and makes no query of the hash. -/
theorem caps_named (hp : Spends ok p q d n t e) (R : C → Option V) (L : Finset C) :
    (named out p R L).Caps (fun _ => false) ok t e 0 := by
  induction p generalizing q d n t e R L with
  | ret a => exact Extract.caps_measuring ((Extract.find_keeps id).trans (Extract.one_eq _ _)) fun _ => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) R L
  | ask x k ih =>
    cases x with
    | inl x => exact ⟨le_rfl, fun r => ih r (hp.2 r) R L⟩
    | inr c => exact Extract.caps_measuring ((Extract.look_keeps L c).trans (Extract.one_eq _ _)) fun v => ih _ (hp.2 _) _ _
  | act m op k ih => exact ⟨(Extract.onOwn_keeps (hp.1.trans (Extract.one_eq _ _))).trans (Extract.one_eq _ _), fun i => ih i (hp.2 i) R L⟩
  | layer l f k ih =>
    rw [Spends] at hp
    rw [named]
    split_ifs at hp ⊢
    · exact ⟨(Fin.sum_univ_one _).trans ((Extract.query_keeps l _ L).trans (Extract.one_eq _ _)), fun _ => ih hp.2.2 R L⟩
    · exact ⟨fun x => (hp.1 x).1, hp.2.1, hp.2.2.1, ih hp.2.2.2 R L⟩
theorem thin_of_le {m N : ℕ} (hp : Spends ok p q d n t e) (R : C → Option V) (L : Finset C) {φ : (dbRegs C V W K).Basis → ℂ}
    (u : Within m φ) (le : m + q + n ≤ N) : Thin N (named out p R L) φ := by
  induction p generalizing q d n t e m R L φ with
  | ret a => exact ⟨u.mono (by omega), fun _ => (u.part _).mono (by omega)⟩
  | draw p k ih => exact fun b hb => ih b (hp b hb) R L u le
  | ask x k ih =>
    cases x with
    | inl x => exact ⟨u.mono (by omega), fun r => ih r (hp.2 r) R L u le⟩
    | inr c =>
      have : 1 ≤ n := hp.1
      exact ⟨u.mono (by omega), fun i => ih _ (hp.2 _) _ _ (u.look L c _) (by simp; omega)⟩
  | act m' op k ih =>
    exact ⟨u.mono (by omega), fun i => ih i (hp.2 i) R L (((Extract.sparse C Unit Q V A _ φ m L).2 u).2.2.2.1 _) le⟩
  | layer l f k ih =>
    rw [Spends] at hp
    rw [named]
    split_ifs at hp ⊢
    · have := hp.1
      exact ⟨u.mono (by omega), fun _ => ih hp.2.2 R L (u.query L l _) (by omega)⟩
    · exact ⟨u.mono (by omega), fun v => ih hp.2.2.2 R L (((Extract.sparse C Unit Q V A _ _ _ L).2 u).2.2.2.2 _ _) le⟩
/-- From databases of at most m entries, the run reaches databases of at most m + q + n entries. -/
theorem thin_named (hp : Spends ok p q d n t e) (R : C → Option V) (L : Finset C) (m : ℕ) (φ : (dbRegs C V W K).Basis → ℂ)
    (u : Within m φ) : Thin (m + q + n) (named out p R L) φ := thin_of_le out hp R L u le_rfl
theorem within_empty (ψ : (regs C V W K).Basis → ℂ) : Within 0 (empty (C := C) (Y := V) ψ) :=
  (Extract.sparse C Unit Empty V (fun _ => Unit) _ 0 0 ∅).1 ψ
/-- From the empty database, the run reaches databases of at most q + n entries. -/
theorem thin_named_empty (hp : Spends ok p q d n t e) (R : C → Option V) (L : Finset C) (ψ : (regs C V W K).Basis → ℂ) :
    Thin (q + n) (named out p R L) (empty ψ) := thin_of_le out hp R L (within_empty ψ) (by omega)
theorem calls_measuring {S : Regs} {B : Type} [Fintype B] [Nonempty B] {op : B → Matrix S.Basis S.Basis ℂ}
    {k : B → Tree S Q A β} {o : Q → Bool} {m : ℕ} (hk : ∀ b, Law.Calls o (k b).skel m) : Law.Calls o (measuring op k).skel m :=
  fun _ _ => hk _
/-- The named program makes the other classical calls of the program, and no more. -/
theorem calls_named {o : Q → Bool} {m : ℕ} (hp : Law.Calls (Sum.elim o fun _ => false) p.skel m) (R : C → Option V)
    (L : Finset C) : Law.Calls o (named out p R L).skel m := by
  induction p generalizing m R L with
  | ret a => exact calls_measuring fun _ => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) R L
  | ask x k ih =>
    cases x with
    | inl x => exact ⟨hp.1, fun r => ih r (hp.2 r) R L⟩
    | inr c => exact calls_measuring fun v => ih _ (hp.2 _) _ _
  | act m' op k ih => exact fun i hi => ih i (hp i hi) R L
  | layer l f k ih =>
    rw [named]
    split_ifs
    · exact fun _ _ => ih hp R L
    · exact ih hp R L

/-! ## A verifier after the program -/
omit [LinearOrder C] [Inhabited V] in
theorem counts_after {γ : Type} {p : Prog C (fun _ => V) γ} {k : γ → Program C V W K Q A α} {q d n v : ℕ}
    (hp : p.Calls (fun _ => true) v) (hk : ∀ b, Counts (k b) q d n) : Counts (after (p.via query) k) q d (n + v) := by
  induction p generalizing v with
  | ret b => exact ⟨(hk b).1, (hk b).2.mono (fun _ => id) le_rfl le_rfl (Nat.le_add_right _ _)⟩
  | draw p f ih => exact ⟨fun b => (ih b (hp b)).1, fun b _ => (ih b (hp b)).2⟩
  | ask c f ih =>
    have one : 1 ≤ v := hp.1
    refine ⟨fun r => (ih r (hp.2 r)).1, one.trans (Nat.le_add_left _ _), fun r => ?_⟩
    exact (ih r (hp.2 r)).2.mono (fun _ => id) le_rfl le_rfl (show n + (v - 1) ≤ n + v - 1 by omega)
omit [LinearOrder C] [Inhabited V] in
theorem plain_after {γ : Type} (p : Prog C (fun _ => V) γ) {k : γ → Program C V W K Q A α} (hk : ∀ b, Plain (k b)) :
    Plain (after (p.via query) k) := by
  induction p with
  | ret b => exact hk b
  | draw p f ih => exact ih
  | ask c f ih => exact ih
omit [LinearOrder C] [Inhabited V] in
theorem plain_andThen (fin : α → Prog C (fun _ => V) β) {t : Program C V W K Q A α} (ht : Plain t) : Plain (andThen fin t) := by
  induction t with
  | ret a => exact plain_after (fin a) fun _ => trivial
  | draw p k ih => exact fun b => ih b (ht b)
  | ask x k ih => exact fun r => ih r (ht r)
  | act m op k ih => exact fun i => ih i (ht i)
  | layer l f k ih => exact ⟨ht.1, ih ht.2⟩
omit [LinearOrder C] [Inhabited V] in
/-- A last step of at most v calls adds v to the classical calls. -/
theorem Counts.andThen {fin : α → Prog C (fun _ => V) β} {v : ℕ} (hf : ∀ a, (fin a).Calls (fun _ => true) v)
    {t : Program C V W K Q A α} {q d n : ℕ} (ht : Counts t q d n) : Counts (andThen fin t) q d (n + v) := by
  induction t generalizing q d n with
  | ret a => exact counts_after (hf a) fun _ => ⟨trivial, trivial⟩
  | draw p k ih =>
    refine ⟨fun b => ?_, fun b hb => (ih b ⟨ht.1 b, ht.2 b hb⟩).2⟩
    exact plain_andThen fin (ht.1 b)
  | ask x k ih =>
    refine ⟨fun r => (ih r ⟨ht.1 r, ht.2.2 r⟩).1, ht.2.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    exact (ih r ⟨ht.1 r, ht.2.2 r⟩).2.mono (fun _ => id) le_rfl le_rfl (by have := ht.2.1; omega)
  | act m op k ih => exact ⟨fun i => (ih i ⟨ht.1 i, ht.2.2 i⟩).1, ht.2.1, fun i => (ih i ⟨ht.1 i, ht.2.2 i⟩).2⟩
  | layer l f k ih =>
    have := ih ⟨ht.1.2, ht.2.2.2.2⟩
    exact ⟨⟨ht.1.1, this.1⟩, ht.2.1, ht.2.2.1, ht.2.2.2.1, this.2⟩

end Aggregate.Quantum
