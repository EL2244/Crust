import Refine.Frazil.Proof.Tables.Scripts
/-! # Scripts keep what their gates keep -/
noncomputable section
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Result Rust frazil Classical
open frazil.tables (Table Value)
variable {C B α β ι : Type} {I : C → Prop}

theorem bind_ok_congr {x : Result α} {k k' : α → Result β} (h : ∀ a, x = ok a → k a = k' a) : x >>= k = x >>= k' := by
  induction x using Result.cases with
  | ret a => simpa using h a rfl
  | vis e c => rw [bind_tc_vis, bind_tc_vis]; congr 1; funext o; cases e; exact o.elim
  | div => simp
/-- A fact on what the script gives joins the relation, if the relation carries it over. -/
theorem Sim.also {x : Result α} {y : Result β} {R : α → β → Prop} (h : Sim x y R) (P : α → Prop) (Q : β → Prop)
    (link : ∀ a s, R a s → (P a ↔ Q s)) (hy : ∀ s, y = ok s → Q s) : Sim x y fun a s => R a s ∧ Q s := by
  intro γ k k' hk
  have hx : ∀ a, x = ok a → P a := fun a e => by
    have := h Prop (fun a => ok (P a)) (fun s => ok (Q s)) fun a s r => by rw [propext (link a s r)]
    rw [e, bind_tc_ok] at this
    obtain ⟨s, e1, e2⟩ := bind_inv this.symm
    have : Q s = P a := by simpa using e2
    exact this ▸ hy s e1
  have e := h γ (fun a => if P a then k a else div) (fun s => if Q s then k' s else div) fun a s r => by
    by_cases q : Q s
    · rw [if_pos q, if_pos ((link a s r).2 q), hk a s ⟨r, q⟩]
    · rw [if_neg q, if_neg (mt (link a s r).1 q)]
  rw [bind_ok_congr (k := k) fun a e => (if_pos (hx a e)).symm, e]
  exact bind_ok_congr fun s e => if_pos (hy s e)

/-- The calls keep I. -/
structure Keeps (I : C → Prop) (m : StateT C Result α) : Prop where
  out : ∀ c, I c → ∀ s, m c = ok s → I s.2
namespace Keeps
theorem pure (a : α) : Keeps I (pure a) := ⟨fun c h s e => by
  obtain rfl : (a, c) = s := by simpa [run_pure] using e
  exact h⟩
theorem bind {m : StateT C Result α} {f : α → StateT C Result β} (h : Keeps I m) (k : ∀ a, Keeps I (f a)) : Keeps I (m >>= f) :=
  ⟨fun c i s e => let ⟨r, e1, e2⟩ := bind_inv (x := m c) e; (k r.1).out r.2 (h.out c i r e1) s e2⟩
theorem map {m : StateT C Result α} (f : α → β) (h : Keeps I m) : Keeps I (f <$> m) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => pure _
theorem ite {c : Prop} [Decidable c] {m m' : StateT C Result α} (h : Keeps I m) (h' : Keeps I m') : Keeps I (if c then m else m') := by
  split <;> assumption
theorem foldlM (l : List ι) {f : α → ι → StateT C Result α} (h : ∀ a i, Keeps I (f a i)) (a : α) : Keeps I (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact pure _
  | cons i l ih => rw [List.foldlM_cons]; exact (h a i).bind ih
theorem mapM (l : List ι) {f : ι → StateT C Result α} (h : ∀ i, Keeps I (f i)) : Keeps I (l.mapM f) := by
  rw [mapM_eq]; exact foldlM l (fun _ i => (h i).map _) _
theorem forM (l : List ι) {f : ι → StateT C Result PUnit} (h : ∀ i, Keeps I (f i)) : Keeps I (l.forM f) := by
  induction l with
  | nil => exact pure _
  | cons i l ih => exact (h i).bind fun _ => ih
/-- Calls that agree where I holds. -/
theorem bind_congr {m : StateT C Result α} {f g : α → StateT C Result β} (h : Keeps I m) (k : ∀ a c, I c → f a c = g a c) {c} (i : I c) :
    (m >>= f) c = (m >>= g) c := by
  rw [run_bind, run_bind]
  exact bind_ok_congr fun r e => k _ _ (h.out c i r e)
theorem mapM_congr (l : List ι) {f g : ι → StateT C Result α} (h : ∀ i, Keeps I (g i)) (k : ∀ i c, I c → f i c = g i c) {c} (i : I c) :
    l.mapM f c = l.mapM g c := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, List.mapM_cons, run_bind, k x c i, run_bind]
    exact bind_ok_congr fun r e => by rw [run_bind, ih ((h x).out c i r e), run_bind]
end Keeps

/-- Gates that keep I. -/
structure Framed (I : C → Prop) (o : Ops (StateT C Result) B) : Prop where
  sum : ∀ l one, Keeps I (o.sum l one)
  keep : ∀ p x, Keeps I (o.keep p x)
namespace Framed
variable [Inhabited B] {o : Ops (StateT C Result) B} (F : Framed I o)
include F
omit [Inhabited B] in
theorem total (l one) : Keeps I (total o l one) := .ite (.pure _) ((F.sum _ _).map _)
theorem close (t x) : Keeps I (close o t x) := .ite (.pure _) ((F.sum _ _).map _)
theorem kept (t) : Keeps I (kept o t) := (F.close _ _).bind fun _ => F.keep _ _
theorem settle (t) : Keeps I (settle o t) := .ite (F.total _ _) ((F.kept _).map _)
theorem products (l) : Keeps I (products o l) := .foldlM _ (fun _ _ => .map _ (.ite (.pure _) (F.keep _ _))) _
theorem function (l f) : Keeps I (function o l f) := F.total _ _
theorem prefixes (l) : Keeps I (prefixes o l) :=
  (F.sum _ _).bind fun _ => .foldlM _ (fun _ _ => (F.sum _ _).bind fun _ => (F.keep _ _).map _) _
theorem bitForm (a z c) : Keeps I (bitForm o a z c) := .foldlM _ (fun _ _ => (F.total _ _).map _) _
theorem rows (t i f) : Keeps I (rows o t i f) := (F.products _).bind fun _ => (F.prefixes _).bind fun _ => .mapM _ fun _ => F.bitForm _ _ _
theorem group (T t a f b) : Keeps I (group o T t a f b) := by
  refine (F.prefixes _).bind fun _ => .bind (.foldlM _ (fun _ _ => ?_) _) fun _ => F.settle _
  dsimp only
  split
  · exact (Keeps.pure _).bind fun _ => (F.function _ _).map _
  · exact (F.sum _ _).bind fun _ => (F.function _ _).map _
theorem keeps (T w a f) : Keeps I (keeps o T w a f) := .map _ (.foldlM _ (fun _ _ => (F.group _ _ _ _ _).map _) _)
theorem «alias» (T φ i f) : Keeps I («alias» o T φ i f) := (F.products _).bind fun _ => (F.keeps _ _ _ _).bind fun _ =>
  .mapM _ fun _ => (F.function _ _).bind fun _ => (F.function _ _).map _
theorem verdicts (T k c i f) : Keeps I (verdicts o T k c i f) := (F.alias _ _ _ _).bind fun _ => .bind (.mapM _ F.settle) fun _ =>
  (F.products _).bind fun _ => .bind (.mapM _ fun _ => F.function _ _) fun _ => .mapM _ fun _ => F.kept _
/-- A last call that is keep where I holds gives the same verdict bits. -/
theorem verdictsBy {last : List (B × B) → Option B → StateT C Result B} (h : ∀ p x c, I c → last p x c = o.keep p x c) (T k cell i f) {c}
    (hc : I c) : verdictsBy o last T k cell i f c = Tables.verdicts o T k cell i f c := by
  unfold Tables.verdictsBy Tables.verdicts
  refine (F.alias _ _ _ _).bind_congr (fun _ _ j => ?_) hc
  refine (Keeps.mapM _ F.settle).bind_congr (fun _ _ j => ?_) j
  refine (F.products _).bind_congr (fun _ _ j => ?_) j
  refine (Keeps.mapM _ fun _ => F.function _ _).bind_congr (fun hot _ j => ?_) j
  refine Keeps.mapM_congr _ (fun _ => F.kept _) (fun _ d j => ?_) j
  unfold Tables.kept
  exact (F.close _ _).bind_congr (fun _ _ j => h _ _ _ j) j
end Framed

end Refine.Frazil.Tables.Proof
