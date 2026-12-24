import Gyre.Records.Proof.RelabelSim
import Gyre.Records.Proof.FollowMono
/-! # Registration reads whole tables alone, and fails only at a header that an honest dealer did not make -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf program slice)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

structure Fl (c : Sim p π α) : Prop where out : ∀ s, Path flatO (fun _ _ => True) (fun _ => True) (c s)
namespace Fl
theorem pure (a : α) : Fl (Pure.pure a : Sim p π α) := ⟨fun _ => trivial⟩
theorem bind {c : Sim p π α} {f : α → Sim p π β} (h : Fl c) (hf : ∀ a, Fl (f a)) : Fl (c >>= f) :=
  ⟨fun s => (h.out s).bind fun y _ => (hf y.1).out y.2⟩
theorem map {c : Sim p π α} {f : α → β} (h : Fl c) : Fl (f <$> c) := by rw [← bind_pure_comp]; exact h.bind fun _ => pure _
theorem each {m : ℕ} {f : Fin m → Sim p π α} (h : ∀ i, Fl (f i)) : Fl (Common.each m f) := by
  induction m with
  | zero => exact pure _
  | succ m ih => exact bind (h 0) fun _ => bind (ih fun _ => h _) fun _ => pure _
theorem get : Fl (MonadState.get : Sim p π _) := ⟨fun _ => trivial⟩
theorem change {f : Shadow p π → Shadow p π} : Fl (_root_.modify f : Sim p π _) := ⟨fun _ => trivial⟩
theorem hidden {x : In p π} (h : x.Flat) : Fl (hidden x) := ⟨fun _ => ⟨h, fun _ _ => trivial⟩⟩
theorem table {x : In p π} (h : x.Flat) : Fl (table x) := bind ⟨fun _ => ⟨h, fun _ _ => trivial⟩⟩ fun _ => by
  dsimp only; split
  · exact bind change fun _ => pure _
  · exact pure _
theorem entry (sid : Batch p π) (i w) : Fl (entry sid i w) := by
  unfold Records.entry
  repeat' first
    | exact table trivial
    | with_reducible first | exact pure _ | exact get | exact change | apply map | apply bind | apply each | intro _
    | split
end Fl
theorem Fl.obind {c : OptionT (Sim p π) α} {f : α → OptionT (Sim p π) β} (h : Fl c.run) (hf : ∀ x, Fl (f x).run) : Fl (c >>= f).run := by
  rw [OptionT.run_bind]; exact h.bind fun x => by cases x; exact .pure _; exact hf _
theorem Fl.olift {c : Sim p π α} (h : Fl c) : Fl (OptionT.lift c : OptionT (Sim p π) α).run := h.bind fun _ => .pure _
/-- The code keeps the state, reads whole tables alone, and fails only if `Q` holds. -/
structure Fo (t : State p π) (Q : Prop) (c : OptionT (Sim p π) α) : Prop where
  flat : Fl c.run
  out : ∀ u : Shadow p π, u.state = t → Leaves (fun y => y.2.state = t ∧ (y.1 = none → Q)) (c.run u)
namespace Fo
variable {t : State p π} {Q : Prop}
theorem pure (a : α) : Fo t Q (Pure.pure a : OptionT (Sim p π) α) := ⟨.pure _, fun _ h => ⟨h, fun e => by cases e⟩⟩
theorem fail (h : Q) : Fo t Q (failure : OptionT (Sim p π) α) := ⟨.pure _, fun _ e => ⟨e, fun _ => h⟩⟩
theorem bind {c : OptionT (Sim p π) α} {f : α → OptionT (Sim p π) β} (h : Fo t Q c) (hf : ∀ x, Fo t Q (f x)) : Fo t Q (c >>= f) := by
  constructor <;> rw [OptionT.run_bind]
  · exact h.flat.bind fun x => by cases x; exact .pure _; exact (hf _).flat
  · exact fun u e => leaves_bind (h.out u e) fun ⟨x, v⟩ m => by cases x; exact ⟨m.1, fun _ => m.2 rfl⟩; exact (hf _).out v m.1
theorem map {c : OptionT (Sim p π) α} {f : α → β} (h : Fo t Q c) : Fo t Q (f <$> c) := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure _
theorem each {m : ℕ} {f : Fin m → OptionT (Sim p π) α} (h : ∀ i, Fo t Q (f i)) : Fo t Q (Common.each m f) := by
  induction m with
  | zero => exact pure _
  | succ m ih => exact bind (h 0) fun _ => bind (ih fun _ => h _) fun _ => pure _
theorem imp {Q'} {c : OptionT (Sim p π) α} (h : Fo t Q c) (i : Q → Q') : Fo t Q' c :=
  ⟨h.flat, fun u e => Gains.imp (h.out u e) fun _ m => ⟨m.1, fun e => i (m.2 e)⟩⟩
theorem lift {c : Sim p π α} (h : Fl c) (b : Blind c) : Fo t Q (OptionT.lift c) :=
  ⟨h.bind fun _ => .pure _, fun u e => leaves_bind (b u _ (same_refl _)).2 fun _ m => ⟨m.1.trans e, fun e => by cases e⟩⟩
theorem view (s : Shadow p π) (sid : Batch p π) (V) : Fo s.state (MissV s sid V) (view sid V) := by
  refine bind (each fun i => ?_) fun _ => pure _
  cases e : V.heads i with
  | none => exact pure _
  | some k =>
    dsimp only [Option.elim]; split
    · exact map (lift (.entry ..) (.entry _ _ _))
    · next c =>
      refine ⟨.obind (.olift .get) fun o => ?_, fun u eu => ?_⟩
      · split <;> exact .pure _
      · show Leaves _ (OptionT.run (m := Sim p π) (if ∃ x ∈ u.dealer sid i, x.2.2 = some k then _ else _) u)
        split
        · exact ⟨eu, fun e => by cases e⟩
        · next c' => exact ⟨eu, fun _ => ⟨i, c, k, e, by simpa only [Shadow.dealer, eu] using c'⟩⟩
theorem name (s : Shadow p π) (a : Label p π) : Fo s.state (MissN s a) (name a) := by
  induction a with
  | born => exact map (view ..)
  | moved old R r M V ih =>
    unfold Records.name; split
    · next c => exact fail (.inl c)
    · exact bind (ih.imp fun h => .inr (.inl h)) fun _ => map ((view ..).imp fun h => .inr (.inr h))
theorem task (s : Shadow p π) (a : Job p π) : Fo s.state (MissJ s a) (task a) :=
  map (by cases a; exacts [pure _, map (name ..), map (name ..)])
theorem batch (s : Shadow p π) (a : Batch p π) : Fo s.state (MissJ s a.1) (batch a) := map (task _ _)
end Fo
theorem Fl.halfOf (sid : Batch p π) (V i l) : Fl (halfOf sid V i l).run := by
  unfold Records.halfOf
  refine .obind (.olift .get) fun s => ?_
  split
  · split
    · refine .obind (.olift (.entry ..)) fun _ => ?_
      split; exact .olift (.table trivial); exact .pure _
    · split
      · split; exact .olift (.hidden trivial); exact .pure _
      · exact .pure _
  · exact .pure _

variable {g : Whole p π} {wd : Batch p π → Script p π → ℕ} {keys : ℕ → Party p → Key} {f : Full p π} {T : Big p π} {u : Full p π × Big p π}
def Over (f : Full p π) : Prop := q ^ 16 ≤ f.shadow.entries.length
variable (g wd keys) in
/-- Since `f` only the registry and the logs have grown, and the tables agree. -/
structure St (f : Full p π) (T : Big p π) (u : Full p π × Big p π) : Prop where
  grown : Grown g f.shadow u.1.shadow
  clash : u.1.clash = f.clash
  tabs : Tables' g wd keys u.1.shadow u.1.loose T u.2
variable (g wd keys) in
def Rd (f : Full p π) (r : α × Big p π) (r' : α × Full p π × Big p π) : Prop := Over r'.2.1 ∨ r.1 = r'.1 ∧ St g wd keys f r.2 r'.2
theorem ghost {γ : Type} {Rel : γ → β × Full p π × Big p π → Prop} {A : PMF γ} (h : St g wd keys f T u) {c : Sim p π α} {post P}
    (t : Tri g (fun _ => True) c u.1.shadow post) (fl : Fl c) (lv : Leaves P (c u.1.shadow)) (gr : ∀ a s, post a s → Grown g u.1.shadow s)
    {k : α → Sim p π β} (hk : ∀ a u', post a u'.1.shadow → P (a, u'.1.shadow) → St g wd keys f T u' → Coupled Rel 1 0 A (RR g (k a) u')) :
    Coupled Rel 1 0 A (RR g (c >>= k) u) := by
  rw [RR_bind]
  refine Coupled.of_right fun r hr => ?_
  obtain ⟨h1, h2, h3, h4⟩ := RR_flat t (fl.out _) r hr
  exact hk r.1 r.2 h1 (RR_leaves lv r hr).1 ⟨h.grown.trans (gr _ _ h1), h3.trans h.clash,
    h2 ▸ h.tabs.widen (gr _ _ h1).wider (gr _ _ h1).dealer h4⟩
theorem fin_table (h : St g wd keys f T u) {x : In p π} (k : Stuck g u.1.shadow (.inl x)) :
    Coupled (Rd g wd keys f) 1 0 (LL g (pub x) T) (RR g (table x) u) := by
  rw [LL_pub, RR_table]
  by_cases c : x.Flat
  · rw [host_flat (z := .inl (.inl x)) c, host_flat (z := .inl (.inl x)) c, PMF.pure_map]
    have := Tri.grown_logged h.grown.listed x
    rw [show Tri.logged (g := g) u.1.shadow x = logged u.1.shadow x (g (.inl (.inl x))) by cases x <;> rfl] at this
    exact Coupled.pure (.inr ⟨rfl, h.grown.trans this, h.clash, h.tabs.widen this.wider this.dealer fun _ => List.mem_cons_of_mem _⟩)
  · rw [host_deep (z := .inl (.inl x)) c, host_deep (z := .inl (.inl x)) c, ← PMF.map_id (ro _ _ T)]
    refine Coupled.map ((read_same (l' := x :: u.1.loose) h.tabs k (fun _ => List.mem_cons_of_mem _) List.mem_cons_self).mono ?_ le_rfl le_rfl)
    rintro r r' ⟨e, t⟩
    have : logged u.1.shadow x r'.1 = u.1.shadow := by cases x <;> first | rfl | exact (c trivial).elim
    exact .inr ⟨e, by dsimp only; rw [this]; exact h.grown, h.clash, by dsimp only; rw [this]; exact t⟩
theorem fin_hidden (h : St g wd keys f T u) {x : In p π} (c : x.Flat ∨ x.isPad) (k : Stuck g u.1.shadow (.inr x)) :
    Coupled (Rd g wd keys f) 1 0 (LL g (priv x) T) (RR g (hidden x) u) := by
  rw [LL_priv, RR_hidden]
  rcases c with c | c
  · rw [host_flat (z := .inl (.inr x)) c, host_flat (z := .inl (.inr x)) c, PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, h.grown, h.clash, h.tabs.widen (.refl _) rfl fun _ h => by dsimp only; split_ifs <;> simp [h]⟩)
  · have c' : ¬ x.Flat := by cases x <;> first | exact id | cases c
    rw [host_deep (z := .inl (.inr x)) c', host_deep (z := .inl (.inr x)) c', ← PMF.map_id (ro _ _ T), if_pos c]
    exact Coupled.map ((read_same (l' := x :: u.1.loose) h.tabs k (fun _ => List.mem_cons_of_mem _) List.mem_cons_self).mono
      (fun r r' e => .inr ⟨e.1, h.grown, h.clash, e.2⟩) le_rfl le_rfl)
theorem fin_moved [Countable π.kem.EK] (h : St g wd keys f T u) {a b} (t : Trans g keys u.1.shadow a (.inl b)) {A : Type} (e : A = Index.Out (.inl a : Index p π))
    (e' : A = Index.Out (.inr (.inl b) : Index p π)) (law : HEq (Index.law (.inl a : Index p π)) (Index.law (.inr (.inl b) : Index p π))) :
    Coupled (Rd g wd keys f) 1 0 ((ro Index.law (.inl a) T).map fun r => (cast e.symm r.1, r.2))
      ((ro Index.law (.inr (.inl b)) u.2).map fun r => (cast e'.symm r.1, u.1, r.2)) := by
  by_cases o : Over u.1
  · exact Coupled.of_forall _ fun b hb a => by obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb; exact .inl o
  refine Coupled.map ((read_moved h.tabs h.grown.listed (not_le.1 o) t (e.symm.trans e') law).mono ?_ le_rfl le_rfl)
  exact fun r r' m => .inr ⟨eq_of_heq ((cast_heq _ _).trans (m.1.trans (cast_heq _ _).symm)), h.grown, h.clash, m.2⟩
theorem fin_block [Countable π.kem.EK] (h : St g wd keys f T u) {x W k sid V G v i l} :
    (Trans g keys u.1.shadow (.inl (.pad k sid V G v i l)) (.inr (x, W)) → Coupled (Rd g wd keys f) 1 0 (LL g (pub (.pad k sid V G v i l)) T)
      (RR g (table (.pad k sid V G v i l) >>= block wd x W sid V G v i l) u)) ∧
    (Trans g keys u.1.shadow (.inr (.pad k sid V G v i l)) (.inr (x, W)) → Coupled (Rd g wd keys f) 1 0 (LL g (priv (.pad k sid V G v i l)) T)
      (RR g (hidden (.pad k sid V G v i l) >>= block wd x W sid V G v i l) u)) := by
  by_cases o : Over u.1
  · exact ⟨fun _ => Coupled.of_forall _ fun b hb _ => .inl (le_trans o
      (RR_leaves (((Gains.table _).bind fun _ => Gains.block ..).out _) b hb).1.1.length_le), fun _ => Coupled.of_forall _ fun b hb _ =>
      .inl (le_trans o (RR_leaves (((Gains.hidden _).bind fun _ => Gains.block ..).out _) b hb).1.1.length_le)⟩
  constructor <;> intro t
  · rw [LL_pub, RR_bind, RR_table, host_deep (z := .inl (.inl (.pad k sid V G v i l))) id, host_deep (z := .inl (.inl (.pad k sid V G v i l))) id,
      PMF.bind_map, ← PMF.map_id (ro _ _ T)]
    simp only [comp_def, block, RR_each_pad, logged]
    rw [← PMF.map_bind]
    exact Coupled.map ((read_block (l' := .pad k sid V G v i l :: u.1.loose) h.tabs h.grown.listed (not_le.1 o) t rfl rfl
      (fun _ => List.mem_cons_of_mem _) List.mem_cons_self).mono (fun r r' e => .inr ⟨e.1, h.grown, h.clash, e.2⟩) le_rfl le_rfl)
  · rw [LL_priv, RR_bind, RR_hidden, host_deep (z := .inl (.inr (.pad k sid V G v i l))) id, host_deep (z := .inl (.inr (.pad k sid V G v i l))) id,
      PMF.bind_map, ← PMF.map_id (ro _ _ T)]
    simp only [comp_def, block, RR_each_pad, In.isPad, if_true]
    rw [← PMF.map_bind]
    exact Coupled.map ((read_block (l' := .pad k sid V G v i l :: u.1.loose) h.tabs h.grown.listed (not_le.1 o) t rfl rfl
      (fun _ => List.mem_cons_of_mem _) List.mem_cons_self).mono (fun r r' e => .inr ⟨e.1, h.grown, h.clash, e.2⟩) le_rfl le_rfl)
end Gyre.Records.Shape
