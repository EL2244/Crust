import LargeTables.Proof.Wire.Ends.Real.Frame
import LargeTables.Proof.Wire.Ends.Always.Runs

/-! # Moves that name nothing and send no Commit, on both sides -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Shares)
open MoulinCores (coupled_maps coupled_binds)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}

/-- The state of the game with the points m and the wires w. -/
abbrev stock (s : State R) (m : p.Party → Mine R) (w : Item → Option (p.Party → Mine R → Mine R)) : Stock R := ⟨{ s.desk with mine := m }, s.vault, s.shared, w⟩
theorem Rel.stock {l r} (h : Rel (R := R) g C C' key l r) : l.1 = stock r.1.1 l.1.desk.mine l.1.wires := by
  obtain ⟨⟨⟨_, _, _, _⟩, _, _, _⟩, _⟩ := l
  have a := h.book; have b := h.committed; have c := h.shifts; have d := h.vault; have e := h.shared
  dsimp only at a b c d e; subst a b c d e; rfl
variable (C C') in
/-- A caller beside the real board, on cells. -/
def served {α : Type} (D : Env R (α × State R)) (B : Rec R) (M : Mem R) : OnCells R (α × State R × Rec R × Mem R) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> runOps C C' (D.serve (realO C C') (B, M))
theorem served_pure {α : Type} (a : α × State R) (B M) : served C C' (pure a) B M = pure (a.1, a.2, B, M) := rfl
theorem served_sample {α β : Type} (l : PMF β) (f : β → Env R (α × State R)) (B M) : served C C' (sample l >>= f) B M = sample l >>= fun b => served C C' (f b) B M := by
  simp only [served, serve_seq, serve_sample, bind_map_left, runOps_bind, runOps_sample, _root_.map_bind]
theorem served_post {α : Type} (x : Post R) (f : x.Reply → Env R (α × State R)) (B M) :
    served C C' (post x >>= f) B M = runOps C C' (realO C C' x (B, M)) >>= fun r => served C C' (f r.1) r.2.1 r.2.2 := by
  simp only [served, serve_seq, post, serve_call, runOps_bind, _root_.map_bind]
theorem served_map {α : Type} (x : Post R) (f : x.Reply → α × State R) (B M) :
    served C C' (f <$> post x) B M = (fun r => ((f r.1).1, (f r.1).2, r.2.1, r.2.2)) <$> runOps C C' (realO C C' x (B, M)) := by
  rw [← bind_pure_comp, served_post]; simp only [served_pure, bind_pure_comp]
variable (g C C' key) in
def Good {α : Type} (t : Stock R) (s : State R) (T : Cells R) (r : (α × Stock R) × Cells R) (r' : (α × State R × Rec R × Mem R) × Cells R) : Prop :=
  r.1.1 = r'.1.1 ∧ r.2 = r'.2 ∧ After g C C' key t s T r.1.2 r'.1.2 r.2 ∧ r'.1.2.1.desk.book.committed = s.desk.book.committed
variable {s : State R} {B : Rec R} {M : Mem R} {T : Cells R} {m : p.Party → Mine R} {w : Item → Option (p.Party → Mine R → Mine R)}
/-- Both books have made one quiet step. -/
theorem good {α : Type} (a : α) {b sh V B' T'} (i : Inv g C C' key { s with desk := { s.desk with book := b, shifts := sh }, vault := V } B')
    (hM : M.set = fun _ => none) (q : Quiet s.desk.book b) (v : Stays s.desk.book.made s.vault V) (o : Off T T') :
    Good g C C' key (stock s m w) s T ((a, ⟨{ s.desk with book := b, shifts := sh, mine := m }, V, s.shared, w⟩), T')
      ((a, { s with desk := { s.desk with book := b, shifts := sh }, vault := V }, B', M), T') :=
  ⟨rfl, rfl, ⟨i, hM, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, q.1, v, o⟩, q.2.1⟩
/-- One message on both sides. -/
theorem sends {Φ : (Option (Message R) × Stock R) × Cells R → (Option (Message R) × State R × Rec R × Mem R) × Cells R → Prop} {j l J chals q t' s' T'}
    (al : B.Allows C (.send j l J chals)) (gr : Grows T T')
    (same : Same T ((·, M) <$> toCells g q) ((fun u => (⟨l, u.1⟩, u.2)) <$> runOps C C' (realSend C C' j l J chals B M)))
    (h : ∀ u T'', Off T' T'' → Φ ((some u, t'), T'') ((some u, s', B.sent C j l J chals, M), T'')) :
    Coupled Φ 1 0 (lawWith (ro Cell.law) (toCells g ((fun u => (some u, t')) <$> q)) T')
      (lawWith (ro Cell.law) (served C C' ((fun u => (some ⟨l, u⟩, s')) <$> post (.send j l J chals)) B M) T') := by
  have e : served C C' ((fun u => (some (⟨l, u⟩ : Message R), s')) <$> post (.send j l J chals)) B M = (fun y : Message R × Mem R =>
      (some y.1, s', B.sent C j l J chals, y.2)) <$> ((fun u => (⟨l, u.1⟩, u.2)) <$> runOps C C' (realSend C C' j l J chals B M)) := by
    rw [← bind_pure_comp, served_post, real_send C C' al]
    simp only [served_pure, bind_pure_comp, Functor.map_map]
  rw [e, lawWith_map, ← same T' gr, toCells_map, lawWith_map, lawWith_map, PMF.map_comp]
  exact coupled_maps _ fun r hr => h r.1 r.2 (toCells_off g q T' r hr)
/-- One value of a table on both sides. -/
theorem one_look {α β : Type} {Φ : α × Cells R → β × Cells R → Prop} (z : Table R) (f : z.Val → α) (f' : z.Val → β) {q D} (hq : q = f <$> look z)
    (hD : D = f' <$> cell (.table z)) (h : ∀ v T', Off T T' → Φ (f v, T') (f' v, T')) :
    Coupled Φ 1 0 (lawWith (ro Cell.law) (toCells g q) T) (lawWith (ro Cell.law) D T) := by
  rw [hq, hD, toCells_map, ← toCells_look g z, lawWith_map, lawWith_map]
  exact coupled_maps _ fun r hr => h r.1 r.2 (toCells_off g _ T r hr)

variable (F : Messages (R := R) g C C' key) (i : Inv g C C' key s B) (hM : M.set = fun _ => none) (pt : Points C' key (stock s m w) s T)
abbrev Calms (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key) (s : State R) (B : Rec R) (M : Mem R) (T : Cells R)
    (m : p.Party → Mine R) (w : Item → Option (p.Party → Mine R → Mine R)) (x : Turn R) : Prop :=
  Always C (outerTurn g C C' Q ν key x s) B (fun r B' => Inv g C C' key r.2 B') → Coupled (Good g C C' key (stock s m w) s T) 1 0
    (lawWith (ro Cell.law) (toCells g (turn C Q C' ν key x (stock s m w))) T) (lawWith (ro Cell.law) (served C C' (outerTurn g C C' Q ν key x s) B M) T)
include hM
theorem calm_asks (x : Call p) (hx : x = .key ∨ ∃ y, x = making y) {α : Type} (f : x.Reply → α)
    (W : ∀ r ∈ (asks g C Q key s x).support, Inv g C C' key r.2 B) : Coupled (Good g C C' key (stock s m w) s T) 1 0
      (lawWith (ro Cell.law) (toCells g ((fun r => (f r.1, r.2)) <$> (stock s m w).asks C Q key x)) T)
      (lawWith (ro Cell.law) (served C C' ((fun r => (f r.1, r.2)) <$> sample (asks g C Q key s x)) B M) T) := by
  rw [← bind_pure_comp (x := sample _), served_sample, lawWith_sample_seq, toCells_map, lawWith_map, law_asks, asks, PMF.map_comp, PMF.bind_map,
    ← PMF.bind_pure_comp]
  refine coupled_binds _ fun r hr => .pure (good _ (W _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)) hM (lawWith_leaves (step_quiet C Q _ x ?_ ?_) _ r hr)
    (asks_stays _ _ x hx r hr) (.refl T)) <;> rcases hx with rfl | ⟨_ | _ | _, rfl⟩ <;> simp [making]
theorem calm_key : Calms g C C' Q ν key s B M T m w .key := fun W => by
  have := calm_asks (m := m) (w := w) (T := T) hM .key (.inl rfl) id W
  simp only [id, Prod.mk.eta, id_map'] at this
  exact this
theorem calm_make (y) : Calms g C C' Q ν key s B M T m w (.make y) := fun W => calm_asks hM _ (.inr ⟨y, rfl⟩) (fun _ => ()) W
theorem calm_hash (z) : Calms g C C' Q ν key s B M T m w (.move (.hash z)) := fun W =>
  one_look (.hash z) (·, stock s m w) (·, s, B, M) (Functor.map_map ..)
    ((served_map (.hash z) (·, s) B M).trans (by rw [real_hash C C' hM]; exact Functor.map_map ..))
    fun v T' o => good _ (W.2 v trivial) hM (.refl _) (.refl ..) o
theorem calm_still {x : Call p} (h₁ : ∀ j y, x ≠ .hold j y) (h₂ : ∀ a s, x ≠ .commit a s) (W : Inv g C C' key (s.onBook (still C Q s.desk.book x)) B) :
    Good g C C' key (stock s m w) s T (((none : Option (Message R)), ⟨{ s.desk with book := still C Q s.desk.book x, mine := m }, s.vault, s.shared, w⟩), T)
      ((none, s.onBook (still C Q s.desk.book x), B, M), T) := good _ W hM (still_quiet C Q _ x h₁ h₂) (.refl ..) (.refl T)
theorem calm_none {α : Type} (a : α) (W : Inv g C C' key s B) : Good g C C' key (stock s m w) s T ((a, stock s m w), T) ((a, s, B, M), T) :=
  good _ W hM (.refl _) (.refl ..) (.refl T)
theorem calm_plus (κ l k) : Calms g C C' Q ν key s B M T m w (.move (.late (.plus κ l k))) := fun W => by
  simp only [turn, Desk.move, outerTurn, outerMove]
  rw [← bind_pure_comp (x := sample _), served_sample, lawWith_sample_seq, toCells_map, lawWith_map]
  erw [law_booked]
  rw [booked, PMF.map_comp, PMF.bind_map, ← PMF.bind_pure_comp]
  exact coupled_binds _ fun r hr => .pure (good _ (W _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)) hM
    (lawWith_leaves (step_quiet C Q _ _ (by simp) (by simp)) _ r hr) (.refl ..) (.refl T))
omit hM in
theorem most_le : p.most ≤ 16 := by unfold Profile.most; split <;> omega
include i in
theorem calm_show (j n k c) : Calms g C C' Q ν key s B M T m w (.move (.show j n k c)) := fun W => by
  simp only [turn, Desk.move, outerTurn, outerMove] at W ⊢
  rw [show Desk.shown { s.desk with mine := m } j n k = s.desk.shown j n k from rfl]
  cases e : s.desk.shown j n k with
  | none => rw [e] at W; exact .pure (calm_none hM _ W)
  | some v =>
    rw [e] at W
    simp only [Option.elim] at W ⊢
    have lt : (Fin.ofNat 16 k).val = k := by
      obtain ⟨o, ho, e⟩ := Option.bind_eq_some_iff.1 e
      split_ifs at e with lt
      have oc := (i.1.loc.opened j n o ho).1
      have a := ((i.1.loc.form j _ oc).2.2 fun z => by simp [View.sent, z] at lt).2.2.1
      have b := (i.1.loc.called j _ oc).2.2.1.2.2.1
      exact Nat.mod_eq_of_lt (by have := most_le (p := p); omega)
    refine one_look (.key .lock v k j) (fun x => if c = x then (True, ⟨{ s.desk with book := s.desk.book.free j n k, mine := m }, s.vault, s.shared, w⟩)
      else (False, stock s m w)) (fun x => if c = x then (True, s.onBook (s.desk.book.free j n k), B, M) else (False, s, B, M)) ?_ ?_ fun x T' o => ?_
    · rw [bind_pure_comp, Functor.map_map]
      exact congrArg (· <$> _) (funext fun x => by split <;> rfl)
    · refine (served_map (.show j v (.ofNat 16 k) c) _ B M).trans ?_
      rw [real_show C C' W.1, lt, Functor.map_map]
      exact congrArg (· <$> _) (funext fun x => by split <;> rfl)
    have W := (Wp.post_iff.1 (Wp.map_iff.1 W)).2 (c = x) trivial
    by_cases h : c = x
    · simp only [if_pos h] at W ⊢; exact good _ W hM (quiet_leave ..) (.refl ..) o
    · simp only [if_neg h] at W ⊢; exact good _ W hM (.refl _) (.refl ..) o

end LargeTables.Wire.Ends.Real
