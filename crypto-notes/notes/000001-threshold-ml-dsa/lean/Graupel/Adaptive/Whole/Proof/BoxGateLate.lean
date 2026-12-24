import Graupel.Adaptive.Whole.Proof.BoxGateEarly
/-! # The gate: masked openers are uniform, and the key is the xor of uniform values -/
noncomputable section
namespace Graupel.Falls.Gate
open Classical Finset Function Common Common.Hop
open scoped ENNReal

section
variable {N H X : Type} (Y : X → Type) (may : H → X → Prop) [Fintype N] [Nonempty N]
/-- The host of the game with late names. -/
def keyHost : (x : Keyed.Call N may) → List (H × N) → Prog (Keyed.Cell N H X) (Keyed.Cell.Ans Y) (x.Reply Y may × List (H × N))
  | .ask n x, s => match s.find? fun p => p.2 = n ∧ may p.1 x with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => match s.find? (·.1 = h) with
    | some p => .ret (p.2, s)
    | none => .draw (unif N) fun n => .ret (n, s ++ [(h, n)])
variable {Y may} (g : (z : Keyed.Cell N H X) → z.Ans Y) {s : List (H × N)}
theorem ask_base {n x} (h : ∀ k, may k x → (k, n) ∉ s) : fixed g (keyHost Y may (.ask n x) s) = .pure (g (.base n x), s) := by
  rw [keyHost, List.find?_eq_none.2 fun p m c => by
    have c := of_decide_eq_true c; exact h _ c.2 (c.1 ▸ m)]; rfl
theorem ask_own {n x k} (m : (k, n) ∈ s) (a : may k x) (one : ∀ k', may k' x → k' = k) :
    fixed g (keyHost Y may (.ask n x) s) = .pure (g (.own k x), s) := by
  rw [keyHost]
  split
  · next p e => have := List.find?_some e; rw [one _ (of_decide_eq_true this).2]; rfl
  · next e => exact absurd (decide_eq_true ⟨rfl, a⟩) (List.find?_eq_none.1 e _ m)
theorem show_new {k} (h : ∀ n, (k, n) ∉ s) :
    fixed g (keyHost Y may (.show k) s) = (unif N).map fun n => (n, s ++ [(k, n)]) := by
  rw [keyHost, List.find?_eq_none.2 fun p m c => h p.2 (of_decide_eq_true c ▸ m)]; rfl
theorem show_any (g') (k) : fixed g (keyHost Y may (.show k) s) = fixed g' (keyHost Y may (.show k) s) := by
  rw [keyHost]; split <;> rfl
end

abbrev Shown := List (Handle × Key)
abbrev Own := Handle → Rest → Opener
abbrev Spare := Handle → Attempt → Opener
def tabKey : (Point → Opener) × Own × (Handle → Key) ≃ ((z : Keyed.Cell Key Handle Rest) → z.Ans fun _ => Opener) where
  toFun y := fun | .base n x => y.1 (x.1, x.2.1, n, x.2.2) | .own h x => y.2.1 h x | .name h => y.2.2 h
  invFun t := (fun z => t (.base z.2.2.1 (z.1, z.2.1, z.2.2.2)), fun h x => t (.own h x), fun h => t (.name h))
  left_inv _ := rfl
  right_inv _ := funext fun | .base .. => rfl | .own .. => rfl | .name _ => rfl
def tabLate : (Point → Opener) × Spare ≃ ((_ : Cell) → Opener) where
  toFun y := fun | .inl z => y.1 z | .inr z => y.2 (z.1, z.2.1) z.2.2
  invFun t := (fun z => t (.inl z), fun h a => t (.inr (h.1, h.2, a)))
  left_inv _ := rfl
  right_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
variable (G : Point → Opener) (nm : Handle → Key)
def below (o : Own) (x : Keyed.Call Key may) (l : Shown) := fixed (tabKey (G, o, nm)) (keyHost (fun _ => Opener) may x l)
/-- How the states of the two games and their tables at the messages that waited fit. -/
structure Tied (m : Mid) (l : Shown) (t : State) (o : Own) (o' : Spare) : Prop where
  fits : Fits m
  value : t.value = m.2
  freed : t.freed = m.1.freed
  star : ∀ d i, t.star d i = (m.1.star d i).map fun y => (y.1, fun a => (y.2 a).map (xor · (o (d, i) (d, i, a))))
  rest : ∀ d i, ∀ y ∈ m.1.star d i, ∀ a, y.2 a = none → o (d, i) (d, i, a) = o' (d, i) a
  key : ∀ h n, (h, n) ∈ l ↔ t.key h.1 h.2 = some n
  shown : ∀ d i, (t.key d i).isSome → ∃ y ∈ m.1.star d i, (∀ j ∈ y.1.erase i, m.1.read (edgeOf d i j)) ∧
    ∀ a, (y.2 a).isSome → m.1.freed d i a = y.2 a
variable {G nm} {m : Mid} {l : Shown} {t : State} {o : Own} {o' : Spare}
theorem edge_any (o₁ o₂ : Own) (e m l) : lawWith (below G nm o₁) (midEdge e m) l = lawWith (below G nm o₂) (midEdge e m) l := by
  unfold midEdge
  cases m.2 e with
  | some u => rfl
  | none =>
    simp only [Option.elim]
    split_ifs
    · simp only [lawWith_map, lawWith_call]; rw [below, below, show_any _ (tabKey (G, o₂, nm))]
    · rfl
theorem edges_any (o₁ o₂ : Own) (e) (p : List Party) : ∀ m l,
    lawWith (below G nm o₁) (midEdges e p m) l = lawWith (below G nm o₂) (midEdges e p m) l := by
  induction p with
  | nil => exact fun _ _ => rfl
  | cons j p ih => intro m l; simp only [midEdges, lawWith_seq, lawWith_map, ih, edge_any o₁ o₂]
/-- The continuations F and F' are ordered on tied states with the same messages that waited, and F is 0 once the flag is set. -/
def Ordered {ρ : Type} (s : Record) (o : Own) (o' : Spare) (F : (ρ × Mid) × Shown → ℝ≥0∞) (F' : ρ × State → ℝ≥0∞) : Prop :=
  (∀ r m l t, Tied m l t o o' → m.1.star = s.star → F ((r, m), l) ≤ F' (r, t)) ∧ ∀ r m l, m.1.bad → F ((r, m), l) = 0
theorem edge_le (h : Tied m l t o o') (e : Edge) {F F'} (c : Ordered m.1 o o' F F') :
    mean (lawWith (below G nm o) (midEdge e m) l) F ≤ mean (t.edge e) F' := by
  unfold midEdge State.edge
  rw [h.value]
  cases q : m.2 e with
  | some u => simp only [Option.elim, lawWith_pure, mean_pure, h.fits.old q]; exact c.1 u m l t h rfl
  | none =>
    have nr : ¬ m.1.read e := fun c => by simpa [q] using (h.fits.read e).1 c
    have keep (u) (t' : State) (l') (v : t'.value = update m.2 e (some u)) (f : t'.freed = t.freed) (s : t'.star = t.star)
        (k : ∀ h n, (h, n) ∈ l' ↔ t'.key h.1 h.2 = some n) (w : ∀ d i, (t'.key d i).isSome → (t.key d i).isSome ∨ ∃ y ∈ m.1.star d i,
          (∀ j ∈ y.1.erase i, edgeOf d i j = e ∨ m.1.read (edgeOf d i j)) ∧ ∀ a, (y.2 a).isSome → m.1.freed d i a = y.2 a) :
        F ((u, m.1.show e, update m.2 e (some u)), l') ≤ F' (u, t') := by
      refine c.1 _ _ _ _ ⟨h.fits.new e u, v, ?_, ?_, ?_, k, fun d i a => ?_⟩ (show_star ..) <;>
        simp only [show_star, show_freed, show_read]
      · exact f.trans h.freed
      · exact s ▸ h.star
      · exact h.rest
      · exact (w d i a).elim (fun b => (h.shown d i b).imp fun y b => ⟨b.1, fun j m => .inr (b.2.1 j m), b.2.2⟩) id
    have closes (y) (hy : m.1.star e.2.1 e.2.2 = some y) : (∃ j, t.Closes e y.1 j) ↔ m.1.Last e := by
      simp only [State.Closes, Record.Last, hy, h.value, ← h.fits.read, Option.mem_def, Option.some.injEq, exists_eq_left']
    simp only [Option.elim, mean_lawWith_map, mean_map]
    by_cases last : m.1.Last e
    · obtain ⟨y, hy, j, hj, ej, all⟩ := id last
      have ot : m.1.others e.2.1 e.2.2 = y.1.erase e.2.2 := by rw [Record.others, hy]; rfl
      have no : t.key e.2.1 e.2.2 = none := by
        by_contra b
        obtain ⟨z, hz, b, -⟩ := h.shown _ _ (Option.isSome_iff_ne_none.2 b)
        obtain rfl : z = y := Option.some.inj (hz.symm.trans hy)
        exact nr (ej ▸ b j hj)
      rw [if_pos last, mean_lawWith_map, lawWith_call, below, show_new _ fun n b => by simp [h.key, no] at b, mean_map, ot]
      let S := total m.2 e.2.1 e.2.2 (y.1.erase e.2.2)
      refine (mean_unif_equiv (Involutive.toPerm (xor S) (xor_left S)) _).symm.trans_le (mean_mono _ fun u _ => ?_)
      show F ((xor S (xor S u), m.1.show e, update m.2 e (some (xor S (xor S u)))), l ++ [((e.2.1, e.2.2), xor S u)]) ≤ _
      rw [xor_left, h.star, hy]
      simp only [Option.map_some, if_pos ((closes y hy).2 last)]
      by_cases bad : ∃ a, (y.2 a).isSome ∧ m.1.freed e.2.1 e.2.2 a ≠ y.2 a
      · refine (c.2 _ _ _ ?_).trans_le zero_le
        simp only [Record.show, if_neg nr, Bool.or_eq_true, decide_eq_true_eq]
        exact .inr ⟨y, hy, ⟨j, hj, ej, all⟩, bad⟩
      have sum : total (update m.2 e (some u)) e.2.1 e.2.2 (y.1.erase e.2.2) = xor S u :=
        total_take hj (by rw [← ej, update_self]) (ej ▸ q) fun k _ b => update_of_ne (fun w => b (edge_inj (w.trans ej)).2.2) ..
      refine keep u _ _ rfl rfl rfl (fun k n => ?_) fun d i b => ?_
      · by_cases w : k = (e.2.1, e.2.2)
        · subst w
          simp only [List.mem_append, h.key, no, List.mem_singleton, update_self, Prod.mk.injEq, true_and, reduceCtorEq, false_or,
            Option.some.injEq]
          exact ⟨fun b => sum.trans b.symm, fun b => b.symm.trans sum⟩
        · simp only [List.mem_append, h.key, List.mem_singleton, Prod.mk.injEq, w, false_and, or_false]
          by_cases a : k.1 = e.2.1
          · rw [a, update_self, update_of_ne fun b => w (Prod.ext a b)]
          · rw [update_of_ne a]
      · by_cases w : d = e.2.1 ∧ i = e.2.2
        · obtain ⟨rfl, rfl⟩ := w
          refine .inr ⟨y, hy, fun k hk => ?_, fun a b => by_contra fun w => bad ⟨a, b, w⟩⟩
          by_cases a : k = j; exacts [.inl (a ▸ ej.symm), .inr (all k (mem_erase.2 ⟨a, hk⟩))]
        · refine .inl ?_
          dsimp only at b
          by_cases a : d = e.2.1
          · subst a; rwa [update_self, update_of_ne fun b => w ⟨rfl, b⟩] at b
          · rwa [update_of_ne a] at b
    · rw [if_neg last, mean_lawWith_sample]
      refine mean_mono _ fun u _ => ?_
      rw [h.star]
      cases hy : m.1.star e.2.1 e.2.2 with
      | none => exact keep u _ _ rfl rfl rfl h.key fun _ _ => .inl
      | some y => simp only [Option.map_some, if_neg (mt (closes y hy).1 last)]; exact keep u _ _ rfl rfl rfl h.key fun _ _ => .inl
theorem edges_bad (e) (p : List Party) : ∀ {m l}, m.1.bad → ∀ r ∈ (lawWith (below G nm o) (midEdges e p m) l).support, r.1.2.1.bad := by
  induction p with
  | nil => intro m l b r hr; rw [mem_lawWith_pure.1 hr]; exact b
  | cons j p ih =>
    intro m l b r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    refine ih ?_ y hy
    refine lawWith_leaves (P := fun x : Key × Mid => x.2.1.bad) ?_ l x hx
    unfold midEdge
    cases m.2 (e j); exacts [leaves_map _ fun _ => show_bad b _, show_bad b _]
theorem edges_le (e) (p : List Party) : ∀ {m l t}, Tied m l t o o' → ∀ {F F'}, Ordered m.1 o o' F F' →
    mean (lawWith (below G nm o) (midEdges e p m) l) F ≤ mean (State.edges e p t) F' := by
  induction p with
  | nil => intro m l t h F F' c; simp only [midEdges, State.edges, lawWith_pure, mean_pure]; exact c.1 _ m l t h rfl
  | cons j p ih =>
    intro m l t h F F' c
    simp only [midEdges, State.edges, mean_lawWith_seq, mean_lawWith_map, mean_bind, mean_map]
    refine edge_le h (e j) ⟨fun u m' l' t' h' s => ih h' ⟨fun r m l t k w => c.1 _ m l t k (w.trans s), fun r m l => c.2 _ m l⟩,
      fun u m' l' b => le_antisymm (mean_le _ fun r hr => (c.2 _ _ _ (edges_bad e p b r hr)).le) zero_le⟩
theorem ask_eq (h : Tied m l t o o') (d i κ a) : ∃ v, below G nm o (.ask κ (d, i, a)) l = .pure (v, l) ∧
    fixed (tabLate (G, o')) (t.ask call d i κ a) = .pure v := by
  unfold State.ask
  split_ifs with k
  · obtain ⟨y, hy, -, fr⟩ := h.shown d i (by simp [k])
    refine ⟨_, ask_own _ ((h.key (d, i) κ).2 k) rfl fun _ c => c, ?_⟩
    rw [h.star, hy]
    cases q : y.2 a with
    | none => simp only [Option.map_some, Option.bind_some, q, Option.map_none, Option.elim]; exact congrArg PMF.pure (h.rest d i y hy a q).symm
    | some r =>
      simp only [Option.map_some, Option.bind_some, q, Option.elim, h.freed, fr a (by simp [q]), Option.getD_some]
      rw [xor_comm r, xor_twice]; rfl
  · exact ⟨_, ask_base _ fun c e m => k ((h.key _ _).1 (e ▸ m)), rfl⟩
theorem Tied.tables (h : Tied m l t o o') {p : Own} {p' : Spare} (e : ∀ d i, (m.1.star d i).isSome → p (d, i) = o (d, i))
    (e' : ∀ d i, (m.1.star d i).isSome → p' (d, i) = o' (d, i)) : Tied m l t p p' := by
  refine ⟨h.fits, h.value, h.freed, fun d i => ?_, fun d i y hy a q => ?_, h.key, h.shown⟩
  · rw [h.star]; cases q : m.1.star d i; exacts [rfl, by rw [e d i (by simp [q])]]
  · rw [e d i (by simp [Option.mem_def.1 hy]), e' d i (by simp [Option.mem_def.1 hy])]; exact h.rest d i y hy a q
/-- The table o at the messages that waited, and O elsewhere. -/
def atop {β : Type} (s : Record) (o O : Handle → β) (h : Handle) : β := if (s.star h.1 h.2).isSome then o h else O h
theorem Tied.atop (h : Tied m l t o o') (O O') : Tied m l t (atop m.1 o O) (atop m.1 o' O') :=
  h.tables (fun _ _ c => if_pos c) fun _ _ c => if_pos c
theorem mean_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A × B ≃ A × B) (φ : A → ℝ≥0∞) :
    mean (unif A) φ = mean (unif A) fun a => mean (unif B) fun b => φ (e (a, b)).1 := by
  rw [← mean_unif_prod fun z => φ (e z).1, mean_unif_equiv e fun z => φ z.1, mean_unif_prod]
  simp only [mean_const]
variable (G nm)
def leftAt (o : Own) := Common.under (below G nm o) mid
def rightAt (o' : Spare) (x : Call) (t : State) := fixed (tabLate (G, o')) (lateHost call x t)
def endL (b : Bool) (u : Mid × Shown) : ℝ≥0∞ := endR b u.1.1
def endT (b : Bool) (_ : State) : ℝ≥0∞ := ind b
variable {G nm}
theorem fixed_draw {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
theorem pure_inj {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b :=
  (PMF.mem_support_pure_iff ..).1 (h ▸ (PMF.mem_support_pure_iff ..).2 rfl)
theorem masks (o : Own) (m : Mid) (l d i P) (I : Finset Attempt) (r : Attempt → Opener) (v : Attempt → Opener)
    (h : ∀ a, lawWith (below G nm o) (midMask m d i P a) l = .pure (v a, l)) :
    lawWith (below G nm o) (each 56 fun a => if a ∈ I then (fun u => some (xor (r a) u)) <$> midMask m d i P a else pure none) l =
      .pure (fun a => if a ∈ I then some (xor (r a) (v a)) else none, l) := by
  have all {n : ℕ} {α : Type} (f : Fin n → Below α) (w : Fin n → α) (h : ∀ a, lawWith (below G nm o) (f a) l = .pure (w a, l)) :
      lawWith (below G nm o) (each n f) l = .pure (w, l) := by
    induction n with
    | zero => exact congrArg (fun x => PMF.pure (x, l)) (Subsingleton.elim ..)
    | succ n ih =>
      rw [each_succ, lawWith_seq, h, PMF.pure_bind, lawWith_seq, ih _ _ fun a => h a.succ, PMF.pure_bind]
      exact congrArg (fun x => PMF.pure (x, l)) (Fin.cons_self_tail w)
  refine all _ _ fun a => ?_
  split_ifs
  · rw [lawWith_map, h, PMF.pure_map]
  · rfl
theorem left_send (o : Own) (m : Mid) (l d i P I r) (v : Attempt → Opener)
    (h : ∀ a, lawWith (below G nm o) (midMask m d i P a) l = .pure (v a, l)) (o₀) (F) :
    mean (leftAt G nm o (.send d i P I r) (m, l)) F = mean (lawWith (below G nm o₀)
      (midEdges (fun j => edgeOf d j i) (P.erase i).sort (m.1.post d i P I r, m.2)) l) fun y =>
        F ((fun a => if a ∈ I then some (xor (r a) (v a)) else none, y.1.1), y.1.2, y.2) := by
  rw [leftAt, Common.under, mean_map, mid, lawWith_seq, masks o m l d i P I r v h, PMF.pure_bind, mean_lawWith_map, edges_any o o₀]
theorem lostL (o : Own) (p : Prog Call Call.Reply Bool) : ∀ u : Mid × Shown, u.1.1.bad → val (leftAt G nm o) endL p u = 0 := by
  induction p with
  | ret a => exact fun u h => (val_ret ..).trans (ind_neg fun c => c.2 h)
  | draw q k ih => intro u h; rw [val_draw]; simp [ih _ u h, avg]
  | ask x k ih =>
    intro u h
    rw [val_ask]
    refine le_antisymm (mean_le _ fun r hr => (ih _ _ ?_).le) zero_le
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    cases x with
    | ask => exact lawWith_leaves (P := fun x : Opener × Mid => x.2.1.bad) (leaves_map _ fun _ => h) _ y hy
    | edge e =>
      refine lawWith_leaves (P := fun x : Key × Mid => x.2.1.bad) ?_ _ y hy
      rw [mid, midEdge]
      cases u.1.2 e; exacts [leaves_map _ fun _ => show_bad h _, show_bad h _]
    | send =>
      obtain ⟨x, -, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      exact edges_bad _ _ (send_bad (.inl h)) z hz
    | free => rw [mem_lawWith_pure.1 hy]; simp [Record.release, h]
theorem late_run (p : Prog Call Call.Reply Bool) : ∀ m l t o o', Tied m l t o o' →
    mean (unif Own) (fun O => val (leftAt G nm (atop m.1 o O)) endL p (m, l)) ≤
      mean (unif Spare) fun O' => val (rightAt G (atop m.1 o' O')) endT p t := by
  induction p with
  | ret a => intro m l t o o' _; simp only [val_ret, mean_const]; exact ind_mono (·.1)
  | draw q k ih =>
    intro m l t o o' h
    simp only [val_draw, Common.avg_eq_mean]
    rw [mean_comm, mean_comm (unif Spare)]
    exact mean_mono _ fun b _ => ih b m l t o o' h
  | ask x k ih =>
    intro m l t o o' h
    simp only [val_ask, Common.avg_eq_mean]
    have order {ρ : Type} (f : ρ → x.Reply) (s : Record) (o o') : Ordered s o o'
        (fun y => mean (unif Own) fun O => val (leftAt G nm (atop s o O)) endL (k (f y.1.1)) (y.1.2, y.2))
        fun y => mean (unif Spare) fun O' => val (rightAt G (atop s o' O')) endT (k (f y.1)) y.2 := by
      refine ⟨fun r m l t h e => ?_, fun r m l b => by simp only [lostL _ _ (m, l) b, mean_const]⟩
      have a {β : Type} (o : Handle → β) : atop s o = atop m.1 o := by funext O h; simp only [atop, e]
      rw [a, a]; exact ih _ m l t o o' h
    cases x with
    | ask d i κ a =>
      obtain ⟨v, e, e'⟩ := ask_eq (G := G) (nm := nm) h d i κ a
      have one (O O') : below G nm (atop m.1 o O) (.ask κ (d, i, a)) l = .pure (v, l) ∧
          fixed (tabLate (G, atop m.1 o' O')) (t.ask call d i κ a) = .pure v := by
        obtain ⟨w, f, f'⟩ := ask_eq (G := G) (nm := nm) ((h.atop O O').tables (p' := o') (fun _ _ _ => rfl) fun _ _ c => (if_pos c).symm) d i κ a
        obtain ⟨w', g, g'⟩ := ask_eq (G := G) (nm := nm) (h.atop O O') d i κ a
        obtain rfl : w = v := pure_inj (f'.symm.trans e')
        obtain rfl : w' = w := congrArg Prod.fst (pure_inj (g.symm.trans f))
        exact ⟨g, g'⟩
      simp only [leftAt, rightAt, Common.under, mid, lateHost, lawWith_map, lawWith_call, fixed_map, mean_map, (one _ 0).1, (one 0 _).2,
        mean_pure]
      exact ih v m l t o o' h
    | free d i a r =>
      have e (o) : leftAt G nm o (.free d i a r) (m, l) = .pure ((), (m.1.release d i a r, m.2), l) := PMF.pure_map ..
      have e' (o') : rightAt G o' (.free d i a r) t = .pure ((), t.free d i a r) := rfl
      simp only [e, e', mean_pure]
      by_cases again : (m.1.freed d i a).isSome
      · exact ((order id m.1 o o').2 () (m.1.release d i a r, m.2) l (by simp [Record.release, again])).trans_le zero_le
      refine ih () (m.1.release d i a r, m.2) l _ o o' ⟨⟨h.fits.read, h.fits.sent⟩, h.value,
        by simp only [State.free, Record.release, h.freed], h.star, h.rest, h.key, fun d' i' c => ?_⟩
      obtain ⟨y, hy, b, fr⟩ := h.shown d' i' c
      refine ⟨y, hy, b, fun a' w => Eq.trans ?_ (fr a' w)⟩
      by_cases q : d' = d ∧ i' = i ∧ a' = a
      · obtain ⟨rfl, rfl, rfl⟩ := q; exact absurd (fr a' w ▸ w) again
      · simp only [Record.release]
        by_cases x : d' = d
        · subst x; rw [update_self]
          by_cases y : i' = i
          · subst y; rw [update_self, update_of_ne fun z => q ⟨rfl, rfl, z⟩]
          · rw [update_of_ne y]
        · rw [update_of_ne x]
    | edge e =>
      simp only [leftAt, rightAt, Common.under, mid, lateHost, mean_map, edge_any _ o, fixed_draw]
      rw [mean_comm]
      exact (edge_le h e (order id m.1 o o')).trans_eq (mean_comm ..)
    | send d i P I r =>
      by_cases again : (m.1.post d i P I r).bad
      · refine (mean_le _ fun O _ => mean_le _ fun r hr => (lostL _ _ _ ?_).le).trans zero_le
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain ⟨x, -, hy⟩ := mem_lawWith_seq.1 hy
        obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
        exact edges_bad _ _ again z hz
      have no : m.1.star d i = none := by
        by_contra c; exact again (send_bad (.inr (h.fits.sent d i (Option.isSome_iff_ne_none.2 c))))
      have nk : t.key d i = none := by
        by_contra c; obtain ⟨y, hy, -⟩ := h.shown d i (Option.isSome_iff_ne_none.2 c); simp [no] at hy
      have wait : (∃ j ∈ P.erase i, t.value (edgeOf d i j) = none) ↔ m.1.Waits d i P := by
        simp only [Record.Waits, h.fits.read, h.value, Option.not_isSome_iff_eq_none]
      let m' : Mid := (m.1.post d i P I r, m.2)
      let Ls (o) (y : ByAttempt Opener) := mean (lawWith (below G nm o) (midEdges (fun j => edgeOf d j i) (P.erase i).sort m') l) fun z =>
        mean (unif Own) fun O => val (leftAt G nm (atop m'.1 o O)) endL (k (y, z.1.1)) (z.1.2, z.2)
      let Rs (o') (y : ByAttempt Opener) (t) := mean (State.edges (fun j => edgeOf d j i) (P.erase i).sort t) fun z =>
        mean (unif Spare) fun O' => val (rightAt G (atop m'.1 o' O')) endT (k (y, z.1)) z.2
      have next {o o' t} (h : Tied m' l t o o') (y) : Ls o y ≤ Rs o' y t := edges_le _ _ h (order (y, ·) m'.1 o o')
      by_cases w : m.1.Waits d i P
      · have st : m'.1.star = update m.1.star d (update (m.1.star d) i (some (P, fun a => if a ∈ I then some (r a) else none))) := by
          simp only [m', Record.post, if_pos w]
        have st' (d' i') (c : (d', i') ≠ (d, i)) : m'.1.star d' i' = m.1.star d' i' := by
          rw [st]
          by_cases a : d' = d
          · subst a; rw [update_self, update_of_ne fun b => c (by rw [b])]
          · rw [update_of_ne a]
        have st'' : m'.1.star d i = some (P, fun a => if a ∈ I then some (r a) else none) := by rw [st, update_self, update_self]
        have top {β : Type} (o O : Handle → β) (u) : atop m.1 o (update O (d, i) u) = atop m'.1 (update o (d, i) u) O := by
          funext h
          by_cases q : h = (d, i)
          · subst q; simp [atop, no, st'']
          · simp only [atop, st' h.1 h.2 q, update_of_ne q]
        let msg (u : Attempt → Opener) (a) := if a ∈ I then some (u a) else none
        let t' (u) : State := { t with star := update t.star d (update (t.star d) i (some (P, msg u))) }
        have left : mean (unif Own) (fun O => mean (leftAt G nm (atop m.1 o O) (.send d i P I r) (m, l)) fun y =>
            val (leftAt G nm (atop m.1 o O)) endL (k y.1) y.2) =
            mean (unif _) fun u => Ls (update o (d, i) u) (msg fun a => xor (r a) (u (d, i, a))) := by
          rw [redraw (d, i)]
          refine congrArg _ (funext fun u => Eq.trans (congrArg _ (funext fun O => ?_)) (mean_comm ..))
          rw [top]
          refine left_send _ m l d i P I r (fun a => u (d, i, a)) (fun a => ?_) ..
          rw [midMask, if_pos w, lawWith_call]
          exact congrArg (fun x => PMF.pure (x, l)) (show atop m'.1 (update o (d, i) u) O (d, i) (d, i, a) = _ by simp [atop, st''])
        have right : mean (unif Spare) (fun O => mean (rightAt G (atop m.1 o' O) (.send d i P I r) t) fun y =>
            val (rightAt G (atop m.1 o' O)) endT (k y.1) y.2) =
            mean (unif _) fun u' => mean (unif _) fun u => Rs (update o' (d, i) u') (msg u) (t' u) := by
          rw [redraw (d, i)]
          refine congrArg _ (funext fun u' => ?_)
          simp only [top, rightAt, lateHost, State.send, if_pos (wait.2 w), fixed_bind, fixed_map, fixed_draw, mean_bind, mean_map]
          exact (mean_comm ..).trans (congrArg _ (funext fun u => mean_comm ..))
        let put (z : (Rest → Opener) × (Attempt → Opener)) : (Rest → Opener) × (Attempt → Opener) :=
          (fun x => if x.1 = d ∧ x.2.1 = i then z.2 x.2.2 else z.1 x, fun a => z.1 (d, i, a))
        let mix (z : (Attempt → Opener) × (Attempt → Opener)) : (Attempt → Opener) × (Attempt → Opener) :=
          (fun a => if a ∈ I then xor (r a) (z.2 a) else z.1 a, fun a => if a ∈ I then xor (r a) (z.1 a) else z.2 a)
        have i1 : Involutive put := fun z => by
          refine Prod.ext (funext fun x => ?_) (funext fun a => if_pos ⟨rfl, rfl⟩)
          simp only [put]; split_ifs with c; exacts [by obtain ⟨rfl, rfl⟩ := c; rfl, rfl]
        have i2 : Involutive mix := fun z => by
          refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;> simp only [mix] <;> split_ifs <;> simp only [xor_left]
        rw [left, right, mean_fst i1.toPerm]
        refine mean_le _ fun v _ => (mean_fst i2.toPerm _).trans_le (mean_mono _ fun u' _ => mean_mono _ fun u _ => ?_)
        have at' (a) : (put (v, (mix (u', u)).1)).1 (d, i, a) = if a ∈ I then xor (r a) (u a) else u' a := if_pos ⟨rfl, rfl⟩
        have same : (msg fun a => xor (r a) ((put (v, (mix (u', u)).1)).1 (d, i, a))) = msg u := by
          funext a; simp only [msg, at']; split_ifs; exacts [by rw [xor_left], rfl]
        show Ls (update o (d, i) (put (v, (mix (u', u)).1)).1) (msg fun a => xor (r a) ((put (v, (mix (u', u)).1)).1 (d, i, a))) ≤ _
        rw [same]
        have fr : m'.1.freed = m.1.freed := by simp only [m', Record.post, if_pos w]
        have rd : m'.1.read = m.1.read := by simp only [m', Record.post, if_pos w]
        refine next (t := t' u) ⟨h.fits.send .., h.value, h.freed.trans fr.symm, fun d' i' => ?_, fun d' i' y hy a q => ?_, h.key, fun d' i' c => ?_⟩ _
        · by_cases q : (d', i') = (d, i)
          · cases q
            simp only [t', update_self, st'', Option.map_some, ← same, msg]
            congr 2; funext a; split_ifs <;> rfl
          · rw [st' d' i' q, update_of_ne q, ← h.star]
            by_cases a : d' = d
            · subst a; simp only [t', update_self]; rw [update_of_ne fun b => q (by rw [b])]
            · simp only [t']; rw [update_of_ne a]
        · by_cases e : (d', i') = (d, i)
          · cases e
            obtain rfl := Option.some.inj (hy.symm.trans st'')
            rw [update_self, update_self, at', if_neg fun c => by simp [c] at q]
          · rw [update_of_ne e, update_of_ne e]; exact h.rest d' i' y (st' d' i' e ▸ hy) a q
        · rw [fr, rd, st' d' i' fun q => by cases q; simp [t', nk] at c]; exact h.shown d' i' c
      · have same : m'.1.star = m.1.star ∧ m'.1.freed = m.1.freed ∧ m'.1.read = m.1.read := by
          simp only [m', Record.post, if_neg w, and_self]
        have top {β : Type} (o : Handle → β) : atop m.1 o = atop m'.1 o := by funext O h; simp only [atop, same.1]
        have fr (a) (c : a ∈ I) : t.freed d i a = some (r a) := by
          by_contra q
          simp only [Record.post, if_neg w, Bool.or_eq_true, decide_eq_true_eq] at again
          exact again (.inr ⟨a, c, h.freed ▸ q⟩)
        let v (a) := G (d, i, total m.2 d i (P.erase i), a)
        have left (O) (F) := left_send (G := G) (nm := nm) (atop m.1 o O) m l d i P I r v (fun a => by
          rw [midMask, if_neg w, lawWith_call]
          exact ask_base _ fun c e q => by simpa [nk, e] using (h.key _ _).1 q) o F
        have masks (O) : fixed (tabLate (G, O)) (each 56 fun a => if a ∈ I then (fun u => some (xor ((t.freed d i a).getD 0) u)) <$>
            t.ask call d i (t.sum d i (P.erase i)) a else pure none) = .pure fun a => if a ∈ I then some (xor (r a) (v a)) else none := by
          simp only [State.ask, nk, reduceCtorEq, if_false]
          rw [fixed_eval]
          · simp only [eval_each, apply_ite (Hop.eval _), eval_map, eval_pure, eval_call]
            congr; funext a; split_ifs with c; exacts [by rw [fr a c, State.sum, h.value]; rfl, rfl]
          · exact noDraw_each fun a => by split_ifs; exacts [noDraw_map _ (noDraw_call _), trivial]
        simp only [left, rightAt, lateHost, State.send, if_neg (mt wait.1 w), fixed_bind, fixed_map, masks, fixed_draw, mean_bind,
          mean_map, mean_pure]
        rw [mean_comm, mean_comm (unif Spare), top o, top o']
        exact next ⟨h.fits.send .., h.value, h.freed.trans same.2.1.symm, same.1 ▸ h.star, same.1 ▸ h.rest, h.key,
          by rw [same.1, same.2.1, same.2.2]; exact h.shown⟩ _
end Graupel.Falls.Gate
