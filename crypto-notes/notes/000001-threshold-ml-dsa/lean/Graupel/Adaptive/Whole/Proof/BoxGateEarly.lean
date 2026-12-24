import Graupel.Adaptive.Whole.Proof.BoxGateBase
/-! # The gate: the key of a message that waits is a uniform name, and its last value is solved -/
noncomputable section
namespace Graupel.Falls.Gate
open Classical Finset Function Common Common.Hop
open scoped ENNReal

abbrev Point := Digest × Party × Key × Attempt
variable (G : Point → Opener)
/-- The key of i under the table g. -/
def keyOf (g : Edge → Key) (d : Digest) (i : Party) (P : Finset Party) : Key := total (fun e => some (g e)) d i (P.erase i)
/-- The values at the points e j of the parties of l. -/
def reads (g : Edge → Key) (e : Party → Edge) : List Party → ByParty Key
  | [] => fun _ => none
  | j :: l => update (reads g e l) j (some (g (e j)))
theorem reads_eq (g e) (l : List Party) : reads g e l = fun j => if j ∈ l then some (g (e j)) else none := by
  induction l with
  | nil => rfl
  | cons k l ih => funext j; by_cases c : j = k <;> simp [reads, ih, c]
/-- The real host on fixed tables. -/
def realAt (g : Edge → Key) : (x : Call) → Record → x.Reply × Record
  | .ask d i κ a, s => (G (d, i, κ, a), s)
  | .edge e, s => (g e, s.show e)
  | .send d i P I r, s => ((fun a => if a ∈ I then some (xor (r a) (G (d, i, keyOf g d i P, a))) else none,
      reads g (fun j => edgeOf d j i) (P.erase i).sort), (P.erase i).sort.foldl (fun s j => s.show (edgeOf d j i)) (s.post d i P I r))
  | .free d i a o, s => ((), s.release d i a o)
def tabReal : (Point → Opener) × (Edge → Key) ≃ ((z : Edge ⊕ Point) → Two (fun _ => Key) (fun _ => Opener) z) where
  toFun y := fun | .inl e => y.2 e | .inr z => y.1 z
  invFun t := (fun z => t (.inr z), fun e => t (.inl e))
  left_inv _ := rfl
  right_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
theorem real_at (g : Edge → Key) (x s) : fixed (tabReal (G, g))
    (realHost (fun e => call (Sum.inl e)) (fun z => call (Sum.inr z)) x s) = .pure (realAt G g x s) := by
  cases x with
  | send d i P I r =>
    rw [fixed_eval]
    · simp only [realHost, eval_bind, eval_each, eval_pure, apply_ite (Hop.eval _), eval_map, eval_call, realAt, reads_eq, mem_sort]
      have e : Hop.eval (tabReal (G, g)) (each 128 fun j => if j ∈ P.erase i then some <$> call (Sum.inl (edgeOf d i j)) else pure none) =
          fun j => if j ∈ P.erase i then some (g (edgeOf d i j)) else none := by
        rw [eval_each]; funext j; split_ifs <;> rfl
      have t1 (z) : tabReal (G, g) (.inr z) = G z := rfl
      have t2 (z) : tabReal (G, g) (.inl z) = g z := rfl
      rw [e]
      simp only [t1, t2, keyOf, total]
      generalize List.finRange 128 = l
      generalize (P.erase i).sort = l'
      unfold Record.post
      split_ifs with a b b <;> first | rfl | exact absurd a b | exact absurd b a
    · refine noDraw_bind (noDraw_each fun _ => ?_) fun _ => noDraw_bind (noDraw_each fun _ => ?_) fun _ =>
        noDraw_bind (noDraw_each fun _ => ?_) fun _ => trivial <;> split_ifs <;> first | exact noDraw_map _ (noDraw_call _) | trivial
  | _ => rfl
/-- The answers of the early game on fixed tables. -/
def ans (nm : Handle → Key) : (x : Keyed.Call Key may) → Keyed.Call.Reply (N := Key) (fun _ => Opener) may x
  | .ask n x => G (x.1, x.2.1, n, x.2.2)
  | .eval h x _ => G (x.1, x.2.1, nm h, x.2.2)
  | .show h => nm h

/-- The tables that fit the values shown and the keys K of the messages that waited. -/
def Meets (m : Mid) (K : Handle → Key) (g : Edge → Key) : Prop :=
  (∀ e u, m.2 e = some u → g e = u) ∧ ∀ d i, ∀ y ∈ m.1.star d i, keyOf g d i y.1 = K (d, i)
/-- The names: K for these messages, and nm for all others. -/
def names (s : Record) (K nm : Handle → Key) (h : Handle) : Key := if (s.star h.1 h.2).isSome then K h else nm h
/-- The left side over the tables that fit lies below the right side over uniform names. -/
def Under (m : Mid) (K : Handle → Key) (L : (Edge → Key) → ℝ≥0∞) (B : (Handle → Key) → ℝ≥0∞) : Prop :=
  mass (Meets m K) L ≤ mass (Meets m K) 1 * mean (unif _) fun nm => B (names m.1 K nm)
variable {G}
theorem keyOf_shift {g : Edge → Key} {d i P j} (m : j ∈ P.erase i) (δ : Key) :
    keyOf (update g (edgeOf d i j) (xor (g (edgeOf d i j)) δ)) d i P = xor (keyOf g d i P) δ := by
  have a (g' : Edge → Key) (h : ∀ k, k ≠ j → g' (edgeOf d i k) = g (edgeOf d i k)) : keyOf g' d i P =
      xor (total (update (fun e => some (g e)) (edgeOf d i j) none) d i (P.erase i)) (g' (edgeOf d i j)) :=
    total_take m rfl (update_self ..) fun k _ c => by rw [update_of_ne fun e => c (edge_inj e).2.2, h k c]
  rw [a _ fun k c => update_of_ne (fun e => c (edge_inj e).2.2) .., a g fun _ _ => rfl, update_self, xor_assoc]
theorem keyOf_off {g : Edge → Key} {d i P e} (h : ∀ j ∈ P.erase i, edgeOf d i j ≠ e) (u : Key) :
    keyOf (update g e u) d i P = keyOf g d i P := total_congr fun j m => by rw [update_of_ne (h j m)]
theorem flip_inv (e : Edge) (δ : Key) : Involutive fun g : Edge → Key => update g e (xor (g e) δ) := fun g => by
  simp [xor_twice]

theorem under_edge {m : Mid} (f : Fits m) (K) (e : Edge) {F : Key → Record → (Edge → Key) → ℝ≥0∞} {B : (Handle → Key) → Key × Mid → ℝ≥0∞}
    (h : ∀ u m', Fits m' → m'.1 = m.1.show e → Under m' K (F u m'.1) fun n => B n (u, m')) :
    Under m K (fun g => F (g e) (m.1.show e) g) fun n => mean (fixed (ans G n) (midEdge e m)) (B n) := by
  have nms : names (m.1.show e) K = names m.1 K := by funext nm h; simp only [names, show_star]
  have fibre (u) (o : m.2 e = none) (g) : Meets (m.1.show e, update m.2 e (some u)) K g ↔ Meets m K g ∧ g e = u := by
    simp only [Meets, show_star]
    refine ⟨fun c => ⟨⟨fun e' v w => c.1 e' v ?_, c.2⟩, c.1 e u (update_self ..)⟩, fun c => ⟨fun e' v w => ?_, c.1.2⟩⟩
    · rwa [update_of_ne fun q => by simp [q, o] at w]
    · by_cases q : e' = e
      · subst q; rw [update_self] at w; cases w; exact c.2
      · exact c.1.1 e' v (by rwa [update_of_ne q] at w)
  unfold midEdge Under
  cases o : m.2 e with
  | some u =>
    have := h u m f (f.old o).symm
    simp only [Option.elim, fixed_pure, mean_pure, f.old o]
    exact (mass_congr (fun _ => .rfl) fun g c => by rw [c.1 e u o]).trans_le this
  | none =>
    have nr : ¬ m.1.read e := fun c => by simpa [o] using (f.read e).1 c
    by_cases l : m.1.Last e
    · obtain ⟨y, hy, j, hj, ej, all⟩ := id l
      have ot : m.1.others e.2.1 e.2.2 = y.1.erase e.2.2 := by rw [Record.others, hy]; rfl
      let u := xor (total m.2 e.2.1 e.2.2 (y.1.erase e.2.2)) (K (e.2.1, e.2.2))
      have solved (g) (c : Meets m K g) : g e = u := by
        have := total_take (v := fun e => some (g e)) (w := m.2) hj rfl (ej ▸ o) fun k hk q => by
          obtain ⟨v, w⟩ := Option.isSome_iff_exists.1 ((f.read _).1 (all k (mem_erase.2 ⟨q, hk⟩)))
          rw [w, c.1 _ v w]
        rw [← ej] at this
        rw [show u = _ from congrArg (xor _) ((c.2 _ _ y hy).symm.trans this), xor_left]
      have := h u _ (f.new e u) rfl
      unfold Under at this
      rw [nms, mass_congr (fibre u o) fun _ _ => rfl, mass_congr (F := 1) (fibre u o) fun _ _ => rfl,
        mass_congr (C' := Meets m K) (fun g => and_iff_left_of_imp (solved g)) fun _ _ => rfl,
        mass_congr (F := 1) (C' := Meets m K) (fun g => and_iff_left_of_imp (solved g)) fun _ _ => rfl] at this
      refine (mass_congr (fun _ => .rfl) fun g c => by rw [solved g c]).trans_le (this.trans_eq ?_)
      congr 2; funext nm
      simp only [Option.elim, if_pos l, ot, fixed_map, mean_map]
      have : names m.1 K nm (e.2.1, e.2.2) = K (e.2.1, e.2.2) := if_pos (by rw [hy]; rfl)
      exact ((mean_pure ..).trans (by rw [ans, this])).symm
    · have key (shift : Key → (Edge → Key) → Edge → Key) (inv : ∀ δ, Involutive (shift δ))
          (keep : ∀ δ g, Meets m K g → Meets m K (shift δ g)) (move : ∀ δ g, shift δ g e = xor (g e) δ) :
          mass (Meets m K) (fun g => F (g e) (m.1.show e) g) ≤ mass (Meets m K) 1 * mean (unif Key) fun u => mean (unif _) fun nm =>
            B (names m.1 K nm) (u, m.1.show e, update m.2 e (some u)) :=
        mass_split (f := fun g => g e) (F := fun u => F u (m.1.show e)) shift inv keep move fun u => by
          have := h u _ (f.new e u) rfl
          unfold Under at this
          rwa [nms, mass_congr (fibre u o) fun _ _ => rfl, mass_congr (F := 1) (fibre u o) fun _ _ => rfl] at this
      simp only [Option.elim, if_neg l, fixed_map, mean_map]
      refine le_of_le_of_eq ?_ (congrArg _ ((mean_comm ..).trans (congrArg _ (funext fun nm =>
        ((mean_bind ..).trans (congrArg _ (funext fun u => mean_pure ..))).symm))))
      have unread {e' : Edge} (n : ¬ m.1.read e') (g : Edge → Key) (w) (c : ∀ e u, m.2 e = some u → g e = u) (e'' u)
          (q : m.2 e'' = some u) : update g e' w e'' = u := by
        rw [update_of_ne fun z => n ((f.read _).2 (by simp [← z, q]))]; exact c _ _ q
      by_cases inside : ∃ y ∈ m.1.star e.2.1 e.2.2, ∃ j ∈ y.1.erase e.2.2, e = edgeOf e.2.1 e.2.2 j
      · obtain ⟨y, hy, j, hj, ej⟩ := inside
        obtain ⟨k, hk, nk⟩ : ∃ k ∈ (y.1.erase e.2.2).erase j, ¬ m.1.read (edgeOf e.2.1 e.2.2 k) := by
          by_contra c; push Not at c; exact l ⟨y, hy, j, hj, ej, c⟩
        have ne : edgeOf e.2.1 e.2.2 k ≠ e := fun q => (mem_erase.1 hk).1 (edge_inj (q.trans ej)).2.2
        let e' := edgeOf e.2.1 e.2.2 k
        refine key (fun δ g => update (update g e' (xor (g e') δ)) e (xor (g e) δ)) (fun δ g => ?_) (fun δ g c => ⟨?_, ?_⟩)
          fun δ g => update_self ..
        · funext z
          by_cases a : z = e
          · subst a; simp [xor_twice]
          by_cases b : z = e'
          · subst b; simp [update_of_ne ne, xor_twice, e']
          · simp [update_of_ne a, update_of_ne b]
        · exact unread nr _ _ (unread nk _ _ c.1)
        · intro d i z hz
          rw [← c.2 d i z hz]
          by_cases q : d = e.2.1 ∧ i = e.2.2
          · obtain ⟨rfl, rfl⟩ := q
            obtain rfl : z = y := Option.some.inj (hz.symm.trans hy)
            have one := keyOf_shift (g := update g e' (xor (g e') δ)) (d := e.2.1) hj δ
            rw [← ej, update_of_ne ne.symm] at one
            rw [one, keyOf_shift (mem_of_mem_erase hk), xor_twice]
          · rw [keyOf_off fun a _ w => q ⟨(edge_inj (w.trans ej)).1, (edge_inj (w.trans ej)).2.1⟩,
              keyOf_off fun a _ w => q ⟨(edge_inj w).1, (edge_inj w).2.1⟩]
      · refine key (fun δ g => update g e (xor (g e) δ)) (flip_inv e) (fun δ g c => ⟨unread nr _ _ c.1, fun d i z hz => ?_⟩)
          fun δ g => update_self ..
        rw [← c.2 d i z hz]
        exact keyOf_off (fun a ha w => by subst w; exact inside ⟨z, hz, a, ha, rfl⟩) _
theorem under_edges (K) (e : Party → Edge) (l : List Party) : ∀ {m : Mid}, Fits m →
    ∀ {F : ByParty Key → Record → (Edge → Key) → ℝ≥0∞} {B : (Handle → Key) → ByParty Key × Mid → ℝ≥0∞},
    (∀ u m', Fits m' → Under m' K (F u m'.1) fun n => B n (u, m')) →
    Under m K (fun g => F (reads g e l) (l.foldl (fun s j => s.show (e j)) m.1) g) fun n => mean (fixed (ans G n) (midEdges e l m)) (B n) := by
  induction l with
  | nil => intro m f F B h; simp only [midEdges, fixed_pure, mean_pure]; exact h _ m f
  | cons j l ih =>
    intro m f F B h
    have := under_edge (G := G) f K (e j) (F := fun u s g => F (update (reads g e l) j (some u)) (l.foldl (fun s j => s.show (e j)) s) g)
      (B := fun n r => mean (fixed (ans G n) (midEdges e l r.2)) fun t => B n (update t.1 j (some r.1), t.2)) fun u m' f' _ =>
        ih f' (F := fun y => F (update y j (some u))) (B := fun n t => B n (update t.1 j (some u), t.2)) fun y => h _
    simp only [midEdges, fixed_bind, fixed_map, mean_bind, mean_map]; exact this

variable (G)
def endR (b : Bool) (s : Record) : ℝ≥0∞ := ind (b ∧ ¬ s.bad)
theorem lost (g : Edge → Key) (p : Prog Call Call.Reply Bool) (s : Record) (h : s.bad) :
    val (fun x s => .pure (realAt G g x s)) endR p s = 0 := by
  induction p generalizing s with
  | ret a => exact (val_ret ..).trans (ind_neg fun c => c.2 h)
  | draw q k ih => rw [val_draw]; simp [ih _ s h, avg]
  | ask x k ih =>
    rw [val_ask, avg_pure]
    refine ih _ _ ?_
    cases x with
    | ask => exact h
    | edge => exact show_bad h _
    | send => exact shows_bad (send_bad (.inl h)) ..
    | free => simp [realAt, Record.release, h]
theorem under_run (p : Prog Call Call.Reply Bool) : ∀ m K, Fits m →
    Under m K (fun g => val (fun x s => .pure (realAt G g x s)) endR p m.1)
      fun n => val (fun x m => fixed (ans G n) (mid x m)) (fun b m => endR b m.1) p m := by
  induction p with
  | ret a => intro m K _; simp only [val_ret, Under, mean_const, mass_const, le_refl]
  | draw q k ih =>
    intro m K f
    simp only [val_draw, Under, Common.avg_eq_mean, mass_mean]
    rw [mean_comm, ← mean_mul]
    exact mean_mono _ fun b _ => ih b m K f
  | ask x k ih =>
    intro m K f
    simp only [val_ask, avg_pure]
    cases x with
    | ask d i κ a =>
      have e (n) : fixed (ans G n) (mid (.ask d i κ a) m) = .pure (G (d, i, κ, a), m) := rfl
      simp only [e, avg_pure]; exact ih _ m K f
    | free d i a o =>
      have e (n) : fixed (ans G n) (mid (.free d i a o) m) = .pure ((), m.1.release d i a o, m.2) := rfl
      simp only [e, avg_pure]; exact ih () (m.1.release d i a o, m.2) K ⟨f.read, f.sent⟩
    | edge e =>
      exact under_edge f K e (F := fun u s g => val (fun x s => .pure (realAt G g x s)) endR (k u) s)
        (B := fun n r => val (fun x m => fixed (ans G n) (mid x m)) (fun b m => endR b m.1) (k r.1) r.2) fun u m' f' _ => ih u m' K f'
    | send d i P I r =>
      by_cases again : (d, i) ∈ m.1.sent
      · refine le_of_eq_of_le ((mass_congr (fun _ => .rfl) fun g _ => lost G g _ _ (shows_bad (send_bad (.inr again)) ..)).trans ?_) zero_le
        simp [mass]
      have no : m.1.star d i = none := by by_contra c; exact again (f.sent d i (Option.isSome_iff_ne_none.2 c))
      let msg (κ : Key) (a : Attempt) := if a ∈ I then some (xor (r a) (G (d, i, κ, a))) else none
      let m' : Mid := (m.1.post d i P I r, m.2)
      let F (κ : Key) (g : Edge → Key) := val (fun x s => .pure (realAt G g x s)) endR (k (msg κ, reads g (fun j => edgeOf d j i) (P.erase i).sort))
        ((P.erase i).sort.foldl (fun s j => s.show (edgeOf d j i)) m'.1)
      let B (κ : Key) (n : Handle → Key) := mean (fixed (ans G n) (midEdges (fun j => edgeOf d j i) (P.erase i).sort m')) fun t =>
        val (fun x m => fixed (ans G n) (mid x m)) (fun b m => endR b m.1) (k (msg κ, t.1)) t.2
      have next (κ K') : Under m' K' (F κ) (B κ) := under_edges K' _ _ (f.send d i P I r)
        (F := fun y s g => val (fun x s => .pure (realAt G g x s)) endR (k (msg κ, y)) s) fun y m'' f'' => ih _ m'' K' f''
      have right (n) : avg (fixed (ans G n) (mid (.send d i P I r) m)) (fun t =>
          val (fun x m => fixed (ans G n) (mid x m)) (fun b m => endR b m.1) (k t.1) t.2) =
          B (if m.1.Waits d i P then n (d, i) else total m.2 d i (P.erase i)) n := by
        have : fixed (ans G n) (each 56 fun a => if a ∈ I then (fun u => some (xor (r a) u)) <$> midMask m d i P a else pure none) =
            .pure (msg (if m.1.Waits d i P then n (d, i) else total m.2 d i (P.erase i))) := by
          rw [fixed_eval]
          · simp only [eval_each, apply_ite (Hop.eval _), eval_map, eval_pure, midMask, eval_call, msg, ans]
            congr; funext a; split_ifs <;> rfl
          · refine noDraw_each fun a => ?_
            unfold midMask; split_ifs <;> first | exact noDraw_map _ (noDraw_call _) | trivial
        rw [mid, fixed_bind, this, PMF.pure_bind, fixed_map]; exact mean_map ..
      simp only [right]
      show Under m K (fun g => F (keyOf g d i P) g) _
      by_cases w : m.1.Waits d i P
      · obtain ⟨j, hj, nj⟩ := id w
        have st : m'.1.star = update m.1.star d (update (m.1.star d) i (some (P, fun a => if a ∈ I then some (r a) else none))) := by
          simp only [m', Record.post, if_pos w]
        have st' (d' i') (c : (d', i') ≠ (d, i)) : m'.1.star d' i' = m.1.star d' i' := by
          rw [st]
          by_cases a : d' = d
          · subst a; rw [update_self, update_of_ne fun b => c (by rw [b])]
          · rw [update_of_ne a]
        have st'' : m'.1.star d i = some (P, fun a => if a ∈ I then some (r a) else none) := by rw [st, update_self, update_self]
        simp only [if_pos w, Under]
        rw [redraw (d, i)]
        refine mass_split (f := fun g => keyOf g d i P) (fun δ g => update g (edgeOf d i j) (xor (g (edgeOf d i j)) δ)) (flip_inv _)
          (fun δ g c => ⟨fun e u q => ?one, fun d' i' z hz => ?two⟩) (fun δ g => keyOf_shift hj δ) fun u => ?three
        case one => rw [update_of_ne fun z => nj ((f.read _).2 (by simp [← z, q]))]; exact c.1 _ _ q
        case two =>
          rw [← c.2 d' i' z hz]
          exact keyOf_off (fun a _ q => by obtain ⟨rfl, rfl, -⟩ := edge_inj q; simp [no] at hz) _
        · have iff (g) : Meets m' (update K (d, i) u) g ↔ Meets m K g ∧ keyOf g d i P = u := by
            refine ⟨fun c => ⟨⟨c.1, fun d' i' z hz => ?_⟩, (c.2 d i _ st'').trans (update_self ..)⟩, fun c => ⟨c.1.1, fun d' i' z hz => ?_⟩⟩
            · have ne : (d', i') ≠ (d, i) := fun q => by cases q; simp [no] at hz
              exact (c.2 d' i' z (st' d' i' ne ▸ hz)).trans (update_of_ne ne ..)
            · by_cases q : (d', i') = (d, i)
              · cases q; obtain rfl := Option.some.inj (hz.symm.trans st''); rw [update_self]; exact c.2
              · rw [update_of_ne q]; exact c.1.2 d' i' z (st' d' i' q ▸ hz)
          have := next u (update K (d, i) u)
          unfold Under at this
          rw [mass_congr iff fun _ _ => rfl, mass_congr (F := 1) iff fun _ _ => rfl] at this
          refine this.trans_eq (congrArg _ (congrArg _ (funext fun nm => ?_)))
          have e : names m.1 K (update nm (d, i) u) = names m'.1 (update K (d, i) u) nm := by
            funext h
            by_cases q : h = (d, i)
            · subst q; simp [names, no, st'']
            · simp only [names, st' h.1 h.2 q, update_of_ne q]
          rw [e, show names m'.1 (update K (d, i) u) nm (d, i) = u by simp [names, st'']]
      · have st : m'.1.star = m.1.star := by simp only [m', Record.post, if_neg w]
        have := next (total m.2 d i (P.erase i)) K
        have e1 : Meets m' K = Meets m K := by funext g; simp only [Meets, st]; rfl
        have e2 : names m'.1 K = names m.1 K := by funext nm h; simp only [names, st]
        simp only [if_neg w, Under, e1, e2] at this ⊢
        refine (mass_congr (fun _ => .rfl) fun g c => congrArg (F · g) (total_congr fun j hj => ?_)).trans_le this
        obtain ⟨v, q⟩ := Option.isSome_iff_exists.1 ((f.read _).1 (by_contra fun z => w ⟨j, hj, z⟩))
        rw [q, c.1 _ v q]
end Graupel.Falls.Gate
