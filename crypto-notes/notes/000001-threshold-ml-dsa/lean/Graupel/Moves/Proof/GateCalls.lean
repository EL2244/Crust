import Graupel.Adaptive.Whole.Proof.BoxGate
/-! # The gate: one call, before any continuations that are in order -/
noncomputable section
namespace Graupel.Falls.Gate
open Classical Finset Function Common Common.Hop
open scoped ENNReal
variable {G : Point → Opener} {nm : Handle → Key} {m : Mid} {l : Shown} {t : State} {o : Own} {o' : Spare}

theorem under_call (x : Call) (f : Fits m) (K) {F₀ : x.Reply → Record → (Edge → Key) → ℝ≥0∞} {B₀ : (Handle → Key) → x.Reply × Mid → ℝ≥0∞}
    (zero : ∀ r s g, s.bad → F₀ r s g = 0) (ih : ∀ r m K, Fits m → Under m K (F₀ r m.1) fun n => B₀ n (r, m)) :
    Under m K (fun g => F₀ (realAt G g x m.1).1 (realAt G g x m.1).2 g) fun n => mean (fixed (ans G n) (mid x m)) (B₀ n) := by
  cases x with
  | ask d i κ a =>
    have e (n) : fixed (ans G n) (mid (.ask d i κ a) m) = .pure (G (d, i, κ, a), m) := rfl
    simp only [e, mean_pure]; exact ih _ m K f
  | free d i a o =>
    have e (n) : fixed (ans G n) (mid (.free d i a o) m) = .pure ((), m.1.release d i a o, m.2) := rfl
    simp only [e, mean_pure]; exact ih () (m.1.release d i a o, m.2) K ⟨f.read, f.sent⟩
  | edge e => exact under_edge f K e (F := F₀) (B := B₀) fun u m' f' _ => ih u m' K f'
  | send d i P I r =>
    by_cases again : (d, i) ∈ m.1.sent
    · refine le_of_eq_of_le ((mass_congr (fun _ => .rfl) fun g _ => zero _ _ g (shows_bad (send_bad (.inr again)) ..)).trans ?_) zero_le
      simp [mass]
    have no : m.1.star d i = none := by by_contra c; exact again (f.sent d i (Option.isSome_iff_ne_none.2 c))
    let msg (κ : Key) (a : Attempt) := if a ∈ I then some (xor (r a) (G (d, i, κ, a))) else none
    let m' : Mid := (m.1.post d i P I r, m.2)
    let F (κ : Key) (g : Edge → Key) := F₀ (msg κ, reads g (fun j => edgeOf d j i) (P.erase i).sort)
      ((P.erase i).sort.foldl (fun s j => s.show (edgeOf d j i)) m'.1) g
    let B (κ : Key) (n : Handle → Key) := mean (fixed (ans G n) (midEdges (fun j => edgeOf d j i) (P.erase i).sort m')) fun t =>
      B₀ n ((msg κ, t.1), t.2)
    have next (κ K') : Under m' K' (F κ) (B κ) := under_edges K' _ _ (f.send d i P I r)
      (F := fun y => F₀ (msg κ, y)) fun y m'' f'' => ih _ m'' K' f''
    have right (n) : mean (fixed (ans G n) (mid (.send d i P I r) m)) (B₀ n) =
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
theorem late_call (x : Call) (h : Tied m l t o o') {F : Own → x.Reply × Mid × Shown → ℝ≥0∞} {F' : Spare → x.Reply × State → ℝ≥0∞}
    (zero : ∀ o r u, u.1.1.bad → F o (r, u) = 0) (ih : ∀ r m l t o o', Tied m l t o o' →
      mean (unif Own) (fun O => F (atop m.1 o O) (r, m, l)) ≤ mean (unif Spare) fun O' => F' (atop m.1 o' O') (r, t)) :
    mean (unif Own) (fun O => mean (leftAt G nm (atop m.1 o O) x (m, l)) (F (atop m.1 o O))) ≤
      mean (unif Spare) fun O' => mean (rightAt G (atop m.1 o' O') x t) (F' (atop m.1 o' O')) := by
  have order {ρ : Type} (f : ρ → x.Reply) (s : Record) (o o') : Ordered s o o'
      (fun y => mean (unif Own) fun O => F (atop s o O) (f y.1.1, y.1.2, y.2))
      fun y => mean (unif Spare) fun O' => F' (atop s o' O') (f y.1, y.2) := by
    refine ⟨fun r m l t h e => ?_, fun r m l b => by simp only [zero _ _ (m, l) b, mean_const]⟩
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
    · refine (mean_le _ fun O _ => mean_le _ fun r hr => (zero _ r.1 r.2 ?_).le).trans zero_le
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
      mean (unif Own) fun O => F (atop m'.1 o O) ((y, z.1.1), z.1.2, z.2)
    let Rs (o') (y : ByAttempt Opener) (t) := mean (State.edges (fun j => edgeOf d j i) (P.erase i).sort t) fun z =>
      mean (unif Spare) fun O' => F' (atop m'.1 o' O') ((y, z.1), z.2)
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
      have left : mean (unif Own) (fun O => mean (leftAt G nm (atop m.1 o O) (.send d i P I r) (m, l)) (F (atop m.1 o O))) =
          mean (unif _) fun u => Ls (update o (d, i) u) (msg fun a => xor (r a) (u (d, i, a))) := by
        rw [redraw (d, i)]
        refine congrArg _ (funext fun u => Eq.trans (congrArg _ (funext fun O => ?_)) (mean_comm ..))
        rw [top]
        refine left_send _ m l d i P I r (fun a => u (d, i, a)) (fun a => ?_) ..
        rw [midMask, if_pos w, lawWith_call]
        exact congrArg (fun x => PMF.pure (x, l)) (show atop m'.1 (update o (d, i) u) O (d, i) (d, i, a) = _ by simp [atop, st''])
      have right : mean (unif Spare) (fun O => mean (rightAt G (atop m.1 o' O) (.send d i P I r) t) (F' (atop m.1 o' O))) =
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
