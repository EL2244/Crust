import Graupel.Flat.Proof.Agree.Host
import Graupel.Proof.UpJoinSend
/-! # Flat Graupel, from pads to sums: the masked values in both games -/
noncomputable section
namespace Graupel.Flat.Agree.Ground
open Classical Finset Function Common Common.Hop
open Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Up (val_call avg_under host_on law_side yields_side val_route val_yields)
open scoped ENNReal
variable {E : Evaluator} {β δ : Type} {G : Ground E} {w : World E} {j : Party} {x : Place E} {m : Masked} {c : Context}

/-! ## One value under its pad -/
theorem avg_read (m : Masked) (v : m.Pad) (F : m.Pad → ℝ≥0∞) :
    avg (unif m.Pad) F = avg (unif Pads) fun p => F (v + m.read p) := by
  have add (a b : Pads) : m.read (a + b) = m.read a + m.read b := by cases m <;> rfl
  have onto (b : m.Pad) : ∃ a, m.read a = b := by
    cases m
    exacts [⟨(b, 0), rfl⟩, ⟨(0, b, 0), rfl⟩, ⟨(0, 0, b, 0), rfl⟩, ⟨(0, 0, 0, b, 0), rfl⟩, ⟨(0, 0, 0, 0, b), rfl⟩]
  have one (b : m.Pad) : (avg (unif Pads) fun p => F (v + m.read p)) = avg (unif Pads) fun p => F (b + (v + m.read p)) := by
    obtain ⟨a, rfl⟩ := onto b
    refine (Up.avg_shift a _).trans (congrArg _ (funext fun p => congrArg F ?_))
    rw [add]; abel
  symm
  calc _ = avg (unif m.Pad) fun b => avg (unif Pads) fun p => F (b + (v + m.read p)) :=
        (Hyb.avg_const ..).symm.trans (congrArg _ (funext one))
    _ = avg (unif Pads) fun p => avg (unif m.Pad) fun b => F (b + (v + m.read p)) := Hyb.avg_comm ..
    _ = _ := (congrArg _ (funext fun p => (Up.avg_shift _ F).symm)).trans (Hyb.avg_const ..)
variable (G w j x m c) in
/-- The pad of party j: fixed by the others if j is last, and else uniform. -/
def padLaw : PMF Pads := if G.Last w j x m c then .pure (G.rest w j x m c) else unif Pads
theorem left_pad (d : G.Due w j x m c) (v : m.Pad) (F) : Hop.val G.PL F (padL m c x.signers j) (w.asked, w.memo) =
    avg (G.padLaw w j x m c) fun p => F (m.read p) ((w.send j x m c v p).asked, (w.send j x m c v p).memo) := by
  rw [val_map, val_pad _ _ _ d.1, Up.Pad.next, d.2.1]
  refine congrArg (avg · _) (if_congr (forall₂_congr d.2.2) rfl rfl)
theorem right_send {st st' : Summed} {sum : Lower m.Pad} {v s : m.Pad}
    (h : G.Last w j x m c → (∀ F, Hop.val G.PR F sum st = F s st') ∧ G.Fits w j x m c v s) (F) :
    Hop.val G.PR F (w.toLate.send G.C j x m c sum) st = avg (G.padLaw w j x m c) fun p =>
      F (v + m.read p, (w.send j x m c v p).toLate) (if G.Last w j x m c then st' else st) := by
  rw [Late.send, padLaw, val_map]
  by_cases l : G.Last w j x m c
  · rw [if_pos l, if_pos l, if_pos l, val_map, (h l).1, avg_pure, (h l).2]; rfl
  · rw [if_neg l, if_neg l, if_neg l, val_sample, avg_read m v]; rfl

/-! ## Noise -/
theorem yields_noised (v) (F : δ → _ → ℝ≥0∞) (s) :
    Yields (Hop.val G.PL F · s) (noised G.C G.d drawL j x m c v) (G.noise j x m c v) := (G.yields_drawL F s _).map _
theorem yields_dithered (F : δ → _ → ℝ≥0∞) (s) : Yields (Hop.val G.PL F · s) (dithered G.C G.d drawL j x) (G.y j x) :=
  (yields_noised _ F s).map _
theorem val_each {n : ℕ} {f : Fin n → Boxing β} {v : Fin n → β} {z : Fin n → PrfCall}
    (h : ∀ b F l, Hop.val G.PH F (f b) l = F (v b) (z b :: l)) (F l) :
    Hop.val G.PH F (each n f) l = F v ((List.ofFn z).reverse ++ l) := by
  induction n generalizing l with
  | zero => exact (val_pure ..).trans (congrArg (F · l) (Subsingleton.elim _ _))
  | succ n ih =>
    rw [each, val_bind, h, val_bind, ih fun b => h b.succ, val_pure, List.ofFn_succ, List.reverse_cons, List.append_assoc]
    exact congrArg (F · _) (Fin.cons_self_tail v)
theorem sum_honest {β : Type} [AddCommMonoid β] (C S : Finset Party) (f : Party → β) : ∑ a, f (honest C S a) = ∑ k ∈ S \ C, f k := by
  rw [← sum_coe_sort (S \ C)]; exact ((S \ C).orderIsoOfFin rfl).toEquiv.sum_comp fun j => f j
theorem val_total (y : Sums.Fix) (b) (m : Masked) (c v u F l) :
    Hop.val G.PH F (added E G.C G.d pull y b m c v u) l = F (G.total y b m c v) (G.cells y m c ++ l) := by
  refine (val_map ..).trans ((val_each (z := fun a => let k := honest G.C y.signers a; noiseCell k (y.strings k) m c)
    (v := fun a => let k := honest G.C y.signers a; G.draws (noiseCell k (y.strings k) m c))
    (fun a F l => G.val_pull (noiseCell (honest G.C y.signers a) (y.strings _) m c) F l) ..).trans (congrArg (F · _) ?_))
  exact sum_honest G.C y.signers fun k => noisy E (G.d.origin G.C b y.k y.signers k) m (v k (G.d.share G.C k))
    (G.draws (noiseCell k (y.strings k) m c))

/-! ## The sums below -/
section
variable {t : Box} {τ : Name} {h : Held} {μ : Bytes} {W : Rounded} {r : Report} {o : Pick}
theorem sum_fix {y : Sums.Fix} {b} (e : t.blocks[y.no]? = some b) (e' : t.stage y.τ = .new) (ok : (y.no, y.k) ∉ t.used ∧
    t.used.length < 2 ^ 60 ∧ G.T ≤ #y.signers ∧ E.passes (G.block y b.2)) (F l) :
    Hop.val G.PR F ((·.getD 0) <$> summed (.fix y)) ((G.d, t), l) = F (G.shown y b.2).1 ((G.d,
      { t.put y.τ (.fixed ⟨y, b.1, b.2, (G.shown y b.2).2⟩) with used := (y.no, y.k) :: t.used }), G.cells y .w ⟨y.τ.1, y.τ.2, 0⟩ ++ l) := by
  rw [val_map, sum_op]; simp only [Sums.Code.serve, e, e']
  refine (congrArg (Hop.val _ _ · _) (if_pos ok)).trans ((val_map ..).trans ((val_map ..).trans ?_))
  exact val_total y _ .w ..
theorem sum_opens (e : t.stage τ = .fixed h) (msg W F l) :
    Hop.val G.PR F ((·.getD 0) <$> summed (.opens τ c msg W)) ((G.d, t), l) =
      F (G.keyed h c) ((G.d, t.put τ (.opened h (G.mu msg) W)), G.cells h.x .key c ++ l) := by
  rw [val_map, sum_op]; simp only [Sums.Code.serve, e]
  exact (G.yields_mu (G.yields_upH _ l) msg _).trans ((val_map ..).trans ((val_map ..).trans (val_total ..)))
theorem sum_tell (e : t.stage τ = .opened h μ W) (f : r.Formed) (p : G.steer μ W r = some o) (F l) :
    Hop.val G.PR F ((·.getD 0) <$> summed (.tell τ c r)) ((G.d, t), l) =
      F (G.told h c o) ((G.d, t.put τ (.told h μ r o)), G.cells h.x .value c ++ l) := by
  rw [val_map, sum_op]; simp only [Sums.Code.serve, e]
  refine (congrArg (Hop.val _ _ · _) (if_pos f)).trans ((G.yields_pick (G.yields_upH _ l) _ _ _).trans ?_)
  rw [show pickAt _ _ _ _ = some o from p]
  exact (val_map ..).trans ((val_map ..).trans (val_total ..))
theorem val_closed (h : Held) (y : Mark) (a : Prop) (F l) : Hop.val G.PH F (G.code.closed h y a) l =
    F (if a then G.locked h y else 0, G.answered h y)
      (G.cells h.x .response y.response ++ ((if a then G.cells h.x .lock y.lock else []) ++ l)) := by
  refine (G.yields_mats (G.yields_upH _ l) _ _ _ _ _ _).trans ?_
  by_cases u : a
  · simp only [if_pos u]
    exact (val_bind ..).trans ((val_total ..).trans ((val_bind ..).trans ((val_total ..).trans (val_pure ..))))
  · simp only [if_neg u]
    refine (val_bind ..).trans ((val_pure ..).trans ((val_bind ..).trans ((val_total ..).trans ((val_pure ..).trans ?_))))
    exact congrArg (fun v => F (v, _) _) (funext fun π => by simp)
theorem sum_close {y : Mark} {a : Prop} (e : G.Closes w τ h y a) (F l) :
    Hop.val G.PR F ((·.getD 0) <$> summed (.close τ y a)) ((G.d, w.t), l) = F (if a then G.locked h y else 0, G.answered h y)
      ((G.d, { w.t.put τ .over with closed := if a then y :: w.t.closed else w.t.closed }),
        G.cells h.x .response y.response ++ ((if a then G.cells h.x .lock y.lock else []) ++ l)) := by
  obtain ⟨rid, I, μ, ⟨v, i, d⟩, res, α, o, r, val⟩ := y
  obtain ⟨rfl, ⟨e, rfl⟩ | ⟨W, e, f, n, p⟩⟩ := e
  · rw [val_map, sum_op]; simp only [Sums.Code.serve, e]
    exact (val_map ..).trans (val_closed ..)
  · rw [val_map, sum_op]; simp only [Sums.Code.serve, e]
    refine (congrArg (Hop.val _ _ · _) (if_pos ⟨f, n⟩)).trans ((G.yields_pick (G.yields_upH _ l) _ _ _).trans ?_)
    rw [show pickAt _ _ _ _ = some o from p]
    exact (val_bind ..).trans ((val_pure ..).trans ((val_map ..).trans (val_closed ..)))
end

/-! ## The four requests -/
theorem moves {w : World E} {a : Prop} {b : Box} {l : List PrfCall} {P : Prop} (h : a → P) {F' : Summed → ℝ≥0∞} {v : ℝ≥0∞}
    (le : ∀ b' l', w.Moves a b' l' (b' = b ∧ l' = l ∧ P) → v ≤ F' ((G.d, b'), l')) :
    v ≤ F' (if a then ((G.d, b), l) else ((G.d, w.t), w.read)) := by
  split_ifs with u
  exacts [le _ _ ⟨fun _ => ⟨rfl, rfl, h u⟩, (absurd u ·)⟩, le _ _ ⟨(absurd · u), fun _ => ⟨rfl, rfl⟩⟩]
theorem sim_fix {n t L} (a : G.Ready w (.fix n j t L x)) : G.Sim w (.fix n j t L x) := fun F F' le => by
  rw [left_op, right_op, sending, imitating, val_map, sendW]
  refine (yields_dithered _ _ _).trans_le ?_
  beta_reduce
  rw [val_map, left_pad a.1 (G.onW j x)]
  refine le_of_le_of_eq ?_ (right_send (v := G.onW j x) (fun l => have b := a.2 l
    ⟨sum_fix (y := w.ask j t L x) b.1 b.2.1 ⟨b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2.1⟩ (l := w.read), b.2.2.2.2.2.2⟩) _).symm
  refine avg_le_avg fun p _ => moves (F' := fun s => F' (_, _, s)) (P := True) (fun _ => trivial) fun b l u => ?_
  exact le _ _ ⟨p, b, l, rfl, rfl, fun v => ⟨(u.1 v).1, (u.1 v).2.1⟩, u.2⟩
theorem sim_opens {msg W} (a : G.Ready w (.opens j x c msg W)) : G.Sim w (.opens j x c msg W) := fun F F' le => by
  obtain ⟨h, e⟩ : ∃ h, G.Last w j x .key c → w.t.stage x.name = .fixed h ∧ G.Fits w j x .key c (G.onKey j x c) (G.keyed h c) := by
    by_cases l : G.Last w j x .key c
    exacts [(a.2 l).imp fun _ u _ => u, ⟨G.first w j ⟨∅, 0⟩ (fun _ => none) x, (absurd · l)⟩]
  rw [left_op, right_op, sending, imitating, val_map, sendKey]
  refine (yields_noised _ _ _ _).trans_le ?_
  beta_reduce
  rw [val_map, left_pad a.1 (G.onKey j x c), right_send (v := G.onKey j x c) fun l =>
    ⟨sum_opens (e l).1 msg W (l := w.read), (e l).2⟩]
  refine avg_le_avg fun p _ => moves (F' := fun s => F' (_, _, s)) (fun l => (e l).1) fun b l u => ?_
  exact le _ _ ⟨p, b, l, rfl, rfl, fun v => ⟨h, (u.1 v).2.2, (u.1 v).1, (u.1 v).2.1⟩, u.2⟩
theorem listed_tell (s : Record E) {r o} (y) : (s.note G.top G.table (.tell j x c r o) y).listed = s.listed := by
  simp only [Record.note]; split <;> rfl
theorem sim_tell {r o} (a : G.Ready w (.tell j x c r o)) : G.Sim w (.tell j x c r o) := fun F F' le => by
  obtain ⟨h, μ, W, e⟩ : ∃ h μ W, G.Last w j x .value c → w.t.stage x.name = .opened h μ W ∧ r.Formed ∧
      G.steer μ W r = some o ∧ G.Fits w j x .value c (G.onValue j x c o) (G.told h c o) := by
    by_cases l : G.Last w j x .value c
    · obtain ⟨h, μ, W, u⟩ := a.2 l; exact ⟨h, μ, W, fun _ => u⟩
    · exact ⟨G.first w j ⟨∅, 0⟩ (fun _ => none) x, [], 0, (absurd · l)⟩
  rw [left_op, right_op, sending, imitating, val_map, sendValue]
  refine (yields_noised _ _ _ _).trans_le ?_
  beta_reduce
  rw [val_map, left_pad a.1 (G.onValue j x c o), right_send (v := G.onValue j x c o) fun l =>
    ⟨sum_tell (e l).1 (e l).2.1 (e l).2.2.1 (l := w.read), (e l).2.2.2⟩]
  refine avg_le_avg fun p _ => moves (F' := fun s => F' (_, _, s)) (fun l => (e l).1) fun b l u => ?_
  refine le_of_eq_of_le ?_ (le _ _ ⟨p, b, l, rfl, rfl, fun v => ⟨h, μ, W, (u.1 v).2.2, (u.1 v).1, (u.1 v).2.1⟩, u.2⟩)
  simp only [left, World.next, World.send, noted, listed_tell]
  rfl
theorem sim_close {y} (a : G.Ready w (.close j x y)) : G.Sim w (.close j x y) := fun F F' le => by
  obtain ⟨d, d', both, e⟩ := a
  obtain ⟨h, e⟩ : ∃ h, G.Last w j x .response y.response → G.Closes w x.name h y (G.Last w j x .lock y.lock) ∧
      (G.Last w j x .lock y.lock → G.Fits w j x .lock y.lock (G.onLock j x y) (G.locked h y)) ∧
      G.Fits w j x .response y.response (G.onZ j x y) (G.answered h y) := by
    by_cases l : G.Last w j x .response y.response
    exacts [(e l).imp fun _ u _ => u, ⟨G.first w j ⟨∅, 0⟩ (fun _ => none) x, (absurd · l)⟩]
  -- The send on the lock leaves the entries of the response as they are.
  let w₁ (p) := w.send j x .lock y.lock (G.onLock j x y) p
  have sent (p) : (w₁ p).sent .response = w.sent .response := update_of_ne (a := Masked.response) (a' := .lock) nofun ..
  have memo (p) : (w₁ p).memo ((.response, y.response), x.signers) = w.memo ((.response, y.response), x.signers) :=
    update_of_ne (a := ((Masked.response, y.response), x.signers)) (a' := ((.lock, y.lock), x.signers)) nofun ..
  have last (p) : G.Last (w₁ p) j x .response y.response ↔ G.Last w j x .response y.response := by
    simp only [Last, Late.Last, sent]
  have due (p) : G.Due (w₁ p) j x .response y.response := by simpa only [Due, sent, memo] using d'
  rw [left_op, right_op, sending, imitating, val_map, sendLast]
  refine (G.yields_mats (G.yields_upL _ _) _ _ _ _ _ _).trans_le ((yields_noised _ _ _ _).trans_le
    ((yields_noised _ _ _ _).trans_le ((yields_dithered _ _ _).trans_le ?_)))
  beta_reduce
  rw [val_bind, left_pad d (G.onLock j x y)]
  have right {s : LockShare × ResponseShare} {st} (l : G.Last w j x .lock y.lock → s.1 = G.locked h y) (l' : G.Last w j x .response y.response → s.2 = G.answered h y)
      (F : _ → Summed → ℝ≥0∞) : Hop.val G.PR F (do
        let u ← w.toLate.send G.C j x .lock y.lock (pure s.1); let u' ← u.2.send G.C j x .response y.response (pure s.2)
        pure ((u.1, u'.1), u'.2)) st = avg (G.padLaw w j x .lock y.lock) fun p =>
          avg (G.padLaw (w₁ p) j x .response y.response) fun p' => F ((G.onLock j x y + Masked.read .lock p,
            G.onZ j x y + Masked.read .response p'), ((w₁ p).send j x .response y.response (G.onZ j x y) p').toLate) st := by
    rw [val_bind, right_send (st' := st) (v := G.onLock j x y) fun u => ⟨fun _ => val_pure .., l u ▸ (e (both u)).2.1 u⟩]
    refine congrArg _ (funext fun p => ?_)
    rw [ite_self, val_bind, right_send (w := w₁ p) (st' := st) (v := G.onZ j x y) fun u => ⟨fun _ => val_pure .., by
      simpa only [Fits, rest, sent, memo, l' ((last p).1 u)] using (e ((last p).1 u)).2.2⟩, ite_self]
    exact congrArg _ (funext fun p' => val_pure ..)
  have step (p p' b l u) := le _ _ ⟨p, p', b, l, rfl, rfl, u⟩
  by_cases l : G.Last w j x .response y.response
  · rw [if_pos l, val_bind, sum_close (e l).1, right (fun u => if_pos u) fun _ => rfl]
    refine avg_le_avg fun p _ => ?_
    rw [val_bind, left_pad (due p) (G.onZ j x y)]
    exact avg_le_avg fun p' _ => (val_pure ..).trans_le (step p p' _ _ ⟨fun _ => ⟨h, (e l).1, rfl, rfl⟩, (absurd l ·)⟩)
  · rw [if_neg l, val_bind, val_pure, right (fun u => absurd (both u) l) (absurd · l)]
    refine avg_le_avg fun p _ => ?_
    rw [val_bind, left_pad (due p) (G.onZ j x y)]
    exact avg_le_avg fun p' _ => (val_pure ..).trans_le (step p p' _ _ ⟨(absurd · l), fun _ => ⟨rfl, rfl⟩⟩)
end Graupel.Flat.Agree.Ground
