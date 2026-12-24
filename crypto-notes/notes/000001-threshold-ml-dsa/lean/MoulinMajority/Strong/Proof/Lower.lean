import Common.Hops.Proof.ToolsHold
import MoulinMajority.Strong.Proof.Spread
/-! # The last step at a fixed hash, and the simulator with one write over the box that redraws points -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Spare
open Classical Function Shared.Games MoulinMajority.Reduction
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.Box (Caps Attempts Attempt Stage)
open Moulin.Proof.Chain (Cover rate centre width eCell swapped)
open Moulin.Proof.Chain.Dither (rd muOf pickAt pickOf one_le_swapped)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (gaussAt coin)
open scoped ENNReal
attribute [local irreducible] least Moulin.Proof.moved Moulin.Proof.first
open Common.Hop (Redraw.Call Redraw.Call.Reply Redraw.write calls_add calls_one calls_via leaves_true spends_of)
open Shared.Gauss.Core (highOf)
open Shared.Gauss.Core.Anew (Low askLow down look asks down_ask)
open Moulin.Proof.Chain.SetAt (down_map down_pure down_via down_set)
variable (C : Caps) {α β : Type}

/-! ## The last step -/
theorem fixed_mapM {g : Bytes → Out} {f : α → P β} {v : α → β} (h : ∀ a, fixed g (f a) = .pure (v a)) (l : List α) :
    fixed g (l.mapM f) = .pure (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, fixed_bind, h, PMF.pure_bind, fixed_bind, ih, PMF.pure_bind]; rfl
theorem calls_mapM {c : Bytes → Bool} {f : α → P β} {k : ℕ} (h : ∀ a, Law.Calls c (f a) k) (l : List α) :
    Law.Calls c (l.mapM f) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact calls_add (h a) fun _ => calls_add (m := 0) ih fun _ => trivial
def spot (H : Bytes → Out) (pk : PK) (m : Bytes) (σ : Sig) : Bytes := Shared.Gauss.Core.muOf H pk m ++ w1Encode (highOf H pk σ)
def Valid (H : Bytes → Out) (pk : PK) (m : Bytes) (σ : Sig) : Prop :=
  (size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H (spot H pk m σ))) ∧ KeyOnly.weight σ.h ≤ 55
def WinsAt (H : Bytes → Out) (E : Bytes → Prop) (o : Many) (s : Chain.State) : Prop := ∃ n ∈ s.named,
  (∀ σ ∈ o.2.take (C.opens + 1), Valid H (s.pk n.2) o.1 σ) ∧ ∃ σ ∈ o.2.take (C.opens + 1), E (spot H (s.pk n.2) o.1 σ)
variable (g : Bytes → Out)
theorem fixed_recompute (set pk m σ) : fixed g (recompute (Chain.read set) pk m σ) =
    .pure (Shared.Gauss.Core.muOf (rd g set) pk m, highOf (rd g set) pk σ, sampleInBall (rd g set σ.ct)) := by
  simp only [recompute, digest, fixed_bind, fixed_read', PMF.pure_bind, fixed_pure]; rfl
theorem fixed_accepts (set pk m σ) : fixed g (KeyOnly.accepts (Chain.read set) 55 pk m σ) = .pure (Valid (rd g set) pk m σ) := by
  simp only [KeyOnly.accepts, verify, fixed_bind, fixed_recompute, fixed_read', PMF.pure_bind, fixed_pure]; rfl
theorem fixed_marked (set pk o) : fixed g (marked C set pk o) =
    .pure ((o.2.take (C.opens + 1)).map fun σ => (σ, spot (rd g set) pk o.1 σ)) :=
  fixed_mapM (fun σ => by rw [fixed_map, fixed_recompute, PMF.pure_map]; rfl) _
theorem fixed_someAt (E o s) : fixed g (someAt C E o s) = .pure (decide (WinsAt C (rd g s.set) E o s)) := by
  unfold someAt WinsAt
  rcases s.named with _ | n
  · simp
  · simp only [Option.elim, fixed_bind, fixed_mapM (fixed_accepts g _ _ _), fixed_marked, PMF.pure_bind, fixed_pure]
    refine congrArg _ (decide_eq_decide.2 ?_)
    simp only [List.mem_map, Option.mem_def, Option.some.injEq, exists_eq_left', exists_exists_and_eq_and]
    exact and_congr_left fun _ => ⟨fun h σ m => h _ ⟨σ, m, rfl⟩, fun h _ ⟨σ, m, e⟩ => e ▸ h σ m⟩
theorem calls_marked (set pk o) : Law.Calls (fun _ => true) (marked C set pk o) ((C.opens + 1) * 3) :=
  Law.calls_mono (calls_mapM (fun _ => Law.calls_map.2 (Shared.Gauss.Core.calls_recompute (Chain.calls_read set) ..)) _)
    (Nat.mul_le_mul_right _ (List.length_take_le ..))
theorem calls_someAt (E o s) : Law.Calls (fun _ => true) (someAt C E o s) ((C.opens + 1) * 7) := by
  unfold someAt
  rcases s.named with _ | n
  · trivial
  refine Law.calls_mono (calls_add (n := (C.opens + 1) * 4) (m := (C.opens + 1) * 3) (Law.calls_mono (calls_mapM (k := 4) (fun σ => ?_) _)
    (Nat.mul_le_mul_right _ (List.length_take_le ..))) fun _ => calls_add (m := 0) (calls_marked ..) fun _ => trivial) (by omega)
  exact calls_add (m := 0) (calls_add (n := 3) (m := 1) (Shared.Gauss.Core.calls_recompute (Chain.calls_read _) ..)
    fun _ => calls_add (m := 0) (Chain.calls_read ..) fun _ => trivial) fun _ => trivial
theorem calls_sample {c : Bytes → Bool} {p : PMF α} {f : α → P β} {n : ℕ} (h : ∀ a, Law.Calls c (f a) n) :
    Law.Calls c (sample p >>= f) n := fun a _ => h a
theorem calls_seek (set n) : Law.Calls (fun _ => true) (seek set n) n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine calls_sample fun o => Law.calls_mono (calls_add (n := 1) (m := n) (Law.calls_map.2 (Chain.calls_read ..)) fun c => ?_) (by omega)
    split_ifs; exacts [trivial, ih]
theorem calls_ahead (r pk m set) : Law.Calls (fun _ => true) (ahead r pk m set) 4098 := by
  refine calls_add (n := 2) (m := 4096) (Chain.calls_digest (Chain.calls_read set) ..) fun _ =>
    calls_sample fun v => calls_sample fun b => ?_
  cases b
  exacts [trivial, calls_add (m := 0) (calls_seek ..) fun _ => trivial]

/-! ## The layer -/
abbrev Drawn := Pair × W
def listed (r : Row) (A : Mat) (T : W) (τ : Attempt) (Wq : W) (h : Ahead) : PMF (List Bytes × Drawn) :=
  (spread r A T τ (h.2.2.2.map (·.2))).map fun z => ((List.finRange 16).map (points r A h.1 (enc' 14 (z.2 + Wq))), z)
/-- The state after a commitment. -/
def after (s : Chain.State) (y : W × Attempts × Cover) : Option W × Chain.State := (some y.1, { s with tries := y.2.1, set := y.2.2 })
def lowHost : (x : Reduction.Ask) → Chain.State → Low Drawn (x.Reply × Chain.State)
  | .use (.commit no i m Wq), s => s.named.elim (pure (none, s)) fun n => (opening C s.tries no i).elim (pure (none, s)) fun τ =>
      (ahead n.1.row (s.pk n.2) m s.set).via askLow >>= fun h => .ask (.inl (.set (listed n.1.row s.A s.T τ Wq h))) fun z =>
        z.elim (pure (none, s)) fun z => (fun p => after s (closed s.A s.tries no i τ Wq s.set h z.2 p)) <$>
          (pickOffset n.1.row (Chain.read s.set) s.A h.1 (enc' 14 (z.2.2 + Wq))).via askLow
  | x, s => (reply (sparse C) x s).via askLow
def kept (s : Chain.State) : Bool := decide (∀ n ∈ s.named, Chain.Good n.1 s.A)
def lowLast (o : Many) (s : Chain.State) : P Bool := (· && kept s) <$> someAt C (s.set · = none) o s
def begin : PMF (Mat × Chain.State) := fixed (fun _ => 0) KeyOnly.start
theorem fixed_start : fixed g KeyOnly.start = begin := by
  simp only [begin, KeyOnly.start, fixed_bind, Shared.Gauss.Core.Anew.fixed_sample, fixed_pure]
def lower : Layer Mat Reduction.Ask.Reply Many Unit (Redraw.Call.Reply (X := Bytes) (S := Drawn) Out) Bool :=
  Chain.SetAt.layer begin (lowHost C) fun o s => (lowLast C o s).via askLow
def Other (x : Reduction.Ask) : Prop := ∀ no i m Wq, x ≠ .use (.commit no i m Wq)
theorem low_other {x} (hx : Other x) (s) : lowHost C x s = (reply (sparse C) x s).via askLow := by
  rcases x with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact (hx _ _ _ _ rfl).elim

/-! ## Its code at a fixed hash -/
abbrev Mid := Chain.State × ℕ × Cover
abbrev mass : ℝ := 2 * eCell
def lift : (z : Empty ⊕ Bytes) → Two Nothing (fun _ => Out) z | .inl e => e.elim | .inr y => g y
variable (new : Bool)
def mid (x : Reduction.Ask) (σ : Mid) : PMF (x.Reply × Mid) :=
  (down C.opens mass new (lift g) (lowHost C x σ.1) σ.2).map fun r => (r.1.1, r.1.2, r.2)
def midFin (o : Many) (σ : Mid) : ℝ≥0∞ := fixed (rd g σ.2.2) (lowLast C o σ.1) true
theorem mid_other {x} (hx : Other x) (s n L) :
    mid C g new x (s, n, L) = (fixed (rd g L) (reply (sparse C) x s)).map fun y => (y.1, y.2, n, L) := by
  rw [mid, low_other C hx, down_via, PMF.map_comp]; rfl
theorem room {k : Moulin.Proof.Class} {A : Mat} (G : Chain.Good k A) (T τ Wq h) (x : Bytes) :
    ((listed k.row A T τ Wq h).map fun z => x ∈ z.1) True ≤ .ofReal mass := by
  rw [listed, PMF.map_comp, ← mean_ind_true, mean_map]
  refine (le_of_eq (congrArg _ (funext fun w => ind_congr ?_))).trans ((spread_le G T τ _ fun w =>
    ind (∃ j, points k.row A h.1 (enc' 14 (w + Wq)) j = x)).trans ((mul_le_mul_right (point_rare ..) _).trans ?_))
  · simp only [comp, List.mem_map, List.mem_finRange, true_and]
  · rw [← ENNReal.ofReal_mul Chain.swapped_nonneg]
    have one : swapped ≤ 1.000001 := by simpa using Chain.swapped_le (k := 1) (by norm_num)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (one.trans (by norm_num)) (by unfold eCell; positivity))
theorem mid_refused {s : Chain.State} {no i} (h : s.named = none ∨ opening C s.tries no i = none) (m Wq t) :
    mid C g new (.use (.commit no i m Wq)) (s, t) = .pure (none, s, t) := by
  rcases e : s.named with _ | n
  · simp only [mid, lowHost, e, Option.elim, down_pure, PMF.pure_map]
  · simp only [mid, lowHost, e, h.resolve_left (by simp [e]), Option.elim, down_pure, PMF.pure_map]
theorem mean_mid {s : Chain.State} {k no i τ n} (e : s.named = some k) (G : Chain.Good k.1 s.A) (h : opening C s.tries no i = some τ)
    (hn : n < C.opens) (m Wq L F) : mean (mid C g new (.use (.commit no i m Wq)) (s, n, L)) F =
    mean (fixed (rd g L) (ahead k.1.row (s.pk k.2) m s.set)) fun a => mean (spread k.1.row s.A s.T τ (a.2.2.2.map (·.2))) fun z =>
      mean (unif (Fin 16 → Out)) fun o => let wt := enc' 14 (z.2 + Wq); let L' := if new then L.put (points k.1.row s.A a.1 wt) o else L
        let y := after s (closed s.A s.tries no i τ Wq s.set a z (pickOf (rd g L') k.1.row s.A s.set a.1 wt))
        F (y.1, y.2, n + 1, L') := by
  simp only [mid, lowHost, e, h, Option.elim, Shared.Gauss.Core.Anew.down_bind, down_via, mean_map, mean_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [down_set _ _ _ _ (t := (n, L)) ⟨hn, room G _ _ _ _⟩]
  simp only [listed, mean_bind, mean_map, down_map, down_via, Chain.Dither.fixed_steer, PMF.pure_map, mean_pure]
  refine congrArg _ (funext fun z => ?_)
  generalize points k.1.row s.A a.1 (enc' 14 (z.2 + Wq)) = y
  cases new
  · simp only [Bool.false_eq_true, if_false, mean_const]; rfl
  · simp only [if_true]
    exact (mean_map _ (Redraw.write L _) fun L' : Cover => let u := after s (closed s.A s.tries no i τ Wq s.set a z
      (pickOf (rd g L') k.1.row s.A s.set a.1 (enc' 14 (z.2 + Wq)))); F (u.1, u.2, n + 1, L')).symm.trans
      ((congrArg (mean · _) (Chain.SetAt.unif_write L y)).trans (mean_map ..))

/-! ## The box's two games as values at each fixed hash -/
def flat : (x : Redraw.Call Bytes Drawn ⊕ Empty) → ℕ × Cover → P (Two (Redraw.Call.Reply Out) Nothing x × ℕ × Cover)
  | .inl x, t => Shared.Gauss.Core.Anew.low C.opens mass new x t
  | .inr e, _ => e.elim
theorem down_flat (G) (p : Low Drawn α) (t) : down C.opens mass new G p t = fixed (fun y => G (.inr y)) (p.serve (flat C new) t) := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b t)
  | ask x k ih =>
    rcases x with x | e
    · exact (down_ask ..).trans ((congrArg (PMF.bind _) (funext fun r : _ × _ => ih r.1 r.2)).trans (fixed_bind ..).symm)
    · exact e.elim
def redrawn (B : Inner) : ℝ := (Hop.Redraw.game Out new C.opens mass).chance ((lower C).run B)
def midValue (B : Inner) : ℝ≥0∞ := mean begin fun y => Hop.val (mid C g new) (midFin C g) (B y.1) (y.2, 0, fun _ => none)
theorem on_value {σ : Type} (f : P (Mat × σ)) (h : (x : Reduction.Ask) → σ → P (x.Reply × σ)) (l : Many → σ → P Bool) (B : Inner) :
    fixed g (Hop.play f h l B) true =
      mean (fixed g f) fun y => Hop.val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (B y.1) y.2 := by
  rw [Hop.play, fixed_bind, Hop.bind_true]; exact congrArg _ (funext fun y => Hop.fixed_run ..)
theorem redrawn_eq (B : Inner) : ∃ p : P Bool, redrawn C new B = (lazy (fun _ => unif Out) p (fun _ => none) true).toReal ∧
    ∀ g, fixed g p true = midValue C g new B := by
  refine ⟨_, (Chain.SetAt.chance_proj Common.Hop.tools (f' := sample (begin.map fun y => (y.1, y.2, 0, fun _ => none)))
    (h' := fun x σ => (fun r => (r.1.1, r.1.2, r.2)) <$> (lowHost C x σ.1).serve (flat C new) σ.2)
    (l' := fun o σ => (lowLast C o σ.1).via (Chain.read σ.2.2)) id (fun G => ?_) (fun G x t => ?_) (fun G a t => ?_) B).trans
    (Hop.chance_on ..), fun g => ?_⟩
  · rw [Shared.Gauss.Core.Anew.fixed_sample]; exact (PMF.map_id _).symm
  · rw [down_flat, fixed_map]; exact (PMF.map_id _).symm
  · rw [down_via, PMF.map_comp, Chain.SetAt.fixed_read]; exact PMF.map_id _
  · rw [on_value, Shared.Gauss.Core.Anew.fixed_sample, mean_map, midValue]
    refine congrArg _ (funext fun y => congrArg₂ (Hop.val · · _ _) (funext fun x => funext fun σ => ?_) (funext fun o => funext fun σ => ?_))
    · rw [mid, down_flat, fixed_map]; rfl
    · rw [Chain.SetAt.fixed_read]; rfl

/-! ## The step by reprogramming -/
theorem calls_low {p : P α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls asks (p.via (askLow (S := Drawn))) n := by
  simpa using calls_via (k := 1) (c' := asks) (r := askLow (S := Drawn)) h fun z => calls_one _
theorem calls_sparse (r pk T u x) : Law.Calls (fun _ => true) (sparse C r pk T u x) 4130 := by
  obtain ⟨t, set⟩ := x
  cases u with
  | block no a => simp only [sparse, simulate]; split_ifs; exacts [fun _ _ => trivial, trivial]
  | test => trivial
  | release => trivial
  | commit no i m Wq =>
    simp only [sparse]; split
    swap; · trivial
    split_ifs
    swap; · trivial
    refine calls_add (n := 2) (m := 4128) (Chain.calls_digest (Chain.calls_read set) ..) fun _ =>
      calls_sample fun v => calls_sample fun b => ?_
    have rest (o : Option (Out × Chal)) {β : Type} (k : W → Option Pick → β) (mu Z) : Law.Calls (fun _ => true)
        ((o.elim (sample (unif W)) fun o => pure (Common.image pk.A Z - scale o.2 T) : P W) >>= fun w =>
          pickOffset r (Chain.read set) pk.A mu (enc' 14 (w + Wq)) >>= fun p => pure (k w p)) 32 :=
      calls_add (n := 0) (m := 32) (by cases o; exacts [fun _ _ => trivial, trivial]) fun _ =>
        calls_add (m := 0) (Chain.calls_steer (Chain.calls_read set) ..) fun _ => trivial
    cases b
    · exact calls_sample fun Z => Law.calls_mono (rest none _ _ Z) (by omega)
    · exact calls_add (n := 4096) (m := 32) (calls_seek ..) fun o => calls_sample fun Z => rest o _ _ Z
theorem calls_reply (x s) : Law.Calls (fun _ => true) (reply (sparse C) x s) 4130 := by
  cases x with
  | hashCall y => exact Law.calls_map.2 (Law.calls_mono (Chain.calls_read ..) (by omega))
  | publish => trivial
  | use u => simp only [reply]; split; exacts [Law.calls_map.2 (calls_sparse ..), trivial]
theorem calls_lowHost (x s) : Law.Calls asks (lowHost C x s) 4130 := by
  by_cases hx : Other x
  · rw [low_other C hx]; exact calls_low (calls_reply ..)
  obtain ⟨no, i, m, Wq, rfl⟩ : ∃ no i m Wq, x = .use (.commit no i m Wq) := by simpa [Other] using hx
  simp only [lowHost]
  cases s.named; · trivial
  cases opening C s.tries no i; · trivial
  refine calls_add (n := 4098) (m := 32) (calls_low (calls_ahead ..)) fun _ => ⟨Nat.zero_le _, fun z => ?_⟩
  cases z
  exacts [trivial, Law.calls_map.2 (calls_low (Chain.calls_steer (Chain.calls_read _) ..))]
theorem redrawn_near (B : Inner) (v : Gains) (M : ℕ) (hv : v.Bounds Reduction.Ask.isOra B) (hM : Common.Sends Reduction.Ask.isOra B M) :
    let n := 8 * (C.opens + 600) * (M + 2)
    Near (redrawn C true B) (redrawn C false B) (v.freshX 1 n C.opens mass) (v.freshE 1 n C.opens mass) := by
  have prof : (lower C).Profile Reduction.Ask.isOra (fun x => asks (S := Drawn) (.inl x)) id := by
    rintro (y | _ | _) s h <;> try cases h
    refine ⟨(Chain.read s.set y).via askLow, ?_, fun k => ?_⟩
    · simp only [lower, Chain.SetAt.layer, lowHost, reply, Chain.read]; cases s.set y <;> rfl
    · unfold Chain.read; cases s.set y; exacts [⟨rfl, le_rfl, fun _ => trivial⟩, trivial]
  have own := (Common.Hop.tools.owns _ _ _ _ _ _ _ _ (lower C) Reduction.Ask.isOra asks B M hM).1 (fun _ => True) (8 * (C.opens + 600))
    ⟨fun _ => spends_of (fun _ _ => trivial) (leaves_true _),
      fun x u _ _ => spends_of (Law.calls_mono (calls_lowHost C x u) (by omega)) (leaves_true _),
      fun o u _ => calls_low (Law.calls_map.2 (Law.calls_mono (calls_someAt ..) (by omega)))⟩
  have pass := (Common.Hop.tools.passes _ _ _ _ _ _ _ _ (lower C) _ _ _ prof).1 ⟨Chain.State.start default 0⟩ B v (8 * (C.opens + 600) * (M + 2)) own hv
  have := Common.Hop.tools.redraws Bytes Drawn Out ((lower C).run B) _ C.opens mass true (by unfold mass eCell; positivity)
    (by convert pass using 2 with x; cases x <;> rfl)
  simpa [Gains.under, redrawn] using this
end MoulinMajority.Strong.Spare
