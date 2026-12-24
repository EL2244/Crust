import Graupel.Moves.Proof.Boxes
import Graupel.Moves.Proof.GateCalls
/-! # The gate with values given at any time: the bound -/
noncomputable section
namespace Graupel.Falls.Gate.Given
export Graupel.Reshare.Moves.Gates (Call Call.Reply realHost lateHost real late)
open Classical Finset Function Common Common.Hop
open scoped ENNReal

/-- The record after a value is given. -/
def noted (s : Record) (e : Edge) : Record :=
  { s with read := update s.read e true, bad := s.bad || s.read e || (s.star e.2.1 e.2.2).isSome }
/-- The host of the caller of the games on hidden keys. -/
def middle : (x : Call) → Mid → Below (x.Reply × Mid)
  | .inl x, m => mid x m
  | .inr (e, v), m => pure ((), noted m.1 e, update m.2 e (some v))
def caller (B : Caller Call.Reply) : Caller (Keyed.Call.Reply (N := Key) (fun _ => Opener) may) :=
  fun _ => (fun r => r.1 && !r.2.1.bad) <$> (B ()).serve middle (.start, fun _ => none)
theorem fits {m : Mid} (f : Fits m) (e v) : Fits (noted m.1 e, update m.2 e (some v)) := by
  refine ⟨fun e' => ?_, f.sent⟩
  by_cases c : e' = e
  · subst c; simp [noted]
  · simp only [noted, update_of_ne c, f.read]
theorem unseen {m : Mid} (f : Fits m) {e} (h : ¬ (noted m.1 e).bad) : m.2 e = none ∧ m.1.star e.2.1 e.2.2 = none := by
  simp only [noted, Bool.or_eq_true, f.read, Option.isSome_iff_ne_none, not_or, not_not] at h
  exact ⟨h.1.2, h.2⟩

/-! ## The real gate -/
variable (G : Point → Opener)
/-- The real host, where a given value is written into the table. -/
def realOn : (x : Call) → Record × (Edge → Key) → PMF (x.Reply × Record × (Edge → Key))
  | .inl x, (s, g) => .pure ((realAt G g x s).1, (realAt G g x s).2, g)
  | .inr (e, v), (s, g) => .pure ((), noted s e, update g e v)
theorem real_on (g : Edge → Key) (p : Prog Call Call.Reply Bool) : ∀ s W,
    val (fun x s => fixed (tabReal (G, g)) (realHost (fun e => call (Sum.inl e)) (fun z => call (Sum.inr z)) x s))
      (fun (b : Bool) s => ind (b ∧ ¬ s.1.bad)) p (s, W) = val (realOn G) (fun b s => endR b s.1) p (s, fun e => (W e).getD (g e)) := by
  induction p with
  | ret a => exact fun _ _ => (val_ret ..).trans (Eq.symm (val_ret ..))
  | draw d k ih => exact fun s W => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s W)).trans (val_draw ..).symm)
  | ask x k ih =>
    intro s W
    rw [val_ask, val_ask]
    rcases x with x | ⟨e, v⟩
    swap
    · refine (avg_pure ..).trans ((ih ..).trans (Eq.trans ?_ (avg_pure ..).symm))
      congr 2; funext e'
      by_cases c : e' = e
      · subst c; simp
      · simp only [update_of_ne c]
    let r : (y : Edge ⊕ Point) → Prog _ (Two (fun _ : Edge => Key) fun _ : Point => Opener)
        (Two (fun _ => Key) (fun _ => Opener) y)
      | .inl e => (W e).elim (call (Sum.inl e)) pure
      | .inr z => call (Sum.inr z)
    have route {α : Type} (p : Prog _ (Two (fun _ : Edge => Key) fun _ : Point => Opener) α) :
        fixed (tabReal (G, g)) (p.via r) = fixed (tabReal (G, fun e => (W e).getD (g e))) p := by
      induction p with
      | ret a => rfl
      | draw q k ih => exact congrArg q.bind (funext ih)
      | ask y k ih =>
        rcases y with e | z
        swap; · exact ih _
        have u : fixed (tabReal (G, g)) (r (.inl e)) = .pure ((W e).getD (g e)) := by simp only [r]; cases W e <;> rfl
        exact (fixed_bind _ (r (.inl e)) _).trans (by rw [u, PMF.pure_bind]; exact ih _)
    have host : Gate.realHost (fun e => (W e).elim (call (Sum.inl e)) pure) (fun z => call (Sum.inr z)) x s =
        (Gate.realHost (fun e => call (Sum.inl e)) (fun z => call (Sum.inr z)) x s).via r := by
      cases x <;> simp only [Gate.realHost, Common.via_map, Common.via_bind, via_each, via_ite, Common.via_pure, via_call, r]
    rw [realHost, fixed_map, host, route, real_at, PMF.pure_map]
    rw [realOn, avg_pure, avg_pure]; exact ih ..
theorem lost (p : Prog Call Call.Reply Bool) : ∀ s : Record × (Edge → Key), s.1.bad → val (realOn G) (fun b s => endR b s.1) p s = 0 := by
  induction p with
  | ret a => exact fun s h => (val_ret ..).trans (ind_neg fun c => c.2 h)
  | draw q k ih => intro s h; rw [val_draw]; simp [ih _ s h, avg]
  | ask x k ih =>
    intro s h
    refine (val_ask ..).trans ?_
    rcases x with (_ | _ | _ | _) | _ <;> refine (avg_pure ..).trans (ih _ _ ?_)
    exacts [h, show_bad h _, shows_bad (send_bad (.inl h)) .., by simp [realAt, Record.release, h], by simp [noted, h]]
/-- A value may be written at a point on which the set of tables does not depend. -/
theorem mass_write {C : (Edge → Key) → Prop} {e v} (free : ∀ g u, C g → C (update g e u)) {F} {c : ℝ≥0∞}
    (h : mass (fun g => C g ∧ g e = v) F ≤ mass (fun g => C g ∧ g e = v) 1 * c) : mass C (fun g => F (update g e v)) ≤ mass C 1 * c := by
  have move (u) (F : (Edge → Key) → ℝ≥0∞) : mass (fun g => C g ∧ g e = u) (fun g => F (update g e v)) = mass (fun g => C g ∧ g e = v) F := by
    have inv : Involutive fun g : Edge → Key => update g e (Equiv.swap u v (g e)) := fun g => by simp
    refine Eq.trans (tsum_congr fun g => ?_) (inv.toPerm.tsum_eq _)
    show _ = ind (C (update g e _) ∧ update g e _ e = v) * F (update g e _)
    by_cases q : g e = u
    · rw [show Equiv.swap u v (g e) = v by rw [q, Equiv.swap_apply_left], update_self]
      exact congrArg (· * _) (ind_congr ⟨fun a => ⟨free _ _ a.1, rfl⟩, fun a => ⟨by simpa using free _ (g e) a.1, q⟩⟩)
    · rw [ind_neg fun a => q a.2, ind_neg fun a => q ?_, zero_mul, zero_mul]
      simpa [Equiv.swap_apply_eq_iff] using a.2
  refine (mass_split (f := fun g => g e) (F := fun _ g => F (update g e v)) (B := fun _ => c) _ (flip_inv e) (fun _ _ => free _ _)
    (fun _ _ => update_self ..) fun u => ?_).trans_eq (by rw [mean_const])
  exact (move u F).trans_le (h.trans_eq (congrArg (· * c) (move u 1).symm))
theorem under_run (p : Prog Call Call.Reply Bool) : ∀ m K, Fits m →
    Under m K (fun g => val (realOn G) (fun b s => endR b s.1) p (m.1, g))
      fun n => val (fun x m => fixed (ans G n) (middle x m)) (fun b m => endR b m.1) p m := by
  induction p with
  | ret a => intro m K _; simp only [val_ret, Under, mean_const, mass_const, le_refl]
  | draw q k ih =>
    intro m K f
    simp only [val_draw, Under, Common.avg_eq_mean, mass_mean]
    rw [mean_comm, ← mean_mul]
    exact mean_mono _ fun b _ => ih b m K f
  | ask x k ih =>
    intro m K f
    simp only [val_ask]
    rcases x with x | ⟨e, v⟩
    · simp only [realOn, avg_pure]
      exact under_call x f K (F₀ := fun r s g => val (realOn G) (fun b s => endR b s.1) (k r) (s, g))
        (B₀ := fun n r => val (fun x m => fixed (ans G n) (middle x m)) (fun b m => endR b m.1) (k r.1) r.2) (fun _ s g => lost G _ (s, g)) ih
    simp only [realOn, middle, fixed_pure, avg_pure]
    by_cases b : (noted m.1 e).bad
    · exact le_of_eq_of_le ((mass_congr (fun _ => .rfl) fun g _ => lost G _ _ b).trans (by simp [mass])) zero_le
    obtain ⟨n, s⟩ := unseen f b
    have iff (g) : Meets (noted m.1 e, update m.2 e (some v)) K g ↔ Meets m K g ∧ g e = v := by
      refine ⟨fun c => ⟨⟨fun e' u w => c.1 e' u ?_, c.2⟩, c.1 e v (update_self ..)⟩, fun c => ⟨fun e' u w => ?_, c.1.2⟩⟩
      · exact (update_of_ne (fun q => by simp [q, n] at w) ..).trans w
      · by_cases q : e' = e
        · subst q; cases (update_self ..).symm.trans w; exact c.2
        · exact c.1.1 e' u ((update_of_ne q ..).symm.trans w)
    have := ih () _ K (fits f e v)
    rw [Under, mass_congr iff fun _ _ => rfl, mass_congr (F := 1) iff fun _ _ => rfl] at this
    refine mass_write (fun g u c => ⟨fun e' w q => ?_, fun d i y hy => ?_⟩) this
    · rw [update_of_ne fun z => by simp [z, n] at q]; exact c.1 _ _ q
    · rw [← c.2 d i y hy]; exact keyOf_off (fun a _ q => by subst q; simp [edgeOf, Option.mem_def.1 hy] at s) _

/-! ## The gate with late keys -/
variable {G} {nm : Handle → Key}
theorem gone (o : Own) (p : Prog Call Call.Reply Bool) :
    ∀ u : Mid × Shown, u.1.1.bad → val (Common.under (below G nm o) middle) endL p u = 0 := by
  induction p with
  | ret a => exact fun u h => (val_ret ..).trans (ind_neg fun c => c.2 h)
  | draw q k ih => intro u h; rw [val_draw]; simp [ih _ u h, avg]
  | ask x k ih =>
    intro u h
    rw [val_ask]
    refine le_antisymm (mean_le _ fun r hr => (ih _ _ ?_).le) zero_le
    rcases x with x | ⟨e, v⟩
    · by_contra c
      have := lostL (G := G) (nm := nm) o (.ask x fun _ => .ret true) u h
      rw [val_ask, avg, ENNReal.tsum_eq_zero] at this
      refine hr ((mul_eq_zero.1 (this r)).resolve_right ?_)
      rw [val_ret, endL, endR, ind_pos ⟨rfl, c⟩]; exact one_ne_zero
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rw [mem_lawWith_pure.1 hy]; simp [noted, h]
theorem late_run (p : Prog Call Call.Reply Bool) : ∀ m l t o o', Tied m l t o o' →
    mean (unif Own) (fun O => val (Common.under (below G nm (atop m.1 o O)) middle) endL p (m, l)) ≤
      mean (unif Spare) fun O' => val (fun x t => fixed (tabLate (G, atop m.1 o' O')) (lateHost call x t)) endT p t := by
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
    rcases x with x | ⟨e, v⟩
    · exact late_call x h (F := fun o r => val (Common.under (below G nm o) middle) endL (k r.1) r.2)
        (F' := fun o r => val (fun x t => fixed (tabLate (G, o)) (lateHost call x t)) endT (k r.1) r.2) (fun o r => gone o (k r)) ih
    have a (o) : Common.under (below G nm o) middle (.inr (e, v)) (m, l) = .pure ((), (noted m.1 e, update m.2 e (some v)), l) := PMF.pure_map ..
    simp only [a, lateHost, fixed_pure, mean_pure]
    by_cases b : (noted m.1 e).bad
    · exact (mean_le _ fun _ _ => (gone _ _ _ b).le).trans zero_le
    refine ih () (noted m.1 e, update m.2 e (some v)) l _ o o' ⟨fits h.fits e v, ?_, h.freed, h.star, h.rest, h.key, fun d i c => ?_⟩
    · simp only [Reshare.Moves.Wide.entered, h.value, (unseen h.fits b).1, Option.getD_none]
    · obtain ⟨y, hy, r, fr⟩ := h.shown d i c
      refine ⟨y, hy, fun j q => ?_, fr⟩
      by_cases z : edgeOf d i j = e
      · simp [noted, z]
      · simpa only [noted, update_of_ne z] using r j q

/-! ## The bound -/
theorem val_caller {τ : Type} (H : (x : Keyed.Call Key may) → τ → PMF (x.Reply (fun _ => Opener) may × τ)) (B : Caller Call.Reply) (t : τ) :
    val H (fun (b : Bool) _ => ind (b ∧ True)) (caller B ()) t =
      val (Common.under H middle) (fun b u => endR b u.1.1) (B ()) ((.start, fun _ => none), t) := by
  refine (mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans (congrArg _ (funext fun r => ind_congr ?_)))
  simp
theorem early_le (B : Caller Call.Reply) : real.chance B ≤ (Keyed.early may fun _ => unif Opener).chance (caller B) := by
  rw [real, box_whole (fun | .inl _ | .inr _ => rfl) tabReal, Keyed.early, box_whole key_law tabKey]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) ?_
  rw [mean_pair, mean_pair]
  refine mean_mono _ fun G _ => ?_
  simp only [real_on, mean_pair]
  have u := under_run G (B ()) (.start, fun _ => none) 0 ⟨fun _ => by simp [Record.start], fun _ _ c => nomatch c⟩
  rw [Under, show Meets (.start, fun _ => none) 0 = fun _ => True from funext fun g => eq_true ⟨nofun, nofun⟩] at u
  refine (mean_le_of_mass u).trans (le_mean _ fun o _ => mean_mono _ fun nm _ => le_of_eq ?_)
  refine Eq.trans ?_ (val_caller _ B ()).symm
  refine (val_still (ans G nm) middle (fun b m => endR b m.1) ..).symm.trans ?_
  congr 2; funext x u; cases x <;> rfl
theorem late_le (B : Caller Call.Reply) : (Keyed.late may fun _ => unif Opener).chance (caller B) ≤ late.chance B := by
  have e : (Keyed.late (N := Key) may fun _ => unif Opener) = Hop.box (Keyed.Cell.law fun _ => unif Opener) [] (keyHost (fun _ => Opener) may)
      fun _ => True := by
    unfold Keyed.late; congr
  rw [e, box_whole key_law tabKey, late, box_whole (fun _ => rfl) tabLate]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) ?_
  rw [mean_pair, mean_pair]
  refine mean_mono _ fun G _ => ?_
  rw [mean_pair, mean_comm]
  refine mean_le _ fun nm _ => le_of_eq_of_le (congrArg _ (funext fun o => val_caller _ B [])) ?_
  refine (late_run (G := G) (nm := nm) (B ()) (.start, fun _ => none) [] .start 0 0 ⟨⟨fun _ => by simp [Record.start], fun _ _ c => nomatch c⟩,
    rfl, rfl, fun _ _ => rfl, nofun, fun _ _ => by simp [State.start], fun _ _ c => nomatch c⟩).trans_eq ?_
  refine congrArg _ (funext fun o => ?_)
  show val _ endT _ _ = _
  congr 1; funext b s; exact ind_congr (and_iff_left trivial).symm
theorem calls_served (p : Prog Call Call.Reply Bool) : ∀ n k m, Law.Calls (onBelow Gate.Call.isAsk) p n → Law.Calls (onBelow Gate.Call.isSend) p k →
    Law.Calls asks (p.serve middle m) (n + 56 * k) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw q f ih => exact fun n k m a b y hy => ih y n k m (a y hy) (b y hy)
  | ask x f ih =>
    intro n k m a b
    rcases x with x | ⟨e, v⟩
    · refine calls_le (p := mid x m) (calls_mid x m) (fun r => ih r.1 _ _ r.2 (a.2 _) (b.2 _)) ?_
      have := a.1; have := b.1; simp only [onBelow, Sum.elim_inl] at *; omega
    · exact ih () _ _ _ (a.2 _) (b.2 _)
/-- A key is hidden until its last value is shown, also if values are given at any time. -/
theorem _root_.Graupel.Reshare.Moves.Gates.bound : Reshare.Moves.Gates.Bound := fun B n k a b => by
  have h := keysApart Key Handle Rest (fun _ => Opener) may (fun _ => unif Opener) (caller B) (.counted (n + 56 * k))
    (fun _ _ _ u v => u.trans v.symm)
    ((meets _ _ _ _ _).1 _ _ fun _ => by
      convert calls_add (m := 0) (f := fun r => pure (r.1 && !r.2.1.bad)) (calls_served (B ()) n k (.start, fun _ => none) a b)
        fun _ => trivial using 1
      exacts [funext fun x => by cases x <;> rfl, rfl])
  have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  simp only [Near, Gains.counted, add_zero, c, Nat.cast_one, one_mul, Nat.cast_zero, mul_one_div] at h
  have l := chance_nonneg (Keyed.late may fun _ => unif Opener) (caller B)
  have e := early_le B; have e' := late_le B
  have p : (0 : ℝ) ≤ (n + 56 * k : ℕ) / 2 ^ 256 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  rw [Real.sqrt_le_sqrt_iff (add_nonneg l p), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  exact e.trans (h.trans (add_le_add_left e' _))
end Graupel.Falls.Gate.Given
