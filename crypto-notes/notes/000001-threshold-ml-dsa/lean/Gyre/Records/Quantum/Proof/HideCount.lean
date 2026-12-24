import Gyre.Records.Quantum.Proof.HideRun
import Gyre.Records.Quantum.Proof.ShiftMeasure
import Gyre.Keyed.Quantum.Proof.HideCount
/-! # The hidden set is hidden

A point of the set names one hidden value. The shift of that value by an offset keeps the law of the tables and the replies
of the run, so a player names the value at most as often as it names the value plus the offset under the host that never stops. A point names
one value with one offset, and there are 2 ^ 256 offsets. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Common.Threshold.Witness Gyre.Circuit Classical Finset Prog MeasureTheory
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay mean_tsum_swap tsum_ind_le_one fixed_bind_of map_apply_true)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives} {α : Type}

theorem count_bound {Ω ι K : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Countable ι] [Fintype K]
    (A : ι → K → Ω → ℝ≥0∞) (B : ι → Ω → ℝ≥0∞) (hA : ∀ t d, Measurable (A t d)) (hB : ∀ t, Measurable (B t)) (G : Ω → ℝ≥0∞)
    (hG : ∀ w, G w ≤ ∑' t, B t w) (hs : ∀ t d, ∫⁻ w, B t w ∂μ ≤ ∫⁻ w, A t d w ∂μ) (h1 : ∀ w, ∑' j : ι × K, A j.1 j.2 w ≤ 1) :
    Fintype.card K * ∫⁻ w, G w ∂μ ≤ 1 :=
  calc Fintype.card K * ∫⁻ w, G w ∂μ ≤ Fintype.card K * ∫⁻ w, ∑' t, B t w ∂μ := by gcongr with w; exact hG w
    _ = ∑' t, ∑' _ : K, ∫⁻ w, B t w ∂μ := by
      rw [lintegral_tsum fun t => (hB t).aemeasurable, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun t => by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑' t, ∑' d : K, ∫⁻ w, A t d w ∂μ := ENNReal.tsum_le_tsum fun t => ENNReal.tsum_le_tsum (hs t)
    _ = ∫⁻ w, ∑' j : ι × K, A j.1 j.2 w ∂μ := by
      rw [lintegral_tsum fun j : ι × K => (hA j.1 j.2).aemeasurable, ENNReal.tsum_prod']
    _ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono h1
    _ = 1 := by simp

/-! ## Targets in the two runs -/
theorem tgt_mem (δ : Shift p π) (z : Seeds p.N π) (m : Mem p π) (x : In p π) : tgt z (δ.mem m) x = tgt z m x := by
  cases x <;> rfl
/-- The end of a run names the key `k` for the target. -/
def Names (z : Seeds p.N π) (t : Target π) (k : Key) (r : Option (In p π) × HState p π) : Prop :=
  ∃ x, r.1 = some x ∧ tgt z r.2.2.1 x = some t ∧ keyIn x = k
/-- The hidden value, read from the tables. -/
def prizeP (u : LinkKeys π) : Target π → Tabs p π Key
  | .inl (a, l) | .inr (.inl (a, l)) => (· l) <$> drawn a
  | .inr (.inr (.inl (a, l))) => do priv (.tagKey ((← drawn a) l) a.1 a.2 l)
  | .inr (.inr (.inr (.inl (a, l)))) => do
    let h : Key ← priv (.half ((← drawn (a.1, a.2)) l) a.1 a.2 l)
    let h' : Key ← priv (.half ((← drawn (a.1, l)) a.2) a.1 l a.2)
    pure (h + h')
  | .inr (.inr (.inr (.inr o))) => pure (u o.1 o.2)
theorem fixed_prizeP (T : Table p π) (u : LinkKeys π) (t : Target π) : fixed T (prizeP u t) = PMF.pure (prize T u t) := by
  rcases t with ⟨a, l⟩ | ⟨a, l⟩ | ⟨a, l⟩ | ⟨a, l⟩ | ⟨i, l⟩ <;> rfl
/-- The chance on the tables of an event that reads the end of a run and the hidden value. -/
def prizeChance (c : LinkKeys π → Tabs p π (Option (In p π) × HState p π)) (t : Target π) (F : Key → Option (In p π) × HState p π → Prop)
    (T : Table p π) : ℝ≥0∞ :=
  mean (unif (LinkKeys π)) fun u => mean (fixed T (c u)) fun r => Common.ind (F (prize T r.2.1 t) r)
theorem measurable_prizeChance (c : LinkKeys π → Tabs p π (Option (In p π) × HState p π)) (t : Target π) (F) : Measurable (prizeChance c t F) := by
  have e : prizeChance c t F = fun T => avg (fixed T (sample (unif (LinkKeys π)) >>= fun u =>
      c u >>= fun r => (r, ·) <$> prizeP r.2.1 t)) fun y => Common.ind (F y.2 y.1) := by
    funext T
    change _ = mean _ _
    simp only [prizeChance, fixed_bind_of, fixed_sample', Threshold.Witness.fixed_map, fixed_prizeP, mean_bind, mean_map, mean_pure]
  rw [e]
  exact measurable_fixed _ _
theorem names_sum (z : Seeds p.N π) (c : LinkKeys π → Tabs p π (Option (In p π) × HState p π)) (T : Table p π) :
    ∑' j : Target π × Key, prizeChance c j.1 (fun k => Names z j.1 (k + j.2)) T ≤ 1 := by
  unfold prizeChance
  rw [← mean_tsum_swap]
  refine mean_le _ fun u _ => ?_
  rw [← mean_tsum_swap]
  refine mean_le _ fun r _ => tsum_ind_le_one ?_
  rintro ⟨t, d⟩ ⟨t', d'⟩ ⟨x, hx, a, b⟩ ⟨x', hx', a', b'⟩
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  obtain rfl : t = t' := Option.some.inj (a.symm.trans a')
  exact Prod.ext rfl (add_left_cancel (b.symm.trans b'))

variable [Inhabited π.kem.EK] (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq)
  (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (P : Hide.Player (fun _ : Move p π => Sent p π) (In.Out (p := p) (π := π)) (Option (In p π)))
/-- No address that has dealt bears the number of a corrupt member of its batch. -/
theorem Sound.dealt_honest {T : Table p π} {z : Seeds p.N π} {ν inlaid enc} {m : Mem p π} {l : Log p π} (S : Sound T z ν inlaid enc m l)
    (hc : ¬ Clash l) : ∀ e ∈ m.dealt, ∀ i ∈ e.2, ¬ m.Dealt e.1.1 i := by
  rintro e he i hi ⟨e', he', ea⟩
  have one {a b d} (ha : (a, d) ∈ l) (hb : (b, d) ∈ l) : a = b := by_contra fun h => hc ⟨_, ha, .inr ⟨_, hb, h, rfl⟩⟩
  have task {d : Duty p π} (t : Tasked z l d) : ∃ j k n, (.task j d.committee k n, d.task) ∈ l := by
    have := t.job
    split at this
    exacts [⟨_, _, _, this.1⟩, ⟨_, _, _, this.1⟩, let ⟨_, _, h, _⟩ := this.1; ⟨_, _, _, h⟩]
  obtain ⟨x, ⟨⟨hx, -, bx⟩, -⟩, ex⟩ := S.dealt e he
  obtain ⟨y, ⟨⟨hy, -, by'⟩, ny⟩, -⟩ := S.dealt e' he'
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx; obtain ⟨n', hn'⟩ := List.getElem?_of_mem hy
  have F := S.procs n x hn; have F' := S.procs n' y hn'
  obtain ⟨a, ha, sa⟩ := Option.map_eq_some_iff.1 bx; obtain ⟨b, hb, sb⟩ := Option.map_eq_some_iff.1 by'
  rw [ea] at sb ny
  have et := (Node.list.inj (one (F.listed a ha).1 (sa.trans sb.symm ▸ (F'.listed b hb).1))).1
  obtain ⟨_, _, _, t⟩ := task F.task; obtain ⟨_, _, _, t'⟩ := task F'.task
  have ec := (Node.task.inj (one t (et ▸ t'))).2.1
  have eu := (Node.record.inj (one F.task.who.record (ec ▸ F'.task.who.record))).1
  obtain ⟨-, -, -, e₁, e₂, e₃⟩ := Node.purpose.inj (one F.task.who.purpose (eu ▸ F'.task.who.purpose))
  have com : x.duty.who.com = y.duty.who.com :=
    (congrArg Record.com F.task.who.seated).trans (.trans (by simp only [Sheet.seated, e₁, e₂, e₃]) (congrArg Record.com F'.task.who.seated).symm)
  rw [ex] at hi
  obtain ⟨c, hc', nc⟩ := mem_image.1 hi
  obtain ⟨cC, cm⟩ := mem_inter.1 hc'
  have : c = y.party := F'.task.who.ok.2.2.2.2.1 (com ▸ cm) F'.member
    (ZMod.val_injective _ (show num y.duty.who.com c = num y.duty.who.com y.party from
      (congrArg (num · c) com).symm.trans (nc.trans ny.symm)))
  exact F'.honest.1 (this ▸ cC)
/-- The run of world false from the uniform link keys `u`, and the run under the host that never stops. -/
def hrun (u : LinkKeys π) : Tabs p π (Option (In p π) × HState p π) := P.serve ((hostH z ω enc mat Γ H E).answer false) (u, .empty, [])
def grun (u : LinkKeys π) : Tabs p π (Option (In p π) × HState p π) := P.serve (ghost z ω enc mat Γ H E) (u, .empty, [])
/-- The run names the hidden value, which is not shown, and has not stopped. -/
def Strikes (t : Target π) (k : Key) (r : Option (In p π) × HState p π) : Prop :=
  Names z t k r ∧ Unshown r.2.2.1 t ∧ ¬ Stopped (withU z r.2.1) r.2.2
variable {ω enc z} in
theorem names_shift (kept : Kept) (hd : DriveSim) (hl : DealSim) (fair : Fair p π enc) (hz : Apart z) (hω : Function.Injective ω.2)
    (t : Target π) (d : Key) :
    ∫⁻ T, prizeChance (hrun z ω enc mat Γ H E P) t (Strikes z t) T ∂whole law₂ ≤
      ∫⁻ T, prizeChance (grun z ω enc mat Γ H E P) t (fun k => Names z t (k + d)) T ∂whole law₂ := by
  rw [← shift_lintegral (single t d) z (prizeChance (grun z ω enc mat Γ H E P) t _)]
  refine lintegral_mono fun T => ?_
  unfold prizeChance
  rw [← shift_mean_uni (single (p := p) t d) fun u => mean (fixed _ (grun z ω enc mat Γ H E P u)) _]
  refine mean_mono _ fun u _ => ?_
  refine (run_coupled mat Γ H E kept fair hz hω (single t d) hd hl T u P _ _ (fun _ => ind_le_one _) fun r r' h => ind_mono ?_).trans_eq (by
    rw [one_mul, add_zero]; rfl)
  rintro ⟨⟨x, hx, a, b⟩, c, n⟩
  rcases h with ⟨e, e', -⟩ | h
  · refine ⟨x, e ▸ hx, by rw [e']; exact (tgt_mem _ z _ x).trans a, b.trans ?_⟩
    rw [e']
    exact (key_add_add _ d).symm.trans (congrArg (· + d) (prize_single z T r.2.1 _ c d).symm)
  · obtain ⟨S, hL⟩ := h.resolve_left n
    exact (hL (live_of_unshown (S.dealt_honest fun k => n (.inl k)) c d)).elim
/-- The chance of a hit on the tables. -/
def hitChance (T : Table p π) : ℝ≥0∞ :=
  mean (unif (LinkKeys π)) fun u => mean (fixed T (hrun z ω enc mat Γ H E P u)) fun r =>
    mean (fixed T (r.1.elim (pure false) (hhit z r.2))) fun b => Common.ind (b = true)
theorem hitChance_le (T : Table p π) : hitChance z ω enc mat Γ H E P T ≤ ∑' t, prizeChance (hrun z ω enc mat Γ H E P) t (Strikes z t) T := by
  unfold hitChance prizeChance
  rw [← mean_tsum_swap]
  refine mean_mono _ fun u _ => ?_
  rw [← mean_tsum_swap]
  refine mean_mono _ fun ⟨o, s⟩ _ => ?_
  cases o with
  | none => exact (mean_pure false _).trans_le (by simp)
  | some x =>
    show mean (fixed T (hhit z s x)) _ ≤ _
    rw [fixed_evalT T (noDraw_hhit ..), mean_pure]
    by_cases hx : evalT T (hread z true s x) = evalT T (hread z false s x)
    · have : evalT T (hhit z s x) = false := by
        unfold hhit
        rw [evalT_bind_noDraw T (noDraw_hread ..), evalT_bind_noDraw T (noDraw_hread ..)]
        exact decide_eq_false fun h => h hx
      simp [this]
    · obtain ⟨hc, t, a, b, c⟩ := hit_split T z s x hx
      refine (ind_le_one _).trans (le_trans ?_ (ENNReal.le_tsum t))
      exact (ind_pos ⟨⟨x, rfl, a, b⟩, c, hc⟩).ge
theorem names_eq : Hide.names (hostH z ω enc mat Γ H E) P = (∫⁻ T, hitChance z ω enc mat Γ H E P T ∂whole law₂).toReal := by
  unfold Hide.names Hide.chance
  congr 1
  have a (q : PMF Bool) : q true = avg q fun b => Common.ind (b = true) := by
    have := map_apply_true q id
    rwa [PMF.map_id] at this
  rw [a, lazy_eq_integral]
  refine lintegral_congr fun T => ?_
  change mean (fixed T (hstart >>= fun s => P.serve ((hostH z ω enc mat Γ H E).answer false) s >>= fun r =>
    r.1.elim (pure false) (hhit z r.2))) _ = _
  simp only [hstart, hitChance, hrun, fixed_bind_of, fixed_sample', mean_bind]
  refine congrArg _ (funext fun u => ?_)
  exact mean_pure _ _

omit [Inhabited π.kem.EK] in
/-- No program names a point of the hidden set with a chance above one in 2 ^ 256. -/
theorem hidesKeys_of (kept : Kept) (hd : DriveSim) (hl : DealSim) : HidesKeys := fun p π _ z ω enc mat Γ H E fair hz hω P => by
  rw [hideHost_eq, names_eq]
  have h := count_bound (whole law₂) (fun t d => prizeChance (grun z ω enc mat Γ H E P) t fun k => Names z t (k + d)) _
    (fun _ _ => measurable_prizeChance ..) (fun _ => measurable_prizeChance ..) _
    (hitChance_le z ω enc mat Γ H E P) (names_shift mat Γ H E P kept hd hl fair hz hω) (names_sum z _)
  have c : Fintype.card Key = 2 ^ 256 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [c] at h
  have h' : ∫⁻ T, hitChance z ω enc mat Γ H E P T ∂whole law₂ ≤ 1 / 2 ^ 256 :=
    (ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))).2 (by rw [mul_comm]; exact_mod_cast h)
  refine (ENNReal.toReal_mono (by simp) h').trans_eq ?_
  simp
end Gyre.Records.Typed.Lifted
