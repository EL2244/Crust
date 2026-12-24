import MoulinMajority.Adaptive.Proof.MoreGoes
import Common.Hops.Proof.LawSim
/-! # A sum over the stories of two machines -/
noncomputable section
namespace MoulinMajority.Adaptive.More
open Classical Function Common Common.Hop
open scoped ENNReal
variable {C Q κ σ α β Ω : Type} {A : C → Type} {R : Q → Type} {B : (c : C) → κ → PMF (A c × κ)}

/-- The value of f at the one point where p holds, or 0. -/
def atOne (p : β → Prop) (f : β → ℝ≥0∞) : ℝ≥0∞ := ⨆ b, ⨆ _ : p b, f b
section
variable {p : β → Prop} {f f' : β → ℝ≥0∞} {b : β}
theorem atOne_eq (h : p b) (u : ∀ b', p b' → b' = b) : atOne p f = f b :=
  le_antisymm (iSup₂_le fun b' h' => (u b' h' ▸ le_rfl)) (le_iSup₂ (f := fun b (_ : p b) => f b) b h)
theorem atOne_none (h : ∀ b, ¬ p b) : atOne p f = 0 := le_antisymm (iSup₂_le fun b h' => absurd h' (h b)) (zero_le)
theorem le_atOne (h : p b) : f b ≤ atOne p f := le_iSup₂ (f := fun b (_ : p b) => f b) b h
end

variable (B) in
/-- The chance that the host answers as the list of calls says. -/
def chance : κ → Talk A κ → ℝ≥0∞ | _, [] => 1 | l, e :: τ => B e.1 l e.2 * chance e.2.2 τ
/-- The host's state after the calls. -/
def Talk.last : κ → Talk A κ → κ | l, [] => l | _, e :: τ => Talk.last e.2.2 τ
/-- The host's state after the story. -/
def Story.last : κ → Story R A κ → κ | l, [] => l | l, e :: H => Story.last (Talk.last l e.2.2) H
theorem Goes.last {p : Prog C A β} {l τ b l'} (h : Goes B p l τ b l') : l' = Talk.last l τ := by
  induction h with
  | ret => rfl
  | ask _ _ ih => exact ih
theorem Runs.last {M : Machine R A σ} {z H z'} (h : Runs B M z H z') : z'.2 = Story.last z.2 H := by
  induction h with
  | nil => rfl
  | cons g _ ih => rw [ih, Story.last, ← g.last]
theorem Runs.of_snoc {M : Machine R A σ} {z z' : σ × κ} {H : Story R A κ} {x r τ} (h : Runs B M z (H ++ [⟨x, r, τ⟩]) z') :
    ∃ z₁, Runs B M z H z₁ ∧ Goes B (M x z₁.1) z₁.2 τ (r, z'.1) z'.2 := by
  induction H generalizing z with
  | nil =>
    cases h with
    | cons g h => cases h; exact ⟨z, .nil _, g⟩
  | cons e H ih =>
    cases h with
    | cons g h => obtain ⟨z₁, h₁, g₁⟩ := ih h; exact ⟨z₁, .cons g h₁, g₁⟩
theorem exists_goes {p : Prog C A β} (nd : NoDraw p) {l} {y : β × κ} (h : y ∈ (lawWith B p l).support) : ∃ τ, Goes B p l τ y.1 y.2 := by
  induction p generalizing l with
  | ret a =>
    obtain rfl : y = (a, l) := by simpa [lawWith] using h
    exact ⟨[], .ret _ _⟩
  | draw => exact nd.elim
  | ask c k ih =>
    simp only [lawWith, PMF.mem_support_bind_iff] at h
    obtain ⟨r, m, h⟩ := h
    obtain ⟨τ, g⟩ := ih r.1 (nd r.1) h
    exact ⟨_, .ask m g⟩

variable (B) in
/-- The value of F at the end of p along τ. -/
def along (p : Prog C A β) (l : κ) (τ : Talk A κ) (F : β × κ → ℝ≥0∞) : ℝ≥0∞ := atOne (fun y : β × κ => Goes B p l τ y.1 y.2) F
theorem Goes.along {p : Prog C A β} {l τ b l'} (h : Goes B p l τ b l') (F : β × κ → ℝ≥0∞) : along B p l τ F = F (b, l') :=
  atOne_eq (b := (b, l')) h fun _ h' => Prod.ext (h.unique h').1 (h.unique h').2
theorem sum_ask (c : C) (k : A c → Prog C A β) (l : κ) (F : β × κ → ℝ≥0∞) : ∑' τ, chance B l τ * along B (.ask c k) l τ F =
    avg (B c l) fun r => ∑' τ, chance B r.2 τ * along B (k r.1) r.2 τ F := by
  have inj : Injective fun y : (A c × κ) × Talk A κ => ((⟨c, y.1⟩ :: y.2 : Talk A κ)) := fun y y' e => by
    simp only [List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
    exact Prod.ext e.1 e.2
  rw [← inj.tsum_eq, ENNReal.tsum_prod', avg]
  · refine tsum_congr fun r => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun τ => ?_
    simp only [chance, mul_assoc]
    by_cases m : r ∈ (B c l).support
    · congr 2
      unfold along
      congr 1; funext y
      exact propext ⟨fun h => by cases h with | ask _ h => exact h, fun h => .ask m h⟩
    · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]
  · intro τ h
    by_contra n
    refine h ?_
    show chance B l τ * along B (.ask c k) l τ F = 0
    rw [along, atOne_none, mul_zero]
    intro y g
    cases g with
    | ask => exact n ⟨(_, _), rfl⟩
theorem sum_ret (a : β) (l : κ) (F : β × κ → ℝ≥0∞) : ∑' τ, chance B l τ * along B (.ret a) l τ F = F (a, l) := by
  rw [tsum_eq_single [] fun τ h => by rw [along, atOne_none fun y g => h (goes_ret.1 g).1, mul_zero], (Goes.ret a l).along, chance, one_mul]
theorem sum_le (p : Prog C A β) (l : κ) (F : β × κ → ℝ≥0∞) : ∑' τ, chance B l τ * along B p l τ F ≤ avg (lawWith B p l) F := by
  induction p generalizing l with
  | ret a => rw [sum_ret, lawWith, avg_pure]
  | draw q k =>
    have e (τ) : along B (.draw q k) l τ F = 0 := atOne_none fun y g => by cases g
    simp [e]
  | ask c k ih => rw [sum_ask, lawWith, avg_bind]; exact avg_le_avg fun r _ => ih r.1 r.2
theorem le_sum {p : Prog C A β} (nd : NoDraw p) (l : κ) (F : β × κ → ℝ≥0∞) : avg (lawWith B p l) F ≤ ∑' τ, chance B l τ * along B p l τ F := by
  induction p generalizing l with
  | ret a => rw [sum_ret, lawWith, avg_pure]
  | draw q k => exact nd.elim
  | ask c k ih => rw [sum_ask, lawWith, avg_bind]; exact avg_le_avg fun r _ => ih r.1 (nd r.1) r.2

section
variable {M : Machine R A σ} {z₀ z : σ × κ} {H : Story R A κ} {fin : α → σ × κ → ℝ≥0∞}
theorem Runs.atOne (h : Runs B M z₀ H z) (f : σ × κ → ℝ≥0∞) : atOne (Runs B M z₀ H) f = f z := atOne_eq h fun _ h' => h.unique h'
theorem val_beside (x : Q) (k : R x → Prog Q R α) (z : σ × κ) : val (beside B M) fin (.ask x k) z =
    avg (lawWith B (M x z.1) z.2) fun y => val (beside B M) fin (k y.1.1) (y.1.2, y.2) := by
  rw [val_ask, beside, avg_map]; rfl
theorem along_eq (h : Runs B M z₀ H z) (x : Q) (τ : Talk A κ) (f : R x → σ × κ → ℝ≥0∞) :
    along B (M x z.1) z.2 τ (fun y => f y.1.1 (y.1.2, y.2)) = ∑' r, atOne (Runs B M z₀ (H ++ [⟨x, r, τ⟩])) (f r) := by
  have back {r z'} (h' : Runs B M z₀ (H ++ [⟨x, r, τ⟩]) z') : Goes B (M x z.1) z.2 τ (r, z'.1) z'.2 := by
    obtain ⟨z₁, h₁, g⟩ := h'.of_snoc
    rwa [h.unique h₁] at g
  by_cases e : ∃ y : (R x × σ) × κ, Goes B (M x z.1) z.2 τ y.1 y.2
  · obtain ⟨⟨⟨r, s⟩, l⟩, g⟩ := e
    rw [g.along, tsum_eq_single r fun r' ne => atOne_none fun z' h' => ne (congrArg Prod.fst (g.unique (back h')).1), (h.snoc g).atOne]
  · rw [along, atOne_none fun y g => e ⟨y, g⟩]
    exact (ENNReal.tsum_eq_zero.2 fun r => atOne_none fun z' h' => e ⟨((r, z'.1), z'.2), back h'⟩).symm
/-- The values after the next move, summed over its calls and its reply. -/
def onward (B : (c : C) → κ → PMF (A c × κ)) (M : Machine R A σ) (fin : α → σ × κ → ℝ≥0∞) (z₀ : σ × κ) (H : Story R A κ) (x : Q)
    (k : R x → Prog Q R α) : ℝ≥0∞ := ∑' τ, chance B (Story.last z₀.2 H) τ * ∑' r, atOne (Runs B M z₀ (H ++ [⟨x, r, τ⟩])) (val (beside B M) fin (k r))
theorem onward_le (x : Q) (k : R x → Prog Q R α) : onward B M fin z₀ H x k ≤ atOne (Runs B M z₀ H) (val (beside B M) fin (.ask x k)) := by
  by_cases e : ∃ z, Runs B M z₀ H z
  · obtain ⟨z, h⟩ := e
    rw [h.atOne, val_beside, onward, ← h.last]
    simp only [← along_eq h x _ fun r => val (beside B M) fin (k r)]
    exact sum_le _ _ _
  · have nil (τ : Talk A κ) (r : R x) : atOne (Runs B M z₀ (H ++ [⟨x, r, τ⟩])) (val (beside B M) fin (k r)) = 0 :=
      atOne_none fun z' h' => e (h'.of_snoc.imp fun _ h => h.1)
    simp [onward, nil]
theorem le_onward (nd : ∀ x s, NoDraw (M x s)) (x : Q) (k : R x → Prog Q R α) :
    atOne (Runs B M z₀ H) (val (beside B M) fin (.ask x k)) ≤ onward B M fin z₀ H x k := by
  by_cases e : ∃ z, Runs B M z₀ H z
  · obtain ⟨z, h⟩ := e
    rw [h.atOne, val_beside, onward, ← h.last]
    simp only [← along_eq h x _ fun r => val (beside B M) fin (k r)]
    exact le_sum (nd _ _) _ _
  · rw [atOne_none fun z h => e ⟨z, h⟩]; exact zero_le
theorem atOne_draw {γ : Type} (q : PMF γ) (k : γ → Prog Q R α) : atOne (Runs B M z₀ H) (val (beside B M) fin (.draw q k)) =
    avg q fun b => atOne (Runs B M z₀ H) (val (beside B M) fin (k b)) := by
  by_cases e : ∃ z, Runs B M z₀ H z
  · obtain ⟨z, h⟩ := e
    simp only [h.atOne, val_draw]
  · simp [atOne_none fun z h => e ⟨z, h⟩, avg]
/-- States that pay nothing and lead to such states alone have the value 0. -/
theorem val_dead {Dead : σ × κ → Prop} (nd : ∀ x s, NoDraw (M x s)) (step : ∀ x z τ r s l, Dead z → Goes B (M x z.1) z.2 τ (r, s) l → Dead (s, l))
    (last : ∀ a z, Dead z → fin a z = 0) (p : Prog Q R α) (h : Dead z) : val (beside B M) fin p z = 0 := by
  induction p generalizing z with
  | ret a => rw [val_ret, last a z h]
  | draw q k ih => simp [val_draw, avg, fun b => ih b h]
  | ask x k ih =>
    rw [val_beside]
    refine le_antisymm ((avg_le_avg (F' := fun _ => 0) fun y hy => ?_).trans_eq (by simp [avg])) zero_le
    obtain ⟨τ, g⟩ := exists_goes (nd _ _) hy
    exact (ih _ (step x z τ _ _ _ h g)).le
end
theorem avg_swap {γ : Type} (p : PMF Ω) (q : PMF γ) (f : Ω → γ → ℝ≥0∞) : avg p (fun a => avg q (f a)) = avg q fun b => avg p (f · b) := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun s => mul_left_comm ..
theorem avg_sum {γ : Type} (p : PMF Ω) (c : γ → ℝ≥0∞) (f : Ω → γ → ℝ≥0∞) : avg p (fun a => ∑' b, c b * f a b) = ∑' b, c b * avg p (f · b) := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun s => mul_left_comm ..
theorem tsum_le_of_back {F F' : Ω → ℝ≥0∞} (β : Ω → Ω) (h : ∀ ω, F ω ≠ 0 → ∃ ω', β ω' = ω ∧ F ω ≤ F' ω') : ∑' ω, F ω ≤ ∑' ω, F' ω := by
  calc ∑' ω, F ω ≤ ∑' ω, ∑' ω', if ω = β ω' then F' ω' else 0 := ENNReal.tsum_le_tsum fun ω => ?_
    _ = _ := by rw [ENNReal.tsum_comm]; exact tsum_congr fun ω' => tsum_ite_eq _ _
  by_cases e : F ω = 0
  · rw [e]; exact zero_le
  obtain ⟨ω', e', le⟩ := h ω e
  exact le.trans (le_trans (by rw [if_pos e'.symm]) (ENNReal.le_tsum ω'))

/-- Two families of machines that draw nothing, up to a move that stop marks. It is enough to match each story of the left machine with the
same story of the right one, on draws of no less mass from which back gives the left draws again. -/
theorem stories (B : (c : C) → κ → PMF (A c × κ)) (law : PMF Ω) (L M : Ω → Machine R A σ) (fin fin' : α → σ × κ → ℝ≥0∞) (stop : Q → Prop)
    (z₀ : σ × κ) (back : Ω → σ → Ω) (nodraw : ∀ ω x s, NoDraw (L ω x s))
    (early : ∀ ω H z a, Runs B (L ω) z₀ H z → (∀ e ∈ H, ¬ stop e.1) → fin a z = 0)
    (pair : ∀ ω H z x k, Runs B (L ω) z₀ H z → (∀ e ∈ H, ¬ stop e.1) → stop x → Hop.val (beside B (L ω)) fin (.ask x k) z ≠ 0 →
      ∃ ω' s', Runs B (M ω') z₀ H (s', z.2) ∧ back ω' s' = ω ∧ law ω ≤ law ω' ∧
        Hop.val (beside B (L ω)) fin (.ask x k) z ≤ Hop.val (beside B (M ω')) fin' (.ask x k) (s', z.2))
    (p : Prog Q R α) : avg law (fun ω => Hop.val (beside B (L ω)) fin p z₀) ≤ avg law fun ω => Hop.val (beside B (M ω)) fin' p z₀ := by
  have main (H : Story R A κ) (free : ∀ e ∈ H, ¬ stop e.1) : avg law (fun ω => atOne (Runs B (L ω) z₀ H) (val (beside B (L ω)) fin p)) ≤
      avg law fun ω => atOne (Runs B (M ω) z₀ H) (val (beside B (M ω)) fin' p) := by
    induction p generalizing H with
    | ret a => exact avg_le_avg fun ω _ => iSup₂_le fun z h => by rw [val_ret, early ω H z a h free]; exact zero_le
    | draw q k ih =>
      simp only [atOne_draw]
      rw [avg_swap, avg_swap law]
      exact avg_le_avg fun b _ => ih b H free
    | ask x k ih =>
      by_cases hs : stop x
      · refine tsum_le_of_back (fun ω' => if h : ∃ z, Runs B (M ω') z₀ H z then back ω' h.choose.1 else ω') fun ω ne => ?_
        beta_reduce at ne ⊢
        have ⟨z, h⟩ : ∃ z, Runs B (L ω) z₀ H z := by_contra fun n => ne (by rw [atOne_none fun z h => n ⟨z, h⟩, mul_zero])
        rw [h.atOne] at ne ⊢
        obtain ⟨ω', s', h', e, le, le'⟩ := pair ω H z x k h free hs (right_ne_zero_of_mul ne)
        have ex : ∃ z, Runs B (M ω') z₀ H z := ⟨_, h'⟩
        exact ⟨ω', by rw [dif_pos ex, h'.unique ex.choose_spec, e], by rw [h'.atOne]; exact mul_le_mul' le le'⟩
      · refine (avg_le_avg fun ω _ => le_onward (nodraw ω) x k).trans (le_trans ?_ (avg_le_avg fun ω _ => onward_le x k))
        have one (f : Ω → R x → ℝ≥0∞) : avg law (fun ω => ∑' r, f ω r) = ∑' r, avg law (f · r) := by
          simpa using avg_sum law (fun _ => 1) f
        simp only [onward, avg_sum, one]
        refine ENNReal.tsum_le_tsum fun τ => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun r => ih r _ fun e he => ?_)
        rcases List.mem_append.1 he with he | he
        · exact free e he
        · rw [List.mem_singleton.1 he]; exact hs
  simpa only [(Runs.nil z₀).atOne] using main [] (by simp)
end MoulinMajority.Adaptive.More
