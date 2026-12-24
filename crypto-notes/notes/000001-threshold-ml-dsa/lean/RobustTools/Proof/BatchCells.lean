import Common.Tools.Given
import Common.Tools.Law
import SeedEngine.Proof.PadsTable
/-! Cells of a uniform table are read under owners. When an owner opens, its table may be drawn again among those that give its reads so
far, as long as no cell serves two owners. -/
noncomputable section
namespace RobustTools.Proof.Cells
open Function Classical Common
open SeedEngine.Proof
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {W ι T N Kd α : Type} (e : W ≃ (ι → T)) (Ty : Kd → Type)

/-- The cells of `a` in `S`, and those of `b` elsewhere. -/
def patch (S : Set ι) (a b : W) : W := e.symm fun i => if i ∈ S then e a i else e b i
def Agree (S : Set ι) (a b : W) : Prop := ∀ i ∈ S, e a i = e b i
def Local {Y : Type} (S : Set ι) (φ : W → Y) : Prop := ∀ a b, Agree e S a b → φ a = φ b

variable (W ι N) in
inductive Ask | read (n : N) (S : Set ι) (k : Kd) (φ : W → Ty k) | «open» (n : N) (test : W → Prop)
variable {Ty} in
@[reducible] def Ask.Ans : Ask W ι N Ty → Type | .read _ _ k _ => Ty k | .open .. => Unit
variable (W ι N) in
/-- The table, the tables of opened owners, the owners of cells, the tests that reads set, and the flag. -/
structure Box where (w : W) (cur : N → Option W) (own : ι → Option N) (log : N → W → Prop) (foul : Prop)
def Box.first (w : W) : Box W ι N := ⟨w, fun _ => none, fun _ => none, fun _ _ => True, False⟩
variable {Ty}
def Box.table (s : Box W ι N) (n : N) : W := (s.cur n).getD s.w
def claim (own : ι → Option N) (n : N) (S : Set ι) : ι → Option N := fun i => if i ∈ S ∧ own i = none then some n else own i
def Box.Fouls (s : Box W ι N) : Ask W ι N Ty → Prop
  | .read n S _ φ => ¬ Local e S φ ∨ ∃ i ∈ S, ∃ n', s.own i = some n' ∧ n' ≠ n
  | .open n test => s.cur n ≠ none ∨ ¬ ∀ t, test t ↔ s.log n t
def Box.read (s : Box W ι N) (n : N) (S : Set ι) {k : Kd} (φ : W → Ty k) : Box W ι N :=
  { s with own := claim s.own n S, log := update s.log n fun t => s.log n t ∧ φ t = φ (s.table n)
           foul := s.foul ∨ s.Fouls e (.read n S k φ) }
def Box.opens (s : Box W ι N) (n : N) (test : W → Prop) (u : W) : Box W ι N :=
  { s with cur := update s.cur n (some u), foul := s.foul ∨ s.Fouls e (Ty := Ty) (.open n test) }
variable [Fintype W] [Nonempty W]
/-- The box. An opening keeps the table, or draws it again. -/
def box (again : Bool) : (x : Ask W ι N Ty) → Box W ι N → PMF (x.Ans × Box W ι N)
  | .read n S _ φ, s => .pure (φ (s.table n), s.read e n S φ)
  | .open n test, s => (if again then given (unif W) test else .pure s.w).map fun u => ((), s.opens (Ty := Ty) e n test u)
def plain (w : W) : (x : Ask W ι N Ty) → x.Ans | .read _ _ _ φ => φ w | .open .. => ()

variable {e}
@[simp] theorem e_patch (S : Set ι) (a b : W) (i : ι) : e (patch e S a b) i = if i ∈ S then e a i else e b i := by simp [patch]
theorem ext_cells {a b : W} (h : ∀ i, e a i = e b i) : a = b := e.injective (funext h)
/-- Two uniform tables may exchange their cells in `S`. -/
theorem mean_swap (S : Set ι) (g : W → W → ℝ≥0∞) : mean (unif W) (fun a => mean (unif W) fun b => g (patch e S a b) (patch e S b a)) =
    mean (unif W) fun a => mean (unif W) fun b => g a b := by
  have inv (p : W × W) : (patch e S (patch e S p.1 p.2) (patch e S p.2 p.1), patch e S (patch e S p.2 p.1) (patch e S p.1 p.2)) = p :=
    Prod.ext (ext_cells (e := e) fun i => by by_cases h : i ∈ S <;> simp [h]) (ext_cells (e := e) fun i => by by_cases h : i ∈ S <;> simp [h])
  have := mean_unif_equiv (⟨fun p => (patch e S p.1 p.2, patch e S p.2 p.1), fun p => (patch e S p.1 p.2, patch e S p.2 p.1), inv, inv⟩ :
    W × W ≃ W × W) fun p => g p.1 p.2
  rwa [mean_unif_prod, mean_unif_prod fun p : W × W => g p.1 p.2] at this
theorem mean_apart {S : Set ι} {a b : W → ℝ≥0∞} (ha : Local e S a) (hb : Local e Sᶜ b) :
    mean (unif W) (fun x => a x * b x) = mean (unif W) a * mean (unif W) b := by
  have := mean_swap (e := e) S fun x _ => a x * b x
  simp only [mean_const] at this
  rw [← this, ← mean_mul_const]
  refine mean_congr _ fun x _ => ?_
  rw [← mean_mul]
  refine mean_congr _ fun y _ => ?_
  rw [ha _ x fun i hi => by simp [hi], hb _ y fun i hi => by simp [show i ∉ S from hi]]
variable [Fintype N]
theorem mean_update (n : N) (g : (N → W) → ℝ≥0∞) :
    mean (unif (N → W)) g = mean (unif (N → W)) fun V => mean (unif W) fun u => g (update V n u) := by
  have inv (p : (N → W) × W) : (update (update p.1 n p.2) n (p.1 n), update p.1 n p.2 n) = p := by simp
  have := mean_unif_equiv (⟨fun p => (update p.1 n p.2, p.1 n), fun p => (update p.1 n p.2, p.1 n), inv, inv⟩ :
    (N → W) × W ≃ (N → W) × W) fun p => g p.1
  rw [mean_unif_prod, mean_unif_prod fun p : (N → W) × W => g p.1] at this
  simp only [mean_const] at this
  exact this.symm

variable (W ι N) in
/-- What is public of a box: the opened owners, the owners of cells and the tests. -/
structure Pub where (opened : N → Prop) (own : ι → Option N) (log : N → W → Prop)
namespace Pub
variable (p : Pub W ι N)
def cells (n : N) : Set ι := {i | p.own i = some n}
def gone : Set ι := {i | ∃ n, p.own i = some n ∧ p.opened n}
variable (e) in
def Good : Prop := ∀ n, Local e (p.cells n) (p.log n)
def Fits (w : W) : Prop := ∀ n, p.log n w
variable (e) in
/-- The box behind a public state. The old cells of opened owners are those of `X`. -/
def state (w : W) (V : N → W) (X : W) : Box W ι N :=
  ⟨patch e p.gone X w, fun n => if p.opened n then some (patch e (p.cells n) w (V n)) else none, p.own, p.log, False⟩
def read (n : N) (S : Set ι) {Y : Type} (φ : W → Y) (y : Y) : Pub W ι N :=
  ⟨p.opened, claim p.own n S, update p.log n fun t => p.log n t ∧ φ t = y⟩
def opens (n : N) : Pub W ι N := ⟨fun m => p.opened m ∨ m = n, p.own, p.log⟩
variable {p}
theorem fits_congr (hp : p.Good e) {a b : W} (h : ∀ i, p.own i ≠ none → e a i = e b i) : p.Fits a ↔ p.Fits b :=
  forall_congr' fun n => by rw [hp n a b fun i hi => h i (by rw [show p.own i = _ from hi]; nofun)]
theorem fits_read {n S} {Y : Type} {φ : W → Y} {y w} : (p.read n S φ y).Fits w ↔ p.Fits w ∧ φ w = y := by
  refine ⟨fun h => ⟨fun m => ?_, ?_⟩, fun h m => ?_⟩
  · have := h m
    by_cases k : m = n
    · subst k; simp only [read, update_self] at this; exact this.1
    · simpa only [read, update_of_ne k] using this
  · have := h n
    simp only [read, update_self] at this; exact this.2
  · by_cases k : m = n
    · subst k; simp only [read, update_self]; exact ⟨h.1 m, h.2⟩
    · simpa only [read, update_of_ne k] using h.1 m
theorem good_read (hp : p.Good e) {n S} {Y : Type} {φ : W → Y} (hl : Local e S φ) (ho : ∀ i ∈ S, ∀ m, p.own i = some m → m = n) (y : Y) :
    (p.read n S φ y).Good e := fun m a b h => by
  have old : Agree e (p.cells m) a b := fun i hi => h i (by
    have : p.own i = some m := hi
    simp [cells, read, claim, this])
  by_cases k : m = n
  · subst k
    have new : Agree e S a b := fun i hi => h i (by
      rcases c : p.own i with _ | m'
      · simp [cells, read, claim, c, hi]
      · simp [cells, read, claim, c, ho i hi _ c])
    simp only [read, update_self, hp m a b old, hl a b new]
  · simp only [read, update_of_ne k, hp m a b old]
end Pub

variable (e) in
def worth (F : α → ℝ≥0∞) (A : Prog (Ask W ι N Ty) Ask.Ans α) (s : Box W ι N) : ℝ≥0∞ :=
  mean (lawWith (box e true) A s) fun r => if r.2.foul then 1 else F r.1
variable (e) in
def least (F : α → ℝ≥0∞) (A : Prog (Ask W ι N Ty) Ask.Ans α) (p : Pub W ι N) (w : W) (V : N → W) : ℝ≥0∞ := ⨅ X, worth e F A (p.state e w V X)
theorem stays (again : Bool) (x : Ask W ι N Ty) (s : Box W ι N) (h : s.foul) : ∀ r ∈ (box e again x s).support, r.2.foul := by
  intro r hr
  cases x with
  | read n S k φ => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact .inl h
  | «open» n test => obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact .inl h
theorem worth_foul {F : α → ℝ≥0∞} {A : Prog (Ask W ι N Ty) Ask.Ans α} {s : Box W ι N} (h : s.foul) : 1 ≤ worth e F A s :=
  le_mean _ fun r hr => (if_pos (lawWith_inv (stays true) A h r hr)).ge

theorem run {F : α → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) (A : Prog (Ask W ι N Ty) Ask.Ans α) {p : Pub W ι N} (hp : p.Good e) :
    mean (unif W) (fun w => ind (p.Fits w) * mean (fixed (plain w) A) F) ≤
      mean (unif W) fun w => mean (unif (N → W)) fun V => ind (p.Fits w) * least e F A p w V := by
  have foul {A : Prog (Ask W ι N Ty) Ask.Ans α} {p : Pub W ι N} (h : ∀ w V X, 1 ≤ worth e F A (p.state e w V X)) :
      mean (unif W) (fun w => ind (p.Fits w) * mean (fixed (plain w) A) F) ≤
        mean (unif W) fun w => mean (unif (N → W)) fun V => ind (p.Fits w) * least e F A p w V :=
    mean_mono _ fun w _ => le_mean _ fun V _ => mul_le_mul_right ((mean_le_one _ hF).trans (le_iInf (h w V))) _
  induction A generalizing p with
  | ret a =>
    refine mean_mono _ fun w _ => le_mean _ fun V _ => mul_le_mul_right (le_iInf fun X => ?_) _
    simp [worth, lawWith, fixed, Pub.state]
  | draw l k ih =>
    simp only [fixed, mean_bind, ← mean_mul l]
    rw [mean_comm]
    refine (mean_mono _ fun b _ => ih b hp).trans ?_
    rw [mean_comm]
    refine mean_mono _ fun w _ => ?_
    rw [mean_comm]
    refine mean_mono _ fun V _ => ?_
    rw [mean_mul]
    refine mul_le_mul_right (le_iInf fun X => ?_) _
    simp only [worth, lawWith, mean_bind]
    exact mean_mono _ fun b _ => iInf_le _ X
  | ask x k ih =>
    cases x with
    | read n S kd φ =>
      by_cases c : ¬ Local e S φ ∨ ∃ i ∈ S, ∃ n', p.own i = some n' ∧ n' ≠ n
      · refine foul fun w V X => ?_
        simp only [worth, lawWith, box, PMF.pure_bind]
        exact worth_foul (.inr c)
      push Not at c
      let D : Set ι := {i | i ∈ S ∧ p.own i = none ∧ p.opened n}
      have step (w V X) : least e F (k (φ (patch e D (V n) w))) (p.read n S φ (φ (patch e D (V n) w))) (patch e D (V n) w)
          (update V n (patch e D w (V n))) ≤ worth e F (.ask (.read n S kd φ) k) (p.state e w V X) := by
        have val : φ ((p.state e w V X).table n) = φ (patch e D (V n) w) := c.1 _ _ fun i hi => by
          rcases o : p.own i with _ | m
          · by_cases q : p.opened n <;> simp [Box.table, Pub.state, Pub.cells, Pub.gone, D, q, o, hi]
          · obtain rfl := c.2 i hi m o
            by_cases q : p.opened m <;> simp [Box.table, Pub.state, Pub.cells, Pub.gone, D, q, o]
        refine (iInf_le _ (patch e p.gone X w)).trans (le_of_eq ?_)
        simp only [worth, lawWith, box, PMF.pure_bind, val]
        congr 2
        simp only [Pub.state, Box.read, Pub.read, Box.mk.injEq, true_and]
        refine ⟨ext_cells (e := e) fun i => ?_, funext fun m => ?_, by rw [← val]; rfl, ?_⟩
        · rcases o : p.own i with _ | m <;> by_cases q : p.opened n <;> by_cases hi : i ∈ S <;> simp [Pub.gone, claim, D, o, q, hi] <;> tauto
        · by_cases q : p.opened m
          · simp only [q, if_true, Option.some.injEq]
            refine ext_cells (e := e) fun i => ?_
            by_cases r : m = n
            · subst r
              rcases o : p.own i with _ | m' <;> by_cases hi : i ∈ S <;> simp [Pub.cells, claim, D, o, q, hi]
            · rcases o : p.own i with _ | m' <;> by_cases hi : i ∈ S <;> simp [Pub.cells, claim, D, o, hi, update_of_ne r, Ne.symm r]
          · simp only [q, if_false]
        · simp only [false_or, Box.Fouls, eq_iff_iff, false_iff]
          push Not
          exact c
      let G (w : W) (V : N → W) := ind (p.Fits w) * least e F (k (φ w)) (p.read n S φ (φ w)) w V
      calc mean (unif W) (fun w => ind (p.Fits w) * mean (fixed (plain w) (.ask (.read n S kd φ) k)) F)
          = ∑' y, mean (unif W) fun w => ind ((p.read n S φ y).Fits w) * mean (fixed (plain w) (k y)) F := by
            refine (Hidden.mean_fibres _ φ fun y w => ind (p.Fits w) * mean (fixed (plain w) (k y)) F).trans ?_
            simp only [Pub.fits_read, ind_and, mul_assoc, mul_left_comm]
        _ ≤ ∑' y, mean (unif W) fun w => mean (unif (N → W)) fun V => ind ((p.read n S φ y).Fits w) * least e F (k y) (p.read n S φ y) w V :=
            ENNReal.tsum_le_tsum fun y => ih y (Pub.good_read hp c.1 c.2 y)
        _ = mean (unif W) fun w => mean (unif (N → W)) (G w) := by
            refine Eq.symm ((Hidden.mean_fibres _ φ fun y w => mean (unif (N → W)) fun V =>
              ind (p.Fits w) * least e F (k y) (p.read n S φ y) w V).trans ?_)
            simp only [Pub.fits_read, ind_and, mul_assoc, mul_left_comm, mean_mul]
        _ = mean (unif (N → W)) fun V => mean (unif W) fun u => mean (unif W) fun w =>
              G (patch e D u w) (update V n (patch e D w u)) := by
            rw [mean_comm, mean_update n]
            refine mean_congr _ fun V _ => ?_
            rw [mean_swap D fun w u => G w (update V n u), mean_comm]
        _ ≤ _ := by
            rw [mean_comm (unif W) (unif (N → W))]
            refine le_trans ?_ (mean_update n _).ge
            refine mean_mono _ fun V _ => mean_mono _ fun u _ => mean_mono _ fun w _ => ?_
            have := le_iInf (step w (update V n u))
            simp only [update_self, update_idem] at this
            exact mul_le_mul' (ind_congr (Pub.fits_congr hp fun i hi => by simp [D, hi])).le this
    | «open» n test =>
      by_cases c : p.opened n ∨ ¬ ∀ t, test t ↔ p.log n t
      · refine foul fun w V X => ?_
        simp only [worth, lawWith, mean_bind, box, mean_map]
        exact le_mean _ fun u _ => worth_foul (.inr (c.imp (fun q => by simp [Pub.state, q]) id))
      push Not at c
      obtain rfl : test = p.log n := funext fun t => propext (c.2 t)
      let C := p.cells n
      let Hh (w : W) (V : N → W) := least e F (k ()) (p.opens n) w V
      have step (w V X u) : Hh (patch e C u w) (update V n (patch e C w u)) ≤
          worth e F (k ()) ((p.state e w V X).opens (Ty := Ty) e n (p.log n) u) := by
        refine (iInf_le _ (patch e p.gone X w)).trans (le_of_eq ?_)
        congr 1
        simp only [Pub.state, Box.opens, Pub.opens, Box.mk.injEq, true_and]
        refine ⟨ext_cells (e := e) fun i => ?_, funext fun m => ?_, by simp [Box.Fouls, c.1]⟩
        · rcases o : p.own i with _ | m
          · simp [Pub.gone, Pub.cells, C, o]
          · by_cases q : p.opened m <;> by_cases r : m = n <;> simp [Pub.gone, Pub.cells, C, o, q, r]
        · by_cases r : m = n
          · subst r
            simp only [or_true, if_true, update_self, Option.some.injEq]
            exact ext_cells (e := e) fun i => by by_cases hi : p.own i = some m <;> simp [Pub.cells, C, hi]
          · simp only [r, or_false, update_of_ne r]
            split_ifs
            · refine congrArg _ (ext_cells (e := e) fun i => ?_)
              by_cases hi : p.own i = some m <;> simp [Pub.cells, C, hi, r]
            · rfl
      have blind (w V) : Local e Cᶜ fun u => Hh w (update V n u) := fun a b h => by
        refine iInf_congr fun X => congrArg _ ?_
        simp only [Pub.state, Box.mk.injEq, true_and, and_true]
        funext m
        by_cases r : m = n
        · subst r
          simp only [update_self]
          split_ifs
          · exact congrArg _ (ext_cells (e := e) fun i => by
              by_cases hi : i ∈ C
              · simp [show i ∈ (p.opens m).cells m from hi]
              · simp [show i ∉ (p.opens m).cells m from hi, h i hi])
          · rfl
        · simp only [update_of_ne r]
      refine (ih () (p := p.opens n) hp).trans ?_
      by_cases z : (unif W).toOuterMeasure {t | p.log n t} = 0
      · refine (mean_le _ fun w _ => mean_le _ fun V _ => ?_).trans zero_le
        rw [ind_neg fun h => event_ne_zero_iff.2 ⟨w, h n, by simp⟩ z, zero_mul]
      refine (ENNReal.mul_le_mul_iff_right z (event_ne_top _ _)).1 ?_
      calc (unif W).toOuterMeasure {t | p.log n t} * mean (unif W) (fun w => mean (unif (N → W)) fun V => ind (p.Fits w) * Hh w V)
          = mean (unif (N → W)) fun V => mean (unif W) fun w => mean (unif W) fun u =>
              ind (p.Fits w) * (ind (p.log n u) * Hh w (update V n u)) := by
            rw [mean_comm, mean_update n, ← mean_mul]
            refine mean_congr _ fun V _ => ?_
            rw [mean_comm, ← mean_mul]
            refine mean_congr _ fun w _ => ?_
            rw [mean_mul, mean_mul, mean_apart (fun a b h => by rw [hp n a b h]) (blind w V), mean_ind, mul_left_comm]
        _ = mean (unif (N → W)) fun V => mean (unif W) fun u => mean (unif W) fun w =>
              ind (p.Fits w) * (ind (p.log n u) * Hh (patch e C u w) (update V n (patch e C w u))) := by
            refine mean_congr _ fun V _ => ?_
            rw [← mean_swap (e := e) C fun w u => ind (p.Fits w) * (ind (p.log n u) * Hh w (update V n u))]
            refine mean_congr _ fun u _ => mean_congr _ fun w _ => ?_
            rw [← mul_assoc, ← mul_assoc, ← ind_and, ← ind_and]
            have a : p.log n (patch e C u w) = p.log n u := hp n _ _ fun i hi => by simp [show i ∈ C from hi]
            have b : p.log n (patch e C w u) = p.log n w := hp n _ _ fun i hi => by simp [show i ∈ C from hi]
            have d (m) (r : m ≠ n) : p.log m (patch e C u w) = p.log m w := hp m _ _ fun i hi => by
              have : p.own i = some m := hi
              simp [C, Pub.cells, this, r]
            refine congrArg (· * _) (ind_congr ⟨fun h => ⟨fun m => ?_, a ▸ h.1 n⟩, fun h => ⟨fun m => ?_, b ▸ h.1 n⟩⟩)
            · by_cases r : m = n
              exacts [r ▸ b ▸ h.2, d m r ▸ h.1 m]
            · by_cases r : m = n
              exacts [r ▸ a ▸ h.2, (d m r).symm ▸ h.1 m]
        _ ≤ _ := by
            rw [mean_comm (unif W) (unif (N → W)), ← mean_mul]
            refine mean_mono _ fun V _ => ?_
            rw [mean_comm, ← mean_mul]
            refine mean_mono _ fun w _ => ?_
            rw [mean_mul, mul_left_comm, least, ENNReal.mul_iInf_of_ne z (event_ne_top _ _)]
            refine mul_le_mul_right (le_iInf fun X => ?_) _
            simp only [worth, lawWith, mean_bind, box, mean_map, if_true]
            rw [mul_mean_given]
            refine mean_mono _ fun u _ => ?_
            split_ifs with q
            · rw [ind_pos q, one_mul]; exact step w V X u
            · rw [ind_neg q, zero_mul]

theorem plain_eq (A : Prog (Ask W ι N Ty) Ask.Ans α) {s : Box W ι N} (h : ∀ n, s.table n = s.w) :
    (lawWith (box e false) A s).map Prod.fst = fixed (plain s.w) A := by
  induction A generalizing s with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, fixed, PMF.map_bind, ih _ h]
  | ask x k ih =>
    cases x with
    | read n S kd φ => simp only [lawWith, fixed, box, PMF.pure_bind, plain, h n]; exact ih _ (s := s.read e n S φ) h
    | «open» n test =>
      simp only [lawWith, fixed, box, PMF.pure_map, PMF.pure_bind, plain, Bool.false_eq_true, if_false]
      refine ih _ (s := s.opens e n test s.w) fun m => ?_
      by_cases r : m = n
      · simp [Box.table, Box.opens, r]
      · simpa [Box.table, Box.opens, update_of_ne r] using h m

/-- The box that keeps its table against the box that draws again. -/
theorem cells {F : α → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) (A : Prog (Ask W ι N Ty) Ask.Ans α) :
    mean (unif W) (fun w => mean (lawWith (box e false) A (.first w)) fun r => F r.1) ≤
      mean (unif W) fun w => mean (lawWith (box e true) A (.first w)) fun r => if r.2.foul then 1 else F r.1 := by
  have := run (e := e) hF A (p := ⟨fun _ => False, fun _ => none, fun _ _ => True⟩) fun _ _ _ _ => rfl
  simp only [Pub.Fits, implies_true, ind_pos trivial, one_mul] at this
  refine le_trans (le_of_eq (mean_congr _ fun w _ => ?_)) (this.trans (mean_mono _ fun w _ => mean_le _ fun V _ => (iInf_le _ w).trans ?_))
  · exact (mean_map ..).symm.trans (congrArg (mean · F) (plain_eq (e := e) A (s := .first w) fun _ => rfl))
  · refine le_of_eq (congrArg (worth e F A) ?_)
    simp only [Pub.state, Box.first, if_false, Box.mk.injEq, and_true]
    exact ext_cells (e := e) fun i => by simp

end RobustTools.Proof.Cells
