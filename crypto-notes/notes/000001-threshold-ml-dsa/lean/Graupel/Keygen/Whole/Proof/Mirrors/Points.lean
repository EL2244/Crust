import Graupel.Keygen.Whole.Proof.Mirrors.Shares
import Graupel.Keygen.Whole.Proof.Step
import Graupel.Proof.Ring
/-! # Two leads with the same vectors give the same tests and messages, and shares that differ by the opening key -/
noncomputable section
namespace Graupel.Keygen.Whole.Mirror
open Classical Finset Function Common
open Checks (primeQ)
open Tamper (away)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop}

/-- The least honest party is an uploader. -/
theorem lead_mem (h : Fit T N C) : lead N C ∈ honest N C ∧ (lead N C).val < T := by
  obtain ⟨h1, h2, h3⟩ := h
  have : #C < #{j : Party | j.val < T} := by
    rw [Fin.card_filter_val_lt]; omega
  obtain ⟨j, hj, hC⟩ := exists_mem_notMem_of_card_lt_card this
  have hj : j.val < T := by simpa using hj
  have m : j ∈ honest N C := by simp only [honest, mem_filter, mem_univ, true_and]; exact ⟨by omega, hC⟩
  rw [lead, dif_pos ⟨j, m⟩]
  exact ⟨min'_mem _ _, lt_of_le_of_lt (min'_le _ j m) hj⟩

/-! ## A state with the draws, streams and shares of a lead -/
variable (N C) (ω : Fin 4 → Coin) (R : Others) (n : Option Names) (L : Lead) (s : Run)
def wear : Run := { s with draws := (L.start N C R).draws, streams := (L.start N C R).streams }
def dress : Run := (wear N C R L s).holding N C n (L.whole ω R)
theorem dress_draws : (dress N C ω R n L s).draws = update R.draws (lead N C) L.draw := rfl
theorem dress_held : (dress N C ω R n L s).held = handed N C (n.getD 0) (L.whole ω R) := rfl
theorem dress_round : (dress N C ω R n L s).round = s.round := rfl
theorem dress_sent : (dress N C ω R n L s).sent = s.sent := rfl
theorem dress_pads : (dress N C ω R n L s).pads = s.pads := rfl
theorem dress_view (i) : (dress N C ω R n L s).view i = s.view i := rfl
theorem dress_echo (ι v) : (dress N C ω R n L s).Echo N C ι v ↔ s.Echo N C ι v := .rfl
theorem dress_note (i x) : (dress N C ω R n L s).note i x = dress N C ω R n L (s.note i x) := by cases x <;> rfl
variable (T) in
/-- The part of a dealt point that does not read the values of the least honest party. -/
def spare (i x : Party) : Point :=
  through T N i (if i = lead N C then 0 else (R.draws i).dealt) (fun j => if j ∈ C then s.named i j else R.streams i j) x
variable {N C} (hD : Deals) (fit : Fit T N C)
include hD fit
theorem dealing_eq (i x : Party) : (dress N C ω R n L s).dealing T N C i x =
    (if i = lead N C then away C x • L.draw.dealt else 0) + spare T N C R s i x := by
  show through T N i (update R.draws (lead N C) L.draw i).dealt (fun j => if j ∈ C then s.named i j else
    update R.streams (lead N C) (fun j => R.streams (lead N C) j + away C j • L.draw.dealt) i j) x = _
  unfold spare
  split_ifs with e
  · subst e; rw [update_self, update_self]
    exact (hD T N C _ x _ _ _ fit (lt_of_lt_of_le (lead_mem fit).2 fit.1)).1
  · rw [update_of_ne e, update_of_ne e, zero_add]
theorem points_eq (j : Party) : (dress N C ω R n L s).points T N C j =
    away C j • L.draw.dealt + (∑ i ∈ honest N C with i.val < T, spare T N C R s i j + s.extra j) := by
  show ∑ i ∈ honest N C with i.val < T, (dress N C ω R n L s).dealing T N C i j + s.extra j = _
  simp only [dealing_eq ω R n L s hD fit, sum_add_distrib, sum_ite_eq']
  rw [if_pos (mem_filter.2 (lead_mem fit)), add_assoc]
omit hD fit

/-! ## Lists and stored shares -/
theorem primeQ_dvd : ∀ l, primeQ l ∣ Q := by decide +kernel
theorem list_add (v : View) (a : ZQ) (x y : Point) (l c) :
    v.list (a • x + y) l c = (a.val : ZMod (primeQ l)) * v.list x l c + v.list y l c := by
  have e (z : ZQ) : (z.val : ZMod (primeQ l)) = ZMod.castHom (primeQ_dvd l) (ZMod (primeQ l)) z := by
    rw [ZMod.castHom_apply, ZMod.natCast_val]
  have g {κ : Type} [Fintype κ] (w : κ → ZMod (primeQ l)) (x y : κ → ZQ) (b b' : ZQ) :
      ∑ k, w k * ((a • x + y) k).val + (a * b + b').val =
        a.val * (∑ k, w k * (x k).val + b.val) + (∑ k, w k * (y k).val + b'.val) := by
    simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
    ring
  exact g _ x.1 y.1 _ _
theorem share_add (o : Fin 15360 → ℤ) (a : ZQ) (x x' y : Point) (ok : Coefficients) (h : ∀ k, x.1 k = x'.1 k + ok k) :
    coefficientElement (fun k => o k + (a • x + y).1 k) =
      coefficientElement (fun k => o k + (a • x' + y).1 k) + a • ringElement ok := by
  rw [← ofCoefficients_cast, ← coefficientElement_eq, ← map_smul, ← map_add]
  refine congrArg _ (funext fun k => ?_)
  show o k + (a * x.1 k + y.1 k) = o k + (a * x'.1 k + y.1 k) + a * ok k
  rw [h]; ring

/-! ## Two leads -/
variable {P : Public} {L} {L' : Lead} (hF : SameForms) (hU : SameUploads) (hS : Same P L L') {ι : ℕ} {v v' : View}
include hU hS hD fit in
theorem list_same (hv : v.weights = P.weights) (j : Party) :
    v.list ((dress N C ω R n L s).points T N C j) = v.list ((dress N C ω R n L' s).points T N C j) := by
  funext l c
  have : v.list L.draw.dealt l c = v.list L'.draw.dealt l c := by
    unfold View.list; rw [hv]; exact (hU P L L' hS).2.2.2 l c
  rw [points_eq ω R n L s hD fit, points_eq ω R n L' s hD fit, list_add, list_add, this]
include hU hS in
theorem projected_same (hv : v.bits = P.bits) (i : Party) :
    ((dress N C ω R n L s).draws i).projected v.bits = ((dress N C ω R n L' s).draws i).projected v.bits := by
  rw [dress_draws, dress_draws]
  by_cases e : i = lead N C
  · subst e; rw [update_self, update_self, hv]; exact (hU P L L' hS).2.1
  · rw [update_of_ne e, update_of_ne e]
include hU hS in
theorem rows_same (hv : Sound P 24 v) (i : Party) :
    ((dress N C ω R n L s).draws i).rows v.table = ((dress N C ω R n L' s).draws i).rows v.table := by
  rw [dress_draws, dress_draws]
  by_cases e : i = lead N C
  · subst e
    rw [update_self, update_self, rows_congr (T' := P.table) (hv.table le_rfl), rows_congr (T' := P.table) (hv.table le_rfl)]
    exact (hU P L L' hS).1
  · rw [update_of_ne e, update_of_ne e]
include hD fit in
theorem dealing_same (i : Party) {c : Party} (hc : c ∈ C) :
    (dress N C ω R n L s).dealing T N C i c = (dress N C ω R n L' s).dealing T N C i c := by
  rw [dealing_eq ω R n L s hD fit, dealing_eq ω R n L' s hD fit,
    (hD T N C _ c 0 0 0 fit (lt_of_lt_of_le (lead_mem fit).2 fit.1)).2 hc, zero_smul, zero_smul]
include hU hS hD fit in
theorem passes_same (hv : Sound P ι v) (hv' : Sound P (ι + 1) v') (i : Party) :
    (dress N C ω R n L s).Passes T N C loads i v v' ι ↔ (dress N C ω R n L' s).Passes T N C loads i v v' ι := by
  unfold Run.Passes
  split
  all_goals try simp only [dress_echo, dress_pads]
  · rw [projected_same ω R n s hU hS (hv'.bits le_rfl)]
  · rw [list_same ω R n s hD fit hU hS (hv.weights (by omega))]
include hF hU hS fit in
theorem run_share_same (hv : Sound P ι v) (j : Party) :
    (dress N C ω R n L s).share T j v ι = (dress N C ω R n L' s).share T j v ι := by
  unfold Run.share
  rw [dress_draws, dress_draws, dress_held, dress_held, handed, handed]
  by_cases e : j = lead N C
  · subst e
    rw [if_pos rfl, if_pos rfl, if_pos (lead_mem fit).2, if_pos (lead_mem fit).2, update_self, update_self, sub_sub, sub_sub,
      sub_eq_add_neg (L.whole ω R), sub_eq_add_neg (L'.whole ω R)]
    exact share_same hF hU hS ω R hv _ _
  · rw [if_neg e, if_neg e, update_of_ne e, update_of_ne e]
include hF hU hS fit in
theorem padded_same (hv : Sound P ι v) (i : Party) (u : Padded) :
    Order.padded T N C (dress N C ω R n L s) i ι v u = Order.padded T N C (dress N C ω R n L' s) i ι v u := by
  simp only [Order.padded, dress_sent, dress_pads, run_share_same ω R n s fit hF hU hS hv]
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl
theorem send_message (i : Party) (u : Padded) : (s.send T N C i ι v u).1 =
    if ι = 24 ∧ i.val < T then
      { padded := Order.padded T N C s i ι v u, rows := (s.draws i).rows v.table
        points := fun c => if c ∈ C ∧ c.val < N ∧ c ∉ follows T N i then s.dealing T N C i c else 0 }
    else if ι = 26 ∧ i.val < T then { padded := Order.padded T N C s i ι v u, shown := (s.draws i).projected v.bits }
    else if ι = 29 then { padded := Order.padded T N C s i ι v u, list := v.list (s.points T N C i) }
    else { padded := Order.padded T N C s i ι v u } := rfl
include hF hU hS hD fit in
theorem message_same (hv : Sound P ι v) (i : Party) (u : Padded) :
    ((dress N C ω R n L s).send T N C i ι v u).1 = ((dress N C ω R n L' s).send T N C i ι v u).1 := by
  rw [send_message, send_message, padded_same ω R n s fit hF hU hS hv]
  refine ite_congr rfl (fun h => ?_) fun _ => ite_congr rfl (fun h => ?_) fun _ => ite_congr rfl (fun h => ?_) fun _ => rfl
  · rw [rows_same ω R n s hU hS (h.1 ▸ hv)]
    congr 1
    funext c; exact ite_congr rfl (fun h => dealing_same ω R n s hD fit i h.1) fun _ => rfl
  · rw [projected_same ω R n s hU hS (hv.bits h.1.ge)]
  · rw [list_same ω R n s hD fit hU hS (hv.weights (by omega))]
/-- The state after party i has sent the padded value x in round ι on the view v. -/
def sending (i : Party) (ι : ℕ) (v : View) (x : Padded) : Run :=
  { s with round := update s.round i ι, sent := update s.sent i (update (s.sent i) ι v)
           pads := update s.pads i (update (s.pads i) ι x) }
theorem dress_send (i : Party) (u : Padded) : ((dress N C ω R n L s).send T N C i ι v u).2 =
    dress N C ω R n L (sending s i ι v (Order.padded T N C (dress N C ω R n L s) i ι v u)) := rfl
theorem secrets_eq (i : Party) : (dress N C ω R n L s).secrets T N C i v = { s.secrets T N C i v with
    share := coefficientElement fun k => v.opened (.ok k) + ((dress N C ω R n L s).points T N C i).1 k } := rfl
include hU hS hD fit in
theorem stored_same {ok : Coefficients} (h : ∀ k, L.value (.ok k) = L'.value (.ok k) + ok k) (i : Party) :
    ((dress N C ω R n L s).secrets T N C i v).share =
      ((dress N C ω R n L' s).secrets T N C i v).share + away C i • ringElement ok := by
  rw [secrets_eq, secrets_eq, points_eq ω R n L s hD fit, points_eq ω R n L' s hD fit]
  refine share_add _ _ _ _ _ _ fun k => ?_
  have := congrFun (hU P L L' hS).2.2.1 (.ok k)
  rw [Pi.sub_apply, Pi.sub_apply, h] at this
  show ((L.draw.mask (.ok k) : ℤ) : ZQ) = (L'.draw.mask (.ok k) : ℤ) + ok k
  rw [show L.draw.mask (.ok k) = L'.draw.mask (.ok k) + ok k by omega, Int.cast_add]
end Graupel.Keygen.Whole.Mirror
