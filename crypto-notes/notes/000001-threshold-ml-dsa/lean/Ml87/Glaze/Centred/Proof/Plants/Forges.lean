import Ml87.Glaze.Centred.Proof.Plants.ForgesTests
import Ml87.Glaze.Centred.Proof.Plants.ForgesSends
import Ml87.Glaze.Centred.Proof.Plants.Plan
-- A copy of `Glaze.Centred.Proof.Plants.Forges` at the constants of ML-DSA-87.
/-! # A test under a key between honest parties passes only on what the other end sent -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Forging
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α : Type} {C : Finset (Party Γ.ρ)} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}
variable {b b' : Notes π Γ.ρ} {T T' : Table π Γ R₀}

theorem lv_mono {P P' : α → Prop} {p : OnLow π Γ R₀ α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  have := lv_bind (f := pure) (S := P') h i; rwa [bind_pure] at this
/-- One run changes. -/
theorem Good.change (h : Good C z b T) (fine : b'.Fine C 2) (k : Keeps T T') {i cm s} (e : b'.sec = update b.sec (i, cm) s) (st : s.stage ≠ 0)
    (sent : ∀ l ∉ C, l ≠ i → ∃ e, s.sent l = some e ∧ linkOf C z l e.1 ≠ none)
    (roots : ∀ sid j, s.sid = some sid → T' (.pub (.root sid {i, j} (among s.seeds {i, j}))) ≠ none)
    (said : ∀ sid l j, b'.said (sid, l, j) ≠ none → b'.owner (sid, l) ≠ none) (mail : ∀ l cm' j, b'.mail (l, cm', j) ≠ none → (l, cm') = (i, cm) ∨ b.mail (l, cm', j) ≠ none) :
    Good C z b' T' := by
  refine ⟨fine, fun l cm' => ?_, fun l cm' sid j => ?_, said, fun l cm' j m => ?_⟩ <;> rw [e] <;> by_cases c : (l, cm') = (i, cm)
  · cases c; rw [update_self]; exact fun l _ => sent l
  · rw [update_of_ne c]; exact h.sent l cm'
  · cases c; rw [update_self]; exact roots sid j
  · rw [update_of_ne c]
    exact fun a => let ⟨_, t⟩ := Option.ne_none_iff_exists'.1 (h.roots l cm' sid j a); by simp [k _ _ _ _ t]
  · rwa [c, update_self]
  · rw [update_of_ne c]; exact h.mail l cm' j ((mail l cm' j m).resolve_left c)
theorem Good.keeps (h : Good C z b T) (k : Keeps T T') : Good C z b T' :=
  { h with roots := fun i cm sid j a => let ⟨_, t⟩ := Option.ne_none_iff_exists'.1 (h.roots i cm sid j a); by simp [k _ _ _ _ t] }
theorem Good.code (h : Good C z b T) {y} (o : b.Open C R₀ y) : ∀ r ∈ (lawWith (ro Low.law) (code C 2 z u y b) T).support, Good C z r.1.2 r.2 := by
  intro r hr
  have fine := lawWith_leaves (h.fine.code (z := z) (u := u) o) _ r hr
  have k := (Ext.run (fun _ _ e => e) _ r hr).keeps
  have by' {P : y.Ans × Notes π Γ.ρ → Prop} (l : Leaves P (Plants.code C 2 z u y b)) : P r.1 := lawWith_leaves l _ r hr
  cases y with
  | pub | root | use => exact (by' (P := fun r => r.2 = b) (lv_map (lv_all _ fun _ => rfl))) ▸ h.keeps k
  | peek | put => exact (by' (P := fun r => r.2 = b) rfl) ▸ h.keeps k
  | take i cm cms parcels =>
    have e := h.fine.early (i := i) (cm := cm) (by rw [o.2.1]; norm_num)
    refine by' (P := fun a => a.2.Fine C 2 → Good C z a.2 r.2) (lv_seq _ fun got fine => h.change fine k rfl ?_ ?_ ?_ h.said fun _ _ _ => .inr) fine <;> split
    any_goals simp [e]
    all_goals exact fun l a a' => by simpa using h.sent i cm l (by rw [o.2.1]; norm_num) a a'
  | meet i cm same =>
    refine by' (P := fun a => a.2.Fine C 2 → Good C z a.2 r.2) (lv_seq _ fun ok fine => h.change fine k rfl ?_ (fun l => h.sent i cm l (by rw [o.2]; norm_num))
      (fun sid j => (h.keeps k).roots i cm sid j) h.said fun _ _ _ => .inr) fine
    dsimp only; split <;> norm_num
  | deal i cm count keys =>
    rw [Plants.code, show count = (⟨count, o.2.2⟩ : Fin R₀) from rfl, deal_two b _ _ T] at hr
    obtain ⟨s, pads, tags, e, he, hr⟩ := lawWith_leaves (P := fun a => ∃ s pads tags e, Parcels (C := C) (z := z) (i := i) (k := ⟨count, o.2.2⟩) (s := s) pads tags e ∧
      a = dealt C i cm s b e) (lv_seq _ fun s => lv_seq _ fun pads => lv_seq _ fun tags => lv_map (lv_mono (parcels pads tags) fun e he => ⟨s, pads, tags, e, he, rfl⟩)) _ r hr
    rw [hr] at fine ⊢
    refine h.change fine k rfl one_ne_zero (fun l a a' => ?_) (by simp) h.said fun l cm' j m => ?_
    · exact ⟨(_, 0), by simp [he l a, a'], linkOf_link o.1 a a' ⟨count, o.2.2⟩⟩
    · by_cases c : l = i ∧ cm' = cm ∧ j ∉ C
      exacts [.inl (Prod.ext c.1 c.2.1), .inr fun d => m ((if_neg c).trans d)]
  | greet i cm sid =>
    rw [Plants.code, greet_two b _ _ T] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    have read j := Ext.run (T₀ := a.2) (fun _ _ e => e) _ r hr _ _ (each_read (fun j => (sid, {i, j}, among (b.sec (i, cm)).seeds {i, j})) T a ha j)
    obtain ⟨same, hr⟩ := lawWith_leaves (P := fun a => ∃ same, a = greeted C z i cm sid b same) (lv_seq _ fun v => lv_map (lv_all _ fun same => ⟨same, rfl⟩)) _ r hr
    rw [hr] at fine ⊢
    refine h.change fine k rfl (by simp) (fun l => h.sent i cm l (by rw [o.2.1]; norm_num)) (fun sid' j e => ?_) (fun sid' l j s => ?_) fun _ _ _ => .inr
    · cases e; simp [read j]
    · by_cases c : (sid', l) = (sid, i)
      · cases c; simp [greeted]
      · exact fun d => h.said sid' l j (fun d' => s ((if_neg fun x => c (Prod.ext x.1 x.2.1)).trans d')) ((update_of_ne c ..).symm.trans d)
theorem keeps_written {n w} (o : b.Open C R₀ (.put n w)) : Keeps T (written w T) := fun sid G s v t => by
  have : w (.root sid G s) = none := by_contra fun c => by simpa using o.2 _ c
  simp [written, this, t]

section
variable {E σ : Type} {RE : E → Type} (H : (x : E) → σ → PMF (RE x × σ))
/-- The mean of the largest value at level 1. -/
def upper (t : Safe π Γ R₀ × σ) (f : Safe π Γ R₀ × σ → ℝ≥0∞) : ℝ≥0∞ := mean (cells Γ R₀) fun ω => best C z t.1.1 t.1.2 ω fun g => f ((t.1.1, fill g t.1.2), t.2)
theorem upper_le {t : Safe π Γ R₀ × σ} {f e} (h : ∀ g, f ((t.1.1, fill g t.1.2), t.2) ≤ e) : upper (C := C) (z := z) t f ≤ e :=
  mean_le _ fun _ _ => best_le fun g _ => h g
theorem upper_mean {t : Safe π Γ R₀ × σ} {β : Type} (l : PMF β) (f : β → Safe π Γ R₀ × σ → ℝ≥0∞) :
    upper (C := C) (z := z) t (fun s => mean l (f · s)) ≤ mean l fun a => upper (C := C) (z := z) t (f a) := by
  simp only [upper]; rw [mean_comm l]
  exact mean_mono _ fun ω _ => best_le fun g h => mean_mono _ fun a _ => le_best h fun g => f a ((t.1.1, fill g t.1.2), t.2)
theorem run_le (p : Prog (Sub π Γ E) (Sub.Ans RE) α) {Q : ℕ} (paid : Paid Sub.cost p Q) (s : σ) {V : Bool → ℝ≥0∞} {F : α → ℝ≥0∞} (hV : ∀ b, V b ≤ 1) (hF : ∀ a, F a ≤ 1) :
    val (world C 1 z u H) V p (F ·.1) (({}, fun _ => none), s) ≤ val (world C 2 z u H) V p (F ·.1) (({}, fun _ => none), s) + Q / 2 ^ 256 := by
  refine le_trans ?_ (above (h := world C 1 z u H) (Φ := fun _ => upper (C := C) (z := z)) (Good := fun _ t => Good C z t.1.1 t.1.2) (pot := fun n _ => n / 2 ^ 256) hV hF
    (fun _ _ _ _ _ => le_add_right (upper_le fun _ => le_rfl)) (fun _ _ _ l f _ => upper_mean l f) ?_ paid
    ⟨fine_start, by simp, by simp, by simp, by simp⟩)
  · rw [early (V := fun T => val (world C 1 z u H) V p (F ·.1) (({}, T), s)) fun c T => read_early H (.lock c) (by simp) p V F {} T s]
    exact mean_mono _ fun ω _ => le_best (C := C) (z := z) ⟨fun _ _ => rfl, by simp, by simp⟩ fun g => val (world C 1 z u H) V p (F ·.1) (({}, fill g fun _ => none), s)
  rintro x n ⟨⟨b, T⟩, s⟩ f g le good f1 - ih
  have less : ((n - Sub.cost x : ℕ) : ℝ≥0∞) / 2 ^ 256 ≤ n / 2 ^ 256 := by gcongr; omega
  cases x with
  | stop v => exact le_add_right (upper_le fun _ => by simp [world])
  | ext x =>
    simp only [world, mean_map, Sum.elim_inr]
    refine le_trans ?_ ((mean_mono _ fun r _ => (ih r.1 ((b, T), r.2) good).trans (add_le_add_right less _)).trans_eq (mean_add_const ..))
    simp only [upper]; rw [mean_comm (H x s)]
    exact mean_mono _ fun ω _ => best_le fun g h => mean_mono _ fun r _ => le_best h fun g => f (r.1, (b, fill g T), r.2)
  | safe y =>
    by_cases o : b.Open C R₀ y
    swap
    · exact le_add_right (upper_le fun _ => by simp [world, o])
    have coded (st : Step C z u y) (e : ∀ k b, step C k z u y b = (lawWith (ro Low.law) (code C k z u y b.1) b.2).map fun r => (r.1.1, r.1.2, r.2)) :
        upper (C := C) (z := z) ((b, T), s) (fun s => mean (world C 1 z u H (.safe y) s) (Sum.elim V f)) ≤
          mean (world C 2 z u H (.safe y) ((b, T), s)) (Sum.elim V g) + n / 2 ^ 256 := by
      simp only [upper, world, o, if_true, e, mean_map, Sum.elim_inr, mean_fill]
      refine (st b T (fun g r => f (r.1.1, (r.1.2, fill g r.2), s)) good o fun _ _ => f1 _).trans ?_
      refine (add_le_add_left ((mean_mono _ fun r hr => ih r.1.1 ((r.1.2, r.2), s) (good.code o r hr)).trans_eq (mean_add_const ..)) _).trans_eq ?_
      rw [add_assoc, ← ENNReal.add_div, ← Nat.cast_add]
      exact congrArg (_ + ·) (congrArg (· / _) (congrArg _ (Nat.sub_add_cancel le)))
    cases y with
    | peek =>
      simp only [world, o, step, if_true, mean_map, mean_pure, Sum.elim_inr, upper]
      exact (ih (shown T) ((b, T), s) good).trans (add_le_add_right less _)
    | put m w =>
      simp only [world, o, step, if_true, mean_map, mean_pure, Sum.elim_inr, upper]
      refine le_trans ?_ ((ih () ((b, written w T), s) (good.keeps (keeps_written o))).trans (add_le_add_right less _))
      refine mean_mono _ fun ω _ => best_le fun g h => le_trans (le_of_eq ?_) (le_best (h.keeps good (keeps_written o)) fun g => f ((), (b, fill g (written w T)), s))
      congr 4; funext y; cases y <;> rfl
    | pub y => exact coded (step_pub y) fun _ _ => rfl
    | deal => exact coded (step_deal _ _ _ _) fun _ _ => rfl
    | take => exact coded (step_take _ _ _ _) fun _ _ => rfl
    | greet => exact coded (step_greet _ _ _) fun _ _ => rfl
    | meet => exact coded (step_meet _ _ _) fun _ _ => rfl
    | root => exact coded (step_root _ _ _) fun _ _ => rfl
    | use => exact coded (step_use _ _ _) fun _ _ => rfl
end
end Glaze.Game.Generated.Plants.Forging
namespace Glaze.Game.Generated.Plants
open Common

theorem forges : Forges := fun Γ π R₀ C z E σ α RE H s p Q _ _ _ paid => Near.symm fun F le => by
  have out (k) : mean (outcomeAt C k z H s p) F =
      mean (Common.unif _) fun u => val (world C k z u H) (F ∘ .inl) p (fun r => F (.inr r.1)) (({}, fun _ => none), s) := by
    rw [outcomeAt, mean_bind]
    exact congrArg _ (funext fun u => (mean_map ..).trans (congrArg _ (funext fun r => by cases r <;> rfl)))
  rw [out, out, ← mean_add_const]
  exact mean_mono _ fun u _ => by simpa using Forging.run_le H p paid s (V := F ∘ .inl) (F := fun a => F (.inr a)) (fun _ => le _) fun _ => le _

end Glaze.Game.Generated.Plants
