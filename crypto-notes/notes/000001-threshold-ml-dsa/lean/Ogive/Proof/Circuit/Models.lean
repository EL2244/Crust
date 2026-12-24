import Ogive.Proof.Circuit.Cells
import Ogive.Proof.Circuit.Fair
import Ogive.Proof.Circuit.Relayed
import Ogive.Proof.Circuit.Computes
/-! # The circuit gives the kits of the ideal pool -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common
variable {J : ℕ}
attribute [local irreducible] made

theorem eq_mean {α : Type} {p : PMF α} {c : ENNReal} {g : α → ENNReal} (h : ∀ a, c = g a) : c = mean p g := by rw [← funext h, mean_const]
theorem has_verdict {ρ : Row} (h : Shaped ρ) (v : ρ.Circle) : (circuit ρ).Has (At (outputs ρ).b v.val) := by
  obtain ⟨w, a, b⟩ := (forms ρ h).last v.val (ZMod.val_lt v)
  have := (forms ρ h).room; have : v.val < ρ.G := ZMod.val_lt v
  rw [b]; exact max_le (a.trans (Nat.sub_le _ _)) (by show _ + 1 ≤ _; omega)
/-- Stores that meet all relations hold the kits of their number and masks. -/
theorem kept_eq {ρ : Row} (h : Shaped ρ) {x : Fin 3 → Store J} (m : ∀ i, (circuit ρ).Meets i (x i) (x (i + 2))) (l : Fin 3) :
    kept ρ x = dealt ρ l (drawn ρ fun g => (x g).bit) (fun g => mask ρ (x g).bit) fun g => pieces ρ g (x g) := by
  funext n g
  refine Prod.ext rfl ?_
  simp only [kept, dealt]; split_ifs with e
  · funext v
    have := congrFun (sums _ (counts ρ h).1 J x m _ (has_verdict h v)) n
    rw [(computes ρ h J _ n).2 v, Finset.sum_apply, sum_from g] at this
    rw [← this]; unfold pieces
    exact (by decide : ∀ a b c : ZMod 2, a = a + b + c + b + c) _ _ _
  · rfl
theorem dealt_congr {ρ : Row} {l : Fin 3} {E : Fin J → ℕ} {r : Fin 3 → Fin J → ρ.Circle} {b b' : Fin 3 → Fin J → ρ.Circle → ZMod 2} (h : ∀ g ≠ l, b g = b' g) :
    dealt ρ l E r b = dealt ρ l E r b' := by
  funext n g
  simp only [dealt]; split_ifs with e
  · rw [h _ (e ▸ (three g).1), h _ (e ▸ (three g).2.1)]
  · rw [h g e]
variable {Γ : Setting} {S : Three.Seats Γ}
theorem hidden_iff (g : Fin 3) : Three.Hidden S g ↔ S g ≠ Γ.u ∧ S (g + 1) ≠ Γ.u := by
  have m (p : Fin 3) : p ∈ univ.filter (Form.three.Holds · g) ↔ p = g ∨ p = g + 1 := mem_filter.trans (and_iff_right (mem_univ _))
  simp only [Three.Hidden, Seats.group, mem_image, m, or_and_right, exists_or, exists_eq_left, not_or]
theorem hidden_beside (h : Seated .three S) {c : Fin 3} (hc : S c = Γ.u) : (∀ g, Three.Hidden S g ↔ g = c + 1) ∧ Three.last S = c + 1 := by
  have inj : Injective S := StrictMono.injective h
  have a (g) : Three.Hidden S g ↔ g = c + 1 := by rw [hidden_iff, ← hc, inj.ne_iff, inj.ne_iff]; clear hc; revert c g; decide
  refine ⟨a, ?_⟩
  simp only [Three.last, a]; fin_cases c <;> rfl
/-- The values that the simulator names. -/
def inner (c : Fin 3) (a b : Store J) : Three.Named Γ := ⟨fun n g => if h : n < J then mask Γ.ρ (if g = c then a else b).bit ⟨n, h⟩ else 0,
  fun n g => if h : n < J then pieces Γ.ρ g (if g = c then a else b) ⟨n, h⟩ else 0⟩
theorem named_eq (c : Fin 3) (a b : (circuit Γ.ρ).Streams J) (y x : (circuit Γ.ρ).View J) : named c a b y x =
    if x.2 = y.2 ∧ (circuit Γ.ρ).Meets c (store a x.1) (store b y.1) then some (inner c (store a x.1) (store b y.1)) else none := by
  simp only [named, if_true, if_neg (three c).2.1]; rfl
theorem pooled_beside (h : Shaped Γ.ρ) (kit : Γ.D.kit = Γ.ρ.kitLaw) (pid) (seat : Seated .three S) {c : Fin 3} (hc : S c = Γ.u) (s : Fin 3 → (circuit Γ.ρ).Streams J) (lie)
    (x : (circuit Γ.ρ).Streams J × (circuit Γ.ρ).Strings J → Places J) (hx : ∀ h, (circuit Γ.ρ).Solves c lie (update s (c + 1) h.1) h.2 (x h)) :
    (fun h => ((circuit Γ.ρ).seen c h.2 (x h), if (circuit Γ.ρ).Tested c (x h) then some (kept Γ.ρ (beside c (x h))) else none)) <$> unif _ =
      unif _ >>= fun y => (named c (s c) (s (c + 2)) y (lie y)).elim (pure (y, none)) fun v => (fun k => (y, some k)) <$> ideal pid S v J := ext_mean fun φ => by
  obtain ⟨hid, last⟩ := hidden_beside seat hc
  obtain ⟨n₁, n₂, n₃, -⟩ := three c
  let v (y) : Three.Named Γ := inner c (store (s c) (lie y).1) (store (s (c + 2)) y.1)
  let out (y E m) := if (lie y).2 = y.2 ∧ (circuit Γ.ρ).Meets c (store (s c) (lie y).1) (store (s (c + 2)) y.1) then
    some (dealt Γ.ρ (c + 1) E (update (fun g => mask Γ.ρ (ext (s g).1)) (c + 1) m) fun g n => (v y).piece n g) else none
  have key := congrArg (mean · fun p => φ (p.1, out p.1 p.2.1 p.2.2)) (hides Γ.ρ h J c s lie x hx)
  simp only [mean_map', mean_bind', mean_pure'] at key ⊢
  refine .trans (congrArg _ (funext fun r => ?_)) (key.trans (congrArg _ (funext fun y => ?_)))
  · have := And.intro (hx r).tested_iff (And.intro (hx r).told_eq (hx r).heard_eq)
    rw [update_of_ne n₁.symm, update_of_ne n₃] at this
    obtain ⟨e, ha, hb⟩ := this
    simp only [out, ← e]; split_ifs with k
    · rw [kept_eq h ((hx r).tested k) (c + 1)]
      simp only [(hx r).bits, apply_update (fun _ (a : (circuit Γ.ρ).Streams J) => mask Γ.ρ (ext a.1))]
      rw [dealt_congr fun g hg => funext fun n => ?_]
      simp only [v, inner, dif_pos n.2, beside]; split_ifs with e
      · rw [ha]
      · obtain rfl : g = c + 2 := ((cases₃ c g).resolve_left e).resolve_left hg
        rw [hb]
    · rfl
  · simp only [out, named_eq]; split_ifs with k
    · simp only [Option.elim_some, cells Γ pid S, mean_map', mean_bind', mean_pure', mean_const, kit, hid, last]
      refine congrArg _ (funext fun E => ?_)
      rw [mean_entry (n := 3) (c + 1)]
      refine congrArg _ (funext fun m => eq_mean fun r => eq_mean fun b' => ?_)
      rw [dealt_congr (b' := fun g n => if g = c + 1 then b' g n else (v y).piece n g) fun g hg => by simp only [if_neg hg]]
      congr 4; funext g n
      rcases cases₃ c g with rfl | rfl | rfl <;> simp [inner, n₁.symm, n₂, n₃]
    · simp
theorem faithful_ideal (h : Shaped Γ.ρ) (kit : Γ.D.kit = Γ.ρ.kitLaw) (pid) (out : ∀ p, S p ≠ Γ.u) (x : Three.Named Γ) (φ : Kept Γ.ρ J → ENNReal) :
    mean (unif (Fin 3 → (circuit Γ.ρ).Streams J)) (fun s => φ (kept Γ.ρ fun g => ((circuit Γ.ρ).run faithful s g).1)) = mean (ideal pid S x J) φ := by
  have hid (g) : Three.Hidden S g := (hidden_iff g).2 ⟨out _, out _⟩
  have key := congrArg (mean · fun p => φ (dealt Γ.ρ 0 p.1 p.2.1 ![0, p.2.2.1, p.2.2.2])) (spreads Γ.ρ h J)
  simp only [mean_map', mean_bind', mean_pure', cells Γ pid S, kit, hid, if_true, Three.last] at key ⊢
  refine .trans (congrArg _ (funext fun s => ?_)) (key.trans (congrArg _ (funext fun E => congrArg _ (funext fun r => ?_))))
  · have st := settles _ (counts _ h).1 J faithful s
    rw [kept_eq h (fun i => st.faithful_held i ▸ st.meets i) 0]
    simp only [st.ledBit]
    exact congrArg _ (dealt_congr fun g hg => by fin_cases g; exacts [absurd rfl hg, rfl, rfl])
  · rw [mean_three, mean_comm]
    exact congrArg _ (funext fun b => congrArg _ (funext fun a => eq_mean fun _ =>
      congrArg _ (dealt_congr fun g hg => by fin_cases g; exacts [absurd rfl hg, rfl, rfl])))
theorem pooled (h : Shaped Γ.ρ) (kit : Γ.D.kit = Γ.ρ.kitLaw) : Pooled Γ := fun pid S J seat => by
  have ord := (counts _ h).1
  refine ⟨fun c hc => pooled_beside h kit pid seat hc, fun out v lie x hx => ext_mean fun φ => ?_⟩
  have bij (s) : Bijective fun pad => (circuit Γ.ρ).wire pad (x (s, pad)) :=
    Finite.injective_iff_bijective.1 fun p p' e => (hx (s, p)).fixes ord (hx (s, p')) e
  let ψ (s) (y : Fin 3 → (circuit Γ.ρ).Strings J) := φ (y, if lie y = y then some (kept Γ.ρ fun g => ((circuit Γ.ρ).run faithful s g).1) else none)
  simp only [mean_map', mean_bind', mean_unif_prod]
  refine .trans (congrArg _ (funext fun s => .trans (congrArg _ (funext fun pad => ?_)) (mean_bij (bij s) (ψ s)))) ?_
  · simp only [ψ, ← (hx (s, pad)).arrived_iff]; split_ifs with k
    · rw [(hx (s, pad)).faithful ord k]
    · rfl
  · rw [mean_comm]
    refine congrArg _ (funext fun y => ?_)
    split_ifs
    · rw [mean_map', faithful_ideal h kit pid out v fun k => φ (y, some k)]
    · simp
theorem models : Models := ⟨fun _ => pooled, fun r hr Γ h => pooled (h.1 ▸ shapes r hr) (by rw [h.2, h.1, Row.draws]; split_ifs <;> rfl)⟩
end Ogive.Wires
