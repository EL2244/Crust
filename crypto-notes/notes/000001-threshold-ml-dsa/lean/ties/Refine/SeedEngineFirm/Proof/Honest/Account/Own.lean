import Refine.SeedEngineFirm.Proof.Honest.Account.Message
import Refine.SeedEngineFirm.Proof.Account.Shape
/-! # The two terms of an honest prover cancel -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
open Refine.SeedEngine.Proof Refine.SeedEngineFirm.Proof.Account
variable {R : Type} [CommRing R] {β γ : Type → Type} {s : Shape}

theorem zip_back {a b : List R} (h : a.length = b.length) : a = List.zipWith (· + ·) b (List.zipWith (· - ·) a b) :=
  List.ext_getElem (by simp [h]) fun _ _ _ => by simp
theorem less_add {a b : List R} (h : a.length ≤ b.length) {k} (hk : k < a.length) : a.getD k 0 = b.getD k 0 + (List.zipWith (· - ·) a b).getD k 0 := by
  simp [hk, hk.trans_le h]
theorem Both.forall {P : ℕ → ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → γ R → Prop} {x y} (h : ∀ l, Both (P l) x y) :
    Both (fun C i p q => ∀ l, P l C i p q) x y :=
  ⟨fun l => (h l).1, fun l => (h l).2.1, fun l => (h l).2.2.1, fun l => (h l).2.2.2.1, fun l => (h l).2.2.2.2.1, fun l => (h l).2.2.2.2.2⟩
theorem kept_length {C : Checks R} {i} (hi : i < 6) (c : Carry C accountRings[i]!) (aes k j st) {l} (hl : l < s.blocks[i]!.length) :
    (C.values (s.kept (maskOf aes k j st s.asks) l i)).length = 2 * (s.blocks[i]!)[l]! - 2 := by
  have := at_succ s i hl
  have := at_mono s i (show l + 1 ≤ s.blocks[i]!.length from hl)
  rw [Shape.kept, c.lanes, List.length_take, List.length_drop, mask_length hi c, count]
  omega
theorem values_length (C : Checks R) (p : Check.Parts R) (b : ℕ) : (p.values C b).length = 2 * b - 2 := by simp [Check.Parts.values]

theorem ring_zero {C : Checks R} {i} (hi : i < 6) (k : Carry C accountRings[i]!) {y} (hy : Shaped s y) {p} (a : Long (wide (y.sizes[i]!)[1]!) p) (b : Clean p)
    {K : ℕ → List R} {z x} (hk : ∀ l, K l = valuesAt s l C i (levels C s.blocks[i]! K z l p)) (hx : x = lastOf s C i (levels C s.blocks[i]! K z s.levels p)) (θ) :
    gap (levels C s.blocks[i]! K z s.levels p) (x.getD 0 0) true θ = 0 := by
  have le := le_levels s i
  simp only [lastOf, valuesAt, hy.blocks hi] at le hk hx ⊢
  exact gap_zero (levels_end a _ _ le) (levels_clean k.nodes.1 k.nodes.2 (blocks_small _) a b fun l _ hl => by rw [hk, if_pos hl])
    (fun ne => by rw [hx, if_neg ne]; rfl) θ
/-- On true rows, true kept values and the true x, Δ is zero. -/
theorem sum_zero {y} (hy : Shaped s y) (o : y.Ok) (cl : y.Closed) (κ : Luck) (fit : κ.w.Fit y) (zero : y.Zero)
    (unit : ∀ u ∈ κ.w.stars, IsUnit (1 + u.getD 0 0 ^ 256)) (x₀) {K : ℕ → ℕ → Vec} {x : ℕ → Vec} {c : ℕ → Six Check.Parts}
    (hc : ∀ l, c l = after s K κ.z l (first y κ.w (sixOf x₀))) (hk : ∀ l, Both (fun C i p _ => C.values (K l i) = valuesAt s l C i p) (c l) (c l))
    (hx : Both (fun C i p _ => C.values (x i) = lastOf s C i p) (c s.levels) (c s.levels)) : Both (fun _ _ a _ => a = 0) (gaps κ s y x₀ K x true) κ.θ := by
  obtain rfl := funext hc
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := first_long o cl fit (sixOf x₀)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := carries units units
  exact ⟨ring_zero (by omega) b1 hy a1.1 (a1.2 zero unit) (fun l => (hk l).1) hx.1 _, ring_zero (by omega) b2 hy a2.1 (a2.2 zero unit) (fun l => (hk l).2.1) hx.2.1 _,
    ring_zero (by omega) b3 hy a3.1 (a3.2 zero unit) (fun l => (hk l).2.2.1) hx.2.2.1 _,
    ring_zero (by omega) b4 hy a4.1 (a4.2 zero unit) (fun l => (hk l).2.2.2.1) hx.2.2.2.1 _,
    ring_zero (by omega) b5 hy a5.1 (a5.2 zero unit) (fun l => (hk l).2.2.2.2.1) hx.2.2.2.2.1 _,
    ring_zero (by omega) b6 hy a6.1 (a6.2 zero unit) (fun l => (hk l).2.2.2.2.2) hx.2.2.2.2.2 _⟩

variable {own shadow : Book} (same : Same own shadow) (o : own.Ok) (cl : own.Closed) (hs : Shaped s own) (aes : Cipher) (k : keys.Keys) (j : ℕ) (st : Bytes)
include same o hs
theorem short_sum : (own.add shadow).shortInner.length = (maskOf aes k j st s.asks 0).ss.length :=
  (shortInner_length ((same_sum same).ok o)).trans ((short_length ..).trans hs.inputs.1).symm
omit o in
theorem inner_length : Both (fun C i e _ => e.length = s.inputs[1 + i]! ∧ e.length ≤ (C.values (maskOf aes k j st s.asks (1 + i))).length)
    (own.add shadow).inner (own.add shadow).inner := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (hs.same (same_sum same)).inputs.2
  refine Both.imp (P := fun _ i e _ => e.length = s.inputs[1 + i]!) ⟨(List.length_map _).trans a1, (List.length_map _).trans a2, (List.length_map _).trans a3,
    (List.length_map _).trans a4, (List.length_map _).trans a5, (List.length_map _).trans a6⟩ fun C i _ _ hi c e => ⟨e, ?_⟩
  rw [mask_length hi c, e, count, Shape.at']
  omega
/-- The parts of the message hold these vectors. -/
theorem sent_parts (c : ℕ → Six Check.Parts) : let μ := maskOf aes k j st s.asks; let y := own.add shadow
    List.Forall₂ (fun c a => HasAll (inputRings.zip c) a.1 ∧ a.2 = codes (inputRings.zip c) a.1) s.parts (List.zip
      ((.ten (List.zipWith (· - ·) y.shortInner (μ 0).ss) :: vecsOf (fun C i e => less C e (μ (1 + i))) y.inner) ::
        (List.range (s.levels + 1)).map fun l => .ten [] :: vecsOf (sentAt s μ l) (c l))
      (inputBytes y μ :: (List.range (s.levels + 1)).map fun l => bytesOf (sentAt s μ l) (c l))) := by
  have six : s.blocks.length = 6 := hs.1 ▸ rfl
  refine .cons (part_codes _ _ _ (hs.2.1 ▸ rfl) (by simp [short_sum same o hs aes k j st, short_length])
    ((inner_length same hs aes k j st).imp fun C i _ _ _ _ e => by rw [less, List.length_zipWith, ← e.1, min_eq_left e.2])) ?_
  rw [← List.zip_eq_zipWith, List.zip_map']
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  refine fun l hl => part_codes (sentAt s _ l) (c l) [] (n := 0 :: _) (by simp [six]) rfl (Both.all _ _ fun C i p _ hi c => ?_)
  have := le_levels s i
  have := List.mem_range.1 hl
  rw [Nat.add_comm 1, List.getElem!_cons_succ, getElem!_pos (List.map _ s.blocks) i (by rw [List.length_map]; omega), List.getElem_map, ← getElem!_pos s.blocks i, sentAt, valuesAt, lastOf, less]
  by_cases b : l < s.blocks[i]!.length
  · rw [if_pos (by omega), if_pos b, if_pos b, List.length_zipWith, values_length, kept_length hi c _ _ _ _ b, min_self]
  · by_cases a : l < s.levels
    · rw [if_pos a, if_neg b, if_neg b, if_neg (by omega)]; rfl
    · rw [if_neg a, if_neg b]
      simp only [show l = s.levels by omega, true_and, ne_eq, ite_not, apply_ite List.length]; rfl

include cl
/-- **The term of the prover and the public term add up to zero.** -/
theorem own_zero (κ : Luck) (c : ℕ → Six Check.Parts) (v : ℕ → ℕ → Vec) : let μ := maskOf aes k j st s.asks; let y := own.add shadow
    let y' := y.enter y.shortInner y.inner
    κ.w.Fit y' → y'.Zero → (∀ u ∈ κ.w.stars, IsUnit (1 + u.getD 0 0 ^ 256)) →
    (∀ l, c l = after s (fun l i => (vecsOf (valuesAt s l) (c l))[i]!) κ.z l (first y' κ.w (sixOf (s.last μ)))) →
    (v 0 = fun i => (vecsOf (fun C i e => less C e (μ (1 + i))) y.inner)[i]!) → (∀ l ≤ s.levels, v (1 + l) = fun i => (vecsOf (sentAt s μ l) (c l))[i]!) →
    Both (fun _ _ a b => a + b = 0) (terms κ s aes k j st own (v (s.levels + 1))) (gaps κ s (shadow.enter (List.zipWith (· - ·) y.shortInner (μ 0).ss)
      (sixOf (v 0))) (fun i => .zero accountRings[i]! 1) (fun l => v (1 + l)) (v (s.levels + 1)) true) := by
  intro μ y y' fit zero unit hc v0 v1
  let K (l i : ℕ) := (vecsOf (valuesAt s l) (c l))[i]!
  have sum := same_sum same
  have e := same_enter (sum.ok o) (shortInner_length (sum.ok o)) y.inner
  have hy := (hs.same sum).same e
  have kept (l) := vecs_at (valuesAt s l) (c l)
  have sent (l) := vecs_at (sentAt s μ l) (c l)
  have z := sum_zero hy (e.ok (sum.ok o)) (e.closed (sum.closed cl)) κ fit zero unit (s.last μ) (x := v (s.levels + 1)) hc kept
    ((sent s.levels).imp fun C i p _ _ _ a => by rw [Nat.add_comm, v1 _ le_rfl, a, sentAt, if_neg (lt_irrefl _)])
  have inputs : Both (fun C i e _ => ∀ n < s.inputs[1 + i]!, e.getD n 0 = (C.values (μ (1 + i))).getD n 0 + (C.values (v 0 i)).getD n 0) y.inner y.inner :=
    ((inner_length same hs aes k j st).and (vecs_at (fun C i e => less C e (μ (1 + i))) y.inner)).imp fun C i e _ _ _ a n hn => by
      rw [v0, a.2]; exact less_add a.1.2 (a.1.1 ▸ hn)
  have level (n) := ((kept n).and (sent n)).imp (Q := fun C i _ _ => n < s.blocks[i]!.length →
      ∀ a, Adds fun l => (C.values (Tri.of (s.kept μ) (fun l => v (1 + l)) K l n i)).getD a 0) fun C i p _ hi c b hn a => by
    have := le_levels s i
    have len := kept_length hi c aes k j st hn
    simp only [sentAt, show n < s.levels by omega, if_true, valuesAt, hn, less] at b
    refine Each.getD (y := fun l => C.values (Tri.of (s.kept μ) (fun l => v (1 + l)) K l n i)) (.adds ?_ ?_) linAdds.zero a <;>
      simp only [Tri.of, v1 n (by omega), K, b.1, b.2]
    · rw [List.length_zipWith, values_length, len, min_self]
    · exact zip_back ((values_length ..).trans len.symm)
  have levels : Both (fun C i M _ => ∀ n < s.blocks[i]!.length, ∀ a, M fun l => (C.values (Tri.of (s.kept μ) (fun l => v (1 + l)) K l n i)).getD a 0) sums sums :=
    Both.forall level
  have last : Both (fun C i M _ => M fun l => (C.values (Tri.of (s.last μ) (fun i => .zero accountRings[i]! 1) (s.last μ) l i)).getD 0 0) sums sums :=
    show Both (fun C i _ _ => Adds fun l => (C.values (Tri.of (s.last μ) (fun i => .zero accountRings[i]! 1) (s.last μ) l i)).getD 0 0) units units from
      Both.all _ _ fun C i _ _ _ k => by simp only [Adds, Tri.of, k.zero.2.1, List.getD_cons_zero, add_zero]
  have flags : Both (fun _ _ M _ => ∀ a, M fun l => if Tri.of false true true l then a else 0) sums sums := by simp [Both, sums, Adds, Tri.of]
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ((book_sum same).enter modsSum (s := Tri.of (μ 0).ss (List.zipWith (· - ·) y.shortInner (μ 0).ss) y.shortInner)
    (.adds (by simp [Tri.of, μ, y, short_sum same o hs aes k j st]) (zip_back (short_sum same o hs aes k j st)))
    (e := Tri.of (sixOf fun i => μ (1 + i)) (sixOf (v 0)) y.inner) (n := fun i => s.inputs[1 + i]!) (fun l => by
      cases l
      exacts [hs.inputs.2.imp fun _ _ _ _ _ _ e => e.le, (hs.same same).inputs.2.imp fun _ _ _ _ _ _ e => e.le,
        (hs.same sum).inputs.2.imp fun _ _ _ _ _ _ e => e.le]) inputs).gaps modsSum κ s (v (s.levels + 1)) last levels flags
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := z
  exact ⟨a1.symm.trans z1, a2.symm.trans z2, a3.symm.trans z3, a4.symm.trans z4, a5.symm.trans z5, a6.symm.trans z6⟩

end Refine.SeedEngineFirm.Honest.Account
