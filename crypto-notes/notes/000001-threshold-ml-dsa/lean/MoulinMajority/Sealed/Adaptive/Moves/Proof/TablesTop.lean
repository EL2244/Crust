import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesTidy
/-! # From the KEM with hidden secrets to private tables: the gains through the layer, and the sum of the steps -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Upto)
open MoulinMajority.Sealed (own_of_cost near_then near_widen)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {W : Gear G} {m M : ℕ} {s : Trunk G} {a : Aux G m}
set_option exponentiation.threshold 600

/-! ## The gains through the layer -/
def boxAsk : Call' G m → Bool := (· matches .ask ..)
theorem box_profile : (toBox W m).Profile Svc.marked boxAsk (max · 1) := by
  rintro x ⟨s, a⟩ u
  have side (z) (k) : Weigh boxAsk k (.ask (.inr z) .ret : Prog _ (Up G m) (Below G z)) (max k 1) := ⟨le_max_right .., fun _ => trivial⟩
  obtain ⟨y, w, f, e⟩ := host_once (W := W) (s := s) (boxWay G W m) u a (by cases x <;> first | rfl | cases u)
  refine ⟨_, e, fun k => weigh_map f ?_⟩
  cases y with
  | ora | cell | extra => exact side _ k
  | keyed => exact ⟨rfl, le_max_left .., fun _ => trivial⟩
  | half y z =>
    show Weigh boxAsk k (seen (V := Up G m) (fun z => .ask (.inr z) .ret) a (s.ring.point true y z)) (max k 1)
    generalize s.ring.point true y z = p; unfold seen; cases a.fixed.lookup p
    · obtain ⟨_ | _, _⟩ := p <;> exact side _ k
    · trivial
  | value | use => cases w
theorem upto_raw (p) : Upto (onBelow boxAsk) (raw (V := Up G m) (fun z => .ask (.inr z) .ret) p) 0 := by
  obtain ⟨_ | _, _⟩ := p <;> exact .ask _ id le_rfl
theorem upto_seen (p) : Upto (onBelow boxAsk) (seen (V := Up G m) (fun z => .ask (.inr z) .ret) a p) 0 := by
  rw [seen]; cases a.fixed.lookup p
  exacts [upto_raw p, .ret _]
theorem upto_run (y : Atom G) : Upto (onBelow boxAsk) ((boxWay G W m).run s a y) (heavy y).toNat := by
  cases y with
  | ora | cell | extra => exact .ask _ id (Nat.zero_le _)
  | keyed => exact .ask _ id le_rfl
  | half => exact upto_seen _
  | value => exact Upto.then (upto_seen _) fun _ => Upto.then (upto_seen _) fun _ => .ret _
  | use z u =>
    show Upto _ (Option.elim _ _ _) _
    cases slot a.nums (sign z)
    exacts [.ret _, .ask _ id le_rfl]
theorem upto_foldl {Q A : Type} {R : Q → Type} {c : Q → Bool} {f : β → A → Prog Q R β} (h : ∀ b x, Upto c (f b x) 0) (l : List A) (b) : Upto c (l.foldlM f b) 0 := by
  induction l generalizing b with
  | nil => exact .ret _
  | cons x l ih => rw [List.foldlM_cons]; exact (h b x).then ih
theorem upto_pre (x : Svc G) : Upto (onBelow boxAsk) ((boxWay G W m).pre x s a) 0 := by
  cases x with
  | fall j =>
    show Upto _ (ite _ _ _) _
    split
    · exact .ret _
    refine upto_foldl (fun b z => ?_) _ _
    cases slot b.nums (sign z)
    · exact .ret _
    · exact ⟨le_rfl, fun _ => (Upto.then (upto_raw _) fun _ => Upto.then (upto_raw _) fun _ => .ret _).1⟩
  | _ => exact .ret _
variable {B : Caller (Svc.Ans (G := G))} {v : Gains}
theorem box_gains (hv : v.Bounds Svc.marked B) (t : Tame B M) :
    (v.under (max · 1) (0 + 512 * ((6 * G.n + 2 ^ 10) * M) + 0 * 0)).Bounds boxAsk ((toBox W m).run B) :=
  (tools.passes _ _ _ _ _ _ _ _ (toBox W m) _ _ _ box_profile).1 ⟨(first (0, 0) 0, {})⟩ B v _
    (own_of_cost (toBox W m) Svc.marked _ cost wide (fun _ => ⟨fun _ _ _ _ => trivial⟩)
      (fun x _ o nb => (upto_pre x).then fun _ => .map _ ((code_cost x o nb).via upto_run)) (fun _ _ => .ret _) B _ (fun _ => weighs_cost t) fun _ => t.narrow) hv

/-! ## The sum -/
theorem card_slot : Fintype.card (Slot G (2 * M)) ≤ G.n * G.n * M := by
  have := Fintype.card_le_of_injective (fun x : {p : Party G × Party G // p.1 < p.2} × Bool => if x.2 then x.1.1 else x.1.1.swap) (by
    rintro ⟨⟨⟨a, b⟩, u⟩, _ | _⟩ ⟨⟨⟨c, d⟩, w⟩, _ | _⟩ e <;> cases e
    exacts [rfl, (lt_asymm u w).elim, (lt_asymm u w).elim, rfl])
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at this ⊢
  rw [← mul_assoc]; exact Nat.mul_le_mul_right _ this
theorem real_le {x y ε δ : ℝ} {n : ℕ} (h : ENNReal.ofReal x ≤ ENNReal.ofReal y + n * .ofReal ε + .ofReal δ) (y0 : 0 ≤ y) (e0 : 0 ≤ ε) (d0 : 0 ≤ δ) :
    x ≤ y + n * ε + δ := by
  rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add y0 (by positivity), ← ENNReal.ofReal_add (by positivity) d0,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
theorem slots_room : Fintype.card (Slot G (2 * M)) ^ 2 + 2 * (2 * G.n * M * (G.n * G.n)) + 2 * (G.n * (2 * G.n * M * (G.n + 2 * G.n * M))) ≤ secrets G M ^ 2 := by
  have h₁ := Nat.pow_le_pow_left ((card_slot (G := G) (M := M)).trans (show _ ≤ G.n ^ 2 * (M + 1) by nlinarith [Nat.zero_le (G.n ^ 2)])) 2
  have h₂ : 2 * (2 * G.n * M * (G.n * G.n)) + 2 * (G.n * (2 * G.n * M * (G.n + 2 * G.n * M))) ≤ 2 * (G.n ^ 2 * (M + 1)) * (2 ^ 9 * G.n * (M + 1)) := by
    nlinarith [Nat.zero_le (G.n ^ 3 * M), Nat.zero_le (G.n ^ 3 * M ^ 2), Nat.zero_le (G.n ^ 3)]
  have h₃ (a b c : ℕ) : a ^ 2 + 2 * a * b ≤ (a + b + c) ^ 2 := by nlinarith [Nat.zero_le (a * c), Nat.zero_le (b * c), Nat.zero_le (b ^ 2), Nat.zero_le (c ^ 2)]
  rw [show secrets G M = G.n ^ 2 * (M + 1) + 2 ^ 9 * G.n * (M + 1) + 2 ^ 12 * (M + 1) by unfold secrets; ring, add_assoc]
  exact (add_le_add h₁ h₂).trans (h₃ ..)
theorem sum_up {p q q' r x x' e e' h n n' c s t N : ℝ} (k : Near q q' x (e + h ^ 2 / (2 * N))) (a : p ≤ q + n * (1 / N) + c) (b : q' ≤ r + t + n' * (1 / N))
    (q0 : 0 ≤ q') (x0 : 0 ≤ x) (e0 : 0 ≤ e) (n0 : 0 ≤ n) (c0 : 0 ≤ c) (pos : 0 < N) (lx : x ≤ x') (le : e ≤ e') (room : h ^ 2 + 2 * n + 2 * n' ≤ s ^ 2) :
    Near p r x' (e' + 2 * s ^ 2 / (2 * N) + c + t) := by
  have d := near_then (x := 0) (e := n * (1 / N) + c) (le_add_of_le_of_nonneg (Real.sqrt_le_sqrt (a.trans_eq (add_assoc ..))) le_rfl) k (by positivity) x0 (by positivity)
  have := div_le_div_of_nonneg_right (room.trans (show s ^ 2 ≤ 2 * s ^ 2 by nlinarith [sq_nonneg s])) (show (0 : ℝ) ≤ 2 * N by linarith)
  rw [add_div, add_div, mul_div_mul_left n _ two_ne_zero, mul_div_mul_left n' _ two_ne_zero, ← mul_one_div n N, ← mul_one_div n' N] at this
  exact near_widen d le_rfl (by linarith) (by linarith)
theorem toTables_of (h₁ : Opened) (h₂ : Tidied) (h₃ : Planted) (h₄ : Clashed) (h₅ : Guessed) : ToTables := fun G W P r B v M fit mono hv t ow dr bd pa len => by
  have good (o n) (c : Law.Calls o (B ()) n) : Good o (B ()) (start P r (2 * M) n) := ⟨ow, ⟨dr, bd⟩, pa, t.pairs, c⟩
  have : ∀ x : Use G, Countable x.Ans := fun x => by rcases x with (_ | _ | _) | _ <;> infer_instance
  have k := tools.keyed Dig (Slot G (2 * M)) (Use G) Use.Ans may Use.law (secrets G M) ((toBox W (2 * M)).run B) _
    (fun x => (Finset.card_le_univ _).trans (Nat.pow_le_pow_iff_left two_ne_zero |>.1 (((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans slots_room)))
    (by convert box_gains (W := W) hv t using 2; rename_i x; cases x <;> rfl)
  have card : ((Fintype.card Dig : ℕ) : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  simp only [Gains.under, max_self, one_mul, card] at k
  rw [zero_add] at k
  obtain ⟨m₁, m₂, p₁, p₂⟩ := mono.hide _ _ (secrets G M / 2 ^ 512) _ (calls_room (G := G) (M := M))
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)) le_rfl
  rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 from pow_succ' 2 512, ← mul_one_div (M * G.n : ℝ), ← Nat.cast_mul]
  obtain ⟨a, b⟩ := h₃ G W P r _ _ B fit (good flows _ t.flows)
  have c0 := (chance_nonneg ..).trans (Tidying.collide_chance W mono hv t)
  have b' := b.trans ((h₄ G W P r _ _ B fit (good flows _ t.flows)).trans (add_le_add (h₅ G W P r _ _ B (good checks _ t.checks)) le_rfl))
  rw [← ENNReal.ofReal_natCast (G.n * _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at b'
  exact sum_up k ((real_le ((h₁ G W P r _ B len (good _ _ (calls_none _))).trans ((h₂ G W B v M mono hv t).trans (add_le_add a le_rfl))) (chance_nonneg ..)
      (by positivity) c0).trans (add_le_add (add_le_add (Many.boxed_early ..) le_rfl) le_rfl))
    ((Many.boxed_late ..).trans (real_le b' (chance_nonneg ..) (by positivity) (mul_nonneg (Nat.cast_nonneg _) (by positivity)))) (chance_nonneg ..) p₁ p₂
    (Nat.cast_nonneg _) c0 (by positivity) m₁ m₂ (by exact_mod_cast slots_room)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
