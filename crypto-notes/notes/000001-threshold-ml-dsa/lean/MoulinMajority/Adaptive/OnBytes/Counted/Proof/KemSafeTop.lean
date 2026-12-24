import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemSafeFall
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemSafeHeavy
/-! # The certificate of the safe -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open Relay (listOf block)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

def safeCodes : List Code := List.replicate 10 (.num 0) ++ [(hash_made k).code, (hedge_made k).code, (source_made k).code,
  (nonce_made k).code, (seed_made k).code, (enc_made k).code, (pair_made' k).code, (outside_made k).code, (run_made k).code,
  (tag_made k).code, (check_made k).code, (brief_made k).code, (late_made k).code, (draws_made k).code, (dith_made k).code,
  (wide_made k).code, (show_made k).code, (refused_made k).code, (fall_made k).code]
theorem ex_picked {Q α : Type} {R : Q → Type} {J : Port Q R} {E δ v t c n} {q : Prog Q R α} {r : Rep α} (i : ℕ) (e : (safeCodes k)[i]? = some c) (hi : i < 32)
    (ht : v.fst = num i) (h : Cost.Ex E δ J (pair v t) q r c n) : Cost.Ex E δ J (pair v t) q r (Cost.pick (.comp .fst .fst) (safeCodes k) 0) (n + 1000) :=
  exLe (Ex.pick (m := 3) (congrArg (fun w => Prog.ret (w, 3)) ht) e h) (by
    have := Nat.size_le.2 (show i < 2 ^ 5 from hi)
    have := Nat.mul_le_mul (show i + 1 ≤ 32 from hi) (show 3 + 3 * i.size + 6 ≤ 24 by omega); omega)
theorem Does.picked {A : Type} {f : A → SecretCall G} {z n c} (h : Does k f z n c) (i : ℕ) (e : (safeCodes k)[i]? = some c) (hi : i < 32) (a : A)
    {E β π} [Lends E G k β π] {δ φ b j p v} {s : St G} {t} (hv : secCall β (f a) v) (ht : v.fst = num i) (hs : held β j p s t ∧ Room j s.1) :
    Cost.Ex E δ (low β G φ z) (pair v t) ((fun r => (r.1, r.2, s.2)) <$> s.1.answer k false (f a)) (Cost.both (secReply b (f a)) (held β j (p + cond z 0 3)))
      (Cost.pick (.comp .fst .fst) (safeCodes k) 0) (n π φ + 1000) :=
  ex_picked k i e hi ht ⟨(h E β π δ φ b j p a v s t hv hs.1 hs.2).out.left _ fun _ _ _ q => q⟩
abbrev startCode : Code := .pair .id (putCode 7 (putCode 5 (.num 0) (.pair (.num 1) (.num 0))) (.num (2 ^ 25)))
theorem held_start {β : ℕ} (big : 2 ^ 20 ≤ β) : held (G := G) β 0 0 ({}, []) (((num 0).put (key 5).path (pair (num 1) (num 0))).put (key 7).path (num (2 ^ 25))) := by
  have z : shelf [] (num 0) := ⟨⟨rfl, by decide⟩, fun i => get_zero _⟩
  refine ⟨⟨⟨⟨fun _ => get_zero _, nofun⟩, ⟨fun _ => get_zero _, nofun⟩, fun _ => get_zero _, fun _ => get_zero _, fun _ => get_zero _⟩, List.nodup_nil⟩,
    ⟨Nat.zero_le _, ⟨rfl, rfl, le_rfl, le_rfl⟩, by simp, nofun, nofun, nofun⟩, le_rfl, fun i => ?_⟩
  rw [get_put, get_put, get_zero]
  unfold slot; split <;> simp only [pair.injEq, num.injEq, true_and, Nat.reduceEqDiff, if_false, if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat]
  all_goals first | exact z | exact ⟨rfl, le_rfl⟩ | exact rfl | exact trivial | exact asSet_zero (by simp) | skip
  case h_6 => exact ⟨⟨rfl, by change 2 ≤ β; omega⟩, rfl, by change 1 ≤ β + 1; omega⟩
  all_goals exact fun _ => (get_zero _).symm ▸ (by first | exact rfl | exact many_nil.2 rfl)
theorem _root_.MoulinMajority.Adaptive.OnBytes.Code.Solver.safeCert : SafeCert k := by
  refine ⟨⟨startCode, .comp ask_made.code (.pair (.comp .fst .snd) (.comp .snd .fst)), Cost.pick (.comp .fst .fst) (safeCodes k) 0, .fst⟩, ?_,
    fun E β π L δ _ φ N u hN b hb => ⟨fun j c s t => ∃ p, held β j p s t ∧ p * unit π ≤ c, ⟨fun y w h => ?_, ?_, ?_, ?_⟩, fun _ _ _ _ ⟨_, h, _⟩ => h.1⟩⟩
  · simp only [Reduction.size, safeCodes, List.replicate, List.cons_append, List.nil_append]
    exact (add_le_add (add_le_add (add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  · exact .ret ⟨h, 0, ⟨0, held_start L.large.1, by simp⟩, by dsimp only; decide +kernel⟩
  · rintro j hj x v s t c ho ⟨_, ⟨⟩, hv, -⟩ ⟨p, hs, -⟩
    cases x <;> try cases ho
    rename_i f
    have K := (ask_made.spec G E β φ s.1 f _ hs.1 (hv.2.1 ▸ hv.2.2)).after (v := pair v t) (c' := .pair (.comp .fst .snd) (.comp .snd .fst)) (k := 7)
      (by rw [← hv.2.1]; rfl)
    have K' : Cost.Ex E 0 (low β G φ true) (pair v t) (once k (.ask f) s) (fun y w => funReply f y.1 w ∧ y.2 = s) _ _ :=
      ⟨(K.out.left (fun r => (r, s.1)) (P' := fun y (z : Val × ℕ) g => funReply f y.1 z.1 ∧ y.2 = s.1 ∧ z.2 + g ≤ _) fun _ _ _ q => ⟨q.1, rfl, q.2⟩).left _
        fun _ _ _ q => ⟨⟨q.1, by rw [q.2.1]⟩, q.2.2⟩⟩
    exact (ex_out K').out.mono fun _ _ _ q => ⟨q.1.1, q.1.2, q.2.trans (by
      change _ ≤ (safePrices.at π φ).sec; norm_num [_root_.MoulinMajority.Counted.Programs.Prices4.at, _root_.MoulinMajority.Counted.Programs.Price.at, safePrices]; omega)⟩
  · rintro j hj x v s t c ho ⟨_, ⟨⟩, hv, -⟩ ⟨p, hs, hc⟩
    have hs' : held β (j + 1) p s t ∧ Room (j + 1) s.1 := ⟨hs.mono (Nat.le_succ j) le_rfl (by omega), hs.room⟩
    have := L.large
    have plain {z n f} {q : Sf G (x.Reply × St G)} {r : Rep x.Reply} (h : Cost.Ex E δ (low β G φ z) (pair v t) q (Cost.both r (held β (j + 1) (p + cond z 0 3)))
        (Cost.pick (.comp .fst .fst) (safeCodes k) 0) n) (e : n + cond z 0 3 * unit π ≤ f) := (ex_out h).out.mono
      (P' := fun (y : x.Reply × St G) (z : Val × ℕ) g => r y.1 z.1.fst ∧ ∃ c', (∃ p, held β (j + 1) p y.2 z.1.snd ∧ p * unit π ≤ c') ∧ z.2 + g + c' ≤ f + c)
      fun _ _ _ q => ⟨q.1.1, _, ⟨_, q.1.2, le_rfl⟩, by have := q.2; rw [Nat.add_mul]; omega⟩
    have F : fee π φ + 100 + 1000 + 3 * unit π ≤ (safePrices.at π φ).ora := by norm_num [fee, unit, _root_.MoulinMajority.Counted.Programs.Prices4.at, _root_.MoulinMajority.Counted.Programs.Price.at, safePrices]; omega
    have F' : fee π φ + 1000 + 3 * unit π ≤ (safePrices.at π φ).ora := by omega
    have H' : load₁ π φ + 100 + 1000 + 0 * unit π ≤ (safePrices.at π φ).sec := by norm_num [load₁, _root_.MoulinMajority.Counted.Programs.Prices4.at, _root_.MoulinMajority.Counted.Programs.Price.at, safePrices]; omega
    have H : load₁ π φ + 1000 + 0 * unit π ≤ (safePrices.at π φ).sec := by omega
    have S : load₈ π φ + 1000 + 0 * unit π ≤ (safePrices.at π φ).show := by norm_num [load₈, _root_.MoulinMajority.Counted.Programs.Prices4.at, _root_.MoulinMajority.Counted.Programs.Price.at, safePrices]; omega
    cases x with
    | ask f => exact absurd rfl ho
    | hash y => exact plain ((hash_made k).spec.picked k (b := b) 10 rfl (by decide) y hv hv.1 hs') F'
    | hedge y n => exact plain ((hedge_made k).spec.picked k (b := b) 11 rfl (by decide) (y, n) hv hv.1 hs') F'
    | source h => exact plain ((source_made k).spec.picked k (b := b) 12 rfl (by decide) h hv (hv ▸ rfl) hs') F'
    | nonce => exact plain ((nonce_made k).spec.picked k (b := b) 13 rfl (by decide) () hv (hv ▸ rfl) hs') F'
    | seed => exact plain ((seed_made k).spec.picked k (b := b) 14 rfl (by decide) () hv (hv ▸ rfl) hs') F'
    | enc h => exact plain ((enc_made k).spec.picked k (b := b) 15 rfl (by decide) h hv hv.1 hs') F
    | pair h ct n x y => exact plain ((pair_made' k).spec.picked k (b := b) 16 rfl (by decide) (h, ct, n, x, y) hv (let ⟨_, _, _, _, e, _⟩ := hv; e ▸ rfl) hs') F'
    | outside h ct y => exact plain ((outside_made k).spec.picked k (b := b) 17 rfl (by decide) (h, ct, y) hv (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs') F'
    | run n y => exact plain ((run_made k).spec.picked k (b := b) 18 rfl (by decide) (n, y) hv (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs') F'
    | tag n y => exact plain ((tag_made k).spec.picked k (b := b) 19 rfl (by decide) (n, y) hv (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs') F'
    | check n y τ => exact plain ((check_made k).spec.picked k (b := b) 20 rfl (by decide) (n, y, τ) hv (let ⟨_, _, _, e, _⟩ := hv; e ▸ rfl) hs') F'
    | commitHash n key y => exact plain ((brief_made k).spec.picked k (b := b) 21 rfl (by decide) (n, key, y) hv (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs') F'
    | onlinePad n y h => exact plain ((late_made k).spec.picked k (b := b) 22 rfl (by decide) (n, y, h) hv (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs') H
    | draws n x => exact plain ((draws_made k).spec.picked k (b := b) 23 rfl (by decide) (n, x) hv (let ⟨_, e, _⟩ := hv; e ▸ rfl) hs') H
    | dither n y r => exact plain ((dith_made k).spec.picked k (b := b) 24 rfl (by decide) (n, y, r) hv (let ⟨_, _, _, e, _⟩ := hv; e ▸ rfl) hs') S
    | wide n => exact plain ((wide_made k).spec.picked k (b := b) 25 rfl (by decide) n hv hv.1 hs') S
    | disclose n l => exact plain ((show_made k).spec.picked k (b := b) 26 rfl (by decide) (n, l) hv (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs') S
    | refused n x => exact plain ((refused_made k).spec.picked k (b := b) 27 rfl (by decide) (n, x) hv (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) hs') H'
    | fall h set pads =>
      obtain ⟨le, K⟩ := (fall_made k).spec E β π δ φ b (j + 1) p h set pads v s t hv hs'.1 ((Nat.mul_le_mul_left _ (by omega)).trans hb)
      refine (ex_out (ex_picked k 28 rfl (by decide) (let ⟨_, _, e, _⟩ := hv; e ▸ rfl) K)).out.mono fun _ _ _ q => ⟨q.1.1, _, ⟨_, q.1.2, le_rfl⟩, ?_⟩
      have : 2 ^ 14 + φ.sec ≤ (set.length + pads.length + 1) * (safePrices.at π φ).sec :=
        le_trans (by norm_num [_root_.MoulinMajority.Counted.Programs.Prices4.at, _root_.MoulinMajority.Counted.Programs.Price.at, safePrices]; omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have := q.2; have := Nat.mul_le_mul_right (unit π) le
      change _ ≤ (set.length + pads.length + 1) * _ + c
      rw [Nat.sub_mul]; omega
  · exact fun _ _ _ _ _ _ _ h _ => .ret ⟨h, by dsimp only; omega⟩
end MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
