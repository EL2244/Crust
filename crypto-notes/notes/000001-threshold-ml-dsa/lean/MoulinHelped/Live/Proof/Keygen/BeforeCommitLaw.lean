import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Live.Proof.Keygen.BeforeCommitRun
import MoulinHelped.Live.Proof.Void.Count
import MoulinHelped.Proof.AlgShift
open MoulinMajority
open Moulin MoulinHelped.Check MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Find
open scoped ENNReal
variable {G : Setup} (t : Task G) (Tb T : Table G)

def jointKeys (j i : Party G) : PairStreams × PairStreams := if j ∈ G.corrupt ∨ i ∈ G.corrupt then (Tb j i, Tb i j) else (T j i, T i j)
def jointOwn (j : Party G) : PartyState G := ⟨jointKeys Tb T j, fun b i => t.plan.entry t i ⟨jointKeys Tb T i, 0, 0⟩ b j, 0⟩
def jointTotals : Dealt := totals t (jointOwn t Tb T)
variable {t Tb T}
theorem entry_keys {i : Party G} {o o' : PartyState G} (h : o.streams = o'.streams) (b) : t.plan.entry t i o b = t.plan.entry t i o' b := by
  funext j; simp only [Plan.entry, PartyState.curve, h]
theorem points_congr {j : Party G} {o o' : PartyState G} {b} (h : o.streams = o'.streams) (h' : ∀ i ∈ t.dealers, o.received b i = o'.received b i) :
    t.plan.points t j o b = t.plan.points t j o' b := by
  unfold Plan.points Plan.outputs
  split_ifs
  · congr 1
    funext n
    refine sum_congr rfl fun i hi => ?_
    simp only [PartyState.curve, h, h' i (List.mem_toFinset.1 hi)]
  · rfl
theorem joint_shift (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (ht : t.Ok) (hn : t.receivers = ∅) (hk : t.slots = 0) (b : Bool) : ∃ shift : Vals → Table G, ∀ δ T n,
    jointTotals t Tb (T + shift δ) b n = jointTotals t Tb T b n + (cut (t.plan.count t b) δ n).1 := by
  obtain ⟨shift, -, spec⟩ := shifts G t b hG ht
  refine ⟨shift, fun δ T n => ?_⟩
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun i => if i ∈ G.corrupt then some (Tb j i, Tb i j) else none, (jointOwn t Tb T j).received, ∅⟩, 0)⟩
  have keys (T' : Table G) {j} (hj : j ∉ G.corrupt) : (S.holds T' j).streams = jointKeys Tb T' j := by
    funext i
    by_cases hi : i ∈ G.corrupt <;> simp [S, SessionView.holds, jointKeys, hi, hj]
  have sp := (spec S rfl (hρ t ht hk) (fun i hi j hj _ =>
    ⟨if_neg (mem_sdiff.1 hj).2, if_neg (mem_sdiff.1 hi).2⟩) T δ).1
  have ent (i j : Party G) : (jointOwn t Tb (T + shift δ) j).received b i = (jointOwn t Tb T j).received b i := by
    refine congrFun (f := t.plan.entry t i ⟨jointKeys Tb (T + shift δ) i, 0, 0⟩ b) (g := t.plan.entry t i ⟨jointKeys Tb T i, 0, 0⟩ b) ?_ j
    by_cases hi : i ∈ G.corrupt
    · exact entry_keys (by funext x; simp [jointKeys, hi]) b
    · exact (entry_keys (keys _ hi).symm b).trans ((sp i hi).1.trans (entry_keys (keys _ hi) b))
  simp only [jointTotals, totals]
  rw [through_congr (v := fun j => t.plan.points t j (jointOwn t Tb (T + shift δ) j) b)
    (v' := fun j => t.plan.points t j (jointOwn t Tb T j) b + vanishing (t.land b) j • cut (t.plan.count t b) δ) (fun j hj => ?_),
    through_add', z_through hG ht hn b]
  · rfl
  have hj' := core_plain hn hj
  have hc := (mem_sdiff.1 hj'.2).2
  exact (points_congr (o' := S.holds (T + shift δ) j) (keys _ hc).symm fun i _ => ent i j).trans
    (((sp j hc).2 hj'.1).trans (congrArg (· + _) (points_congr (keys _ hc) fun _ _ => rfl)))

def earlyChance (bad : Table G → Prop) : ℝ≥0∞ := avg (unif (Table G)) fun T => if bad T then 1 else 0
theorem chance_shift {F : Type} [Fintype F] [AddGroup F] (D : F → Table G) {bad : Table G → Prop} {R c : ℕ} (hc : 0 < c)
    (le : c * R ≤ Fintype.card F) (h' : ∀ T, ∃ (a : F) (S : Finset F), #S ≤ R ∧ ∀ x, bad (T + D x) → a + x ∈ S) :
    earlyChance bad ≤ .ofReal (1 / c) := by
  have h (T) : #(univ.filter fun x => bad (T + D x)) ≤ R := let ⟨a, S, h1, h2⟩ := h' T; (count_of_imp _ a S h2).trans h1
  unfold earlyChance
  rw [avg_unif_shifts _ D]
  refine avg_mono_supp _ (g := fun _ => .ofReal (1 / c)) (fun T _ => ?_) |>.trans (Shared.Gauss.Tool.Hyb.avg_const _ _).le
  rw [sum_boole, ENNReal.ofReal_div_of_pos (by exact_mod_cast hc), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hc.ne')) (.inl (by simp)), mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left c (h T)).trans le
theorem chance_any {ι : Type} (s : Finset ι) {bad : Table G → Prop} (part : ι → Table G → Prop) (h : ∀ T, bad T → ∃ n ∈ s, part n T)
    {e : ℝ≥0∞} (he : ∀ n ∈ s, earlyChance (part n) ≤ e) : earlyChance bad ≤ #s * e := by
  refine le_trans ?_ ((sum_le_sum he).trans_eq (by rw [sum_const, nsmul_eq_mul]))
  unfold earlyChance
  rw [← avg_finset_sum]
  refine avg_mono_supp _ fun T _ => ?_
  split_ifs with hb
  · obtain ⟨n, hn, hp⟩ := h T hb
    exact le_trans (if_pos hp).ge (single_le_sum (f := fun n => if part n T then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hn)
  · exact zero_le
theorem chance_or {bad x y : Table G → Prop} (h : ∀ T, bad T → x T ∨ y T) : earlyChance bad ≤ earlyChance x + earlyChance y := by
  unfold earlyChance avg
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun T => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  dsimp only
  split_ifs with h1 h2 h3 h3 <;> first | exact absurd (h T h1) (by tauto) | simp

theorem make_count (ρ : ℕ) : 37167 ≤ ((Task.keygen ρ : Task G).plan.count (Task.keygen ρ : Task G) false).1 ∧
    ((Task.keygen ρ : Task G).plan.count (Task.keygen ρ : Task G) true).1 = 13179 := by
  refine ⟨?_, rfl⟩
  show _ ≤ 30984 + 6151 + 32 + 16 * (Task.keygen ρ : Task G).plan.k1 + 16 * (Task.keygen ρ : Task G).plan.k2
  omega
theorem make_k2 (ρ : ℕ) : (Task.keygen ρ : Task G).plan.k2 ≤ 44305 := by
  have : 0 < (Task.keygen ρ : Task G).plan.k1 := pow_pos two_pos _
  show (44305 + (Task.keygen ρ : Task G).plan.k1 - 1) / (Task.keygen ρ : Task G).plan.k1 ≤ _
  generalize (Task.keygen ρ : Task G).plan.k1 = k at this
  exact Nat.div_le_of_le_mul (by omega)
theorem pow_five {x y a M c : ℕ} (h : x * a ≤ y * M) (n : c * y ^ 5 ≤ x ^ 5) (hx : 0 < x) : c * (M * a ^ 5) ≤ M ^ 6 := by
  have h := Nat.pow_le_pow_left h 5
  rw [mul_pow, mul_pow] at h
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hx 5)
  calc x ^ 5 * (c * (M * a ^ 5)) = c * M * (x ^ 5 * a ^ 5) := by ring
    _ ≤ c * M * (y ^ 5 * M ^ 5) := Nat.mul_le_mul_left _ h
    _ = c * y ^ 5 * M ^ 6 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ n
theorem five_number : 970000 * (Moulin.P ^ 44 * #overs ^ 5) ≤ Fintype.card (Fin 6 → Fin 44 → Fp) := by
  have c : Fintype.card (Fin 6 → Fin 44 → Fp) = (Moulin.P ^ 44) ^ 6 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [c]
  exact pow_five overs_card (by norm_num) (by norm_num)
theorem pi_card {α : Type} (U V : Finset α) (c₀ : Fin 6) : #(Fintype.piFinset fun c : Fin 6 => if c = c₀ then U else V) = #U * #V ^ 5 := by
  rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ c₀), if_pos rfl, prod_congr rfl fun c hc => by rw [if_neg (ne_of_mem_erase hc)],
    prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
theorem all_at (n : ℕ) : ∃ U : Finset (Fin n → Fp), #U = Moulin.P ^ n ∧ ∀ y, y ∈ U :=
  ⟨univ, by simp only [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin], mem_univ⟩
theorem coin_number : 2 ^ 27 * 44305 ≤ Fintype.card (Fin 8 → Fp) := by
  have c : Fintype.card (Fin 8 → Fp) = Moulin.P ^ 8 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [c]; norm_num
theorem zero_number : 2 ^ 43 * 1 ≤ Fintype.card Fp := by
  have c : Fintype.card Fp = Moulin.P := by simp only [ZMod.card]
  rw [c]; norm_num
variable {ρ : ℕ} (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (ht : (Task.keygen ρ : Task G).Ok)
include hG hρ ht
theorem zero_chance (b : Bool) {n : ℕ} (hn : n < ((Task.keygen ρ : Task G).plan.count (Task.keygen ρ : Task G) b).1) :
    earlyChance (fun T => jointTotals (.keygen ρ) Tb T b n = 0) ≤ .ofReal (1 / (2 ^ 43 : ℕ)) := by
  obtain ⟨shift, spec⟩ := joint_shift (Tb := Tb) hG hρ ht rfl rfl b
  refine chance_shift (R := 1) (fun x : Fp => shift (Pi.single n (x, 0))) (by positivity) zero_number fun T =>
    ⟨jointTotals (.keygen ρ) Tb T b n, {0}, (card_singleton _).le, fun x hx => mem_singleton.2 ?_⟩
  rw [← hx, spec, cut, if_pos hn, Pi.single_eq_same]
theorem coin_chance : earlyChance (fun T => ∃ e ∈ Icc 1 (Task.keygen ρ : Task G).plan.k2,
    ofCoords (fun c : Fin 8 => jointTotals (.keygen ρ) Tb T false (30984 + 6151 + 16 + c)) = (e : Kp)) ≤ .ofReal (1 / (2 ^ 27 : ℕ)) := by
  obtain ⟨shift, spec⟩ := joint_shift (Tb := Tb) hG hρ ht rfl rfl false
  refine chance_shift (R := 44305) (fun x : Fin 8 → Fp => shift fun n => (if h : n - 37151 < 8 then x ⟨_, h⟩ else 0, 0)) (by positivity)
    coin_number fun T => ⟨fun c : Fin 8 => jointTotals (.keygen ρ) Tb T false (30984 + 6151 + 16 + c),
      (Icc 1 (Task.keygen ρ : Task G).plan.k2).image fun e : ℕ => Check.coords (e : Kp), card_image_le.trans (by simpa using make_k2 ρ),
      fun x ⟨e, he, h⟩ => mem_image.2 ⟨e, he, funext fun c => ?_⟩⟩
  have hc := congrArg (fun z => Check.coords z c) h
  have lt : 30984 + 6151 + 16 + c.val < ((Task.keygen ρ : Task G).plan.count (Task.keygen ρ : Task G) false).1 := by
    have := (make_count (G := G) ρ).1; omega
  simp only [show ∀ a, Check.coords (ofCoords a) = a from Check.coords.apply_symm_apply, spec, cut, if_pos lt] at hc
  rw [← hc, dif_pos (by omega)]
  exact congrArg (_ + x ·) (Fin.ext (by simp only; omega))
theorem gates_chance (c₀ : Fin 6) : earlyChance (fun T => ∀ c : Fin 6, c ≠ c₀ →
    Over44 fun l => jointTotals (.keygen ρ) Tb T false (30720 + 44 * c + l)) ≤ .ofReal (1 / (970000 : ℕ)) := by
  obtain ⟨shift, spec⟩ := joint_shift (Tb := Tb) hG hρ ht rfl rfl false
  obtain ⟨U, hU, all⟩ := all_at 44
  refine chance_shift (fun x : Fin 6 → Fin 44 → Fp => shift fun n =>
    (x (.ofNat 6 ((n - 30720) / 44)) (.ofNat 44 ((n - 30720) % 44)), 0)) (by positivity) five_number fun T =>
    ⟨fun (c : Fin 6) (l : Fin 44) => jointTotals (.keygen ρ) Tb T false (30720 + 44 * c + l), _, (hU ▸ pi_card U overs c₀).le,
      fun x hx => Fintype.mem_piFinset.2 fun c => ?_⟩
  split_ifs with e
  · exact all _
  have e' (l : ℕ) (hl : l < 44) : jointTotals (.keygen ρ) Tb (T + shift fun n =>
      (x (.ofNat 6 ((n - 30720) / 44)) (.ofNat 44 ((n - 30720) % 44)), 0)) false (30720 + 44 * c + l) =
      jointTotals (.keygen ρ) Tb T false (30720 + 44 * c + l) + x c ⟨l, hl⟩ := by
    have lt : 30720 + 44 * c.val + l < ((Task.keygen ρ : Task G).plan.count (Task.keygen ρ : Task G) false).1 := by
      have := (make_count (G := G) ρ).1; omega
    rw [spec, cut, if_pos lt]
    refine congrArg (_ + ·) (congrArg₂ x (Fin.ext ?_) (Fin.ext ?_)) <;> simp only [Fin.val_ofNat] <;> omega
  obtain ⟨h0, hP⟩ := hx c e
  refine mem_overs.2 ⟨fun l hl => ?_, hP.trans_eq (sum_congr rfl fun l hl => ?_)⟩
  · simpa only [dif_pos hl, Pi.add_apply, ← e' l hl] using h0 l hl
  · simp only [dif_pos (mem_range.1 hl), Pi.add_apply, ← e' l (mem_range.1 hl)]
omit hG hρ ht in
theorem few_cases {d : ℕ → Fp} (h : FewGates d) : ∃ c₀ : Fin 6, ∀ c : Fin 6, c ≠ c₀ → Moulin.P ≤ keyGate d c := by
  by_contra n
  push Not at n
  obtain ⟨a, -, ha⟩ := n 0
  obtain ⟨b, hb, hb'⟩ := n a
  have m (c : Fin 6) (hc : keyGate d c < Moulin.P) : c.val ∈ (List.range 6).filter fun c => keyGate d c < Moulin.P :=
    List.mem_filter.2 ⟨List.mem_range.2 c.2, decide_eq_true hc⟩
  have := (card_le_card (s := {a.val, b.val}) fun x hx => List.mem_toFinset.2 (by
    rcases mem_insert.1 hx with rfl | hx
    exacts [m a ha, mem_singleton.1 hx ▸ m b hb'])).trans (List.toFinset_card_le _)
  rw [card_pair fun e => hb (Fin.ext e).symm] at this
  exact absurd h (not_lt.2 this)
theorem marked_chance : earlyChance (fun T => Marked (.keygen ρ : Task G) (jointTotals (.keygen ρ) Tb T)) ≤ .ofReal (1 / 2 ^ 17) := by
  have a := chance_any (range 30984) (bad := fun T => ∃ n < 30984, jointTotals (.keygen ρ) Tb T false n = 0) _
    (fun T ⟨n, hn, e⟩ => ⟨n, mem_range.2 hn, e⟩) fun n hn => zero_chance (Tb := Tb) hG hρ ht false (by
      have := mem_range.1 hn; have := (make_count (G := G) ρ).1; omega)
  have b := chance_any (range 5632) (bad := fun T => ∃ i < 5632, jointTotals (.keygen ρ) Tb T true (33 + i) = 0) _
    (fun T ⟨n, hn, e⟩ => ⟨n, mem_range.2 hn, e⟩) fun n hn => zero_chance (Tb := Tb) hG hρ ht true (by
      have := mem_range.1 hn; have := (make_count (G := G) ρ).2; omega)
  have c := chance_any univ (bad := fun T => ∃ c₀ : Fin 6, ∀ c : Fin 6, c ≠ c₀ → Over44 fun l => jointTotals (.keygen ρ) Tb T false (30720 + 44 * c + l))
    _ (fun T ⟨n, e⟩ => ⟨n, mem_univ _, e⟩) fun n _ => gates_chance (Tb := Tb) hG hρ ht n
  refine ((chance_or fun T h => ?_).trans (add_le_add a ((chance_or fun _ => id).trans (add_le_add (coin_chance (Tb := Tb) hG hρ ht)
    ((chance_or fun _ => id).trans (add_le_add b c)))))).trans ?_
  · by_cases z : ∃ n < 30984, jointTotals (.keygen ρ) Tb T false n = 0
    · exact .inl z
    rcases h with (h | h) | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · obtain ⟨c₀, hc⟩ := few_cases h
      exact .inr (.inr (.inr ⟨c₀, fun c e => ⟨fun l hl h0 => z ⟨_, by omega, h0⟩, hc c e⟩⟩))
  · simp only [card_range, card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast 5632, ← ENNReal.ofReal_natCast 6, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
end MoulinHelped.Live
