import Aggregate.Flat.Proof.Link
import Aggregate.Flat.Proof.LiveSlot
import Aggregate.Flat.Proof.Ring
import Aggregate.Flat.Witness.DigestRing
import Aggregate.Inner.Proof.BoolHalf.CircWit
import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Proof.Lazy
import Aggregate.Proof.Moduli
import Aggregate.Statement.QuantumKeys
import Quantum.Extract.Proof.CellsBase
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Flat.DigestRing Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.Inner.FrontProof Aggregate.Iop.Inner.Trees Compressed

/-! # Control: an honest table passes the rounds before the opening -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof Aggregate.Flat.Boolean
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K E2 E4 lam)

/-- A witness with zero words in the unused slots, and after each message representative. -/
def Pub.Honest (P : Pub) (T : ℕ → K) : Prop :=
  P.Holds T ∧ (∀ j, P.s ≤ j → ∀ i, slotOf P.n T j i = 0) ∧ ∀ j < P.s, ∀ i < 8, slotOf P.n T j (8184 + i) = 0

/-- **An honest table passes.** Some prover passes each round with a chance above 2^-22 and ends on a true claim. Honest
tables exist at each size and count of signers. -/
def FrontLive : Prop :=
  (∀ (P : Pub) (T : ℕ → K), P.Ok → P.Honest T → ¬ Doomed lucky
    (fun o => ∑ y ∈ range (2 ^ (P.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1) P.front) ∧
  ∀ P₀ : Pub, P₀.Ok → ∃ (P : Pub) (T : ℕ → K), P.n = P₀.n ∧ P.r = P₀.r ∧ P.s = P₀.s ∧ P.Ok ∧ P.Honest T

namespace Live
private abbrev Passes {S : Type} (R : S → Prop) (q : Prot S) : Prop := ¬ Doomed lucky R q
private abbrev Half {S : Type} (R : S → Prop) (q : Prot S) : Prop := ¬ Doomed (ENNReal.ofReal (63 / 64 : ℚ)) R q

theorem readF_surj (f : F) : ∃ w, readF w = f := by
  have lt (t : ℕ) : coord f t < 2 ^ 23 := (ZMod.val_lt _).trans (by norm_num)
  refine ⟨fun i => ⟨coord f (2 * i) + 2 ^ 32 * coord f (2 * i + 1), by
    have := lt (2 * i); have := lt (2 * i + 1); omega⟩, Eq.trans ?_ (ofCoords_coord f)⟩
  unfold readF ofCoords
  refine sum_congr rfl fun t ht => ?_
  have ht := mem_range.1 ht
  have a := lt (2 * (t / 2))
  have b := lt (2 * (t / 2) + 1)
  simp only [point, dif_pos (show t / 2 < 3 by omega)]
  congr 2
  obtain h | h : t % 2 = 0 ∨ t % 2 = 1 := by omega
  · rw [h, show coord f t = coord f (2 * (t / 2)) from congrArg _ (by omega)]; omega
  · rw [h, show coord f t = coord f (2 * (t / 2) + 1) from congrArg _ (by omega)]; omega

/-! ## The ring rounds -/

theorem rounds_pass {step Tr} (h : Keeps (R := F) step Tr) :
    ∀ k p, Passes (fun o => o.1 = Tr 0 o.2) (ringRounds step (List.range k).reverse (Tr k p, p))
  | 0, _ => fun h => h rfl
  | k + 1, p => by
    rw [List.range_succ, List.reverse_append]
    obtain ⟨m₁, m₂, e⟩ := h k p
    obtain ⟨w₁, rfl⟩ := readF_surj m₁
    obtain ⟨w₂, rfl⟩ := readF_surj m₂
    refine nd_send (w₁, w₂) (nd_any (by norm_num) (by norm_num [Iop.pass, eighths]) fun x => ?_)
    have := rounds_pass h k (Function.update p k (drawF x))
    rw [← e] at this
    exact this

variable {P : Pub}
theorem weights : ∑ b ∈ range 64, ∑ l ∈ range 64, ((part (l % 4 + 4 * b)).elim 0 Prod.snd) ≤ 2 ^ 31 := by decide +kernel
theorem sums_lt (h : P.Ok) (o : Rows) (z : ℕ → ℕ → W) (y t : ℕ) : Link.sums P o z y t < 2 ^ 64 := by
  have h8 : 2 ^ P.high ≤ 2 ^ 8 := Nat.pow_le_pow_right two_pos (Link.sizes h).2.2.2
  have one : ∀ b, ∀ jh < 2 ^ P.high, ∀ l < 64, P.power o (64 * (jh + 2 ^ P.high * b) + l) t ≤
      (part (l % 4 + 4 * b)).elim 0 Prod.snd * 2 ^ 23 := fun b jh hj l hl => by
    have x2 : (64 * (jh + 2 ^ P.high * b) + l) / 2 ^ P.wide = b := by
      rw [show 64 * (jh + 2 ^ P.high * b) + l = 64 * jh + l + 2 ^ P.wide * b by
        rw [Pub.wide, pow_add, mul_right_comm]; omega, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (by rw [Pub.wide, pow_add]; omega), zero_add]
    unfold Pub.power
    simp only [x2, show (64 * (jh + 2 ^ P.high * b) + l) % 4 = l % 4 by omega]
    split_ifs
    · cases part (l % 4 + 4 * b) with
      | none => exact Nat.zero_le _
      | some p => exact Nat.mul_le_mul_left _ ((ZMod.val_lt _).le.trans (by norm_num))
    · exact Nat.zero_le _
  rw [Link.sums, show 2 ^ P.wide = 2 ^ P.high * 64 by rw [Pub.wide, pow_add]; rfl, sum_split]
  calc _ ≤ ∑ b ∈ range 64, ∑ _jh ∈ range (2 ^ P.high), ∑ l ∈ range 64, (part (l % 4 + 4 * b)).elim 0 Prod.snd * 2 ^ 23 :=
        sum_le_sum fun b _ => sum_le_sum fun jh hj => sum_le_sum fun l hl => by
          split_ifs
          exacts [one b jh (mem_range.1 hj) l (mem_range.1 hl), Nat.zero_le _]
    _ = 2 ^ P.high * ((∑ b ∈ range 64, ∑ l ∈ range 64, (part (l % 4 + 4 * b)).elim 0 Prod.snd) * 2 ^ 23) := by
        simp only [sum_const, card_range, smul_eq_mul, sum_mul, mul_sum]
    _ ≤ 2 ^ 8 * (2 ^ 31 * 2 ^ 23) := Nat.mul_le_mul h8 (Nat.mul_le_mul_right _ weights)
    _ < 2 ^ 64 := by norm_num

open Aggregate.Flat.DigestRing in
theorem ring_passes (h : P.Ok) {z : ℕ → ℕ → W} (h0 : ∀ j i, rows six P.bare z j i = 0) :
    Passes (fun o => P.Summed o z) P.ring := by
  have hr : 4 ≤ P.r ∧ P.r ≤ P.n + 4 := by have := Link.sizes h; omega
  refine nd_any (by norm_num) (by norm_num [Iop.pass, eighths]) fun tf =>
    nd_any (by norm_num) (by norm_num [Iop.pass, eighths]) fun ρ => ?_
  set t := point (drawF ∘ tf)
  set r := point (drawF ∘ ρ)
  have hG : FrontProof.Deg 2 fun xs => cube (last six P.bare z r xs) 8 0 := FrontProof.Deg.sum _ fun u _ => deg_last_xs six P.bare z r _
  have h1 := rounds_pass (keeps_slots hG t) P.n 0
  have start : cube (fun p => both P.n t p * cube (last six P.bare z r p) 8 0) P.n 0 = 0 := sum_eq_zero fun j hj => by
    beta_reduce
    rw [show cube _ 8 0 = _ from last_bool six P.bare z r h.2.2 (mem_range.1 hj)]
    simp [h0]
  beta_reduce at h1
  rw [start] at h1
  refine nd_bind (fun a ha => ?_) h1
  rw [cube_zero, both, prod_range_zero, one_mul] at ha
  rw [ha]
  refine nd_bind (fun b hb => ?_) (rounds_pass (keeps_plain (deg_last_xu six P.bare z r a.2)) 8 0)
  let o : Rows := ⟨0, P.weight r a.2 b.2, a.2, b.2⟩
  let v : Fin (2 ^ P.r) → Fin 6 → Word := fun y t => ⟨Link.sums P o z y t, sums_lt h o z y t⟩
  have hs : P.Summed ⟨fun y t => (point (point v y) t).val, P.weight r a.2 b.2, a.2, b.2⟩ z := fun y hy t ht => by
    simp only [point, dif_pos hy, dif_pos ht, v]
    rfl
  refine nd_send v (nd_check ?_ fun hn => hn hs)
  have := P.summed hr.1 hr.2 hs
  dsimp only at this
  rw [this, hb, cube_zero]
  show _ = ∑ m ∈ range 12, P.weight r a.2 b.2 m * segExt P.bare z m a.2 b.2 -
    524091 * (∑ j ∈ range P.s, eqR P.n a.2 j) * ∑ m ∈ range 5, P.weight r a.2 b.2 m +
    (∑ j ∈ range P.s, eqR P.n a.2 j) * ∑ k ∈ range 6, P.weight r a.2 b.2 (6 + k) + _ - _
  ring

/-! ## The link -/

open Aggregate.Flat.Link Aggregate.Iop.Inner.Link in
theorem layers_pass {nr : ℕ} {T : ℕ → ℕ → E4} (h3 : 3 ≤ nr) : ∀ (as : List ℕ) (np : ℕ) (st : E4 × E2 × (ℕ → E2)),
    st.1 = ext2 nr np (as.foldr Trees.up T) (emb st.2.2) →
    Half (fun o => o.1 = ext2 nr (np + as.sum) T (emb o.2.2)) (layersDown nr as np st)
  | [], _, _, h => fun hn => hn h
  | a :: as, np, st, h => by
    rw [List.sum_cons, ← add_assoc]
    refine nd_bind (fun c hc => ?_) (over_live' (eq_live _) (mdeg_lam (layerQ_mdeg nr np a (as.foldr Trees.up T)) st.2.1) half0
      half1 (layerCoords_nodup h3 np) (Fields.lam st.2.1 st.1, st.2.2) (by rw [wSum_lam wtEq_emb, wSum_layer h3, h]; rfl))
    refine nd_send (fun j => ext2 nr np (child a (as.foldr Trees.up T) j) (emb c.2)) (nd_all half0 half1 fun y => nd_check ?_
      (layers_pass h3 as (np + a) _ ?_))
    · rw [hc, layerQ, ← Fin.prod_univ_eq_prod_range (fun j => ext2 nr np (child a (as.foldr Trees.up T) j) (emb c.2))]
    · rw [emb_shiftIn, ext2_shiftIn, ← join_eq]
      exact join_congr (fun j hj => by rw [point, dif_pos hj]) _

open Aggregate.Flat.Link Aggregate.Iop.Inner.Link in
theorem bottomWith_passes {nr w : ℕ} (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E4)
    {tail : (Fin 4 → E4) → (ℕ → E2) → Prot OnBits → Prot OnBits} (ht : ∀ q k, Half (Bits nr w data) k →
      Half (Bits nr w data) (tail (fun b => ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) (emb q) x * H (4 * x + b)) q k))
    (st : E4 × E2 × (ℕ → E2)) (h : st.1 = ext2 nr (w + 4) (nibbles data H) (emb st.2.2)) :
    Half (Bits nr w data) (bottomWith nr w tail st) := by
  have hG : ∀ a : E2, (63 / 64 : ℚ) < Compressed.chance {y : E2 | y ≠ a} := fun a => by
    rw [show {y : E2 | y ≠ a} = ({a} : Set E2)ᶜ from rfl, chance_compl]
    unfold Compressed.chance
    rw [Set.ncard_singleton, fintypeCard_E2]
    norm_num
  unfold bottomWith
  refine nd_bind (fun o ho => ?_) (over_live plain_live
    (mdeg_lam (stepQ_mdeg nr w data H (emb st.2.2) fun t => emb st.2.2 (nr + t)) st.2.1) half0
    (fun k => {y | y ≠ 1 + st.2.2 (nr + rtBack w k)}) (fun k => hG _) List.nodup_range
    (Fields.lam st.2.1 (st.1 + 1), fun _ => 0) (by rw [wSum_lam wtOne_emb, wSum_step, h]))
  simp only [rt_cat]
  set mv := dataPart nr w data st.2.2 o.2 (fun t => o.2 (rtAt w t)) + ∏ b ∈ range 4, (1 + o.2 b) with hmv
  set tab := tablePart w H (fun t => emb st.2.2 (nr + t)) (emb o.2) fun t => emb o.2 (rtAt w t) with htab
  have first := over_live' diff_live (layerA_mdeg data o.2 h3 h2) half0 half1 List.nodup_range
    (mv + ∏ b ∈ range 4, (1 + o.2 b), startPt nr w st.2.2 o.2) (by
      rw [wSum_layerA data o.2 h3 h2, xt_start h3 h2, hmv]
      linear_combination (∏ b ∈ range 4, (1 + o.2 b)) * two_zero (E := E2))
  rw [List.range_eq_range', List.range'_succ] at first
  obtain ⟨m₀, h₀⟩ := not_forall.1 first
  refine nd_send ((tab, mv), m₀) (nd_check ?_ (nd_bind (p := draw E2 fun y => overCoords eqRoundDiff
    (List.range' 1 (nr + w + 3)) (_, _)) (fun a ha => ?_) h₀))
  · rw [ho.1, hmv, map_add, emb_dataPart, map_prod, mul_comm]
    simp only [map_add, map_one]
    rfl
  refine nd_bind (fun e he => ?_) (end2_live half0 half1 ha)
  refine nd_bind (fun s hs => ?_) (over_live' diff_live (layerB_mdeg data o.2 h3 h2 e.2) half0 half1
    List.nodup_range (e.1, a.2) (by rwa [wSum_layerB data o.2 h3 h2]))
  have hp : ∀ k < w + 4, 1 + drop nr st.2.2 k + o.2 (rtAt w k) ≠ 0 := fun k hk e => by
    have h := ho.2.1 (rtAt w k) (List.mem_range.2 (by unfold rtAt; split_ifs <;> omega))
    rw [show rtBack w (rtAt w k) = k by unfold rtAt rtBack; split_ifs <;> omega] at h
    exact h (by rw [drop] at e; linear_combination e - (1 + st.2.2 (nr + k)) * two_zero (E := E2))
  have hp' : ∀ k < w + 4, 1 + emb st.2.2 (nr + k) + emb o.2 (rtAt w k) ≠ 0 := fun k hk e => hp k hk
    ((algebraMap E2 E4).injective (by rw [map_add, map_add, map_one, map_zero]; exact e))
  refine nd_send (fun b : Fin 4 => Trees.xt nr w (bitTab data b) s.2) (nd_check ?_ (nd_all half0 half1 fun ν => nd_check hp ?_))
  · simp only [layerB, xt_fac h3 h2] at hs
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, hs]
    linear_combination (-(1 + o.2 0 + o.2 0 * Trees.xt nr w (bitTab data 0) s.2) *
      (1 + o.2 1 + o.2 1 * Trees.xt nr w (bitTab data 1) s.2)) * two_zero (E := E2)
  refine nd_bind (fun u hu => ?_) (over_live' (eq_live 4) (mdeg_lam (leafQ_mdeg w H (emb o.2)) ν.2) half0 half1
    List.nodup_range _ (by
      rw [wSum_lam wtEq_emb, show emb (fun k => drop nr st.2.2 k * o.2 (rtAt w k) / (1 + drop nr st.2.2 k + o.2 (rtAt w k))) =
        fun k => emb st.2.2 (nr + k) * emb o.2 (rtAt w k) / (1 + emb st.2.2 (nr + k) + emb o.2 (rtAt w k)) from
        funext fun k => by simp only [emb, map_div₀, map_mul, map_add, map_one, drop], wSum_leaf H _ hp']
      simp only [map_prod, map_add, map_one]
      rfl))
  refine nd_send (fun b => ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) (emb u.2) x * H (4 * x + b)) (nd_check ?_
    (ht _ _ fun hn => hn ((bitHolds_iff h3 h2 data s.2 0 0 0 ν.1 _ 0).2 rfl)))
  rw [hu, leafQ, ← Fin.prod_univ_eq_prod_range
    (fun b => 1 + emb o.2 b * ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) (emb u.2) x * H (4 * x + b))]
  rfl
open Aggregate.Flat.Link Aggregate.Iop.Inner.Link in
theorem bottom_passes {nr w : ℕ} (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E4)
    (st : E4 × E2 × (ℕ → E2)) (h : st.1 = ext2 nr (w + 4) (nibbles data H) (emb st.2.2)) :
    Half (Bits nr w data) (bottom nr w H st) :=
  bottomWith_passes h3 h2 data H (fun q k hk => nd_all half0 half1 fun y => nd_check (by
    rw [join_leaves]
    exact join_congr (fun j hj => by rw [point, dif_pos (show j < 4 from hj)]) _) hk) st h

theorem onBlock_of_bits (h : P.Ok) {z : ℕ → ℕ → W} {b : (ℕ → E2) × (ℕ → E2) × (ℕ → E2) × E2}
    (hb : Link.Bits P.r P.wide (P.data z) b) : OnBlock P.n ⟨cat (P.r - 4) (drop 4 b.1) b.2.1,
      fun bit i => eqv 10 (cat 4 b.1 (drop P.high b.2.1)) i * eqv 6 b.2.2.1 bit, b.2.2.2⟩ z := by
  let v := ∑ j ∈ range (2 ^ P.n), ∑ i ∈ range 1024, ∑ c ∈ range 64, eqv P.n (cat (P.r - 4) (drop 4 b.1) b.2.1) j *
    (eqv 10 (cat 4 b.1 (drop P.high b.2.1)) i * eqv 6 b.2.2.1 c) * (if (z j (7168 + i)).getLsbD c then 1 else 0)
  have := Link.bits_of_onBlock h (z := z) (b := (b.1, b.2.1, b.2.2.1, v)) (Eq.refl v)
  exact Eq.trans (Eq.symm this) hb

open Aggregate.Flat.Link Aggregate.Iop.Inner.Link in
theorem link_passes (h : P.Ok) {o : Rows} {z : ℕ → ℕ → W} (ho : P.Summed o z) :
    Passes (fun l => OnBlock P.n l z) (P.link o) := by
  obtain ⟨h4, -⟩ := Flat.Link.sizes h
  refine nd_any (by norm_num) (by norm_num [Iop.pass, eighths]) fun d =>
    nd_grind (by norm_num) (by norm_num [Iop.pass, eighths]) ?_
  have := layers_pass (nr := P.r) (T := nibbles (P.data z) fun l => ∏ t : Fin 6, d.1 t ^ P.power o l t) (by omega)
    (layers (P.wide + 4)) 0 (join P.r (fun y => ∏ t : Fin 6, d.1 t ^ o.V y t) (point d.2.1), d.2.2, point d.2.1) ?_
  · rw [layers_sum, zero_add] at this
    refine nd_bind (fun c hc => ?_) this
    have hb := bottom_passes (by omega) (by unfold Pub.wide; omega) (P.data z) _ c hc
    refine nd_bind (R := Bits P.r P.wide (P.data z)) (fun b hb hn => ?_) hb
    exact doomed_ret.1 hn (onBlock_of_bits h hb)
  · refine (join_eq _ _ _).trans (sum_congr rfl fun i hi => ?_)
    rw [pow_zero, sum_range_one, show ∀ p : ℕ → E4, eqv 0 p 0 = 1 from fun _ => prod_range_zero _, mul_one]
    exact congrArg _ ((prod_congr rfl fun (t : Fin 6) _ => congrArg (d.1 t ^ ·) (ho i (mem_range.1 hi) t t.2)).trans (root_eq o z d.1 i).symm)

/-! ## All rounds -/

theorem front_passes (h : P.Ok) {T : ℕ → K} (hT : P.Honest T) :
    Passes (fun o => ∑ y ∈ range (2 ^ (P.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1) P.front := by
  refine nd_bind (fun o ho => nd_bind (fun l hl => booleanLive P l T h hl (fun j _ => ?_) fun cs cw => ?_)
    (link_passes h ho)) (ring_passes h fun j i => (lt_or_ge j P.s).elim
      (fun hj => rows_zero (S := P.bare) hj (hT.1 j hj).2.2 i)
      fun hj => spare_rows (S := P.bare) hj (fun k _ => hT.2.1 j hj k) i)
  · by_cases hj : j < P.s
    · rw [inSlot_eq P hj]; exact (hT.1 j hj).1
    · rw [show slotOf P.n T j = fun _ => 0 from funext (hT.2.1 j (not_lt.1 hj)),
        show P.bool8.inSlot j = Each.remap circuit (fun _ _ => 0) fun _ => 0 by simp [Bool8.inSlot, Pub.bool8, hj]]
      exact zero_slot _
  · refine (onMu_iff P h.2.2 _ cs cw).2 (sum_eq_zero fun i hi => mul_eq_zero_of_right _ (sum_eq_zero fun j _ =>
      mul_eq_zero_of_right _ ?_))
    have hi : i < 16 := mem_range.1 hi
    unfold gap
    by_cases hj : j < P.s
    · rw [if_pos hj]
      by_cases h8 : i < 8
      · rw [(hT.1 j hj).2.1 ⟨i, h8⟩, point, dif_pos h8, CharTwo.add_self_eq_zero]
      · rw [show 8176 + i = 8184 + (i - 8) by omega, hT.2.2 j hj _ (by omega), point, dif_neg h8]
        exact CharTwo.add_self_eq_zero _
    · rw [if_neg hj, hT.2.1 j (not_lt.1 hj)]
      simp [Fields.word]

/-- The table that holds the slots `z`. -/
def tableOf (n : ℕ) (z : ℕ → ℕ → W) (y : ℕ) : K :=
  Fields.word (z (y % 2 ^ (n - 6) + 2 ^ (n - 6) * (y / 2 ^ (n + 7))) (y / 2 ^ (n - 6) % 2 ^ 13)).toNat
theorem slot_tableOf {n : ℕ} (hn : 6 ≤ n) (z : ℕ → ℕ → W) (j i : ℕ) :
    slotOf n (tableOf n z) j i = if i < 2 ^ 13 then z j i else 0 := by
  unfold slotOf
  by_cases hi : i < 2 ^ 13
  · have p : 0 < 2 ^ (n - 6) := by positivity
    have lt := Nat.mod_lt j p
    have e : 2 ^ (n + 7) = 2 ^ (n - 6) * 2 ^ 13 := by rw [← pow_add]; congr 1; omega
    have a : (j % 2 ^ (n - 6) + 2 ^ (n - 6) * i + 2 ^ (n + 7) * (j / 2 ^ (n - 6))) / 2 ^ (n - 6) =
        i + 2 ^ 13 * (j / 2 ^ (n - 6)) := by
      rw [e, mul_assoc, add_assoc, ← mul_add, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt lt, zero_add]
    have b : (j % 2 ^ (n - 6) + 2 ^ (n - 6) * i + 2 ^ (n + 7) * (j / 2 ^ (n - 6))) % 2 ^ (n - 6) = j % 2 ^ (n - 6) := by
      rw [e, mul_assoc, add_assoc, ← mul_add, Nat.add_mul_mod_self_left, Nat.mod_mod]
    rw [if_pos hi, if_pos hi, tableOf, b, e, ← Nat.div_div_eq_div_mul, ← e, a, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hi, zero_add, Nat.mod_add_div, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    exact ofNat_wordNat _
  · rw [if_neg hi, if_neg hi]
/-- The table that holds the slot `slot` for each of `s` signers. -/
def table (n s : ℕ) : ℕ → K := tableOf n fun j => if j < s then slot else 0
theorem slot_table {n : ℕ} (hn : 6 ≤ n) (s j i : ℕ) :
    slotOf n (table n s) j i = if j < s ∧ i < 2 ^ 13 then slot i else 0 := by
  rw [table, slot_tableOf hn]
  by_cases hj : j < s <;> simp [hj]
theorem slot_high : ∀ i, 2 ^ 13 ≤ i → slot i = 0 := fun i hi => by
  rw [slot, if_neg (by omega), if_neg (by omega), if_neg (by omega), Decode.Spare.z, ofLanes32,
    List.getD_eq_default _ _ ((show _ = 32 by decide +kernel).le.trans (by omega))]
  simp

end Live

open Aggregate.Flat.Live in
theorem frontLive : FrontLive := by
  refine ⟨fun P T h hT => front_passes h hT, fun ⟨n, r, s, _, _, _⟩ ok => ?_⟩
  have hn : 6 ≤ n := by
    have := ok.1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    omega
  have e : ∀ j < s, slotOf n (table n s) j = Live.slot := fun j hj => funext fun i => by
    rw [slot_table hn]
    split_ifs with h
    exacts [rfl, (slot_high i (not_lt.1 fun c => h ⟨hj, c⟩)).symm]
  refine ⟨⟨n, r, s, 0, 0, fun _ i => (Live.slot (8176 + i)).toFin⟩, table n s, rfl, rfl, rfl, ok, fun j hj => ?_,
    fun j hj i => (slot_table hn s j i).trans (if_neg fun h => hj.not_gt h.1), fun j hj i hi => ?_⟩
  · dsimp only
    rw [e j hj]
    refine ⟨slot_ok, fun _ => rfl, fun k i => ?_⟩
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, sub_zero, mul_zero, Flat.transform_form]
    refine (sum_eq_zero fun u hu => mul_eq_zero_of_left ?_ _).symm
    beta_reduce
    rw [slot_y k k.2 u (mem_range.1 hu)]
    rfl
  · dsimp only
    rw [e j hj]
    exact slot_pad i hi

end Aggregate.Flat
