-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.RedrawDelta`.
import MoulinHelped.Adaptive.Static.Proof.Packed.FlowHands
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawVeil
import MoulinHelped.Adaptive.Static.Proof.Redraw.Slide
open Common MoulinMajority MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}
namespace Packed.Redraw
variable {t : Task G} {γ : ℕ → Broadcast G}
def masking (t : Task G) (y : Course) (V U : Dealt) : Dealt := if h : ∃ V', Takes t V U V' ∧ Shows t y V V' then h.choose else V
theorem rest_le_top : rest t true ≤ top t true := by simp only [top, if_true]; omega
theorem AheadV.trans {V V' V'' : Dealt} (h : AheadV t V V') (h' : AheadV t V' V'') : AheadV t V V'' :=
  ⟨fun e he => (h'.1 e he).trans (h.1 e he), fun n hn => (h'.2 n hn).trans (h.2 n hn)⟩
theorem ahead_of_takes {V U V' : Dealt} (h : Takes t V U V') : AheadV t U V' :=
  have := top_true (t := t); have := top_false (t := t); have := stop_eq (t := t)
  ⟨fun e he => h.1 e (by omega), fun n hn => h.2.2 n (by omega)⟩
variable (hS : Sized t)
include hS
theorem cx_parts (n : ℕ) : n % 256 / polysPerUnit t < t.slots ∧ (polysPerUnit t * (n / 256) + n % 256 % polysPerUnit t) / (11 * polysPerUnit t) = n / 2816 := by
  have hc := c_pos hS
  refine ⟨(Nat.div_lt_iff_lt_mul hc).2 (by have := hS.units.1; rw [mul_comm]; omega), ?_⟩
  have e : n / 256 = 11 * (n / 2816) + n % 2816 / 256 := by omega
  have a : polysPerUnit t * (n % 2816 / 256 + 1) ≤ polysPerUnit t * 11 := Nat.mul_le_mul_left _ (by omega)
  have := Nat.mod_lt (n % 256) hc
  rw [e, show polysPerUnit t * (11 * (n / 2816) + n % 2816 / 256) + n % 256 % polysPerUnit t =
    11 * polysPerUnit t * (n / 2816) + (polysPerUnit t * (n % 2816 / 256) + n % 256 % polysPerUnit t) by ring]
  exact (div_mod_of (by rw [mul_add] at a; omega)).1
theorem cx_lt {n : ℕ} (h : n < 2816 * t.candidates) : polysPerUnit t * (n / 256) + n % 256 % polysPerUnit t < 11 * polysPerUnit t * t.candidates ∧ cxAt t n < rest t true := by
  have p := cx_parts hS n
  have x : polysPerUnit t * (n / 256) + n % 256 % polysPerUnit t < 11 * polysPerUnit t * t.candidates := by
    rw [mul_comm (11 * polysPerUnit t), ← Nat.div_lt_iff_lt_mul (by have := c_pos hS; omega), p.2]; omega
  exact ⟨x, tieAt_lt hS (x.trans_le ((Nat.le_add_right _ _).trans (tied_le hS))) p.1⟩
theorem free_top (h3 : Test t γ 3) {b : Bool} {n : ℕ} (h : Free t (γ 3) b n) :
    if b then n < top t b ∨ mid t ≤ n ∧ n < (count t b).1 - 8 else n / t.slots < top t b := by
  have tl := tied_le hS; have rt := rest_le_top (t := t); have := top_false (t := t)
  cases b <;> simp only [Free, Bool.false_eq_true, if_false, if_true] at h ⊢
  · rcases h with ⟨p, hp, e⟩ | h
    · have := mixAt_lt hS hp; omega
    · omega
  · rcases h with ⟨p, hp, s, hs, rfl⟩ | ⟨j, hj, s, hs, rfl⟩ | h
    · exact .inl ((tieAt_lt hS (by have := tiedOf_six hS h3 hp; omega) hs).trans_le rt)
    · exact .inl ((tieAt_lt hS (by omega) hs).trans_le rt)
    · omega
theorem free_lt (h3 : Test t γ 3) {b : Bool} {n : ℕ} (h : Free t (γ 3) b n) : n < 2 ^ 22 := by
  have f := free_top hS h3 h; have := hS.counts; have := top_true (t := t); have := top_false (t := t)
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at f
  · have k := hS.sizes.2.1
    have a : t.slots * (n / t.slots + 1) ≤ t.slots * (count t false).1 := Nat.mul_le_mul_left _ (by omega)
    have := Nat.div_add_mod n t.slots; have := Nat.mod_lt n (by omega : 0 < t.slots)
    rw [mul_add] at a; omega
  · omega
theorem audited_fixed (h3 : Test t γ 3) {a g : ℕ} (ha : a ∈ (γ 3).audited) (hg : g < 2816) : ¬ Free t (γ 3) true (cxAt t (2816 * a + g)) := by
  have lt : a < t.candidates := mem_range.1 (h3.2 ha)
  have p := cx_parts hS (2816 * a + g); have x := cx_lt hS (n := 2816 * a + g) (by omega)
  have hc : 0 < 11 * polysPerUnit t := by have := c_pos hS; omega
  simp only [Free, if_true]
  rintro (⟨q, hq, s, hs, e⟩ | ⟨j, hj, s, hs, e⟩ | h)
  · have i := (tieAt_inj hS p.1 hs e).1
    have l := live_lt h3 ((Nat.div_lt_iff_lt_mul hc).2 (by rwa [polysPerVector, mul_comm] at hq))
    rw [i, tiedOf, if_pos rfl, (div_mod_of (Nat.mod_lt q hc)).1, show (2816 * a + g) / 2816 = a by omega] at p
    exact l.2 (p.2 ▸ ha)
  · have := (tieAt_inj hS p.1 hs e).1; omega
  · have := top_true (t := t); have := rest_le_top (t := t); omega
theorem nx_cx (r : Broadcast G) (τ : ℕ) {g : ℕ} (hg : g < 2816) : ∃ e, (count t true).1 ≤ e ∧ ∀ v : Dealt,
    nonceCoeffs t r τ g v = v true (cxAt t (2816 * candidateOf t r τ + g)) + v true e := by
  have hc := c_pos hS
  have a : polysPerUnit t * (g / 256 + 1) ≤ polysPerUnit t * 11 := Nat.mul_le_mul_left _ (by omega)
  have := Nat.mod_lt (g % 256) hc
  have p : polysPerUnit t * (11 * τ + g / 256) + g % 256 % polysPerUnit t = 11 * polysPerUnit t * τ + (polysPerUnit t * (g / 256) + g % 256 % polysPerUnit t) := by ring
  have d := div_mod_of (a := τ) (show polysPerUnit t * (g / 256) + g % 256 % polysPerUnit t < 11 * polysPerUnit t by rw [mul_add] at a; omega)
  refine ⟨place t true 6 + (t.slots * (polysPerUnit t * (11 * τ + g / 256) + g % 256 % polysPerUnit t) + g % 256 / polysPerUnit t),
    (count_le_place true (by omega)).trans (Nat.le_add_right _ _), fun v => ?_⟩
  have e : tiedOf t r 6 (polysPerUnit t * (11 * τ + g / 256) + g % 256 % polysPerUnit t) =
      polysPerUnit t * ((2816 * candidateOf t r τ + g) / 256) + (2816 * candidateOf t r τ + g) % 256 % polysPerUnit t := by
    rw [tiedOf, if_pos rfl, p, d.1, d.2, show (2816 * candidateOf t r τ + g) / 256 = 11 * candidateOf t r τ + g / 256 by omega,
      show (2816 * candidateOf t r τ + g) % 256 = g % 256 by omega]; ring
  rw [nonceCoeffs, below, if_pos hg, nonceSlot, e, cxAt, show (2816 * candidateOf t r τ + g) % 256 = g % 256 by omega]; rfl
end Packed.Redraw
open MoulinHelped.Adaptive.Packed.Redraw
namespace Scene
section
variable (X : Scene G) (ω : Draw G) (x : Fresh) (u : Spare) (e : Party G → Fin 32 → Pair)
def aimV : Dealt := masking X.d.task (course X.d.task X.d.reply) (X.values ω) (X.mergeK ω x)
def newYK (c : ℕ) : Pair := rounded X.d.task (fun g => X.P.additiveShare X.d.task X.h (X.holds ω X.h) (2816 * c + g) +
  (X.aimV ω x true (cxAt X.d.task (2816 * c + g)) - X.values ω true (cxAt X.d.task (2816 * c + g)))) (X.lone ω e c)
def keptMoveK : Vals := fun n => (X.aimV ω x true n - X.values ω true n, if n < 2816 * X.d.task.candidates then
  (flat (X.newYK ω x e (n / 2816)) (n % 2816) : ℤ) - (flat (X.P.roundedShare X.d.task X.h (X.holds ω X.h) (n / 2816)) (n % 2816) : ℤ)
  else nth u (n - 2816 * X.d.task.candidates) - (X.dealtK ω true 0 n).2)
def slotMove (s : ℕ) : Vals := ofP fun m => X.aimV ω x false (X.d.task.slots * m + s) - X.values ω false (X.d.task.slots * m + s)
def moveK (b : Bool) : Vals := let r := (course X.d.task X.d.reply).r₀
  if b then blinded ((count X.d.task true).1 - 8, 2816 * X.d.task.candidates + X.d.task.macCount.2) r (X.keptMoveK ω x u e)
  else fun n => blinded ((count X.d.task false).1 - 8, 0) r (X.slotMove ω x (n % X.d.task.slots)) (n / X.d.task.slots)
def backXK : Fresh := fun b n => if Free X.d.task (X.d.reply 3) b n then X.values ω b n else x b n
def backUK : Spare := fun k => if k.val < X.d.task.macCount.2 then (X.dealtK ω true 0 (2816 * X.d.task.candidates + k)).2 else u k
end
variable {X : Scene G} {ω ω' : Draw G} {x : Fresh} {u : Spare} {e : Party G → Fin 32 → Pair} {π : Table G}
theorem moveK_true {n : ℕ} (h : n < (count X.d.task true).1 - 8) : (X.moveK ω x u e true n).1 = X.aimV ω x true n - X.values ω true n :=
  blinded_fst _ _ _ h
theorem moveK_false {n : ℕ} (h : n / X.d.task.slots < (count X.d.task false).1 - 8) :
    (X.moveK ω x u e false n).1 = X.aimV ω x false n - X.values ω false n := by
  rw [moveK, if_neg Bool.false_ne_true, blinded_fst _ _ _ h, slotMove, ofP, Nat.div_add_mod]
theorem cut_moveK : cut (count X.d.task true) (X.moveK ω x u e true) = X.moveK ω x u e true := by
  have := top_true (t := X.d.task)
  have q : (count X.d.task true).2 = 2816 * X.d.task.candidates + X.d.task.macCount.2 + 32 := rfl
  rw [moveK, if_pos rfl, ← cut_blinded, cut_cut]
  congr 2 <;> dsimp only <;> omega
theorem moveK_guard {k : ℕ} (h : k < X.d.task.macCount.2) : (X.moveK ω x u e true (2816 * X.d.task.candidates + k)).2 =
    nth u k - (X.dealtK ω true 0 (2816 * X.d.task.candidates + k)).2 := by
  rw [moveK, if_pos rfl, blinded_snd _ _ _ (Nat.add_lt_add_left h _)]
  simp only [keptMoveK, if_neg (by omega : ¬ 2816 * X.d.task.candidates + k < 2816 * X.d.task.candidates), Nat.add_sub_cancel_left]
variable (hc : Changes) (hX : X.Packed) (hK : X.Known)
include hX in
theorem test3 : Test X.d.task X.d.reply 3 := hX.goes 3 (by omega)
include hc hX hK in
theorem changes {V U : Dealt} (hV : Packed.Met X.d.task V (checked X.d.task X.d.reply) (spent X.d.task X.d.reply))
    (hU : Packed.Met X.d.task U (checked X.d.task X.d.reply) (spent X.d.task X.d.reply)) :
    let W := masking X.d.task (course X.d.task X.d.reply) V U
    (Takes X.d.task V U W ∧ Shows X.d.task (course X.d.task X.d.reply) V W) ∧
      ∀ W', Takes X.d.task V U W' ∧ Shows X.d.task (course X.d.task X.d.reply) V W' → W' = W := by
  have h := hc G _ hX.ok _ V U hK.lists (test_twelve.1 (hX.goes 12 (by omega))).2 (test_sixteen.1 (hX.goes 16 (by omega))).2 hV hU
  intro W
  have w : Takes X.d.task V U W ∧ Shows X.d.task (course X.d.task X.d.reply) V W := by
    have e : W = h.exists.choose := dif_pos h.exists
    rw [e]; exact h.exists.choose_spec
  exact ⟨w, fun W' h' => h.unique h' w⟩
include hX hK in
theorem live_okK : X.live.Nodup ∧ X.live.length ≤ 32 ∧ ∀ c ∈ X.live, c < 64 :=
  ⟨lives_nodup _ _, (lives_length (test3 hX)).trans_le (tries_le hX.ok.task), fun c hc => by
    have := (mem_lives.1 hc).1; have := hK.sized.units.2.2.2.2.2.2; omega⟩
include hX in
theorem h_roundK : X.h ∈ X.d.task.rounders \ G.corrupt ∧ X.h ∈ X.d.task.honest :=
  have := leads_mem hX.ok.setup hX.ok.task hX.leads
  ⟨mem_sdiff.2 ⟨this.2.1, (mem_sdiff.1 this.1).2⟩, honestK hX ▸ this.1⟩
include hX in
theorem triesK : X.d.task.attempts ≠ 0 := fun e => hX.ok.packed (Task.plain_of_tries hX.ok.task e)
include hX in
theorem dith_hK (ω : Draw G) : (X.holds ω X.h).dither = nth (ω.2 X.h) :=
  dith_round (h_roundK hX).2 (mem_sdiff.1 (h_roundK hX).1).1 (triesK hX) ω
variable (hM : X.Turned (X.moveK ω x u e) π (X.slide ω e) ω.1 ω'.1) (hd : ω'.2 = X.newDith ω e) (hs : X.Sound ω) (met : X.MetK ω x)
include hc hX hK hs met in
theorem aim_spec : Takes X.d.task (X.values ω) (X.mergeK ω x) (X.aimV ω x) ∧
    Shows X.d.task (course X.d.task X.d.reply) (X.values ω) (X.aimV ω x) := (changes hc hX hK (met_values hX hs) met).1
include hX hM in
theorem values_low : (∀ n < (count X.d.task true).1 - 8, X.values ω' true n = X.aimV ω x true n) ∧
    ∀ n, n / X.d.task.slots < (count X.d.task false).1 - 8 → X.values ω' false n = X.aimV ω x false n :=
  ⟨fun n h => by rw [(values_move hX hM n).1, cut_moveK, moveK_true h, add_sub_cancel],
    fun n h => by rw [(values_move hX hM n).2, if_pos (by omega), moveK_false h, add_sub_cancel]⟩
include hc hX hK hM hs met in
theorem unblind : Unblind X.d.task (X.aimV ω x) (X.values ω') := by
  have T := (aim_spec hc hX hK hs met).1
  have lo := values_low hX hM; have st := stepK hX hM
  have := top_true (t := X.d.task); have := top_false (t := X.d.task); have := stop_eq (t := X.d.task)
  refine ⟨⟨fun n hn => ?_, fun n hn => ?_⟩, fun n _ h => lo.1 n (by omega), fun n _ h => lo.2 n h⟩
  · rcases hn with hn | hn | hn
    · exact lo.1 n (by omega)
    · exact lo.1 n hn.2
    · rw [st.kept n hn, T.1 n (by omega)]
      exact (if_neg fun f => by have := Redraw.free_top hK.sized (test3 hX) f; simp only [if_true] at this; omega).symm
  · rcases hn with hn | hn
    · exact lo.2 n (by omega)
    · rw [st.plain n hn, T.2.2 n (by omega)]
      exact (if_neg fun f => by have := Redraw.free_top hK.sized (test3 hX) f; simp only [Bool.false_eq_true, if_false] at this; omega).symm
include hc hX hK hM hs met in
theorem ahead_new : AheadV X.d.task (X.mergeK ω x) (X.values ω') :=
  (ahead_of_takes (aim_spec hc hX hK hs met).1).trans (unblind hc hX hK hM hs met).1
include hK in
theorem cxMove_eq {n : ℕ} (lt : n < 2816 * X.d.task.candidates) : cxMove X.d.task (X.moveK ω x u e true) n =
    (X.aimV ω x true (cxAt X.d.task n) - X.values ω true (cxAt X.d.task n), ((flat (X.newYK ω x e (n / 2816)) (n % 2816) : ℤ) : Fq) -
      (flat (X.P.roundedShare X.d.task X.h (X.holds ω X.h) (n / 2816)) (n % 2816) : ℤ)) := by
  have := (cx_lt hK.sized lt).2; have := rest_le_top (t := X.d.task); have := top_true (t := X.d.task)
  rw [cxMove, cut_moveK, moveK_true (by omega), moveK, if_pos rfl, blinded_snd _ _ _ (lt.trans_le (Nat.le_add_right _ _))]
  simp only [keptMoveK, if_pos lt]
include hX hK hM in
theorem share_moveK {j : Party G} (hj : j ∈ X.d.task.rounders \ G.corrupt) {n : ℕ} (lt : n < 2816 * X.d.task.candidates) : X.P.additiveShare X.d.task j (X.holds ω' j) n =
    X.P.additiveShare X.d.task j (X.holds ω j) n + (if j = X.h then X.aimV ω x true (cxAt X.d.task n) - X.values ω true (cxAt X.d.task n) else 0) +
      (X.lean (X.slide ω e) j n).1 := by
  have := hK.sized.units.2.2.2.2.2.2
  rw [(round_moveK hX hM hK.sized hj (by omega)).1, cxMove_eq hK lt]
include hX hK hM in
theorem share_hK {c g : ℕ} (lt : c < X.d.task.candidates) (hg : g < 2816) : X.P.additiveShare X.d.task X.h (X.holds ω' X.h) (2816 * c + g) =
    X.P.additiveShare X.d.task X.h (X.holds ω X.h) (2816 * c + g) + (X.aimV ω x true (cxAt X.d.task (2816 * c + g)) -
      X.values ω true (cxAt X.d.task (2816 * c + g))) + flat (unlift X.d.task.row (X.rise ω e c)) g := by
  rw [share_moveK hX hK hM (h_roundK hX).1 (by omega), if_pos rfl, lean_slide, (slid_at _ _ c hg).1, drift, if_pos rfl,
    Pi.neg_apply, neg_neg]
include hX hK hM hd in
theorem y_moveK {j : Party G} (hj : j ∈ X.d.task.rounders \ G.corrupt) {c : ℕ} (lt : c < X.d.task.candidates) : X.P.roundedShare X.d.task j (X.holds ω' j) c =
    (if j = X.h then X.newYK ω x e c else X.P.roundedShare X.d.task j (X.holds ω j) c) + X.drift ω e j c := by
  have hh : j ∈ X.d.task.honest := honestK hX ▸ sdiff_subset_sdiff rounders_old subset_rfl hj
  rw [y_slide (cls_home hX.ok.setup hX.ok.task) hd hh (mem_sdiff.1 hj).1 (triesK hX) c _ fun g hg => share_moveK hX hK hM hj (by omega)]
  split_ifs with h
  · subst h; simp only [newYK]
  · rw [Plan.roundedShare, dith_round hh (mem_sdiff.1 hj).1 (triesK hX)]; simp only [add_zero]; rfl
include hc hX hK hM hd hs met in
theorem fairK : X.FairK ω ω' (X.moveK ω x u e) (X.slide ω e) := by
  have T := aim_spec hc hX hK hs met
  have tt := top_true (t := X.d.task); have tf := top_false (t := X.d.task); have rt := rest_le_top (t := X.d.task)
  have kept (n) (lt : n < rest X.d.task true) (f : ¬ Free X.d.task (X.d.reply 3) true n) : X.aimV ω x true n - X.values ω true n = 0 :=
    sub_eq_zero.2 ((T.1.1 n (by omega)).trans (if_neg f))
  refine ⟨shows_trans T.2 ((unblind hc hX hK hM hs met).shows hK.sized hK.lists),
    (ahead_new hc hX hK hM hs met).met hK.sized hK.lists met, ⟨fun n hn => ?_, fun n => ?_⟩, ?_, fun s hk => ?_,
    ⟨fun n lt f => ?_, fun n lt f => ?_⟩, fun c hc' => ?_, fun j hj n lt => ?_⟩
  · rw [moveK_true (by omega), T.1.2.1 n hn, sub_self]
  · have c := congrFun (cut_blinded ((count X.d.task true).1 - 8, 2816 * X.d.task.candidates + X.d.task.macCount.2)
      (course X.d.task X.d.reply).r₀ (X.keptMoveK ω x u e)) (2816 * X.d.task.candidates + X.d.task.macCount.2 + 16 + n)
    exact (congrArg Prod.snd c).symm.trans (if_neg (by dsimp only; omega))
  · rw [cut_moveK, moveK, if_pos rfl]; exact fit_blinded _ _ _
  · refine Eq.trans (congrArg _ (funext fun n => ?_)) (fit_blinded _ _ (X.slotMove ω x s))
    simp only [moveK, Bool.false_eq_true, if_false, (slot_div hk _).1, (slot_div hk _).2]
    refine Prod.ext ?_ ?_
    swap
    · rw [blinded_plain]; simp [cut, count]
    conv_rhs => rw [← cut_blinded]
    simp only [cut, show (count X.d.task false).1 - 8 + 8 = (count X.d.task false).1 by omega]
  · rw [moveK_false (by omega)]; exact sub_eq_zero.2 ((T.1.2.2 n (by omega)).trans (if_neg f))
  · rw [moveK_true (by omega)]; exact kept n lt f
  · have lt : c < X.d.task.candidates := mem_range.1 ((test3 hX).2 hc')
    have off : c ∉ X.live := fun h => (mem_lives.1 h).2 hc'
    have fix (g) (hg : g < 2816) := kept _ (cx_lt hK.sized (n := 2816 * c + g) (by omega)).2 (audited_fixed hK.sized (test3 hX) hc' hg)
    have same : X.newYK ω x e c = X.P.roundedShare X.d.task X.h (X.holds ω X.h) c := by
      rw [Plan.roundedShare, dith_hK hX ω, newYK, lone_off off]
      exact rounded_congr _ (fun g hg => by rw [fix g hg, add_zero]; rfl) _
    refine ⟨fun g hg => ?_, fun j => ?_⟩
    · rw [cxMove_eq hK (n := 2816 * c + g) (by omega), fix g hg, show (2816 * c + g) / 2816 = c by omega, same, sub_self]; rfl
    · rw [Draw.dith, hd]; exact sub_eq_zero.1 (gain_off off j)
  · have s := (slid_at X.d.task.row (X.drift ω e j) (n / 2816) (Nat.mod_lt n (by omega))).2
    rw [Nat.div_add_mod] at s
    rw [cxMove_eq hK lt, y_moveK hX hK hM hd hj (by omega), lean_slide, s, flat_add']
    split_ifs with h
    · subst h; push_cast; ring
    · push_cast; ring
end Scene
end MoulinHelped.Adaptive
