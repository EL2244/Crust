import Aggregate.Flat.Proof.Bottom
import Aggregate.Flat.Statement.Rounds
import Aggregate.Inner.Proof.BoolHalf.Aff
import Aggregate.Inner.Proof.BoolHalf.Carried
import Aggregate.Inner.Proof.BoolHalf.Inner
import Aggregate.Inner.Proof.BoolHalf.Main
import Aggregate.Inner.Proof.BoolHalf.Tie
open Aggregate.Iop.Fields Compressed

/-! # The shared rounds of the zerocheck, over any field -/

noncomputable section
namespace Aggregate.Flat.Zero
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.StreamProof Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K)

variable {E S : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] {B : Bool8 K E} {n : ℕ} {Z : ℕ → ℕ → W} {κ : ℚ}
  {R : S → Prop}

theorem pt_eq (p : ℕ → E) (c : E) : cat 6 (drop 13 p) (cat 13 p fun _ => c) =
    fun k => if k < 6 then p (13 + k) else if k < 19 then p (k - 6) else c := funext fun k => by
  simp only [cat, drop]
  split_ifs <;> first | rfl | omega

section Ending
variable {C : Type} [Fintype C] [Nonempty C] {D : Drawn E} {zo : ℕ → E} {sum : E} {wt : (ℕ → E) → E}
  {msg : (ℕ → E) → E → E} {coin : C → E} {out : (ℕ → E) → E → S}
  (hw : AffOn (Set.Iio 19) wt)
  (hm : ∀ q x, (∑ j ∈ range B.s, eqv n zo j) * msg q x = (∑ j ∈ range B.s, eqv n zo j) * x + mv B n zo q)
include hw hm

theorem ending_doomed (hκ : 2 / (Fintype.card E : ℚ) ≤ κ) (hc : ∀ U : Set E, chance {x | coin x ∈ U} = chance U)
    (hR : ∀ p v, R (out p v) → zh n Z zo p = v) (h : sum ≠ ∑ y ∈ range (2 ^ 19), q4 B n Z D wt zo (bitsOf y)) :
    Doomed (ENNReal.ofReal κ) R (ending B n D zo sum wt msg coin out) := by
  obtain ⟨d4, r4⟩ := q4_ok B n Z bool_aff D hw zo
  refine Doomed.bind (fun s hs4 => ?_) (plain_doomed d4 r4 hκ h)
  rintro ⟨v, m₀⟩
  by_cases hv : zh n Z zo s.2 = v
  swap
  · exact all_draw fun y => all_bind _ fun t m => doomed_check.2 fun _ => all_draw fun x => doomed_check.2 fun _ e =>
      hv (hR _ _ e)
  subst hv
  obtain ⟨d5, r5⟩ := q5_ok B n bool_aff D zo s.2 (zh n Z zo s.2)
  have rounds := plain_doomed d5 r5 hκ
    (c := s.1 + (B.rr D s.2 + wt s.2) * zh n Z zo s.2 + (∑ j ∈ range B.s, eqv n zo j) * eqv 19 s.2 0 * B.kr D) fun e =>
      hs4 (by rw [← q5_total B n Z D wt zo s.2] at e; exact add_right_cancel (add_right_cancel e))
  rw [show List.range 20 = 0 :: List.range' 1 19 from rfl] at rounds
  refine Doomed.bind (p := draw E fun y => boolRounds plainStep (List.range' 1 19) (_, _)) (fun t ht m => ?_) (rounds m₀)
  refine doomed_check.2 fun hc' => ?_
  set Tt := ∑ ρ ∈ range (2 ^ 20), eqv 20 t.2 ρ * tt B ρ s.2 with hTt
  set Kt := ∑ ρ ∈ range (2 ^ 20), eqv 20 t.2 ρ * slotTable E B.c ρ (2 ^ 19) with hKt
  have hdeg : Deg 1 fun c : E => m.1 + Tt + c * (m.1 + Tt + eqv 19 s.2 0 * (m.2 + Kt)) :=
    (Deg.const 1 _).add (Deg.id.mul (Deg.const 0 _))
  refine doomed_draw_of {x : C | coin x ∈ {c : E | m.1 + Tt + c * (m.1 + Tt + eqv 19 s.2 0 * (m.2 + Kt)) = 0}}
    ((hc _).trans_le ((hdeg.chance_eq (Deg.const 1 0) fun e => ht ?_).trans
      ((div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans hκ)))
    fun x hl => doomed_check.2 fun hr => (hl ?_).elim
  · have e0 := e 0
    have e1 := e 1
    rw [zero_mul, add_zero] at e0
    rw [e0, zero_add, one_mul, zero_add, mul_add] at e1
    rw [hc', hm, q5, ← hTt, ← hKt, CharTwo.add_eq_zero.1 e0]
    linear_combination (B.wrow D t.2 * ∑ j ∈ range B.s, eqv n zo j) * CharTwo.add_eq_zero.1 e1
  · rw [pt_eq] at hr
    have := CharTwo.add_eq_zero.2 ((leaving_iff ⟨fun _ => 20, fun _ => 20, fun _ => slotTable E B.c⟩ B.c
      rfl rfl rfl t.2 s.2 (coin x) _).1 hr.symm)
    show _ = (0 : E)
    change (1 + coin x) * Tt + coin x * eqv 19 s.2 0 * Kt + _ = 0 at this
    linear_combination this

theorem ending_passes {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hR : ∀ p, R (out p (zh n Z zo p)))
    (h : sum = ∑ y ∈ range (2 ^ 19), q4 B n Z D wt zo (bitsOf y)) :
    ¬ Doomed (ENNReal.ofReal δ) R (ending B n D zo sum wt msg coin out) := by
  obtain ⟨d4, r4⟩ := q4_ok B n Z bool_aff D hw zo
  refine nd_bind (fun o hs4 => ?_) (plain_passes d4 r4 h0 h1 h)
  obtain ⟨d5, r5⟩ := q5_ok B n bool_aff D zo o.2 (zh n Z zo o.2)
  have rounds := plain_passes d5 r5 h0 h1
    (c := o.1 + (B.rr D o.2 + wt o.2) * zh n Z zo o.2 + (∑ j ∈ range B.s, eqv n zo j) * eqv 19 o.2 0 * B.kr D)
    (by rw [← q5_total B n Z D wt zo o.2, hs4])
  rw [show List.range 20 = 0 :: List.range' 1 19 from rfl] at rounds
  obtain ⟨m₀, h₀⟩ := not_forall.1 rounds
  refine nd_send (zh n Z zo o.2, m₀) (nd_bind (p := draw E fun y => boolRounds plainStep (List.range' 1 19) (_, _))
    (fun t ht => ?_) h₀)
  have lv := fun c => (leaving_iff ⟨fun _ => 20, fun _ => 20, fun _ => slotTable E B.c⟩ B.c rfl rfl rfl t.2 o.2 c _).2
    (Eq.refl _)
  rw [q5, ← hm] at ht
  unfold tt at ht
  generalize ∑ ρ ∈ range (2 ^ 20), eqv 20 t.2 ρ * colExt (fun j b => slotTable E B.c ρ (64 * j + b)) o.2 = Tt at ht lv
  generalize ∑ ρ ∈ range (2 ^ 20), eqv 20 t.2 ρ * slotTable E B.c ρ (2 ^ 19) = Kt at ht lv
  refine nd_send (Tt, Kt) (nd_check ht (nd_all h0 h1 fun c => nd_check ?_ fun hn => hn (hR _)))
  rw [pt_eq]
  exact (lv (coin c)).symm
end Ending

section Middle
variable {M : Type} {ro : ℕ → E} {skip sum z : E} {moved : (ℕ → E) → M → E}
  {next : (rt zo zt zy : ℕ → E) → (Fin 4 → E) → E → M → Prot S} {Q : (ℕ → E) → E}

/-- A false sum of the carried claims leaves a false value among those that the prover sends. -/
theorem middle_claims (hκ : 2 / (Fintype.card E : ℚ) ≤ κ) (hQ : MDeg 2 Q ∧ Reads n Q)
    (h : sum ≠ ∑ x ∈ range (2 ^ n), Q (bitsOf x))
    (hn : ∀ zo zt zy f cb m, moved zo m ≠ Q zo → Doomed (ENNReal.ofReal κ) R (next (rowPoint B n ro) zo zt zy f cb m)) :
    Doomed (ENNReal.ofReal κ) R (middle B n ro skip sum moved next) := by
  refine Doomed.bind (fun s₁ h1 m => ?_) (rounds_sound _ Prod.snd wtOne 0 hQ.1
    (fun k c m => deg_plain k c.2 m.2) (fun k c m => sum_plain _ k c.2 m.2) (by exact_mod_cast hκ) (rev_nodup n) _
    (fun _ _ => rfl) (by rwa [wSum_one (rev_perm n) hQ.2]))
  exact doomed_check.2 fun hc => all_draw fun x => all_bind _ fun s₂ => all_bind _ fun s₃ f =>
    doomed_check.2 fun _ => hn _ _ _ _ _ _ fun e => h1 (hc.trans e)

/-- A false value of the skipped round leaves a false value among the five that the prover sends. -/
theorem middle_circuit (hκ : 3 / (Fintype.card E : ℚ) ≤ κ)
    (h : skip ≠ ∑ i ∈ range (2 ^ n), eqv n ro i * q1 B n Z (B.lag z) (rowPoint B n ro) (bitsOf i))
    (hn : ∀ zo zt zy f cb m, ¬ ((∀ k : Fin 4, f k = fT B n Z (B.lag z) zo zt zy k.castSucc) ∧
      cb = cbT B n Z (B.lag z) (rowPoint B n ro) zo) → Doomed (ENNReal.ofReal κ) R (next (rowPoint B n ro) zo zt zy f cb m)) :
    Doomed (ENNReal.ofReal κ) R (middle B n ro skip sum moved next) := by
  have h2 : ((2 : ℕ) : ℚ) / Fintype.card E ≤ κ := (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans hκ
  unfold middle
  dsimp only
  set rt := rowPoint B n ro
  obtain ⟨d1, r1⟩ := q1_ok B n Z (B.lag z) rt
  refine Doomed.bind (fun s₁ h1 m => ?_) (rounds_sound _ Prod.fst wtEq ro d1
    (fun k c m => deg_eq _ k c.1 m.1) (fun k c m => sum_eq _ k c.1 m.1) h2
    (rev_nodup n) _ (fun _ _ => rfl) (by rwa [wSum_eq (rev_perm n) r1]))
  refine doomed_check.2 fun _ => ?_
  by_cases hcb : m.1.1 = cbT B n Z (B.lag z) rt s₁.2
  swap
  · exact all_draw fun x => all_bind _ fun s₂ => all_bind _ fun s₃ f => doomed_check.2 fun _ =>
      hn _ _ _ _ _ _ fun h => hcb h.2
  obtain ⟨d2, r2⟩ := q2_ok B n Z (B.lag z) s₁.2
  have rounds := rounds_sound _ id wtEq rt d2 (deg_eq rt) (sum_eq rt) h2 (rev_nodup 8) (s₁.1.1 + m.1.1, rt)
    (fun _ _ => rfl) (by
      rw [wSum_eq (rev_perm 8) r2, ← q2_total, hcb]
      exact fun e => h1 (add_right_cancel e))
  rw [show (List.range 8).reverse = 7 :: (List.range 7).reverse from rfl] at rounds
  refine Doomed.bind (p := draw E fun x => boolRounds (eqStep rt) (List.range 7).reverse (_, _))
    (fun s₂ h2' => ?_) (rounds m.2)
  obtain ⟨d3, r3⟩ := q3_ok B n Z (B.lag z) s₁.2 s₂.2
  refine Doomed.bind (fun s₃ h3 f => ?_) (rounds_sound _ id wtOne 0 d3 deg_lane
    (fun k c m => sum_lane _ k c m) (by exact_mod_cast hκ) (rev_nodup 5) _ (fun _ _ => rfl) (by
      rw [wSum_one (rev_perm 5) r3, ← q3_total]; exact h2'))
  refine doomed_check.2 fun hc3 => hn _ _ _ _ _ _ fun h => h3 ?_
  show s₃.1 = _
  rw [← hc3, q3, vk_eq, vk_eq, vk_eq, vk_eq, h.1 0, h.1 1, h.1 2, h.1 3,
    show (0 : Fin 4).castSucc = 0 by decide, show (1 : Fin 4).castSucc = 1 by decide,
    show (2 : Fin 4).castSucc = 2 by decide, show (3 : Fin 4).castSucc = 3 by decide,
    show (2 : ℕ) ^ 5 = 32 by norm_num]

theorem middle_passes {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hQ : MDeg 2 Q ∧ Reads n Q)
    (h : skip = ∑ i ∈ range (2 ^ n), eqv n ro i * q1 B n Z (B.lag z) (rowPoint B n ro) (bitsOf i))
    (h' : sum = ∑ x ∈ range (2 ^ n), Q (bitsOf x)) (vals : (ℕ → E) → M) (hv : ∀ zo, Q zo = moved zo (vals zo))
    (hn : ∀ zo zt zy, ¬ Doomed (ENNReal.ofReal δ) R (next (rowPoint B n ro) zo zt zy
      (fun k => fT B n Z (B.lag z) zo zt zy k.castSucc) (cbT B n Z (B.lag z) (rowPoint B n ro) zo) (vals zo))) :
    ¬ Doomed (ENNReal.ofReal δ) R (middle B n ro skip sum moved next) := by
  unfold middle
  dsimp only
  set rt := rowPoint B n ro
  obtain ⟨d1, r1⟩ := q1_ok B n Z (B.lag z) rt
  refine nd_bind (fun s₁ e₁ => ?_) (rounds_live _ (fun i : Bool => if i then Prod.fst else Prod.snd)
    (fun i => if i then wtEq else wtOne) ro (d := 2) (Q := fun i => if i then q1 B n Z (B.lag z) rt else Q)
    (fun i => by cases i; exacts [hQ.1, d1]) (fun k c φ hφ e => ?_) h0 h1 (rev_nodup n) _
    (fun _ _ _ => rfl) fun i => ?_)
  rotate_left
  · obtain ⟨m₁, h₁⟩ := fit_eq ro k c.1 (hφ true) (e true)
    obtain ⟨m₂, h₂⟩ := fit_plain (ro k) k c.2 (hφ false) (e false)
    exact ⟨(m₁, m₂), fun i x => by cases i; exacts [h₂ x, h₁ x]⟩
  · cases i
    · exact h'.trans (wSum_one (rev_perm n) hQ.2 _).symm
    · exact h.trans (wSum_eq (rev_perm n) r1 _).symm
  have e1 : s₁.1.1 = q1 B n Z (B.lag z) rt s₁.2 := e₁ true
  obtain ⟨d2, r2⟩ := q2_ok B n Z (B.lag z) s₁.2
  have rounds := rounds_live _ (fun _ : PUnit => id) (fun _ => wtEq) rt
    (Q := fun _ => q2 B n Z (B.lag z) s₁.2) (fun _ => d2)
    (fun k c φ hφ e => let ⟨m, hm⟩ := fit_eq rt k c (hφ ⟨⟩) (e ⟨⟩); ⟨m, fun _ => hm⟩) h0 h1
    (rev_nodup 8) (s₁.1.1 + cbT B n Z (B.lag z) rt s₁.2, rt) (fun _ _ _ => rfl) fun _ => by
      rw [wSum_eq (rev_perm 8) r2, ← q2_total, ← e1]; rfl
  rw [show (List.range 8).reverse = 7 :: (List.range 7).reverse from rfl] at rounds
  obtain ⟨m₀, h₀⟩ := not_forall.1 rounds
  refine nd_send ((cbT B n Z (B.lag z) rt s₁.2, vals s₁.2), m₀) (nd_check ((e₁ false).trans (hv _)) (nd_bind
    (p := draw E fun x => boolRounds (eqStep rt) (List.range 7).reverse (_, _)) (fun s₂ e₂ => ?_) h₀))
  obtain ⟨d3, r3⟩ := q3_ok B n Z (B.lag z) s₁.2 s₂.2
  refine nd_bind (fun s₃ e₃ => ?_) (rounds_live _ (fun _ : PUnit => id) (fun _ => wtOne) 0
    (Q := fun _ => q3 B n Z (B.lag z) s₁.2 s₂.2) (fun _ => d3)
    (fun k c φ hφ e => let ⟨m, hm⟩ := fit_lane ((0 : ℕ → E) k) k c (hφ ⟨⟩) (e ⟨⟩); ⟨m, fun _ => hm⟩)
    h0 h1 (rev_nodup 5) _ (fun _ _ _ => rfl) fun _ => by
      rw [wSum_one (rev_perm 5) r3, ← q3_total]; exact e₂ ⟨⟩)
  refine nd_send (fun k => fT B n Z (B.lag z) s₁.2 s₂.2 s₃.2 k.castSucc) (nd_check ?_ (hn _ _ _))
  have e3 : s₃.1 = q3 B n Z (B.lag z) s₁.2 s₂.2 s₃.2 := e₃ ⟨⟩
  beta_reduce
  rw [e3, q3, vk_eq, vk_eq, vk_eq, vk_eq, show (0 : Fin 4).castSucc = 0 by decide, show (1 : Fin 4).castSucc = 1 by decide,
    show (2 : Fin 4).castSucc = 2 by decide, show (3 : Fin 4).castSucc = 3 by decide, show (2 : ℕ) ^ 5 = 32 by norm_num]
end Middle

omit [Fintype E] [CharP E 2] in
theorem no_msg (h : B.msg = 0) (zo q : ℕ → E) (x : E) :
    (∑ j ∈ range B.s, eqv n zo j) * x = (∑ j ∈ range B.s, eqv n zo j) * x + mv B n zo q := by
  have : mv B n zo q = 0 := sum_eq_zero fun j _ => mul_eq_zero_of_right _ (by rw [h]; exact msgAt_zero _)
  rw [this, add_zero]

omit [Algebra K E] [CharP E 2] in
theorem follows_many' {el : Decode E} (hel : el.Uniform) {M σ : Type} {d : Decode M} (hd : Function.Surjective d.run)
    (step : ℕ → σ → M → E → σ) : ∀ (ks : List ℕ) (st : σ × (ℕ → E)) {c : ℕ}, ks.length = c →
    Follows (boolRounds step ks st) ((List.range c).flatMap fun _ => [.msg d, .draw el])
  | [], _, _, rfl => rfl
  | _ :: ks, _, _, rfl => by
    rw [List.length_cons, flatMap_const_succ]
    exact follows_send hd fun _ => follows_draw hel fun _ => follows_many' hel hd step ks _ rfl

omit [Algebra K E] [Fintype E] [CharP E 2] in
theorem bit_word (w : K) (b : Fin 64) :
    (if (BitVec.ofNat 64 (wordNat Fields.β w)).getLsbD b then 1 else 0 : E) = bitE Fields.β w b := by
  rw [bitE, BitVec.getLsbD_ofNat, testBit_word]
  simp
theorem split_at {m h l : ℕ} (hl : l < m) : (m * h + l) / m = h ∧ (m * h + l) % m = l :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]⟩
omit [Algebra K E] in
theorem holds_slot {n lo m r g : ℕ} (h1 : m = lo + 13) (hl : lo ≤ n) (a : Tab K) {sl : ℕ → ℕ → W} (hsl : ∀ j i, i < 2 ^ 13 →
    sl j i = BitVec.ofNat 64 (wordNat Fields.β (a (j / 2 ^ lo) (j % 2 ^ lo + 2 ^ lo * i)))) (zo q : ℕ → E) (v : E) :
    PointClaim.Holds Fields.β ⟨n - lo, m, r, g⟩ ⟨drop lo zo, drop 13 q, cat lo zo q, v⟩ a ↔ zh n sl zo q = v := by
  obtain ⟨hi, e⟩ : ∃ hi, n = lo + hi := ⟨n - lo, by omega⟩
  refine Eq.congr_left ?_
  rw [zh, colExt, show (2 : ℕ) ^ 6 = 64 by norm_num, ← Fin.sum_univ_eq_sum_range (fun b => ∑ j ∈ range (2 ^ 13),
    eqv 13 q j * eqv 6 (drop 13 q) b * ∑ i ∈ range (2 ^ n), eqv n zo i * wb (sl i) j b), sum_comm]
  refine sum_congr rfl fun b _ => ?_
  show ∑ col ∈ range (2 ^ (n - lo)), ∑ k ∈ range (2 ^ m), eqv (n - lo) (drop lo zo) col *
    eqv 6 (drop 13 q) b * eqv m (cat lo zo q) k * bitE Fields.β (a col k) b = _
  simp only [h1, mul_assoc, ← mul_sum, Bottom.split_sum]
  rw [e, Nat.add_sub_cancel_left]
  simp only [sum_eqv_add lo hi, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi' => sum_congr rfl fun h _ => sum_congr rfl fun l hl => ?_
  rw [wb, Chi.bit, hsl _ _ (mem_range.1 hi'), bit_word, (split_at (mem_range.1 hl)).1, (split_at (mem_range.1 hl)).2,
    add_comm l]
  show _ = _ * (_ * (eqv lo zo l * eqv hi (drop lo zo) h * _))
  ring

/-! ## The two draws before these rounds -/

variable (hB : B.Ok Fields.β)
include hB
/-- A slot that breaks the circuit gives a bad set of first points of small chance. Off that set, each message of the
skipped round is wrong at all but 126 points. -/
theorem skip_chances (hs : B.s ≤ 2 ^ n) (h : ¬ ∀ j < B.s, (B.inSlot j).check (Z j)) : ∃ U : Set (Fin (n + 7) → E),
    chance U ≤ (n + 7 : ℕ) / (Fintype.card E : ℚ) ∧ ∀ r ∉ U, ∀ gs, chance {z | B.skip gs z =
      ∑ i ∈ range (2 ^ n), eqv n (point r) i * q1 B n Z (B.lag z) (rowPoint B n (point r)) (bitsOf i)} ≤
        (126 : ℕ) / (Fintype.card E : ℚ) := by
  obtain ⟨hf, hin⟩ := bool_inner K E Fields.β B hB
  obtain ⟨i, hi, th, ht, u, hs', hne⟩ : ∃ i < 2 ^ n, ∃ th < 128, ∃ u < 64, BoolProof.inner B i (Z i) th u ≠ 0 := by
    by_contra c
    push Not at c
    exact h fun i hi => (hin i _).2 (c i (hi.trans_le hs))
  refine ⟨_, chance_zero (aff_gi B n Z u) ⟨_, by rwa [gi_bits B n Z u hi (by omega : th < 2 ^ 7)]⟩, fun r hr gs =>
    (deg_skip B hf gs).chance_eq (Deg.sum _ fun i _ => (deg_q1 B n Z hf _ _).const_mul _) fun e => hr ?_⟩
  have := e (B.f8 u)
  rw [skip_at B hf gs hs'] at this
  exact (this.trans (g_at B n Z hf hs' _)).symm
/-- If all slots meet the circuit, some message of the skipped round is right at each point. -/
theorem skip_true (h : ∀ j < 2 ^ n, (B.inSlot j).check (Z j)) (ro : ℕ → E) : ∃ gs, ∀ z, B.skip gs z =
    ∑ i ∈ range (2 ^ n), eqv n ro i * q1 B n Z (B.lag z) (rowPoint B n ro) (bitsOf i) := by
  obtain ⟨hf, hin⟩ := bool_inner K E Fields.β B hB
  refine skip_fit B hf (Deg.sum _ fun i _ => (deg_q1 B n Z hf _ _).const_mul _) fun u hs' => (g_at B n Z hf hs' _).trans ?_
  refine sum_eq_zero fun i hi => mul_eq_zero_of_right _ (sum_eq_zero fun th ht => ?_)
  rw [(hin i _).1 (h i (mem_range.1 hi)) th (by simpa using ht) u hs', mul_zero]

end Aggregate.Flat.Zero
