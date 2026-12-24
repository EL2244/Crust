import Aggregate.Flat.Proof.Digest.Spare
import Aggregate.Flat.Proof.DigestBounds
import Aggregate.Flat.Witness.Accepts
open Aggregate.Flat.DigestRing Aggregate.Flat.Link Aggregate.Flat.Live Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.WordReading

/-! # Controls for flat Moraine with a digest: an honest table passes, and the check can accept -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Front Aggregate.Iop.Complete
open Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof Aggregate.Flat.Boolean Aggregate.Reader Aggregate.Reader.Wit
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K E2 E4 lam)

/-- A witness whose other slots hold digits alone, with zero words after each message representative. -/
def Digested.Honest (S : Digested) (T : ℕ → K) : Prop :=
  S.Holds T ∧ (∀ j, S.s ≤ j → Spare (slotOf S.n T j)) ∧ ∀ j < S.s, ∀ i < 8, slotOf S.n T j (8184 + i) = 0

/-- **An honest table passes.** Some prover passes each round with a chance above 2^-22 and ends on a true claim. Honest
tables exist for all sizes, polynomials of keys and digits `e` in the other slots. -/
def DigestFrontLive : Prop :=
  (∀ (S : Digested) (T : ℕ → K), S.Ok → S.Honest T → ¬ Doomed lucky
    (fun o => ∑ y ∈ range (2 ^ (S.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1) S.front) ∧
  ∀ (S₀ : Digested) (e : ℕ → ℕ → W), S₀.Ok → (∀ j, Spare (e j)) → ∃ (S : Digested) (T : ℕ → K), S.n = S₀.n ∧ S.r = S₀.r ∧
    S.s = S₀.s ∧ S.rounded = S₀.rounded ∧ S.mat = S₀.mat ∧ S.Ok ∧ S.Honest T ∧ ∀ j, S.s ≤ j → slotOf S.n T j = e j
/-- **The check can accept.** For each table and each statement that passes the tests on sizes, some values of the hash
and some proof make the verifier accept. -/
def DigestAccepts : Prop := ∀ (T : Table) (x : Shown), x.Sized → Set.InjOn (fun i => addr (x.key i)) x.signers →
  x.ct.length = digestWords x.rounded →
  ∃ R π, Outer.Ends R (digestSystem.verify (T, x) π) True

namespace Live
private abbrev Passes {S : Type} (R : S → Prop) (q : Prot S) : Prop := ¬ Doomed lucky R q

theorem four_surj : Function.Surjective four.read := fun f =>
  ⟨fun t => ⟨four.coord f t, (Link.coord_four f t).trans (by norm_num)⟩, by
    refine Eq.trans ?_ (four_ok.2.2.1 f)
    rw [Ext.of, show four.d = 4 from rfl, sum_range]
    rfl⟩

open Aggregate.Flat.Link Aggregate.Iop.Inner.Link Aggregate.Reader.Link in
theorem digestTail_passes {w : ℕ} (H₁ H₂ : ℕ → E4) {R : OnBits → Prop} (q : ℕ → E2) {k : Prot OnBits}
    (hk : ¬ Doomed (ENNReal.ofReal (63 / 64 : ℚ)) R k) : ¬ Doomed (ENNReal.ofReal (63 / 64 : ℚ)) R (digestTail w H₁ H₂
      (fun b => ∑ x ∈ range (2 ^ (w + 4)), eqv (w + 4) (emb q) x * (H₁ (4 * x + b) * H₂ (4 * x + b))) q k) := by
  refine nd_all half0 half1 fun y => ?_
  let Q (p : ℕ → E4) : E4 := (∑ x ∈ range (2 ^ (w + 6)), eqv (w + 6) p x * H₁ x) * ∑ x ∈ range (2 ^ (w + 6)), eqv (w + 6) p x * H₂ x
  have hQ : MDeg 2 Q := (mdeg_of_aff (aff_ext1 (w + 6) H₁)).mul (mdeg_of_aff (aff_ext1 (w + 6) H₂))
  have hR : Reads (w + 6) Q := fun p p' e => by
    simp only [Q]
    rw [(aff_ext1 (w + 6) H₁).reads p p' e, (aff_ext1 (w + 6) H₂).reads p p' e]
  refine nd_bind (fun s hs => nd_check ?_ hk) (over_live' (eq_live 2) (mdeg_lam hQ y.2) half0 half1 List.nodup_range _ ?_)
  · rw [hs]
    simp only [Q, join_eq]
  · rw [wSum_lam wtEq_emb, wSum_eq (List.Perm.refl _) hR]
    refine congrArg (Fields.lam y.2) (Eq.trans ?_ ((join_leaves w (fun l => H₁ l * H₂ l) (point y.1) q).symm.trans ?_))
    · exact join_congr (fun j hj => by rw [point, dif_pos (show j < 4 from hj)]) _
    rw [join_eq (w + 6)]
    exact sum_congr rfl fun x hx => by simp only [Q, sum_eqv_bits (mem_range.1 hx)]

variable {S : Digested}
open Aggregate.Flat.Link Aggregate.Iop.Inner.Link Aggregate.Reader.Link in
theorem digestLink_passes (h : S.Ok) {o : Sums F G} {z : ℕ → ℕ → W} (ho : S.Summed six four o z) :
    Passes (fun l => OnBlock S.n l z) (S.link o) := by
  have hp := digest_pub h
  obtain ⟨h4, -⟩ := Flat.Link.sizes hp
  refine nd_any (by norm_num) (by norm_num [Iop.pass, eighths]) fun d =>
    nd_grind (by norm_num) (by norm_num [Iop.pass, eighths]) ?_
  let power (f : ℕ → ℕ) : E4 := ∏ t : Fin 10, d.1 t ^ f t
  let H₁ (l : ℕ) : E4 := ∏ t ∈ range 6, point d.1 t ^ S.power six four o l t
  let H₂ (l : ℕ) : E4 := ∏ t ∈ range 4, point d.1 (6 + t) ^ S.power six four o l (6 + t)
  have hH : (fun l => H₁ l * H₂ l) = fun l => power (S.power six four o l) := funext fun l => prod_ten _ _
  have := layers_pass (nr := S.r) (T := nibbles (S.data z) fun l => power (S.power six four o l)) (by omega)
    (layers (S.wide + 4)) 0 (join S.r (fun y => power (o.V y)) (point d.2.1), d.2.2, point d.2.1) ?_
  · rw [layers_sum, zero_add] at this
    refine nd_bind (fun c hc => ?_) this
    have hb := bottomWith_passes (nr := S.r) (w := S.wide) (tail := digestTail S.wide H₁ H₂) (by omega) (by unfold Pub.wide; omega) (S.data z)
      (fun l => H₁ l * H₂ l) (fun q _ hk => digestTail_passes H₁ H₂ q hk) c (by rwa [hH])
    refine nd_bind (R := Bits S.r S.wide (S.data z)) (fun b hb hn => ?_) hb
    exact doomed_ret.1 hn (onBlock_of_bits hp hb)
  · refine (join_eq _ _ _).trans (sum_congr rfl fun i hi => ?_)
    rw [pow_zero, sum_range_one, show ∀ p : ℕ → E4, eqv 0 p 0 = 1 from fun _ => prod_range_zero _, mul_one]
    exact congrArg _ ((prod_congr rfl fun (t : Fin 10) _ => congrArg (d.1 t ^ ·) (ho i (mem_range.1 hi) t t.2)).trans
      (digest_root_eq o z d.1 i).symm)

theorem digestFront_passes (h : S.Ok) {T : ℕ → K} (hT : S.Honest T) :
    Passes (fun o => ∑ y ∈ range (2 ^ (S.n + 13)), o.2 y * algebraMap K E2 (T y) = o.1) S.front := by
  have hp := digest_pub h
  refine nd_bind (fun o ho => nd_bind (fun l hl => booleanLive S.toPub l T hp hl (fun j _ => ?_) fun cs cw => ?_)
    (digestLink_passes h ho)) (digestRingLive six four S _ 8 8 (some 6) six_ok four_ok readF_surj four_surj h
      (by norm_num) (by norm_num) (fun _ e => by cases e; norm_num) (fun j hj => (hT.1.1 j hj).2.2) hT.2.1 hT.1.2).1
  · by_cases hj : j < S.s
    · rw [inSlot_eq S.toPub hj]; exact (hT.1.1 j hj).1
    · rw [show S.bool8.inSlot j = Slot.Each.remap circuit (fun _ _ => 0) fun _ => 0 by simp [Bool8.inSlot, Pub.bool8, hj]]
      exact spare_ok (hT.2.1 j (not_lt.1 hj))
  · refine (onMu_iff S.toPub hp.2.2 _ cs cw).2 (sum_eq_zero fun i hi => mul_eq_zero_of_right _ (sum_eq_zero fun j _ =>
      mul_eq_zero_of_right _ ?_))
    have hi : i < 16 := mem_range.1 hi
    unfold gap
    by_cases hj : j < S.s
    · rw [if_pos hj]
      by_cases h8 : i < 8
      · rw [(hT.1.1 j hj).2.1 ⟨i, h8⟩, point, dif_pos h8, CharTwo.add_self_eq_zero]
      · rw [show 8176 + i = 8184 + (i - 8) by omega, hT.2.2 j hj _ (by omega), point, dif_neg h8]
        exact CharTwo.add_self_eq_zero _
    · rw [if_neg hj, hT.2.1 j (not_lt.1 hj) _ (by omega)]
      simp [Fields.word]

/-! ## One run of the check -/

theorem four_zero : four.read 0 = 0 := by
  simp only [four]
  exact sum_eq_zero fun t _ => mul_eq_zero_of_left Nat.cast_zero _
theorem g_both (step : ℕ → F → F → F → F → F) (m) {J : F → Prop} (h : ∀ k c, J (step k c (readF m) (readF m) 0)) :
    ∀ (ks : List ℕ) (c : F) (d), (ks = [] → J c) →
    Goes y0 (fun o => J o.1.1 ∧ o.1.2 = 0) (bothRounds six four (some 6) step ks ((c, 0), d))
      ((List.range ks.length).flatMap fun _ => [.msg (((Decode.pi six.reads Decode.word).pair (Decode.pi six.reads Decode.word)).pair
        ((Decode.pi four.reads Decode.word).pair (Decode.pi four.reads Decode.word))),
        .draw (Decode.word.pair ((Decode.pi six.draws Decode.word).pair (Decode.pi four.draws Decode.word)))])
  | [], _, _, e => g_ret ⟨e rfl, rfl⟩
  | k :: ks, c, d, _ => by
    rw [List.length_cons, flatMap_const_succ]
    refine g_send ((m, m), 0) ?_
    rw [drawn, Option.elim_some]
    refine g_ground (by norm_num) ?_
    rw [show six.draw (((Decode.pi six.draws Decode.word).pair (Decode.pi four.draws Decode.word)).run fun i => y1 i).1 = 0 from
      drawF_zero fun _ => ⟨_, rfl⟩, show Function.update (0 : ℕ → F) k 0 = 0 from Function.update_eq_self k 0]
    exact g_both step m h ks _ _ fun _ => h k c
theorem g_digits : ∀ (ks : List ℕ) (st : G × (ℕ → G)), (ks = [] → st.1 = 0) →
    Goes y0 (fun o => o.1 = 0) (digitRounds four ks st) ((List.range ks.length).flatMap fun _ =>
      [.msg ((Decode.pi 4 Decode.word).pair (Decode.pi 4 Decode.word)), .draw (Decode.pi 4 Decode.word)])
  | [], _, e => g_ret (e rfl)
  | k :: ks, st, _ => by
    rw [List.length_cons, flatMap_const_succ]
    refine g_send 0 (g_draw (g_digits ks _ fun _ => ?_))
    rw [show ((Decode.pi 4 Decode.word).run fun i => y0 i) = 0 by decide]
    show after _ (four.read 0) (four.read 0) (four.read 0) = 0
    simp [after, four_zero]

theorem g_digestRounds (S : Digested) (t r ρ) :
    Goes y0 (fun o => ∀ y t, o.V y t = 0) (S.rounds six four (some 6) t r ρ) (S.roundSteps six four (some 6)) := by
  have e (a : List Step) : (List.range (S.n + 8)).flatMap (fun _ => a) =
      (List.range (List.range S.n).reverse.length).flatMap (fun _ => a) ++
        (List.range (List.range 8).reverse.length).flatMap fun _ => a := by
    simp only [List.length_reverse, List.length_range, List.range_add, List.flatMap_append, List.flatMap_map]
  unfold Digested.roundSteps Digested.rounds
  dsimp only
  rw [e, List.append_assoc, List.append_assoc]
  refine g_bind (fun a _ => ?_) (g_both _ 0 (J := fun _ => True) (fun _ _ => trivial) _ _ _ fun _ => trivial)
  obtain ⟨m, hm⟩ := readF_surj (-(524091 * (∑ j ∈ range S.s, eqR S.n a.1.2 j) * ∑ m ∈ range 5, S.weight six r a.1.2 0 m) +
    (∑ j ∈ range S.s, eqR S.n a.1.2 j) * ∑ k ∈ range 6, S.weight six r a.1.2 0 (6 + k))
  refine g_bind (fun b hb => g_bind (fun c hc => ?_) (g_digits (List.range 4).reverse _ fun e => absurd e (by decide)))
    (g_both _ m (J := (· = readF m)) (fun _ _ => by simp [after]) _ _ _ fun e => absurd e (by decide))
  have z : ∀ y t, (point (point (0 : Fin (2 ^ S.r) → Fin (six.d + four.d) → Word) y) t).val = 0 := fun y t => by simp [point]
  refine g_send 0 (g_check ?_ (g_check ?_ (g_ret z)))
  · rw [hb.1, hb.2, hm]
    simp [z, Ext.of]
  · simp [z, Ext.of, hc]

theorem g_digestLink (h : S.Ok) {o : Sums F G} (ho : ∀ y t, o.V y t = 0) : Goes y0 (fun _ => True) (S.link o) S.linkSteps := by
  refine g_ground (by norm_num) (g_grind (by norm_num) ?_)
  have e : point (((Decode.pi 10 (WordReading.map quad e4)).pair ((reads e2 S.r).pair (Decode.elem e2))).run fun i => y1 i).2.1 = 0 := by
    funext k
    unfold point
    split
    · refine Eq.trans (congrArg e2 (Prod.ext ?_ ?_)) e2_zero
      · show y0 (1 + (40 + (k * 2 + 0))) = 0
        exact if_neg (by omega)
      · show y0 (1 + (40 + (k * 2 + 1))) = 0
        exact if_neg (by omega)
    · rfl
  simp only [e, ho, pow_zero, prod_const_one, join_zero]
  refine g_bind (fun c hc => ?_) (g_layers (by have := Link.sizes (digest_pub h); omega) _ (fun _ => layers_mem) _ _)
  obtain ⟨a, ρ, p⟩ := c
  obtain ⟨rfl, rfl⟩ : a = 1 ∧ p = 0 := hc
  rw [← List.append_nil (bottomStepsWith _ _ _)]
  refine g_bind (fun _ _ => g_ret trivial) (g_bottomWith _ _ ?_ (fun _ => g_draw ?_) ρ)
  swap
  rw [show point (((reads e2 2).pair (Decode.elem e2)).run fun i => y1 i).1 = 0 from reads_two 2 le_rfl,
    show cat 2 (0 : ℕ → E2) 0 = 0 from funext fun k => ite_self _, ← List.append_nil (List.flatMap _ _)]
  refine g_bind (fun s hs => g_check ?_ (g_ret trivial)) (g_over (fun p c (m : Fin 2 → E2) y =>
    c + p * ∑ i, m i + ∑ i, m i * y ^ ((i : ℕ) + 1)) 0 (by simp) _ List.length_range)
  rw [hs, join_zero, join_zero, join_zero]
  rfl

theorem g_digestFront (h : S.Ok) : Goes y0 (fun o => o.1 = 0) S.front S.steps := by
  rw [Digested.steps, List.append_assoc, List.append_assoc]
  refine g_bind (fun o ho => g_bind (fun l _ => g_bind (fun c hc => ?_) (g_boolean (digest_pub h) l)) (g_digestLink h ho))
    (g_ground (by norm_num) (g_ground (by norm_num) (g_digestRounds S _ _ _)))
  refine g_send 0 (g_check (by simp [hc]) (g_ground (by decide) (g_ret ?_)))
  simp

end Live

open Aggregate.Flat.Live in
theorem digestFrontLive : DigestFrontLive := by
  refine ⟨fun S T h hT => digestFront_passes h hT, fun ⟨⟨n, r, s, _, _, _⟩, rd, mat, _⟩ e ok he => ?_⟩
  have hn : 6 ≤ n := by
    have := ok.1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    omega
  let z (j : ℕ) : ℕ → W := if j < s then Live.slot else e j
  have hz : slotOf n (Flat.Live.tableOf n z) = z := funext fun j => funext fun i => by
    rw [slot_tableOf hn]
    split_ifs with h
    · rfl
    · simp only [z]
      split_ifs
      exacts [(slot_high i (not_lt.1 h)).symm, (he j i (by omega)).symm]
  let S₁ : Digested := ⟨⟨n, r, s, 0, 0, fun _ i => (Live.slot (8176 + i)).toFin⟩, rd, mat, 0⟩
  refine ⟨{ S₁ with shown := fun h v => conv S₁ z h v - err S₁ z h v }, Flat.Live.tableOf n z, rfl, rfl, rfl, rfl,
    rfl, ok, ⟨⟨fun j hj => ?_, fun h v _ => ?_⟩, fun j hj => ?_, fun j hj i hi => ?_⟩, fun j hj => ?_⟩ <;>
    dsimp only [S₁] at * <;> rw [hz]
  · rw [show z j = Live.slot from if_pos hj]
    refine ⟨slot_ok, fun _ => rfl, fun k i => ?_⟩
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, sub_zero, mul_zero, Flat.transform_form]
    refine (sum_eq_zero fun u hu => mul_eq_zero_of_left ?_ _).symm
    beta_reduce
    rw [slot_y k k.2 u (mem_range.1 hu)]
    rfl
  · exact sub_add_cancel _ _
  · rw [show z j = e j from if_neg hj.not_gt]; exact he j
  · rw [show z j = Live.slot from if_pos hj]; exact slot_pad i hi
  · exact if_neg hj.not_gt

open Aggregate.Flat.Live in
theorem digestAccepts : DigestAccepts := by
  intro T x hx hi hc
  have known : ∀ r ∈ [0, 16], ∀ n ∈ [6, 8, 10], ∀ c ∈ [0, 1], (r = 16 → n = 10) →
    ((withDigest 0).systems.lookup ((192 + r + n + c) % 256)).isSome := by decide
  obtain ⟨y, hy⟩ : ∃ y, (withDigest T).systems.lookup x.byte.val = some y := Option.isSome_iff_exists.1 (known _
    (by split_ifs <;> simp) _ (by split_ifs <;> simp) x.small.toNat (by cases x.small <;> simp) fun e => by
      have : ¬ x.rounded := fun h => by simp [h] at e
      simp only [Shown.slots, if_neg this]
      simp only [Shown.rounded, decide_eq_true_eq] at this
      rw [if_neg (by omega), if_neg (by omega)])
  have ok := (digest_ok (T := T) hx hy).1
  have num : ∀ z ∈ (withDigest 0).systems, ((withDigest 0).grinds z.2).length = WordReading.rounds ((withDigest 0).steps z.2) := by
    decide +kernel
  have hm := mem_of_lookup (l := (withDigest 0).systems) hy
  have fine : Fines (y.1 + 13) y.2.2 := by
    rcases List.mem_append.1 hm with h | h <;> obtain ⟨w, hw, e⟩ := List.mem_map.1 h <;> rw [← (Prod.mk.inj e).2]
    exacts [fines w hw, fines w (List.mem_of_mem_drop hw)]
  obtain ⟨π, h⟩ := run_accepts (digest_numbers T) hy (fr := fun y => (x.data T y).front) (digest_follows ringOwes ok)
    (g_digestFront ok) (by have := num _ hm; simp only [withDigest] at this ⊢; exact this) fine x.slots (x.known u0)
  refine (Outer.ends_named digestCore (·.2.hashes) cv (x := (T, x)) (π := π) ⟨fun _ => some u0, u0, rfl, u0, rfl, ?_⟩).imp fun _ h => ⟨π, h⟩
  rw [← eq_true (show (x.verify T π u0).on g0 ≠ none by rwa [Shown.verify, if_pos ⟨hx, hi, hc⟩])]
  exact ends_const _ (· ≠ none) _ _

end Aggregate.Flat
