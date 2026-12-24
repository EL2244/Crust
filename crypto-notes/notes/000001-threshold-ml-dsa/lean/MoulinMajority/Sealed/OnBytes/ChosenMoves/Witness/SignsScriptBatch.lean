import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsScriptBatchEarly
/-! # The values of the batch at the new committee -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Shared.Games Moulin.Proof MoulinMajority.Witness MoulinMajority.Witness.More MoulinMajority.Check
open MoulinMajority.ByteMove.Hand (Tri Sit listOf handOf outOf)
open MoulinMajority.ByteMove.Hand.Script (earlyB listOf_eq list_one)
open MoulinMajority.ByteMove.Hand.Third (plainOf plain_of early_of out_eq three)
open MoulinMajority.Linking.Core (Van van_symbols van_cat van_zero)
open Moulin.Engine (nth)

/-- The replies name the first four attempts for the audit. -/
def audits (n : ℕ) : Broadcast Tri := if n = 2 then { audited := range 4 } else {}
theorem tB_one (key : KeyInfo) : (tB key).f = 1 := by simp [Task.f, Setup.f, trio]
theorem new_inj : Set.InjOn Tri.point (new : Finset Sit) := ((trio_ok 2).2 1).1.injOn
theorem new_le (j : Sit) : Tri.point j ≤ 128 := ((trio_ok 2).1 j).2
attribute [local irreducible] batchProgram in
theorem tB_run (key : KeyInfo) (e : ℕ → Affine) (live : ℕ → ℕ) : (tB key).plan.program e live = batchProgram (tB key).row (MoulinMajority.cell true) e 4 live := rfl
/-- The batch passes its commit point on streams whose nonce is 0. -/
theorem batch_on (key : KeyInfo) (home : key.committee = 1) : let t := tB key; let δ : Row → ℕ → Pair := fun _ => 0
    ∃ (T : Table Tri) (N : ℕ) (κ : PrepResult Tri), MoulinMajority.Witness.Calm t T δ audits N ∧ (∀ j ∈ new, Witness.after t j (L t T δ audits N) = .done κ) ∧ (κ.revealed 0).isSome ∧
      (∃ K : ℕ → OutputShares, (∀ j ∈ new, ∀ x, x = .nonce 0 ∨ x = .cross 0 ∨ x = .noise 0 → κ.out j (own' t T δ j) x = curve 1 (K · x) (Tri.point j)) ∧ (∀ k, (K 0 (.cross 0) k).1 = 0) ∧
        (∀ k, (K 0 (.nonce 0) k).1 = 0) ∧ (K 0 (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ ∀ j, (K 0 (.noise 0) (1 + j)).1 = hotOf 0 j) ∧
      (∀ j k, (κ.out j (own' t T δ j) (.nonce 0) k).2 = 0) ∧ ∃ M : ℕ → Vals, ∀ j ∈ new, κ.out j (own' t T δ j) .keyMask = curve 1 M (Tri.point j) := by
  intro t δ
  have k : ByteMove.Hand.Third.Kind t := ⟨key, home, rfl⟩
  have hok := k.ok
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, hplain, hT0⟩ := exists_plain shifts (trio_ok 2) rfl t hok rfl (planned _ (trio_ok 2) _ hok rfl) δ fun n => if n < t.plan.signs then zeroSign n else 0
  have hT : ∀ n < t.plan.signs, Find.totals t (own' t T δ) false n = zeroSign n := fun n hn => by rw [hT0 n (by omega), if_pos hn]
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) :=
    not_bad_of _ hok _ (fun n hn => by rw [hT n hn]; exact zeroSign_ne n) fun c hc => by rw [hT0 _ (by omega), if_neg (by omega)]
  have haud : #(audits 2).audited = t.attempts ∧ (audits 2).audited ⊆ range (2 * t.attempts) :=
    ⟨card_range 4, range_subset_range.2 (show 4 ≤ 2 * 4 by decide)⟩
  obtain ⟨N, κ, -, -, calm, done, -⟩ := batch_early planned (trio_ok 2) rfl t hok (show 0 < 4 by decide) rfl T δ audits haud hb
  have hA := agree_ownOf t T (dithOf t δ)
  obtain ⟨r₂, out, h2, rfl, hsq, below, -, hsem⟩ := pass_sem planned (trio_ok 2) hok rfl hA (replies_true t _ audits (N := N) fun _ => haud) (done _ ByteMove.Hand.Third.first)
  rw [tB_run] at hsem
  obtain ⟨htold, h0, hj, hnx⟩ := zero_out (r := t.row) (live_lt t r₂ (show 0 < 4 by decide)) (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  have hu := zero_u (r := t.row) (live_lt t r₂ (show 0 < 4 by decide)) (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  have seats : ∀ b, ∀ j ∈ t.parties, j ∈ t.holders b := fun b j u => by
    cases b
    · exact (k.dealers j).2 u
    · show j ∈ (if t.receivers = ∅ then t.parties else t.receivers).sort (· ≤ ·)
      rw [if_pos k.new, mem_sort]; exact u
  choose α hα hα0 using fun x k => held_curve_at t (own' t T δ) (trio_ok 2) hok rfl hA seats (out.shared x k)
  have q0 (j k) : ((t.plan.ended t out r₂).out j (own' t T δ j) (.nonce 0) k).2 = 0 := by
    simp only [Plan.ended]
    split_ifs
    · rw [hplain.kept]; rfl
    · rfl
  obtain ⟨c, hc⟩ := Find.points_onCurve (trio_ok 2) hok rfl hA
  obtain ⟨cK, hcK⟩ := lined_entry below r₂ (o := own' t T δ) ⟨c true, fun j u => hc true j (seats true j (mem_sdiff.1 u).1)⟩ 0 0
  refine ⟨T, N, _, calm, done, htold, ⟨fun m x k => (α x k m, 0), fun j u x hx => ?_, fun k => (hα0 _ k).trans (hu k), fun k => (hα0 _ k).trans (hnx k),
    (hα0 _ 0).trans h0, fun j => (hα0 _ _).trans (hj j)⟩, q0, fun m => cK m .keyMask, fun j u => ?_⟩
  · funext k
    have h := hα x k j u
    rw [tB_one] at h
    refine Prod.ext (by rw [vals_curve_fst]; exact h) ?_
    rw [vals_curve_snd]
    simp only [mul_zero, sum_const_zero]
    rcases hx with rfl | rfl | rfl
    · exact q0 j k
    · simp [Plan.ended]
    · simp [Plan.ended]
  · have := congrFun (hcK j (mem_sdiff.2 ⟨u, notMem_empty j⟩)) .keyMask
    simp only [Function.update_of_ne (show Output.keyMask ≠ Output.pad by nofun), Function.update_of_ne (show Output.keyMask ≠ Output.key by nofun), Pi.add_apply,
      Pi.single_eq_of_ne (show Output.keyMask ≠ Output.pad by nofun), add_zero] at this
    rw [this, tB_one]
    simp only [curve, Finset.sum_apply, Pi.smul_apply]
theorem batchPart : BatchPart := fun key v a home hv => by
  obtain ⟨T, N, κ, calm, done, told, ⟨K, hK, rest⟩, q0, M, hM⟩ := batch_on key home
  let t := tB key
  let δ : Row → ℕ → Pair := fun _ => 0
  have k : ByteMove.Hand.Third.Kind t := ⟨key, home, rfl⟩
  have d0 : dithOf t δ = 0 := by funext j; simp [dithOf, δ]
  let B₀ := earlyB t T δ audits
  let own (j : Sit) : OutputShares := Function.update (outOf t (plainOf T) 0 B₀ (fun _ => κ) j) .key (v j)
  have part (j) (u : j ∈ new) (x : Output) (a : x ≠ .key) (b : x ≠ .pad) : own j x = κ.out j (own' t T δ j) x := by
    have := out_eq (B := B₀) (T := T) (δ := δ) (r := audits) (κ := fun _ => κ) k rfl u (done j u)
    rw [d0] at this
    simp only [own, Function.update_of_ne a, this, Pi.add_apply, Pi.single_eq_of_ne b, add_zero]
  let A (m : ℕ) : Vals := a m - M m
  have hA (j) (u : j ∈ new) : own j .key - own j .keyMask = curve 1 A (Tri.point j) := by
    rw [part j u .keyMask nofun nofun, hM j u, show own j .key = v j from Function.update_self .., hv j u]
    simp only [curve, A, smul_sub, Finset.sum_sub_distrib]
  choose F P hF hs hb hk using fun j => batchQ_shape t key ⟨t, []⟩ κ.revealed j
  let B₁ (j : Sit) : Message Tri := (F j).body (own j)
  let got (j : Sit) : Sit → Vals := handOf t (FB key 17) B₁ j false
  have ent (i) (hi : i ∈ new) (j) (u : j ∈ new) : (B₁ i).entry j = codeword 1 (cut (2816, 0) (curve 1 A (Tri.point i))) (Tri.point j) := by
    simp only [B₁, hb]; rw [if_pos (show j ∈ t.parties from u), hA i hi, tB_one]
  have gt (j) (u : j ∈ new) (i) (hi : i ∈ new) : got j i = codeword 1 (cut (2816, 0) (curve 1 A (Tri.point i))) (Tri.point j) := by
    unfold got handOf
    split_ifs with c
    · rw [c, ent j u j u]
    · rw [show FB key 17 = [.batched "load" (false, 2816)] from rfl,
        List.find?_cons_of_pos (by simp [Field.sources, Field.senders, Field.targets, Task.partyList, k.old, Ne.symm c, u, hi])]
      simp only [Option.elim, reduceCtorEq, if_false]
      rw [ent i hi j u]
      exact ((van_symbols _ _ _ _).mono (by simp [Field.piece, Form.span, span, Task.groups, k.f]) (by simp [ceilDiv])).cut.symm
  have fits (j) (u : j ∈ new) : ∃ c, fit Tri.point t.parties t.f (got j) = some c :=
    fit_of_curve (c := fun m => codeword 1 (cut (2816, 0) (A m)) (Tri.point j)) fun i hi => by rw [gt j u i hi, symbols_curve, tB_one]
  choose! c hc using fits
  have c0 (j) (u : j ∈ new) : c j 0 = codeword 1 (cut (2816, 0) (A 0)) (Tri.point j) :=
    spread_own (s := t.parties) new_inj (fun a _ => new_le a) (hc j u) (K := t.parties) subset_rfl (by rw [tB_one]; exact three ▸ (by decide : 1 + 1 ≤ 3)) (2816, 0) A _
      fun i hi => by rw [gt j u i hi, tB_one]
  let tail := loadTail t key ((⟨t, []⟩ : Transcript Tri).reply 4).word κ.revealed
  choose Q hQ hQ' using fun j => Witness.spreadRest_fly t j (2816, 0) (c j) tail
  let B₂ (j : Sit) : Message Tri := (Witness.listSent t j (2816, 0) (c j)).body (own j)
  let l : Sit → Vals := listOf t (FB key 18) B₂
  have ls (i) (hi : i ∈ new) : l i = (B₂ i).entry i := listOf_eq (list_one (f := .echo _ _ _ _ _) (.inr rfl) rfl ((k.olds i).2 hi) (by
    show Van (Form.span (_ ++ if _ then [] else [])) (if i ∈ t.parties then _ else 0)
    rw [ite_self, if_pos (show i ∈ t.parties from hi), List.append_nil]
    exact (van_cat (van_zero (0, 0))).mono (by simp [Form.span, span, Task.groups, t]) (by simp [Form.span, span, ceilDiv])))
  obtain ⟨c₂, h₂⟩ : ∃ c₂, fit Tri.point t.parties t.f l = some c₂ :=
    fit_of_curve (c := fun m => cat (ceilDiv 2816 2, ceilDiv 0 2) (groups 1 (cut (2816, 0) (A 0)) m) ((fun _ => (0 : Vals)) m)) fun i hi => by
      rw [ls i hi, tB_one, ← cat_curve, ← symbols_eq, curve_zero_vals, ← c0 i hi]
      show (if i ∈ t.parties then _ else _) = _
      rw [if_pos hi, tB_one]
  let pool : ReadyBatch := ⟨key, 0, fun n => (cut (2816, 0) (fun k => c₂ (k % (t.f + 1)) (k / (t.f + 1))) n).1,
    fun τ => (κ.revealed τ).map fun x => fun k => ((0 : Vals) (1536 * τ + k)).2 + Common.image 0 (rounded t x 0) k⟩
  let B (n : ℕ) : Sit → Message Tri := if n < 17 then B₀ n else if n = 17 then B₁ else B₂
  let q (n : ℕ) (j : Sit) : PostCommit Tri (Option ReadyBatch) := if n = 0 then .send (F j) (P j) else if n = 1 then .send (Witness.listSent t j (2816, 0) (c j)) fun r l => some <$> Q j r l
    else .done (some pool)
  obtain ⟨hN, early⟩ := early_of k (B := B) (κ := fun _ => κ) calm done ⟨rfl, .inr rfl⟩ fun n u => if_pos u
  obtain rfl : N = 17 := hN
  let U : Sequel := ⟨key, v, plainOf T, B, fun _ => κ, fun n j => Witness.after t j (L t T δ audits n), q, fun _ => pool, fun _ _ => {}, fun _ _ => .fail, ⟨[], 0, fun _ => false⟩⟩
  have ow (j) : U.own j = own j := rfl
  refine ⟨U, rfl, rfl, ⟨home, plain_of k T, fun j _ => PartySteps.after_nil _, fun j u => by dsimp only [U]; exact done j u, fun n u j hj => d0 ▸ early n u j hj, fun j _ => ?_, fun n u j hj => ?_, fun j _ => ⟨rfl, ?_⟩,
    fun n u j hj m f e => ?_, fun n u j hj m f e => ?_⟩, fun j _ => ⟨rfl, rfl, fun _ _ => rfl⟩, fun j u n => ?_, K, fun j u x hx => ?_, rest⟩
  · show (servedW fineTable (batchQ t key ⟨t, []⟩ κ.revealed j)).2 = _
    rw [hF]; rfl
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · refine ⟨F j, P j, rfl, rfl, ?_⟩
      dsimp only
      rw [if_pos (hs j)]
      refine ⟨fun _ => show got j j = (B₁ j).entry j from if_pos rfl, fun r _ => ?_⟩
      show (servedW fineTable (P j r (got j))).2 = _
      rw [hk, fitted_some (hc j hj)]
      show (servedW fineTable (some <$> (Witness.spreadRest t j (2816, 0) 0 (c j) >>= tail))).2 = _
      rw [hQ]; rfl
    · refine ⟨_, _, rfl, rfl, ?_⟩
      dsimp only
      rw [if_neg (by simp [Witness.listSent])]
      refine ⟨fun _ => ls j hj, fun r _ => ?_⟩
      show (servedW fineTable (some <$> Q j r l)).2 = _
      rw [hQ', fitted_some h₂]; rfl
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 told
    show (κ.revealed 0).map _ ≠ none
    rw [hx]; nofun
  · obtain ⟨m', f', e', -, sub⟩ := calm.fly n u j hj
    cases e.symm.trans e'; exact sub
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · obtain ⟨f₀, k₀, e₀, ec⟩ := batchQ_fly t key ⟨t, []⟩ κ.revealed j
      cases (show PartySteps.send (F j) (P j) = _ from e).symm.trans ((hF j).symm.trans e₀)
      exact ec.subset
    · cases (show PartySteps.send (Witness.listSent t j (2816, 0) (c j)) (fun r l => some <$> Q j r l) = _ from e); exact subset_rfl
  · rw [ow, part j u (.nonce 0) nofun nofun]; exact q0 j n
  · rw [ow, part j u x (by rcases hx with rfl | rfl | rfl <;> nofun) (by rcases hx with rfl | rfl | rfl <;> nofun)]; exact hK j u x hx
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
