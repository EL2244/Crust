import Refine.MoulinMajorityFull.Proof.CheckWeigh
import Refine.MoulinMajorityFull.Proof.PackedCheckBridge
import Refine.MoulinMajorityFull.Proof.PackedCheckLaws
import Refine.MoulinMajorityFull.Proof.PackedCheckListed
import Refine.MoulinMajorityFull.Proof.PackedProgCheckBase
import Refine.MoulinMajorityFull.Proof.QuorumCalls
import MoulinMajority.Proof.Packed.SizeAll
open Common MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset

variable {G : Setup}

theorem tabQ_of_map {l : List U32} {n : ℕ} {f : ℕ → Fq} (ok : ∀ x ∈ l, FqOk x) (h : l.map fqOf = (List.range n).map f) :
    Check.Tab Check.IsQ l n f := by
  have hl : l.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun i hi => ⟨ok _ (List.getElem_mem hi), ?_⟩⟩
  have := congrArg (·[i]?) h
  simpa [hi, hl ▸ hi] using this

theorem coinList_cut (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) {k : ℕ} (hk : k < 3) :
    cut (Form.span (coinForm k)) (coinList t i k o) = coinList t i k o := by
  by_cases h0 : k = 0
  · subst h0
    have hs : Form.span (coinForm 0) = (16, 16) := by decide
    rw [hs]
    set B := narrow (ch t (vals t i o) true 8,
      (wide (skip (0, 2816 * t.candidates + 16) (Packed.points t i o true))).2)
    have hB := congrFun (Check.cut_narrow (ch t (vals t i o) true 8,
      (wide (skip (0, 2816 * t.candidates + 16) (Packed.points t i o true))).2))
    funext j
    simp only [coinList, if_true]
    by_cases hj : j < 16
    · simp only [cut, if_pos hj]
    · have h1 := congrArg Prod.fst (hB (j - 8))
      have h2 := congrArg Prod.snd (hB j)
      simp only [cut] at h1 h2
      rw [if_neg (by omega)] at h1
      rw [if_neg (by omega)] at h2
      simp only [cut, cat, if_neg hj, if_neg (show ¬ j < 8 by omega), Nat.not_lt_zero, if_false, Nat.sub_zero]
      exact Prod.ext h1 h2
  · have hs : Form.span (coinForm k) = (8, 0) := by simp [coinForm, h0, Form.span, span]
    rw [hs]
    simp only [coinList, if_neg h0]
    exact Check.cut_narrow_zero _

theorem narrow_ch_at (t : MoulinMajority.Task G) (v : Dealt) (n : ℕ) (W : Kq) (j : ℕ) :
    narrow (ch t v true n, W) j =
      (if j < 8 then v true (Packed.top t true + n + j) else 0, Moulin.Engine.nth (coordsq W) j) := by
  simp only [narrow, ch, Check.ofCoords, LinearEquiv.apply_symm_apply, nth_eq]
  split_ifs <;> rfl

theorem coin_pack_eq (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) {k : ℕ} (hk : k < 3) {M : ℕ → Moulin.Fp} {Q : ℕ → Fq}
    (hM : ∀ j < 8 * k + 16, M j = vals t i o true (Packed.top t true + j))
    (hQ : k = 0 → ∀ g < 16, Q g = (Packed.points t i o true (2816 * t.candidates + 16 + g)).2) :
    MoulinMajority.pack (coinForm k) (coinVals M Q k) = MoulinMajority.pack (coinForm k) (coinList t i k o) := by
  apply Byte.pack_congr
  · intro j hj
    by_cases h0 : k = 0
    · subst h0
      have hs : (Form.span (coinForm 0)).1 = 16 := by decide
      rw [hs] at hj
      simp only [coinVals, coinList, if_true, cat, Nat.zero_add, narrow_ch_at]
      rw [hM j (by omega)]
      by_cases h4 : j < 8
      · simp [h4]
      · simp only [if_neg h4, if_pos (show j - 8 < 8 by omega)]
        rw [show Packed.top t true + 8 + (j - 8) = Packed.top t true + j by omega]
    · have hs : (Form.span (coinForm k)).1 = 8 := by simp [coinForm, h0, Form.span, span]
      rw [hs] at hj
      simp only [coinVals, coinList, if_neg h0, narrow_ch_at, if_pos hj]
      rw [hM _ (by omega)]
      simp only [Nat.add_assoc]
  · intro j hj
    by_cases h0 : k = 0
    · subst h0
      have hs : (Form.span (coinForm 0)).2 = 16 := by decide
      rw [hs] at hj
      simp only [coinVals, coinList, if_true, cat, Nat.not_lt_zero, if_false, Nat.sub_zero, narrow_ch_at]
      rw [hQ rfl j hj, nth_eq, dif_pos hj]
      simp [wide, skip]
    · have hs : (Form.span (coinForm k)).2 = 0 := by simp [coinForm, h0, Form.span, span]
      rw [hs] at hj; omega

theorem listed_data' [X : MoulinMajority.Rust.Ext] {Self S : Type} {I : prep.Running Self} {line : Self → Line} {p : Role G S}
    {At : ℕ → Self → S → Prop} {t : MoulinMajority.Task G} {i : Party G} {member : Bool} (ht : Ok t)
    (hL : CheckLaws I line p At t i member) {n : ℕ} {x : Self} {s : S} (hx : At n x s) {o : Option link.Link}
    (eo : I.link x = ok o) {v : Dealt} {vq : ℕ → Fq} (hv : member = true → v = vals t i (p.own s))
    (hq : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s) true m).2)
    {own : alloc.vec.Vec field.Fp} {rq : alloc.vec.Vec field.Fq}
    (hown : OkP own ∧ wordsP own = if (member && decide (i ∈ t.signers)) then
      (List.range (ownCount t)).map fun j => keptAt t v (2816 + 256 * t.attempts + j) else [])
    (hrq : OkQ rq ∧ wordsQ rq = if (member && decide (i ∈ t.signers)) then
      ((List.range (count t true).2).map vq).drop ((count t true).2 - 16) else [])
    (k : Usize) (hk : k.val < 3) :
    packed.check.listed_coins o (alloc.vec.Vec.deref own) (alloc.vec.Vec.deref rq) k ⦃ data =>
      ListData member (decide (i ∈ t.dealers)) data (coinForm k.val) (coinList t i k.val (p.own s)) ⦄ ∧
    (i ∈ t.dealers → cut (Form.span (coinForm k.val)) (coinList t i k.val (p.own s)) = coinList t i k.val (p.own s)) := by
  have ub : (2 : ℕ) ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hS := (sizes G t ht).sizes
  have hnew : t.receivers = ∅ := hS.2.2.2.2.2.2.2.2.2
  have hol : t.partyList.length = #t.parties := by simp [Task.partyList]
  have hnews : t.receiverList = [] := by simp [Task.receiverList, hnew]
  have hsub := Finset.card_le_card hS.2.2.2.2.2.2.1
  have hsmall : Small t := by simp only [Small, hnews, List.append_nil]; rw [hol]; omega
  refine ⟨?_, fun hd => coinList_cut t i (p.own s) hk⟩
  obtain ⟨o', eo', hso⟩ := hL.link n x s hx
  rw [eo] at eo'
  have eoo : o = o' := by simpa using eo'
  subst eoo
  cases member
  ·
    cases o with
    | some _ => simp at hso
    | none =>
      unfold packed.check.listed_coins
      exact (spec_ok _).2 rfl
  · cases o with
    | none => simp at hso
    | some L =>
      obtain ⟨c, hc, hcrew, hpl, hseat⟩ := hL.party n x s L hx eo
      have hdl : c.is_dealer L.place ⦃ b => b = decide (i ∈ t.dealers) ⦄ := by
        refine spec_mono (quorum_is_dealer_spec hcrew hsmall L.place) fun b hb => ?_
        rw [hb, ← hseat]
        exact decide_eq_decide.2 (dealersEnd_parties ht.task hpl)
      by_cases hdeal : i ∈ t.dealers
      · have hkeep : i ∈ t.signers := hS.2.2.2.2.2.2.2.1 (List.mem_toFinset.2 hdeal)
        have hw := hown.2
        simp only [Bool.true_and, decide_eq_true hkeep, if_true] at hw
        have hTab : Check.Tab Check.IsP (alloc.vec.Vec.deref own).val (ownCount t)
            (fun j => keptAt t v (2816 + 256 * t.attempts + j)) :=
          Check.tab_of_map (by simpa [Check.deref_val, OkP] using hown.1) (by simpa [Check.deref_val, wordsP] using hw)
        have hwq := hrq.2
        simp only [Bool.true_and, decide_eq_true hkeep, if_true] at hwq
        have hc2 : (count t true).2 = 2816 * t.candidates + 32 := by simp [count]
        have hTabQ : Check.Tab Check.IsQ (alloc.vec.Vec.deref rq).val 16
            (fun g => vq ((count t true).2 - 16 + g)) := by
          refine tabQ_of_map (by simpa [Check.deref_val, OkQ] using hrq.1) ?_
          have e : ((List.range (count t true).2).map vq).drop ((count t true).2 - 16) =
              (List.range 16).map fun g => vq ((count t true).2 - 16 + g) := by
            refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
            simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
          simpa [Check.deref_val, wordsQ, e] using hwq
        have hown8 : 8 * k.val + 16 ≤ ownCount t ∧ 24 ≤ ownCount t := by unfold ownCount; omega
        refine spec_mono (listed_coins_spec hc hdl hTab hTabQ k hk fun _ => hown8) ?_
        rintro data ⟨d, hd1, hd2⟩
        refine ⟨d, hd1, ?_⟩
        rw [hd2, if_pos (decide_eq_true hdeal), if_pos (decide_eq_true hdeal)]
        refine coin_pack_eq t i (p.own s) hk (fun j hj => ?_) (fun h0 g hg => ?_)
        · rw [hv rfl]
          have he : 2816 + 256 * t.attempts + j < (count t true).1 - rest t true := by
            simp only [count, if_true]; unfold ownCount at hown8; omega
          simp only [keptAt, if_pos he, Packed.top, if_true]
          congr 1; omega
        · rw [hq rfl _ (by omega), hc2, show 2816 * t.candidates + 32 - 16 + g = 2816 * t.candidates + 16 + g by omega]
      · unfold packed.check.listed_coins
        simp only [hc, bind_tc_ok]
        step with hdl as ⟨b, hb⟩
        rw [hb, decide_eq_false hdeal]
        have one : ∀ e : alloc.vec.Vec U8, (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [e] (by simp)))).val = [e] :=
          fun _ => rfl
        simp only [Bool.false_eq_true, if_false, bind_tc_ok, Std.lift]
        exact (spec_ok _).2 ⟨_, one _, by simp [alloc.vec.Vec.new]⟩
end Refine.MoulinMajorityFull.Packed
