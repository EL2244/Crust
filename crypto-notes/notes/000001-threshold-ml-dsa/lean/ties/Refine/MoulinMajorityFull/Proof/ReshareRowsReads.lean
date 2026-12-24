import Refine.MoulinMajorityFull.Proof.ReshareCoin
import Refine.MoulinMajorityFull.Proof.ReshareFields
import Refine.MoulinMajorityFull.Proof.ReshareListReads
import Refine.MoulinMajorityFull.Proof.ReshareLoops
open Common MoulinMajority
open moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem list_fit {ls : List (Party G)} {f : ℕ} (hA : Check.Apart ls f) {lst : Party G → Vals} (s : ℕ × ℕ)
    (hcut : ∀ j ∈ ls, lst j = cut s (lst j)) :
    ((fit G.point ls.toFinset f lst).isSome ↔ Check.Cols G.point ls f s.1 (fun j k => (lst j k).1) ∧
      Check.Cols G.point ls f s.2 (fun j k => (lst j k).2)) ∧
    ∀ c, fit G.point ls.toFinset f lst = some c → ∀ k, (c 0 k).1 = Check.zeroOf G.point ls f (fun j => (lst j k).1) ∧
      (c 0 k).2 = Check.zeroOf G.point ls f (fun j => (lst j k).2) :=
  ⟨Check.fit_cols G.point ls f s hcut, fun _ hfit k => ⟨(fitted_zero_fst hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hfit k).symm,
    (fitted_zero_snd hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hfit k).symm⟩⟩

omit X in
theorem apart_news (hG : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (ht : (Task.reshare S key ρ : MoulinMajority.Task G).Ok) :
    Check.Apart (Task.reshare S key ρ : MoulinMajority.Task G).receiverList (G.f ρ) := by
  have hnew : (Task.reshare S key ρ : MoulinMajority.Task G).receivers = G.members ρ := rfl
  have hmem : ∀ j, j ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList ↔ j ∈ G.members ρ := fun j => by
    rw [← hnew]; exact Finset.mem_sort _
  refine ⟨Finset.sort_nodup _ _, fun a ha b hb e => (hG.2 ρ).1.injOn ((hmem a).1 ha) ((hmem b).1 hb) e,
    fun j _ => (hG.1 j).2, ?_⟩
  have hne : (G.members ρ).Nonempty := ht.2.2.2.2.2
  have hlen : (Task.reshare S key ρ : MoulinMajority.Task G).receiverList.length = (G.members ρ).card := by
    rw [news_length]; rfl
  rcases (hG.2 ρ).2.2 with h | ⟨h3, ht', -⟩
  · exact absurd h hne.ne_empty
  · rw [hlen]; unfold Setup.f; omega

def rowsEcho (t : MoulinMajority.Task G) : MoulinMajority.Field G := .echo "rows" (t.partyList ++ t.receiverList) t.receiverList [(false, 16), (true, 32)]

omit X in
theorem reshare_round5 (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) :
    (Task.reshare S key ρ : MoulinMajority.Task G).rounds.getD 5 [] = [rowsEcho (Task.reshare S key ρ : MoulinMajority.Task G)] := by
  simp [Task.rounds, rowsEcho]

omit X in
theorem rows_from_spec : rows ⦃ v => ∃ c, v.val = [c] ∧ c.from = .All ∧ ∀ (t : MoulinMajority.Task G) n kept, t.receivers ≠ ∅ →
    FieldIs t n kept c (rowsEcho t) ⦄ := by
  unfold rows
  refine spec_bind reshare_elements_spec fun e he => ?_
  refine spec_bind (reshare_field_new_named _ e) fun f ⟨⟨k, nm, en, oe, fr, tt⟩, nd⟩ => ?_
  refine spec_bind (field_between_spec f _ _) fun f1 hf1 => ?_
  simp only [Std.lift, bind_tc_ok, spec_ok]
  refine ⟨f1, rfl, by rw [hf1], fun t n kept hn => ?_⟩
  subst hf1
  refine ⟨rfl, fun h => absurd h hn, ?_, ?_, ?_, ?_, targetParties_zero (k_zero_of_new hn) _, fun _ => nd⟩
  · simpa [routeKind] using k
  · simp [nm, routeName, nameOf]
  · simpa [VecsAre, en] using he
  · simpa [VecsAre, oe, en] using he

theorem rows_reads (hG : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (ht : (Task.reshare S key ρ : MoulinMajority.Task G).Ok)
    (hnp : NewPoints (Task.reshare S key ρ : MoulinMajority.Task G)) {ld : link.received.Received} {n : ℕ} {kept : Bool} {common private' : Bytes}
    (hL : LandedIs ld (.reshare S key ρ) n kept [rowsEcho (.reshare S key ρ)] common private')
    (hc : CommonFits (.reshare S key ρ) [rowsEcho (.reshare S key ρ)] common) (hfrom : ∀ h0, (ld.fields.val[0]'h0).from = .All)
    {lst : Party G → Vals}
    (hlst : ∀ k (hk : k < ((rowsEcho (.reshare S key ρ)).senders (.reshare S key ρ)).length),
      lst (((rowsEcho (.reshare S key ρ)).senders (.reshare S key ρ))[k]) =
      MoulinMajority.unpack ((rowsEcho (.reshare S key ρ)).entry (.reshare S key ρ) ((rowsEcho (.reshare S key ρ)).senders (.reshare S key ρ))[k])
        (pieceAt (fieldForms (·.common (.reshare S key ρ)) [rowsEcho (.reshare S key ρ)] 0) k
          (bytesOf (·.common (.reshare S key ρ)) [rowsEcho (.reshare S key ρ)] 0 common))) :
    ∃ (okOP okNP okOQ okNQ : Prop) (zo zn : Vals),
      AtZero field.Fp.Insts.Moulin_majority_fullFieldScalar Check.IsP ld 0#usize .Old 0#usize 16 (fun k => (zo k).1) okOP ∧
      AtZero field.Fp.Insts.Moulin_majority_fullFieldScalar Check.IsP ld 0#usize .New 0#usize 16 (fun k => (zn k).1) okNP ∧
      AtZero field.Fq.Insts.Moulin_majority_fullFieldScalar Check.IsQ ld 0#usize .Old 1#usize 32 (fun k => (zo k).2) okOQ ∧
      AtZero field.Fq.Insts.Moulin_majority_fullFieldScalar Check.IsQ ld 0#usize .New 1#usize 32 (fun k => (zn k).2) okNQ ∧
      (okOP ∧ okOQ ↔ (fit G.point (Task.reshare S key ρ : MoulinMajority.Task G).parties (Task.reshare S key ρ : MoulinMajority.Task G).f lst).isSome) ∧
      (okNP ∧ okNQ ↔ (fit G.point (Task.reshare S key ρ : MoulinMajority.Task G).receivers (G.f ρ) lst).isSome) ∧
      (∀ c, fit G.point (Task.reshare S key ρ : MoulinMajority.Task G).parties (Task.reshare S key ρ : MoulinMajority.Task G).f lst = some c →
        (∀ k < 16, (c 0 k).1 = (zo k).1) ∧ ∀ k < 32, (c 0 k).2 = (zo k).2) ∧
      (∀ c, fit G.point (Task.reshare S key ρ : MoulinMajority.Task G).receivers (G.f ρ) lst = some c →
        (∀ k < 16, (c 0 k).1 = (zn k).1) ∧ ∀ k < 32, (c 0 k).2 = (zn k).2) := by
  set t : MoulinMajority.Task G := .reshare S key ρ with htdef
  have hAo := Check.apart_olds hG ht
  have hAn := apart_news hG ht
  have hent : ∀ j, (rowsEcho t).entry t j = [(false, 16), (true, 32)] := fun j => by simp [rowsEcho, Field.entry]
  have h0 : (0#usize : Usize).val < ld.fields.val.length := by rw [hL.fields.length_eq]; simp
  have hfr : (ld.fields.val[(0#usize : Usize).val]'h0).from = .All := hfrom h0
  have hsubO : (placesOf t (ld.fields.val[(0#usize : Usize).val]'h0).from).1 ≤ (placesOf t .Old).1 ∧
      (placesOf t .Old).2 ≤ (placesOf t (ld.fields.val[(0#usize : Usize).val]'h0).from).2 := by
    rw [hfr]; simp [placesOf]
  have hsubN : (placesOf t (ld.fields.val[(0#usize : Usize).val]'h0).from).1 ≤ (placesOf t .New).1 ∧
      (placesOf t .New).2 ≤ (placesOf t (ld.fields.val[(0#usize : Usize).val]'h0).from).2 := by
    rw [hfr]; simp [placesOf]
  have hl : (∃ f, [rowsEcho t][(0#usize : Usize).val] = .list f) ∨
      ∃ w a b f m, [rowsEcho t][(0#usize : Usize).val] = .echo w a b f m := .inr ⟨_, _, _, _, _, rfl⟩
  have hrdP : ∀ bs : Bytes, bs.length = Form.size [(false, 16)] → ∀ g (hg : g < (false, 16).2),
      (fun (v : Vals) g => (v g).1) (MoulinMajority.unpack [(false, 16)] bs) g =
        (((Bits.taken (width (false, 16).1) (false, 16).2 bs)[g]'(by simpa using hg)) : ZMod Moulin.P) :=
    fun bs hb g hg => by simp only; rw [Bits.taken_unpack false hb (by simpa using hg)]; rfl
  have hrdQ : ∀ bs : Bytes, bs.length = Form.size [(true, 32)] → ∀ g (hg : g < (true, 32).2),
      (fun (v : Vals) g => (v g).2) (MoulinMajority.unpack [(true, 32)] bs) g =
        (((Bits.taken (width (true, 32).1) (true, 32).2 bs)[g]'(by simpa using hg)) : ZMod q) :=
    fun bs hb g hg => by simp only; rw [Bits.taken_unpack true hb (by simpa using hg)]; rfl
  have hsz : 8 * Form.size ([] ++ (false, 16) :: [(true, 32)]) + 64 ≤ Usize.max := by simp [Form.size, width]; scalar_tac
  have hsz' : 8 * Form.size ([(false, 16)] ++ (true, 32) :: []) + 64 ≤ Usize.max := by simp [Form.size, width]; scalar_tac
  have hOP := at_zero_listed fpLaws (fun _ => rfl) fp_bits (by decide) hG hnp hL hc 0#usize (by simp) hl .Old hsubO
    0#usize (pre := []) (post := [(true, 32)]) (y := (false, 16)) (fun j _ => hent j) rfl rfl hsz (fun v g => (v g).1) hrdP lst hlst
    hAo.2.2.2 (olds_length_le hG hAo.1 hAo.2.1) (by decide) (numL_nodup_fst hAo.1 hAo.2.1 hAo.2.2.1)
  have hOQ := at_zero_listed fqLaws (fun _ => rfl) fq_bits' (by decide) hG hnp hL hc 0#usize (by simp) hl .Old hsubO
    1#usize (pre := [(false, 16)]) (post := []) (y := (true, 32)) (fun j _ => hent j) rfl rfl hsz' (fun v g => (v g).2) hrdQ lst hlst
    hAo.2.2.2 (olds_length_le hG hAo.1 hAo.2.1) (by decide) (numL_nodup_snd hAo.1 hAo.2.1 hAo.2.2.1)
  have hNP := at_zero_listed fpLaws (fun _ => rfl) fp_bits (by decide) hG hnp hL hc 0#usize (by simp) hl .New hsubN
    0#usize (pre := []) (post := [(true, 32)]) (y := (false, 16)) (fun j _ => hent j) rfl rfl hsz (fun v g => (v g).1) hrdP lst hlst
    hAn.2.2.2 (olds_length_le hG hAn.1 hAn.2.1) (by decide) (numL_nodup_fst hAn.1 hAn.2.1 hAn.2.2.1)
  have hNQ := at_zero_listed fqLaws (fun _ => rfl) fq_bits' (by decide) hG hnp hL hc 0#usize (by simp) hl .New hsubN
    1#usize (pre := [(false, 16)]) (post := []) (y := (true, 32)) (fun j _ => hent j) rfl rfl hsz' (fun v g => (v g).2) hrdQ lst hlst
    hAn.2.2.2 (olds_length_le hG hAn.1 hAn.2.1) (by decide) (numL_nodup_snd hAn.1 hAn.2.1 hAn.2.2.1)
  have eP : ∀ j g, g < 16 → ((cut (span (false, 16)) (skip (Form.span []) (lst j))) g).1 = (lst j g).1 :=
    fun j g hg => by simp [cut, skip, span, Form.span, hg]
  have eQ : ∀ j g, g < 32 → ((cut (span (true, 32)) (skip (Form.span [(false, 16)]) (lst j))) g).2 = (lst j g).2 :=
    fun j g hg => by simp [cut, skip, span, Form.span, hg]
  have hcutA : ∀ j ∈ t.partyList ++ t.receiverList, lst j = cut (16, 32) (lst j) := fun j hj => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    have e := hlst k hk
    simp only [hent] at e
    change lst (t.partyList ++ t.receiverList)[k] = _ at e
    rw [e]
    exact Check.unpack_cut _ _
  obtain ⟨fO, vO⟩ := list_fit hAo (16, 32) fun j hj => hcutA j (List.mem_append_left _ hj)
  obtain ⟨fN, vN⟩ := list_fit hAn (16, 32) fun j hj => hcutA j (List.mem_append_right _ hj)
  have eo : t.partyList.toFinset = t.parties := Finset.sort_toFinset _ _
  have en : t.receiverList.toFinset = t.receivers := Finset.sort_toFinset _ _
  rw [eo] at fO vO
  rw [en] at fN vN
  refine ⟨Check.Cols G.point t.partyList t.f 16 fun j g => (lst j g).1, Check.Cols G.point t.receiverList (G.f ρ) 16 fun j g => (lst j g).1,
    Check.Cols G.point t.partyList t.f 32 fun j g => (lst j g).2, Check.Cols G.point t.receiverList (G.f ρ) 32 fun j g => (lst j g).2,
    fun g => (Check.zeroOf G.point t.partyList t.f fun j => (lst j g).1, Check.zeroOf G.point t.partyList t.f fun j => (lst j g).2),
    fun g => (Check.zeroOf G.point t.receiverList (G.f ρ) fun j => (lst j g).1,
      Check.zeroOf G.point t.receiverList (G.f ρ) fun j => (lst j g).2), ?_, ?_, ?_, ?_, fO.symm, fN.symm,
    fun c h => ⟨fun k _ => (vO c h k).1, fun k _ => (vO c h k).2⟩, fun c h => ⟨fun k _ => (vN c h k).1, fun k _ => (vN c h k).2⟩⟩
  · refine AtZero.congr hOP (fun g hg => ?_) (Check.cols_congr _ _ _ _ _ fun j _ g hg => eP j g hg)
    show Check.zeroOf _ _ _ _ = Check.zeroOf _ _ _ _
    congr 1; funext j; exact eP j g hg
  · refine AtZero.congr hNP (fun g hg => ?_) (Check.cols_congr _ _ _ _ _ fun j _ g hg => eP j g hg)
    show Check.zeroOf _ _ _ _ = Check.zeroOf _ _ _ _
    congr 1; funext j; exact eP j g hg
  · refine AtZero.congr hOQ (fun g hg => ?_) (Check.cols_congr _ _ _ _ _ fun j _ g hg => eQ j g hg)
    show Check.zeroOf _ _ _ _ = Check.zeroOf _ _ _ _
    congr 1; funext j; exact eQ j g hg
  · refine AtZero.congr hNQ (fun g hg => ?_) (Check.cols_congr _ _ _ _ _ fun j _ g hg => eQ j g hg)
    show Check.zeroOf _ _ _ _ = Check.zeroOf _ _ _ _
    congr 1; funext j; exact eQ j g hg

end Refine.MoulinMajorityFull
