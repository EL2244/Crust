import Refine.Freshet.Proof.Table
import Refine.Freshet.Proof.Members
/-! # card.rs -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (bytes_get bytes_cut cut_length cut_get sidx vidx srange vrange sfrom sto vext aext dext vpush slice_eq_cut
  nats_get sget vget alen)
open Refine.Nilas (branch_ok branch_err residual_eq)

@[step] theorem salted_spec (hw : Wide) (a M : Slice U8) (h : Short a.val) (h' : Short M.val) :
    card.salted a M ⦃ r => bytes r.val = bytes a.val ++ bytes M.val ∧ r.val.length = a.val.length + M.val.length ⦄ := by
  have w := max_eq hw
  unfold Short at h h'
  unfold card.salted
  step as ⟨o, ho⟩
  step with vext as ⟨r, hr, lr⟩
  rw [hr, lr, ho]
  exact ⟨rfl, rfl⟩
@[step] theorem front_spec (hw : Wide) (tab : A64) (τ : table.Terms) (h : τ.note.val.length + τ.keys.val.length < 2 ^ 61) :
    card.front tab τ ⦃ r => bytes r.val = bytes tab.val ++ (termsOf τ).bytes ∧
      r.val.length = 79 + τ.note.val.length + τ.keys.val.length ⦄ := by
  have w := max_eq hw
  unfold card.front
  simp only [lift, bind_tc_ok]
  step as ⟨o, ho⟩
  have lo : o.val.length = 64 := by rw [ho]; exact alen tab
  step with terms_encode_spec hw τ (by unfold Short; omega) (by unfold Short; omega) as ⟨v, hv, lv⟩
  step with dext as ⟨r, hr, lr⟩
  exact ⟨by rw [hr, hv, ho, to_slice_val], by omega⟩
@[step] theorem vouch_body_spec (hw : Wide) (m : members.Members) (tab : A64) (τ : table.Terms)
    (h : τ.note.val.length + τ.keys.val.length < 2 ^ 61) : card.statement m tab τ ⦃ r =>
      bytes r.val = vouchBody (membersOf m) (bytes tab.val) (termsOf τ) ∧ r.val.length = 144 + τ.note.val.length + τ.keys.val.length ⦄ := by
  have w := max_eq hw
  unfold card.statement
  simp only [lift, bind_tc_ok]
  step with vpush as ⟨o, ho, lo⟩
  step with put_array as ⟨o1, ho1, lo1⟩
  step with front_spec hw tab τ h as ⟨v, hv, lv⟩
  step with dext as ⟨r, hr, lr⟩
  refine ⟨?_, by simp at lo; omega⟩
  rw [hr, hv, ho1, ho, ← List.append_assoc]
  unfold members.VOUCH
  rfl

theorem card_parse_spec (hw : Wide) (h : SettingIs x s) (b : Slice U8) (hb : Short b.val) : card.Carded.parse x b ⦃ r =>
    Gives id (fun y => (cardedOf y.1, y.2.val)) (fun y => CardedGood s y.1 ∧ y.2.val ≤ b.val.length) r (readCard s (bytes b.val)) ⦄ := by
  unfold card.Carded.parse readCard
  step with terms_decode_spec hw h b 64#usize hb as ⟨r, hr⟩
  rcases r with ⟨τ, a⟩ | k
  swap
  · rw [show readTerms s (bytes b.val) 64 = _ from hr]
    simp only [branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 rfl
  obtain ⟨h1, h2, h3, h4⟩ := hr
  rw [show readTerms s (bytes b.val) 64 = _ from h1, ok_bind]
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair] at h2 h3 h4 ⊢
  step as ⟨r1, hr1⟩
  by_cases d : (termsOf τ).Expand
  swap
  · rw [if_neg d] at hr1
    simp only [hr1, branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 (if_neg d)
  rw [if_pos d] at hr1
  obtain ⟨keys, rfl, hk⟩ := hr1
  simp only [branch_ok, bind_tc_ok]
  step with Refine.RangeKeys.digest_from_spec as ⟨tab, htab⟩
  exact ⟨by simp only [if_pos d, cardedOf, htab]; rfl, ⟨h2, hk⟩, h4⟩
theorem card_read_spec (hw : Wide) (h : SettingIs x s) (b : Slice U8) (hb : Short b.val) : card.Carded.read x b ⦃ r =>
    Gives id (fun y => (cardedOf y.1, y.2.val)) (fun y => CardedGood s y.1 ∧ y.2.val ≤ b.val.length) r (readCard s (bytes b.val)) ⦄ :=
  card_parse_spec hw h b hb
theorem CardedGood.short {k : card.Carded} (h : CardedGood s k) (hs : s.Ok) :
    k.terms.note.val.length ≤ 255 ∧ k.terms.keys.val.length ≤ 31232 := by
  have a := (h.1.sizes hs).2.2.2.2.2.1
  have b := h.1.2.2.2
  have c := h.1.2.1
  generalize (termsOf k.terms).count = n at a b
  simp only [termsOf, bytes_length] at b c
  omega
theorem card_check_spec [X : Ext] (U : Under X O x s) (m : members.Members) (count : Usize) (b : Slice U8) (hb : Short b.val)
    (fit : (membersOf m).Fit s) : card.Carded.check x m count b ⦃ r =>
      Gives id cardedOf (CardedGood s) r (checkCard O s (membersOf m) count.val (bytes b.val)) ⦄ := by
  unfold card.Carded.check checkCard
  step with card_parse_spec U.wide U.setting b hb as ⟨r, hr⟩
  rcases r with ⟨k, a⟩ | k
  swap
  · rw [show readCard s (bytes b.val) = _ from hr]
    simp only [branch_err, bind_tc_ok, residual_eq]
    exact (spec_ok _).2 rfl
  obtain ⟨h1, h2, h3⟩ := hr
  rw [show readCard s (bytes b.val) = _ from h1, ok_bind]
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair] at h2 h3 ⊢
  obtain ⟨l1, l2⟩ := h2.short U.setting.ok
  step with vouch_body_spec U.wide m k.tab k.terms (by omega) as ⟨v, hv, lv⟩
  step as ⟨u, hu, lu⟩
  step with member_check_spec U m v.deref count u (by rw [deref_val]; omega) as ⟨c, hc⟩
  rw [deref_val, hv, hu, bytes_drop, and_iff_right fit] at hc
  split
  · exact (spec_ok _).2 ⟨if_pos (hc.1 ‹_›), h2⟩
  · exact (spec_ok _).2 (if_neg (mt hc.2 ‹_›))
theorem card_verify_spec (hw : Wide) (hs : s.Ok) (k : card.Carded) (M fin : Slice U8) (h : CardedGood s k) (hM : Short M.val) :
    k.verify M fin ⦃ b => b = true ↔ (cardedOf k).Takes Stock (bytes M.val) (bytes fin.val) ⦄ := by
  obtain ⟨l1, l2⟩ := h.short hs
  obtain ⟨-, s1, -, -, -, -, s2⟩ := h.1.sizes hs
  have salt : SALT_LEN = 48#usize := by unfold SALT_LEN; rfl
  unfold card.Carded.verify Carded.Takes
  rw [show (cardedOf k).terms = termsOf k.terms from rfl, bytes_length]
  step with view_of_spec hw k.terms (by unfold Short; omega) M as ⟨r, hr⟩
  rcases r with v | e
  swap
  · rw [show (termsOf k.terms).viewOf _ = _ from hr]
    simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨by simp, fun ⟨_, c, _⟩ => by cases c⟩
  rw [show (termsOf k.terms).viewOf _ = _ from hr.1, ok_bind]
  dsimp only
  step with terms_place as ⟨r1, hr1⟩
  rcases r1 with p | e
  swap
  · rw [show (termsOf k.terms).place _ = _ from hr1]
    exact (spec_ok _).2 ⟨by simp, fun ⟨_, c, _⟩ => by cases c⟩
  rw [show (termsOf k.terms).place _ = _ from hr1.1]
  have lp := s2 p.val hr1.2
  simp only [Except.ok.injEq, exists_eq_left', salt]
  have fl : FINAL_LEN ⦃ r => r.val = 3357 ⦄ := by
    unfold FINAL_LEN
    rw [salt, show nilas.suite.SIG_LEN = 3309#usize by unfold nilas.suite.SIG_LEN; rfl]
    step*
  step with fl as ⟨n, hn⟩
  split
  swap
  · exact (spec_ok _).2 ⟨by simp, fun c => by scalar_tac⟩
  have lf : fin.val.length = 3357 := by scalar_tac
  have s1' : 1 ≤ k.terms.span.val := s1
  step as ⟨j, hj⟩
  have lj : j.val < k.keys.val.length := by rw [h.2.1, hj]; exact lp
  step with alloc.vec.Vec.index_usize_spec as ⟨key, hkey⟩
  obtain ⟨k1, k2⟩ := h.2.2 j.val key (by rw [hkey]; exact List.getElem?_eq_getElem lj)
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha, la⟩
  step with salted_spec hw a M (by unfold Short; scalar_tac) hM as ⟨u, hu, lu⟩
  step as ⟨σ, hσ, lσ⟩
  refine spec_mono (Refine.Mldsa.public_verify_spec key _ u.deref σ k2) fun b hb => ?_
  rw [hb, k1, deref_val, hu, ha, hσ, Refine.RangeKeys.slice_zero, bytes_take, bytes_drop, hj, and_iff_right lf]
  rfl

theorem cards (O : Oracles) (s : Setting) : Cards O s := fun _ U =>
  ⟨fun b h => ⟨spec_mono (card_read_spec U.wide U.setting b h) fun r hr => by cases r; exacts [⟨hr.1, hr.2.1⟩, hr],
      fun m count => card_check_spec U m count b h⟩,
    card_verify_spec U.wide U.setting.ok,
    fun m tab τ h => ⟨spec_mono (front_spec U.wide tab τ h) fun _ hr => hr.1, spec_mono (vouch_body_spec U.wide m tab τ h) fun _ hr => hr.1⟩,
    fun a M h h' => spec_mono (salted_spec U.wide a M h h') fun _ hr => hr.1⟩

end Refine.Freshet
