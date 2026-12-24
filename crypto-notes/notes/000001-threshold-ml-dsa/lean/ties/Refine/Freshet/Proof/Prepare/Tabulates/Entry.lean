import Refine.Freshet.Proof.Prepare.Tabulates.Base
/-! # The entry of a nonce -/
noncomputable section
namespace Refine.Freshet.Prepare.Tabulate
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (Within modQ modB WordsK)
open Refine.RangeKeys (fq Red AllRed rowsOf Wide Gives Replies A64 Strings vget sget vempty vpush vfill vmut dext aext vext less more times
  yes no party_loop upto_succ one_yes one_no mem_upto upto_get upto_ext owned_get nats_get new_val flat_loop take_succ! set_get! idx_get
  get_mem mem_nats flatMap_const bytes_eq_nil range_cut)
open Refine.RangeKeys.Spec (Vals cut zeros seedBytes padFrom robust)
variable {O : Oracles} {g : Group} {grp : shape.Group}


theorem tabling_entry_spec [X : Ext] (U : At X O grp g) (x : coordinator.Tabling) (hx : TablingGood g x) (v : Usize) (count : U16)
    (began : (checkingOf x.planned.counted.dealt).Began g O) (hv : v.val < (tablingOf x).nonces g) (hc : count.val ≤ 16) :
    x.entry grp v count ⦃ r => bytes r.val = (tablingOf x).entry O g v.val count.val ⦄ := by
  have w := max_eq U.wide
  obtain ⟨m, em, hm'⟩ := spec_imp_exists (tabling_nonces_spec U.wide U.group x hx)
  obtain ⟨hp, -, -, lm, hm, hst⟩ := hx
  obtain ⟨-, p2, p3, p4, hf⟩ := passing_facts hp
  have hC := hp.1
  have hs := U.group.setting
  obtain ⟨-, s2, -, -, -, -, -, -, -, -, -, -, -, -, sb⟩ := hs.ok.sizes
  have ef := hs.f
  have eb := hs.bits
  have v32 : v.val < 2 ^ 32 := by
    have := (hf.sizes hs.ok).2.1
    have : v.val < (shapeOf x.planned.counted.dealt.shape).views := hv.trans_le (min_le_left _ _)
    omega
  obtain ⟨e, he⟩ : ∃ e, e = place g (countedOf x.planned.counted).sorted (nats x.planned.plan.passing.val) v.val := ⟨_, rfl⟩
  obtain ⟨master, hmaster⟩ : ∃ m : ℕ → Bytes, m = fun j => (owned x.masters.val)[(e j).1 - 1]! := ⟨_, rfl⟩
  obtain ⟨term, hterm⟩ : ∃ t : ℕ → Pad g.s.bits, t = fun j => rot (spin O (bytes x.planned.digest.val) v.val j)
    (padFrom g.s.bits ((countedOf x.planned.counted).body g (e j).1 (e j).2) - cover O (bytes x.planned.counted.dealt.sid.val) (e j).1 (e j).2
      ((countedOf x.planned.counted).opening O g (e j).1 (e j).2 (master j)) g.s.bits) := ⟨_, rfl⟩
  have hS : (tablingOf x).entry O g v.val count.val = if ∀ j ≤ g.s.f, master j ≠ [] then
      (steer O g.a.2 v.val (ShortLived.dec (∑ j ∈ Finset.range (g.s.f + 1), term j)) count.val).bytes else [] := by
    subst hterm hmaster he; rfl
  rw [hS]
  unfold coordinator.Tabling.entry coordinator.Tabling.entry_loop
  rw [began_on U hp.1.1 began, bind_tc_ok, if_pos rfl, em, bind_tc_ok, if_neg (by scalar_tac), if_neg (by scalar_tac)]
  obtain ⟨d, ed, hd⟩ := more grp.setting.f (by omega)
  rw [ed, bind_tc_ok]
  apply spec_bind (label_spins_spec U.runs U.wide _ v d (by omega)); rintro spins ⟨ls, hsp⟩
  dsimp only
  let I (k : ℕ) (s : WordsK × Bool) : Prop := Within (2 ^ g.s.bits) 6 s.1.val ∧
    modB g.s.bits 6 s.1.val = ∑ j ∈ Finset.range k, term j ∧ (s.2 = true ↔ ∀ j < k, master j ≠ [])
  apply spec_bind (index_loop _ I (I (g.s.f + 1)) 0#usize spins.len (_, _) (by simp)
    ⟨fun p hp => by rw [Refine.RangeKeys.nat_zero hp]; positivity,
      funext fun p => by rw [modB, Refine.RangeKeys.nat_zero p.isLt]; simp, by simp⟩ ?_ ?_)
  rotate_left
  · rintro j it it' ⟨sum, good⟩ hj e' ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    rw [vec_len_val] at hj
    unfold coordinator.Tabling.entry_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, lift]
    apply spec_bind (place_spec U.wide U.group hf _ _ v j (by rw [deref_val, deref_val]; exact sorted_mono hC.2.2.2.2 p2)
      (by rwa [deref_val]) (by rw [deref_val, ← nats_length]; exact hv) (by omega))
    rintro ⟨i, a⟩ ⟨e1, i1, a1, a2⟩
    rw [deref_val] at i1
    rw [deref_val, deref_val] at e1
    replace e1 : (i.val, a.val) = e j.val := by rw [he]; exact e1
    obtain ⟨u, eu, hu, un⟩ := party_at i (p3 i1)
    have em : bytes (x.masters.val[i.val - 1]!).val = master j.val := by rw [hmaster, ← owned_get]; dsimp only; rw [← e1]
    have lm' := hm _ (get_mem (show i.val - 1 < _ by omega))
    simp only [uncurry_apply_pair, eu, bind_tc_ok, vget x.masters hu (by omega)]
    apply spec_bind (opening_spec U hC i a _ (p2 i1) a1 a2 (by rw [deref_val, Short]; omega)); intro op hop
    apply spec_bind (label_cover_spec U.runs U.wide _ i a _ _ (by rw [Short, Refine.RangeKeys.alen]; decide) (by omega) (by omega))
    rintro pad ⟨c1, c2⟩
    apply spec_bind (body_spec U.wide U.group hC i a (p2 i1) a2); rintro body ⟨b1, b2⟩
    replace b2 := b2.trans (if_neg (not_lt.2 a1))
    apply spec_bind (Refine.Nilas.get_vector_spec body _ _ (by omega) (by omega) (by rw [eb, b2]; simp)); rintro im ⟨m1, m2⟩
    have mi : lot.MINUS.val = 256 := by simp [lot.MINUS]
    apply spec_bind (Refine.Nilas.add_rotated_bits_spec im pad _ _ (by omega) c1 (by omega)); rintro im1 ⟨n1, n2⟩
    obtain ⟨t1, t2⟩ := hsp j.val (by omega)
    simp only [vget spins rfl hj, bind_tc_ok]
    apply spec_bind (Refine.Nilas.add_rotated_bits_spec sum im1 _ _ (by omega) n1 t1); rintro sum1 ⟨u1, u2⟩
    have m3 : modB grp.setting.bits.val 6 im.val = padFrom grp.setting.bits.val (bytes body.val) :=
      funext fun p => by rw [modB, m2 p p.isLt]; rfl
    rw [n2, m3, c2, mi, Refine.RangeKeys.rot_half, t2, to_slice_val, hop, deref_val, em, b1, ← sub_eq_add_neg, eb] at u2
    rw [eb] at u1
    have sum_eq : modB g.s.bits 6 sum1.val = ∑ k ∈ Finset.range (j.val + 1), term k := by
      rw [u2, Finset.sum_range_succ, h2, hterm]; dsimp only; rw [← e1]
    have step : ∀ b : Bool, (b = true ↔ good = true ∧ master j.val ≠ []) → I (j.val + 1) (sum1, b) := fun b hb =>
      ⟨u1, sum_eq, by rw [hb, h3, Nat.forall_lt_succ_right]⟩
    split
    · rw [vempty, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, step _ (by simp [‹good = true›, ← em, bytes_eq_nil])⟩
    · exact (spec_ok _).2 ⟨_, rfl, step _ (by simp [‹¬ good = true›])⟩
  · rintro it it' ⟨sum, good⟩ e' h
    unfold coordinator.Tabling.entry_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, ls, hd, ef] at h⟩
  rintro ⟨sum, good⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [uncurry_apply_pair, Nat.lt_succ_iff, lift, bind_tc_ok] at h3 ⊢
  split
  swap
  · exact (spec_ok _).2 (if_neg fun c => ‹¬ good = true› (h3.2 c)).symm
  apply spec_bind (Refine.Nilas.dec_vector_spec sum _ (by omega) (by rwa [eb])); rintro y ⟨y1, y2⟩
  rw [eb, h2] at y2
  apply spec_bind (steer_entry_spec U.runs hst _ y count y1 hc); rintro en ⟨n1, n2⟩
  refine spec_mono (entry_put_spec U.wide en _ (by simp [Short]) n2) fun r hr => ?_
  rw [hr.1, n1, y2, if_pos (h3.1 ‹_›), show (UScalar.cast .U32 v).val = v.val by scalar_tac, new_val, bytes_nil, List.nil_append]

end Refine.Freshet.Prepare.Tabulate
