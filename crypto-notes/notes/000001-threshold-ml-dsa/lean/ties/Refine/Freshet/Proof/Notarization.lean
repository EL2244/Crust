import Refine.Freshet.Proof.Card
import Refine.Freshet.Proof.Puts
import Refine.RangeKeys.Proof.SignerBase
/-! # The test of a notarization, and the challenge -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (branch_ok branch_err residual_err vrange sto sfrom vext aext dext vpush vidx bytes_cut alen)

theorem error_bind {ε α β : Type} (k : ε) (f : α → Except ε β) : Except.error k >>= f = .error k := rfl
theorem arrays_ne {n : Usize} (a b : Std.Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (bytes a.val ≠ bytes b.val)) := by
  rw [array_ne]
  congr 1
  simp only [ne_eq, decide_eq_decide, not_iff_not]
  exact ⟨fun e => by rw [e], fun e => Aeneas.Std.Array.ext _ _ (bytes_inj.1 e)⟩
theorem TableGood.sizes {T : table.Table} (h : TableGood T) : T.terms.note.val.length ≤ 255 ∧ 1 ≤ T.terms.views.val ∧
    1 ≤ T.terms.span.val ∧ T.terms.views.val ≤ 16384 ∧ 1 ≤ (tableOf T).terms.count ∧ (tableOf T).terms.count ≤ 16 ∧
    T.terms.keys.val.length = 1952 * (tableOf T).terms.count ∧
    ∀ p < T.terms.views.val, p / T.terms.span.val < (tableOf T).terms.count := by
  obtain ⟨a, b, -, c, d, e, f⟩ := h.ok.1.sizes h.setting.ok
  obtain ⟨-, g, -, k⟩ := h.ok.1
  exact ⟨by simpa [tableOf, termsOf] using g, a, b, c, d, e, by simpa [tableOf, termsOf] using k, f⟩
/-- The two calls that give the place of the view that a message names. -/
theorem place_of (hw : Wide) {T : table.Table} (hT : TableGood T) (M : Slice U8) :
    (∃ k, T.terms.view_of M = ok (.Err k) ∧ (tableOf T).placeOf (bytes M.val) = .error k) ∨
    ∃ v, T.terms.view_of M = ok (.Ok v) ∧ ((∃ k, T.place v = ok (.Err k) ∧ (tableOf T).placeOf (bytes M.val) = .error k) ∨
      ∃ p, T.place v = ok (.Ok p) ∧ (tableOf T).placeOf (bytes M.val) = .ok p.val ∧ p.val < T.terms.views.val) := by
  obtain ⟨v | k, e, hv⟩ := spec_imp_exists (view_of_spec hw T.terms (by have := hT.sizes.1; unfold Short; omega) M)
  · have e' : (tableOf T).placeOf (bytes M.val) = (tableOf T).place v.val := by
      rw [Table.placeOf, show (tableOf T).terms = termsOf T.terms from rfl, hv.1]; rfl
    obtain ⟨p | k, e1, hp⟩ := spec_imp_exists (table_place_spec hw hT v)
    · exact .inr ⟨v, e, .inr ⟨p, e1, e'.trans hp.1, hp.2⟩⟩
    · exact .inr ⟨v, e, .inl ⟨k, e1, e'.trans hp⟩⟩
  · exact .inl ⟨k, e, by rw [Table.placeOf, show (tableOf T).terms = termsOf T.terms from rfl, show (termsOf T.terms).viewOf _ = _ from hv]; rfl⟩
theorem shift_lt {T : table.Table} (hT : TableGood T) {M : Bytes} {p : ℕ} (h : (tableOf T).placeOf M = .ok p)
    (hp : p < T.terms.views.val) : ((tableOf T).entry p).shift < 8192 := by
  refine (hT.ok.2.2.2.2 p hp fun e => ?_).2.1
  unfold Table.placeOf Table.place at h
  rcases e1 : (tableOf T).terms.viewOf M with k | v <;> rw [e1] at h
  · cases h
  rcases e2 : (tableOf T).terms.place v with k | u <;> simp only [ok_bind, error_bind, e2] at h
  · cases h
  split_ifs at h with c
  cases h
  exact c e
/-- The first 64 bytes of an answer of H. -/
theorem digest_of (a : Std.Array U8 256#usize) {o : Out} (h : bytes a.val = List.ofFn o) :
    nilas.commit.digest_from a.to_slice 0#usize ⦃ r => bytes r.val = take 64 o ⦄ :=
  spec_mono (Refine.RangeKeys.digest_from_spec _ _ (by simp)) fun r hr => by
    rw [hr, to_slice_val, h, take]; generalize List.ofFn o = l; rfl

@[step] theorem challenge_spec [X : Ext] (hX : Runs X O) (hw : Wide) (o : notarization.Opened) {T : table.Table} (hT : TableGood T)
    (h : Short o.message.val) (same : o.n.val = (tableOf T).s.n) : o.challenge T ⦃ r => Gives id challengeOf
      (fun c => ChallengeGood c ∧ c.place.val < T.terms.views.val ∧ c.entry.shift.val < 8192) r ((openedOf o).challenge O (tableOf T)) ⦄ := by
  have big := max_eq hw
  have hP : nilas.suite.PK_LEN.val = 1952 := by unfold nilas.suite.PK_LEN; rfl
  unfold notarization.Opened.challenge Opened.challenge
  rw [arrays_ne, bind_tc_ok]
  by_cases c : (openedOf o).tab ≠ (tableOf T).tab
  · rw [if_pos (by exact decide_eq_true c), if_pos c]
    exact (spec_ok _).2 rfl
  rw [if_neg (by exact fun e => c (of_decide_eq_true e)), if_neg c,
    if_neg (by rw [bne_iff_ne, not_not]; exact UScalar.eq_of_val_eq same), show (openedOf o).message = bytes o.message.deref.val by rw [deref_val]; rfl]
  rcases place_of hw hT o.message.deref with ⟨k, e, hk⟩ | ⟨v, e, ⟨k, e1, hk⟩ | ⟨p, e1, hp, hv⟩⟩
  · simp only [e, hk, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl
  · simp only [e, e1, hk, branch_ok, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl
  simp only [e, e1, hp, branch_ok, bind_tc_ok, lift, to_vec_eq]
  obtain ⟨-, -, z1, -, -, z2, z3, z4⟩ := hT.sizes
  have z5 := z4 _ hv
  unfold Short at h
  step with entry_spec hT p hv as ⟨en, en1, en2⟩
  step as ⟨i, hi⟩
  rw [← hi] at z5
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hP] at ha hb
  step with vrange T.terms.keys a b 1952 (by omega) (by omega) as ⟨k, hk, _⟩
  step with Refine.RangeKeys.key_hash_spec hX.range as ⟨tr, htr⟩
  step with aext 2 ⟨tr.to_slice⟩ (Array.repeat 2#usize 0#u8) (by simp; omega) as ⟨v1, h1, l1⟩
  have l1 : v1.val.length = 66 := by simpa using l1
  step with salted_spec hw o.salt.to_slice o.message.deref (by simp [Short]) (by rw [deref_val]; exact h) as ⟨v2, h2, l2⟩
  have l2 : v2.val.length = 48 + o.message.val.length := by simpa using l2
  step with dext v1 v2 (by omega) as ⟨v3, h3, _⟩
  step with Refine.Nilas.h_spec hX.range.nilas as ⟨a2, h4⟩
  step with digest_of a2 h4 as ⟨mu, hmu⟩
  step with Refine.Nilas.put_polys_spec ⟨mu.to_slice⟩ en.w1.to_slice nilas.suite.K 4#u32 (by simp [Refine.Nilas.rows_val])
    (by simp) (by simp) (by rw [Refine.Nilas.rows_val, to_slice_val]; exact en2)
    (by simp [Refine.Nilas.rows_val]; omega) as ⟨v4, h5⟩
  step with Refine.Nilas.h_spec hX.range.nilas as ⟨a3, h6⟩
  step with digest_of a3 h6 as ⟨ct, hct⟩
  step as ⟨s13, h7, _⟩
  · simp
  step with Refine.Nilas.h_spec hX.range.nilas as ⟨a4, h8⟩
  step with Refine.Nilas.ball_spec a4 as ⟨c', c1, c2, c3⟩
  have e4 : bytes v4.deref.val = bytes mu.val ++ w1Encode ((tableOf T).entry p.val).w1 := by
    rw [deref_val, h5, Refine.Nilas.rows_val, vec_mk_val, to_slice_val, to_slice_val, ← en1]
    exact congrArg _ (Refine.Nilas.packed_w1 en2)
  have e3 : bytes v3.deref.val = take 64 (O.h ((tableOf T).terms.keyFor p.val)) ++
      Nilas.formatted [] ((openedOf o).salt ++ bytes o.message.deref.val) := by
    rw [deref_val, h3, h2, h1, vec_mk_val, to_slice_val, to_slice_val, htr, hk, bytes_cut, ha, hi, List.append_assoc]
    rfl
  have e5 : Rust.fixed 256 a4.val = O.h (take 48 (O.h (bytes v4.deref.val))) := by
    rw [Rust.fixed, h8, fix_ofFn, h7, List.slice_zero_j, bytes_take, to_slice_val, hct, take, List.take_take]
    rfl
  rw [e3] at hmu
  rw [e4] at hct e5
  refine ⟨?_, ⟨en2, fun k => by rw [c3, c2]⟩, hv, ?_⟩
  · simp only [challengeOf, en1, hct, c2, e5, hmu]
    rfl
  · have := shift_lt hT hp hv
    rwa [← en1] at this

@[step] theorem statement_spec (tab : A64) (c M : Slice U8) (h : 65 + c.val.length + M.val.length ≤ Usize.max) :
    notarization.statement tab c M ⦃ r => bytes r.val = statement (bytes tab.val) (bytes c.val) (bytes M.val) ∧
      r.val.length = 65 + c.val.length + M.val.length ⦄ := by
  unfold notarization.statement
  step with vpush as ⟨v, h1, l1⟩
  have l1 : v.val.length = 1 := l1
  simp only [lift, bind_tc_ok]
  step with aext 64 v tab (by omega) as ⟨v2, h2, l2⟩
  step with vext v2 c (by omega) as ⟨v3, h3, l3⟩
  step with vext v3 M (by omega) as ⟨v4, h4, l4⟩
  refine ⟨?_, by omega⟩
  rw [h4, h3, h2, h1]
  unfold members.LOCKED
  rfl

variable [Lock]
theorem claim_parse_spec [X : Ext] (U : Under X O x s) (M b : Slice U8) (h : Short M.val) : notarization.Claim.parse x M b ⦃ r =>
    Gives id claimOf (fun c => AllReduced c.poly.val (s.f + 1) ∧ c.message.val = M.val ∧ c.n.val = s.n) r (readClaim O s (bytes M.val) (bytes b.val)) ⦄ := by
  have big := usize_big
  have z := U.setting.ok.sizes
  have hf := U.setting.f
  unfold notarization.Claim.parse readClaim
  step with claim_len_spec U.setting as ⟨n, hn⟩
  rw [bytes_length, ← hn]
  by_cases c : b.val.length ≠ n.val
  · rw [if_pos (by scalar_tac), if_pos c]
    exact (spec_ok _).2 rfl
  rw [if_neg (by scalar_tac), if_neg c]
  have hl : b.val.length = 64 + 26 * (s.f + 1) := by rw [not_not.1 c, hn]; rfl
  step with Refine.RangeKeys.digest_from_spec b 0#usize (by simp; omega) as ⟨tab, ht⟩
  have ht : bytes tab.val = (bytes b.val).take 64 := ht
  step with label_digest_spec U.runs U.wide tab M h as ⟨dig, hd⟩
  step as ⟨k, hk⟩
  rw [hf] at hk
  apply spec_bind (read_elems b 64#usize k (by simp; omega))
  rintro (_ | l) hr <;> rw [hk] at hr
  · rw [show readElems (bytes b.val) 64 _ = _ from hr]
    exact (spec_ok _).2 rfl
  rw [show readElems (bytes b.val) 64 _ = _ from hr.1]
  dsimp only
  apply spec_bind (sfrom b 64#usize (by simp; omega))
  rintro t ⟨h1, l1⟩
  step with label_salt_spec U.runs U.wide dig t (by simp only [Short, l1]; omega) as ⟨a, ha⟩
  step as ⟨v, hv⟩
  have e := ha (elems l.val) (by
    rw [(readElems_ok.1 hr.1).2, h1, bytes_drop, cut, List.take_of_length_le (by simp; omega)])
  exact ⟨by simp only [claimOf, ht, hd, e, hv]; rfl, hr.2, hv, U.setting.n⟩
@[step] theorem claim_read_spec [X : Ext] (U : Under X O x s) (M b : Slice U8) (h : Short M.val) : notarization.Claim.read x M b ⦃ r =>
    Gives id claimOf (fun c => AllReduced c.poly.val (s.f + 1) ∧ c.message.val = M.val ∧ c.n.val = s.n) r (readClaim O s (bytes M.val) (bytes b.val)) ⦄ :=
  claim_parse_spec U M b h
@[step] theorem claim_body_spec [X : Ext] (U : Under X O x s) (c : notarization.Claim) (i : Usize) (hi : i.val ≤ s.n)
    (hc : AllReduced c.poly.val (s.f + 1)) (h : Short c.message.val) : c.statement i ⦃ r =>
      bytes r.val = (claimOf c).body O i.val ∧ r.val.length ≤ 97 + c.message.val.length ⦄ := by
  have big := max_eq U.wide
  have z := U.setting.ok.2
  unfold Short at h
  unfold notarization.Claim.statement
  simp only [lift, bind_tc_ok]
  step with value_at_spec c.poly.deref i (by rw [deref_val]; exact hc.2) (by unfold q; omega) as ⟨a, a1, a2⟩
  step with label_check_spec U.runs c.dig 0#u8 _ a a1 as ⟨v, h1, l1⟩
  step with statement_spec c.tab v.deref c.message.deref (by simp only [deref_val]; omega) as ⟨r, h2, l2⟩
  simp only [deref_val] at h2 l2 a2
  refine ⟨?_, by omega⟩
  rw [h2, h1, a2, show (UScalar.cast .U8 i).val = i.val by scalar_tac]
  rfl
theorem check_loop_spec [X : Ext] (U : Under X O x s) (m : members.Members) (c : notarization.Claim) (list : Slice U8)
    (who : alloc.vec.Vec Usize) (hc : AllReduced c.poly.val (s.f + 1)) (h : Short c.message.val)
    (hw : signers s s.t (bytes list.val) = some (nats who.val)) :
    notarization.Claim.check_loop ⟨0#usize, who.len⟩ x.n x.f x.t x.slots x.degree x.groups x.bits x.span x.nonce_second x.inverses
      m c list who true ⦃ r => r = true ↔ ∀ j < (nats who.val).length, (membersOf m).Signed O (nats who.val)[j]!
        ((claimOf c).body O (nats who.val)[j]!) (signature s (bytes list.val) j) ⦄ := by
  obtain ⟨w1, w2, w3, w4⟩ := signers_some hw
  rw [nats_length] at w2
  rw [bytes_length] at w4
  unfold notarization.Claim.check_loop
  refine spec_mono (all_loop _ (fun j => (membersOf m).Signed O (nats who.val)[j]! ((claimOf c).body O (nats who.val)[j]!)
    (signature s (bytes list.val) j)) _ _ _ (by simp) ?_ ?_) fun r hr => by simpa using hr
  · intro j it it' g _ hj e
    have hj' : j.val < who.val.length := by simpa using hj
    unfold notarization.Claim.check_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Refine.RangeKeys.vget who rfl hj']
    rcases g with _ | _
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    rw [if_pos rfl, Refine.RangeKeys.nats_get]
    have hi := (w1.2 (who.val[j.val]!).val (by
      rw [← Refine.RangeKeys.nats_get, getElem!_pos _ _ (by simpa using hj')]; exact List.getElem_mem _)).2
    step with claim_body_spec U c _ hi hc h as ⟨v, h1, l1⟩
    step with signature_spec U.setting list j (by omega) (by rw [w4]; unfold Setting.listLen; omega) as ⟨σ, h2⟩
    step with member_verify_spec U.runs U.wide m _ v.deref σ (by rw [deref_val]; unfold Short at h; omega) as ⟨g, hg⟩
    exact ⟨_, rfl, by rw [hg, deref_val, h1, h2]⟩
  · intro it it' g e
    unfold notarization.Claim.check_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
@[step] theorem claim_check_spec [X : Ext] (U : Under X O x s) (m : members.Members) (M b : Slice U8) (h : Short M.val)
    (fit : (membersOf m).Fit s) : notarization.Claim.check x m M b ⦃ r =>
      Gives id openedOf (·.n.val = s.n) r (checkClaim O s (membersOf m) (bytes M.val) (bytes b.val)) ⦄ := by
  obtain ⟨n, en, hn⟩ := spec_imp_exists (claim_len_spec U.setting)
  unfold notarization.Claim.check checkClaim
  simp only [fit_eq U.setting, en, bind_tc_ok, fit, decide_true, if_true]
  rw [bytes_length, ← hn]
  by_cases c : b.val.length < n.val
  · rw [if_pos (by scalar_tac), if_pos c]
    exact (spec_ok _).2 rfl
  rw [if_neg (by scalar_tac), if_neg c]
  apply spec_bind (sto b n (by omega))
  rintro t ⟨ht, -⟩
  apply spec_bind (claim_parse_spec U M t h)
  rw [ht, bytes_take]
  rintro (k | k) hk <;> simp only [Gives, id] at hk
  swap
  · simp only [hk, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl
  obtain ⟨k1, k2, k3, k4⟩ := hk
  simp only [k1, branch_ok, bind_tc_ok]
  apply spec_bind (sfrom b n (by omega))
  rintro l ⟨hl, -⟩
  rw [← bytes_drop, ← hl]
  apply spec_bind (signers_spec U.setting x.t l)
  rw [U.setting.t]
  rintro (_ | who) hw
  · simp only [ok_bind, ← hw]
    exact (spec_ok _).2 rfl
  dsimp only
  apply spec_bind (check_loop_spec U m k l who k2 (k3 ▸ h) hw.symm)
  intro g hg
  simp only [ok_bind, ← hw, Option.map_some, ← hg]
  rcases g with _ | _
  · exact (spec_ok _).2 rfl
  · simp only [if_true, notarization.Claim.accept, bind_tc_ok, spec_ok]
    exact ⟨rfl, k4⟩

theorem notarizations (O : Oracles) (s : Setting) : Notarizations O s := by
  intro X x U
  have big := max_eq U.wide
  refine ⟨fun M b h => ⟨spec_mono (claim_read_spec U M b h) ?_, fun m => claim_check_spec U m M b h, fun tab hb =>
    spec_mono (statement_spec tab b M (by unfold Short at h hb; omega)) fun _ h => h.1⟩, fun c => ⟨(spec_ok _).2 ⟨rfl, rfl⟩,
    fun i hi hc h => spec_mono (claim_body_spec U c i hi hc h) fun _ h => h.1⟩, fun o => ⟨rfl, fun T hT h same =>
    spec_mono (challenge_spec U.runs U.wide o hT h same) ?_⟩⟩
  all_goals rintro (a | k) h
  exacts [⟨h.1, h.2.1, h.2.2.2⟩, h, ⟨h.1, h.2.1⟩, h]

end Refine.Freshet
