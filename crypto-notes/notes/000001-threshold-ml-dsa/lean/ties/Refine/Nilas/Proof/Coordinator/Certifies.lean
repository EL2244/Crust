import Refine.Nilas.Proof.Coordinator.Shared
/-! # The coordinator's certificate -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

theorem chunk_joined (n : ℕ) (xs : List Bytes) (h : ∀ x ∈ xs, x.length = n) : (xs.map (·.take n)).flatten = xs.flatten := by
  congr 1
  conv_rhs => rw [← List.map_id xs]
  exact List.map_congr_left fun x hx => List.take_of_length_le (h x hx).le

theorem firstAt_false (S : List ℕ) (f : ℕ → Bool) (k : ℕ) :
    firstAt S (fun j => f j = false) k = ((List.range k).find? f).map (S[·]!) := by
  unfold firstAt
  congr 2
  funext j
  simp

theorem coordinatorCertifies (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) :
    CoordinatorCertifies O set P L := by
  intro X grp x k vs hX hG hk
  have big := usize_big
  have hsmall := hG.small
  have hh := hG.hash
  have same := hk.same hG
  have hL := hG.listHolds
  have hkeys : L.keys.length = L.n := hG.1.2.2.2.2
  obtain ⟨kT, kR, -, kS, kτ, kn, -, -, -, -, kpk, -⟩ := hk
  have hS : x.signers.val.length = P.T := by rw [← nats_length, kS, kT]
  have lpk : x.pk.val.length = 1952 := by rw [← bytes_length, kpk, encode_length]
  have hnote : x.terms.note.val.length ≤ 255 := by rw [← kτ] at kn; simpa [terms] using kn
  have hb : sigLen set ≤ 4627 := by unfold sigLen; split <;> omega
  unfold coordinator.Key.certificate
  rw [same, bind_tc_ok, if_neg Bool.false_ne_true]
  apply spec_bind hL.sig_len
  intro len hlen'
  dsimp only
  rw [← kS, show (if set = 65 then 3309 else 4627) = len.val from hlen'.symm]
  apply after_lengths
  · intro e g he hg
    rw [deref_val] at he
    simp only [residual_eq, spec_ok, he]
    exact ⟨_, rfl, hg⟩
  intro he hl hlen
  rw [deref_val] at he hl
  simp only [he]
  have hm : len.val * vs.val.length ≤ 4627 * 128 := Nat.mul_le_mul (by omega) (by omega)
  have hxs : ∀ y ∈ replies vs, y.length = len.val := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [bytes_length, hlen z hz]
  apply spec_bind (joined_spec vs len (fun z hz => (hlen z hz).ge) (by omega))
  rintro all ⟨la, ha⟩
  rw [chunk_joined _ _ hxs] at ha
  apply spec_bind (statement_spec grp.list _ _ x.terms (by simp only [deref_val]; omega))
  intro v hv
  have ev : bytes v.val = (⟨ans O set P.b (.list L), k.S, PK.of (aOf O) k.t, k.terms⟩ : Nilas.Vouch).bytes := by
    rw [hv, deref_val, deref_val, hh, kpk, kτ, ← byteList_of_nats, ← nats_length x.signers.val, kS]
    rfl
  simp only [lift, bind_tc_ok]
  apply spec_bind (false_vouch_spec hX _ grp.list _ _ _ hL)
  intro r hr
  simp only [deref_val, to_slice_val] at hr
  rw [if_neg (by rw [la, hlen', hl]; omega)] at hr
  have lx : (replies vs).length = k.S.length := by simp [hl, hS, kT]
  have test (j : ℕ) (hj : j < P.T) : (∃ key, (k.S[j]? >>= L.key) = some key ∧ O.verify set key (Nilas.formatted
      Nilas.vouchContext (⟨ans O set P.b (.list L), k.S, PK.of (aOf O) k.t, k.terms⟩ : Nilas.Vouch).bytes) (replies vs)[j]! = true) ↔
      vouchFails O set L suite.VOUCH.val x.signers.val v.val all.val j = false := by
    have hj' : j < k.S.length := by omega
    obtain ⟨r1, r2⟩ := kR.2 _ (List.getElem_mem hj')
    rw [vouchFails, kS, getElem!_pos k.S j hj', if_pos ⟨r1, r2⟩, vouch_label, ev, ha, ← hlen', chunk_flatten _ _ hxs j (by omega),
      getD_bang _ (show j < (replies vs).length by omega), List.getElem?_eq_getElem hj']
    have e : L.key k.S[j] = some (L.keys.getD (k.S[j] - 1) []) := by
      rw [Nilas.Committee.key, if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    simp [e]
  rw [Nilas.KeyState.certificate, if_neg (by simp [lx])]
  dsimp only
  rw [firstBad_eq _ _ _ lx, kT, firstAt_congr k.S test, firstAt_false, ← hS, ← hr]
  rcases r with _ | j
  · simp only [Option.map_none]
    apply spec_bind (head_spec _ _ x.terms (by simp only [deref_val]; omega))
    intro out hout
    have lout : out.val.length ≤ 1 + 128 + 1952 + 17 + 255 := by
      have := congrArg List.length hout
      simp only [bytes_length, List.length_append, deref_val, Nilas.Terms.bytes, terms, Nilas.le, List.length_ofFn] at this
      omega
    apply spec_bind (extend_spec out _ (by simp only [deref_val]; omega))
    intro o ho
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho, bytes_append, hout, deref_val, deref_val, deref_val, ha, kpk, kτ, ← byteList_of_nats, ← nats_length x.signers.val, kS]
    rfl
  · have hj : j.val < x.signers.val.length := by simpa using List.mem_of_find?_eq_some hr.symm
    simp only [Option.map_some]
    apply spec_bind (vec_at x.signers j hj)
    rintro p rfl
    simp only [blame_eq, bind_tc_ok, spec_ok]
    exact refuses_blame (by rw [← kS, nats_at _ hj, getElem!_pos x.signers.val _ hj]) rfl

end Refine.Nilas
