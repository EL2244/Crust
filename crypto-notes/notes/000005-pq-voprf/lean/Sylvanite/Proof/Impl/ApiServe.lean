import Sylvanite.Proof.Impl.ApiCommon
import Sylvanite.Proof.Impl.ProtoServe
/-! The second computation of a response: it is BlindEvaluate's own, on the other copy of the key. -/
open Aeneas Aeneas.Std sylvanite_core Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash

theorem Coefs2.unique {q N a b : ℕ} [NeZero N] {l l' : List U64} {v : Fin a → Fin b → Neg (ZMod q) N}
    (h : Coefs2 q N l v) (h' : Coefs2 q N l' v) : l = l' := by
  apply List.ext_getElem (h.len.trans h'.len.symm)
  intro n h1 h2
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hn : n / N < a * b := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h.len ▸ h1)
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hi : n / N / b < a := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
  have e := (h.eq ⟨_, hi⟩ ⟨n / N % b, Nat.mod_lt _ hb⟩).trans (h'.eq ⟨_, hi⟩ ⟨n / N % b, Nat.mod_lt _ hb⟩).symm
  have e := congrFun (congrArg Neg.coeff e) ⟨n % N, Nat.mod_lt _ hN⟩
  simp only [cf, Neg.coeff_ofCoeff, blk, vw, Nat.div_add_mod'] at e
  have r := h.red n h1
  have r' := h'.red n h2
  rw [getElem!_pos l n h1] at e r
  rw [getElem!_pos l' n h2] at e r'
  apply UScalar.eq_of_val_eq
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  rwa [Nat.mod_eq_of_lt r, Nat.mod_eq_of_lt r'] at this

namespace Api

theorem wiped {β} (v : Buf) (k : Result β) :
    (do let (s, _) ← lift v.deref_mut; let _ ← erase.bytes s; k) = k := by
  obtain ⟨y, e, -⟩ := WP.spec_imp_exists (erase_bytes_spec v.slice)
  simp only [lift, bind_tc_ok]
  show (erase.bytes v.slice >>= fun _ => k) = k
  rw [e, bind_tc_ok]

theorem wiped_elements {β} (v) (k : Result β) :
    (do let (s, _) ← lift (alloc.vec.Vec.deref_mut v); let _ ← erase.elements s; k) = k := by
  obtain ⟨y, e, -⟩ := WP.spec_imp_exists (erase_elements_spec v.slice)
  simp only [lift, bind_tc_ok]
  show (erase.elements v.slice >>= fun _ => k) = k
  rw [e, bind_tc_ok]

/-- Decryption with `st` and the response. -/
def tail (cx : params_ctx.Ctx) (kid : Words) (info ct : Str) (u v st : alloc.vec.Vec U64) : Result Buf := do
  let z ← server.decrypt cx st.deref u.deref v.deref
  server.respond cx kid info ct z.deref

/-- After the proof check, both computations are `tail` on the same ciphertext. -/
theorem both (E : Env) {key ck} (hk : E.KeyRep key ck) (info req : Str) :
    (∀ st ek, server.blind_evaluate E.cx ⟨key, st, ek⟩ info req = .ok (.Err .InvalidRequest)) ∨
    ∃ ct u v, (∀ st ek, server.blind_evaluate E.cx ⟨key, st, ek⟩ info req =
        Std.bind (tail E.cx key.kid info ct u v st) fun r => .ok (.Ok r)) ∧
      ∀ (s : api.Server), s.cx = E.cx → s.key.key = key →
        api.Server.again s req info = tail E.cx key.kid info ct u v s.second := by
  have h := E.wf
  obtain ⟨o, eo, h1, -⟩ := WP.spec_imp_exists (verify_request_spec E key hk info req)
  cases o with
  | none => left; intro st ek; simp [server.blind_evaluate, eo]
  | some p =>
  obtain ⟨u, v⟩ := p
  obtain ⟨tag, rq, -, -, hr, -, hu, hv⟩ := h1 u v rfl
  have l := congrArg List.length hr
  rw [length_bytesV, E.reqBytes_eq, length_bytes, List.length_append] at l
  have l' := length_ctWords (P := E.P) rq.ct
  replace l : 8 * ctLen E.P ≤ req.val.length := by rw [l, ← l']; omega
  have l3 := ctLen_le h
  obtain ⟨nw, e1, hnw⟩ := WP.spec_imp_exists (ct_words_spec h)
  have : (8#usize * nw : Result Usize) ⦃ i => i.val = 8 * nw.val ⦄ := by step as ⟨i, hi⟩; exact hi
  obtain ⟨i, e2, hi⟩ := WP.spec_imp_exists this
  have : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) req
      { start := 0#usize, «end» := i } ⦃ s => s.val = req.val.slice 0 i.val ⦄ := by
    step as ⟨s, hs, _⟩; exact hs
  obtain ⟨ct, e3, hct⟩ := WP.spec_imp_exists this
  have pre : bytesV ct.val = bytes (Ct.words (P := E.P) rq.ct) := by
    rw [hct, bytesV_prefix, hr, hi, hnw]
    exact E.take_reqBytes rq
  obtain ⟨o, e4, -, hw⟩ := WP.spec_imp_exists (bytes_to_words_spec' ct)
  obtain ⟨w, rfl, hw'⟩ := hw _ pre
  obtain ⟨o, e5, -, hc⟩ := WP.spec_imp_exists (get_ct_spec h w.deref)
  obtain ⟨u', v', rfl, hu', hv'⟩ := hc rq.ct (by
    rw [deref_val, hw']; exact List.take_of_length_le l'.le)
  obtain rfl : u' = u := alloc.vec.Vec.ext _ _ (hu'.unique hu)
  obtain rfl : v' = v := alloc.vec.Vec.ext _ _ (hv'.unique hv)
  refine .inr ⟨ct, u', v', fun st ek => ?_, fun s hs hkey => ?_⟩
  · simp only [server.blind_evaluate, eo, bind_tc_ok, e1, e2, e3, tail]
    exact (bind_assoc_eq ..).symm
  · simp only [api.Server.again, hs, hkey, bind_tc_ok, e1, e2, e3, e4, e5, tail]
    refine congrArg (Bind.bind (server.decrypt _ _ u'.deref v'.deref)) (funext fun z => ?_)
    refine (congrArg (Bind.bind _) (funext fun r => wiped_elements z (ok r))).trans (bind_pure (m := Result) _)

end Api
end Sylvanite.Impl
