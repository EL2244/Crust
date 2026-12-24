import Refine.Nilas.Proof.Open
import Refine.Nilas.Proof.Signs.Bytes
/-! # A statement read from its bytes -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

variable {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes}

theorem termsOf_from (c : Bytes) (a : ℕ) : termsOf (c.drop a) =
    if c.length < termsEnd c a then none else some (termsAt c a, termsEnd c a - a) := by
  have g : (c.drop a).getD 16 0 = c.getD (a + 16) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  unfold termsOf termsAt termsEnd
  rw [g, List.length_drop, List.drop_drop, List.drop_drop]
  split_ifs with h1 h2 h2
  · omega
  · rw [show a + 17 + (c.getD (a + 16) 0).val - (a + 17) = (c.getD (a + 16) 0).val by omega,
      show a + 17 + (c.getD (a + 16) 0).val - a = 17 + (c.getD (a + 16) 0).val by omega]
  · rfl
  · omega

/-- What the call gives on the bytes `x`. -/
def Loaded (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) (i : U8) (x : Slice U8)
    (res : core.result.Result party.Statement Abort) : Prop :=
  match termsOf ((bytes x.val).drop (65 + P.T + 1952)) with
  | none => res = .Err .Malformed
  | some (τ, n) =>
    if (bytes x.val).length ≠ 65 + P.T + 1952 + n ∨ ((bytes x.val).getD 64 0).val ≠ P.T then res = .Err .Malformed
    else if fix 64 (bytes x.val) ≠ ans O set P.b (.list L) ∨ fix 32 ((bytes x.val).drop (65 + P.T)) ≠ (aOf O).1 then
      res = .Err .List
    else if ¬ Nilas.SignerSet P.T L ((((bytes x.val).drop 65).take P.T).map Fin.val) i.val then res = .Err .SignerSet
    else if ¬ (τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ L.last) then res = .Err .Terms
    else ∃ st, res = .Ok st ∧ st.party = i ∧ st.bytes.val = x.val

theorem statement_load_spec (grp : list.Group) (i : U8) (x : Slice U8) (hG : GroupIs O grp P L set)
    (hl : x.val.length + 256 ≤ Usize.max) : party.Statement.load grp i x ⦃ res => Loaded O set P L i x res ⦄ := by
  obtain ⟨⟨-, h1, h2, -⟩, -, -, -, -, ht, hN, hlast, hhash, hPT, -, -, -, -, -, hrho, -⟩ := hG
  have eT : grp.list.t.val = P.T := by omega
  have T128 : P.T ≤ 128 := by omega
  have big := usize_big
  have hP : suite.PK_LEN.val = 1952 := by simp [suite.PK_LEN]
  unfold party.Statement.load
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have eb : b.val = 65 + P.T + 1952 := by omega
  apply spec_bind (decode_fields_spec x b hl)
  intro r hr
  have e0 : 65 + P.T + 1952 + 17 ≤ termsEnd (bytes x.val) (65 + P.T + 1952) := Nat.le_add_right _ _
  rw [eb] at hr
  by_cases c0 : x.val.length < termsEnd (bytes x.val) (65 + P.T + 1952)
  · rw [if_pos c0] at hr
    subst hr
    have : Loaded O set P L i x (.Err .Malformed) := by unfold Loaded; rw [termsOf_from, bytes_length, if_pos c0]
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using this
  rw [if_neg c0] at hr
  obtain ⟨τ, e, rfl, he, hτ, -, lτ⟩ := hr
  have post : ∀ res : core.result.Result party.Statement Abort,
      (if x.val.length ≠ e.val ∨ ((bytes x.val).getD 64 0).val ≠ P.T then res = .Err .Malformed
      else if fix 64 (bytes x.val) ≠ ans O set P.b (.list L) ∨ fix 32 ((bytes x.val).drop (65 + P.T)) ≠ (aOf O).1 then
        res = .Err .List
      else if ¬ Nilas.SignerSet P.T L ((((bytes x.val).drop 65).take P.T).map Fin.val) i.val then res = .Err .SignerSet
      else if ¬ ((terms τ).notBefore ≤ (terms τ).notAfter ∧ (terms τ).notAfter ≤ L.last) then res = .Err .Terms
      else ∃ st, res = .Ok st ∧ st.party = i ∧ st.bytes.val = x.val) → Loaded O set P L i x res := by
    intro res h
    unfold Loaded
    rw [termsOf_from, bytes_length, if_neg c0, ← hτ, ← he]
    dsimp only
    rwa [show 65 + P.T + 1952 + (e.val - (65 + P.T + 1952)) = e.val by omega]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
  split
  · exact (spec_ok _).2 (post _ (by rw [if_pos (.inl (by scalar_tac))]))
  have le : x.val.length = e.val := by scalar_tac
  step as ⟨t, ht'⟩
  step as ⟨t', ht''⟩
  have et : ((bytes x.val).getD 64 0).val = t'.val := by rw [bytes_getD (by omega), ht'', ht']; simp
  split
  · exact (spec_ok _).2 (post _ (by rw [if_pos (.inr (by rw [et]; scalar_tac))]))
  have n1 : ¬ (x.val.length ≠ e.val ∨ ((bytes x.val).getD 64 0).val ≠ P.T) := by rw [et]; scalar_tac
  apply spec_bind (digest_at_spec x 0#usize grp.list.hash (by simp; omega))
  intro d hd
  rw [hhash, show (0#usize).val = 0 from rfl, List.drop_zero] at hd
  split
  swap
  · exact (spec_ok _).2 (post _ (by rw [if_neg n1, if_pos (.inl fun c => ‹¬ d = true› (hd.2 c))]))
  step as ⟨a2, ha2⟩
  apply spec_bind (salt_from_spec x a2 (by omega))
  intro ρ hρ
  rw [show a2.val = 65 + P.T by omega] at hρ
  rw [array_ne, bind_tc_ok]
  by_cases eρ : ρ = grp.basis.rho
  swap
  · rw [if_pos (decide_eq_true eρ)]
    exact (spec_ok _).2 (post _ (by rw [if_neg n1, if_pos (.inr fun c => eρ (same_bytes (hρ.trans (c.trans hrho.symm))))]))
  rw [if_neg (by simpa using eρ)]
  have n2 : ¬ (fix 64 (bytes x.val) ≠ ans O set P.b (.list L) ∨ fix 32 ((bytes x.val).drop (65 + P.T)) ≠ (aOf O).1) :=
    not_or.2 ⟨not_not.2 (hd.1 ‹_›), not_not.2 (by rw [← hρ, eρ, hrho])⟩
  step as ⟨a3, ha3⟩
  step as ⟨S, hS, lS⟩
  have eS : (((bytes x.val).drop 65).take P.T).map Fin.val = nats S.val := by
    rw [← map_val_bytes, hS, bytes_slice, show a3.val - 65 = P.T by omega]
  have lS' : (nats S.val).length = P.T := by rw [nats_length]; scalar_tac
  rw [eS] at post
  apply spec_bind (place_of_spec S i)
  rintro o ⟨hnone, -⟩
  rcases o with _ | place
  · exact (spec_ok _).2 (post _ (by rw [if_neg n1, if_neg n2, if_pos fun c => hnone.1 rfl c.2.2.2]))
  have mem : i.val ∈ nats S.val := by by_contra c; cases hnone.2 c
  refine Eq.mpr (congrArg (spec · _) (if_neg (by simp))) ?_
  apply spec_bind (rising_spec grp.list S)
  intro u hu
  rw [hN] at hu
  split
  swap
  · exact (spec_ok _).2 (post _ (by rw [if_neg n1, if_neg n2, if_pos fun c => ‹¬ u = true› (hu.2 ⟨c.2.1, c.2.2.1⟩)]))
  have n3 : ¬ ¬ Nilas.SignerSet P.T L (nats S.val) i.val := not_not.2 ⟨lS', (hu.1 ‹_›).1, (hu.1 ‹_›).2, mem⟩
  apply spec_bind (fit_spec grp.list τ)
  intro f hf
  rw [hlast] at hf
  split
  swap
  · exact (spec_ok _).2 (post _ (by rw [if_neg n1, if_neg n2, if_neg n3, if_pos fun c => ‹¬ f = true› (hf.2 ⟨c.1, c.2, lτ⟩)]))
  step as ⟨v, hv⟩
  exact post _ (by rw [if_neg n1, if_neg n2, if_neg n3, if_neg (not_not.2 ⟨(hf.1 ‹_›).1, (hf.1 ‹_›).2.1⟩)]; exact ⟨_, rfl, rfl, hv⟩)

/-- The string of a vouch, for a signer of it and terms that fit, passes. -/
theorem load_vouch (grp : list.Group) (st : party.Statement) (hG : GroupIs O grp P L set) {S : List ℕ} {t τ}
    (hS : Nilas.SignerSet P.T L S st.party.val) (h1 : τ.notBefore ≤ τ.notAfter) (h2 : τ.notAfter ≤ L.last) (h3 : τ.free.length ≤ 255)
    (e : bytes st.bytes.val = Nilas.Vouch.bytes ⟨ans O set P.b (.list L), S, PK.of (aOf O) t, τ⟩) :
    party.Statement.load grp st.party st.bytes.deref = ok (.Ok st) := by
  have ⟨⟨_, o1, o2, o3, _⟩, _⟩ := hG
  have hT : P.T = L.t := hG.2.2.2.2.2.2.2.2.2.1
  have big := usize_big
  have lk := encode_length (PK.of (aOf O) t)
  have lb : (byteList S).length = P.T := (Signs.byteList_length S).trans hS.1
  have e0 : bytes st.bytes.val = List.ofFn (ans O set P.b (.list L) : Dig) ++ (Nilas.le 1 P.T ++ (byteList S ++
      ((PK.of (aOf O) t).encode ++ τ.bytes))) := by
    rw [e, Nilas.Vouch.bytes, hS.1]; simp only [List.append_assoc]; rfl
  have e1 : (bytes st.bytes.val).drop 64 = Nilas.le 1 P.T ++ (byteList S ++ ((PK.of (aOf O) t).encode ++ τ.bytes)) := by
    rw [e0, List.drop_left' List.length_ofFn]
  have e2 : (bytes st.bytes.val).drop 65 = byteList S ++ ((PK.of (aOf O) t).encode ++ τ.bytes) := by
    rw [show 65 = 64 + 1 from rfl, Witness.drop_add, e1, List.drop_left' (le_len ..)]
  have e3 : (bytes st.bytes.val).drop (65 + P.T) = (PK.of (aOf O) t).encode ++ τ.bytes := by
    rw [Witness.drop_add, e2, List.drop_left' lb]
  have e4 : (bytes st.bytes.val).drop (65 + P.T + 1952) = τ.bytes ++ [] := by
    rw [Witness.drop_add, e3, List.drop_left' lk, List.append_nil]
  have len : (bytes st.bytes.val).length = 65 + P.T + 1952 + τ.bytes.length := by
    rw [e0]; simp only [List.length_append, List.length_ofFn, le_len, lb, lk]; omega
  have lτ := Signs.terms_length τ
  obtain ⟨res, er, h⟩ := spec_imp_exists (statement_load_spec grp st.party st.bytes.deref hG (by
    rw [deref_val, ← bytes_length, len]; omega))
  rw [er]
  simp only [Loaded, deref_val] at h
  rw [e4, Signs.termsOf_bytes [] (by omega) (by omega) h3] at h
  dsimp only at h
  rw [if_neg (not_or.2 ⟨not_not.2 len, not_not.2 (by rw [Witness.getD_drop, e1, Signs.le_one (by omega)]; rfl)⟩),
    if_neg (not_or.2 ⟨not_not.2 (by rw [e0]; exact Witness.fix_append _ _), not_not.2 (by
      rw [e3, PK.encode_form, List.append_assoc]; exact Witness.fix_append _ _)⟩), e2, List.take_left' lb,
    Signs.vals_byteList fun j hj => by have := (hS.2.2.1 j hj).2; omega, if_neg (not_not.2 hS), if_neg (not_not.2 ⟨h1, h2⟩)] at h
  obtain ⟨⟨p, b⟩, rfl, rfl, eb⟩ := h
  obtain rfl : b = st.bytes := alloc.vec.Vec.ext _ _ eb
  rfl

theorem loads (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) : Loads O set P L := by
  refine ⟨fun grp i x => statement_load_spec grp i x, fun X grp x r o request y st hX hG hH ho h1 h2 e => ?_⟩
  have h := finishes O set P L X grp x r request hX hG hH
  rw [e, spec_ok] at h
  obtain ⟨o', ho', hkey, ⟨⟨-, hh, -⟩, -, -, -, hS, -⟩, -, -, -, -, -, h3, -⟩ := hH
  obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
  revert h
  rcases openingsOf P.T (bytes request.val) with _ | ops
  · exact nofun
  dsimp only
  rcases ev : eval (ans O set P.b) (Nilas.finish P (aOf O) ops r) with _ | ⟨k | m, r'⟩
  · exact False.elim
  · exact False.elim
  rintro ⟨-, -, hp, hm⟩
  simp only [Nilas.finish, ho, hkey] at ev
  split at ev
  · cases ev
  rw [eval_bind] at ev
  obtain ⟨got, -, ev⟩ := Option.bind_eq_some_iff.1 ev
  split at ev <;> cases ev
  exact load_vouch grp st hG (hp ▸ hS) h1 h2 h3 (hh ▸ List.append_cancel_left (List.cons.inj (List.cons.inj hm).2).2)

end Refine.Nilas
