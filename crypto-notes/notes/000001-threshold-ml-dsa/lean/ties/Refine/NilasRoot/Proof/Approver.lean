import Refine.NilasRoot.Proof.X509
import Refine.Nilas.Proof.List
import Refine.Nilas.Proof.PublicKey
/-! # The approver -/
namespace Refine.NilasRoot
open Aeneas Aeneas.Std Result Common Rust nilas nilas_root Refine.Nilas Classical
open _root_.NilasRoot (Fields Vouched testVouches)

/-! ## A new approver -/

theorem keys_length {x : Bytes} (wf : ListWf x) : ∀ k ∈ (listOf x).1.keys, k.length = if (listOf x).2 = 65 then 1952 else 2592 := by
  intro k hk
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
  have hj' := List.mem_range.1 hj
  have := wf.2.2.2.2.2
  show List.length _ = if (x.getD 0 0).val = 65 then 1952 else 2592
  simp only [List.length_take, List.length_drop]
  generalize (if (x.getD 0 0).val = 65 then 1952 else 2592) = len at this ⊢
  have := Nat.mul_le_mul_right len (Nat.succ_le_of_lt hj')
  rw [Nat.succ_mul, Nat.mul_comm j] at this
  omega

theorem starts (O : Oracles) : Starts O := by
  intro X x p hr
  unfold Approver.new list.List.decode
  simp only [lift, bind_tc_ok]
  apply WP.spec_bind (decode_under_spec hr _ x)
  rintro (v | k) hv
  · obtain ⟨wf, h1, h2, h3, h4, h5, h6⟩ := hv
    have enc := encode_listOf wf
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    apply WP.spec_bind (distinct_decoded wf h1 h2 h4)
    intro b hb
    split
    swap
    · exact (WP.spec_ok _).2 ⟨rfl, fun c => ‹¬ b = true› (hb.2 c.2)⟩
    refine (WP.spec_ok _).2 ⟨⟨wf, hb.1 ‹_›⟩, ⟨⟨wf.2.2.1, wf.2.2.2.1, wf.2.2.2.2.1, ?_, by simp [listOf]⟩, wf.2.1, h2,
      h1.trans enc.symm, keys_length wf, h3, h4, h5, ?_⟩, rfl⟩
    · rw [← h5]; scalar_tac
    · rw [enc, ← list_label, ← to_slice_val suite.LIST]; exact h6
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (WP.spec_ok _).2 ⟨hv.1, fun c => hv.2 c.1⟩

/-! ## The model's test -/

variable {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes}

/-- The model's test of the vouches, on values. -/
theorem test_cases (v : Vouched (stock O set)) (hL : v.L.Ok) (hT : v.L.t = P.T) (hS : v.S.length = P.T)
    (hV : v.vouches.length = P.T) :
    let m := Nilas.formatted Nilas.vouchContext (List.ofFn (ans O set P.b (.list v.L) : Dig) ++ Nilas.le 1 P.T ++ byteList v.S ++
      PK.encode ⟨v.rho, 0, v.t1⟩ ++ v.terms.bytes)
    match (eval (ans O set P.b) (testVouches P (stock O set) v)).join with
    | some f => Rising v.L.n v.S ∧ (v.terms.notBefore ≤ v.terms.notAfter ∧ v.terms.notAfter ≤ v.L.last ∧ v.terms.free.length ≤ 255) ∧
        (¬ ∃ j < P.T, O.verify set (v.L.keys.getD (v.S.getD j 0 - 1) []) m (v.vouches.getD j []) = false) ∧
        f.h = ans O set P.b (.list v.L) ∧ f.rho = v.rho ∧ f.t1 = v.t1 ∧ f.terms = v.terms
    | none => Rising v.L.n v.S → (v.terms.notBefore ≤ v.terms.notAfter ∧ v.terms.notAfter ≤ v.L.last ∧ v.terms.free.length ≤ 255) →
        ∃ j < P.T, O.verify set (v.L.keys.getD (v.S.getD j 0 - 1) []) m (v.vouches.getD j []) = false := by
  intro m
  unfold testVouches
  by_cases h : (v.L.Ok ∧ v.L.t = P.T ∧ v.S.length = P.T ∧ v.S.Pairwise (· < ·) ∧ (∀ j ∈ v.S, 1 ≤ j ∧ j ≤ v.L.n) ∧
      v.vouches.length = P.T) ∧ v.terms.notBefore ≤ v.terms.notAfter ∧ v.terms.notAfter ≤ v.L.last ∧
      v.terms.free.length ≤ 255
  swap
  · rw [dif_neg h]
    exact fun r t => absurd ⟨⟨hL, hT, hS, r.1, r.2, hV⟩, t⟩ h
  rw [dif_pos h]
  have key : ∀ p ∈ v.S, v.L.key p = some (v.L.keys.getD (p - 1) []) := fun p hp => by
    have := h.1.2.2.2.2.1 p hp
    have := hL.2.2.2.2
    rw [Nilas.Committee.key, if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [eval_bind, eval_G, Option.bind_some, eval_bind, eval_mapM _ _ _
    (fun x => O.verify set (v.L.keys.getD (x.1 - 1) []) m x.2 = true) fun x hx => by
      rw [key _ (List.of_mem_zip hx).1, Nilas.Vouch.bytes, hS]; rfl, Option.bind_some, eval_pure, Option.join_some]
  have all : (∀ x ∈ (v.S.zip v.vouches).map fun x => O.verify set (v.L.keys.getD (x.1 - 1) []) m x.2 = true, x) ↔
      ¬ ∃ j < P.T, O.verify set (v.L.keys.getD (v.S.getD j 0 - 1) []) m (v.vouches.getD j []) = false := by
    simp only [List.forall_mem_map, not_exists, not_and, Bool.not_eq_false, List.forall_mem_iff_forall_getElem,
      List.length_zip, hS, hV, Nat.min_self, List.getElem_zip]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [List.getD_eq_getElem v.S 0 (by omega), List.getD_eq_getElem v.vouches [] (by omega)]
  by_cases c : ∃ j < P.T, O.verify set (v.L.keys.getD (v.S.getD j 0 - 1) []) m (v.vouches.getD j []) = false
  · rw [if_neg fun a => all.1 a c]
    exact fun _ _ => c
  · rw [if_pos (all.2 c)]
    exact ⟨⟨h.1.2.2.2.1, h.1.2.2.2.2.1⟩, h.2, c, rfl, rfl, rfl, rfl⟩

/-- The crate's test of a certificate gives the fields that the model's test gives, and refuses if that gives none. -/
theorem check_tested {X : nilas.Ext} (hr : Runs X O) {v : list.List} (hv : ListHolds O set L v) (nd : L.keys.Nodup) (hT : P.T = L.t)
    (c : Slice U8) (hl : c.val.length + 256 ≤ Usize.max) : ∃ r, @certificate.check X v c = ok r ∧
      match tested O set P L (bytes c.val) with
      | some f => ∃ k, r = .Ok k ∧ bytes k.list.val = List.ofFn f.h ∧ bytes k.pk.val = keyBytes f ∧ terms k.terms = f.terms
      | none => ∃ e, r = .Err e := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (checks O set L X v c hr hv hl)
  refine ⟨r, e, ?_⟩
  rw [if_neg (not_not.2 nd)] at h
  generalize bytes c.val = x at h ⊢
  have eE : 1 + L.t + 1952 + 17 + (x.getD (1 + L.t + 1952 + 16) 0).val = termsEnd x (1 + L.t + 1952) := rfl
  have e0 : 1 + L.t + 1952 + 17 ≤ termsEnd x (1 + L.t + 1952) := Nat.le_add_right _ _
  have eτ : (⟨number ((x.drop (1 + L.t + 1952)).take 8), number ((x.drop (1 + L.t + 1960)).take 8),
      (x.drop (1 + L.t + 1969)).take (termsEnd x (1 + L.t + 1952) - (1 + L.t + 1969))⟩ : Nilas.Terms) =
      termsAt x (1 + L.t + 1952) := rfl
  simp only [eE, eτ] at h
  rw [show 1 + L.t + 1969 = 1 + L.t + 1952 + 17 by omega, show 1 + L.t + 1960 = 1 + L.t + 1952 + 8 by omega] at h
  have fold : ∀ a, (number ((x.drop a).take 8) ≤ number ((x.drop (a + 8)).take 8) ∧ number ((x.drop (a + 8)).take 8) ≤ L.last ∧
      ((x.drop (a + 17)).take (termsEnd x a - (a + 17))).length ≤ 255) ↔ (termsAt x a).notBefore ≤ (termsAt x a).notAfter ∧
      (termsAt x a).notAfter ≤ L.last ∧ (termsAt x a).free.length ≤ 255 := fun _ => Iff.rfl
  simp only [tested, vouchedOf, termsOf_drop]
  by_cases c1 : x.length < 1 + L.t + 1952 ∨ (x.getD 0 0).val ≠ L.t
  · rw [if_pos c1] at h; rw [if_neg (by omega)]; exact ⟨_, h⟩
  rw [if_neg c1] at h; rw [if_pos (by omega)]
  by_cases c2 : x.length < termsEnd x (1 + L.t + 1952)
  · rw [if_pos c2] at h ⊢; exact ⟨_, h⟩
  rw [if_neg c2] at h ⊢
  rw [Option.bind_some, show 1 + L.t + 1952 + (termsEnd x (1 + L.t + 1952) - (1 + L.t + 1952)) = termsEnd x (1 + L.t + 1952) by omega]
  by_cases c3 : x.length ≠ termsEnd x (1 + L.t + 1952) + L.t * sigLen set
  · rw [if_pos c3] at h; rw [if_neg c3]; exact ⟨_, h⟩
  rw [if_neg c3] at h; rw [if_pos (not_not.1 c3), Option.bind_some]
  have lk : ((x.drop (1 + L.t)).take 1952).length = 1952 := by simp; omega
  have eh : List.ofFn (ans O set P.b (.list L) : Dig) = List.ofFn (Rust.fixed 64 v.hash.val) := by
    simp only [ans]; rw [← hv.2.2.2.2.2.2.2.2, fix_ofFn]
  have t := test_cases (P := P) (⟨L, ((x.drop 1).take L.t).map Fin.val, fix 32 ((x.drop (1 + L.t)).take 1952),
    fun i => .ofNat 1024 (field 10 (((x.drop (1 + L.t)).take 1952).drop 32) i), termsAt x (1 + L.t + 1952),
    (List.range L.t).map fun j => (x.drop (termsEnd x (1 + L.t + 1952) + sigLen set * j)).take (sigLen set)⟩ :
      Vouched (stock O set)) hv.1 hT.symm (by simp; omega) (by simp [hT])
  simp only [encode_read _ lk, eh, hT] at t
  have ej : ∀ j < L.t, ((List.range L.t).map fun j =>
      (x.drop (termsEnd x (1 + L.t + 1952) + sigLen set * j)).take (sigLen set)).getD j [] =
      (x.drop (termsEnd x (1 + L.t + 1952) + sigLen set * j)).take (sigLen set) := fun j hj => by
    simp [List.getD_eq_getElem?_getD, hj]
  dsimp only
  split
  swap
  · rename_i ho
    rw [ho] at t
    by_cases t1 : Rising L.n (((x.drop 1).take L.t).map Fin.val)
    swap
    · rw [if_pos t1] at h; exact ⟨_, h⟩
    by_cases t2 : (termsAt x (1 + L.t + 1952)).notBefore ≤ (termsAt x (1 + L.t + 1952)).notAfter ∧
      (termsAt x (1 + L.t + 1952)).notAfter ≤ L.last ∧ (termsAt x (1 + L.t + 1952)).free.length ≤ 255
    swap
    · rw [if_neg (not_not.2 t1), if_pos (mt (fold _).1 t2)] at h; exact ⟨_, h⟩
    obtain ⟨j, hj, n⟩ := t t1 t2
    rw [if_neg (not_not.2 t1), if_neg (not_not.2 ((fold _).2 t2)), if_pos ⟨j, hj, ej j hj ▸ n⟩] at h
    exact ⟨_, h⟩
  · rename_i f ho
    rw [ho] at t
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := t
    rw [if_neg (not_not.2 t1), if_neg (not_not.2 ((fold _).2 t2)), if_neg fun ⟨j, hj, n⟩ => t3 ⟨j, hj, (ej j hj).symm ▸ n⟩] at h
    obtain ⟨k, rfl, h1, -, h2, h3⟩ := h
    refine ⟨k, rfl, ?_, ?_, h3.trans t7.symm⟩
    · rw [t4, eh, h1, ofFn_fixed 64 _ v.hash.property]
    · rw [keyBytes, t5, t6, encode_read _ lk, h2]

/-! ## The policy and the two strings -/

@[step] theorem allows_spec (p : Policy) (τ : certificate.Terms) (now : U64) :
    Policy.allows p τ now ⦃ b => b = true ↔ Allows p (terms τ) now.val ⦄ := by
  unfold Policy.allows Allows terms
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have e1 : i.val = max τ.not_before.val now.val := by rw [hi]; simp
  have e2 : j.val = min τ.not_before.val now.val := by rw [hj]; simp
  have e3 : j.val ≤ i.val := by omega
  step as ⟨g, hg⟩
  refine WP.spec_bind (Pₘ := fun (o : Bool) => o = true ↔ ((bytes τ.note.val).length = p.suffix.val.length ∨
    ((bytes p.suffix.val).head? = some 46 ∧ (bytes τ.note.val).length ≤ 253 ∧ _root_.NilasRoot.X509.hostName (bytes τ.note.val)))) ?_ fun o ho => ?_
  · split
    · exact (WP.spec_ok _).2 (iff_of_true rfl (.inl (by rw [bytes_length]; scalar_tac)))
    have nm : (bytes τ.note.val).length ≠ p.suffix.val.length := by rw [bytes_length]; scalar_tac
    split
    swap
    · have e : p.suffix.val = [] := List.length_eq_zero_iff.1 (by scalar_tac)
      exact (WP.spec_ok _).2 ⟨nofun, fun a => a.elim (absurd · nm) fun b => by simp [e] at b⟩
    have l : 0 < p.suffix.val.length := by scalar_tac
    step as ⟨y, hy⟩
    have e : (bytes p.suffix.val).head? = some 46 ↔ y = 46#u8 := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using l)]
      simp only [Option.some.injEq, bytes, List.getElem_map, ← hy]
      exact ⟨fun h => UScalar.eq_of_val_eq (congrArg Fin.val h), fun h => by rw [h]; rfl⟩
    simp only [nm, false_or, e]
    split
    · split
      · refine WP.spec_mono (host_name_spec _ (by simpa [deref_val] using ‹_›)) ?_
        intro b hb
        rw [hb, deref_val]
        exact ⟨fun h => ⟨‹_›, by rw [bytes_length]; scalar_tac, h⟩, fun h => h.2.2⟩
      · exact (WP.spec_ok _).2 ⟨nofun, fun a => by have := a.2.1; rw [bytes_length] at this; clear a; scalar_tac⟩
    · exact (WP.spec_ok _).2 ⟨nofun, fun a => absurd a.1 ‹_›⟩
  split
  swap
  · exact (WP.spec_ok _).2 ⟨nofun, fun a => by have := a.1; clear a ho; scalar_tac⟩
  have h : τ.not_before.val ≤ τ.not_after.val := by clear ho; scalar_tac
  step as ⟨d, hd⟩
  split
  swap
  · exact (WP.spec_ok _).2 ⟨nofun, fun a => by have := a.2.1; clear a ho; scalar_tac⟩
  split
  swap
  · exact (WP.spec_ok _).2 ⟨nofun, fun a => by have := a.2.2.1; have := a.2.2.2.1; clear a ho; scalar_tac⟩
  split
  swap
  · exact (WP.spec_ok _).2 ⟨nofun, fun a => absurd (ho.2 a.2.2.2.2.2) ‹_›⟩
  replace ho := ho.1 ‹_›
  split
  swap
  · exact (WP.spec_ok _).2 ⟨nofun, fun a => by
      have := a.2.2.2.2.1.length_le; simp only [bytes_length] at this; clear a ho; scalar_tac⟩
  have c : τ.not_after.val - τ.not_before.val ≤ p.longest.val ∧ τ.not_before.val - now.val ≤ p.skew.val ∧
      now.val - τ.not_before.val ≤ p.skew.val := by clear ho; scalar_tac
  step as ⟨n, hn⟩
  step as ⟨s, hs⟩
  rw [slice_eq]
  refine (WP.spec_ok _).2 ?_
  rw [decide_eq_true_iff, List.suffix_iff_eq_drop, hs, deref_val, bytes_length, bytes_length, ← bytes_drop, bytes_inj,
    show n.val = τ.note.val.length - p.suffix.val.length by clear ho; scalar_tac]
  exact ⟨fun e => ⟨h, c.1, c.2.1, c.2.2, e.symm, by simpa only [bytes_length] using ho⟩, fun a => a.2.2.2.2.1.symm⟩

theorem frees : Frees :=
  ⟨⟨context_eq, context_reserved, by unfold plain.FLURRY; decide,
    by unfold plain.RANGE_KEYS; decide⟩, free_spec, reserved_spec, allows_spec⟩

theorem passed_spec {X : nilas_root.Ext} (hr : Runs X.toExt O) {a : Approver} (hv : ListHolds O set L a.list)
    (nd : L.keys.Nodup) (hT : P.T = L.t) (c : Slice U8) (hl : c.val.length + 256 ≤ Usize.max) (now : U64) :
    @Approver.passed X a c now ⦃ r => match tested O set P L (bytes c.val) with
      | some f => if Allows a.policy f.terms now.val then ∃ k, r = .Ok k ∧ bytes k.list.val = List.ofFn f.h ∧
          bytes k.pk.val = keyBytes f ∧ terms k.terms = f.terms else r = .Err .Terms
      | none => ∃ e, r = .Err e ∧ @certificate.check X.toExt a.list c = ok (.Err e) ⦄ := by
  obtain ⟨r, e, h⟩ := check_tested hr hv nd hT c hl
  unfold Approver.passed
  rw [e]
  generalize tested O set P L (bytes c.val) = o at h ⊢
  rcases o with _ | f
  · obtain ⟨k, rfl⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (WP.spec_ok _).2 ⟨_, rfl, rfl⟩
  · obtain ⟨k, rfl, h1, h2, h3⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    apply WP.spec_bind (allows_spec a.policy k.terms now)
    intro b hb
    rw [h3] at hb
    split
    · exact (WP.spec_ok _).2 (by rw [if_pos (hb.1 ‹_›)]; exact ⟨k, rfl, h1, h2, h3⟩)
    · exact (WP.spec_ok _).2 (by rw [if_neg fun w => ‹¬ b = true› (hb.2 w)])

theorem approves (hw : Writes O) : Approves O set P L := by
  intro X a c now hr hv nd hT hl
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (passed_spec (P := P) hr hv nd hT c hl now)
  unfold Approver.plain Approver.x509
  rw [e]
  generalize tested O set P L (bytes c.val) = o at h ⊢
  rcases o with _ | f
  · obtain ⟨k, rfl, h⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact ⟨(WP.spec_ok _).2 ⟨_, rfl, h⟩, fun _ _ _ => (WP.spec_ok _).2 ⟨_, rfl, h⟩⟩
  dsimp only at h ⊢
  split at h
  · obtain ⟨k, rfl, h1, h2, h3⟩ := h
    have l1 : k.pk.val.length = 1952 := by rw [← bytes_length, h2, keyBytes, encode_length]
    have l2 : k.terms.note.val.length ≤ 255 := by have := f.fit.2.2; rwa [← h3, terms, bytes_length] at this
    have eb : bytes k.list.val ++ bytes k.pk.val ++ (terms k.terms).bytes = f.bytes := by rw [h1, h2, h3]; rfl
    have := usize_big
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_pos ‹Allows _ _ _›]
    refine ⟨?_, fun root m hm => ?_⟩
    · obtain ⟨s, es, hs⟩ := WP.spec_imp_exists (string_spec k (by omega))
      simp only [es, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨s, rfl, hs.trans eb⟩
    · have w := hw.2.1 X root m k hr hm
      rwa [eb, h1, h2, h3] at w
  · subst h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_neg ‹¬ Allows _ _ _›,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact ⟨(WP.spec_ok _).2 rfl, fun _ _ _ => (WP.spec_ok _).2 rfl⟩

/-- The whole claim, once the X.509 writer's part and the other kinds hold. -/
theorem claim (hw : ∀ O, Writes O) (hk : ∀ O, Kinds O) : Claim :=
  ⟨frees, fun O => ⟨starts O, plainFormat O, ⟨hw O, hk O⟩, fun _ _ _ => approves (hw O)⟩⟩

end Refine.NilasRoot
