import Refine.NilasRoot.Witness.Signs
import Refine.Nilas.Witness.HostSignsProof
/-! # The proof that an honest run under a root signs with positive chance -/
noncomputable section
namespace Refine.NilasRoot.Code
open Aeneas Aeneas.Std Result Common Rust nilas nilas_root MeasureTheory Refine.Nilas Refine.Nilas.Code ShortLived.Witness Classical
open _root_.NilasRoot (certContext)
open Fips204 (verifyInternal ml65 xofOf encodeSig)
set_option maxRecDepth 10000
variable {Y : Setting} {G : Stream} {Λ : Layout} (S : Stock Y G Λ) (t : Tables Y none₀)

theorem serve_leaf (C : Outside Y) (O : Oracles) (i) {α : Type} (p : Prog (Nilas.Code.Move Y) Nilas.Code.Move.Reply α)
    (s : State keyed) : Common.fixed t ((p.via fun x => call (R := Move.Reply) (Move.leaf x)).serve (host (plainFace Y) C O i) s) =
      (Common.fixed t.nilas (p.serve (Nilas.Code.host C.X O) s.leaf)).map fun r => (r.1, { s with leaf := r.2 }) := by
  induction p generalizing s with
  | ret x => exact (PMF.pure_map (fun r : α × Nilas.Code.State => (r.1, { s with leaf := r.2 })) (x, s.leaf)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show Common.fixed t (Prog.bind (host (plainFace Y) C O i (.leaf x) s) _) = PMF.map _ (Common.fixed t.nilas (Prog.bind _ _))
    rw [Nilas.Code.fixed_bind, Nilas.Code.fixed_bind, host, fixed_map, fixed_look, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 _)

/-- The message to the root, its signature, and the test of this signature as a program. -/
abbrev toRoot (g : Y.Table) (a : Rho × Mat) (z z' : Bytes) (d : Ends) : Bytes :=
  Nilas.formatted certContext (plainString (g (.list ⟨2, 2, 0, [z, z']⟩)) a d.1)
def rootTest (a : Rho × Mat) (z z' : Bytes) (d : Ends) : Nilas.Code Bytes Y.row.b Prop := do
  let h ← Nilas.G (.list ⟨2, 2, 0, [z, z']⟩)
  let m := Nilas.formatted certContext (plainString h a d.1)
  let σ ← unitSig Nilas.hashH m
  (· ∧ (PK.of a d.1).encode ≠ rootKey.encode) <$> Nilas.onH Y.P Y.I ((programs (S.G' rootAt) Λ ml65).verify rootKey.encode m (encodeSig σ))
def RootTakes (g : Y.Table) (a : Rho × Mat) (z z' : Bytes) (d : Ends) : Prop :=
  verifyInternal ml65 (xofOf (Λ.long fun x => g (.h x)) (S.G' rootAt)) Mldsa.used rootKey.encode (toRoot g a z z' d)
    (encodeSig (unitAt (fun x => g (.h x)) (toRoot g a z z' d))) = some true
theorem fixed_rootTest (g : Y.Table) (a z z' d) : Common.fixed g (rootTest S a z z' d) =
    PMF.pure (RootTakes S g a z z' d ∧ (PK.of a d.1).encode ≠ rootKey.encode) :=
  (Hop.fixed_map ..).trans ((congrArg (PMF.map _) ((fixed_onH g _).trans ((programs_standard (S.G' rootAt) Λ ml65 _).2.2 ..))).trans
    (PMF.pure_map ..))
theorem root_t1 (i) : rootKey.t1 i = 2 := (by decide +kernel : high (fun _ => 16384) 0 = 2)
theorem root_filled : Mldsa.Filled ml65 rootKey.encode := by
  have l := encode_len rootKey
  have e := (PK.encode_inj (Fips204.encode_toPK l (.replicate 6 (.replicate 5 (.replicate 256 0))))).2
  have z (r) (hr : r ∈ (Fips204.pkDecode ml65 rootKey.encode).2.toList) : Mldsa.ends r = 0 := List.countP_eq_zero.2 fun x hx c => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have d := finProdFinEquiv.symm_apply_apply ((⟨i, by simpa using hi⟩ : Fin 6), (⟨j, by simpa using hj⟩ : Fin 256))
    simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at d
    have := (congrFun e _).trans (root_t1 (finProdFinEquiv ((⟨i, by simpa using hi⟩ : Fin 6), (⟨j, by simpa using hj⟩ : Fin 256))))
    simp only [Fips204.toPK, Fips204.toVec, d.1, d.2, Fin.getElem_fin] at this
    simp only [Vector.getElem_toList, decide_eq_true_eq] at c
    rcases c with c | c <;> erw [c] at this <;> exact absurd this (by decide)
  exact ⟨l, (List.sum_eq_zero fun x hx => by obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx; exact z r hr).trans_le (Nat.zero_le _)⟩

variable {S t}
theorem certified_of (hK : Y.K.Standard G Λ (Mldsa.par Y.ids)) (W : Tester S.toOutside) (hT : Y.T = 2) (hi : Y.ids ≠ .MlDsa44)
    {a ps z z' d m s n} (h : Passes S t.nilas a z z' d n m) (hr : RootTakes S t.nilas a z z' d) (r : Nilas.Code.Rel (S.O t.nilas a) ps s n m)
    (hp : ps.map Party.key = [z, z']) (other : (PK.of a d.1).encode ≠ rootKey.encode) : let o := output Y (a, [z, z']) d; let M := toRoot t.nilas a z z' d
    (Fits Y (bytes o.list.val) ∧ Short o.cert ∧
      @formed { toExt := S.X (S.O t.nilas a) } o.list anyTerms o.cert 0#u64 none = some (some M)) ∧
    Certified S.toOutside t a ⟨(), slice (plainString (t.nilas (.list ⟨2, 2, 0, [z, z']⟩)) a d.1 ++
      encodeSig (unitAt (fun x => t.nilas (.h x)) M)), none, 0#u64, slice [], slice [], o.sigs, o.list, o.cert⟩
      ⟨s, [M], [⟨M, o.list, o.cert, anyTerms, 0#u64⟩]⟩ := by
  have signed := signed_of hT hi h r hp
  obtain ⟨v₁, v₂, v₃, ne, hc, hl, -⟩ := h
  obtain ⟨k, w₁, w₂, σ⟩ := d
  intro o M
  have big := Nilas.Witness.max_ge
  have st := S.standard t.nilas a
  have lz := (len_of_verify v₁.2).trans (lens_of hi).1
  have lz' := (len_of_verify v₂.2).trans (lens_of hi).1
  have l₁ : w₁.length = sigLen Y.set := (Signs.sig_length v₁.2).trans (lens_of hi).2
  have l₂ : w₂.length = sigLen Y.set := (Signs.sig_length v₂.2).trans (lens_of hi).2
  have l₃ : (encodeSig σ).length = 3309 := Signs.sig_length v₃
  have l₄ := Signs.sig_length hr
  obtain ⟨good, eL⟩ := two_facts (set_of hi) lz lz' ne
  have sl : sigLen Y.set ≤ 4627 := by unfold sigLen; split <;> omega
  have fits : Fits Y (bytes o.list.val) := ⟨good, congrArg Prod.snd eL, (congrArg (·.1.t) eL).trans hT.symm⟩
  replace hr : verifyInternal ml65 (xofOf (Λ.long fun x => t.nilas (.h x)) (S.G' rootAt)) Mldsa.used rootKey.encode M
    (encodeSig (unitAt (fun x => t.nilas (.h x)) M)) = some true := hr
  replace l₄ : (encodeSig (unitAt (fun x => t.nilas (.h x)) M)).length = 3309 := l₄
  have eM : M = Nilas.formatted certContext (plainString (t.nilas (.list ⟨2, 2, 0, [z, z']⟩)) a k) := rfl
  clear_value M
  generalize hh : t.nilas (.list ⟨2, 2, 0, [z, z']⟩) = h at *
  subst eM
  let c : Bytes := 2 :: 1 :: 2 :: ((PK.of a k).encode ++ ((terms Nilas.Witness.plainTerms).bytes ++ (w₁ ++ w₂)))
  have lc : c.length = 3 + 1952 + 17 + 2 * sigLen Y.set := by
    simp only [c, List.length_cons, List.length_append, encode_len, Nilas.Witness.plain_bytes, List.length_replicate, l₁, l₂]; omega
  have flat : Nilas.le 1 2 ++ byteList [1, 2] ++ (PK.of a k).encode ++ (terms Nilas.Witness.plainTerms).bytes ++ [w₁, w₂].flatten = c := by
    simp only [c, List.append_assoc, List.flatten_cons, List.flatten_nil, List.append_nil]; rfl
  have ec : bytes o.cert.val = c := (bytes_slice (flat ▸ lc.trans_le (by omega))).trans flat
  have sh : Short o.cert := short_slice (flat ▸ lc.trans_le (by omega))
  have d1 : (c.drop 3).take 1952 = (PK.of a k).encode := List.take_left' (encode_len _)
  have d2 : c.drop (3 + 1952) = (terms Nilas.Witness.plainTerms).bytes ++ (w₁ ++ w₂) := by
    rw [← List.drop_drop]; exact List.drop_left' (encode_len _)
  have d3 : c.drop (3 + 1952 + 17) = w₁ ++ w₂ := by
    rw [← List.drop_drop, d2]; exact List.drop_left' (by rw [Nilas.Witness.plain_bytes, List.length_replicate])
  have eo : listOf (bytes o.list.val) = (⟨2, 2, 0, [z, z']⟩, Y.set) := eL
  have form : @formed { toExt := S.X (S.O t.nilas a) } o.list anyTerms o.cert 0#u64 none = some (some (Nilas.formatted certContext (plainString h a k))) := by
    obtain ⟨v, hv, vs⟩ : ∃ v, certOf W a o.list o.cert = some v ∧ v.vouches = [w₁, w₂] := by
      simp only [certOf, vouchedOf, ec, eo, show 1 + 2 = 3 from rfl, d2, Nilas.Witness.termsOf_plain, Option.bind_some]
      rw [if_pos ⟨by omega, rfl⟩, if_pos lc]
      refine ⟨_, rfl, ?_⟩
      show [(c.drop (3 + 1952 + 17 + sigLen Y.set * 0)).take _, (c.drop (3 + 1952 + 17 + sigLen Y.set * 1)).take _] = _
      have d4 : c.drop (3 + 1952 + 17 + sigLen Y.set) = w₂ := by rw [← List.drop_drop, d3, List.drop_left' l₁]
      rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, d4, d3, List.take_left' l₁, List.take_of_length_le l₂.le]
    obtain ⟨c1, c2, -, -, -, c6, τ, hτ, c7⟩ := certOf_some (C := S.calls hK) W a hv
    simp only [ec, eo, show 1 + 2 = 3 from rfl, d1, d2, Nilas.Witness.termsOf_plain, Option.mem_def, Option.some.injEq] at c1 c2 c6 hτ
    subst hτ
    replace c2 : v.S = [1, 2] := c2
    dsimp only at c7
    have shaped : Shaped Y.P v := by
      rw [Shaped, c1, c2, c7, vs, Nilas.Witness.terms_plain]
      exact ⟨⟨by simp [Nilas.Committee.Ok], hT.symm, hT.symm, by simp, by simp, hT.symm⟩, le_rfl, le_rfl, by simp⟩
    have msg : message h v = Nilas.formatted Nilas.vouchContext (vouchFor a (k, w₁, w₂, σ) h).bytes := by
      rw [message, Nilas.Vouch.bytes, Nilas.Vouch.bytes, c6, c2, c7, Nilas.Witness.terms_plain]
    have pass : passed Y.P h (taken (C := S.calls hK) t a) v = some (fieldsOf h v shaped) := by
      refine (dif_pos shaped).trans (if_pos fun x hx => ?_)
      rw [c2, vs] at hx
      rw [c1, msg]
      rcases List.mem_pair.1 hx with rfl | rfl
      · exact ⟨z, rfl, by rw [taken, setOf_key good.1 (j := 1) (by rw [eL]; rfl), eL]; exact (st.verify ..).2 v₁⟩
      · exact ⟨z', rfl, by rw [taken, setOf_key good.1 (j := 2) (by rw [eL]; rfl), eL]; exact (st.verify ..).2 v₂⟩
    have al : Allows anyTerms (fieldsOf h v shaped).terms (0#u64).val := by
      show Allows _ v.terms _
      rw [c7, Nilas.Witness.terms_plain]; simp [Allows, anyTerms]
    refine (formed_eq (C := S.calls hK) W t a refines _ _ fits.1 sh none nofun).trans ?_
    erw [hv]
    rw [Option.bind_some, passed_fit (C := S.calls hK) W t a fits (by rw [eo]; exact c1), c1, hh, pass, Option.bind_some, if_pos al]
    exact congrArg (fun x => some (some (Nilas.formatted certContext x))) (by
      rw [plainString, ← c6, ← c7]; rfl)
  refine ⟨⟨fits, sh, form⟩, ?_⟩
  have lu : (plainString h a k).length = 2033 := by simp [plainString, encode_len, Nilas.Witness.plain_bytes]
  generalize unitAt (fun x => t.nilas (.h x)) _ = σr at hr l₄ ⊢
  have ex := slice_bytes (x := plainString h a k ++ encodeSig σr) (by rw [List.length_append]; omega)
  have d64 : (plainString h a k ++ encodeSig σr).drop 64 =
      (PK.of a k).encode ++ ((terms Nilas.Witness.plainTerms).bytes ++ encodeSig σr) := by
    simp only [plainString, List.append_assoc]; exact Nilas.Witness.drop_append_ofFn ..
  have d : (plainString h a k ++ encodeSig σr).drop 2016 = (terms Nilas.Witness.plainTerms).bytes ++ encodeSig σr := by
    rw [show 2016 = 64 + 1952 from rfl, ← List.drop_drop, d64, List.drop_left' (encode_len _)]
  have e0 := slice_bytes (x := []) (by simp)
  have seen (pub : Slice U8) (e : bytes pub.val = rootKey.encode) : verdict (S.X (S.O t.nilas rootAt)) (S.X (S.O t.nilas a)) pub
      (⟨(), slice (plainString h a k ++ encodeSig σr), none, 0#u64, slice [], slice [], o.sigs, o.list, o.cert⟩ : Output Unit) =
      some (some (plainString h a k)) := by
    obtain ⟨hstr, -, hchk⟩ := (refines.2 (S.O t.nilas rootAt)).2.1
    obtain ⟨rc, erc, post⟩ := WP.spec_imp_exists (hchk { toExt := S.X _ } .MlDsa65 pub (slice (plainString h a k ++ encodeSig σr))
      (S.runs t.nilas rootAt).1 (by rw [← bytes_length, ex, List.length_append]; omega))
    simp only [ex, d, Nilas.Witness.termsOf_plain, List.take_left' lu, List.drop_left' lu, d64, List.take_left' (encode_len _), e] at post
    rw [if_neg other, if_pos (by exact ((S.standard t.nilas rootAt).verify .MlDsa65 ..).2 ⟨root_filled, hr⟩)] at post
    obtain ⟨q, rfl, -, k1, k2, k3, -⟩ := post
    rw [Nilas.Witness.terms_plain] at k3
    obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (verifiesSignature _ _ q 0#u64 (slice []) (slice []) (slice (encodeSig σ))
      (S.runs t.nilas a).1)
    obtain rfl : b = true := hb.2 ⟨⟨(congrArg (·.notBefore) k3).le, Nat.zero_le _⟩, by rw [← bytes_length, e0]; simp, by
      rw [k2, e0, slice_bytes (l₃.le.trans (by decide))]; exact (st.stock ..).2 v₃⟩
    obtain ⟨u, eu, hu⟩ := WP.spec_imp_exists (hstr q (by
      have a2 := congrArg List.length k2
      have a3 := congrArg (·.free.length) k3
      simp only [bytes_length, encode_len, terms, List.length_nil] at a2 a3
      omega))
    rw [k1, k2, k3, ← Nilas.Witness.terms_plain, show (plainString h a k ++ encodeSig σr).take 64 = List.ofFn h by
      simp only [plainString, List.append_assoc]; exact List.take_left' List.length_ofFn] at hu
    replace hu : bytes u.val = plainString h a k := hu
    simp only [verdict, o, output, value_ok erc, Option.bind_some, List.mapM_cons, List.mapM_nil, value_ok eb, value_ok eu,
      Option.map_some, Option.pure_def, Option.bind_eq_bind, List.all_cons, List.all_nil, id, Bool.and_true, if_true, hu]
  refine ⟨signed.1, rfl, signed.2.2.1, signed.2.2.2.1, ⟨_, seen _ (slice_bytes (by rw [encode_len]; omega))⟩, ?_⟩
  rintro (w | ⟨u, hu, w⟩ | ⟨-, pub, e, w⟩)
  · rw [show s.broke = false from signed.1] at w; cases w
  · obtain rfl := List.mem_singleton.1 hu
    refine w ?_
    simp only [Pass.Proper, ec, eo, show 1 + 2 = 3 from rfl, d1, d2, Nilas.Witness.termsOf_plain]
    rw [show ((c.drop 1).take 2).map Fin.val = [1, 2] from rfl]
    refine ⟨rfl, ⟨by decide, by decide⟩, _, rfl, by rw [Nilas.Witness.terms_plain]; simp [Allows, anyTerms], _, rfl, h, .inl rfl⟩
  · erw [seen pub e] at w
    obtain ⟨-, w | ⟨-, w⟩ | ⟨-, w | ⟨-, y, -, -, -, -, j, -, p, x, hx, -, -, w⟩⟩⟩ := w
    · exact w (by rw [ex]; exact List.prefix_append _ _)
    · refine w ⟨(terms Nilas.Witness.plainTerms, 17), ?_, by rw [Nilas.Witness.terms_plain]; exact ⟨le_rfl, le_rfl⟩⟩
      rw [ex, d]; exact Nilas.Witness.termsOf_plain _
    · exact w (by simp [_root_.NilasRoot.Root.asked, plainFace])
    · have lp : p < 2 := by
        have := congrArg List.length hp
        rw [List.length_map] at this
        exact (List.getElem?_eq_some_iff.1 (r.parties ▸ hx)).1.trans_eq this
      have text : (plainString h a k).take 64 ++ c.take (1 + Y.T) ++ (plainString h a k).drop 64 = (vouchFor a (k, w₁, w₂, σ) h).bytes := by
        rw [hT, plainString, List.append_assoc (List.ofFn h), List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
          Nilas.Witness.terms_plain, Nilas.Vouch.bytes]
        simp only [List.append_assoc]; rfl
      have log := r.log
      rw [hl] at log
      dsimp only at w
      rw [ec, text, log, e0] at w
      obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
      all_goals simp [o, output] at w

/-- The request to the approver has one end. It leaves the parties alone, and it is certified where the tests pass. -/
theorem approval_law (hK : Y.K.Standard G Λ (Mldsa.par Y.ids)) (W : Tester S.toOutside) (hT : Y.T = 2) (hi : Y.ids ≠ .MlDsa44)
    (a ps d s) : let i := ((), a, ps.map Party.key)
    ∃ o s', Common.fixed t ((approval Y i d).serve (host (plainFace Y) S.toOutside (S.O t.nilas a) i) ⟨s, [], []⟩) = PMF.pure (o, s') ∧
      s'.leaf = s ∧ ∀ z z' n m, ps.map Party.key = [z, z'] → Passes S t.nilas a z z' d n m → RootTakes S t.nilas a z z' d →
        Nilas.Code.Rel (S.O t.nilas a) ps s n m → (PK.of a d.1).encode ≠ rootKey.encode → Certified S.toOutside t a o s' := by
  intro i
  by_cases c : ∃ z z' n m, ps.map Party.key = [z, z'] ∧ Passes S t.nilas a z z' d n m ∧ RootTakes S t.nilas a z z' d ∧
      Nilas.Code.Rel (S.O t.nilas a) ps s n m ∧ (PK.of a d.1).encode ≠ rootKey.encode
  · obtain ⟨z, z', n, m, e, w, v, r, other⟩ := c
    obtain ⟨⟨fits, sh, form⟩, done⟩ := certified_of hK W hT hi w v r e other
    refine ⟨_, _, ?_, rfl, fun _ _ _ _ _ _ _ _ _ => done⟩
    simp only [i, e]
    show Common.fixed t (Prog.bind (host _ _ _ _ (.approve _ _ _ _ _ _) _) _) = _
    rw [host, if_pos ⟨⟨trivial, fits.1, nofun⟩, sh⟩]
    erw [form]
    dsimp only
    rw [if_pos ⟨_, rfl, rfl⟩]
    rfl
  · suffices h : ∃ o s', Common.fixed t ((approval Y i d).serve (host (plainFace Y) S.toOutside (S.O t.nilas a) i) ⟨s, [], []⟩) =
        PMF.pure (o, s') ∧ s'.leaf = s by
      obtain ⟨o, s', h1, h2⟩ := h
      exact ⟨o, s', h1, h2, fun z z' n m e w v r other => absurd ⟨z, z', n, m, e, w, v, r, other⟩ c⟩
    show ∃ o s', Common.fixed t (Prog.bind (host _ _ _ _ (.approve _ _ _ _ _ _) _) _) = _ ∧ _
    rw [host]
    split
    · next h =>
      erw [formed_eq (C := S.calls hK) W t a refines _ _ h.1.2.1 h.2 none nofun]
      dsimp only
      split <;> exact ⟨_, _, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl⟩
theorem certified_law (C : Outside Y) (O i s) : Common.fixed t ((certified Y i).serve (host (plainFace Y) C O i) ⟨s, [], []⟩) =
    (Common.fixed t.nilas ((session Y i.2).serve (Nilas.Code.host C.X O) s)).bind fun u =>
      (Common.fixed t ((approval Y i u.1).serve (host (plainFace Y) C O i) ⟨u.2, [], []⟩)).map fun x => ((u.1, x.1), x.2) := by
  rw [show certified Y i = Prog.bind _ _ from rfl, serve_bind, Nilas.Code.fixed_bind, serve_leaf, PMF.bind_map]
  refine congrArg _ (funext fun u => ?_)
  refine (congrArg (Common.fixed t) (Nilas.U.Dropped.serve_map (host (plainFace Y) C O i) (u.1, ·) (approval Y i u.1) ⟨u.2, [], []⟩)).trans ?_
  rw [Nilas.Code.fixed_bind]; rfl
theorem root_takes (g : Y.Table) (a z z' d) (ball : BallEnds S g rootAt (unitAt (fun x => g (.h x)) (toRoot g a z z' d))) :
    RootTakes S g a z z' d := by
  have z (o : Out) : size (centred (modq (scale (sampleInBall o) (Nilas.unit 0)))) < 524288 - 196 := by
    have := size_scale_challenge_int o (Nilas.Network.size_unit 0)
    rw [centred_modq _ (this.trans (by decide))]; omega
  have w (ct o) : w1At rootKey ⟨ct, modq (scale (sampleInBall o) (Nilas.unit 0)), fun _ => false⟩ o = 0 := by
    have h : scaleUp rootKey.t1 = ShortLived.column rootAt.2 := funext fun i => by
      rw [scaleUp, root_t1]; exact (by decide +kernel : (((2 : Fin 1024).val : ℕ) * 2 ^ 13 : Fq) = 16384)
    funext i
    rw [w1At_eq]
    simp only [h, modq_scale, app_scale, show rootKey.A = rootAt.2 from rfl, Nilas.app_unit, Fin.val_zero, Nat.cast_zero, rot_zero,
      sub_self, Pi.zero_apply]
    simp [useHint_form, decompose_form, modpm, q]
  refine Nilas.Code.takes S ⟨?_, z _, ?_⟩ ?_ ball
  · rw [unitAt, take, List.length_take, List.length_ofFn]; rfl
  · simp [unitAt, weight]
  · have e (x) : Common.fixed g (Nilas.hashH x) = .pure (g (.h x)) := rfl
    show Common.fixed g (accepts Nilas.hashH 55 rootKey _ _) = _
    simp only [accepts, verify, Hop.fixed_bind, fixed_recompute e, e, PMF.pure_bind, Hop.fixed_pure]
    congr 1
    simp only [unitAt, z, weight]
    erw [w]
    simp

theorem certifying_ge (hK : Y.K.Standard G Λ (Mldsa.par Y.ids)) (W : Tester S.toOutside) (hT : Y.T = 2) (ok : Y.Ok)
    (hi : Y.ids ≠ .MlDsa44) (t : Tables Y none₀) :
    Common.fixed t.nilas (whole S (rootTest S)) True ≤ Common.fixed t (certifying S.toOutside t) True := by
  refine (whole_le S _ ok hK t.nilas (fixed_rootTest S t.nilas) (fun a ps u => Live u.1 ∧ ∃ z z' m n, ps.map Party.key = [z, z'] ∧
    Passes S t.nilas a z z' u.1 n m ∧ (RootTakes S t.nilas a z z' u.1 ∧ (PK.of a u.1.1).encode ≠ rootKey.encode) ∧
      Nilas.Code.Rel (S.O t.nilas a) ps u.2 n m)
    fun a ps z z' d m s n w v r e => ⟨v.2, z, z', m, n, e, w, v.1, r⟩).trans ?_
  have fb' {α β : Type} (p : Both Y none₀ α) (f : α → Both Y none₀ β) :
      Common.fixed t (p >>= f) = (Common.fixed t p).bind fun x => Common.fixed t (f x) := Nilas.Code.fixed_bind t p f
  rw [← mean_ind_true, certifying, fb', show Common.fixed t (ofRoot keyed.first) = PMF.pure ((), []) from rfl, PMF.pure_bind,
    fb', ShortLived.Witness.fixed_sample, mean_bind]
  refine mean_mono _ fun a _ => ?_
  rw [fb', mean_bind, fixed_each, twoCoins, fixed_each]
  refine mean_mono _ fun c _ => ?_
  cases (List.ofFn c).mapM (@enrol (S.X (S.O t.nilas a)) Y.ids) with
  | none => exact zero_le
  | some ps =>
    dsimp only
    rw [Option.elim_some, fb', mean_bind, certified_law, mean_bind]
    refine mean_mono _ fun u _ => ?_
    obtain ⟨o, s', e, -, done⟩ := approval_law (t := t) hK W hT hi a ps u.1 u.2
    rw [e, PMF.pure_map, mean_pure]
    exact (ind_mono fun ⟨l, z, z', m, n, e, w, v, r⟩ => ⟨done z z' n m e w v.1 r v.2, l⟩).trans (Eq.ge (mean_pure _ _))

theorem forge_zero {O} (T : _root_.NilasRoot.Root O) (J : T.σ × List T.Q → Prop) (first : Leaves (fun y => J (y.2, [])) T.first)
    (step : ∀ x s, J s → Leaves (fun y => J (y.2, if T.took x y.1 then x :: s.2 else s.2)) (T.host x s.1))
    (last : ∀ k m w s, J s → Leaves (fun v => v → T.enough w s.1 (T.asked k m s.2)) (T.valid k m w s.1)) (B) : T.forge B = 0 := by
  rw [_root_.NilasRoot.Root.forge, _root_.NilasRoot.Challenger.adv, Env.Pr, Env.law_random, lazy_none, ENNReal.toReal_zero]
  refine _root_.NilasRoot.leaves_bind (_root_.NilasRoot.leaves_map (P := fun y : T.I × T.σ × List T.Q => J y.2) first) fun y j =>
    _root_.NilasRoot.leaves_bind (leaves_run (J := J) ?_ (_root_.NilasRoot.leaves_true _) _ j) fun r e =>
      _root_.NilasRoot.leaves_bind (last _ _ _ _ e.2) fun v hv w => w.2 (hv w.1)
  rintro (z | x) s e
  exacts [_root_.NilasRoot.leaves_all _ fun _ => e, _root_.NilasRoot.leaves_map (step x s e)]
theorem keyed_host (m) (s : List Bytes) : keyed.host m s =
    (some ·, m :: s) <$> unitSig (fun y => call (R := (_root_.NilasRoot.sharedH.sum none₀).V) (.inl y)) m := rfl
theorem keyed_zero (B) : keyed.forge B = 0 := by
  refine forge_zero keyed (fun s => s.1 = s.2) rfl (fun m s e => ?_) (fun k m w s e => ?_) B
  · rw [keyed_host]; exact _root_.NilasRoot.leaves_all _ fun _ => congrArg (m :: ·) e
  · rw [keyed_valid]
    exact _root_.NilasRoot.leaves_all _ fun _ v => List.ne_nil_of_mem (a := m) (List.mem_filter.2 ⟨e ▸ v.2, @decide_eq_true _ (_) rfl⟩)
theorem rootSigns : RootSigns := And.intro keyed_zero fun row K s G Λ ok hi hK S ⟨W⟩ => by
  refine ⟨fun t a ps en => ?_, fun hG => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := paths S rfl ok hi hK en
    intro i run
    have law := fun d s => approval_law (t := t) hK W rfl hi a ps d s
    choose o s' e leaf done using law
    have sup (r) : r ∈ run.support ↔ ∃ u ∈ (Common.fixed t.nilas ((session _ i.2).serve (Nilas.Code.host S.X (S.O t.nilas a))
        ⟨ps, [], fun _ => none, 0, [], false, []⟩)).support, r = ((u.1, o u.1 u.2), s' u.1 u.2) := by
      simp only [run, certified_law, PMF.mem_support_bind_iff]
      exact exists_congr fun u => and_congr_right fun _ => by rw [e, PMF.pure_map, PMF.mem_support_pure_iff]
    refine ⟨fun r hr => ?_, fun w a b c => ?_, h3⟩
    · obtain ⟨u, hu, rfl⟩ := (sup r).1 hr
      dsimp only
      rw [leaf]
      exact (h1 u hu).imp S fun ⟨z, z', n, m, e, p, rel⟩ other ball => done _ _ z z' n m e p (root_takes _ _ _ _ _ (by
        rw [show i.2.2 = [z, z'] from e] at ball; exact ball)) rel other
    · obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := h2 w a b c
      exact ⟨_, ⟨_, (sup _).2 ⟨u, hu, rfl⟩, leaf _ _⟩, h⟩
  obtain ⟨g, hg⟩ := whole_reached row K s ok hi hK hG S (rootTest S) fun g ball a z z' d one => by
    rw [fixed_rootTest, PMF.mem_support_pure_iff]
    exact (eq_true ⟨root_takes g a z z' d (ball _ _ (by rw [unitAt, take, List.length_take, List.length_ofFn]; rfl)),
      fun e => absurd (one.symm.trans ((congrFun (PK.encode_inj e).2 0).trans (root_t1 0))) (by decide)⟩).symm
  let _ : ∀ z : Nilas.Point Bytes row.b ⊕ none₀.Z, MeasurableSpace (Two Nilas.Point.Ans none₀.V z) := fun _ => ⊤
  have : ∀ z : Nilas.Point Bytes row.b ⊕ none₀.Z, DiscreteMeasurableSpace (Two Nilas.Point.Ans none₀.V z) :=
    fun _ => ⟨fun _ => trivial⟩
  have : ∀ z : Nilas.Point Bytes row.b ⊕ none₀.Z, Countable (Two Nilas.Point.Ans none₀.V z) := by
    rintro (z | z)
    · exact (show Countable z.Ans by cases z <;> infer_instance)
    · exact z.elim
  let p : Both ⟨2, row, K, s⟩ none₀ Prop := (whole S (rootTest S)).via fun z => look (.inl z)
  refine lt_of_lt_of_le ?_ (lintegral_mono fun t => (mean_ind_true (Common.fixed t p)).le.trans
    ((congrFun (congrArg DFunLike.coe (fixed_look t _)) True).trans_le (certifying_ge hK W rfl ok hi t)))
  refine lt_of_lt_of_le ?_ (Common.drawn _ _ _ laws p ind).le
  refine lt_of_lt_of_le ?_ (mean_ind_true _).ge
  let t : Tables ⟨2, row, K, s⟩ none₀ := fun | .inl z => g z | .inr z => z.elim
  exact pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 (Fips204.Witness.support_lazy _ t
    (by rintro (z | z); exacts [by cases z <;> exact PMF.mem_support_uniformOfFintype _, z.elim]) _ _ (fun _ _ e => by cases e)
    ((fixed_look t _).symm ▸ hg)))
end Refine.NilasRoot.Code
