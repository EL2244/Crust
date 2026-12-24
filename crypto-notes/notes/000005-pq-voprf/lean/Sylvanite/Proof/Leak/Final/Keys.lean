import Sylvanite.Proof.Leak.Final.SimsKeys
import Sylvanite.Proof.Leak.Final.Shapes
import Sylvanite.Proof.Leak.Final.Client
import Sylvanite.Proof.Leak.Code.Split
import Sylvanite.Proof.Leak.Marks
/-! The calls that make, keep and use a server's key. -/
open Aeneas Aeneas.Std sylvanite_core
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace Sylvanite.Impl.Code
open Final Bridge Leak Seeding Function LeakCode Api
set_option linter.unusedSectionVars false
variable [δ : Dict]
namespace Ky

theorem run {α} {R : Rel α} {m t s a} (j : F R m t s) (e : m = .ok a) {w} (p) (h : pubs t = w) :
    out s (w ++ p) = t ∧ rest s (w ++ p) = p := by
  obtain ⟨b, hb, -⟩ := j a p e
  simp [out, rest, ← h, hb, value_ok]

theorem run₀ {α} {R : Rel α} {m t s a} (j : F R m t s) (e : m = .ok a) {w} (h : pubs t = w) : out s w = t := by
  simpa using (run j e [] h).1

theorem sims {X V α} {view : X → V} {f t} {s : X → Sim α} (j : Simulates view f t s) (x y) {a w}
    (v : view x = view y) (e : f x = .ok a) (h : pubs (t x) = w) : out (s y) w = t x := by
  obtain ⟨b, hb⟩ := j x y a v e
  simp [out, ← h, hb, value_ok]

theorem seq_ok {α} {m : Result α} {a} (e : m = .ok a) (t u) : Tr.seq t m u = t ++ u a := by
  rw [e, Tr.seq, Tr.after_ok]

noncomputable abbrev pair (O : Bytes → Block) := δ.pair O fun _ => 0

section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {W : (C.suite N).Codec} {Good : P.PkWit → Prop}
  {β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R} {O : Bytes → Block} {Y : Parties C N Shown}

theorem val_keyGen {d : Digest} {l o} (h : (Y.keyGen d).val (β.typedFn O) = some (l, o)) :
    Val O ((scheme W Y Good β).keyGen (encD d)) (l, o.map fun k =>
      ((k.2, C.encSk d k.1 (β.typedFn O (.inr (.kid2 k.2.π))) k.2.kid), W.pk (k.2.pk, k.2.π))) :=
  val_lower (by
    simp only [Final.typed, inv_encD]
    erw [val_liftR, Comp.val_bind, h]
    rcases o with _ | ⟨a, k⟩ <;> rfl)

theorem val_upkeep {k l} (h : (Y.upkeep k.1 k.2).val (β.typedFn O) = some l) :
    Val O ((scheme W Y Good β).upkeep k) (l, some (W.pk (k.1.pk, k.1.π))) :=
  val_lower (by simp only [Final.typed, Comp.val_map, val_liftR, h]; rfl)

theorem val_unique {α} {p : Comp Bytes (RB Bytes Block) α} {a b} (h : Val O p a) (h' : Val O p b) : a = b := by
  simpa using congrArg PMF.support (h.symm.trans h')

theorem val_blindEval {L : N.Shows} {k t r o} (h : Val O ((spec W Good β).blindEval k t r) (0, o)) :
    Val O ((scheme W (parties L W) Good β).blindEval k t r) ((0, []), o) := by
  have := val_map (Prod.map (fun _ : ℕ => ((0, []) : Shown)) id) h
  refine Eq.trans (congrArg _ ?_) this
  show Comp.subst _ (Comp.subst _ (_ <$> _)) = _ <$> Comp.subst _ (Comp.subst _ (_ <$> _))
  rw [Comp.subst_map, Comp.subst_map, Comp.subst_map, Comp.subst_map, Functor.map_map]; rfl

theorem val_loadSk (H) (k : (C.suite N).ServerKey) : ∃ l, ((C.seeding N).lift (loadSk k)).val H = some l :=
  ⟨_, by simp only [loadSk, val_lift]; rfl⟩
end

variable {O : Bytes → Block}

theorem marked : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c), Marks E L δ.d := by
  letI := Hashing.oracle O
  intro E β n L c K
  exact marks δ.quiet K.facts.refines K.core K.api K.facts.client K.facts.server K.facts.evaluator
    (K.total O) K.facts.common

theorem reload_eq : letI := Hashing.oracle O
    ∀ {E : Env} {β n} (F : Facts E β n) {a b} (h : SkRel E a b) {l} (p),
      pubs (Of.sylvanite_core.api.Server.load.tr δ.d E.cx.s.id a.sk.deref) = l →
      (Tr.seq (Of.sylvanite_core.api.Server.to_bytes.tr a) a.to_bytes fun sk =>
        Of.sylvanite_core.api.Server.load.tr δ.d E.cx.s.id sk.deref) = reload E.cx E.P (l ++ p) ∧
      api.Server.load E.cx.s.id a.sk.deref = good a ∧
      rest (@Of.sylvanite_core.api.Server.load.sim zeroHash δ.d zeroSim E.cx.s.id (zeros 0#u8 num(3 * digestBytes + 3)).deref) (l ++ p) = p := by
  letI := Hashing.oracle O
  intro E β n F a b h l p e
  have sh := server_shape F h
  obtain ⟨-, -, -, -, el, ea, -⟩ := h
  have ld : api.Server.load E.cx.s.id a.sk.deref = good a := by rw [F.server.load, el, via_ok, ← ea]
  have r := run (Keys.load (pair O) E.cx.s.id a.sk.deref (zeros 0#u8 num(3 * digestBytes + 3)).deref
    ((F.lengths.loadSk _ _ el).trans (lenS_zeros _ (by norm_num)).symm)) ld p e
  refine ⟨?_, ld, r.2⟩
  rw [seq_ok (F.server.toBytes a), reload]
  exact congrArg₂ _ (run₀ (Keys.to_bytes _ _ sh) (F.server.toBytes a) ((silent δ.quiet).toBytes _)).symm r.1.symm

theorem exported_eq : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) {a b} (h : SkRel E a b),
      (Tr.seq (Of.sylvanite_core.api.Server.evaluation_key.tr a) a.evaluation_key fun ek =>
        Of.sylvanite_core.api.Evaluator.load.tr E.cx.s.id ek.deref) = exported E.cx E.P := by
  letI := Hashing.oracle O
  intro E β n L c K a b h
  have F := K.facts
  have sh := server_shape F h
  have cx := h.cx
  obtain ⟨-, -, -, -, -, -, hs, -⟩ := h
  obtain ⟨v, ev, hv⟩ := WP.spec_imp_exists (F.refines.putEk _ _ _ hs.ek)
  replace ev := (F.server.evaluationKey _ cx).trans ev
  obtain ⟨⟨r, er⟩, m⟩ := (marked K).loadEk v.deref _ _ (by rw [deref_val]; exact hv)
  have l : lenS v.deref = lenS (zeros 0#u8 (num(2 + digestBytes) + num(fpBytes) * (E.P.e + 1))).deref := by
    rw [lenS_zeros _ (by have := E.wf.num.small; omega), lenS, deref_val]
    have := congrArg List.length hv
    erw [List.length_append, List.length_append, length_encD, Params.length_encFs] at this
    simp [bytesV, Consts.header] at this
    omega
  rw [seq_ok ev, exported]
  exact congrArg₂ _ (run₀ (Keys.evaluation_key _ _ sh) ev ((silent δ.quiet).evaluationKey _)).symm
    (run₀ (Keys.load_ek _ _ _ l) er m).symm

end Ky
open Ky

theorem match_longEval {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b x r, SkT E a b → ¬ Fits x ∨ ¬ Fits r → ∃ l, Val O ((specL E β L Good).blindEval b.1 x r) (l, none) ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.request b.2 x r) l true [] := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv a b x r h hn
  refine ⟨_, val_blindEval ((refuses (short_codec E) (fun _ _ _ _ _ _ => det_isSome (dp ..) _)
    (validate_isSome dv)).blindEval b.1 x r hn), returned [], ?_, rfl⟩
  have : slice x = none ∨ slice r = none := hn.imp (dif_neg ·) (dif_neg ·)
  simp only [complete]
  split
  · simp_all
  · rfl

theorem match_blindEval {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b x r, SkT E a b → ∃ l o, Val O ((specL E β L Good).blindEval b.1 (bv x) (bv r)) (l, o) ∧
      Gives Eq ((apiCalls E.cx.s.id twice).blindEval a x r) o ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.request b.2 (bv x) (bv r)) l true ((apiTraces O E.cx.s.id twice).blindEval a x r) := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv a b x r h
  have F := K.facts
  obtain ⟨o, v, g⟩ := (api_meets (Good := Good) F twice).blindEval a b.1 x r h.1
  refine ⟨_, o, val_blindEval v, g, ?_⟩
  have sh := server_shape F h.1
  have cx := h.1.cx
  have sv := h.1.server
  obtain ⟨⟨seed, pk, eg, hpk, el, ea, hs, -⟩, h2⟩ := h
  obtain ⟨lo, elo, hlo⟩ := WP.spec_imp_exists F.lengths.minReq
  obtain ⟨hi, ehi, hhi⟩ := WP.spec_imp_exists F.lengths.maxReq
  have ek : slice b.2 = some pk.deref := by rw [h2, ← hpk, ← deref_val pk]; exact Cl.slice_bv _
  simp only [Ends, complete, ek, Cl.slice_bv]
  rw [show (apiTraces O E.cx.s.id twice).blindEval a x r =
    Of.sylvanite_core.api.Server.blind_evaluate.tr δ.d a r x from rfl]
  split
  · rename_i rng
    obtain ⟨e, he⟩ := F.common.same
    have sm := (he seed _).2 rfl
    have kg := (generated_server F.server eg _ sm).2
    obtain ⟨w, ew, -⟩ := WP.spec_imp_exists (verify_request_spec E _ hs.key x r)
    have lpk : pk.deref.length < 2 ^ 20 := by
      have c := spec_of_ok (F.server.publicKeyValid a sv) (F.server.publicKeyAgain _ _ _ eg) pk rfl
      rw [F.server.checkPublicKey _ _ sv] at c
      obtain ⟨k | _, e, c⟩ := Leak.bind_eq_ok (m := keygen.validate E.cx pk.deref) c
      · exact (F.lengths.validate _ _ e).2.trans_lt F.maxPk
      · cases Result.ok_injective c
    have W := seeRequest_gives E F.refines K.all kg el (K.few.request O _ x r lpk rng.1 rng.2) ew
    refine ⟨_, val_map _ W, congrArg (fun t => some (true, t)) ?_⟩
    obtain ⟨y, ey, m⟩ := (marked K).blindEvaluate a r x lo hi sv elo ehi
    have ck : a.check = true := congrArg (·.2.2.2.2.2.2) sh
    rw [hlo, hhi, if_pos rng, if_pos ck] at m
    have j := AnyHash.blind_evaluate (pair O) a (server₀ E.cx E.P) r x x _ sh rfl
      (Leak.F.given (b := w) _ fun z ez => by
        obtain rfl : z = w := Result.ok_injective (ez.symm.trans (cx ▸ ew))
        rcases z with _ | z
        · trivial
        · exact ⟨lenV.rel rfl, lenV.rel rfl⟩)
    rw [cx] at j
    split at m
    · exact run₀ j ey m
    · exact (run j ey _ (m.trans (List.append_nil _))).1
  · rename_i rng
    refine ⟨_, rfl, congrArg (fun t => some (true, t)) ?_⟩
    unfold Of.sylvanite_core.api.Server.blind_evaluate.tr
    simp only [server₀, cx, seq_ok elo, seq_ok ehi]
    split
    · rfl
    · rename_i c
      have : hi < r.len := by
        have a : ¬ r.length < lo.val := fun h => c (by simpa [UScalar.lt_equiv] using h)
        simp only [UScalar.lt_equiv, Slice.len_val]; omega
      rw [if_pos this, if_pos this]

theorem match_generate' {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ s, bv s ∈ (specL E β L Good).seed.support → ∃ l o, Val O ((specL E β L Good).keyGen (bv s)) (l, o) ∧
      Gives (fun a b => SkT E a.1 b ∧ a.2 = b.2) ((apiCalls E.cx.s.id twice).generate s) o ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O .keyGen l true ((apiTraces O E.cx.s.id twice).generate s) ∧
      (rest (@Of.sylvanite_core.keygen.generate.sim zeroHash δ.d zeroSim E.cx (.repeat _ 0#u64)) l.2 = [] ↔ o = none) := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv s hs
  have F := K.facts
  have M := marked K
  obtain ⟨o', v', g⟩ := (api_meets (Good := Good) F twice).generate s hs
  obtain ⟨d, hd⟩ := mem_uniformDigest.1 hs
  obtain ⟨b, eb, hb⟩ := withDigest_eq hd
  have ln : s.val.length = num(digestBytes) := by simpa [bv, bytesV] using (congrArg List.length hd).symm
  obtain rfl : b = .make _ s.val ln := by
    have := (eb (fun x => .ok (.Ok x))).symm.trans (dif_pos ln)
    cases Result.ok_injective this; rfl
  set b : Array U8 num(digestBytes)#usize := .make _ s.val ln
  obtain ⟨w, ew, ⟨gl, o⟩, ho, hw⟩ := WP.spec_imp_exists (K.core.generate (toWords d))
  have m1 := M.generate b _ hb
  have m2 := M.fromSeed b _ hb
  rw [digestV_toWords] at ho m1 m2
  have hk : (E.Z.keyGen d).val E.H = some o := by
    rw [← snd_keyGen K.ok]; erw [Comp.val_map, ho]; rfl
  rw [said, ho, thenLoad, hk] at m1 m2
  obtain ⟨x, ex, -⟩ := WP.spec_imp_exists (F.refines.generate (toWords d))
  have pg := (D.run (Of.sylvanite_core.keygen.generate.dec.sound_8 δ.d E.cx _ δ.quiet) ex).symm.trans ew
  have rs := fun p => (run (Keys.keygen (pair O) E.cx (toWords d) (.repeat _ 0#u64)) ex p
    ((Result.ok_injective pg).trans hw)).2
  obtain rfl := (Prod.mk.inj (val_unique v' (hd ▸ spec_keyGen (F.hash ▸ hk)))).2
  obtain ⟨y, ey⟩ := m1.1
  have ey' := (F.server.fromSeed b).trans ey
  have s1 := sims (AnyHash.generate (pair O)) (E.cx.s.id, b) (E.cx.s.id, .repeat _ 0#u8) rfl ey m1.2
  have s2 := sims (AnyHash.from_seed (pair O)) (E.cx.s.id, b) (E.cx.s.id, .repeat _ 0#u8) rfl ey' m2.2
  have ec : (apiCalls E.cx.s.id twice).generate s = andThen (.ok y) fun k =>
      Std.bind (api.Server.to_bytes k.1) fun sk =>
        mapOk (fun srv => (srv, bytesV k.2.val)) (api.Server.load E.cx.s.id sk.deref) := by
    dsimp only; rw [eb, F.server.fromSeed, ite_self, ey]
  have R := spec_of_ok (F.refines.generate (toWords d)) ex
  rw [digestV_toWords] at R
  obtain ⟨o₁, h₁, R⟩ := R
  obtain rfl : o₁ = o := Option.some.inj (h₁.symm.trans hk)
  have eg := (F.server.generate b _ hb).symm.trans ey
  rw [ex] at eg
  simp only [Ends, complete, tracesOn, dif_pos ln, thenTr]
  rw [seq_ok ey, seq_ok ey']
  rcases o₁ with _ | ⟨a, k⟩
  · refine ⟨gl, none, hd ▸ val_keyGen (o := none) ?_, ?_, ⟨_, rfl, congrArg (fun t => some (true, t)) ?_⟩,
      iff_of_true ((congrArg _ (List.append_nil _).symm).trans (rs [])) rfl⟩
    · show (keyGenLoad L d).val _ = _
      rw [show β.typedFn O = E.H from F.hash.symm, keyGenLoad]; erw [Comp.val_bind, ho]; rfl
    · rcases g with g | ⟨_, _, -, c, -⟩
      exacts [.inl g, by cases c]
    · rcases x with _ | e
      · exact R.elim
      rw [via_err] at eg
      cases Result.ok_injective eg
      have r0 : rest (@Of.sylvanite_core.keygen.generate.sim zeroHash δ.d zeroSim E.cx (.repeat _ 0#u64)) gl.2 = [] :=
        (congrArg _ (List.append_nil _).symm).trans (rs [])
      simp only [generated, r0, List.length_nil, Nat.sub_zero, List.take_length, if_true]
      cases twice
      · exact congrArg (· ++ []) ((congrArg (out _) (List.append_nil gl.2).symm).trans s1)
      · exact congrArg (· ++ []) s2
  · obtain ⟨l, hl⟩ := val_loadSk E.H k
    have ne : l ≠ [] := by obtain ⟨_, _, _, _, _, rfl, -⟩ := loadSk_form K.wide k hl; simp
    have ll : loading E k = l := by rw [loading, hl]; rfl
    rcases x with x | e
    swap; · exact R.elim
    obtain ⟨rs', es, -, h2, -⟩ := WP.spec_imp_exists (F.refines.loadSk x.2.deref)
    obtain ⟨srv, rfl, -⟩ := h2 _ a k hk (by rw [deref_val]; exact R.2.2)
    rw [via_ok, es, via_ok] at eg
    cases Result.ok_injective eg
    have dd : (⟨x.2.deref⟩ : alloc.vec.Vec U8).deref = x.2.deref := (Slice.eq_iff _ _).2 (deref_val _)
    rcases g with ⟨_, -, c⟩ | ⟨u, z, e1, c, h1, h2⟩
    · cases c
    cases c
    have vk : (keyGenLoad L d).val (β.typedFn O) = some ((gl.1, gl.2 ++ l), some (a, k)) := by
      rw [show β.typedFn O = E.H from F.hash.symm, keyGenLoad]
      erw [Comp.val_bind, ho, Option.bind_some, Comp.val_map, hl]; rfl
    refine ⟨(gl.1, gl.2 ++ l), _, hd ▸ val_keyGen (Y := parties L E.codec) vk, .inr ⟨u, _, e1, rfl, ⟨h1, rfl⟩, h2⟩,
      ⟨_, rfl, congrArg (fun t => some (true, t)) ?_⟩, iff_of_false (fun c => ne ((rs l).symm.trans c)) nofun⟩
    · rw [ec, andThen_ok, F.server.toBytes, bind_ok', F.server.load] at e1
      simp only [serverOf, dd, es, via_ok, mapOk, good, andThen_ok] at e1
      cases Result.ok_injective e1
      have pl := (M.load x.2.deref d a k hk (by rw [deref_val]; exact R.2.2)).2
      have rl := (reload_eq F h1 [] (by simp only [dd]; exact pl.trans ll)).1
      have r0 : rest (@Of.sylvanite_core.keygen.generate.sim zeroHash δ.d zeroSim E.cx (.repeat _ 0#u64))
        (gl.2 ++ l) = l := rs l
      simp only [generated, r0, List.length_append, Nat.add_sub_cancel, List.take_left', if_neg ne]
      rw [List.append_nil] at rl
      subst ll
      cases twice
      · exact congrArg₂ (· ++ ·) s1 rl.symm
      · exact congrArg₂ (· ++ ·) s2 rl.symm

theorem match_generate {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ s, bv s ∈ (specL E β L Good).seed.support → ∃ l o, Val O ((specL E β L Good).keyGen (bv s)) (l, o) ∧
      Gives (fun a b => SkT E a.1 b ∧ a.2 = b.2) ((apiCalls E.cx.s.id twice).generate s) o ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O .keyGen l true ((apiTraces O E.cx.s.id twice).generate s) :=
  fun K Good twice dp dv s hs => (match_generate' K Good twice dp dv s hs).imp fun _ h => h.imp fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1⟩

theorem match_upkeep {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    ∀ a b, SkT E a b → ∃ l pk, Val O ((specL E β L Good).upkeep b.1) (l, some pk) ∧ (apiCalls E.cx.s.id twice).upkeep a = .ok (.Ok pk) ∧
      Ends (complete E.cx E.P n.minReq n.maxReq c twice) O (.upkeep b.2 ((specL E β L Good).ref b.1)) l true ((apiTraces O E.cx.s.id twice).upkeep a) := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv a b h
  have F := K.facts
  have M := marked K
  obtain ⟨pk₁, v₁, u₁⟩ := (api_meets (Good := Good) F twice).upkeep a b.1 h.1
  obtain rfl := Option.some.inj (Prod.mk.inj (val_unique v₁ (spec_upkeep _))).2
  have sh := server_shape F h.1
  have cx := h.1.cx
  have sv := h.1.server
  obtain ⟨ek, ev, -⟩ := evaluator_eq F h.1
  have ⟨seed, pk, eg, hpk, el, ea, hs, hsk⟩ := h.1
  obtain ⟨e, he⟩ := F.common.same
  have sm := (he seed _).2 rfl
  have kg := (generated_server F.server eg _ sm).2
  obtain ⟨_ | ⟨i, k⟩, hk, R⟩ := spec_of_ok (F.refines.generate _) kg
  · exact R.elim
  have same : k.pk = b.1.1.pk := (encPk_inj (R.2.1.symm.trans hpk)).1
  obtain ⟨l, hl⟩ := val_loadSk E.H k
  have ll : loading E k = l := by rw [loading, hl]; rfl
  obtain ⟨w, -, ⟨gl, o⟩, ho, -⟩ := WP.spec_imp_exists (K.core.generate (e seed))
  have vu : (Leak.upkeep L b.1.1 b.1.2).val (β.typedFn O) = some (gl.1, l ++ gl.2 ++ loadEk E.P) := by
    have : (b.1.2.drop 2).take num(digestBytes) = encD (digestV (e seed)) := by
      rw [← hsk, R.2.2]
      simp [Env.skBytes, Consts.encSk, Consts.header, List.take_left' (length_encD _)]
    rw [show β.typedFn O = E.H from F.hash.symm, Leak.upkeep, show loadSk b.1.1 = loadSk k by unfold loadSk; rw [same]]
    erw [Comp.val_bind, hl, Option.bind_some, this, inv_encD, Comp.val_bind, ho]; rfl
  refine ⟨_, _, val_upkeep (Y := parties L E.codec) vu, u₁, ?_⟩
  obtain ⟨r, er, hr⟩ := WP.spec_imp_exists (F.server.keyRef a sv)
  have e1 : slice b.2 = some pk.deref := by rw [h.2, ← hpk, ← deref_val pk]; exact Cl.slice_bv _
  have e2 : slice ((specL E β L Good).ref b.1) = some r.to_slice := by
    rw [show (specL E β L Good).ref b.1 = bv r.to_slice from
      ((isRef_iff.1 hr).trans (congrArg _ hs.key.kid)).symm.trans (by simp [bv])]
    exact Cl.slice_bv _
  have e3 : api.parse_ref r.to_slice = .ok (.Ok r) := by
    obtain ⟨q | _, eq, hq⟩ := WP.spec_imp_exists (F.common.parseRef r.to_slice)
    · rw [eq, to_slice_inj (a := q) (b := r) ((Slice.eq_iff _ _).2 (by simpa using hq))]
    · simp at hq
  obtain ⟨v, vv⟩ := (K.total O).validate pk.deref r
  have W := seeFull_gives (fun O' => @Api.Total.validate O' (.oracle O') _ (K.total O') pk.deref r) (K.few.full O _ _) vv
  simp only [Ends, complete, e1, e2, e3, Option.bind_some, value_ok]
  refine ⟨_, val_map _ W, congrArg (fun t => some (true, t)) ?_⟩
  have pl := (M.load a.sk.deref _ i k hk (by rw [deref_val]; exact R.2.2)).2
  obtain ⟨r1, r2, r3⟩ := reload_eq F h.1 (gl.2 ++ loadEk E.P) (pl.trans ll)
  have pp := (M.publicKey seed _ a pk r sm eg hr).2
  rw [said, ho] at pp
  have pe := F.server.publicKeyAgain _ _ _ eg
  have j := run₀ (Keys.public_key_ok (pair O) sh pe er (cx ▸ vv)) pe pp
  rw [cx] at j
  simp only [tracesOn, thenTr, Option.elim_some, kept, List.append_assoc, r3, List.length_append,
    Nat.add_sub_cancel, List.take_left']
  rw [seq_ok (a := .Ok a) (by rw [F.server.toBytes, bind_ok', r2]; rfl), r1]
  dsimp only
  rw [seq_ok ev, exported_eq K h.1]
  refine congrArg _ (congrArg _ (Eq.trans (congrArg _ ?_) j))
  simp [entry, checking]
end Sylvanite.Impl.Code
