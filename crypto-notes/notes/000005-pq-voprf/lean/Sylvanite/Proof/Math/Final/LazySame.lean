import Sylvanite.Proof.Math.Final.LazyNear
import Sylvanite.Spec.Final.RedEcho
/-! Every honest program returns the same whether it reads through `lazyRead` or through the
bridge, so `lazy` computes `scheme` under every hash function. -/
namespace Sylvanite.Final
open _root_.Sylvanite.Comp Suite Seeding Bridge Hash Nizk Consts
open Function (partialInv)

section Generic
variable {Q : Type} {R : Q → Type} {Leak : Type} (H H' : ∀ q, R q)

structure Scheme.Stable (S : Scheme Q R Leak) : Prop where
  derive : ∀ m l, SameLaw H H' (S.derive m l)
  keyGen : ∀ s, SameLaw H H' (S.keyGen s)
  blindEval : ∀ k t r, SameLaw H H' (S.blindEval k t r)
  evaluate : ∀ k t x, SameLaw H H' (S.evaluate k t x)
  verify : ∀ k t x y, SameLaw H H' (S.verify k t x y)
  upkeep : ∀ k, SameLaw H H' (S.upkeep k)
  validate : ∀ pk r, SameLaw H H' (S.validate pk r)
  shorten : ∀ pk, SameLaw H H' (S.shorten pk)
  stored : ∀ sh r, SameLaw H H' (S.stored sh r)
  blind : ∀ k t xs, SameLaw H H' (S.blind k t xs)
  finalize : ∀ st r, SameLaw H H' (S.finalize st r)
  fn : ∀ pk r t x, SameLaw H H' (S.fn pk r t x)

variable {S : Scheme Q R Leak}

structure Scheme.ClientSim.Stable (X : S.ClientSim) : Prop where
  start : ∀ k t l, SameLaw H H' (X.start k t l)
  finish : ∀ st r, SameLaw H H' (X.finish st r)
  fn : ∀ k d t x, SameLaw H H' (X.fn k d t x)

structure Scheme.Last.Stable (L : S.Last) : Prop where
  name : ∀ r, SameLaw H H' (L.name r)
  point : ∀ k t x, SameLaw H H' (L.point k t x)
  permit : ∀ r t n, SameLaw H H' (L.permit r t n)
  verdict : ∀ r t n m b, SameLaw H H' (L.verdict r t n m b)

structure Scheme.Echo.Stable {X : S.ClientSim} (E : S.Echo X) : Prop where
  reply : ∀ st, SameLaw H H' (E.reply st)
  again : ∀ pk t q r, SameLaw H H' (E.again pk t q r)

theorem Coupled.diag {α : Type} {r : α → α → Prop} (h : ∀ a, r a a) {p p' : PMF α} (e : p = p') :
    Coupled r p p' :=
  ⟨p.map fun a => (a, a), (PMF.map_comp ..).trans (PMF.map_id _),
    (PMF.map_comp ..).trans ((PMF.map_id p).trans e), by
      intro x hx; obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx; exact h a⟩

theorem Both.refl {α : Type} {r : α → α → Prop} (h : ∀ a, r a a) (x : Leak × Option α) :
    Both r x x := ⟨rfl, by cases x.2; exacts [.none, .some (h _)]⟩

variable {H H'} {Q₀ : Type} {R₀ : Q₀ → Type} {O : ∀ q, R₀ q} {ι ι' : ∀ q, Comp Q₀ R₀ (R q)}
  (hι : ∀ q, (ι q).eval O = PMF.pure (H q)) (hι' : ∀ q, (ι' q).eval O = PMF.pure (H' q))
include hι hι'

theorem _root_.Sylvanite.SameLaw.subst {α} {c : Comp Q R α} (h : SameLaw H H' c) :
    (c.subst ι).eval O = (c.subst ι').eval O :=
  (eval_subst_of _ _ _ hι c).trans (h.trans (eval_subst_of _ _ _ hι' c).symm)

/-- If `ι` reads the queries of `S` as `H` and `ι'` as `H'`, `S` acts alike under both, and `derive` gives under `H`
one seed that `S.seed` can give, then the scheme read through `ι` computes the one read through `ι'`. -/
noncomputable def Scheme.Stable.refines (h : S.Stable H H')
    (hd : ∀ m l, ∃ s ∈ S.seed.support, (S.derive m l).eval H = PMF.pure s) :
    (S.lower ι).Refines (S.lower ι') O where
  sk := Eq
  ck := Eq
  st := Eq
  consts := ⟨rfl, rfl, rfl, rfl, rfl⟩
  derive m _ l := (hd m l).imp fun _ e => ⟨e.1, (eval_subst_of _ _ _ hι _).trans e.2,
    (eval_subst_of _ _ _ hι' _).trans ((h.derive m l).symm.trans e.2)⟩
  keyGen s _ := .diag (Both.refl fun _ => ⟨rfl, rfl⟩) ((h.keyGen s).subst hι hι')
  names := by rintro a _ rfl; exact ⟨rfl, rfl⟩
  blindEval := by rintro a _ t r rfl; exact (h.blindEval ..).subst hι hι'
  evaluate := by rintro a _ t r rfl; exact (h.evaluate ..).subst hι hι'
  verify := by rintro a _ t x y rfl; exact (h.verify ..).subst hι hι'
  upkeep := by rintro a _ rfl; exact (h.upkeep _).subst hι hι'
  validate pk r := .diag (Both.refl fun _ => rfl) ((h.validate ..).subst hι hι')
  shorten pk _ _ _ _ := (h.shorten pk).subst hι hι'
  stored sh r := .diag (Both.refl fun _ => rfl) ((h.stored ..).subst hι hι')
  cref := by rintro a _ rfl; rfl
  blind := by
    rintro a _ t xs rfl; exact .diag (Both.refl fun _ => ⟨rfl, rfl⟩) ((h.blind ..).subst hι hι')
  finalize := by
    rintro a _ r rfl; exact .diag (fun _ => ⟨rfl, rfl⟩) ((h.finalize ..).subst hι hι')
  fn pk r t x := (h.fn ..).subst hι hι'

end Generic

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (okCl : N.cl.Proof → Prop) (okPk : N.pk.Proof → Prop)

/-- The functions agree on strings and for the protocol, parsed proofs and those of generated keys are `ok`, and
KeyGen uses no coins. -/
structure Alike (H H' : ∀ q, TR C N q) : Prop where
  str : ∀ b, H (.inl b) = H' (.inl b)
  near : (C.seeding N).Near okCl okPk (fun q => H (.inr q)) fun q => H' (.inr q)
  pk : ∀ b a, cut b = W.pk a → okPk a.2
  req : ∀ b r, cut b = W.req r → okCl r.π
  key : ∀ G seed a sk, ((C.seeding N).keyGen seed).val G = some (some (a, sk)) → okPk sk.π
  det : ∀ G seed, ∃ o, ((C.seeding N).keyGen seed).val G = some o

/-- The programs of parties with leakage return the same law under `G` and `G'`, and generated keys have `okPk` proofs. -/
structure Parties.Stable {Leak} (Y : Parties C N Leak) (G G' : ∀ q, (C.seeding N).R q) : Prop where
  keyGen : ∀ s, SameLaw G G' (Y.keyGen s)
  key : ∀ s l a sk, (l, some (a, sk)) ∈ ((Y.keyGen s).eval G').support → okPk sk.π
  validate : ∀ b, SameLaw G G' (Y.validate b)
  load : ∀ b, SameLaw G G' (Y.load b)
  blind : ∀ k t xs r, SameLaw G G' (Y.blind k t xs r)
  blindEval : ∀ k t r, SameLaw G G' (Y.blindEval k t r)
  finalize : ∀ st r, SameLaw G G' (Y.finalize st r)
  evaluate : ∀ k t x, SameLaw G G' (Y.evaluate k t x)
  verify : ∀ k t x y, SameLaw G G' (Y.verify k t x y)
  upkeep : ∀ k b, SameLaw G G' (Y.upkeep k b)

theorem partialInv_eq {α β} {f : α → β} {b a} (h : partialInv f b = some a) : b = f a := by
  unfold partialInv at h
  split_ifs at h with e
  exact e.choose_spec.symm.trans (congrArg f (Option.some.inj h))

namespace Alike
variable {W okCl okPk} {H H' : ∀ q, TR C N q} (h : Alike W okCl okPk H H') (Good : P.PkWit → Prop)
include h

theorem hashStr (b) : SameLaw H H' (Final.hashStr b) := (SameLaw.ask (h.str b)).map _

theorem wValidate (b) :
    SameLaw (fun q => H (.inr q)) (fun q => H' (.inr q)) ((C.seeding N).wValidate W (cut b)) := by
  unfold Seeding.wValidate; split
  · rename_i e; exact Near.lift (h.near.checkKey _ (h.pk _ _ (partialInv_eq e)))
  · exact .pure _

theorem wPrf (kid k t x) :
    SameLaw (fun q => H (.inr q)) (fun q => H' (.inr q)) ((C.seeding N).wPrf W kid k t x) := by
  unfold Seeding.wPrf; split
  · exact Near.lift (h.near.prf ..)
  · exact .pure _

theorem attempts : (attempts W).Stable okPk (fun q => H (.inr q)) fun q => H' (.inr q) where
  keyGen s := (h.near.keyGen s).map _
  key s l a sk e := by
    obtain ⟨o, ho⟩ := h.det (fun q => H' (.inr q)) s
    replace e := (eval_map _ _ _).subst (motive := fun p : PMF _ => _ ∈ p.support) e
    erw [eval_of_val ho, PMF.pure_map, PMF.mem_support_pure_iff] at e
    exact h.key _ _ _ _ (ho.trans (congrArg some (congrArg Prod.snd e).symm))
  validate b := (h.wValidate b).map _
  load b := by
    refine SameLaw.map ?_ _
    unfold loadShort; split
    · exact .pure _
    refine (Near.lift (h.near.hsh _)).bind fun r => ?_
    split
    · exact (h.near.kidFrom ..).bind fun _ => .pure _
    · exact .pure _
  blind k t xs r := by
    change SameLaw _ _ ((C.seeding N).wBlind W k t xs r)
    unfold Seeding.wBlind; split
    · exact (h.near.blindN ..).map _
    · exact .pure _
  blindEval k t r := by
    refine SameLaw.map ?_ _
    unfold Seeding.wEvaluate; split
    · rename_i e; exact (Near.lift (h.near.evaluate _ _ (h.req _ _ (partialInv_eq e)))).map _
    · exact .pure _
  finalize st r := by
    refine SameLaw.map ?_ _
    unfold Seeding.wFinalize; split
    · exact Near.lift (h.near.finalize ..)
    · exact .pure _
  evaluate k t x := (h.wPrf ..).map _
  verify k t x y := (h.wPrf ..).map _
  upkeep _ _ := .pure _

theorem keyFn (ck δ t x) :
    SameLaw (fun q => H (.inr q)) (fun q => H' (.inr q)) (keyFn W Good ck δ t x) := by
  unfold Final.keyFn; split
  swap; · exact .pure _
  refine Near.lift ((h.near.hsh _).bind fun r => ?_)
  split
  · refine (h.near.hsh _).bind fun _ => ?_
    dsimp only; split
    · exact .pure _
    · exact (h.near.hsh _).map _
  · exact .pure _

theorem typed {Leak} {Y : Parties C N Leak}
    (y : Y.Stable okPk (fun q => H (.inr q)) fun q => H' (.inr q)) : (typed W Y Good).Stable H H' where
  derive m l := (h.hashStr _).map _
  keyGen s := by
    simp only [Final.typed]; split
    · exact .pure _
    refine .liftR ((y.keyGen _).bind' fun ⟨l, o⟩ e => ?_)
    rcases o with _ | ⟨a, sk⟩
    · exact .pure _
    · exact (h.near.x _ (by rintro _ ⟨⟩; exact y.key _ _ _ _ e)).bind fun _ => .pure _
  blindEval k t r := .liftR (y.blindEval ..)
  evaluate k t x := (SameLaw.liftR (y.evaluate ..)).map _
  verify k t x o := .liftR (y.verify ..)
  upkeep k := (SameLaw.liftR (y.upkeep ..)).map _
  validate pk r := (SameLaw.liftR (y.validate _)).map _
  shorten b := by
    simp only [Final.typed]; split
    · exact .pure _
    refine (SameLaw.liftR (Near.lift (h.near.hsh _))).bind fun r => ?_
    split
    · exact (h.hashStr _).map _
    · exact .pure _
  stored sh r := (SameLaw.liftR (y.load _)).map _
  blind k t xs := (SameLaw.coin _).bind fun _ => (SameLaw.liftR (y.blind ..)).map _
  finalize
    | none, _ => .pure _
    | some _, _ => (SameLaw.liftR (y.finalize ..)).map _
  fn pk _ t x := .liftR ((h.wValidate pk).bind fun | none => .pure _ | some _ => h.keyFn ..)

theorem goodKey (pk r) : SameLaw H H' (goodKey W Good pk r) :=
  .liftR ((h.wValidate pk).bind fun | none => .pure _ | some _ => .pure _)

theorem clientSim : (clientSim W Good).Stable H H' where
  start k t l := by
    simp only [Final.clientSim]; split
    · split
      · exact .pure _
      · exact (SameLaw.liftR (Near.lift (h.near.dummyBlind ..))).map _
    · exact .pure _
  finish
    | none, _ => .pure _
    | some (_, _, _, _), r => by
      simp only [Final.clientSim]; split
      · exact .pure _
      · exact (SameLaw.liftR (Near.lift (h.near.simAccept ..))).map _
  fn k d t x := .liftR (h.keyFn ..)

theorem lastT : (lastT W Good).Stable H H' where
  name _ := .pure _
  point k t x := by
    simp only [Final.lastT]; split
    swap; · exact .pure _
    refine .liftR (Near.lift ((h.near.hsh _).bind fun r => ?_))
    split
    · exact (h.near.hsh _).bind fun _ => .pure _
    · exact .pure _
  permit r t n := by
    simp only [Final.lastT]; split
    · split
      · exact .pure _
      · exact (SameLaw.liftR (Near.lift (h.near.hsh _))).map _
    · exact .pure _
  verdict _ _ _ _ _ := .pure _

theorem echo : (echo W Good).Stable H H' where
  reply
    | none => .pure _
    | some (_, _, _, _) => .liftR ((Near.lift (h.near.respond ..)).map _)
  again pk t q r := by
    refine (SameLaw.liftR ?_).map _
    unfold Final.again; split
    swap; · exact .pure _
    rename_i e
    refine (h.wValidate pk).bind fun o => ?_
    rcases o with _ | ck
    · exact .pure _
    refine Near.lift ((h.near.hsh _).bind fun r => ?_)
    split
    · exact (Near.liftCl (h.near.verifyCl _ _ _ (h.req _ _ (partialInv_eq e)))).map _
    · exact .pure _

end Alike

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

/-- What the bridge returns under `O`. -/
noncomputable def fullFn (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) (O : Bytes → Block) :
    ∀ q, TR C N q
  | .inl b => O b
  | .inr q => β.typedFn O q

theorem eval_lower (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) (O q) :
    (β.lower q).eval (R := RB Bytes Block) O = PMF.pure (fullFn β O q) := by
  cases q; exacts [rfl, eval_of_val (β.val_read O _)]

theorem det_keyGen {S : Suite} {Z : Seeding S} (d : ∀ pk A w m r, (Z.provePk pk A w m r).Det) (G seed) :
    ∃ o, (Z.keyGen seed).val G = some o := by
  rw [val_keyGen]
  generalize List.finRange _ = l
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons a l ih =>
    have : ∃ o, (Z.keyAttempt (keyTapeOf G seed a)).val (induced G) = some o := by
      simp only [Seeding.keyAttempt, val_bind, val_hash, Option.bind_some]
      split
      swap; · exact ⟨_, rfl⟩
      split_ifs
      swap; · exact ⟨_, rfl⟩
      split
      swap; · exact ⟨_, rfl⟩
      rename_i r _
      obtain ⟨o, ho⟩ := (d _ _ _ _ r).eval_pure fun q => induced G (.inr (.inr q))
      rw [val_bind, val_liftPk, (d ..).val_of_eval ho]
      cases o <;> exact ⟨_, rfl⟩
    obtain ⟨_ | o, ho⟩ := this
    · rw [val_firstSome_none (by rw [val_map, ho]; rfl)]; exact ih
    · exact ⟨_, val_firstSome_some (by rw [val_map, ho]; rfl)⟩

variable (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k) (O : Bytes → Block)
include s z

theorem lazy_agree : Alike (C.wire c k) ((C.clCodec c).Wf c.l) (ShortPk C k)
    (lazyFn O (bridge h (proofBytes h f))) (fullFn (bridge h (proofBytes h f)) O) where
  str _ := rfl
  near := lazy_near O h f s z
  pk _ _ e := wf_of_cut_pk h f e
  req _ _ e := (wf_of_cut_req h f e).1
  key _ _ _ _ e := ⟨(cut_pk h f s e).2.2, (cut_pk h f s e).2.1⟩
  det := det_keyGen fun _ _ _ _ _ => det_prove ..

/-- **`lazy` computes `scheme`** under every hash function. -/
noncomputable def lazy_refines (Good) :
    (lazy (bridge h (proofBytes h f)) (C.wire c k) (attempts (C.wire c k)) Good).Refines
      (scheme (C.wire c k) (attempts (C.wire c k)) Good (bridge h (proofBytes h f))) O :=
  ((lazy_agree h f s z O).typed Good (lazy_agree h f s z O).attempts).refines (eval_lazyRead O _)
    (eval_lower _ O) fun m l => ⟨_, (PMF.mem_support_map_iff _ _ _).2
      ⟨_, PMF.mem_support_uniformOfFintype _, rfl⟩, by
        simp only [typed, hashStr, eval_map, eval_ask, PMF.pure_map]; rfl⟩

theorem lazy_goodKey (Good pk r) :
    ((goodKey (C.wire c k) Good pk r).subst (lazyRead (bridge h (proofBytes h f)))).eval O =
      ((goodKey (C.wire c k) Good pk r).subst (bridge h (proofBytes h f)).lower).eval O :=
  ((lazy_agree h f s z O).goodKey Good pk r).subst (eval_lazyRead O _) (eval_lower _ O)

end Sylvanite.Final
