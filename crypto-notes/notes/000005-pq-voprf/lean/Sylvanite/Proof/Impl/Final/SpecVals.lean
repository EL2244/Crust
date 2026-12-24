import Sylvanite.Spec.Code.Final.SpecVals
import Sylvanite.Proof.Impl.Final.Meets
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Proof.Math.Protocol.Bytes.Full
import Sylvanite.Proof.Math.Protocol.Bytes.FactsVal
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
/-! The calls of `scheme` under a fixed function, from the values of the wire parties. -/
namespace Sylvanite.Impl.Code
open Final Bridge Function Hash Seeding Suite
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) (O : Bytes → Block)

/-- Strings and typed queries under `O`. -/
noncomputable def both : ∀ q, TR C N q
  | .inl b => O b
  | .inr q => β.typedFn O q

variable {W Good β O}

theorem val_lower {α} {p : Comp (TQ C N) (TR C N) α} {a} (h : p.val (both β O) = some a) :
    Val O (p.subst β.lower) a :=
  Comp.eval_of_val ((Comp.val_subst (R' := RB Bytes Block) O (both β O) β.lower (fun
    | .inl _ => rfl
    | .inr q => β.val_read O q) p).trans h)

@[simp] theorem val_liftR {α} (c : (C.seeding N).M α) :
    (liftR c : Comp (TQ C N) (TR C N) α).val (both β O) = c.val (β.typedFn O) :=
  Comp.val_subst _ _ _ (fun _ => rfl) c

@[simp] theorem val_hashStr (b) : (hashStr b).val (both β O) = some (digest (O b)) := by
  rw [hashStr, Comp.val_map]; rfl

theorem val_up {α γ δ} {c : (C.seeding N).M α} {a} (h : c.val (β.typedFn O) = some a) (f : α → γ)
    (g : γ → δ) : (g <$> (liftR (f <$> c) : Comp (TQ C N) (TR C N) γ)).val (both β O) = some (g (f a)) := by
  rw [Comp.val_map, val_liftR, Comp.val_map, h]; rfl

theorem inv_encD (d : Digest) : partialInv encD (encD d) = some d := partialInv_left encD_injective d

theorem mem_uniformDigest {s} : s ∈ uniformDigest.support ↔ ∃ d, encD d = s := by
  simp [uniformDigest]

theorem spec_derive (m l) : Val O ((spec W Good β).derive m l) (encD (digest (O (deriveIn C m l)))) :=
  val_lower (by simp [Final.typed])

theorem spec_keyGen {d : Digest} {o} (h : ((C.seeding N).keyGen d).val (β.typedFn O) = some o) :
    Val O ((spec W Good β).keyGen (encD d)) (0, o.map fun k =>
      ((k.2, C.encSk d k.1 (β.typedFn O (.inr (.kid2 k.2.π))) k.2.kid), W.pk (k.2.pk, k.2.π))) :=
  val_lower (by
    simp only [Final.typed, inv_encD, attempts]
    erw [val_liftR, Comp.val_bind, Comp.val_map, h]
    rcases o with _ | ⟨a, k⟩ <;> rfl)

theorem spec_blindEval {k t r o}
    (h : ((C.seeding N).wEvaluate W k.1 t (cut r)).val (β.typedFn O) = some o) :
    Val O ((spec W Good β).blindEval k t r) (0, o) :=
  val_lower (by simp only [Final.typed, val_liftR, attempts, Comp.val_map, h]; rfl)

theorem spec_evaluate {k t x o}
    (h : ((C.seeding N).wPrf W k.1.kid k.1.coins.k t x).val (β.typedFn O) = some o) :
    Val O ((spec W Good β).evaluate k t x) (0, o.map encD) :=
  val_lower (val_up h _ _)

theorem spec_verify {k t x o} (y)
    (h : ((C.seeding N).wPrf W k.1.kid k.1.coins.k t x).val (β.typedFn O) = some o) :
    Val O ((spec W Good β).verify k t x y) (0, decide (o.map encD = some y)) :=
  val_lower (by simp only [Final.typed, val_liftR, attempts, Comp.val_map, h]; rfl)

theorem spec_upkeep (k) : Val O ((spec W Good β).upkeep k) (0, some (W.pk (k.1.pk, k.1.π))) :=
  val_lower rfl

theorem spec_validate {pk o} (r)
    (h : ((C.seeding N).wValidate W (cut pk)).val (β.typedFn O) = some o) :
    Val O ((spec W Good β).validate pk r) (0, o.filter fun k => r.all (· = kref C k.kid)) :=
  val_lower (val_up h _ _)

theorem spec_stored {sh o} (r) (h : (loadShort C N sh).val (β.typedFn O) = some o) :
    Val O ((spec W Good β).stored sh r) (0, o.filter fun k => r = kref C k.kid) :=
  val_lower (val_up h _ _)

theorem spec_shorten {b pk π A}
    (e : partialInv (fun k : PubKey C.hashes × List Word => C.encPk k.1 k.2) (cut b) = some (pk, π))
    (hA : C.toA (β.typedFn O (.inl (.inl (.expA pk.seed)))) = some A) :
    Val O ((spec W Good β).shorten b) (some (C.encPk pk (List.ofFn (hash O (tg C.id 0 2) π)))) :=
  val_lower (by
    simp only [Final.typed, e, Comp.val_bind, val_liftR, val_lift, val_hash, Option.bind_some]
    erw [hA]
    simp only [Comp.val_map, val_hashStr]; rfl)

theorem spec_finalize {st r o} (h : ((C.seeding N).wFinalize W st r).val (β.typedFn O) = some o) :
    Val O ((spec W Good β).finalize (some st) r)
      ((0, o.map fun y => List.ofFn fun i => encD (y i)), none) :=
  val_lower (val_up h _ _)

theorem spec_spent (r) : Val O ((spec W Good β).finalize none r) ((0, none), none) := val_lower rfl

variable (W β O) in
/-- Blind on a given seed. -/
noncomputable def body (k : (C.suite N).ClientKey) (t : Bytes) (xs : List Bytes) (rnd : Bytes) :
    ℕ × Option (Bytes × Option (C.suite N).ClientState) :=
  (((partialInv encD rnd).elim (some (0, none)) fun d =>
    ((C.seeding N).wBlind W k t xs d).val (β.typedFn O)).getD (0, none)).map id
    (Option.map (Prod.map id some))

theorem body_eq {k t xs} {d : Digest} {o} (h : ((C.seeding N).wBlind W k t xs d).val (β.typedFn O) = some o) :
    body W β O k t xs (encD d) = (o.1, o.2.map (Prod.map id some)) := by
  rw [body, inv_encD, Option.elim_some, h]; rfl

theorem val_firstSomeN {Q T α : Type} {R : Q → Type} {H : ∀ q : Q, R q} {c : T → Comp Q R (Option α)}
    (h : ∀ t, ((c t).val H).isSome) (ts) : ((firstSomeN c ts).val H).isSome := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (h t)
    rw [firstSomeN, Comp.val_bind, e]
    cases o with
    | none => simpa using ih
    | some a => rfl

theorem val_wBlind (hp : ∀ H st K w m r, ((N.proveCl st K w m r).val H).isSome) (k t xs d) :
    (((C.seeding N).wBlind W k t xs d).val (β.typedFn O)).isSome := by
  unfold wBlind
  split
  swap; · rfl
  rw [Comp.val_map, Option.isSome_map, val_blindN, blindOn, Comp.val_bind, val_hash, Option.bind_some]
  split
  swap; · rfl
  rw [Comp.val_bind, val_forFin (v := fun i => _) fun i => by rw [Comp.val_map, val_hash]; rfl,
    Option.bind_some]
  split_ifs
  · rfl
  rw [val_liftCl]
  refine val_firstSomeN (fun t => ?_) _
  unfold Seeding.blindAttempt
  dsimp only
  split
  swap; · rfl
  split
  swap; · rfl
  rw [Comp.val_bind]
  obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (hp _ _ _ _ _ _)
  erw [e, Option.bind_some]
  cases o
  · rfl
  · dsimp only; split_ifs <;> rfl

theorem spec_blind (hp : ∀ H st K w m r, ((N.proveCl st K w m r).val H).isSome) (k t xs) :
    ((spec W Good β).blind k t xs).eval (R := RB Bytes Block) O =
      uniformDigest.map (body W β O k t xs) := by
  show PMF.bind _ _ = _
  rw [uniformDigest, PMF.map_comp, PMF.map]
  congr 1; funext d
  obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (val_wBlind (W := W) (β := β) (O := O) hp k t xs d)
  rw [Function.comp_apply, Function.comp_apply, body_eq e]
  exact val_lower (p := _ <$> liftR ((C.seeding N).wBlind W k t xs d)) (by
    erw [Comp.val_map, val_liftR, e]; rfl)

theorem not_range {α : Type} {f : α → Bytes} {b} (hf : ∀ a, (f a).length < 2 ^ 32) (h : ¬ Fits b) :
    partialInv f b = none := (partialInv_none (f := f)).2 (by
  rintro ⟨a, rfl⟩; exact h (fits_of_le (hf a)))

theorem cut_long {b} (h : ¬ Fits b) : cut b = [] :=
  if_neg fun c => h (fits_of_le (by omega))

/-- Lengths of the encodings. -/
structure Short (W : (C.suite N).Codec) : Prop where
  tag : ∀ a, (W.tag a).length < 2 ^ 32
  input : ∀ a, (W.input a).length < 2 ^ 32
  resp : ∀ a, (W.resp a).length < 2 ^ 32
  short : ∀ pk (d : Digest), (C.encPk pk (List.ofFn d)).length < 2 ^ 32
  pk : ∀ a, W.pk a ≠ []
  req : ∀ a, W.req a ≠ []
  main : P.nMain < 2 ^ 32

theorem wValidate_nil (s : Short W) : (C.seeding N).wValidate W [] = pure none := by
  rw [wValidate, partialInv_none.2 fun ⟨a, e⟩ => s.pk a e]

theorem wEvaluate_nil (s : Short W) (k t) : (C.seeding N).wEvaluate W k t [] = pure none := by
  rw [wEvaluate, partialInv_none.2 fun ⟨a, e⟩ => s.req a e]; split <;> simp_all

theorem wPrf_long (s : Short W) (kid k) {t x} (h : ¬ Fits t ∨ ¬ Fits x) :
    (C.seeding N).wPrf W kid k t x = pure none := by
  unfold wPrf
  rcases h with h | h
  · rw [not_range s.tag h]
  · rw [not_range s.input h]; split <;> simp_all

theorem kref_fits (kid) : Fits (kref C kid) := fits_of_le (by simp [kref])

theorem filter_none {α} {p : α → Bool} {o : Option α} (h : ∀ a, p a = true → False) :
    o.filter p = none := Option.filter_eq_none_iff.2 fun a _ c => h a c

theorem refuses (s : Short W) (hp : ∀ H st K w m r, ((N.proveCl st K w m r).val H).isSome)
    (hv : ∀ b, (((C.seeding N).wValidate W b).val (β.typedFn O)).isSome) :
    Refuses (spec W Good β) O (body W β O) none where
  seed _ h := by obtain ⟨d, rfl⟩ := mem_uniformDigest.1 h; exact fits_of_le (by simp)
  master _ h := by obtain ⟨d, rfl⟩ := mem_uniformDigest.1 h; exact fits_of_le (by simp)
  derive m _ l := ⟨_, mem_uniformDigest.2 ⟨_, rfl⟩, spec_derive m l⟩
  blindEval k t r h := spec_blindEval (by
    rcases h with h | h
    · rw [wEvaluate, not_range s.tag h]; rfl
    · rw [cut_long h, wEvaluate_nil s]; rfl)
  evaluate k t x h := spec_evaluate (o := none) (by rw [wPrf_long s _ _ h]; rfl)
  verify k t x y h := by
    rcases or_assoc.2 h with h | h
    · exact spec_verify (o := none) y (by rw [wPrf_long s _ _ h]; rfl)
    · obtain ⟨o, e⟩ : ∃ o, ((C.seeding N).wPrf W k.1.kid k.1.coins.k t x).val (β.typedFn O) = some o := by
        unfold wPrf; split
        swap; · exact ⟨_, rfl⟩
        simp only [val_lift, prf, Comp.val_bind, val_hash, Option.bind_some]
        split
        · simp only [Comp.val_bind, val_hash, Option.bind_some]; split_ifs <;> simp
        · exact ⟨_, rfl⟩
      have := spec_verify (Good := Good) y e
      rwa [decide_eq_false (fun c => by
        obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 c; exact h (fits_of_le (by simp)))] at this
  validate pk r h := by
    rcases h with h | ⟨x, rfl, h⟩
    · exact spec_validate (o := none) r (by rw [cut_long h, wValidate_nil s]; rfl)
    · obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 (hv (cut pk))
      have := spec_validate (Good := Good) (some x) e
      exact this.trans (congrArg (fun z => PMF.pure (0, z)) (filter_none fun k c => h (by
        rw [show x = kref C k.kid by simpa using c]; exact kref_fits _)))
  stored sh r h := by
    rcases h with h | h
    · refine spec_stored (o := none) r ?_
      unfold loadShort
      rw [not_range (f := fun k : PubKey C.hashes × Digest => C.encPk k.1 (List.ofFn k.2))
        (fun a => s.short a.1 a.2) h]; rfl
    · obtain ⟨o, e⟩ : ∃ o, (loadShort C N sh).val (β.typedFn O) = some o := by
        unfold loadShort; split
        · exact ⟨_, rfl⟩
        simp only [val_lift, Comp.val_bind, val_hash, Option.bind_some]
        split
        · simp [kidFrom]
        · exact ⟨_, rfl⟩
      have := spec_stored (W := W) (Good := Good) r e
      exact this.trans (congrArg (fun z => PMF.pure (0, z)) (filter_none fun k c => h (by
        rw [show r = kref C k.kid by simpa using c]; exact kref_fits _)))
  blind := spec_blind hp
  blindLong k t xs r h := by
    have : ∀ d, (C.seeding N).wBlind W k t xs d = pure (0, none) := fun d => by
      unfold wBlind
      rcases h with h | h
      · rw [not_range s.tag h]
      · rw [(partialInv_none (f := W.inputs)).2 ?_]
        · split <;> simp_all
        rintro ⟨a, rfl⟩
        rcases h with h | ⟨x, hx, h⟩
        · have := s.main; simp [Codec.inputs] at h; erw [show (C.suite N).P.nMain = P.nMain from rfl] at h; omega
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact h (fits_of_le (s.input _))
    unfold body
    cases partialInv encD r
    · rfl
    · rw [Option.elim_some]; erw [this]; rfl
  finalize st r h := by
    cases st with
    | none => exact spec_spent r
    | some st => exact spec_finalize (o := none) (by rw [wFinalize, not_range s.resp h]; rfl)

end Sylvanite.Impl.Code
