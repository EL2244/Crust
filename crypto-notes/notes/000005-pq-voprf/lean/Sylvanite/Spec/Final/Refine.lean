import Sylvanite.Spec.Final.Client
/-!
Changes of oracle and of leakage, and what it means that one scheme (the code) computes another
(the specification).
-/
namespace Sylvanite.Final
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak Leak' : Type}

/-- The scheme with each of its hash queries answered by the program `ι`. -/
@[reducible] def Scheme.lower (S : Scheme Q' R' Leak) (ι : ∀ q, Comp Q R (R' q)) : Scheme Q R Leak :=
  { S with
    derive := fun m l => (S.derive m l).subst ι
    keyGen := fun s => (S.keyGen s).subst ι
    blindEval := fun k t r => (S.blindEval k t r).subst ι
    evaluate := fun k t x => (S.evaluate k t x).subst ι
    verify := fun k t x y => (S.verify k t x y).subst ι
    upkeep := fun k => (S.upkeep k).subst ι
    validate := fun pk r => (S.validate pk r).subst ι
    shorten := fun pk => (S.shorten pk).subst ι
    stored := fun sh r => (S.stored sh r).subst ι
    blind := fun k t xs => (S.blind k t xs).subst ι
    finalize := fun st r => (S.finalize st r).subst ι
    fn := fun pk r t x => (S.fn pk r t x).subst ι }

/-- The model in which the queries `Q'` are answered by the programs `ι`, and count one each. -/
@[reducible] noncomputable def Model.via (M : Model Q R) (ι : ∀ q, Comp Q R (R' q)) : Model Q' R' :=
  { M with
    step := fun
      | .inl e, s => M.step (.inl e) s
      | .inr q, s => (ι q).run (fun q => M.step (.inr q)) s }

/-- The scheme that leaks `f l` where `S` leaks `l`. -/
@[reducible] def Scheme.mapLeak (S : Scheme Q R Leak) (f : Leak → Leak') : Scheme Q R Leak' :=
  { S with
    keyGen := fun s => Prod.map f id <$> S.keyGen s
    blindEval := fun k t r => Prod.map f id <$> S.blindEval k t r
    evaluate := fun k t x => Prod.map f id <$> S.evaluate k t x
    verify := fun k t x y => Prod.map f id <$> S.verify k t x y
    upkeep := fun k => Prod.map f id <$> S.upkeep k
    validate := fun pk r => Prod.map f id <$> S.validate pk r
    stored := fun sh r => Prod.map f id <$> S.stored sh r
    blind := fun k t xs => Prod.map f id <$> S.blind k t xs
    finalize := fun st r => Prod.map (Prod.map f id) id <$> S.finalize st r }

/-- The two laws are the sides of a joint law on which `r` holds. -/
def Coupled {α β : Type} (r : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∃ c : PMF (α × β), c.map Prod.fst = p ∧ c.map Prod.snd = p' ∧ ∀ x ∈ c.support, r x.1 x.2

/-- Equal leakage, and both calls fail or their results are related. -/
def Both {α β : Type} (r : α → β → Prop) (x : Leak × Option α) (y : Leak × Option β) : Prop :=
  x.1 = y.1 ∧ Option.Rel r x.2 y.2

/-- Under the hash function `H`, every call of `S` shows what the same call of `S'` shows, and
keeps keys and sessions related. Seeds and master secrets are those that the games draw, and `shorten` is
compared on keys that validate. -/
structure Scheme.Refines (S S' : Scheme Q R Leak) (H : ∀ q, R q) where
  sk : S.SK → S'.SK → Prop
  ck : S.CK → S'.CK → Prop
  st : S.St → S'.St → Prop
  consts : S.nOut = S'.nOut ∧ S.out = S'.out ∧ S.seed = S'.seed ∧ S.master = S'.master ∧
    S.reqId = S'.reqId
  derive : ∀ m ∈ S.master.support, ∀ l, ∃ s ∈ S.seed.support,
    (S.derive m l).eval H = PMF.pure s ∧ (S'.derive m l).eval H = PMF.pure s
  keyGen : ∀ s ∈ S.seed.support, Coupled (Both fun a b => sk a.1 b.1 ∧ a.2 = b.2)
    ((S.keyGen s).eval H) ((S'.keyGen s).eval H)
  names : ∀ a b, sk a b → S.secret a = S'.secret b ∧ S.ref a = S'.ref b
  blindEval : ∀ a b t r, sk a b → (S.blindEval a t r).eval H = (S'.blindEval b t r).eval H
  evaluate : ∀ a b t x, sk a b → (S.evaluate a t x).eval H = (S'.evaluate b t x).eval H
  verify : ∀ a b t x y, sk a b → (S.verify a t x y).eval H = (S'.verify b t x y).eval H
  upkeep : ∀ a b, sk a b → (S.upkeep a).eval H = (S'.upkeep b).eval H
  validate : ∀ pk r, Coupled (Both ck) ((S.validate pk r).eval H) ((S'.validate pk r).eval H)
  shorten : ∀ pk r l a, (l, some a) ∈ ((S.validate pk r).eval H).support →
    (S.shorten pk).eval H = (S'.shorten pk).eval H
  stored : ∀ sh r, Coupled (Both ck) ((S.stored sh r).eval H) ((S'.stored sh r).eval H)
  cref : ∀ a b, ck a b → S.cref a = S'.cref b
  blind : ∀ a b t xs, ck a b → Coupled (Both fun x y => x.1 = y.1 ∧ st x.2 y.2)
    ((S.blind a t xs).eval H) ((S'.blind b t xs).eval H)
  finalize : ∀ a b r, st a b → Coupled (fun x y => x.1 = y.1 ∧ st x.2 y.2)
    ((S.finalize a r).eval H) ((S'.finalize b r).eval H)
  fn : ∀ pk r t x, (S.fn pk r t x).eval H = (S'.fn pk r t x).eval H

end Sylvanite.Final
