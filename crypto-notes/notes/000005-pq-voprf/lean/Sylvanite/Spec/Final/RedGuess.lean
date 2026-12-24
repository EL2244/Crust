import Sylvanite.Spec.Final.RedOne
/-! From many keys to one: guess the key that is attacked, and run the other servers. -/
namespace Sylvanite.Final.Scheme
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- Programs that call the one-key game. -/
abbrev OneProg (M : Model Q R) (Leak : Type) := M.Adv One fun q => q.srv.Ans Leak

/-- A call that the reduction answers with its own keys. -/
noncomputable def ownCall (q : Srv) (s : S.Servers × Bool) :
    OneProg M Leak (q.Ans Leak × (S.Servers × Bool)) :=
  (fun o => (o.1, o.2, s.2)) <$> alone (hon (S.servers q s.1))

/-- Key number `i` is the challenge `k`. The bit tells whether it has been announced. -/
noncomputable def others (i : ℕ) (k : List Leak × Option (Bytes × Bytes)) :
    ∀ q : Srv, S.Servers × Bool → OneProg M Leak (q.Ans Leak × (S.Servers × Bool))
  | .key src, s => if s.1.keys.length ≠ i then S.ownCall (.key src) s else
      (fun o => (if o.1.isSome then k else ([], none),
        { o.2 with keys := o.2.keys ++ [none] }, o.1.isSome)) <$> alone (hon (S.newSeed src s.1))
  | .eval j t r, s => if j = i ∧ s.2 then (·, s) <$> call (One.eval t r) else S.ownCall (.eval j t r) s
  | .check j t x y, s =>
      if j = i ∧ s.2 then (·, s) <$> call (One.check t x y) else S.ownCall (.check j t x y) s
  | .upkeep j, s => if j = i ∧ s.2 then (·, s) <$> call One.upkeep else S.ownCall (.upkeep j) s
  | q, s => S.ownCall q s

/-- The one-key forger for an adversary that asks for at most `u` keys. -/
noncomputable def guess (u : ℕ) [NeZero u] (A : M.Adv Srv (Srv.Ans Leak) Forgery) : OneAdv M Leak :=
  fun k => do
    let i ← Comp.coin (PMF.uniformOfFintype (Fin u))
    (fun o => o.1.2) <$> wrap (S.others i k) A ({}, false)

end Sylvanite.Final.Scheme
