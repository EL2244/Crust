import Refine.Ogive.Statement.Values
/-! # Lists (section 9) -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Result Rust ogive
open Common hiding fixed
variable (φ : Fns)

/-- The attempt a is the one of the set S that a request names by its pool and index. -/
def Names (S : ℕ) (x : Bytes × ℕ) (a : Attempt) : Prop := a.pool = x.1 ∧ a.j = x.2 ∧ a.set = S
/-- The stock without the attempts of S that a request names. -/
def lessNamed (free : List Attempt) (S : ℕ) (named : List (Bytes × ℕ)) : List Attempt :=
  named.foldl (fun l x => l.eraseP (Names S x ·)) free
namespace Keeper
variable (K : Keeper)
/-- List but for (L3). -/
def listed [Shake] (x : Asked) : Step (Keeper × Bytes) := do
  let g := K.s.g
  let pool := K.pools[← K.pool x.pool]!
  need (x.set = pool.set ∧ (∀ i, has x.approvers i → has x.set i) ∧ size x.approvers = g.τ.T ∧
    (if g.τ.form = .slots then 1 ≤ x.slots ∧ x.slots ≤ 8 else x.slots = 0) ∧ (g.τ.form = .three ∨ pool.link.isSome)) .refused
  need x.attempts.Nodup .refused
  let attempts ← x.attempts.mapM fun y => must .refused (K.free.find? (Names x.set y ·))
  let mu := muOf g.tr x.ctx x.msg
  let d1 := listDigest φ g pool.pid x mu (attempts.map (·.ct))
  need (K.lists.length < 16 ∧ ∀ l ∈ K.lists, l.id ≠ nameOf d1) .refused
  let l : Listing := ⟨nameOf d1, x.pool, d1, mu, x.slots, attempts, .listed, [], d1, 0, .new d1, .new⟩
  pure ({ K with free := lessNamed K.free x.set x.attempts, lists := K.lists ++ [l] },
    pool.links.flatMap (half φ · d1 K.s.i) ++ pool.link.elim [] (across φ g.τ.form · d1))
/-- A refused List changes nothing. -/
def unlessRefused {α : Type} : Step (Keeper × α) → Keeper × Step α | .ok y => (y.1, .ok y.2) | .error w => (K, .error w)
/-- List on an approval of S, ctx and msg for party i of the description did under the key gid. -/
def list [Shake] (b did gid : Bytes) (i S : ℕ) (ctx msg : Bytes) : Keeper × Step Bytes := K.unlessRefused do
  let x ← readList b
  need (did = K.s.g.did ∧ gid = K.s.g.gid ∧ i = K.s.i ∧ x.set = S ∧ x.ctx = ctx ∧ x.msg = msg) .refused
  K.listed φ x
/-- List at a helper. -/
def help [Shake] (b : Bytes) : Keeper × Step Bytes := K.unlessRefused do
  let x ← readList b
  need (¬ has x.approvers K.s.i) .refused
  K.listed φ x
/-- A party that declines a list spends the free attempts that it names, among those whose pools have the set of the request. -/
def decline (b : Bytes) : Keeper × Step Unit := K.unlessRefused do
  let x ← readList b
  pure ({ K with free := lessNamed K.free x.set x.attempts }, ())
end Keeper

/-- The claims on the calls of list.rs, for the relation keeper on the memory of a party. -/
structure ListClaims [ogive.Ext] (keeper : keeper.Keeper → Keeper → Prop) : Prop where
  read : ∀ b : Slice U8, list.read_list b ⦃ r => Gave IsAsked r (readList (bytes b.val)) ⦄
  places : ∀ x a, IsAsked x a → list.Asked.places x ⦃ n => n.val = a.attempts.length ⦄
  approve : ∀ x K (b : Slice U8) did gid i S (ctx msg : Slice U8), keeper x K → b.length ≤ cap →
    list.Keeper.list x b did gid i S ctx msg ⦃ r y =>
      Moves keeper Same (K.list φ (bytes b.val) (bytes did.val) (bytes gid.val) i.val S.val (bytes ctx.val) (bytes msg.val)) r y ⦄
  help : ∀ x K (b : Slice U8), keeper x K → b.length ≤ cap →
    list.Keeper.help x b ⦃ r y => Moves keeper Same (K.help φ (bytes b.val)) r y ⦄
  decline : ∀ x K (b : Slice U8), keeper x K →
    list.Keeper.decline x b ⦃ r y => Moves keeper (fun _ _ => True) (K.decline (bytes b.val)) r y ⦄
end Refine.Ogive
