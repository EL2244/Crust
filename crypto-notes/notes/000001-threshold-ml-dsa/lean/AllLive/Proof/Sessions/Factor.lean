import AllLive.Proof.Sessions.FactorLayer
import Common.Tools.Mean
/-! # Factor: pads are read by their digests -/
noncomputable section
namespace AllLive.Proof.Fac
open Classical Common Common.Hop Common.SmallRange Function
open Finset hiding image
open Par
variable {G : Setting}

abbrev Stem (G : Setting) := Dig × G.Party
def stem (x : AtSeed G) : Stem G := (x.1, x.2.1)
abbrev Place (G : Setting) := (AtSeed G ⊕ Stem G × Dig) ⊕ Rest G
def behind : Place G → Low G
  | .inl (.inl x) => .s (.commit x.1 x.2.1 x.2.2) | .inl (.inr c) => .pads c.1.1 c.1.2 c.2 | .inr z => z.1
abbrev PlaceAns : Place G → Type := Two (Cell (AtSeed G) Dig fun _ : Stem G => G.r.Wraps) Rest.Ans
def behindMap : (z : Place G) → (behind z).Ans → PlaceAns z
  | .inl (.inl _), v => v | .inl (.inr _), v => v | .inr _, v => v
theorem behind_inj : Injective (behind (G := G)) := by
  rintro ((⟨a, b, c⟩ | ⟨⟨a, b⟩, c⟩) | ⟨z, h⟩) ((⟨a', b', c'⟩ | ⟨⟨a', b'⟩, c'⟩) | ⟨z', h'⟩) e <;> simp only [behind] at e <;>
    first | (cases e; rfl) | (subst e; cases h') | (subst e; cases h) | cases e | (subst e; rfl)
def cellLaw : (z : AtSeed G ⊕ Stem G × Dig) → PMF (Cell (AtSeed G) Dig (fun _ : Stem G => G.r.Wraps) z)
  | .inl _ => unif Dig | .inr _ => unif G.r.Wraps
theorem card_dig : Fintype.card Dig = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]

/-- In world true the answers at a seed are a digest and the pads under it. -/
theorem route_true (z : Low G) (k : z.Ans → L G Bool) (T : Tab (Low.Ans (G := G))) :
    lazy (Low.law false) ((((lifted z).via (Rime.Share.Fac.both (factored (Z := fun _ : Stem G => G.r.Wraps) stem))).via
      fun y => behindMap y <$> call (behind y)) >>= k) T = lazy (Low.law false) (splitRoute z >>= k) T := by
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x
    case commit gid j sd =>
      show lazy _ ((Prog.ask (.s (.commit gid j sd)) fun y => .ask (.pads gid j y) fun _ => .ret y) >>= k) T =
        lazy _ (.ask (.s (.commit gid j sd)) .ret >>= k) T
      exact NilasRoot.lazy_congr _ (call (Low.s (.commit gid j sd))) (fun y T => NilasRoot.lazy_drop _ (call (Low.pads gid j y)) _ T) T
    all_goals rfl
  all_goals rfl
theorem lazy_true (ν₀ : (z : AtSeed G ⊕ Stem G × Dig) → PMF (Cell (AtSeed G) Dig (fun _ : Stem G => G.r.Wraps) z))
    (h₀ : ∀ z, ν₀ z = cellLaw z) (P : L G Bool) : lazy (laws ν₀ fun z : Rest G => Low.law false z.1)
    ((P.via lifted).via (Rime.Share.Fac.both (factored (Z := fun _ : Stem G => G.r.Wraps) stem))) (fun _ => none) =
    lazy (Low.law false) (P.via splitRoute) (fun _ => none) := by
  have e : ν₀ = cellLaw := funext h₀
  subst e
  have key := Hop.tables.1 _ _ Bool PlaceAns Low.Ans (laws cellLaw fun z : Rest G => Low.law false z.1)
    (Low.law false) behind behindMap (P.via fun z => (lifted z).via (Rime.Share.Fac.both (factored stem)))
    behind_inj (fun | .inl (.inl _) => PMF.map_id _ | .inl (.inr _) => PMF.map_id _ | .inr _ => PMF.map_id _)
  rw [Common.via_via] at key
  rw [Common.via_via]
  exact key.symm.trans (lazy_route _ route_true _ _)
theorem world_true (σ : PMF (Start G.r)) (A : Adversary G) :
    (factoring Dig (fun _ : Stem G => G.r.Wraps) stem true).chance ((toFactor σ).run A) =
      (stored σ false (redrawn true false) true).chance A := by
  rw [chance_stored, if_pos rfl, factoring, Rime.Share.Fac.box_route, play_toFactor]
  exact congrArg (fun p : PMF Bool => (p true).toReal) (lazy_true _ (fun z => by cases z <;> rfl) _)

/-- The digest and pads at a seed, as a table on one index. -/
abbrev Sl (G : Setting) : Option (Fin G.r.K) → Type | none => Dig | some _ => Pad G.r.bits
instance (w : Option (Fin G.r.K)) : Fintype (Sl G w) := by cases w <;> dsimp only [Sl] <;> infer_instance
instance (w : Option (Fin G.r.K)) : Nonempty (Sl G w) := by cases w <;> dsimp only [Sl] <;> infer_instance
abbrev Sheet (G : Setting) := (w : Option (Fin G.r.K)) → Sl G w
instance (priority := high) sheetFintype : Fintype (Sheet G) :=
  @Pi.instFintype _ _ (fun a b => Classical.propDecidable (a = b)) _ _
def toSheet (p : Dig × G.r.Wraps) : Sheet G | none => p.1 | some k => p.2 k
theorem toSheet_bij : Bijective (toSheet (G := G)) := by
  refine ⟨fun a b e => Prod.ext (congrFun e none) (funext fun k => congrFun e (some k)), fun f => ⟨(f none, fun k => f (some k)), ?_⟩⟩
  funext w; cases w <;> rfl
abbrev Split (G : Setting) := Rest G ⊕ (x : AtSeed G) × Option (Fin G.r.K)
abbrev SplitAns : Split G → Type := Two Rest.Ans fun c : (x : AtSeed G) × Option (Fin G.r.K) => Sl G c.2
def sepRoute : (z : Low G) → Prog (Split G) SplitAns z.Ans :=
  route (fun x => call (R := SplitAns) (Sum.inr ⟨x, none⟩)) (fun x k => call (R := SplitAns) (Sum.inr ⟨x, some k⟩))
    fun z => call (R := SplitAns) (Sum.inl z)
def before : Split G → Low G
  | .inl z => z.1 | .inr ⟨x, none⟩ => .s (.commit x.1 x.2.1 x.2.2) | .inr ⟨x, some k⟩ => .s (.commitPad x.1 x.2.1 x.2.2 k)
def beforeMap : (z : Split G) → (before z).Ans → SplitAns z
  | .inl _, v => v | .inr ⟨_, none⟩, v => v | .inr ⟨_, some _⟩, v => v
theorem before_inj : Injective (before (G := G)) := by
  rintro (⟨z, h⟩ | ⟨⟨a, b, c⟩, _ | k⟩) (⟨z', h'⟩ | ⟨⟨a', b', c'⟩, _ | k'⟩) e <;> simp only [before] at e <;>
    first | (subst e; rfl) | (subst e; cases h) | (subst e; cases h') | (cases e; rfl) | cases e

def mapA : (z : Rest G ⊕ AtSeed G) → Two (Pairs G) Rest.Ans z.swap → Two Rest.Ans (fun _ => Sheet G) z
  | .inl _, v => v | .inr _, v => toSheet v
abbrev pairCall (x : AtSeed G) : Prog (AtSeed G) (fun _ => Dig × G.r.Wraps) (Dig × G.r.Wraps) := call x
theorem routes_low : (fun z => (sepRoute (G := G) z).via fun z => beforeMap z <$> call (before z)) = plainRoute := by
  funext z
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x <;> rfl
  all_goals rfl
def routeP (z : Rest G ⊕ AtSeed G) : Prog (AtSeed G ⊕ Rest G) (Two (Pairs G) Rest.Ans) (Two Rest.Ans (fun _ => Sheet G) z) :=
  mapA z <$> call (R := Two (Pairs G) Rest.Ans) (Sum.swap z)
theorem lazy_false (P : L G Bool) : lazy (laws (fun _ => unif (Dig × G.r.Wraps)) fun z : Rest G => Low.law false z.1)
    (((P.via sepRoute).via curried).via routeP) (fun _ => none) = lazy (Low.law false) (P.via plainRoute) (fun _ => none) := by
  have a := Hop.tables.1 (Rest G ⊕ AtSeed G) (AtSeed G ⊕ Rest G) Bool (Two Rest.Ans fun _ => Sheet G) (Two (Pairs G) Rest.Ans)
    (laws (fun z : Rest G => Low.law false z.1) fun _ => unif (Sheet G)) (laws (fun _ => unif (Dig × G.r.Wraps)) fun z : Rest G => Low.law false z.1)
    Sum.swap mapA ((P.via sepRoute).via curried)
    (fun x y h => by simpa using congrArg Sum.swap h) (by
      rintro (z | x)
      · exact PMF.map_id _
      · exact Common.unif_map_equiv (Equiv.ofBijective _ toSheet_bij))
  have b := Hop.tables.2.1 (Rest G) (AtSeed G) Bool Rest.Ans (fun z : Rest G => Low.law false z.1) (fun _ => Option (Fin G.r.K))
    (fun _ w => Sl G w) (P.via sepRoute)
  have c := Hop.tables.1 _ _ Bool SplitAns Low.Ans (laws (fun z : Rest G => Low.law false z.1) fun c => unif (Sl G c.2))
    (Low.law false) before beforeMap (P.via sepRoute) before_inj (by rintro (z | ⟨x, _ | k⟩) <;> exact PMF.map_id _)
  rw [Common.via_via, routes_low] at c
  have bc := b.trans c.symm
  refine Eq.trans ?_ bc
  exact a
theorem pair_route (P : L G Bool) :
    (P.via lifted).via (Rime.Share.Fac.both pairCall) = ((P.via sepRoute).via curried).via routeP := by
  simp only [Common.via_via]
  congr 1
  funext z
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x <;> rfl
  all_goals rfl
/-- In world false the answers at a seed are uniform pairs. -/
theorem world_false (σ : PMF (Start G.r)) (A : Adversary G) :
    (factoring Dig (fun _ : Stem G => G.r.Wraps) stem false).chance ((toFactor σ).run A) =
      (stored σ false (redrawn false false) true).chance A := by
  rw [chance_stored, if_neg (by decide), ← lazy_false, factoring, Rime.Share.Fac.box_route, play_toFactor, ← pair_route]
end AllLive.Proof.Fac
