import AllLive.Proof.Sessions.Shared
import Common.Ladder.Proof.Convolve
/-! # The digest and the pads at one seed as one cell -/
noncomputable section
namespace AllLive.Proof.Merge
open Classical Function Common Common.Hop
variable {G : Setting}

/-- A group's name, a party and a seed. -/
abbrev Spot (G : Setting) := (Dig × G.Party) × Seed
abbrev Joined (G : Setting) : Low G ⊕ Spot G → Type := Two Low.Ans fun _ => Dig × G.r.Wraps
def joinedLaw (G : Setting) : (z : Low G ⊕ Spot G) → PMF (Joined G z) := laws (Low.law false) fun _ => unif _
/-- The digest and the pads are read from the cell of their seed. -/
def merge : (z : Low G) → Prog _ (Joined G) z.Ans
  | .s (.commit gid j sd) => .ask (.inr ((gid, j), sd)) fun v => .ret v.1
  | .s (.commitPad gid j sd k) => .ask (.inr ((gid, j), sd)) fun v => .ret (v.2 k)
  | z => .ask (.inl z) .ret

abbrev Slot (G : Setting) : Option (Fin G.r.K) → Type | none => Dig | some _ => Pad G.r.bits
instance (w : Option (Fin G.r.K)) : Fintype (Slot G w) := by cases w <;> dsimp only [Slot] <;> infer_instance
instance (w : Option (Fin G.r.K)) : Nonempty (Slot G w) := by cases w <;> dsimp only [Slot] <;> infer_instance
abbrev Sheet (G : Setting) := (w : Option (Fin G.r.K)) → Slot G w
instance (priority := high) : Fintype (Sheet G) := @Pi.instFintype _ _ (fun a b => Classical.propDecidable (a = b)) _ _
def toSheet (p : Dig × G.r.Wraps) : Sheet G | none => p.1 | some k => p.2 k
theorem toSheet_bij : Bijective (toSheet (G := G)) := by
  refine ⟨fun a b e => Prod.ext (congrFun e none) (funext fun k => congrFun e (some k)), fun f => ⟨(f none, fun k => f (some k)), ?_⟩⟩
  funext w; cases w <;> rfl
abbrev Split (G : Setting) := Low G ⊕ (_ : Spot G) × Option (Fin G.r.K)
abbrev SplitAns : Split G → Type := Two Low.Ans fun c : (_ : Spot G) × Option (Fin G.r.K) => Slot G c.2
def apart : Low G → Split G
  | .s (.commit gid j sd) => .inr ⟨((gid, j), sd), none⟩ | .s (.commitPad gid j sd k) => .inr ⟨((gid, j), sd), some k⟩ | z => .inl z
def back : Split G → Low G
  | .inl z => z | .inr ⟨x, none⟩ => .s (.commit x.1.1 x.1.2 x.2) | .inr ⟨x, some k⟩ => .s (.commitPad x.1.1 x.1.2 x.2 k)
theorem back_apart (z : Low G) : back (apart z) = z := by
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x <;> rfl
  all_goals rfl
def apartMap : (z : Low G) → SplitAns (apart z) → z.Ans
  | .s (.commit ..), v | .s (.commitPad ..), v | .s (.expandA _), v | .s (.expandS _), v | .s (.deal ..), v | .s (.parcelPad _), v
  | .s (.parcelTag ..), v | .s (.parcel _), v | .s (.group _), v | .s (.token ..), v | .s (.seed _), v | .s (.nonce ..), v
  | .s (.session ..), v | .s (.label ..), v | .s (.scorePad ..), v | .s (.coin ..), v | .s (.mask ..), v
  | .f _, v | .lasting .., v | .name _, v | .under .., v | .tok _, v | .pads .., v | .mk .., v => v
def sheetMap : (z : Low G ⊕ Spot G) → Joined G z → Two Low.Ans (fun _ => Sheet G) z | .inl _, v => v | .inr _, v => toSheet v
theorem lazy_merge (p : L G Bool) : lazy (joinedLaw G) (p.via merge) (fun _ => none) = lazy (Low.law false) p fun _ => none := by
  have a := Hop.tables.1 _ _ Bool Low.Ans SplitAns (Low.law false) (laws (Low.law false) fun c => unif (Slot G c.2)) apart apartMap p
    (LeftInverse.injective back_apart) (by
      rintro (x | _ | _ | _ | _ | _ | _ | _)
      · cases x <;> exact PMF.map_id _
      all_goals exact PMF.map_id _)
  have b := Hop.tables.2.1 (Low G) (Spot G) Bool Low.Ans (Low.law false) (fun _ => Option (Fin G.r.K)) (fun _ w => Slot G w)
    (p.via fun z => apartMap z <$> call (apart z))
  have c := Hop.tables.1 _ _ Bool (Two Low.Ans fun _ => Sheet G) (Joined G) (laws (Low.law false) fun _ => unif (Sheet G)) (joinedLaw G) id
    sheetMap ((p.via fun z => apartMap z <$> call (apart z)).via curried) injective_id (by
      rintro (z | x)
      · exact PMF.map_id (Low.law false z)
      · exact Common.unif_map_equiv (Equiv.ofBijective _ toSheet_bij))
  refine Eq.trans ?_ (c.trans (b.trans a))
  simp only [Common.via_via]
  congr 2
  funext z
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x <;> rfl
  all_goals rfl
/-- The chance of a game on the joined cells. -/
theorem chance_merged (ρ) (m : Sim G (Low.Ans (G := G))) (sharp) (A : Adversary G) : (stored ρ false m sharp).chance A =
    (avg (lawWith (Couple.lazyHost (joinedLaw G)) (wholeRun (m.via merge) ρ sharp A) fun _ => none) fun r => indB r.1).toReal := by
  rw [stored, chance_on, Couple.law_lazy, ← Couple.avg_map' _ Prod.fst indB, avg_true, ← lazy_eq_map, ← wholeRun_via, lazy_merge]; rfl
end AllLive.Proof.Merge
