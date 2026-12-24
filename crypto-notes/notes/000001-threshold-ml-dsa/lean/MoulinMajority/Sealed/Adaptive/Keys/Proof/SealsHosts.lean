import MoulinMajority.Sealed.Adaptive.Keys.Proof.SealsFlat
/-! # The hosts between real and ideal seals

`toRedraw` draws the tags that nobody has read at a first close, and has the stream and the hashes under them set anew.
`soft b` keeps these values in private cells. Calls meet them at once if b holds, and else only after the tags have left or an end has fallen. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Adaptive.Sealed.Seal
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α β : Type}

/-! ## Values set anew -/
abbrev Picks (G : Setup) := Option (Handle G) × Label × Party G × Party G × Dig → Option Mark
abbrev Code (G : Setup) := Prog (Boxed G ⊕ Spots G) (Two (Redraw.Call.Reply Stream) (Below G))
def spot (x : Pt G) : Code G Stream := .ask (.inl (.ask x)) .ret
/-- A tag that was drawn is known, and streams of seals and hashes of tags lie in the box. -/
def pick (d : Picks G) : (z : Spots G) → Code G (Below G z)
  | .inl (.inr (.mark o l a b v)) => (d (o, l, a, b, v)).elim (.ask (.inr (tagCell o l a b v)) .ret) pure
  | .inl (.inl (.base (.cover l y v i))) => spot (.cover l y v i)
  | .inl (.inl (.base (.markHash v j i y))) => head <$> spot (.hash v j i y)
  | z => .ask (.inr z) .ret
def low (d : Picks G) (p : Low G α) : Code G α := p.via (pick d)
def drawnBy (d : Picks G) (l : Label) (v : Dig) (i : Party G) (κ : Ring G) (new : List (Party G)) (a : Party G → Mark) : Picks G :=
  fun k => if k.2.1 = l ∧ k.2.2.1 ∈ new ∧ k.2.2.2 = (i, v) ∧ k.1 = κ k.2.2.1 then some (a k.2.2.1) else d k
variable (W : Gear G)
def dueAt (s : Mid G) (d : Picks G) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) : Code G (List Mark × Picks G) :=
  let new := news s l v S i κ
  if s.Gave l v i ∨ new = [] then (·, d) <$> (others S i).mapM fun j => low d (tagOf W s.toChest i κ l j false v) else do
    let olds ← (others S i).mapM fun j => if j ∈ new then pure 0 else low d (tagOf W s.toChest i κ l j false v)
    let r ← .ask (.inl (.set ((unif (Party G → Mark)).map fun a => (points l v i (others S i) new olds a, a)))) .ret
    let a ← Option.elim r (sample (unif (Party G → Mark))) (pure ·.2)
    pure (dueOf (others S i) new olds a, drawnBy d l v i κ new a)
def closeAt (s : Mid G) (d : Picks G) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) :
    Code G (Closed × Mid G × Picks G) := do
  let give ← (others S i).mapM fun j => low d (tagOf W s.toChest i κ l j true v)
  let due ← dueAt W s d i κ l v S
  let hashes ← if last then ((others S i).zip due.1).mapM fun y => head <$> spot (.hash v y.1 i y.2) else pure []
  let pad ← spot (.cover l (total due.1) v i)
  pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), if s.Gave l v i then s else formedBy s l v S i κ [], due.2)
def redrawing : (x : Svc G) → Mid G × Picks G → Code G (x.Ans × Mid G × Picks G)
  | .wish i (.old κ (.close l v S last m)), s => if i ∈ gone s.1 ∨ ¬ Fine s.1 l v S i κ then pure (([], [], []), s) else closeAt W s.1 s.2 i κ l v S last m
  | x, s => (fun r => (r.1, r.2, s.2)) <$> low s.2 (mid W true true false x s.1)
def toRedraw : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Redraw.Call.Reply (X := Pt G) (S := Party G → Mark) Stream) Bool where
  σ := Mid G × Picks G
  Z := Spots G
  V := Below G
  ν := belowLaw G
  first _ := .draw (unif (Keys G)) fun K => .draw (unif (Party G → Dig)) fun x => .ret ((), start K x, fun _ => none)
  host := redrawing W
  last b s := pure (won b s.1)

/-! ## Values in private cells -/
/-- The points of the oracles, as the adversary and as party i call them, and the tests of a sum and of one tag. -/
inductive Spot (G : Setup)
  | point (x : Point G) | pub (i : Party G) (x : Point G) | ora (z : Ora) | more (x : More G)
  | due (i : Party G) (κ : Ring G) (v : Dig) (S : Finset (Party G)) (y : Mark) | expects (i : Party G) (κ : Ring G) (v : Dig) (j : Party G) (y : Mark)
abbrev Spot.Ans : Spot G → Type | point x | pub _ x => x.Ans | ora z => z.Ans | more x => x.Ans | _ => Bool
def sumAt (c : Chest G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : Low G Mark :=
  total <$> (others S i).mapM fun j => tagOf W c i κ l j false v
def glance (b : Bool) (s : Mid G) : (x : Point G) → Low G x.Ans
  | .cover l y v i => match s.held.lookup (l, v, i), s.formed.lookup (l, v, i) with
    | some z, some S => if b ∨ i ∈ gone s ∨ Whole s l v S.1 i S.2 then do
        if y = (← sumAt W s.toChest l v S.1 i S.2) then pure z.2 else look (.base (.cover l y v i))
      else look (.base (.cover l y v i))
    | _, _ => look (.base (.cover l y v i))
  | .markHash v j i y => match s.formed.find? fun z => z.1.2 = (v, i) with
    | some z => if (v, j, i) ∈ s.fresh ∧ (b ∨ s.Met z.1.1 v j i (z.2.2 j) ∨ j ∈ gone s ∨ i ∈ gone s) then do
        if y = (← tagOf W s.toChest i z.2.2 z.1.1 j false v) then look (.markHash v j i) else look (.base (.markHash v j i y))
      else look (.base (.markHash v j i y))
    | none => look (.base (.markHash v j i y))
  | x => seen s.toChest x
def spy (b : Bool) (s : Mid G) : (p : Spot G) → Low G p.Ans
  | .point x => glance W b s x
  | .pub i x => if i ∈ gone s then pure (Wish.old (fun _ => none) (.pub x)).junk else glance W b s x
  | .ora z => .ask (.inr z) .ret
  | .more x => s.toChest.more peek x
  | .due i κ v S y => if i ∈ gone s ∨ s.formed.lookup (.view, v, i) ≠ some (S, κ) ∨ ¬ b ∧ ¬ Whole s .view v S i κ then pure false else
      (fun w => decide (y = w)) <$> sumAt W s.toChest .view v S i κ
  | .expects i κ v j y => if i ∈ gone s ∨ ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ) ∨ ¬ b ∧ j ∉ gone s ∧ ¬ s.Met .view v j i (κ j)
      then pure false else (fun w => decide (y = w)) <$> tagOf W s.toChest i κ .view j false v
/-- The rest of a close, once the party has formed its message. -/
def softTail (give : List Mark) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) (s : Mid G) : Low G (Closed × Mid G) :=
  (if last then (others S i).mapM fun j => if (v, j, i) ∈ s.fresh then look (.markHash v j i) else
      tagOf W s.toChest i κ l j false v >>= fun y => look (.base (.markHash v j i y)) else pure []) >>= fun hashes =>
  (s.held.lookup (l, v, i)).elim (sumAt W s.toChest l v S i κ >>= fun y => look (.base (.cover l y v i))) (pure ·.2) >>= fun pad =>
  pure ((give, hashes, under pad m), s)
/-- A close that reads no tag before it has left. -/
def softClose (s : Mid G) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) : Low G (Closed × Mid G) :=
  ((others S i).mapM fun j => tagOf W s.toChest i κ l j true v) >>= fun give =>
  (if s.Gave l v i then pure s else formedBy s l v S i κ <$> (if news s l v S i κ ≠ [] then
    (fun c => [((l, v, i), 0, shifted c (List.replicate 48 0 ++ m))]) <$> look (.cover l v i) else pure [])) >>=
  softTail W give i κ l v S last (List.replicate 48 0 ++ m)
def soft (b : Bool) : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)
  | .ask x, s => (·, s) <$> spy W b s (.point x)
  | .wish i (.old _ (.pub x)), s => (·, s) <$> spy W b s (.pub i x)
  | .wish i (.old κ (.close l v S last m)), s => if i ∈ gone s ∨ ¬ Fine s l v S i κ then pure (([], [], []), s) else softClose W s i κ l v S last m
  | .wish i (.old κ (.due v S y)), s => (·, s) <$> spy W b s (.due i κ v S y)
  | .wish i (.old κ (.expects v j y)), s => (·, s) <$> spy W b s (.expects i κ v j y)
  | x, s => mid W true true true x s
/-- The point lies under a tag between standing parties that has not left. -/
def covered (s : Mid G) : Point G → Low G Bool
  | .cover l y v i => match s.held.lookup (l, v, i), s.formed.lookup (l, v, i) with
    | some _, some S => if i ∈ gone s ∨ Whole s l v S.1 i S.2 then pure false else (fun w => decide (y = w)) <$> sumAt W s.toChest l v S.1 i S.2
    | _, _ => pure false
  | .markHash v j i y => match s.formed.find? fun z => z.1.2 = (v, i) with
    | some z => if (v, j, i) ∈ s.fresh ∧ ¬ (s.Met z.1.1 v j i (z.2.2 j) ∨ j ∈ gone s ∨ i ∈ gone s) then
        (fun w => decide (y = w)) <$> tagOf W s.toChest i z.2.2 z.1.1 j false v else pure false
    | none => pure false
  | _ => pure false
def struck (s : Mid G) : Spot G → Low G Bool
  | .point x | .pub _ x => covered W s x
  | .due i κ v S y => if i ∉ gone s ∧ s.formed.lookup (.view, v, i) = some (S, κ) ∧ ¬ Whole s .view v S i κ then
      (fun w => decide (y = w)) <$> sumAt W s.toChest .view v S i κ else pure false
  | .expects i κ v j y => if i ∉ gone s ∧ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ) ∧ j ∉ gone s ∧ ¬ s.Met .view v j i (κ j) then
      (fun w => decide (y = w)) <$> tagOf W s.toChest i κ .view j false v else pure false
  | _ => pure false
def hider : Hide.Host (Svc.Ans (G := G)) (Spot.Ans (G := G)) (Below G) where
  σ := Mid G
  ν := belowLaw G
  start := begin G
  send := soft W false
  read := spy W
  hit := struck W
variable {W}
theorem glance_plain (b : Bool) (s : Mid G) {x : Point G} (h : sealed x = false) : glance W b s x = seen s.toChest x := by
  cases x <;> first | rfl | cases h
theorem flat_soft {x : Svc G} (h : flat x) (b : Bool) (s : Mid G) : soft W b x s = mid W true true true x s := by
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  · rfl
  · cases h
  iterate 4 rfl
  cases x with
  | old κ x => cases x <;> first | rfl | cases h
  | _ => rfl
theorem redrawing_other {x : Svc G} (h : isClose x = false) (s : Mid G × Picks G) :
    redrawing W x s = (fun r => (r.1, r.2, s.2)) <$> low s.2 (mid W true true false x s.1) := by
  rcases x with z | x | x | z | j | j | ⟨i, x⟩
  iterate 6 rfl
  cases x with
  | old κ x => cases x <;> first | rfl | cases h
  | _ => rfl
/-- The cells: plain ones, tags, and streams and hashes in the oracle or in private cells. -/
theorem spots_cases (z : Spots G) : Plain z ∨ (∃ o l a b v, z = tagCell o l a b v) ∨ (∃ l y v i, z = .inl (.inl (.base (.cover l y v i)))) ∨
    (∃ v j i y, z = .inl (.inl (.base (.markHash v j i y)))) ∨ (∃ l v i, z = .inl (.inl (.cover l v i))) ∨ ∃ v j i, z = .inl (.inl (.markHash v j i)) := by
  rcases z with (c | c) | z
  · cases c with
    | base x => cases x with
      | cover => exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
      | markHash => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
      | _ => exact .inl trivial
    | cover => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))
    | markHash => exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩))))
    | _ => exact .inl trivial
  · cases c with
    | mark => exact .inr (.inl ⟨_, _, _, _, _, rfl⟩)
    | _ => exact .inl trivial
  · exact .inl trivial
theorem pick_plain (d : Picks G) {z : Spots G} (h : Plain z) : pick d z = .ask (.inr z) .ret := by
  rcases z with (c | c) | z
  · cases c with
    | base x => cases x <;> first | rfl | cases h
    | _ => rfl
  · cases c <;> first | rfl | cases h
  · rfl

/-! ## The steps -/
def Drawing : Prop := ∀ (G : Setup) (W : Gear G) (B : Caller (Svc.Ans (G := G))) m ε,
  (hosted (wary W false)).chance B ≤ (Redraw.game Stream false m ε).chance ((toRedraw W).run B)
def Keeping : Prop := ∀ (G : Setup) (W : Gear G) (B : Caller (Svc.Ans (G := G))) M, Law.Calls isClose (B ()) M →
  (Redraw.game Stream true M (1 / 2 ^ 384)).chance ((toRedraw W).run B) ≤ (hosted (soft W true)).chance B
def Shutting : Prop := ∀ (G : Setup) (W : Gear G) (B : Caller (Svc.Ans (G := G))), (hosted (soft W false)).chance B ≤ (hosted (wary W true)).chance B
end MoulinMajority.Adaptive.Sealed.Keys.Seal
