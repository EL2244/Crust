import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Data
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Plan
import MoulinHelped.Sealed.OnBytes.Proof.SealsShutting
import MoulinHelped.Sealed.OnBytes.Proof.SealsDrawing
import MoulinHelped.Sealed.OnBytes.Proof.SealsKeeping
/-! # The hosts between real and ideal seals, for tags under names of keys -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Seal.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess MoulinHelped.Sealed.OnBytes.Seal
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {α : Type}

abbrev Spots (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
/-- The calls that touch no seal. -/
def flat : Svc G → Bool
  | .ask (.cover ..) | .ask (.markHash ..) | .wish _ (.old _ (.pub (.cover ..))) | .wish _ (.old _ (.pub (.markHash ..)))
  | .wish _ (.old _ (.close ..)) | .wish _ (.old _ (.due ..)) | .wish _ (.old _ (.expects ..)) => false
  | _ => true
/-- The cells that these calls read. -/
def Plain : Spots G → Prop
  | .inl (.inr (.mark ..)) | .inl (.inl (.cover ..)) | .inl (.inl (.markHash ..)) | .inl (.inl (.base (.cover ..)))
  | .inl (.inl (.base (.markHash ..))) => False
  | _ => True
def bad : Svc G → Bool := fun
  | .wish i (.old _ (.close _ _ S ..)) | .wish i (.old _ (.due _ S _)) => i ∈ G.corrupt ∨ 256 < S.card | .wish i _ => i ∈ G.corrupt
  | .kem c _ => ∃ i ∈ c, i ∉ G.corrupt | _ => false
/-- The honest parties among S whose tags for i on v, under the names κ, have not left. -/
def news (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : List (Party G) :=
  (others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Met l v j i (κ j)
def formedBy (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G)
    (held : List ((Label × Dig × Party G) × Mark × Stream)) : Mid G :=
  { s with formed := ((l, v, i), S, κ) :: s.formed, fresh := (news s l v S i κ).map (v, ·, i) ++ s.fresh, held := held ++ s.held }

/-! ## Values set anew -/
/-- The points that are set anew, at numbers. -/
inductive Pt (G : Setup) | cover (l : Label) (y : Mark) (v : Dig) (n : ℕ) | hash (v : Dig) (a b : ℕ) (y : Mark)
abbrev Sym (G : Setup) := OnBytes.Seal.Pt G
def numbered (R : Finset (Party G)) : Sym G → Pt G | .cover l y v i => .cover l y v (number R i) | .hash v j i y => .hash v (number R j) (number R i) y
def points (R : Finset (Party G)) (l : Label) (v : Dig) (i : Party G) (all new : List (Party G)) (olds : List Mark) (a : Party G → Mark) : List (Pt G) :=
  (OnBytes.Seal.points l v i all new olds a).map (numbered R)
abbrev Boxed (G : Setup) := Redraw.Call (Pt G) (Party G → Mark)
abbrev Drawn (G : Setup) := (Option (Handle G) × Labels G) × Label × Party G × Party G × Dig → Option Mark
abbrev Code (G : Setup) := Prog (Boxed G ⊕ Spots G) (Two (Redraw.Call.Reply Stream) (Below G))
def low (p : Low G α) : Code G α := p.via fun z => .ask (.inr z) .ret
def atPt (x : Pt G) : Code G Stream := .ask (.inl (.ask x)) .ret
/-- The sender and the receiver of a tag between i and j. -/
def ends (i j : Party G) (out : Bool) : Party G × Party G := if out then (i, j) else (j, i)
def markAt (s : Mid G) (d : Drawn G) (i : Party G) (κ : Ring G) (l : Label) (j : Party G) (out : Bool) (v : Dig) : Code G Mark :=
  (if j ∈ G.corrupt then none else d ((κ j, nums (κ j) κ.new (ends i j out).1 (ends i j out).2), l, (ends i j out).1, (ends i j out).2, v)).elim (low (s.mark i κ l j out v)) pure
def askAt : (x : Spot G) → Code G x.Ans
  | .cover l y v i => atPt (.cover l y v i)
  | .markHash v j i y => Seal.head <$> atPt (.hash v j i y)
  | x => low (look (.base x))
def drawnBy (d : Drawn G) (l : Label) (v : Dig) (i : Party G) (κ : Ring G) (new : List (Party G)) (a : Party G → Mark) : Drawn G :=
  fun k => if k.2.1 = l ∧ k.2.2.1 ∈ new ∧ k.2.2.2 = (i, v) ∧ k.1 = (κ k.2.2.1, nums (κ k.2.2.1) κ.new k.2.2.1 i) then some (a k.2.2.1) else d k
def dueAt (s : Mid G) (d : Drawn G) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) : Code G (List Mark × Drawn G) :=
  let new := news s l v S i κ
  if s.Gave l v i ∨ new = [] then (·, d) <$> (others S i).mapM fun j => markAt s d i κ l j false v else do
    let olds ← (others S i).mapM fun j => if j ∈ new then pure 0 else markAt s d i κ l j false v
    let r ← .ask (.inl (.set ((unif (Party G → Mark)).map fun a => (points κ.new l v i (others S i) new olds a, a)))) .ret
    let a ← Option.elim r (sample (unif (Party G → Mark))) (pure ·.2)
    pure (dueOf (others S i) new olds a, drawnBy d l v i κ new a)
def closeAt (s : Mid G) (d : Drawn G) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) :
    Code G (Closed × Mid G × Drawn G) := do
  let give ← (others S i).mapM fun j => markAt s d i κ l j true v
  let due ← dueAt s d i κ l v S
  let hashes ← if last then ((others S i).zip due.1).mapM fun y => Seal.head <$> atPt (.hash v (number κ.new y.1) (number κ.new i) y.2) else pure []
  let pad ← atPt (.cover l (total due.1) v (number κ.new i))
  pure ((give, hashes, under pad (List.replicate 48 0 ++ m)), if s.Gave l v i then s else formedBy s l v S i κ [], due.2)
def redrawing : (x : Svc G) → Mid G × Drawn G → Code G (x.Ans × Mid G × Drawn G)
  | .ask x, s => (·, s) <$> askAt x
  | .wish i (.old κ (.pub x)), s => (unspot i κ x ·, s) <$> askAt (spot i κ x)
  | .wish i (.old κ (.close l v S last m)), s => if ¬ s.1.Agrees l v S i κ then pure (([], [], []), s) else closeAt s.1 s.2 i κ l v S last m
  | .wish i (.old κ (.due v S y)), s => if s.1.formed.lookup (.view, v, i) ≠ some (S, κ) then pure (false, s) else
      (fun l => (decide (y = total l), s)) <$> (others S i).mapM fun j => markAt s.1 s.2 i κ .view j false v
  | .wish i (.old κ (.expects v j y)), s => if ¬ (∃ S ∈ s.1.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ) then pure (false, s) else
      (fun w => (decide (y = w), s)) <$> markAt s.1 s.2 i κ .view j false v
  | x, s => (fun r => (r.1, r.2, s.2)) <$> low (mid true true false false x s.1)
def toRedraw (G : Setup) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Redraw.Call.Reply (X := Pt G) (S := Party G → Mark) Stream) Bool where
  σ := Mid G × Drawn G
  Z := Spots G
  V := Below G
  ν := RealKem.belowLaw G
  first _ := .draw (unif (Keys G)) fun K => .ret ((), { keys := K, learnt := RealKem.known G }, fun _ => none)
  host := redrawing
  last b s := pure (b && decide s.1.Apart)

/-! ## Values in private cells -/
inductive Probe (G : Setup)
  | point (x : Spot G) | ora (z : Ora) | more (x : More G) | due (i : Party G) (κ : Ring G) (v : Dig) (S : Finset (Party G)) (y : Mark)
  | expects (i : Party G) (κ : Ring G) (v : Dig) (j : Party G) (y : Mark)
abbrev Probe.Ans : Probe G → Type | point x => x.Ans | ora z => z.Ans | more x => x.Ans | _ => Bool
def sumAt (s : Mid G) (l : Label) (v : Dig) (S : Finset (Party G)) (i : Party G) (κ : Ring G) : Low G Mark :=
  total <$> (others S i).mapM fun j => s.mark i κ l j false v
def spyCover (b : Bool) (s : Mid G) (l : Label) (y : Mark) (v : Dig) (n : ℕ) (i : Party G) : Low G Stream :=
  match s.held.lookup (l, v, i), s.formed.lookup (l, v, i) with
    | some z, some S => if b ∨ s.Out l v S.1 i S.2 then do if y = (← sumAt s l v S.1 i S.2) then pure z.2 else look (.base (.cover l y v n))
      else look (.base (.cover l y v n))
    | _, _ => look (.base (.cover l y v n))
def spyHash (b : Bool) (s : Mid G) (v : Dig) (m n : ℕ) (y : Mark) (j i : Party G) : Low G Dig := match s.formed.find? fun z => z.1.2 = (v, i) with
    | some z => if (v, j, i) ∈ s.fresh ∧ (b ∨ s.Met z.1.1 v j i (z.2.2 j)) then do
        if y = (← s.mark i z.2.2 z.1.1 j false v) then look (.markHash v j i) else look (.base (.markHash v m n y))
      else look (.base (.markHash v m n y))
    | none => look (.base (.markHash v m n y))
def spy (b : Bool) (s : Mid G) : (p : Probe G) → Low G p.Ans
  | .point (.cover l y v n) => (s.who v n).elim (look (.base (.cover l y v n))) (spyCover b s l y v n)
  | .point (.markHash v m n y) => ((s.who v m).bind fun j => (s.who v n).map (j, ·)).elim (look (.base (.markHash v m n y))) fun x => spyHash b s v m n y x.1 x.2
  | .point x => look (.base x)
  | .ora z => .ask (.inr z) .ret
  | .more x => s.more x
  | .due i κ v S y => if s.formed.lookup (.view, v, i) ≠ some (S, κ) ∨ ¬ b ∧ ¬ s.Out .view v S i κ then pure false else
      (fun w => decide (y = w)) <$> sumAt s .view v S i κ
  | .expects i κ v j y => if ¬ (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ) ∨ ¬ b ∧ j ∉ G.corrupt ∧ ¬ s.Met .view v j i (κ j)
      then pure false else (fun w => decide (y = w)) <$> s.mark i κ .view j false v
/-- A close that reads no tag before it has left. -/
def softClose (s : Mid G) (i : Party G) (κ : Ring G) (l : Label) (v : Dig) (S : Finset (Party G)) (last : Bool) (m : Bytes) : Low G (Closed × Mid G) := do
  let give ← (others S i).mapM fun j => s.mark i κ l j true v
  let m := List.replicate 48 0 ++ m
  let s ← if s.Gave l v i then pure s else formedBy s l v S i κ <$>
    (if news s l v S i κ ≠ [] then (fun c => [((l, v, i), 0, shifted c m)]) <$> look (.cover l v i) else pure [])
  let hashes ← if last then (others S i).mapM fun j =>
      if (v, j, i) ∈ s.fresh then look (.markHash v j i) else do look (.base (.markHash v (number κ.new j) (number κ.new i) (← s.mark i κ l j false v))) else pure []
  let pad ← (s.held.lookup (l, v, i)).elim (do look (.base (.cover l (← sumAt s l v S i κ) v (number κ.new i)))) (pure ·.2)
  pure ((give, hashes, under pad m), s)
def soft (b : Bool) : (x : Svc G) → Mid G → Low G (x.Ans × Mid G)
  | .ask x, s => (·, s) <$> spy b s (.point x)
  | .wish i (.old κ (.pub x)), s => (unspot i κ x ·, s) <$> spy b s (.point (spot i κ x))
  | .wish i (.old κ (.close l v S last m)), s => if i ∈ G.corrupt ∨ ¬ s.Agrees l v S i κ then pure (([], [], []), s) else softClose s i κ l v S last m
  | .wish i (.old κ (.due v S y)), s => (·, s) <$> spy b s (.due i κ v S y)
  | .wish i (.old κ (.expects v j y)), s => (·, s) <$> spy b s (.expects i κ v j y)
  | x, s => mid true true true false x s
def softened (G : Setup) (b : Bool) : Game Unit (Svc.Ans (G := G)) Bool :=
  .on (RealKem.belowLaw G) (.draw (unif (Keys G)) fun K => .ret ((), { keys := K, learnt := RealKem.known G })) (soft b) fun a s => pure (a && decide s.Apart)
/-- The point lies under a tag that has not left. -/
def struckCover (s : Mid G) (l : Label) (y : Mark) (v : Dig) (i : Party G) : Low G Bool := match s.held.lookup (l, v, i), s.formed.lookup (l, v, i) with
    | some _, some S => if s.Out l v S.1 i S.2 then pure false else (fun w => decide (y = w)) <$> sumAt s l v S.1 i S.2
    | _, _ => pure false
def struckHash (s : Mid G) (v : Dig) (y : Mark) (j i : Party G) : Low G Bool := match s.formed.find? fun z => z.1.2 = (v, i) with
    | some z => if (v, j, i) ∈ s.fresh ∧ ¬ s.Met z.1.1 v j i (z.2.2 j) then (fun w => decide (y = w)) <$> s.mark i z.2.2 z.1.1 j false v else pure false
    | none => pure false
def struck (s : Mid G) : Probe G → Low G Bool
  | .point (.cover l y v n) => (s.who v n).elim (pure false) (struckCover s l y v)
  | .point (.markHash v m n y) => ((s.who v m).bind fun j => (s.who v n).map (j, ·)).elim (pure false) fun x => struckHash s v y x.1 x.2
  | .due i κ v S y => if s.formed.lookup (.view, v, i) = some (S, κ) ∧ ¬ s.Out .view v S i κ then (fun w => decide (y = w)) <$> sumAt s .view v S i κ
      else pure false
  | .expects i κ v j y => if (∃ S ∈ s.formed.lookup (.view, v, i), j ∈ S.1.erase i ∧ S.2 = κ) ∧ j ∉ G.corrupt ∧ ¬ s.Met .view v j i (κ j) then
      (fun w => decide (y = w)) <$> s.mark i κ .view j false v else pure false
  | _ => pure false
def hider (G : Setup) : Hide.Host (Svc.Ans (G := G)) (Probe.Ans (G := G)) (Below G) where
  σ := Mid G
  ν := RealKem.belowLaw G
  start := .draw (unif (Keys G)) fun K => .ret { keys := K, learnt := RealKem.known G }
  send := soft false
  read := spy
  hit := struck
/-- What the closes keep true. -/
structure Kept (s : Mid G) : Prop where
  honest : ∀ y ∈ s.formed, y.1.2.2 ∉ G.corrupt
  agree : ∀ y ∈ s.formed, s.Agrees y.1.1 y.1.2.1 y.2.1 y.1.2.2 y.2.2
  fresh : ∀ v j i, (v, j, i) ∈ s.fresh → j ∉ G.corrupt ∧ ∃ l S, s.formed.lookup (l, v, i) = some S ∧ j ∈ others S.1 i ∧ (s.held.lookup (l, v, i)).isSome
  old : ∀ l v i S, s.formed.lookup (l, v, i) = some S → ∀ j ∈ others S.1 i, j ∉ G.corrupt → s.Met l v j i (S.2 j) ∨ (v, j, i) ∈ s.fresh
  held : ∀ l v i, (s.held.lookup (l, v, i)).isSome → s.Gave l v i

/-! ## Programs on plain cells -/
theorem plain_key (s : Mid G) (i j h) : Only Plain (s.key i j h) := by
  cases h
  exacts [trivial, ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩]
theorem quiet_key (s : Mid G) (i j h) : NoDraw (s.key i j h) := by
  cases h
  exacts [trivial, fun _ _ => trivial]
theorem plain_more (s : Mid G) (x : More G) : Only Plain (s.more x) ∧ NoDraw (s.more x) := by
  cases x with
  | half => simp only [Mid.more]; split_ifs <;> exact ⟨⟨trivial, fun _ => trivial⟩, fun _ => trivial⟩
  | _ => exact ⟨⟨trivial, fun _ => trivial⟩, fun _ => trivial⟩
theorem mark_bad {s : Mid G} {i κ l j out v} (h : j ∈ G.corrupt) : Only Plain (s.mark i κ l j out v) ∧ NoDraw (s.mark i κ l j out v) := by
  unfold Mid.mark; dsimp only; rw [if_pos h]
  exact ⟨(plain_key ..).bind fun _ => ⟨trivial, fun _ => trivial⟩, noDraw_bind (quiet_key ..) fun _ _ => trivial⟩
theorem mark_good {s : Mid G} {i κ l j out v} (h : j ∉ G.corrupt) :
    s.mark i κ l j out v = .ask (.inl (.inr (.mark (κ j) l (ends i j out).1 (ends i j out).2 (nums (κ j) κ.new (ends i j out).1 (ends i j out).2) v))) .ret := if_neg h
theorem only_padOf {P : Spots G → Prop} (i : Party G) (S : Finset (Party G)) {f : Party G → Low G Lane} (h : ∀ j, Only P (f j)) :
    Only P (padOf i S f) := by
  unfold padOf
  refine Only.bind ?_ fun _ => trivial
  induction others S i with
  | nil => trivial
  | cons j l ih => rw [List.mapM_cons]; exact Only.bind (Only.bind (h j) fun _ => trivial) fun _ => Only.bind ih fun _ => trivial
/-- The stream of a pair before pads give way to strings. -/
def laneOf (K : Keys G) (L : List ((Dig × Party G × Party G) × Option (Handle G))) (i : Party G) (κ : Ring G) (v : Dig) (j : Party G) : Low G Lane :=
  Mid.lane { keys := K, lanes := L } true false none i κ v j
theorem lane_strict (s : Mid G) (r i κ v) : s.lane true false r i κ v = laneOf s.keys s.lanes i κ v := funext fun j => by
  have k : s.key i j (κ j) = Mid.key { keys := s.keys, lanes := s.lanes } i j (κ j) := by cases κ j <;> rfl
  unfold laneOf Mid.lane; rw [k]; cases r <;> simp only [Bool.false_eq_true, false_and, if_false]
theorem padded_strict (s : Mid G) (i κ v S n own m) : s.padded true false i κ v S n own m = (fun y => (leaves S n own i (m + y), { s with
    uses := (v, .inr (S, n, own)) :: s.uses, spoke := if (s.spoke.lookup (v, i)).isSome then s.spoke else ((v, i), m + y, m + y) :: s.spoke })) <$>
    padOf i S (laneOf s.keys s.lanes i κ v) := by
  unfold Mid.padded; rw [lane_strict]
  refine congrArg _ (funext fun y => ?_)
  cases s.spoke.lookup (v, i) <;> rfl
theorem plain_lanes (K : Keys G) (L a κ v S) : Only Plain (padOf a S (laneOf K L a κ v)) := only_padOf _ _ fun j => by
  unfold laneOf Mid.lane; simp only [Bool.false_eq_true, if_false, not_true]; split_ifs
  exacts [(plain_key ..).bind fun _ => ⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩]
theorem flat_only {x : Svc G} (h : flat x) (i : Bool) (s : Mid G) : Only Plain (mid true true i false x s) := by
  have m {β γ} {p : Low G β} (f : β → γ) (h : Only Plain p) : Only Plain (f <$> p) := Only.bind h fun _ => trivial
  have e (a κ b o v e) : Only Plain (s.echo a κ b o v e) := by
    unfold Mid.echo; dsimp only; split_ifs <;> first | exact (plain_key ..).bind fun _ => ⟨trivial, fun _ => trivial⟩ | exact ⟨trivial, fun _ => trivial⟩
  have r (t : Mid G) (a b h v R) : Only Plain (t.runKey a b h v R) := by
    unfold Mid.runKey; dsimp only; split_ifs; exacts [(plain_key ..).bind fun _ => ⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
  have d (t : Mid G) (a b h v x R) : Only Plain (t.pad a b h v x R) := by
    unfold Mid.pad; dsimp only; split_ifs; exacts [(plain_key ..).bind fun _ => ⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
  rcases x with z | x | x | z | p | j | ⟨c, x⟩ | ⟨j, x⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | cases h
  · exact m _ (plain_more s x).1
  · exact ⟨trivial, fun _ => trivial⟩
  · trivial
  · trivial
  · cases x
    · exact ⟨trivial, fun _ => trivial⟩
    · simp only [mid, Mid.kem]; split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]
  cases x with
  | cts => exact ⟨trivial, fun _ => trivial⟩
  | send => exact ⟨trivial, fun _ => trivial⟩
  | context => exact ⟨trivial, fun _ => trivial⟩
  | cohort => exact ⟨trivial, fun _ => trivial⟩
  | flow =>
    simp only [mid, Mid.wish]; split_ifs <;>
      first | trivial | exact ⟨trivial, fun _ => trivial⟩ | exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩ | exact (r ..).bind fun _ => ⟨trivial, fun _ => (d ..).bind fun _ => trivial⟩
  | wide => simp only [mid, Mid.wish]; split_ifs <;> first | trivial | exact ⟨trivial, fun _ => trivial⟩ | contradiction
  | old κ x => cases x with
    | pub x => cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | cases h
    | seeds => simp only [mid, Mid.wish, Mid.want]; split_ifs <;> first | trivial | exact ⟨trivial, fun _ => trivial⟩
    | runKey => simp only [mid, Mid.wish, Mid.want]; split_ifs <;> first | trivial | exact ⟨trivial, fun _ => trivial⟩ | exact m _ (r ..)
    | tag => exact m _ (e ..)
    | check => simp only [mid, Mid.wish, Mid.want]; split_ifs; exacts [m _ (e ..), trivial]
    | close | due | expects => cases h
    | deposit | verdict | padded => simp only [mid, Mid.wish, Mid.want, lane_strict, padded_strict]; split <;> first | exact m _ (plain_lanes ..) | trivial
    | _ => exact ⟨trivial, fun _ => trivial⟩
/-- They neither read nor change the seals. -/
theorem flat_eq {x : Svc G} (h : flat x) (i i' : Bool) (s : Mid G) (f r u) : mid true true i false x { s with formed := f, fresh := r, held := u } =
    (fun y => (y.1, { y.2 with keys := s.keys, formed := f, fresh := r, held := u })) <$> mid true true i' false x s := by
  rcases x with z | x | x | z | p | j | ⟨c, x⟩ | ⟨j, x⟩
  · rfl
  · cases x <;> first | rfl | cases h
  · simp only [mid, Functor.map_map]; rfl
  · rfl
  · rfl
  · rfl
  · cases x
    · rfl
    · simp only [mid, Mid.kem]; split_ifs <;> rfl
  cases x with
  | cts => rfl
  | send => rfl
  | context => rfl
  | cohort => rfl
  | flow =>
    simp only [mid, Mid.wish, apply_ite (Functor.map _)]
    exact if_congr Iff.rfl rfl (if_congr Iff.rfl (if_congr Iff.rfl rfl rfl) (by simp only [_root_.map_bind, map_pure]; rfl))
  | wide => simp only [mid, Mid.wish, Mid.Crossed, Mid.note]; split_ifs <;> first | rfl | contradiction
  | old κ x => cases x with
    | pub x => cases x <;> first | rfl | cases h
    | seeds => simp only [mid, Mid.wish, Mid.want, Mid.Crossed, Mid.note]; split_ifs <;> rfl
    | runKey => simp only [mid, Mid.wish, Mid.want, Mid.Crossed, Mid.note]; split_ifs <;> first | rfl | (rw [Functor.map_map]; rfl)
    | tag => simp only [mid, Mid.wish, Mid.want, Functor.map_map]; rfl
    | check => simp only [mid, Mid.wish, Mid.want]; split_ifs <;> first | rfl | (rw [Functor.map_map]; rfl)
    | close | due | expects => cases h
    | deposit | verdict | padded =>
      simp only [mid, Mid.wish, Mid.want, Mid.Serves, Mid.lay, lane_strict, padded_strict, Bool.false_eq_true, false_and, or_false, if_false]
      split <;> first | rfl | simp only [Functor.map_map]
    | _ => rfl
theorem flat_soft {x : Svc G} (h : flat x) (b : Bool) (s : Mid G) : soft b x s = mid true true true false x s := by
  rcases x with z | x | x | z | p | j | ⟨c, x⟩ | ⟨j, x⟩
  · rfl
  · cases x <;> first | rfl | cases h
  iterate 5 rfl
  cases x with
  | old κ x => cases x with
    | pub x => cases x <;> first | rfl | cases h
    | close | due | expects => cases h
    | _ => rfl
  | _ => rfl
theorem flat_redrawing {x : Svc G} (h : flat x) (s : Mid G × Drawn G) :
    redrawing x s = (fun r => (r.1, r.2, s.2)) <$> low (mid true true false false x s.1) := by
  rcases x with z | x | x | z | p | j | ⟨c, x⟩ | ⟨j, x⟩
  · rfl
  · cases x <;> first | rfl | cases h
  iterate 5 rfl
  cases x with
  | old κ x => cases x with
    | pub x => cases x <;> first | rfl | cases h
    | close | due | expects => cases h
    | _ => rfl
  | _ => rfl
/-- The calls that touch a seal. -/
theorem not_flat {x : Svc G} (h : ¬ flat x) : (∃ y, x = .ask y) ∨ ∃ i κ, (∃ y, x = .wish i (.old κ (.pub y))) ∨
    (∃ l v S last m, x = .wish i (.old κ (.close l v S last m))) ∨ (∃ v S y, x = .wish i (.old κ (.due v S y))) ∨
    ∃ v j y, x = .wish i (.old κ (.expects v j y)) := by
  rcases x with z | x | x | z | p | j | ⟨c, x⟩ | ⟨i, x⟩
  any_goals exact (h rfl).elim
  · exact .inl ⟨_, rfl⟩
  cases x with
  | old κ x => cases x with
    | pub x => exact .inr ⟨i, κ, .inl ⟨_, rfl⟩⟩
    | close => exact .inr ⟨i, κ, .inr (.inl ⟨_, _, _, _, _, rfl⟩)⟩
    | due => exact .inr ⟨i, κ, .inr (.inr (.inl ⟨_, _, _, rfl⟩))⟩
    | expects => exact .inr ⟨i, κ, .inr (.inr (.inr ⟨_, _, _, rfl⟩))⟩
    | _ => exact (h rfl).elim
  | _ => exact (h rfl).elim
theorem kept_init (K : Keys G) : Kept ({ keys := K, learnt := RealKem.known G } : Mid G) := ⟨nofun, nofun, nofun, nofun, nofun⟩
theorem mem_news {s : Mid G} {l v S i κ j} : j ∈ news s l v S i κ ↔ j ∈ others S i ∧ j ∉ G.corrupt ∧ ¬ s.Met l v j i (κ j) := by simp [news]
section
variable {s : Mid G} {l l' : Label} {v v' : Dig} {S : Finset (Party G)} {i i' j : Party G} {κ : Ring G} {held} {h : Option (Handle G)}
theorem formedBy_lookup : (formedBy s l v S i κ held).formed.lookup (l', v', i') =
    if (l', v', i') = (l, v, i) then some (S, κ) else s.formed.lookup (l', v', i') := by
  simp only [formedBy, List.lookup_cons]; split_ifs with c
  · rw [c, BEq.rfl]
  · rw [beq_false_of_ne c]
theorem gave_formedBy : (formedBy s l v S i κ held).Gave l' v' i' ↔ (l', v', i') = (l, v, i) ∨ s.Gave l' v' i' := by
  unfold Mid.Gave; rw [formedBy_lookup]; split_ifs with c <;> simp [c]
theorem gave_of {y} (e : s.formed.lookup (l, v, i) = some y) : s.Gave l v i := by unfold Mid.Gave; rw [e]; rfl
theorem met_of (e : s.formed.lookup (l, v, i) = some (S, κ)) (j : Party G) : s.Met l v i j (κ j) := ⟨_, e, rfl⟩
theorem Met.gave (m : s.Met l v i j h) : s.Gave l v i := let ⟨_, e, _⟩ := m; gave_of e
theorem met_up (g : ¬ s.Gave l v i) (m : s.Met l' v' i' j h) : (formedBy s l v S i κ held).Met l' v' i' j h := by
  obtain ⟨x, e, u⟩ := m
  exact ⟨x, by rw [Option.mem_def, formedBy_lookup, if_neg fun c => g (by cases c; exact gave_of e)]; exact e, u⟩
theorem formed_new : (formedBy s l v S i κ held).formed.lookup (l, v, i) = some (S, κ) := by rw [formedBy_lookup, if_pos rfl]
/-- All who gave on a hash did so under one label and among one set. -/
theorem Kept.same (k : Kept s) {y y'} (h : s.formed.lookup (l, v, i) = some y) (h' : s.formed.lookup (l', v, i') = some y') :
    l' = l ∧ y'.1 = y.1 ∧ (i' = i → y'.2 = y.2) :=
  let ⟨a, b, c, _⟩ := (k.agree _ (lookup_mem h)).1 _ (lookup_mem h') rfl; ⟨a, b, c⟩
theorem Kept.role (k : Kept s) {y y'} (h : s.formed.lookup (l, v, i) = some y) (h' : s.formed.lookup (l', v, i') = some y') : y'.2.new = y.2.new :=
  ((k.agree _ (lookup_mem h)).1 _ (lookup_mem h') rfl).2.2.2
theorem Kept.inside (k : Kept s) {y} (h : s.formed.lookup (l, v, i) = some y) : i ∈ y.1 := (k.agree _ (lookup_mem h)).2.1
theorem Kept.apart (k : Kept s) {y} (h : s.formed.lookup (l, v, i) = some y) : Set.InjOn (number y.2.new) y.1 := (k.agree _ (lookup_mem h)).2.2
/-- A number names its party among those that seal on the hash. -/
theorem Kept.who_of (k : Kept s) {y} (h : s.formed.lookup (l, v, i) = some y) (m : j ∈ y.1) : s.who v (number y.2.new j) = some j := by
  unfold Mid.who
  cases e : s.formed.find? (·.1.2.1 = v) with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 e _ (lookup_mem h))
  | some z =>
    obtain ⟨-, a, -, b⟩ := (k.agree _ (lookup_mem h)).1 z (List.mem_of_find?_eq_some e) (by have := List.find?_some e; exact of_decide_eq_true this)
    show (z.2.1.filter (number z.2.2.new · = _)).min = some j
    rw [a, b, show y.1.filter (number y.2.new · = number y.2.new j) = {j} from Finset.ext fun x => ⟨fun u =>
      Finset.mem_singleton.2 (k.apart h (Finset.mem_filter.1 u).1 m (Finset.mem_filter.1 u).2), fun u => Finset.mem_filter.2 ⟨Finset.mem_singleton.1 u ▸ m, by rw [Finset.mem_singleton.1 u]⟩⟩]
    rfl
theorem Kept.of_who (k : Kept s) {y n} (h : s.formed.lookup (l, v, i) = some y) (w : s.who v n = some j) : number y.2.new j = n := by
  unfold Mid.who at w
  obtain ⟨z, e, u⟩ := Option.bind_eq_some_iff.1 w
  obtain ⟨-, -, -, b⟩ := (k.agree _ (lookup_mem h)).1 z (List.mem_of_find?_eq_some e) (by have := List.find?_some e; exact of_decide_eq_true this)
  rw [← b]; exact (Finset.mem_filter.1 (Finset.mem_of_min u)).2
theorem own_set (ag : s.Agrees l v S i κ) (g : s.Gave l v i) : s.formed.lookup (l, v, i) = some (S, κ) := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨-, a, b, -⟩ := ag.1 _ (lookup_mem e) rfl
  exact e.trans (congrArg some (Prod.ext a (b rfl)))
theorem Kept.formed (k : Kept s) (hi : i ∉ G.corrupt) (ag : s.Agrees l v S i κ) (new : ¬ s.Gave l v i)
    (hh : if news s l v S i κ = [] then held = [] else ∃ z, held = [((l, v, i), z)]) : Kept (formedBy s l v S i κ held) := by
  have up {a} (h : (s.held.lookup a).isSome) : ((held ++ s.held).lookup a).isSome := by
    obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 h; exact lookup_of_mem (List.mem_append_right _ (lookup_mem e))
  refine ⟨fun y m => ?_, fun y m => ⟨fun z m' e => ?_, (List.mem_cons.1 m).elim (fun e => e ▸ ag.2) fun m => (k.agree y m).2⟩, fun w j a m => ?_, fun l' v' i' S' e j m u => ?_, fun l' v' i' h => ?_⟩
  · exact (List.mem_cons.1 m).elim (fun e => e ▸ hi) (k.honest y)
  · rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 m' with rfl | m'
    · exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
    · exact ag.1 z m' e
    · have := ag.1 y m e.symm
      exact ⟨this.1.symm, this.2.1.symm, fun c => (this.2.2.1 c.symm).symm, this.2.2.2.symm⟩
    · exact (k.agree y m).1 z m' e
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨j', mj, e⟩ := List.mem_map.1 m
      cases e
      rw [if_neg (List.ne_nil_of_mem mj)] at hh
      obtain ⟨z, rfl⟩ := hh
      exact ⟨(mem_news.1 mj).2.1, l, _, formed_new, (mem_news.1 mj).1, lookup_of_mem (.head _)⟩
    · obtain ⟨u, l', S', e, mj, h⟩ := k.fresh w j a m
      refine ⟨u, l', S', ?_, mj, up h⟩
      rw [formedBy_lookup, if_neg fun c => new (by cases c; exact gave_of e), e]
  · rw [formedBy_lookup] at e
    split_ifs at e with c
    · cases c; cases e
      by_cases g : s.Met l v j i (κ j)
      exacts [.inl (met_up new g), .inr (List.mem_append_left _ (List.mem_map.2 ⟨j, mem_news.2 ⟨m, u, g⟩, rfl⟩))]
    · exact (k.old _ _ _ _ e j m u).imp (met_up new) (List.mem_append_right _)
  · obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 h
    rcases List.mem_append.1 (lookup_mem e) with m | m
    · split_ifs at hh
      · subst hh; cases m
      · obtain ⟨z, rfl⟩ := hh; cases List.mem_singleton.1 m; exact gave_formedBy.2 (.inl rfl)
    · exact gave_formedBy.2 (.inr (k.held _ _ _ (lookup_of_mem m)))
end

/-! ## A table that fixes the value of a program -/
section
variable {Z Z' β : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
/-- The program reads cells of T alone and gives a. -/
def Gives (T : Tab V) (a : α) : Prog Z V α → Prop
  | .ret b => b = a
  | .draw .. => False
  | .ask z k => ∃ v, T z = some v ∧ Gives T a (k v)
theorem Gives.ext {T U : Tab V} {a : α} {p : Prog Z V α} (h : Gives T a p) (e : Common.Ext T U) : Gives U a p := by
  induction p with
  | ret b => exact h
  | draw => exact h
  | ask z k ih => exact let ⟨v, x, y⟩ := h; ⟨v, e _ _ x, ih v y⟩
theorem Gives.unique {T : Tab V} {a b : α} {p : Prog Z V α} (h : Gives T a p) (h' : Gives T b p) : a = b := by
  induction p with
  | ret c => exact h.symm.trans h'
  | draw => exact h.elim
  | ask z k ih =>
    obtain ⟨v, x, y⟩ := h; obtain ⟨v', x', y'⟩ := h'
    cases x.symm.trans x'; exact ih v y y'
theorem Gives.left {T : Tab V} {T' : Tab V'} {a : α} {p : Prog Z V α} (h : Gives T a p) {γ} {f : α → Prog Z V β} {q : Prog Z' V' γ} {P}
    (u : Sim ν ν' (f a) T q T' P) : Sim ν ν' (p >>= f) T q T' P := by
  induction p with
  | ret b => cases h; exact u
  | draw => exact h.elim
  | ask z k ih => exact let ⟨v, x, y⟩ := h; Sim.knownL x (ih v y)
theorem Gives.right {T : Tab V} {T' : Tab V'} {a : α} {p : Prog Z' V' α} (h : Gives T' a p) {γ} {f : α → Prog Z' V' β} {q : Prog Z V γ} {P}
    (u : Sim ν ν' q T (f a) T' P) : Sim ν ν' q T (p >>= f) T' P := by
  induction p with
  | ret b => cases h; exact u
  | draw => exact h.elim
  | ask z k ih => exact let ⟨v, x, y⟩ := h; Sim.knownR x (ih v y)
end
theorem gives_good {s : Mid G} {i κ l j out v y} {T : Tab (Below G)} (h : j ∉ G.corrupt) :
    Gives T y (s.mark i κ l j out v) ↔ T (.inl (.inr (.mark (κ j) l (ends i j out).1 (ends i j out).2 (nums (κ j) κ.new (ends i j out).1 (ends i j out).2) v))) = some y := by
  rw [mark_good h]; exact ⟨fun ⟨_, x, e⟩ => e ▸ x, fun x => ⟨_, x, rfl⟩⟩

/-! ## The steps -/
def Drawing : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) m ε, Law.Calls bad (B ()) 0 →
  (RealKem.flowing G).chance B ≤ (Redraw.game Stream false m ε).chance ((toRedraw G).run B)
def Keeping : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) M, Tame B M →
  (Redraw.game Stream true M (1 / 2 ^ 384)).chance ((toRedraw G).run B) ≤ (softened G true).chance B
def Shutting : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))) M, Tame B M → (softened G false).chance B ≤ (RealKem.shut G).chance B
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Seal.Wider
