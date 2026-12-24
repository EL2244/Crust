import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ChunkLaw
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemPlan
/-! # The safe and ML-KEM by chunks -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
open Classical Function Shared.Games Moulin.Proof Common
open Circuits (UniformCell)
open MoulinMajority.Counted.Programs (Only Pieces Light ownPart trunc funPart marks via_marks split_first split_host split_last split_same marked_same
  read_trunc xor_left xor_right)
open MoulinMajority.Counted.Forgery.Laws (light_of)
open Chunk (way front trunc_front cellVal cellFront worth_way worth_light pieces_cells light_map)
open Counted.Kem (Asked)
open Quantum (Same)
variable {G : Setup} {β γ Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (k : Kit G) (p : Party G × Party G)

/-- The safe with the guard on second falls. -/
@[reducible] def guard : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool (Party G → Bytes) (RingCall.Reply (G := G)) Bool :=
  ⟨Safe G × List (Party G), Fun ⊕ ℕ × Bytes, Two Fun.Ans fun _ => Stream, laws Fun.law fun _ => unif _, fun pk => pure (pk, {}, []), once k,
    fun b _ => pure b⟩
abbrev safeS := split (safeM k) (V' := Parts UniformCell) (fun z => Stored.Part.law z.2) way
abbrev ringS := split (ringM k p) (V' := Parts UniformCell) (fun z => Stored.Part.law z.2) way
abbrev Both := Two (Parts UniformCell) (Parts UniformCell)
abbrev Points := (Fun ⊕ ℕ × Bytes) ⊕ PairPoint
abbrev Points.Ans : Points → Type := Two (Two Fun.Ans fun _ => Stream) fun _ => Stream
def onL (q : Prog _ (Parts UniformCell) β) : Prog _ Both β := q.via fun z => call (R := Both) (.inl z)
def onR (q : Prog _ (Parts UniformCell) β) : Prog _ Both β := q.via fun z => call (R := Both) (.inr z)
def cut : (z : Bool × Points) → Prog _ Both z.2.Ans
  | (b, .inl (.inl f)) => onL (way (b, .pub f)) | (b, .inl (.inr x)) => onL (way (b, .own (3, x.1, label "source", x.2)))
  | (b, .inr (.inl key, y)) => onR (way (b, .pub (.prf key [] y))) | (b, .inr (.inr n, y)) => onR (way (b, .own (0, n, [], y)))
def owner : (UniformCell × Part) ⊕ UniformCell × Part → Points
  | .inl (.pub f, _) => .inl (.inl f) | .inl (.own x, _) => .inl (.inr (x.2.1, x.2.2.2))
  | .inr (.pub (.prf key _ y), _) => .inr (.inl key, y) | .inr (.own x, _) => .inr (.inr x.2.1, x.2.2.2) | .inr _ => .inr (.inr 0, [])
theorem only_via {P : Z → Prop} {P' : Z' → Prop} {e : Z → Z'} {m : (z : Z) → V' (e z) → V z} (h : ∀ z, P z → P' (e z)) :
    ∀ {q : Prog Z V β}, Only P q → Only P' (q.via fun z => .ask (e z) fun v => .ret (m z v))
  | .ret _, _ => trivial | .ask z _, u => ⟨h z u.1, fun _ => only_via h (u.2 _)⟩
theorem worth_via {e : Z → Z'} {m : (z : Z) → V' (e z) → V z} (F : (z : Z') → V' z) :
    ∀ q : Prog Z V β, Chunk.worth F (q.via fun z => .ask (e z) fun v => .ret (m z v)) = Chunk.worth (fun z => m z (F (e z))) q
  | .ret _ => rfl | .draw .. => rfl | .ask _ f => worth_via F (f _)
theorem pieces_cut : Pieces (V := Points.Ans) (laws (laws Fun.law fun _ => unif _) fun _ => unif _)
    (laws (fun z => Stored.Part.law z.2) fun z => Stored.Part.law z.2) (fun z => cut (true, z)) owner := by
  have l (c) := (Hop.tools.tables.1 _ _ _ _ Both _ (laws (fun z => Stored.Part.law z.2) fun z => Stored.Part.law z.2) Sum.inl (fun _ => id)
    (way (true, c)) Sum.inl_injective fun _ => PMF.map_id _).trans (pieces_cells.law c)
  have r (c) := (Hop.tools.tables.1 _ _ _ _ Both _ (laws (fun z => Stored.Part.law z.2) fun z => Stored.Part.law z.2) Sum.inr (fun _ => id)
    (way (true, c)) Sum.inr_injective fun _ => PMF.map_id _).trans (pieces_cells.law c)
  refine ⟨?_, ?_⟩ <;> rintro ((f | x) | ⟨key | n, y⟩)
  iterate 4 exact only_via (m := fun _ => id) (by rintro ⟨_, _⟩ rfl; rfl) (pieces_cells.only _)
  exacts [l _, l _, r _, r _]
def part : (z : Points) → z.Ans → z.Ans | .inl (.inl f) => funPart f | .inl (.inr _) => trunc | .inr _ => trunc
def first : (z : Points) → z.Ans → z.Ans | .inl (.inl f) => cellFront (.pub f) | .inl (.inr _) => front | .inr _ => front
theorem worth_cut (F) : ∀ z, ∃ v, Chunk.worth F (cut (true, z)) = some v ∧ Chunk.worth F (cut (false, z)) = some (first z v) := by
  rintro ((f | x) | ⟨key | n, y⟩) <;>
    exact ⟨_, (worth_via (m := fun _ => id) F _).trans (worth_way ..), (worth_via (m := fun _ => id) F _).trans (worth_light ..)⟩

/-! ## Light calls -/
/-- A call of ML-KEM whose stream is read at its start alone. -/
theorem ring_light {x : RingCall G} {s} {f : x.Reply × Keys G → Prog _ (Two Asked Points.Ans) β} (h : ∀ r, Light (ownPart part) (f r))
    (e : match x, f with | .ask .., f | .mine .., f | .theirs .., f => ∀ u t, f (trunc u, t) = f (u, t) | _, _ => True) :
    Light (ownPart part) ((right ((toKem k p).host x s)).bind f) := by
  obtain ⟨s, y, l, stop⟩ := s
  dsimp only [toKem]
  split_ifs
  · exact h _
  cases x with
  | ask | mine => exact ⟨fun _ => e .., fun _ => h _⟩
  | fall => exact h _
  | enc g i c =>
    simp only [Ring.step]
    split_ifs
    · exact ⟨fun _ => rfl, fun _ => h _⟩
    all_goals first | exact h _ | (cases c; exacts [fun _ => h _, h _])
  | theirs i ct z =>
    simp only [Ring.step]
    split
    · exact ⟨fun _ => e .., fun _ => h _⟩
    split_ifs
    exacts [⟨fun _ => rfl, fun _ => ⟨fun _ => e .., fun _ => h _⟩⟩, ⟨fun _ => e .., fun _ => h _⟩]
theorem low_light (x : SecretCall G) (s) (e : heavy x = false) : Light (ownPart first) (((guard k).comp (toKem k p)).host x s) := by
  refine light_of (t := ownPart part) (by rintro (_ | (((_ | _ | _) | _) | _)) _ <;> first | rfl | exact trunc_front _) (light_map ?_)
  obtain ⟨⟨s, D⟩, t⟩ := s
  have room {γ : Type} (s : Safe G) (n t) (f : Safe G → γ) : Light (ownPart part) ((f <$> s.room false n).serve ((toKem k p).inner _) t) := by
    unfold Safe.room; split_ifs <;> trivial
  have next {γ : Type} (s : Safe G) (n t) (f : Bytes × Safe G → γ) : Light (ownPart part) ((f <$> s.next false n).serve ((toKem k p).inner _) t) := by
    simp only [Safe.next, Safe.room, Bool.false_eq_true, if_false]; split_ifs <;> exact fun _ => trivial
  cases x
  case ask | onlinePad | draws | dither | wide | refused | disclose | fall => cases e
  case hash => exact ⟨fun _ => rfl, fun _ => trivial⟩
  case hedge | source => trivial
  case nonce => exact next ..
  case seed => simp only [once, Safe.answer, Functor.map_map]; exact next ..
  case enc h =>
    cases h
    · simp only [once, Safe.answer]
      cases s.owner
      · trivial
      refine ring_light k p (x := .enc ..) (fun r => ?_) trivial
      rcases r with ⟨_ | x, t⟩
      · exact (congrArg (fun q => Light _ (Prog.serve _ q t)) (Functor.map_map ..)).mpr (next ..)
      · exact (congrArg (fun q => Light _ (Prog.serve _ q t)) (Functor.map_map ..)).mpr (room ..)
    · simp only [once, Safe.answer, Functor.map_map]; exact next ..
  case pair h ct n x y =>
    have two (u : Stream) (t) := ring_light k p (x := .theirs h ct (encode y)) (s := t) (f := fun r => .ret ((s.pairs.length,
      ({ s with pairs := s.pairs ++ [xor64 u r.1], pairsOf := s.pairsOf ++ [some h] } : Safe G), D), r.2)) (fun _ => trivial) fun v t => by simp only [xor_right]
    simp only [once, Safe.answer]
    cases s.kems.getD n (.inr [])
    · exact ring_light k p (x := .mine ..) (fun r => two ..) fun u t => by simp only [Prog.bind, xor_left]; rfl
    · exact ring_light k p (x := .ask ..) (fun r => two ..) fun u t => by simp only [Prog.bind, xor_left]; rfl
  case outside h ct y =>
    exact ring_light k p (x := .theirs ..) (f := fun r => .ret ((r.1.read 0 64, s, D), r.2)) (fun _ => trivial) fun u t => by
      simp (disch := decide) only [read_trunc]
  case run | tag | commitHash | check =>
    exact ⟨fun u => by simp (disch := decide) only [ownPart, part, funPart, Prog.bind, comp_apply, read_trunc]; rfl, fun _ => trivial⟩

/-! ## The split composite is the composite of the split layers -/
attribute [local irreducible] Stored.whole Stored.head
theorem right_bind {Q Z₀ : Type} {R : Q → Type} {V₀ : Z₀ → Type} (g : β → Prog (Q ⊕ Z) (Two R V) γ) :
    ∀ q : Prog (Q ⊕ Z) (Two R V) β, right (V₀ := V₀) (q.bind g) = (right q).bind fun a => right (g a)
  | .ret _ => rfl | .draw _ f => congrArg _ (funext fun b => right_bind g (f b))
  | .ask (.inl _) f | .ask (.inr _) f => congrArg _ (funext fun b => right_bind g (f b))
theorem right_side : ∀ q : Prog _ (Parts UniformCell) β, ((onR q).via fun y => call (R := Two Asked Both) (.inr y)) =
    right (q.via fun y => call (R := Two Asked (Parts UniformCell)) (.inr y))
  | .ret _ => rfl | .draw _ f => congrArg _ (funext fun b => right_side (f b)) | .ask _ f => congrArg _ (funext fun b => right_side (f b))
theorem right_cut (b : Bool) : ∀ q : Sk β, (right q).via (MoulinMajority.Counted.Programs.through fun z => cut (b, z)) = right ((q.via (ringOut b)).via (MoulinMajority.Counted.Programs.through way))
  | .ret _ => rfl | .draw _ f => congrArg _ (funext fun a => right_cut b (f a)) | .ask (.inl _) f => congrArg _ (funext fun a => right_cut b (f a))
  | .ask (.inr (.inl _, _)) f | .ask (.inr (.inr _, _)) f =>
    (congrArg₂ Prog.bind (right_side _) (funext fun a => right_cut b (f a))).trans (right_bind ..).symm
theorem left_side (s) : ∀ q : Prog _ (Parts UniformCell) β, (q.via fun y => call (R := Two Flagged.Reply (Parts UniformCell)) (.inr y)).serve
    ((ringS k p).inner _) s = (·, s) <$> (onL q).via fun y => call (R := Two Asked Both) (.inr y)
  | .ret _ => rfl | .draw _ f => congrArg _ (funext fun b => left_side s (f b)) | .ask _ f => congrArg _ (funext fun b => left_side s (f b))
theorem serve_cut (b : Bool) (q : Sf G β) (s) : (q.serve ((toKem k p).inner _) s).via (MoulinMajority.Counted.Programs.through fun z => cut (b, z)) =
    ((q.via (safeOut b)).via (MoulinMajority.Counted.Programs.through way)).serve ((ringS k p).inner _) s := by
  refine (Common.via_serve ..).trans (Eq.trans ?_ ((congrArg (Prog.serve _ · s) (Common.via_via ..)).trans (Common.serve_via ..)).symm)
  refine congrArg (Prog.serve · q s) (funext₂ fun x s => ?_)
  rcases x with y | f | x
  · refine (right_cut b _).trans (Eq.trans ?_ (Cost.Sim.bind_ret _).symm)
    exact congrArg right (split_host (L := ringM k p) (b, y) s).symm
  all_goals exact Eq.symm ((congrArg (Prog.serve _ · s) (Cost.Sim.bind_ret _)).trans (left_side k p s _))
abbrev cutL := split (marked ((guard k).comp (toKem k p)) heavy) (V' := Both) (laws (fun z => Stored.Part.law z.2) fun z => Stored.Part.law z.2) cut
theorem cut_first (i) : (cutL k p).first i = ((safeS k).comp (ringS k p)).first i := by
  refine (split_first ..).trans ((via_marks ..).trans ((Common.via_bind ..).trans ?_))
  exact congrArg₂ Prog.bind ((right_cut true _).trans (congrArg right (split_first (L := ringM k p) i).symm)) rfl
theorem cut_host (x s) : (cutL k p).host x s = ((safeS k).comp (ringS k p)).host x s := by
  refine (split_host ..).trans ((via_marks ..).trans ((Common.via_map ..).trans (congrArg _ ((serve_cut k p _ _ _).trans ?_))))
  exact congrArg (Prog.serve _ · _) (split_host (L := safeM k) x s.1).symm
theorem cut_last (b s) : (cutL k p).last b s = ((safeS k).comp (ringS k p)).last b s :=
  (split_last ..).trans ((via_marks ..).trans ((right_cut true _).trans (congrArg right (split_last (L := ringM k p) b s.2).symm)))
theorem cut_same (B) (i) : Same (((guard k).comp (toKem k p)).run B i) ((cutL k p).run B i) :=
  Moulin.Counted.Same.trans (split_same (L := (guard k).comp (toKem k p)) pieces_cut B i) (marked_same (low_light k p) worth_cut B i)
theorem low_same (B) (i) : Same (((guard k).comp (toKem k p)).run B i) (((safeS k).comp (ringS k p)).run B i) :=
  Moulin.Counted.Same.trans (cut_same k p B i) (Moulin.Counted.Same.layer _ (fun i => .of_eq (cut_first k p i)) (fun x s => .of_eq (cut_host k p x s))
    (fun b s => .of_eq (cut_last k p b s)) (fun _ => .refl _) i)
end MoulinMajority.Adaptive.OnBytes.Code.Solver
