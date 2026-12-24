import Glaze.Finer.Game.Proof.Parts.Tables
import Glaze.Finer.Game.Proof.Parts.Fair
-- A copy of `Glaze.Game.Proof.Parts.Direct` for cells of 11 bits and more signers.
/-! # The reductions by parts act as those on whole answers -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Common.Prog Classical Function OnEngine
variable {Γ : Setting} {oneKey : Bool} {d : ℕ} {α : Type}

theorem keeps_cell {Q Z : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) {i : DecidableEq Z} :
    keeps (V := R) ν (.inr z) T = (T z).elim ((fun v => (v, @update _ (fun z => Option (V z)) i T z (some v))) <$> sample (ν z)) fun v => pure (v, T) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  simp only [keeps]; cases T z <;> rfl
theorem update_right {X Z : Type} {U : X → Type} {V : Z → Type} {i : DecidableEq (X ⊕ Z)} {j : DecidableEq Z} (t : Tab (Two U V)) (z : Z) (v : V z) :
    (fun y => @update _ (fun z => Option (Two U V z)) i t (.inr z) (some v) (.inr y)) =
      @update _ (fun z => Option (V z)) j (fun y => t (.inr y)) z (some v) := by
  funext y
  by_cases e : y = z
  · subst e; simp
  · simp [e]
theorem update_middle {X Y Z : Type} {U : X → Type} {W : Y → Type} {V : Z → Type} {i : DecidableEq ((X ⊕ Z) ⊕ Y)} {j : DecidableEq Z}
    (t : Tab (Two (Two U V) W)) (z : Z) (v : V z) :
    (fun y => @update _ (fun z => Option (Two (Two U V) W z)) i t (.inl (.inr z)) (some v) (.inl (.inr y))) =
      @update _ (fun z => Option (V z)) j (fun y => t (.inl (.inr y))) z (some v) := by
  funext y
  by_cases e : y = z
  · subst e; simp
  · simp [e]
theorem via_cell {Q Q' β γ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (o : Option β) (μ : PMF β) (f g : β → γ) :
    (o.elim (f <$> sample μ) fun v => pure (g v) : Prog Q R γ).via h = o.elim (f <$> sample μ) fun v => pure (g v) := by cases o <;> rfl
variable {ω : Cut Γ.R.Word} (hω : ω.Fair Γ.R.law)
theorem own_whole {D : Draws Γ.ρ Γ.R} (y : Part (glazeCut ω)) : wholeTwists (fun _ => ownPart (D := D) y) = fun _ =>
    .ask (.oracle y.1) fun v => .ret ((glazeCut ω y.1).e v y.2) := by
  rcases y with ⟨y | (z | z) | z, i⟩
  case inr.inl.inr => cases z <;> rfl
  all_goals rfl
section
variable {D : Draws Γ.ρ Γ.R}
/-- A move of the adversary, as a move of the game below or a call for a part. -/
def actAll : (x : Move (All.parted ω D oneKey d).scheme) →
    Prog (Move D.scheme ⊕ Part (All.cuts ω D oneKey d)) (Two Move.Reply (Part.Ans _)) x.Reply :=
  let move (y : Move D.scheme) : Prog (Move D.scheme ⊕ Part (All.cuts ω D oneKey d)) (Two Move.Reply (Part.Ans _)) y.Reply := .ask (.inl y) .ret
  fun
  | .oracle ⟨.inl y, i⟩ => .ask (.inl (.oracle y)) fun v => .ret ((glazeCut ω y).e v i)
  | .oracle ⟨.inr z, i⟩ => .ask (.inr ⟨.inr z, i⟩) .ret
  | .step i run y => move (.step i run y) | .ideal c y => move (.ideal c y) | .corrupt _ => pure none
include hω in
theorem all_same (C) (A : Adversary (All.parted ω D oneKey d).scheme α) (x) :
    (wholeTwists (All.unseededParts C A) x).Same (All.unseeded C (readWhole (early := fun _ _ => none) _ (fun _ => True) A) x) := by
  obtain ⟨pub, st⟩ := x
  refine Same.sample_right _ fun s _ => Same.sample_right _ fun κ _ => ?_
  show Same (Prog.via _ (Prod.fst <$> _)) _
  generalize written oneKey C pub.1.1 _ s κ = T
  simp only [readWhole, if_true]
  generalize A _ = p
  let W : Tab (All.protocol D oneKey d).RO := fun | .inl _ => none | .inr z => T z
  refine .trans (.of_eq ?_) ((keeps_same (all_fair hω D oneKey d) (p.via actAll) W).trans (.of_eq ?_))
  · rw [serve_via, via_map, via_serve]
    refine congrArg₂ (fun h t => Prod.fst <$> p.serve h t) (funext fun x => funext fun t => ?_) (funext fun y => ?_)
    · rcases x with ⟨y | z, i⟩ | _ | _ | _
      · exact (via_map ..).trans (congrArg _ (congrFun (own_whole ⟨y, i⟩) (pub, st)))
      · exact (via_cell ..).trans ((serve_call ..).trans (keeps_cell ..)).symm
      all_goals rfl
    · rcases y with ⟨y | z, i⟩ <;> rfl
  · rw [via_via, serve_via]
    erw [serve_via, ← serve_abs (fun (W : Tab (All.protocol D oneKey d).RO) z => W (.inr z)) (fun x t => ?_) p W, Functor.map_map]
    rcases x with ⟨y | z, i⟩ | _ | _ | _
    · rfl
    · show Prog.bind (Prog.bind (keeps (All.protocol D oneKey d).ν (.inr (.inr z)) t) _) _ = Prog.bind (Option.elim (t (.inr z)) _ _) _
      rw [keeps_cell (i := fun a b => propDecidable (a = b))]
      rcases t (.inr z) with _ | v
      · exact congrArg (Prog.draw _) (funext fun v => congrArg (fun u => Prog.ret (z.cut.e v i, u))
          (by dsimp only; convert update_right t z v))
      · rfl
    all_goals rfl
end
section
variable {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws} {τ : Cut N.Tape}
def actStreams : (x : Move (Streams.parted ω N τ oneKey d).scheme) →
    Prog (Move P.draws.scheme ⊕ Part (Streams.cuts ω N τ oneKey d)) (Two Move.Reply (Part.Ans _)) x.Reply :=
  let move (y : Move P.draws.scheme) : Prog (Move P.draws.scheme ⊕ Part (Streams.cuts ω N τ oneKey d)) (Two Move.Reply (Part.Ans _)) y.Reply :=
    .ask (.inl y) .ret
  fun
  | .oracle ⟨.inl (.inl y), i⟩ => .ask (.inl (.oracle y)) fun v => .ret ((glazeCut ω y).e v i)
  | .oracle ⟨.inl (.inr z), i⟩ => .ask (.inr ⟨.inl (.inr z), i⟩) .ret
  | .oracle ⟨.inr z, i⟩ => .ask (.inr ⟨.inr z, i⟩) .ret
  | .step i run y => if Streams.Capped y then move (.step i run y) else pure none
  | .ideal c y => move (.ideal c y) | .corrupt _ => pure none
include hω in
theorem streams_same (C) (A : Adversary (Streams.parted ω N τ oneKey d).scheme α) (x) (fair : τ.Fair N.law) :
    (wholeTwists (Streams.unstreamedParts C A) x).Same (Streams.unstreamed (Streams.unseeded C (readWhole _ Streams.Capped A)) x) := by
  obtain ⟨pub, st⟩ := x
  refine Same.sample_right _ fun s _ => Same.sample_right _ fun κ _ => ?_
  show Same (Prog.via _ (Prod.fst <$> _)) (Prod.fst <$> (Prod.fst <$> _ : Prog _ _ _).serve _ _)
  generalize written oneKey C pub.1.1 _ s κ = T
  simp only [readWhole]
  generalize A _ = p
  let W : Tab (Streams.protocol N oneKey d).RO := fun | .inl _ => none | .inr z => T z
  refine .trans (.of_eq ?_) ((keeps_same (streams_fair hω fair oneKey d) (p.via actStreams) W).trans (.of_eq ?_))
  · rw [serve_via, via_map, via_serve]
    refine congrArg₂ (fun h t => Prod.fst <$> p.serve h t) (funext fun x => funext fun t => ?_) (funext fun y => ?_)
    · rcases x with ⟨(y | z) | z, i⟩ | ⟨_, _, y⟩ | _ | _
      · exact (via_map ..).trans (congrArg _ (congrFun (own_whole ⟨y, i⟩) (pub, st)))
      · exact (via_cell ..).trans ((serve_call ..).trans (keeps_cell ..)).symm
      · exact (via_cell ..).trans ((serve_call ..).trans (keeps_cell ..)).symm
      · by_cases c : Streams.Capped y <;> simp only [actStreams, c, if_true, if_false] <;> rfl
      all_goals rfl
    · rcases y with ⟨(y | z) | z, i⟩ <;> rfl
  · rw [via_via, serve_via, serve_map]
    erw [serve_via, serve_serve_pair, ← serve_abs (fun W : Tab (Streams.protocol N oneKey d).RO =>
      (fun z => W (.inr z), fun z => W (.inl (.inr z)))) (fun x t => ?_) p W, Functor.map_map, Functor.map_map, Functor.map_map]
    rcases x with ⟨(y | z) | z, i⟩ | ⟨_, _, y⟩ | _ | _
    · rfl
    · show Prog.bind (Prog.bind (keeps (Streams.protocol N oneKey d).ν (.inr (.inl (.inr z))) t) _) _ =
        Prog.bind (Prog.bind (Option.elim (t (.inl (.inr z))) _ _) _) _
      rw [keeps_cell (i := fun a b => propDecidable (a = b))]
      rcases t (.inl (.inr z)) with _ | v
      · exact congrArg (Prog.draw _) (funext fun v => congrArg (fun u => Prog.ret ((Streams.cut N τ z).e v i, u)) (Prod.ext
          (funext fun _ => by simp) (update_middle t z v)))
      · rfl
    · show Prog.bind (Prog.bind (keeps (Streams.protocol N oneKey d).ν (.inr (.inr z)) t) _) _ =
        Prog.bind (Prog.serve _ (Prog.bind (Option.elim (t (.inr z)) _ _) _) _) _
      rw [keeps_cell (i := fun a b => propDecidable (a = b))]
      rcases t (.inr z) with _ | v
      · exact congrArg (Prog.draw _) (funext fun v => congrArg (fun u => Prog.ret (z.cut.e v i, u)) (Prod.ext
          (update_right t z v) (funext fun _ => by simp)))
      · rfl
    · by_cases c : Streams.Capped y <;> simp only [actStreams, c, if_true, if_false] <;> rfl
    all_goals rfl
end
theorem directAlike : DirectAlike := fun _ _ _ _ C _ h => ⟨fun _ A x => all_same h C A x, fun _ _ _ A x f => streams_same h C A x f⟩

end Glaze.Game.OnParts
