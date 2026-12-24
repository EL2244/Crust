import RobustTables.Statement.Claims
import MoulinTables.Proof.Sampled.Wire

/-! # The low game under the sampler and under drawn moves, move by move -/
noncomputable section
namespace RobustTables.Noise
open Common Common.KeyOnly Function Classical MoulinTables MoulinTables.Wire Firm
open MoulinTables.SampledWire (Run Cells place shifted movesOf at_place Plain Still Ends hostOf relay plain passed merge fresh passed_place
  move_hold)
open Finset hiding image
variable {p : Profile} {X : Firm p} {α : Type} (C C' : Finset p.Party) (Q : ℕ) (key : Key)

abbrev Ans : Bytes ⊕ X.Low → Type := Two (fun _ => Out) Low.Reply
abbrev All (X : Firm p) := Spare × X.Core × Vault p
def lowHost (mv : X.Host) : (x : Bytes ⊕ X.Low) → All X → Run X.R (Ans x × All X)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, s => lowMove C' mv key x s
/-- The code that names drawn moves at a pass on an attempt. -/
def naming (μ : PMF Shift) : (x : Bytes ⊕ X.Low) → X.LowPlayer (Ans x)
  | .inr (.wire (.call (.hold j (.attempt a)) named)) => do
    let δ ← sample (each p.N fun _ => μ)
    call (R := Ans) (.inr (.wire (.call (.hold j (.attempt a)) (update named (some (.attempt a)) (shifted (named (some (.attempt a))) δ)))))
  | x => call (R := Ans) x
theorem moving_eq (μ) (A : X.LowPlayer α) : Firm.moving μ A = A.via (naming μ) := by
  unfold Firm.moving
  refine congrArg (Prog.via · A) (funext fun x => ?_)
  rcases x with x | (_ | _ | _ | ⟨x, _⟩) | _ | _ | _ | _ <;> try rfl
/-- The record with the moves of the cells. -/
def put (u : Cells p) (W : X.Core) : X.Core := ⟨place u W.desk, W.seen⟩
def raise {β : Type} (u : Cells p) (r : β × All X) : β × All X := (r.1, r.2.1, put u r.2.2.1, r.2.2.2)

theorem bare_place (u) (W : Desk X.R) (c) : SampledWire.bare ((place u W).setting c) = SampledWire.bare (W.setting c) := by
  simp only [SampledWire.bare, Desk.setting, at_place]
  rfl
theorem right_bare (σ : Setting X.R) (k : X.Keyed) (t v i j) : k.Right C' (SampledWire.bare σ) t v i j = k.Right C' σ t v i j := by cases k <;> rfl
theorem probed_place {Z : Type} {Y : Z → Type} (u) (W : Desk X.R) (v i j) (k : X.Keyed) :
    probed (Z := Z) (Y := Y) C' (place u W) v i j k = probed C' W v i j k := by
  simp only [probed]
  refine congrArg (· <$> _) (funext fun t => ?_)
  rw [← right_bare, bare_place, right_bare]
theorem peeked_put {Z : Type} {Y : Z → Type} (u) (W : X.Core) (j n i k g) :
    peeked (Z := Z) (Y := Y) C' (put u W) j n i k g = peeked C' W j n i k g := by
  simp only [peeked, put, SampledWire.accept_place]
theorem still_put (u) (W : X.Core) : (put u W).still = W.still := by
  simp only [Core.still, put, place]
  congr 2
  funext k
  cases W.desk.named k <;> rfl
theorem after_put (u) (W : X.Core) (D : Desk X.R) (x : Wire.Move X.R) (r) : (put u W).after (place u D) x r = put u (W.after D x r) := by
  cases x <;> rfl
theorem after_desk (W : X.Core) (D : Desk X.R) (x : Wire.Move X.R) (r) : (W.after D x r).desk = D := by cases x <;> rfl

/-- Neither a commit nor a pass. -/
def Level : Bytes ⊕ X.Low → Prop | .inr (.wire x) => Plain (.inr x) | _ => True
theorem plain_move (ν) {x : Wire.Move X.R} (hx : Plain (.inr x)) (W : Desk X.R) (V : Vault p) :
    (∀ u, Wire.move C C' Q key x (place u W, V) = SampledWire.lift u <$> moveWith ν C C' Q key x (W, V)) ∧
    Ends (fun r => Still W r.2.1) (moveWith ν C C' Q key x (W, V)) := by
  obtain ⟨a, b⟩ := plain C C' Q key ν (.pure 0) hx W V
  refine ⟨fun u => ?_, b⟩
  have r : relay (.pure 0) (.inr x) = call (R := SampledWire.Ans) (.inr x) := by
    rcases x with _ | _ | _ | ⟨x, _⟩ <;> try rfl
    cases x <;> first | rfl | exact hx.elim
  have := a u
  rwa [r, serve_call] at this
/-- The move is the same under both hosts, and leaves the desk still. -/
def Alike (ν : Shares → PMF Pair) (μ : PMF Shift) (x : Bytes ⊕ X.Low) (U : Spare) (W : X.Core) (V : Vault p) : Prop :=
  (∀ u, (naming μ x).serve (lowHost C' key (Wire.move C C' Q key)) (U, put u W, V) = raise u <$> lowHost C' key (moveWith ν C C' Q key) x (U, W, V)) ∧
  Ends (fun r => Still W.desk r.2.2.1.desk) (lowHost C' key (moveWith ν C C' Q key) x (U, W, V))
theorem level_wire (ν μ) {x : Wire.Move X.R} (hx : Plain (.inr x)) (U : Spare) (W : X.Core) (V : Vault p) :
    Alike C C' Q key ν μ (.inr (.wire x)) U W V := by
  have same : Still W.desk W.desk := ⟨.refl _, rfl, rfl⟩
  have desk (u) : (put u W).desk = place u W.desk := rfl
  obtain ⟨a, b⟩ := plain_move C C' Q key ν hx W.desk V
  have r : naming μ (.inr (.wire x)) = call (R := Ans) (.inr (.wire x)) := by
    rcases x with _ | _ | _ | ⟨x, _⟩ <;> try rfl
    cases x <;> first | rfl | exact hx.elim
  have b' {f : x.Reply × Desk X.R × Vault p → Spare} : Ends (fun r : x.Reply × All X => Still W.desk r.2.2.1.desk)
      ((fun r => (r.1, f r, W.after r.2.1 x r.1, r.2.2)) <$> moveWith ν C C' Q key x (W.desk, V)) :=
    .map (SampledWire.mono b fun r h => by simpa only [after_desk] using h)
  simp only [Alike, r, serve_call, lowHost]
  cases x with
  | call x named =>
    have ad (u) : (place u W.desk).Admits x = W.desk.Admits x := by cases x <;> rfl
    simp only [lowMove, desk, a, ad]
    split_ifs
    · exact ⟨fun u => by simp only [Functor.map_map, raise, SampledWire.lift, after_put], b'⟩
    · exact ⟨fun _ => rfl, same⟩
  | _ => exact ⟨fun u => by simp only [lowMove, desk, a, Functor.map_map, raise, SampledWire.lift, after_put], b'⟩
theorem ends_map {β γ : Type} {P : γ → Prop} (f : β → γ) (c : Run X.R β) (h : ∀ b, P (f b)) : Ends P (f <$> c) := .map (.all _ h)
theorem level (ν μ) {x : Bytes ⊕ X.Low} (hx : Level x) (U : Spare) (W : X.Core) (V : Vault p) : Alike C C' Q key ν μ x U W V := by
  have same : Still W.desk W.desk := ⟨.refl _, rfl, rfl⟩
  have desk (u) : (put u W).desk = place u W.desk := rfl
  rcases x with z | x | ⟨v, i, j, k⟩ | _ | ⟨j, n, i, k⟩ | y
  · exact ⟨fun u => by simp only [naming, serve_call, lowHost, Functor.map_map, raise], ends_map _ _ fun _ => same⟩
  · exact level_wire C C' Q key ν μ hx U W V
  · simp only [Alike, naming, serve_call, lowHost, lowMove, desk, probed_place, Functor.map_map, raise]
    generalize probed C' W.desk v i j k = c
    exact ⟨fun _ => trivial, ends_map _ c fun _ => same⟩
  · simp only [Alike, naming, serve_call, lowHost, lowMove, still_put]
    exact ⟨fun _ => rfl, same⟩
  · simp only [Alike, naming, serve_call, lowHost, lowMove, peeked_put, Functor.map_map, raise]
    generalize peeked C' W j n i k _ = c
    exact ⟨fun _ => trivial, ends_map _ c fun _ => same⟩
  · simp only [Alike, naming, serve_call, lowHost, lowMove]
    exact ⟨fun _ => rfl, same⟩

/-! ## A pass -/
theorem low_hold (mv : X.Host) (U : Spare) (W : X.Core) (V : Vault p) (j y named)
    (e : mv (.call (.hold j y) named) (W.desk, V) = pure (((), none), passed C W.desk named j y, V)) :
    lowHost C' key mv (.inr (.wire (.call (.hold j y) named))) (U, W, V) = if U.Lets (p := p) (.hold j y) then
      pure (((), none), U.after (p := p) (.hold j y), ⟨passed C W.desk named j y, W.seen⟩, V) else pure (((), none), U, W, V) := by
  simp only [lowHost, lowMove, e, Desk.Admits, and_true]
  split_ifs
  · simp [Core.after]
  · rfl
theorem naming_hold (μ u) (U : Spare) (W : X.Core) (V : Vault p) (j y named) {τ : Type} (h t)
    (ψ : (Ans (X := X) (.inr (.wire (.call (.hold j y) named))) × All X) × τ → ENNReal) :
    mean (lawWith h ((naming μ (.inr (.wire (.call (.hold j y) named)))).serve (lowHost C' key (Wire.move C C' Q key)) (U, put u W, V)) t) ψ =
      if U.Lets (p := p) (.hold j y) then mean (fresh μ named y) fun n =>
        ψ ((((), none), U.after (p := p) (.hold j y), put (merge W.desk u n) ⟨passed C W.desk named j y, W.seen⟩, V), t)
      else ψ ((((), none), U, put u W, V), t) := by
  have e (named) := low_hold C C' key (Wire.move C C' Q key) U (put u W) V j y named (move_hold C C' Q key _ V j y named)
  cases y with
  | attempt a =>
    simp only [naming, serve_seq, serve_sample, serve_call, bind_map_left, e, lawWith_sample_seq, mean_bind, fresh, mean_map]
    split_ifs
    · simp only [lawWith_pure, mean_pure]
      refine mean_congr _ fun δ _ => ?_
      simp only [put]
      rw [← passed_place]
      congr 7
      funext k
      by_cases e : k = some (.attempt a)
      · subst e; simp only [update_self]
      · simp only [update_of_ne e]; rfl
    · simp only [lawWith_pure, mean_pure, mean_const]
  | kit | coin =>
    simp only [naming, serve_call, e, fresh]
    split_ifs
    · simp only [lawWith_pure, mean_pure, put]
      rw [← passed_place]; rfl
    · simp only [lawWith_pure, mean_pure]

end RobustTables.Noise
