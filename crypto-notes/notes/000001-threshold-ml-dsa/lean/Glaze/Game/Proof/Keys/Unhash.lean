import Glaze.Game.Proof.Keys.UnhashTools
import Glaze.Game.Proof.Keys.Middle
/-! # One random stream for each pair, as pads that the adversary draws and tags on unhashed inputs -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Channels Function Classical
open Moulin.Engine (Setup Face After Crs Piece)
open OnWire (limits desk)
open MoulinUnaided.EngineWire hiding openGame chance cost compile wired ActAlike Move Streams pass
open scoped ENNReal
namespace Unhash
variable {G : Setup} {α β : Type} {F : Face G} {Φ : MoulinUnaided.EngineWire.Suite G} (Ψ : Wider Φ) (ρ : Moulin.Engine.Rules G) (K : After F α) (s : Crs G)

/-- The pair and the hashed input of a stream. -/
def cut (y : MoulinUnaided.EngineWire.Handle G × MoulinUnaided.EngineWire.In G) : Peers G × MoulinUnaided.EngineWire.Input G Piece Piece := (y.1.2, Φ.hashed y.2)
abbrev Low (Φ : MoulinUnaided.EngineWire.Suite G) := (MoulinUnaided.EngineWire.Desk G × MoulinUnaided.EngineWire.Held Φ)
/-- A move, with the streams of tags for each pair. -/
def net (x : MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ) (z : Low Φ × K.σ) :
    Prog (K.Z ⊕ Peers G × MoulinUnaided.EngineWire.Input G Piece Piece) (Two K.V fun _ => Φ.Tag × Moulin.Engine.Dealt) (Asking F Φ x × Low Φ × K.σ) :=
  (moved ρ limits s K x z).via (Channels.through (cut (Φ := Φ)))
/-- All key names of a pair as one. -/
def merged : (y : K.Z ⊕ MoulinUnaided.EngineWire.Handle G × (MoulinUnaided.EngineWire.Input G Piece Piece ⊕ PadInput G)) → Prog (K.Z ⊕ Peers G × (MoulinUnaided.EngineWire.Input G Piece Piece ⊕ PadInput G))
    (Two K.V fun _ => (Φ.Tag × Moulin.Engine.Dealt) × MoulinUnaided.EngineWire.Pad) (Two K.V (fun _ => (Φ.Tag × Moulin.Engine.Dealt) × MoulinUnaided.EngineWire.Pad) y)
  | .inl z => .ask (.inl z) .ret | .inr y => .ask (.inr (y.1.2, y.2)) .ret
def merge : (y : (MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ) ⊕ MoulinUnaided.EngineWire.Handle G × PadInput G) →
    Prog ((MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ) ⊕ Peers G × PadInput G) (Two (Asking F Φ) fun _ => MoulinUnaided.EngineWire.Pad) (Two (Asking F Φ) (fun _ => MoulinUnaided.EngineWire.Pad) y)
  | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1.2, y.2)) .ret
/-- A move through the layer of pads, with the streams of tags and pads for each pair. -/
def net₂ (x : MoulinUnaided.EngineWire.Move F Φ ⊕ MoulinUnaided.EngineWire.Small Φ) (t : MoulinUnaided.EngineWire.Whole Φ × K.σ) : Prog (K.Z ⊕ Peers G × (MoulinUnaided.EngineWire.Input G Piece Piece ⊕ PadInput G))
    (Two K.V fun _ => (Φ.Tag × Moulin.Engine.Dealt) × MoulinUnaided.EngineWire.Pad) (Asking F Φ x × MoulinUnaided.EngineWire.Whole Φ × K.σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((lines Ψ ρ limits s x t.1).serve (atop K) t.2).via (merged K)
theorem below_eq [Fintype F.W] [Nonempty F.W] : OnKeys.below ρ K Ψ s = past (MoulinUnaided.EngineWire.wide (net₂ Ψ ρ K s)) := by
  funext x t
  rcases x with x | z | y
  · simp only [OnKeys.below, past, MoulinUnaided.EngineWire.wide, net₂, via_map, via_via]
    congr 2
    funext y; rcases y with y | y <;> rfl
  · rfl
  · rfl
theorem widen_merged (p : Open K Φ β) : (MoulinUnaided.EngineWire.widen K p).via (merged K) = (p.via (Channels.through (cut (Φ := Φ)))).via (lift (PadInput G) MoulinUnaided.EngineWire.Pad) := by
  rw [MoulinUnaided.EngineWire.widen, via_via, via_via]; exact congrArg p.via (funext fun | .inl _ => rfl | .inr _ => rfl)
theorem carried_merged (q : Prog _ (Two (Asking F Φ) fun _ : MoulinUnaided.EngineWire.Handle G × PadInput G => MoulinUnaided.EngineWire.Pad) β) (w : Low Φ) (k : K.σ) :
    ((q.serve (carried ρ limits s) w).serve (atop K) k).via (merged K) =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (q.via merge).serve (MoulinUnaided.EngineWire.wide (net ρ K s)) (w, k) := by
  induction q using Prog.induction_do generalizing w k with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, via_bind, via_sample, via_map, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, via_bind, via_call, _root_.map_bind, ih]
    rcases x with x | y
    · rw [carried, serve_map, ground_serve, via_map, via_map, widen_merged,
        show merge (.inl x) = call (R := Two (Asking F Φ) fun _ : Peers G × PadInput G => MoulinUnaided.EngineWire.Pad) (.inl x) from rfl, serve_call]
      simp only [MoulinUnaided.EngineWire.wide, net, moved, via_map, bind_map_left]
    · rfl
theorem net₂_serve (B : Prog _ (Asking F Φ) β) (b : MoulinUnaided.EngineWire.Book Φ) (w : Low Φ) (k : K.σ) : B.serve (net₂ Ψ ρ K s) ((b, w), k) =
    (fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)) <$> ((B.serve (paddingParts Ψ) b).via merge).serve (MoulinUnaided.EngineWire.wide (net ρ K s)) (w, k) := by
  induction B using Prog.induction_do generalizing b w k with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, via_bind, via_sample, via_map, serve_map, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, via_bind, _root_.map_bind, net₂, lines, serve_map, via_map, carried_merged, bind_map_left]
    exact congrArg _ (funext fun r => ih ..)

variable [Fintype F.W] [Nonempty F.W] {Ψ} (Ξ : Widest Ψ) (A : Caller F Φ α)
/-- The adversary with the layer, the five oracles and the pads of openings. -/
def upper (p : Fin G.n → Fin G.n → B32) (x : F.I × Crs G) (T : OnKeys.Table F Φ) : Prog _ (Asking F Φ) (α × Prop) := Prod.fst <$> (layered Ξ p A x).serve
  (keeps (V' := Two (Ora₆.Ans F Φ) fun _ => Veil) fun | .inl z => z.law | .inr _ => Common.unif _) fun | .inl z => T z | .inr _ => none
/-- The verdict. -/
def closing {X Y : Type} (r : (α × Prop) × K.σ) : Prog (K.Z ⊕ X) (Two K.V fun _ => Y) Prop :=
  (· = true ∨ r.1.2) <$> (K.last r.1.1 r.2).via fun z => .ask (.inl z) .ret
omit [Fintype F.W] [Nonempty F.W] in
theorem closing_lift {H X X' Y Y' : Type} (r) : (closing K (X := H × X) (Y := Y) r).via (lift X' Y') = closing K r := by
  rw [closing, via_map, via_via]; rfl
theorem play_le (E : Env K.Z K.V) (p) (y : F.I × K.σ) (T : OnKeys.Table F Φ) (e : E.σ) :
    mean (lawWith (rand E _ _) (Prod.fst <$> (play Ξ p A ρ K s y).serve (keeps Ora₆.law) T) (fun _ => none, e)) (fun r => ind r.1) ≤
      mean (lawWith (rand E _ _) ((aside (fun _ => Common.unif MoulinUnaided.EngineWire.Pad) ((Prod.fst <$> (upper Ξ A p (y.1, s) T).serve (paddingParts Ψ) .init).via merge)).serve
        (net ρ K s) (OnParts.opened s, y.2) >>= fun r => closing K (r.1, r.2.2)) (fun _ => none, e)) fun r => ind r.1 := by
  let U := Prod.fst <$> (layered Ξ p A (y.1, s)).serve (inside Ora₆.law) T
  have a : Prod.fst <$> (play Ξ p A ρ K s y).serve (keeps Ora₆.law) T = U.serve (MoulinUnaided.EngineWire.wide (net₂ Ψ ρ K s)) ((.init, OnParts.opened s), y.2) >>=
      fun r => (closing K (r.1, r.2.2)).via (lift _ Veil) := by
    rw [play, serve_seq, below_eq, past_serve, bind_map_left, _root_.map_bind, serve_map, bind_map_left]
    refine congrArg _ (funext fun r => ?_)
    rw [closing_lift, closing]
    dsimp only
    rw [serve_map, show (K.last r.1.1.1 r.2.2).via (fun z => (.ask (.inl (.inl z)) .ret : Prog _ (Two (Streams K Φ) (Ora₆.Ans F Φ)) _)) =
      ((K.last r.1.1.1 r.2.2).via fun z => (.ask (.inl z) .ret : Prog _ (Streams K Φ) _)).via fun y => .ask (.inl y) .ret from by
        rw [via_via]; rfl, keeps_left]
    simp only [Functor.map_map]
  have b : aside (fun _ => Common.unif Veil) U = upper Ξ A p (y.1, s) T := by
    have := inside_serve Ora₆.law (fun _ : Peers G × VeilInput G => Common.unif Veil) (fun | .inl z => z.law | .inr _ => Common.unif _)
      (fun _ => rfl) (fun _ => rfl) (layered Ξ p A (y.1, s)) fun | .inl z => T z | .inr _ => none
    rw [aside, serve_map, upper]
    erw [this]
    simp only [Functor.map_map]
  rw [a]
  refine (wide_le E (net₂ Ψ ρ K s) U (fun r => closing K (r.1, r.2.2)) _ (T₁ := fun _ => none) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ e).trans ?_
  rw [b, net₂_serve, bind_map_left]
  refine le_of_eq_of_le ?_ (wide_le E (net ρ K s) _ (fun r => closing K (r.1, r.2.2)) _ (T := fun _ => none) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ e)
  rw [via_map, serve_map, bind_map_left]
  simp only [closing_lift]
omit [Fintype F.W] [Nonempty F.W] in
theorem moved_only (x z) : Only (Sum.elim (fun _ => True) fun y : MoulinUnaided.EngineWire.Handle G × MoulinUnaided.EngineWire.In G => y.1 = handle y.2) (moved (Γ := Φ) ρ limits s K x z) := by
  let ok : (K.Z ⊕ MoulinUnaided.EngineWire.Handle G × MoulinUnaided.EngineWire.In G) ⊕ Parts.Call Φ.tables → Prop := Sum.elim (Sum.elim (fun _ => True) fun y => y.1 = handle y.2) fun _ => True
  have st (k i j x) : Only (fun y => y.1 = handle y.2) (stream (Γ := Φ) k i j x) := by
    unfold stream; split
    exacts [trivial, ⟨rfl, fun _ => trivial⟩]
  have prims (x z) : Only (fun y => y.1 = handle y.2) (primitives (Γ := Φ) x z) := by
    cases x
    exacts [only_map _ (st ..), only_map _ (st ..), only_map _ (st ..), only_map _ (only_mapM (fun _ => only_map _ (st ..)) _),
      fun _ => trivial, trivial]
  have base (x z) : Only ok (toBase (Γ := Φ) (MoulinUnaided.EngineWire.below (Γ := Φ) ρ s K x z)) := by
    refine only_via (ok := Sum.elim (fun _ => True) fun y : MoulinUnaided.EngineWire.Handle G × MoulinUnaided.EngineWire.In G => y.1 = handle y.2) ?_ fun x h => ⟨h, fun _ => trivial⟩
    rcases x with x | x
    · exact only_map _ (only_via (only_true _) fun _ _ => ⟨trivial, fun _ => trivial⟩)
    · exact only_map _ (only_via (prims ..) fun _ h => ⟨h, fun _ => trivial⟩)
  refine only_map _ (only_serve (ok := ok) (only_serve (only_true _) (fun x z _ => ?_) _) (fun x t h => ?_) _)
  · rcases x with (x | x) | y
    · exact base ..
    · cases x with
      | toss x => exact only_map _ (only_via (only_true _) fun _ _ => ⟨trivial, fun _ => trivial⟩)
      | _ => exact base ..
    · exact ⟨trivial, fun _ => trivial⟩
  · rcases x with x | x
    exacts [⟨h, fun _ => trivial⟩, fun _ => trivial]
omit [Fintype F.W] [Nonempty F.W] in
theorem moved_eq (l : β → K.σ → Prog K.Z K.V Bool) : moved (Γ := Φ) ρ limits s ({ K with last := l } : After F β) = moved ρ limits s K := by
  have a : MoulinUnaided.EngineWire.below (Γ := Φ) ρ s ({ K with last := l } : After F β) = MoulinUnaided.EngineWire.below ρ s K := by
    funext x z
    rcases x with x | x
    · rw [MoulinUnaided.EngineWire.below, MoulinUnaided.EngineWire.below, around_last]
    · rfl
  have b : belowParts (Γ := Φ) ρ s ({ K with last := l } : After F β) = belowParts ρ s K := by
    funext x z
    rcases x with (x | x) | y
    · exact congrArg (toBase <| · (.inl x) z) a
    · cases x <;> rfl
    · rfl
  funext x z
  rw [moved, moved, b]
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws Only in
theorem only_constants {Q : Type} {R : Q → Type} {ok : Q → Prop} : Only ok (constants (G := G) : Prog Q R _) := by
  have (p : Moulin.Engine.M (Crs G)) : Only ok (Moulin.Engine.draws p : Prog Q R _) := by
    unfold Moulin.Engine.draws
    refine only_via (only_true _) fun x _ => ?_
    cases x <;> simp only [sample, Prog.pure_eq, Only, implies_true]
  rw [constants]
  refine only_bind (this _) fun _ => ?_
  simp only [Prog.bind_eq, sample, Prog.pure_eq, Prog.bind, Only, implies_true]
end Unhash
open Unhash

attribute [local irreducible] constants in
theorem unhashes : Unhashes := fun G α F Φ _ _ Ψ Ξ A ρ K pk T known => by
  intro B
  let E := Env.random K.ν
  let run : Open K Φ ((α × Prop) × K.σ) := constants >>= fun s => (K.init.via fun y => .ask (.inl y) .ret) >>= fun y =>
    (fun r => (r.1, r.2.2)) <$> (B (y.1, s)).serve (moved ρ limits s K) (OnParts.opened s, y.2)
  have d₁ : OnParts.openGame ρ (flagged K) B = run >>= closing K := by
    rw [OnParts.openGame_eq]
    simp only [run, LawfulMonad.bind_assoc, bind_map_left, closing, flagged, via_map, Functor.map_map, Bool.or_eq_true, decide_eq_true_eq, moved_eq]
    refine congrArg _ (funext fun s => congrArg _ (funext fun y => congrArg _ (funext fun r => ?_)))
    have e (p : Open K Φ Bool) : (· = true) <$> ((· || decide r.1.2) <$> p) = (· = true ∨ r.1.2) <$> p := by
      simp only [Functor.map_map, Bool.or_eq_true, decide_eq_true_eq]
    exact e _
  have d₂ : OnParts.openGame ρ K (fun x => Prod.fst <$> B x) =
      run >>= fun r => (· = true) <$> (K.last r.1.1 r.2).via fun z => .ask (.inl z) .ret := by
    rw [OnParts.openGame_eq]
    simp only [run, LawfulMonad.bind_assoc, bind_map_left, serve_map]
  have only : Only (Sum.elim (fun _ => True) fun y : MoulinUnaided.EngineWire.Handle G × MoulinUnaided.EngineWire.In G => y.1 = handle y.2) (run >>= closing K) := by
    have inl {β : Type} (p : Prog K.Z K.V β) : Only (Sum.elim (fun _ => True) fun y : MoulinUnaided.EngineWire.Handle G × MoulinUnaided.EngineWire.In G => y.1 = handle y.2)
        (p.via fun y => (.ask (.inl y) .ret : Open K Φ _)) := only_via (only_true _) fun _ _ => ⟨trivial, fun _ => trivial⟩
    refine only_bind (only_bind ?_ fun s => only_bind (inl _) fun y => only_map _ (only_serve (only_true _) (fun x z _ => moved_only ρ K s x z) _))
      fun r => only_map _ (inl _)
    exact only_constants
  refine le_of_le_of_eq ?_ (congrArg₂ (· + ·) (congrArg (fun D : Open K Φ Prop => E.Pr (aside (fun _ => Common.unif _) D)) d₁)
    (congrArg (fun D : Open K Φ Prop => collision E (fun y => pure (Φ.hash y)) (toHash K D)) d₂)).symm
  rw [collision, Env.pr_eq_mean, Env.pr_eq_mean, Env.pr_eq_mean]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  rw [← mean_add]
  refine mean_mono _ fun e _ => le_trans ?_ ((through_le E (cut (Φ := Φ)) (run >>= closing K) e).trans
    ((mean_ind_or_le _ _ _).trans (add_le_add ?_ ?_)))
  · rw [aside, aside, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, openGame]
    simp only [run, LawfulMonad.bind_assoc, via_bind, bind_map_left]
    rw [mean_lawWith_seq, mean_lawWith_seq, lawWith_via, lawWith_constants, lawWith_constants, mean_map, mean_map]
    refine mean_mono _ fun s _ => ?_
    rw [mean_lawWith_seq, mean_lawWith_seq, via_via]
    erw [rand_left, rand_left]
    rw [mean_map, mean_map]
    refine mean_mono _ fun y _ => ?_
    simp only [B, tracked, serve_seq, serve_sample, via_bind, via_map, via_sample, bind_map_left, LawfulMonad.bind_assoc]
    rw [mean_lawWith_sample_seq, mean_lawWith_sample_seq]
    refine mean_mono _ fun W _ => (play_le ρ K s Ξ A E _ y.1 W y.2).trans_eq ?_
    refine congrArg (fun p => mean (lawWith _ p _) _) ?_
    symm
    rw [via_serve]
    refine congrArg₂ _ ?_ (funext fun r => ?_)
    · rw [via_map]; rfl
    · rw [closing, via_map, via_via]; rfl
  · rw [aside, mean_lawWith_map]
  · have inv := only_table E only (fun _ => none) e fun _ h => absurd rfl h
    refine le_trans (mean_mono _ fun r hr => ind_mono (p' := ∃ x x', r.1.2 x ≠ none ∧ r.1.2 x' ≠ none ∧ x.2 ≠ x'.2 ∧ Φ.hashed x.2 = Φ.hashed x'.2) ?_) ?_
    · rintro ⟨x, x', hx, hx', ne, c⟩
      exact ⟨x, x', hx, hx', fun e => ne (Prod.ext (by rw [inv r hr x hx, inv r hr x' hx', e]) e), congrArg Prod.snd c⟩
    simp only [toHash, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_seq, closing, serve_map, bind_map_left, mean_lawWith_seq,
      mean_lawWith_map, mean_lawWith_pure]
    refine mean_mono _ fun u _ => mean_mono _ fun r _ => ind_mono ?_
    rintro ⟨x, x', hx, hx', ne, c⟩
    obtain ⟨y, y', m, m', ne', c'⟩ := clash Φ ne c
    rw [dif_pos ⟨(y, y'), ⟨_, hx, m⟩, ⟨_, hx', m'⟩, ne', c'⟩]
    generalize_proofs ex
    exact ex.choose_spec.2.2

end Glaze.Game.OnKeys
