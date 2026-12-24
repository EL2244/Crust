import MoulinUnaided.Carries.Statement.EngineWhole
import MoulinUnaided.Proof.EngineWire.Whole
/-! # Real pads over tables that are kept part by part -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)

theorem ground_oneC (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) (h : Held Γ) (k : K.σ) : (groundC ρ s x h).serve (atop K) k =
    (fun r => ((r.1.1, r.1.2.1.1, r.1.2.2, r.2), r.1.2.1.2)) <$>
      widen K ((belowPartsC ρ s K x ((h.1, k), h.2.1)).serve (keeping Parts.byParts) h.2.2) := by
  have prim (x : Prim Γ) : (((fun r => (r.1, h.1, r.2, h.2.2)) <$> (primitives x h.2.1).via fun y =>
      (.ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1 : Lines F Γ _)) : Lines F Γ (x.Ans × Held Γ)).serve (atop K) k =
      (fun r => ((r.1.1, r.1.2.1.1, r.1.2.2, r.2), r.1.2.1.2)) <$>
        widen K ((toBase (Γ := Γ) (belowC ρ s K (.inr x) ((h.1, k), h.2.1))).serve (keeping Parts.byParts) h.2.2) := by
    rw [serve_map, streams_atop, keeping_base, belowC]
    simp only [widen, via_map, Functor.map_map]
  rcases x with (x | x) | y
  · show (_ <$> _ : Lines F Γ _).serve _ _ = _ <$> widen K ((toBase (Γ := Γ) (belowC ρ s K (.inl x) ((h.1, k), h.2.1))).serve _ _)
    rw [serve_map, keeping_base, belowC, serve_via, widen, via_map, via_map, ← widen, widen_inl, via_serve]
    simp only [Functor.map_map]
    exact congrArg (_ <$> Prog.serve · _ _) (funext fun x => funext fun k => serve_call ..)
  · cases x with
    | toss x =>
      show (_ <$> _ : Lines F Γ _).serve _ _ = _ <$> widen K ((_ <$> toTables (Tosses.steps _ _ true x h.2.1.2)).serve _ _)
      rw [serve_map, closed_serve, serve_map, keeping_tables, widen, via_map, closed_via]
      simp only [Functor.map_map]
    | _ => exact prim _
  · rfl
theorem ground_serveC (q : Prog _ (Asked F Γ) β) (h : Held Γ) (k : K.σ) : (q.serve (groundC ρ s) h).serve (atop K) k =
    (fun r => ((r.1.1, r.1.2.1.1, r.1.2.2, r.2), r.1.2.1.2)) <$>
      widen K ((q.serve (belowPartsC ρ s K) ((h.1, k), h.2.1)).serve (keeping Parts.byParts) h.2.2) := by
  induction q using Prog.induction_do generalizing h k with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih, widen, via_bind, via_sample]
  | hc x f ih =>
    simp only [serve_seq, serve_call, ground_oneC, bind_map_left, ih]
    simp only [widen, via_bind, _root_.map_bind]
/-- One move by parts over the later game, with the streams of tags and ciphertexts open. -/
def movedC (x : Move F Γ ⊕ Small Γ) (z : (Desk G × Held Γ) × K.σ) : Open K Γ (Asking F Γ x × (Desk G × Held Γ) × K.σ) :=
  (fun r => (r.1.1.1, (r.1.1.2, r.1.2.1.1, r.1.2.2, r.2), r.1.2.1.2)) <$>
    ((wiring L s.W x z.1.1).serve (belowPartsC ρ s K) ((z.1.2.1, z.2), z.1.2.2.1)).serve (keeping Parts.byParts) z.1.2.2.2
theorem moved_serveC (p : Prog _ (Asking F Γ) β) (z : (Desk G × Held Γ) × K.σ) :
    ((p.serve (wiring L s.W) z.1.1).serve (belowPartsC ρ s K) ((z.1.2.1, z.2), z.1.2.2.1)).serve (keeping Parts.byParts) z.1.2.2.2 =
      (fun r => (((r.1, r.2.1.1), (r.2.1.2.1, r.2.2), r.2.1.2.2.1), r.2.1.2.2.2)) <$> p.serve (movedC ρ L s K) z := by
  induction p using Prog.induction_do generalizing z with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, movedC, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1.1.1 ((r.1.1.2, r.1.2.1.1, r.1.2.2, r.2), r.1.2.1.2))
attribute [local irreducible] constants in
theorem openParts_eqC (A : Asker F Γ α) : openPartsC ρ L K A = constants >>= fun s => (K.init.via fun y => .ask (.inl y) .ret) >>= fun y =>
    (A (y.1, s)).serve (movedC ρ L s K) (opened, y.2) >>= fun r => (· = true) <$> (K.last r.1 r.2.2).via fun y => .ask (.inl y) .ret := by
  rw [openPartsC, parted, serve_seq]
  erw [keeping_constants, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun s => ?_)
  erw [serve_seq, keeping_base, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  erw [serve_seq, wiredParts, serve_map, serve_map, moved_serveC ρ L s K (A (y.1, s)) (opened, y.2)]
  simp only [bind_map_left, _root_.map_bind, serve_map, keeping_base, Functor.map_map]
attribute [local irreducible] constants in
theorem whole_padsC (A : Asker F Γ α) : wholeChanceC Φ ρ L K A - prfMany (.random K.ν) Φ.F (wholeGameC Φ ρ L K A) ≤
    chancePartsC ρ L K (drawingParts Φ A) - prfMany (.random K.ν) Γ.F (toPrf K (openPartsC ρ L K (drawingParts Φ A))) := by
  rw [wholeChanceC, chancePartsC, prfMany, prfMany, sub_sub_cancel, sub_sub_cancel, Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun e _ => ?_)
  let hs : (x : K.Z ⊕ Handle G × In G) → Prog (K.Z ⊕ Handle G × Input G Piece Piece) (Two K.V fun _ => Γ.Tag × Dealt) (Two K.V (fun _ => Γ.Tag × Dealt) x) :=
    fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1, Γ.hashed y.2)) .ret
  have wd {β : Type} (p : Open K Γ β) : widen K p = (p.via hs).via (lift _ Pad) := by
    rw [via_via]; exact congrArg p.via (funext fun | .inl _ => rfl | .inr _ => rfl)
  have inl {β : Type} (p : Prog K.Z K.V β) : (p.via fun y => .ask (.inl y) .ret : Wide K Γ β) =
      ((p.via fun y => .ask (.inl y) .ret : Open K Γ β).via hs).via (lift _ Pad) := by rw [via_via, via_via]; rfl
  have none₂ : Halves (H := Handle G) (X := Input G Piece Piece) (X' := PadInput G) (Y := Γ.Tag × Dealt) (Y' := Pad) (fun _ => none)
    (fun _ => none) fun _ => none := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [aside, aside, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, wholeGameC, toPrf, openParts_eqC, via_bind,
    mean_lawWith_seq, mean_lawWith_seq, lawWith_via, lawWith_constants, lawWith_constants, mean_map, mean_map]
  refine mean_mono _ fun s _ => ?_
  erw [via_bind, mean_lawWith_seq, mean_lawWith_seq, inl]
  refine ((lift_le (.random K.ν) none₂ _ e) _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by simp; rfl)
  rintro ⟨⟨i, k⟩, T, e⟩ ⟨_, T₁, _⟩ ⟨rfl, h, rfl⟩
  let net (x : Move F Γ ⊕ Small Γ) (z : (Desk G × Held Γ) × K.σ) := (movedC ρ L s K x z).via hs
  have := wide_le (.random K.ν) net (Prod.fst <$> (A (i, s)).serve (paddingParts Φ) .init)
    (fun r => (((· = true) <$> (K.last r.1 r.2.2).via fun y => .ask (.inl y) .ret : Open K Γ Prop)).via hs) (opened, k) h e
  have ar : (fun x (u : (Desk G × Held Γ) × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (carriedC ρ L s x u.1).serve (atop K) u.2) = wide net :=
    funext fun
    | .inl x => funext fun z => by
      rw [carriedC, serve_map, ground_serveC, wd, wide]; simp only [net, movedC, via_map, Functor.map_map]
    | .inr _ => rfl
  refine le_of_eq_of_le ?_ (this.trans_eq ?_)
  · refine congrArg (fun p => mean (lawWith _ p _) _) ?_
    have e1 := serve_serve_pair (fun x w => linesC Φ ρ L s x w) (atop K) (A (i, s)) .init k
    have e2 := serve_serve_pair (paddingParts Φ) (carriedC ρ L s) (A (i, s)) .init opened
    have e3 := serve_serve_pair (carriedC ρ L s) (atop K) ((A (i, s)).serve (paddingParts Φ) .init) opened k
    rw [ar, e2, serve_map] at e3
    erw [e1] at e3
    rw [serve_map, bind_map_left]
    have := congrArg (· >>= fun r : ((α × Book Γ) × Desk G × Held Γ) × K.σ =>
      ((· = true) <$> (K.last r.1.1.1 r.2).via fun y => .ask (.inl y) .ret : Wide K Γ Prop)) e3
    simp only [bind_map_left] at this
    simp only [via_map, ← inl]
    exact this
  · refine congrArg (fun p => mean (lawWith _ p _) _) ?_
    symm
    simp only [via_map, via_serve, net]
    rfl
theorem wholeRealizesC (h : RealizesByPartsC) : WholeRealizesC := fun G α K D ρ Γ Φ L A n q hG hρ hK hA hD => by
  have a := whole_padsC Φ ρ L (K.after ρ.lay) A
  obtain ⟨b, c⟩ := h G α K D ρ Γ L _ n q hG hρ hK (hA.drawing Φ) hD
  simp only [costPartsC, wholeCostC] at b c ⊢
  constructor <;> linarith
end MoulinUnaided.EngineWire
