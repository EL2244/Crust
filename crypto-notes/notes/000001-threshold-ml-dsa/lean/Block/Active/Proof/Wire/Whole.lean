import Block.Active.Statement.EngineWhole
import Block.Active.Proof.Wire.Outer
import Block.Active.Proof.Wire.Parts
/-! # Real pads over tables that are kept part by part -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)

section
variable {X Q Q' σ T : Type} {RX : X → Type} {R : Q → Type} {R' : Q' → Type} (h : (c : X) → T → PMF (RX c × T))
theorem closed_serve (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog X RX β) (t : T) (k : σ) :
    (p.serve (fun c t => sample (h c t)) t).serve g k = (·, k) <$> p.serve (fun c t => sample (h c t)) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw μ f ih => exact congrArg (Prog.draw μ) (funext fun b => ih b t)
  | ask x f ih => exact congrArg (Prog.draw _) (funext fun r => ih r.1 r.2)
theorem closed_via (g : (x : Q) → Prog Q' R' (R x)) (p : Prog X RX β) (t : T) :
    (p.serve (fun c t => sample (h c t)) t).via g = p.serve (fun c t => sample (h c t)) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw μ f ih => exact congrArg (Prog.draw μ) (funext fun b => ih b t)
  | ask x f ih => exact congrArg (Prog.draw _) (funext fun r => ih r.1 r.2)
end
section
variable {Q T : Type} {R : Q → Type} (h : (c : Parts.Call Γ.tables) → T → PMF (c.Ans × T))
theorem keeping_base (p : Prog Q R β) (t : T) : (toBase (Γ := Γ) p).serve (keeping h) t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem keeping_tables (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) β) (t : T) :
    (toTables (R := R) p).serve (keeping h) t = p.serve (fun c t => sample (h c t)) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b t)
  | ask x k ih => exact congrArg (Prog.draw _) (funext fun r => ih r.1 r.2)
theorem keeping_constants (t : T) : (constants (G := G) : WithTables Γ R _).serve (keeping h) t = (·, t) <$> constants := by
  have (p : M (Crs G)) : (draws p : WithTables Γ R _) = toBase (draws p) := by
    induction p with
    | ret a => rfl
    | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
    | ask x k ih => cases x; exacts [ih _, congrArg (Prog.draw _) (funext ih), congrArg (Prog.draw _) (funext ih)]
  rw [← keeping_base, constants, constants, this, toBase, toBase, via_bind]; rfl
end
theorem streams_atop (p : Streams Γ β) (k : K.σ) :
    (p.via fun y => (.ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1 : Lines F Γ _)).serve (atop K) k =
      (·, k) <$> widen K (p.via fun y => .ask (.inr y) .ret) := by
  induction p with
  | ret a => rfl
  | draw μ f ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x f ih => exact congrArg (Prog.ask _) (funext fun r => ih r.1)
theorem widen_inl (p : Prog K.Z K.V β) : widen (Γ := Γ) K (p.via fun y => .ask (.inl y) .ret) = p.via fun y => .ask (.inl y) .ret := by
  rw [widen, via_via]; rfl
theorem ground_one (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) (h : Held Γ) (k : K.σ) : (ground ρ s x h).serve (atop K) k =
    (fun r => ((r.1.1, r.1.2.1.1, r.1.2.2, r.2), r.1.2.1.2)) <$>
      widen K ((belowParts ρ s K x ((h.1, k), h.2.1)).serve (keeping Parts.byParts) h.2.2) := by
  have prim (x : Prim Γ) : (((fun r => (r.1, h.1, r.2, h.2.2)) <$> (primitives x h.2.1).via fun y =>
      (.ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1 : Lines F Γ _)) : Lines F Γ (x.Ans × Held Γ)).serve (atop K) k =
      (fun r => ((r.1.1, r.1.2.1.1, r.1.2.2, r.2), r.1.2.1.2)) <$>
        widen K ((toBase (Γ := Γ) (below ρ s K (.inr x) ((h.1, k), h.2.1))).serve (keeping Parts.byParts) h.2.2) := by
    rw [serve_map, streams_atop, keeping_base, below]
    simp only [widen, via_map, Functor.map_map]
  rcases x with (x | x) | y
  · show (_ <$> _ : Lines F Γ _).serve _ _ = _ <$> widen K ((toBase (Γ := Γ) (below ρ s K (.inl x) ((h.1, k), h.2.1))).serve _ _)
    rw [serve_map, keeping_base, below, serve_via, widen, via_map, via_map, ← widen, widen_inl, via_serve]
    simp only [Functor.map_map]
    exact congrArg (_ <$> Prog.serve · _ _) (funext fun x => funext fun k => serve_call ..)
  · cases x with
    | toss x =>
      show (_ <$> _ : Lines F Γ _).serve _ _ = _ <$> widen K ((_ <$> toTables (Tosses.steps _ _ true x h.2.1.2)).serve _ _)
      rw [serve_map, closed_serve, serve_map, keeping_tables, widen, via_map, closed_via]
      simp only [Functor.map_map]
    | _ => exact prim _
  · rfl
theorem ground_serve (q : Prog _ (Asked F Γ) β) (h : Held Γ) (k : K.σ) : (q.serve (ground ρ s) h).serve (atop K) k =
    (fun r => ((r.1.1, r.1.2.1.1, r.1.2.2, r.2), r.1.2.1.2)) <$>
      widen K ((q.serve (belowParts ρ s K) ((h.1, k), h.2.1)).serve (keeping Parts.byParts) h.2.2) := by
  induction q using Prog.induction_do generalizing h k with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih, widen, via_bind, via_sample]
  | hc x f ih =>
    simp only [serve_seq, serve_call, ground_one, bind_map_left, ih]
    simp only [widen, via_bind, _root_.map_bind]
/-- One move by parts over the later game, with the streams of tags and ciphertexts open. -/
def moved (x : Move F Γ ⊕ Small Γ) (z : (Desk G × Held Γ) × K.σ) : Open K Γ (Asking F Γ x × (Desk G × Held Γ) × K.σ) :=
  (fun r => (r.1.1.1, (r.1.1.2, r.1.2.1.1, r.1.2.2, r.2), r.1.2.1.2)) <$>
    ((wiring L s.W x z.1.1).serve (belowParts ρ s K) ((z.1.2.1, z.2), z.1.2.2.1)).serve (keeping Parts.byParts) z.1.2.2.2
theorem moved_serve (p : Prog _ (Asking F Γ) β) (z : (Desk G × Held Γ) × K.σ) :
    ((p.serve (wiring L s.W) z.1.1).serve (belowParts ρ s K) ((z.1.2.1, z.2), z.1.2.2.1)).serve (keeping Parts.byParts) z.1.2.2.2 =
      (fun r => (((r.1, r.2.1.1), (r.2.1.2.1, r.2.2), r.2.1.2.2.1), r.2.1.2.2.2)) <$> p.serve (moved ρ L s K) z := by
  induction p using Prog.induction_do generalizing z with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, moved, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1.1.1 ((r.1.1.2, r.1.2.1.1, r.1.2.2, r.2), r.1.2.1.2))
def opened : (Desk G × Held Γ) := (Whole.init (Γ := Γ)).2
attribute [local irreducible] constants in
theorem openParts_eq (A : Asker F Γ α) : openParts ρ L K A = constants >>= fun s => (K.init.via fun y => .ask (.inl y) .ret) >>= fun y =>
    (A (y.1, s)).serve (moved ρ L s K) (opened, y.2) >>= fun r => (· = true) <$> (K.last r.1 r.2.2).via fun y => .ask (.inl y) .ret := by
  rw [openParts, parted, serve_seq]
  erw [keeping_constants, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun s => ?_)
  erw [serve_seq, keeping_base, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  erw [serve_seq, wiredParts, serve_map, serve_map, moved_serve ρ L s K (A (y.1, s)) (opened, y.2)]
  simp only [bind_map_left, _root_.map_bind, serve_map, keeping_base, Functor.map_map]
theorem calls_paddingParts {o : Move F Γ ⊕ Small Γ → Bool}
    (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t))) (y b) :
    (paddingParts Φ y b).Calls (Sum.elim o fun _ => false) (1 * (o y).toNat) := by
  let o₁ : Move F Γ ⊕ Handle G × PadInput G → Bool := Sum.elim (fun x => o (.inl x)) fun _ => false
  have ps (x : Move F Γ) : (pass x).Calls o₁ (o (.inl x)).toNat := ⟨le_rfl, fun _ => trivial⟩
  rcases y with y | y
  swap; · exact ⟨(one_mul _).ge, fun _ => trivial⟩
  refine Prog.Calls.via (o := o₁) (fun z => by rcases z with z | z <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_
  cases y with
  | reply c r held sum tags =>
    simp only [padding]
    split
    · refine .ite (Prog.Calls.bind_le (a := 0) ?_ (fun z => (ho c r held _ sum tags ▸ ps (.reply c r (cells z) sum tags)).map) (by simp)) (ps _).map
      refine Prog.Calls.map (Prog.Calls.mono (calls_mapM (a := 0) (fun j => Prog.Calls.map ?_) _) (by simp))
      split_ifs
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · exact (ps _).map
  | _ => exact (ps _).map
theorem calls_drawingParts {o : Move F Γ ⊕ Small Γ → Bool}
    (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t))) {A : Asker F Γ α} {n}
    (hA : ∀ x, (A x).Calls o n) (x) : (drawingParts Φ A x).Calls o n := by
  have := Prog.Calls.serve (o := Sum.elim o fun _ => false) (o' := o) (h := keeps fun _ => unif Pad) (k := 1) (fun y T => ?_)
    (Prog.Calls.map (f := Prod.fst) (Prog.Calls.serve (calls_paddingParts Φ ho) (hA x) .init)) fun _ => none
  · exact Prog.Calls.map (by simpa using this)
  rcases y with y | y
  · exact Prog.Calls.map ⟨(one_mul _).ge, fun _ => trivial⟩
  · simp only [keeps]; split
    exacts [trivial, fun _ => trivial]
theorem Asks.drawing {A : Asker F Γ α} {n q} (h : Asks A n q) : Asks (drawingParts Φ A) n q :=
  ⟨calls_drawingParts Φ (fun _ _ _ _ _ _ => rfl) h.messages, calls_drawingParts Φ (fun _ _ _ _ _ _ => rfl) h.hashes, h.tosses⟩
attribute [local irreducible] constants in
theorem whole_pads (A : Asker F Γ α) : wholeChance Φ ρ L K A - prfMany (.random K.ν) Φ.F (wholeGame Φ ρ L K A) ≤
    chanceParts ρ L K (drawingParts Φ A) - prfMany (.random K.ν) Γ.F (toPrf K (openParts ρ L K (drawingParts Φ A))) := by
  rw [wholeChance, chanceParts, prfMany, prfMany, sub_sub_cancel, sub_sub_cancel, Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun e _ => ?_)
  let hs : (x : K.Z ⊕ Handle G × In G) → Prog (K.Z ⊕ Handle G × Input G Piece Piece) (Two K.V fun _ => Γ.Tag × Dealt) (Two K.V (fun _ => Γ.Tag × Dealt) x) :=
    fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1, Γ.hashed y.2)) .ret
  have wd {β : Type} (p : Open K Γ β) : widen K p = (p.via hs).via (lift _ Pad) := by
    rw [via_via]; exact congrArg p.via (funext fun | .inl _ => rfl | .inr _ => rfl)
  have inl {β : Type} (p : Prog K.Z K.V β) : (p.via fun y => .ask (.inl y) .ret : Wide K Γ β) =
      ((p.via fun y => .ask (.inl y) .ret : Open K Γ β).via hs).via (lift _ Pad) := by rw [via_via, via_via]; rfl
  have none₂ : Halves (H := Handle G) (X := Input G Piece Piece) (X' := PadInput G) (Y := Γ.Tag × Dealt) (Y' := Pad) (fun _ => none)
    (fun _ => none) fun _ => none := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [aside, aside, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, wholeGame, toPrf, openParts_eq, via_bind,
    mean_lawWith_seq, mean_lawWith_seq, lawWith_via, lawWith_constants, lawWith_constants, mean_map, mean_map]
  refine mean_mono _ fun s _ => ?_
  erw [via_bind, mean_lawWith_seq, mean_lawWith_seq, inl]
  refine ((lift_le (.random K.ν) none₂ _ e) _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by simp; rfl)
  rintro ⟨⟨i, k⟩, T, e⟩ ⟨_, T₁, _⟩ ⟨rfl, h, rfl⟩
  let net (x : Move F Γ ⊕ Small Γ) (z : (Desk G × Held Γ) × K.σ) := (moved ρ L s K x z).via hs
  have := wide_le (.random K.ν) net (Prod.fst <$> (A (i, s)).serve (paddingParts Φ) .init)
    (fun r => (((· = true) <$> (K.last r.1 r.2.2).via fun y => .ask (.inl y) .ret : Open K Γ Prop)).via hs) (opened, k) h e
  have ar : (fun x (u : (Desk G × Held Γ) × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (carried ρ L s x u.1).serve (atop K) u.2) = wide net :=
    funext fun
    | .inl x => funext fun z => by
      rw [carried, serve_map, ground_serve, wd, wide]; simp only [net, moved, via_map, Functor.map_map]
    | .inr _ => rfl
  refine le_of_eq_of_le ?_ (this.trans_eq ?_)
  · refine congrArg (fun p => mean (lawWith _ p _) _) ?_
    have e1 := serve_serve_pair (fun x w => lines Φ ρ L s x w) (atop K) (A (i, s)) .init k
    have e2 := serve_serve_pair (paddingParts Φ) (carried ρ L s) (A (i, s)) .init opened
    have e3 := serve_serve_pair (carried ρ L s) (atop K) ((A (i, s)).serve (paddingParts Φ) .init) opened k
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
theorem wholeRealizes (h : RealizesByParts) : WholeRealizes := fun G α K D ρ Γ Φ L A n q hG hρ hK hA hD => by
  have a := whole_pads Φ ρ L (K.after ρ.lay) A
  obtain ⟨b, c⟩ := h G α K D ρ Γ L _ n q hG hρ hK (hA.drawing Φ) hD
  simp only [costParts, wholeCost] at b c ⊢
  constructor <;> linarith
end MoulinBlock.EngineWire
