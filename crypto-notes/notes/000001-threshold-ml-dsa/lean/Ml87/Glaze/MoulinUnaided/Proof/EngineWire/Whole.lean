import Ml87.Glaze.MoulinUnaided.Statement.EngineWhole
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Outer
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Parts
-- A copy of `MoulinUnaided.Proof.EngineWire.Whole`, cut to what is used here, with no constant changed.
/-! # Real pads over tables that are kept part by part -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Function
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
end MoulinUnaided.EngineWire
