import MoulinUnaided.Proof.EngineWire.JoinCalls
/-! # The real game as one host -/
noncomputable section
namespace MoulinUnaided.JoinedReal
open Common Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Face Rules After)
open EngineWire (Limits)
variable {G : Engine.Setup} {F : Face G} {Γ : EngineWire.Suite G} {α β : Type} (L : Limits) (ρ : Rules G) (s : Crs G) (K : After F α)

abbrev Keys (Γ : EngineWire.Suite G) := EngineWire.Handle G → Option Γ.K
/-- The streams under keys, beside the oracles of the later game. -/
def streams : (c : K.Z ⊕ EngineWire.Handle G × EngineWire.Input G (Engine.Digest G) (EngineWire.Name G)) → Keys Γ →
    Prog K.Z K.V (Two K.V (fun _ => Γ.Tag × Engine.Dealt) c × Keys Γ)
  | .inl y, T => (·, T) <$> call y
  | .inr y, T => keyed y T
theorem toPrf_serve (D : EngineWire.Open K Γ Prop) (T : Keys Γ) :
    (EngineWire.toPrf K D).serve (underKeys Γ.F) T = D.serve (streams K) T := by
  rw [EngineWire.toPrf, serve_via]
  congr 1; funext c T
  rcases c with y | y <;> exact serve_call ..
theorem streams_inl (p : Prog K.Z K.V β) (T : Keys Γ) : (p.via fun y => .ask (.inl y) .ret).serve (streams K) T = (·, T) <$> p := by
  rw [serve_via]
  exact (serve_still (fun y => call y) p T).trans (by congr 1; induction p with
    | ret => rfl | draw _ _ ih => exact congrArg _ (funext ih) | ask _ _ ih => exact congrArg _ (funext ih))
theorem keyed_serve {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Prog K.Z K.V (R x × σ)) (p : EngineWire.Streams Γ β) (T : Keys Γ) (k : σ) :
    (p.serve keyed T).serve h k = (·, k) <$> p.serve keyed T := by
  induction p using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, keyed, Suite.lookup, bind_map_left, _root_.map_bind]
    cases T x.1 <;> simp only [serve_map, serve_sample, serve_pure, bind_map_left, pure_bind, ih]
theorem code_serve (p : EngineWire.Code F Γ β) (z : Ground Γ) (k : K.σ) :
    (p.serve (EngineWire.below ρ s K) ((z.1, k), z.2.1)).serve (streams K) z.2.2 =
      (fun r => ((r.1.1, (r.1.2.1, r.2), r.1.2.2.1), r.1.2.2.2)) <$> (p.serve (beneath ρ s) z).serve K.around k := by
  induction p using Prog.induction_do generalizing z k with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, serve_map, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    simp only [serve_seq, serve_call, _root_.map_bind]
    rcases x with x | x
    · simp only [EngineWire.below, beneath, serve_map, streams_inl, bind_map_left]
      exact congrArg _ (funext fun r => ih r.1.1 (r.1.2, z.2) r.2)
    · simp only [EngineWire.below, beneath, serve_map, keyed_serve, bind_map_left, serve_via]
      exact congrArg₂ _ (congrArg (Prog.serve · _ _) (funext fun _ => funext fun _ => serve_call ..))
        (funext fun r => ih r.1.1 (z.1, r.1.2, r.2) k)
/-- One move of the real game. -/
def host (y : EngineWire.Move F Γ) (t : (EngineWire.Desk G × Ground Γ) × K.σ) :
    Prog K.Z K.V (y.Reply × (EngineWire.Desk G × Ground Γ) × K.σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (network L ρ s y t.1).serve K.around t.2
attribute [local irreducible] Engine.crs in
theorem chance_eq (A : EngineWire.Attacker F Γ α) : EngineWire.chance ρ L K A = (Env.random K.ν).Pr (EngineWire.constants >>= fun s =>
    K.init >>= fun y => (A (y.1, s)).serve (host L ρ s K) (fresh Γ, y.2) >>= fun r => (· = true) <$> K.last r.1 r.2.2) := by
  have dr (p : Engine.M (Crs G)) (T : Keys Γ) : (Engine.draws p : EngineWire.Open K Γ _).serve (streams K) T = (·, T) <$> Engine.draws p := by
    rw [← streams_inl, Engine.draws, Engine.draws, via_via]
    congr 2; funext x; cases x <;> rfl
  have dc (T : Keys Γ) : (EngineWire.constants : EngineWire.Open K Γ (Crs G)).serve (streams K) T = (·, T) <$> EngineWire.constants := by
    simp only [EngineWire.constants, serve_seq, dr, serve_sample, serve_pure, bind_map_left, _root_.map_bind, map_pure]
  rw [EngineWire.chance, toPrf_serve, EngineWire.openGame]
  congr 1
  simp only [serve_seq, serve_map, dc, streams_inl, bind_map_left, _root_.map_bind, Functor.map_map]
  refine congrArg _ (funext fun s => congrArg _ (funext fun y => ?_))
  refine (congrArg (· >>= _) (code_serve ρ s K _ (fresh Γ).2 y.2)).trans ?_
  rw [EngineWire.wired, serve_map, serve_serve_pair, serve_map, serve_map, serve_serve_pair]
  simp only [bind_map_left]
  rfl
theorem calls_network {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false)
    {y : EngineWire.Move F Γ} (hy : ∀ x, y ≠ .base x) (w) : Law.Calls e (network L ρ s y w) 0 := by
  have := (EngineWire.Join.calls_wire (b := fun _ => true) (t := false) L s.W y w.1).law
  rw [show EngineWire.Join.weight (fun _ => true) false y = 0 by cases y <;> first | rfl | exact absurd rfl (hy _)] at this
  refine Law.calls_map.2 (serve_calls (fun x z => ?_) this _)
  rcases x with x | x <;> refine Law.calls_map.2 ?_
  · cases x with
    | base x => exact Cnt.map _ (.ite (.map _ (.call (Bool.toNat_le _))) trivial)
    | look => trivial
    | start j t W =>
      refine Cnt.map _ (.ite ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) trivial)
      cases r
      exacts [cnt_settle hd _ _ _ _ _, trivial]
    | step c r held v y =>
      show Cnt e _ 0
      simp only [EngineWire.parties]
      split
      · split
        exacts [.map _ (cnt_settle hd _ _ _ _ _), trivial]
      · trivial
    | pass c v =>
      show Cnt e _ 0
      simp only [EngineWire.parties]
      split
      exacts [.ite (.map _ (cnt_real he ρ s _ _ _ _)) trivial, trivial]
  · refine Law.calls_mono (serve_calls (c := fun _ => false) (fun y T => Law.calls_map.2 ?_) (Prog.Calls.none _ 0).law _) (Nat.zero_le _)
    unfold Suite.lookup
    cases T y.1
    exacts [fun _ _ => trivial, trivial]
end MoulinUnaided.JoinedReal
