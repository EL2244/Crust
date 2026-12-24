import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.Real
import Ml87.Glaze.Joined.Proof.Engine.Rest
import Ml87.Glaze.Joined.Proof.Wire.Calls
-- A copy of `Glaze.Joined.Proof.Wire.Rest` at the constants of ML-DSA-87.
/-! # The games on real messages, as games of machines -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Faces
open Common Common.Channels Function Classical
open Moulin.Engine (Setup Face World Crs Top Mid After Trapdoor)
open Glaze.Game.Joined.OnEngine (paired serve_paired within strip aside_strip serve_inIdeal Twin drawer chance_eq)
open Glaze.Game.OnWire (limits desk)
attribute [local irreducible] Prog.Same Moulin.Engine.crs Engine.Shared.trapdoors
variable {G : Setup} {F : Face G} {Φ : Suite G} {α β : Type} (ρ : Moulin.Engine.Rules G) (K : After F α)

def hashing : (y : K.Z ⊕ Handle G × Input G (Moulin.Engine.Digest G) (Name G)) → Prog (K.Z ⊕ Handle G × Input G Moulin.Engine.Piece Moulin.Engine.Piece) (Two K.V fun _ => Φ.Tag × Moulin.Engine.Dealt)
    (Two K.V (fun _ => Φ.Tag × Moulin.Engine.Dealt) y)
  | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1, Φ.hashed y.2)) .ret
theorem lifted (p : Prog K.Z K.V β) (T) : ((p.via fun y => .ask (.inl y) .ret : Open K Φ β).via (hashing K)).serve (underKeys Φ.F) T = (·, T) <$> p := by
  rw [via_via, serve_via, show (fun (y : K.Z) T => (((Prog.ask (.inl y) .ret : Open K Φ _).via (hashing K)).serve (underKeys Φ.F) T)) = fun y T => (·, T) <$> call y from rfl, serve_still, via_self]
/-- The parties and the primitives under the keys of honest pairs. -/
def underPairs (s : Crs G) := paired (fun y z => (below ρ s K y z).via (hashing (Φ := Φ) K)) (underKeys Φ.F)
theorem wire_game (A : Attacker F Φ α) : (Prod.fst <$> (toPrf K (Glaze.Game.OnWire.openGame ρ K A)).serve (underKeys Φ.F) fun _ => none).Same
    (sample strings >>= fun s => K.init >>= fun y => (A (y.1, s)).serve (paired (wire limits s.W) (underPairs ρ K s))
      (desk s, ((⟨[], [], 0⟩, y.2), fun _ _ _ => default, .init _), fun _ => none) >>= fun z => (· = true) <$> K.last z.1 z.2.2.1.1.2) := by
  have c (T) : (((constants : Open K Φ (Crs G)).via (hashing K)).serve (underKeys Φ.F) T).Same ((·, T) <$> sample strings) := by
    unfold Prog.Same; intro σ h u
    rw [lawWith_serve, lawWith_via, lawWith_constants, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
  rw [show toPrf K (Glaze.Game.OnWire.openGame ρ K A) = (Glaze.Game.OnWire.openGame ρ K A).via (hashing K) from
    congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl), Glaze.Game.OnWire.openGame, via_bind, serve_seq, _root_.map_bind]
  refine ((c _).left _).trans ?_
  rw [bind_map_left]
  refine Prog.Same.right _ fun s => .of_eq ?_
  dsimp only
  rw [via_bind, serve_seq, lifted, bind_map_left, _root_.map_bind]
  refine bind_congr fun y => ?_
  rw [via_bind, serve_seq, _root_.map_bind, Glaze.Game.OnWire.wired, serve_map, via_map, serve_map, via_serve, serve_paired, underPairs, serve_paired]
  simp only [bind_map_left]
  refine bind_congr fun z => ?_
  simp only [via_map, serve_map, lifted, Functor.map_map]
theorem base_pairs (s : Crs G) {x : F.Q} (hx : F.outer x) (W w P k u T) : paired (wire limits W) (underPairs (Φ := Φ) ρ K s) (.base x) (w, ((P, k), u), T) =
    (fun z => (some z.1, w, ((P, z.2), u), T)) <$> K.answer x k := by
  simp only [paired, wire, serve_map, op]
  erw [serve_call]
  simp only [underPairs, paired, below, via_map, serve_map, lifted, Functor.map_map, parties, Moulin.Engine.answer, if_pos hx, ofCoins_map]
  erw [serve_call]; rfl
theorem compile_serve {O σ : Type} {RO : O → Type} (A : Attacker F Φ α) (x) (H : (y : Moulin.Engine.Move F) → σ → Prog O RO (y.Reply × σ)) (u : σ) :
    (Glaze.Game.OnWire.compile A x).serve H u = (fun z => (z.1, z.2.2.2)) <$> (A (x.1, (naming limits G).str x.2 ⟨.make 0⟩)).serve
      (paired (wire limits ((naming limits G).str x.2 ⟨.make 0⟩).W) (paired (compiling limits x.2) H))
      (desk ((naming limits G).str x.2 ⟨.make 0⟩), (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩), u) := by
  simp only [serve_paired, Glaze.Game.OnWire.compile, Glaze.Game.OnWire.wired, serve_map, Functor.map_map]
variable (ν : Engine.Shared.Naming G) (A : F.I × Crs ν.N → Prog (Moulin.Engine.Move F) Moulin.Engine.Move.Reply α)
/-- The network under the simulator. -/
def networked {F : Face G} (S : Crs ν.N) (π : Trapdoor ν.N) (y : Moulin.Engine.Move F) (w : World G) : Prog (Top F) (Top.Reply F) (y.Reply × World G) :=
  ofCoins (Engine.Shared.answer ρ (ν.str S) (Engine.Shared.hybrid ρ (ν.str S) (ν.keys π) ρ.nb) y w)
theorem base_net {O σ : Type} {RO : O → Type} {S π S'} (H : (y : Top F) → σ → Prog O RO (y.Reply F × σ)) {x : F.Q} (hx : F.outer x) (W w z u k) :
    paired (wire (Γ := Φ) limits W) (paired (compiling limits S') (paired (networked ρ ν S π) H)) (.base x) (w, z, u, k) = (fun y => (some y.1, w, z, u, y.2)) <$> H (.base x) k := by
  simp only [paired, wire, serve_map, op]
  erw [serve_call]
  simp only [paired, compiling, relay, move, serve_map, serve_call, Functor.map_map, networked, Engine.Shared.answer, Moulin.Engine.answer, if_pos hx, ofCoins_map]
  erw [serve_call]
theorem play_shared : Hop.play K.init K.answer K.last ((Engine.Shared.simulator ν ρ).run A) = K.init >>= fun y =>
    (ofCoins (do pure (← Moulin.Engine.crs, ← Engine.Shared.trapdoors ν) : Mid F (Crs ν.N × Trapdoor ν.N))).serve (within K) y.2 >>= fun p =>
    (A (y.1, p.1.1.withTrapdoor p.1.2)).serve (paired (networked ρ ν (p.1.1.withTrapdoor p.1.2) p.1.2) (within K)) (⟨[], [], [], []⟩, p.2) >>= fun z => K.last z.1 z.2.2 := by
  refine bind_congr fun y => ?_
  have e : (Engine.Shared.simulator ν ρ).run A y.1 = Prog.via strip (Moulin.Engine.inIdeal (F := F) (do
      let s ← Moulin.Engine.crs; let π ← Engine.Shared.trapdoors ν; pure ((y.1, s.withTrapdoor π), (s.withTrapdoor π, π), (⟨[], [], [], []⟩ : World G))) >>= fun u =>
      (A u.1).serve (fun x (t : (Crs ν.N × Trapdoor ν.N) × World G) => Moulin.Engine.inIdeal ((fun r => (r.1, t.1, r.2)) <$>
        Engine.Shared.answer ρ (ν.str t.1.1) (Engine.Shared.hybrid ρ (ν.str t.1.1) (ν.keys t.1.2) ρ.nb) x t.2)) u.2 >>= fun r => pure r.1) := aside_strip _ _
  rw [e]
  simp only [via_bind, via_pure, serve_seq, serve_pure, serve_inIdeal, MoulinUnaided.Joined.ofCoins_bind', Glaze.Game.Joined.OnEngine.ofCoins_pure, LawfulMonad.bind_assoc, pure_bind]
  refine congrArg _ (funext fun s => congrArg _ (funext fun π => ?_))
  rw [via_serve, serve_serve_pair, bind_map_left, ← serve_abs (fun u : World G × K.σ => (((s.1.withTrapdoor π.1, π.1), u.1), u.2))
    (h := paired (networked ρ ν (s.1.withTrapdoor π.1) π.1) (within K))
    (fun _ _ => by simp only [paired, networked, serve_inIdeal, ofCoins_map, serve_map, Functor.map_map]) _ (⟨[], [], [], []⟩, π.2), bind_map_left]
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt Moulin.Engine.below in
theorem twin_names {F' : Face G} : Twin (F := F) (F' := F') (α := Crs ν.N × Trapdoor ν.N) (do pure (← Moulin.Engine.crs, ← Engine.Shared.trapdoors ν)) (do pure (← Moulin.Engine.crs, ← Engine.Shared.trapdoors ν)) := by
  have g : Twin (F := F) (F' := F') (Moulin.Engine.family fun _ : Fin 6 => Moulin.Engine.elt 16 (Coin.call (Top.draw true (.around 3.2 0))))
      (Moulin.Engine.family fun _ : Fin 6 => Moulin.Engine.elt 16 (Coin.call (Top.draw true (.around 3.2 0)))) := .family fun _ => .elt (.draw fun _ => .ret _)
  refine .bind ?_ fun _ => .bind ?_ fun _ => .ret _
  · unfold Moulin.Engine.crs
    repeat' first | exact .ret _ | refine Twin.bind ?_ fun _ => ?_ | refine .family fun _ => ?_ | exact .elt (.under _)
  · unfold Engine.Shared.trapdoors
    exact .family fun _ => .family fun _ => g.bind fun _ => g.bind fun _ => .ret _
def names : PMF ((Crs ν.N × Trapdoor ν.N) × Unit) :=
  lawWith drawer (ofCoins (do pure (← Moulin.Engine.crs, ← Engine.Shared.trapdoors ν) : Mid (Glaze.Game.Joined.OnEngine.bare G) _)) ()
theorem shared_chance : K.ideal.chance ((Engine.Shared.simulator ν ρ).run A) = (lazy K.ν (K.init >>= fun y => sample ((names ν).map fun p => (p.1.1.withTrapdoor p.1.2, p.1.2)) >>= fun p =>
    (A (y.1, p.1)).serve (paired (networked ρ ν p.1 p.2) (within K)) (⟨[], [], [], []⟩, y.2) >>= fun z => K.last z.1 z.2.2) (fun _ => none) true).toReal := by
  rw [Moulin.Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ _).2.1, play_shared]
  refine congrArg (fun μ : PMF Bool => (μ true).toReal) ((Prog.Same.right _ fun y => ?_).lazy_eq K.ν fun _ => none)
  refine ((Twin.same (k := within K) (h := drawer) (fun _ _ _ => .refl _) (fun _ _ _ => rfl) (twin_names ν) y.2).left _).trans ?_
  rw [bind_map_left]
  refine .symm ((Prog.Same.sample_map _ _ _).trans ?_)
  unfold names; exact .refl _
end MoulinUnaided.EngineWire.Faces

namespace Glaze.Game.Joined.OnEngine.Wire
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical
open Moulin.Engine (Face World Crs Top Trapdoor inTop)
open MoulinUnaided.Engine (Consistent honestPart)
open MoulinUnaided.EngineWire (Suite Parties compiling wire)
open MoulinUnaided.EngineWire.Faces
open Glaze.Game.OnWire (limits desk)
attribute [local irreducible] Prog.Same layout Moulin.Engine.crs MoulinUnaided.Engine.Shared.trapdoors
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {τ : Testing} {r : ℕ} {s : Crs (setup Γ C)} {n : Numbers} {X Y : Type}
  (B : Adversary (scheme₂ Γ τ (deferred (wired Φ r))) (Forgery (types Γ)))

section
variable {F₀ F : Face (setup Γ C)} {O σ : Type} {RO : O → Type} (v₀ : F₀.W) (v : F.W) (t : F.T → F₀.T) (x : Act Φ) (W) (w : MoulinUnaided.EngineWire.Desk (setup Γ C))
omit B in
theorem act_paired (H : (y : MoulinUnaided.EngineWire.Op F ⊕ MoulinUnaided.EngineWire.Prim Φ) → σ → Prog O RO (Two (MoulinUnaided.EngineWire.Op.Ans F) (MoulinUnaided.EngineWire.Prim.Ans Φ) y × σ)) (u : σ) :
    (x.on v).serve (paired (wire limits W) H) (w, u) = (fun y => (y.1.1, y.1.2, y.2)) <$> ((x.on v₀).serve (wire limits W) w).serve (fun y u => (toOp v t y).serve H u) u := by
  rw [serve_paired, ← act_via v₀ v t, serve_via]
omit B in
theorem act_net {S π S'} {b} (no : ∀ x, ¬ F₀.outer x) (ht : ∀ a u, (ofCoins (inTop F₀ (F₀.box none (.toss a u)))).via (toTop v t b) = ofCoins (inTop F (F.box none (.toss a u))))
    (hf : ∀ v₀ a u out, (ofCoins (inTop F₀ (F₀.box (some v₀) (.final a u out)))).via (toTop v t b) = (·.map t) <$> ofCoins (inTop F (F.box (some v) (.final a u out))))
    (H : (y : Top F) → σ → Prog O RO (y.Reply F × σ)) (z u) (k : σ) :
    (x.on v).serve (paired (wire limits W) (paired (compiling limits S') (paired (networked (rules r) (MoulinUnaided.EngineWire.naming limits _) S π) H))) (w, z, u, k) = (fun y => (y.1.1.1, y.1.1.2, y.1.2, y.2)) <$>
      (((x.on v₀).serve (wire limits W) w).serve (compiling limits S') z).serve (paired (networked (rules r) _ S π) fun y k => (toTop v t b y).serve H k) (u, k) := by
  rw [serve_paired, serve_paired, ← act_via v₀ v t, serve_via, funext₂ (compiling_op limits S'), ← via_serve, serve_via, Functor.map_map]
  refine congrArg (fun h => _ <$> Prog.serve h _ _) (funext₂ fun q u => ?_)
  rw [serve_paired, paired, ← serve_via]
  exact congrArg (fun p => _ <$> Prog.serve _ p _) (shared_move no ht hf q u.1)
end
theorem rest_answer (y : Move (scheme₂ Γ τ (late Γ))) (nf : ∀ c id u, y ≠ .ideal c (.inl (.finish id u))) (g) : (rest C τ n).answer y g = (model₂ Γ τ (late Γ) n.Qa n.Qs).answer y g := by
  rcases y with y | _ | _ | ⟨c, (_ | _ | _ | _ | _) | y⟩ <;> first | rfl | exact absurd rfl (nf _ _ _)
theorem coupled_game {H : (y : MoulinUnaided.EngineWire.Move (above τ n Φ).face Φ) → Y → Oracles Γ (y.Reply × Y)} {mk : X × Bool → Outer Γ τ → Y} {hand}
    (base : ∀ y x g, H (.base (.inl y)) (mk x g) = (fun z => (some z.1, mk (x.1, z.2.2) z.2.1)) <$> (above τ n Φ).answer y (g, x.2))
    (act : ∀ (g : Outer Γ τ) (q : Act Φ) x l, ((q.on ()).serve H (mk x (pools g l))).Same ((fun y => (y.1, mk y.2.1 (pools g y.2.2))) <$> sample (hand (.inl (.inl q)) (x, l))))
    (alarm : ∀ x l, hand (.inl (.inr none)) (x, l) = .pure ((), (x.1, true), l)) (seat : ∀ y u, hand (.inl (.inr (some y))) u = .pure ((), u))
    (call : ∀ y u, hand (.inr y) u = ((late Γ).net (· ∈ C) y u.2).map fun z => (z.1, u.1, z.2))
    {V : Forgery (types Γ) × Y → Oracles Γ Prop} (last : ∀ f x g, V (f, mk x g) = (· ∨ x.2) <$> verdict τ n.Qa n.Qs f g.log) (e : X × Bool) (x) :
    ((coupled B (x.1, s)).serve H (mk e ⟨⟨x.1.1, C.toList.map .corrupt⟩, x.2, fun _ => none, {}⟩) >>= V).Same
      (sample (onLate r s hand e).start >>= (onLate r s hand e).flagged τ C n.Qa n.Qs B (fun z => z.2.1.2) x) := by
  have outer (y : Move (scheme₂ Γ τ (late Γ))) (nf : ∀ c id u, y ≠ .ideal c (.inl (.finish id u))) (x g) :
      H (.base (.inl (.inl y))) (mk x g) = (fun z => (some z.1, mk x z.2)) <$> (model₂ Γ τ (late Γ) n.Qa n.Qs).answer y g := by
    rw [base, ← rest_answer y nf]; exact Functor.map_map ..
  refine .trans ?_ (Prog.Same.sample_pure ..).symm
  rw [coupled, serve_map, bind_map_left, Machine.flagged]
  refine Like.same ((relayed_inv (H := H) (mk := mk) (Inv := fun _ _ => True) rfl (fun y w g ne => .of_eq ?_) (fun y t w g _ bad => ?_) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    _ _ e _ _ _ trivial).bind fun a b ⟨e₁, w, g, e₂, lg, e₃⟩ => ?_)
  · rw [serve_map, serve_call, outer _ fun _ _ _ => ne _ _, Functor.map_map]; rfl
  · rw [serve_via]
    refine (serve_law_on (h := hand) (Inv := fun _ => True) (fun u : (X × Bool) × Pools Γ => mk u.1 (pools g u.2)) (fun q u nf _ => ?_) (fun _ _ _ _ _ => trivial) (couple_never y t)
      (u := (w, g.shared.1)) trivial).trans (mapped _ (fun y : (_ × _) × _ × _ => (y.1.1, y.1.2, y.2)) fun z => ((z.1, z.2.1), mk z.2.2.1 (pools g z.2.2.2)))
    rcases q with (q | _ | q) | q
    · exact act g q u.1 u.2
    · rw [alarm, serve_map, serve_call, base]
      exact sure ((), (u.1.1, true), u.2) fun y : Unit × (X × Bool) × Pools Γ => (y.1, mk y.2.1 (pools g y.2.2))
    · rw [seat]; exact sure ((), u) fun y : Unit × (X × Bool) × Pools Γ => (y.1, mk y.2.1 (pools g y.2.2))
    · simp only [serve_map, serve_call]
      rw [outer (.ideal none (.inl q)) (fun _ _ _ e => by cases e; cases nf), Functor.map_map, Functor.map_map, call]
      have := (late_call (Qa := n.Qa) (Qs := n.Qs) bad q u.2).map fun z => (z.1, mk u.1 z.2)
      rw [Functor.map_map, Functor.map_map] at this
      exact this.trans (mapped _ (fun y : _ × Pools Γ => (y.1, u.1, y.2)) fun y => (y.1, mk y.2.1 (pools g y.2.2)))
  · rw [show (a.1.1, a.2) = (b.1, mk w g) from Prod.ext e₁ e₂, last, lg, verdict_eq, e₃]; exact .refl _
theorem env_eq : (world₂ Γ).env = Env.random (rest C τ n).ν := congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
abbrev Above (C : Finset (Party Γ.ρ)) (τ : Testing) := (Outer Γ τ × Bool) × Moulin.Engine.Tossed (setup Γ C)
theorem init_same {β : Type} (f : (rest C τ n).I × Above C τ → Oracles Γ β) : (((above τ n Φ).after layout).init >>= f).Same
    (opening C >>= fun x => f (x.1, (⟨⟨x.1.1, C.toList.map .corrupt⟩, x.2, fun _ => none, {}⟩, false), [])) := by
  refine .trans (.of_eq (show _ = dealing >>= fun d => sample (PMF.pure fun _ => none) >>= fun z => f ((d.1, fun i => if i ∈ C then some (d.2 i, fun _ => none) else none),
    (⟨⟨d.1, C.toList.map .corrupt⟩, fun i => (d.2 i, fun _ => none), z, {}⟩, false), []) from ?_)) ?_
  · simp only [MoulinUnaided.Engine.Rest.after, bind_map_left, LawfulMonad.bind_assoc, pure_bind]; rfl
  · unfold opening; erw [bind_map_left]; exact Prog.Same.right _ fun d => Prog.Same.sample_pure ..
theorem last_eq (f) (u : Above C τ) : (· = true) <$> ((above τ n Φ).after layout).last f u = (· ∨ u.1.2) <$> verdict τ n.Qa n.Qs f u.1.1.log := by
  show (· = true) <$> (· || u.1.2) <$> (decide ·) <$> (model₂ Γ τ (late Γ) n.Qa n.Qs).unapproved 0 f u.1.1 = _
  rw [goal_eq, Functor.map_map, Functor.map_map]
  exact congrArg (· <$> _) (funext fun _ => by simp)

/-! ## The real game -/
theorem enter_hosted (g : Outer Γ τ) (b e l) : (((above τ n Φ).after layout).enter () e ((pools g l, b), [])).Same
    ((fun y => (some (), (pools g y, b), [])) <$> sample (lodged e l)) := by
  refine .trans (.of_eq (show _ = (fun y => (some (), (y, b), [])) <$> sample (store e.told (fun _ => pure fun i => quartetAt ((honestPart e).shares i)) (pools g l)) from ?_)) ?_
  · simp only [MoulinUnaided.Engine.Rest.after, MoulinUnaided.Engine.Rest.handOver, if_true, Functor.map_map]; rfl
  · rw [store_eq]; exact (mapped _ _ fun y => (some (), (y, b), [])).symm
theorem keys_via {O H K X Y : Type} {RO : O → Type} [Fintype K] [Nonempty K] (F : K → X → Y) (y : H × X) (T) :
    (underKeys (O := Empty) (RO := Nothing) F (.inr y) T).via (fun e => e.elim) = underKeys (O := O) (RO := RO) F (.inr y) T := by
  simp only [underKeys, via_map, Common.Channels.Suite.lookup]; cases T y.1 <;> rfl
theorem ops_hosted (g : Outer Γ τ) (b y) (u : (Parties (setup Γ C) × Pools Γ) × Keys Φ) :
    ((toOp (F₀ := bare _) (F := (above τ n Φ).face) () (fun _ => ()) y).serve (underPairs (rules r) ((above τ n Φ).after layout) s) (((u.1.1, (pools g u.1.2, b), []), u.2.1), u.2.2)).Same
      ((fun z => (z.1, ((z.2.1.1, (pools g z.2.1.2, b), []), z.2.2.1), z.2.2.2)) <$> sample (ops r s lodged y u)) := by
  let K := (above τ n Φ).after layout
  rcases y with y | y
  · have e := parties_op (ρ := rules r) (s := s) (Φ := Φ) (v := ()) (t := fun _ => ()) (F₀ := bare _) (F := (above τ n Φ).face) (b := fun x => x.elim) y (fun x => x.elim) (h := K.around)
      (k := fun y (z : Parties (setup Γ C) × K.σ) => (fun x => (x.1, x.2.1.1)) <$> underPairs (rules r) K s y ((z, u.2.1), u.2.2))
      (fun y z => by simp only [underPairs, paired, MoulinUnaided.EngineWire.below, via_map, serve_map, lifted, Functor.map_map]) (u.1.1, (pools g u.1.2, b), [])
    have e' : (toOp (F₀ := bare _) (F := (above τ n Φ).face) () (fun _ => ()) (.inl y)).serve (underPairs (rules r) K s) (((u.1.1, (pools g u.1.2, b), []), u.2.1), u.2.2) = (fun x => (x.1, (x.2, u.2.1), u.2.2)) <$>
        (toOp (F₀ := bare _) (F := (above τ n Φ).face) () (fun _ => ()) (.inl y)).serve (fun y (z : Parties (setup Γ C) × K.σ) => (fun x => (x.1, x.2.1.1)) <$> underPairs (rules r) K s y ((z, u.2.1), u.2.2)) (u.1.1, (pools g u.1.2, b), []) := by
      cases y <;> first | exact (by assumption : Empty).elim | skip
      all_goals
        simp only [toOp, serve_map, MoulinUnaided.EngineWire.op]
        erw [serve_call, serve_call]
        simp only [underPairs, paired, MoulinUnaided.EngineWire.below, via_map, serve_map, lifted, Functor.map_map]
    rw [e', e, serve_via, Functor.map_map, ops]
    refine (((serve_law (fun l => ((pools g l, b), [])) (fun q l => ?_) _ u.1.2).map _).trans (.of_eq (Functor.map_map ..))).trans
      (mapped _ (fun y : (_ × Parties (setup Γ C)) × Pools Γ => (y.1.1, (y.1.2, y.2), u.2)) fun z => (z.1, ((z.2.1.1, (pools g z.2.1.2, b), []), z.2.2.1), z.2.2.2))
    rcases q with q | ⟨e, d⟩ | ⟨_, e⟩
    · exact q.elim
    · exact mapped (d.pmf e) (·, l) fun y : ℤ × Pools Γ => (y.1, (pools g y.2, b), [])
    · rw [toTop]
      erw [serve_map, serve_call]
      refine ((enter_hosted g b e l).map _).trans ?_
      erw [Functor.map_map]
      exact mapped _ (some (), ·) fun y : Option Unit × Pools Γ => (y.1, (pools g y.2, b), [])
  · erw [toOp, serve_call]
    simp only [underPairs, paired, MoulinUnaided.EngineWire.below, via_map, serve_map, Functor.map_map, via_via, serve_via, ops]
    refine .trans (.trans (.of_eq ?_) ((closed_same ((MoulinUnaided.EngineWire.primitives y u.2.1).serve
      (fun y => underKeys (O := Empty) (RO := Nothing) Φ.F (.inr (y.1, Φ.hashed y.2))) u.2.2)).map fun z => (z.1.1, ((u.1.1, (pools g u.1.2, b), []), z.1.2), z.2)))
      (mapped _ (fun y : (_ × _) × _ => (y.1.1, u.1, y.1.2, y.2)) fun z => (z.1, ((z.2.1.1, (pools g z.2.1.2, b), []), z.2.2.1), z.2.2.2))
    rw [via_serve]
    refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun y T => ?_)
    rw [keys_via]; exact (serve_call _ (Sum.inr y) T).trans (serve_call (underKeys Φ.F) (.inr (y.1, Φ.hashed y.2)) T)
theorem strings_eq : strings Φ r = MoulinUnaided.EngineWire.strings := by
  unfold strings; dsimp only
  rw [PMF.map_comp, fixed_eq_lawWith]
  erw [MoulinUnaided.EngineWire.lawWith_constants, PMF.map_comp, PMF.map_comp]; exact PMF.map_id _
theorem real_game : RealGame r n B := by
  rw [RealGame, Game.OnWire.chance, realChance, chance, env_eq (C := C) (τ := τ) (n := n), strings_eq]
  refine Prog.Same.pr ((wire_game ..).trans ((Prog.Same.right _ fun s => init_same _).trans ((Prog.Same.sample_comm ..).trans (Prog.Same.right _ fun x => Prog.Same.right _ fun s => ?_)))) _
  refine coupled_game B (n := n) (V := fun z => (· = true) <$> ((above τ n Φ).after layout).last z.1 z.2.2.1.1.2) (hand := realHand r s)
    (H := paired (wire limits s.W) (underPairs (rules r) ((above τ n Φ).after layout) s)) (mk := fun (x : Lines Φ × Bool) g => (x.1.1, ((x.1.2.1, (g, x.2), []), x.1.2.2.1), x.1.2.2.2)) (fun y x g => ?_) (fun g q x l => ?_) (fun x l => by rcases x with ⟨_, _ | _⟩ <;> rfl)
    (fun y u => by rcases u with ⟨⟨_, _ | _⟩, _⟩ <;> rfl) (fun _ _ => rfl) (fun f x g => last_eq (Φ := Φ) (n := n) f ((g, x.2), []))
    ((desk s, ⟨[], [], 0⟩, (fun _ _ _ => default, .init _), fun _ => none), false) x
  · exact (base_pairs _ _ _ rfl ..).trans (Functor.map_map ..)
  · refine .trans (.of_eq (act_paired (F₀ := bare _) (F := (above τ n Φ).face) () () (fun _ => ()) q s.W x.1.1 (underPairs (rules r) ((above τ n Φ).after layout) s) _)) ?_
    refine ((serve_law (fun u : (Parties (setup Γ C) × Pools Γ) × Keys Φ => (((u.1.1, (pools g u.1.2, x.2), []), u.2.1), u.2.2)) (ops_hosted g x.2) _ ((x.1.2.1, l), x.1.2.2)).map _).trans ?_
    simp only [realHand, playing, PMF.map_comp]
    erw [Functor.map_map]
    exact mapped _ (fun y : (q.Reply × _) × (Parties (setup Γ C) × Pools Γ) × Keys Φ => (y.1.1, ((y.1.2, y.2.1.1, y.2.2), x.2), y.2.1.2)) fun y : q.Reply × (Lines Φ × Bool) × Pools Γ => (y.1, y.2.1.1.1, ((y.2.1.1.2.1, (pools g y.2.2, y.2.1.2), []), y.2.1.1.2.2.1), y.2.1.1.2.2.2)

/-! ## The simulator's games -/
section
variable {S : Crs (Names Γ C)} {π : Trapdoor (Names Γ C)} {f} {σ : Type} {k : (y : Top (boxed (setup Γ C))) → σ → Oracles Γ (y.Reply _ × σ)} (φ : Moulin.Engine.Tossed (setup Γ C) × Pools Γ → σ)
  (e : ∀ y u, (k y (φ u)).Same ((fun z => (z.1, φ z.2)) <$> sample (tops f y u)))
include e
theorem netting_hosted (q : Act Φ) (u : Links Φ) (l) :
    ((((q.on (F := boxed _) ()).serve (wire limits (shown S).W) u.1.1).serve (compiling limits S) u.1.2).serve (paired (networked (rules r) _ S π) k) (u.2.2, φ (u.2.1, l))).Same
      ((fun y => (((y.1, y.2.1.1.1), y.2.1.1.2), y.2.1.2.2, φ (y.2.1.2.1, y.2.2))) <$> sample (netting r S π f q u l)) := by
  refine (serve_law (h := moving r S π f) (fun u : World (setup Γ C) × _ => (u.1, φ u.2)) (fun y u => ?_) _ (u.2.2, u.2.1, l)).trans ?_
  · refine ((serve_law φ e _ u.2).map _).trans ?_
    rw [Functor.map_map]
    exact mapped _ (fun y : (_ × World (setup Γ C)) × _ => (y.1.1, y.1.2, y.2)) fun y => (y.1, y.2.1, φ y.2.2)
  · exact mapped _ (fun y : ((_ × _) × _) × World (setup Γ C) × _ × Pools Γ => (y.1.1.1, (((y.1.1.2, y.1.2), y.2.2.1, y.2.1) : Links Φ), y.2.2.2))
      fun y => (((y.1, y.2.1.1.1), y.2.1.1.2), y.2.1.2.2, φ (y.2.1.2.1, y.2.2))
end
variable (C τ n Φ) in
def withinK : (y : Top (above τ n Φ).face) → Above C τ → Oracles Γ (y.Reply _ × Above C τ) := within ((alarmedDraw (draw C τ n)).after layout)
variable (τ n Φ) in
def boxes : (x : Moulin.Engine.IdealCall (setup Γ C)) → Prog (Top (above τ n Φ).face) (Top.Reply _) (x.Reply Unit)
  | .toss a u => call (R := Top.Reply (above τ n Φ).face) (.base (.inr (none, .toss a u))) | .final a u out => call (R := Top.Reply (above τ n Φ).face) (.base (.inr (some (), .final a u out)))
theorem tops_hosted (g : Outer Γ τ) (b y) (u : Moulin.Engine.Tossed (setup Γ C) × Pools Γ) :
    ((toTop (F₀ := boxed _) (F := (above τ n Φ).face) () id (boxes Φ τ n) y).serve (withinK C Φ τ n) ((pools g u.2, b), u.1)).Same
      ((fun z => (z.1, (pools g z.2.2, b), z.2.1)) <$> sample (tops drawing y u)) := by
  rcases y with (⟨a, v⟩ | ⟨a, v, out⟩) | ⟨e, d⟩ | ⟨_, e⟩ <;> simp only [toTop, boxes, serve_map, serve_call, tops]
  · show Prog.Same ((above τ n Φ).functionality layout (.inr (none, .toss a v)) ((pools g u.2, b), u.1)) _
    rw [MoulinUnaided.Engine.Rest.functionality]
    split
    · exact mapped _ (fun x => (some x, (a, v, x) :: u.1, u.2)) fun z : Option Moulin.Engine.Coin × _ × Pools Γ => (z.1, (pools g z.2.2, b), z.2.1)
    · exact sure (none, u) fun z : Option Moulin.Engine.Coin × _ × Pools Γ => (z.1, (pools g z.2.2, b), z.2.1)
  · show Prog.Same ((alarmedDraw (draw C τ n)).functionality layout (.inr (some (), .final a v out)) ((pools g u.2, b), u.1)) _
    rw [MoulinUnaided.Engine.Draw.functionality]
    by_cases c : Consistent layout u.1 a v out
    · rw [if_pos ⟨trivial, c⟩, if_pos c, alarmedDraw, draw, store_eq, Functor.map_map, Functor.map_map]
      exact (mapped _ _ fun y => (some (), (y, b), u.1)).symm.trans (mapped _ (fun y => (some (), u.1, y)) fun z : Option Unit × _ × Pools Γ => (z.1, (pools g z.2.2, b), z.2.1))
    · rw [if_neg fun q => c q.2, if_neg c]
      exact sure (none, u) fun z : Option Unit × _ × Pools Γ => (z.1, (pools g z.2.2, b), z.2.1)
  · exact mapped (d.pmf e) (·, u) fun z : ℤ × _ × Pools Γ => (z.1, (pools g z.2.2, b), z.2.1)
  · exact sure (none, u) fun z : Option Unit × _ × Pools Γ => (z.1, (pools g z.2.2, b), z.2.1)
theorem start_eq : (simulating Φ r).start = (names (MoulinUnaided.EngineWire.naming limits (setup Γ C))).map fun y =>
    ((y.1.1.withTrapdoor y.1.2, y.1.2), ({}, fun _ => (0, none)), (unlinked Φ (y.1.1.withTrapdoor y.1.2)).1, [], ⟨[], [], [], []⟩, 0) := by
  unfold simulating names
  dsimp only
  generalize ofCoins (do pure (← Moulin.Engine.crs, ← MoulinUnaided.Engine.Shared.trapdoors (MoulinUnaided.EngineWire.naming limits _)) :
    Moulin.Engine.Mid (bare (setup Γ C)) (Crs (Names Γ C) × Trapdoor (Names Γ C))) = p
  exact congrArg (fun h => PMF.map _ (lawWith h p ())) (funext₂ fun y _ => by cases y <;> rfl)
theorem planted_eq : planted Φ r = (names (MoulinUnaided.EngineWire.naming limits (setup Γ C))).map fun y => (y.1.1.withTrapdoor y.1.2, y.1.2) := by rw [planted, start_eq]; exact PMF.map_comp ..
theorem ideal_game : IdealGame r n B := by
  rw [IdealGame, shared_chance, ← planted_eq (Φ := Φ) (r := r), idealChance, chance, env_eq (C := C) (τ := τ) (n := n)]
  generalize planted Φ r = μ
  refine chance_eq (Z := Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) (V := Hashes₂ Γ) _ ((init_same (Φ := Φ) _).trans (.trans (Prog.Same.right _ fun x => .trans (Prog.Same.right _ fun y => ?_)
    (.of_eq (_root_.map_bind ..).symm)) (.of_eq (_root_.map_bind ..).symm)))
  let K := (alarmedDraw (draw C τ n)).after layout
  let H := paired (wire (F := (above τ n Φ).face) (Γ := Φ) limits (shown y.1).W) (paired (compiling limits y.1) (paired (networked (rules r) _ y.1 y.2) (withinK C Φ τ n)))
  refine .trans (.of_eq ?_) ((coupled_game B (s := shown y.1) (H := H) (hand := netHand r y.1 y.2 drawing (fun _ => true) fun _ _ l => l)
    (mk := fun (x : Links Φ × Bool) g => (x.1.1.1, x.1.1.2, x.1.2.2, (g, x.2), x.1.2.1)) (V := fun z => (· = true) <$> K.last z.1 z.2.2.2.2)
    (fun q x g => ?_) (fun g q x l => ?_) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun f x g => last_eq (Φ := Φ) (n := n) f ((g, x.2), x.1.2.1)) (unlinked Φ y.1, false) x).map _)
  · erw [compile_serve, bind_map_left, _root_.map_bind]
    refine bind_congr fun z => .symm ((Functor.map_map ..).trans ?_)
    simp only [Bool.decide_eq_true]; exact id_map _
  · exact (base_net (F := (above τ n Φ).face) (x := .inl q) _ _ (withinK C Φ τ n) rfl ..).trans (Functor.map_map ..)
  · have := (netting_hosted (r := r) (S := y.1) (π := y.2) (fun u => ((pools g u.2, x.2), u.1)) (tops_hosted (Φ := Φ) (n := n) g x.2) q x.1 l).map
      fun z => (z.1.1.1, z.1.1.2, z.1.2, z.2)
    refine .trans (.of_eq ?_) (this.trans ?_)
    · exact act_net (F₀ := boxed _) (F := (above τ n Φ).face) (b := boxes Φ τ n) () () id _ _ _ (fun _ => id) (fun _ _ => via_call ..) (fun _ _ _ _ => (via_call ..).trans (by
        rw [show (fun x : Option Unit => x.map id) = id from funext fun _ => Option.map_id_apply, id_map]; rfl)) ..
    · simp only [Functor.map_map, netHand]
      exact mapped _ (fun y : _ × Links Φ × Pools Γ => (y.1, (y.2.1, x.2), y.2.2)) fun y => (y.1, y.2.1.1.1.1, y.2.1.1.1.2, y.2.1.1.2.2, (pools g y.2.2, y.2.1.2), y.2.1.1.2.1)
theorem watching_hosted {S π} {g : Outer Γ τ} (bad : g.log.Corrupt = (· ∈ C)) (q) (u : (Links Φ × Table Γ) × Pools Γ) :
    (paired (fun q z => (watching r S π q z).via asking) (model₂ Γ τ (late Γ) n.Qa n.Qs).answer q ((u.1.1.1, u.1.1.2.1, u.1.1.2.2, u.1.2), pools g u.2)).Same
      ((fun y => (y.1, (y.2.1.1.1, y.2.1.1.2.1, y.2.1.1.2.2, y.2.1.2), pools g y.2.2)) <$> sample (netHand r S π finishing id (OnEngine.naming r (shown S)) q u)) := by
  let M := (model₂ Γ τ (late Γ) n.Qa n.Qs).answer
  rcases q with (q | _ | ⟨id, i, c, t⟩) | q
  · let v : (y : Top (boxed (setup Γ C))) → Moulin.Engine.Tossed (setup Γ C) → Prog (Late.Net Γ) Late.Net.Reply (y.Reply _ × Moulin.Engine.Tossed (setup Γ C))
      | .base (.final a u out), w => if Consistent layout w a u out then (·, w) <$>
          (decode (Γ := Γ) out.told).elim (pure (some ())) fun y => some <$> call (R := Late.Net.Reply) (.finish y.1 (named a u out)) else pure (none, w)
      | .base (.toss ρ v), w => if w.length < Cap.R then (fun g => (some g, (ρ, v, g) :: w)) <$> sample (Common.unif _) else pure (none, w)
      | .draw exact l, w => (·, w) <$> sample (l.pmf exact) | .enter .., w => pure (none, w)
    have := (netting_hosted (r := r) (S := S) (π := π) (f := finishing) (k := paired (fun y w => (v y w).via asking) M) (fun u => (u.1, pools g u.2)) (fun y u => ?_) q u.1.1 u.2).map
      fun z => (z.1.1.1, ((z.1.1.2, z.1.2), z.2.2.1, z.2.1, u.1.2), z.2.2.2)
    · refine .trans (.of_eq ?_) (this.trans ?_)
      · rw [serve_paired, serve_paired, ← via_serve]
        simp only [paired, watching, via_map, serve_map, Functor.map_map]
        exact congrArg (fun v' => _ <$> Prog.serve M (Prog.via asking (Prog.serve v' _ _)) _) (funext₂ fun y _ => by rcases y with (_ | _) | _ | _ <;> rfl)
      · simp only [Functor.map_map, netHand]
        exact mapped _ (fun y : _ × Links Φ × Pools Γ => (y.1, (y.2.1, u.1.2), y.2.2)) fun y => (y.1, (y.2.1.1.1, y.2.1.1.2.1, y.2.1.1.2.2, y.2.1.2), pools g y.2.2)
    rcases y with (⟨a, x⟩ | ⟨a, x, out⟩) | ⟨e, d⟩ | ⟨_, e⟩ <;> simp only [paired, v, tops]
    · split
      · exact mapped _ (fun z => (some z, (a, x, z) :: u.1, u.2)) fun z : Option Moulin.Engine.Coin × _ × Pools Γ => (z.1, z.2.1, pools g z.2.2)
      · exact sure (none, u) fun z : Option Moulin.Engine.Coin × _ × Pools Γ => (z.1, z.2.1, pools g z.2.2)
    · split
      swap; · exact sure (none, u) fun z : Option Unit × _ × Pools Γ => (z.1, z.2.1, pools g z.2.2)
      simp only [finishing]
      rcases decode (Γ := Γ) out.told with _ | y
      · simp only [Option.elim_none, PMF.pure_map]; exact sure (some (), u) fun z : Option Unit × _ × Pools Γ => (z.1, z.2.1, pools g z.2.2)
      simp only [Option.elim_some, via_map, via_call, serve_map, Functor.map_map, PMF.map_comp]
      refine ((asked_late bad _ u.2).map _).trans ?_
      rw [Functor.map_map]
      exact mapped ((late Γ).net (· ∈ C) (.finish y.1 (named a x out)) u.2) (fun z => (some (), u.1, z.2)) fun z : Option Unit × _ × Pools Γ => (z.1, z.2.1, pools g z.2.2)
    · exact mapped (d.pmf e) (·, u) fun z : ℤ × _ × Pools Γ => (z.1, z.2.1, pools g z.2.2)
    · exact sure (none, u) fun z : Option Unit × _ × Pools Γ => (z.1, z.2.1, pools g z.2.2)
  · exact sure ((), u) fun y : Unit × (Links Φ × Table Γ) × Pools Γ => (y.1, (y.2.1.1.1, y.2.1.1.2.1, y.2.1.1.2.2, y.2.1.2), pools g y.2.2)
  · simp only [paired, watching, via_bind, via_call, via_pure, serve_seq, serve_pure, _root_.map_bind, map_pure]
    refine ((asked_late bad _ u.2).left _).trans ?_
    rw [bind_map_left]
    refine (Prog.Same.sample_pure ..).trans (.trans (.of_eq ?_) (sure ((), (u.1.1, (OnEngine.naming r (shown S) (id, i, c, t) u.1.1.2.2 (u.1.2, u.2)).1),
      (OnEngine.naming r (shown S) (id, i, c, t) u.1.1.2.2 (u.1.2, u.2)).2) fun y : Unit × (Links Φ × Table Γ) × Pools Γ => (y.1, (y.2.1.1.1, y.2.1.1.2.1, y.2.1.1.2.2, y.2.1.2), pools g y.2.2)))
    simp only [OnEngine.naming]; congr!
  · simp only [paired, watching, via_map, via_call, serve_map, Functor.map_map]
    refine ((asked_late bad q u.2).map _).trans ?_
    rw [Functor.map_map]
    exact mapped _ (fun y : _ × Pools Γ => (y.1, u.1, y.2)) fun y => (y.1, (y.2.1.1.1, y.2.1.1.2.1, y.2.1.1.2.2, y.2.1.2), pools g y.2.2)
theorem sim_game : SimGame r n B := by
  let T := simulating Φ r
  let M := (model₂ Γ τ (late Γ) n.Qa n.Qs).answer
  let put (y : Crs (Names Γ C) × Trapdoor (Names Γ C)) (z : Coupled Φ × (Links Φ × Table Γ) × Pools Γ) : T.State × Unit × Pools Γ :=
    ((y, z.1, z.2.1.1.1, z.2.1.1.2.1, z.2.1.1.2.2, z.2.1.2), (), z.2.2)
  let ν (x : (deferred (wired Φ r)).Net) (z : T.State × Unit × Pools Γ) : PMF ((deferred (wired Φ r)).Reply x × T.State × Unit × Pools Γ) :=
    ((simBelow Φ r z.1.1.1 z.1.1.2).net x (z.1.2.1, ((z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2.1), z.1.2.2.2.2.2), z.2.2)).map fun y => (y.1, put z.1.1 y.2)
  refine Prog.Same.pr ?_ _
  rw [game_eq]
  refine Prog.Same.right _ fun x => (Prog.Same.sample_pure ..).trans ?_
  have st : T.start = (planted Φ r).map fun y => (y, ({}, fun _ => (0, none)), (unlinked Φ y.1).1, [], ⟨[], [], [], []⟩, 0) := by rw [planted_eq, PMF.map_comp, start_eq]; rfl
  show Prog.Same ((sample T.start >>= fun θ => Prod.fst <$> (B x.1).serve (relaying C onward (fun y s => (T.net y s).via asking) T.own) θ).serve M _ >>= _) _
  rw [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, st]
  refine (Prog.Same.sample_map ..).trans (Prog.Same.right _ fun y => .trans ?_ (Prog.Same.sample_pure ..).symm)
  refine .trans ?_ ((Machine.tied τ C n.Qa n.Qs B (m := stacked (late Γ) C (.pure (put y (({}, fun _ => (0, none)), (unlinked Φ y.1, 0), fun _ => none))) ν T.own) (m' := simBelow Φ r y.1 y.2)
    (I := fun z z' => z = put y z') (fun q z z' e => ?_) (fun i q z z' e => ?_) x (z' := (({}, fun _ => (0, none)), (unlinked Φ y.1, 0), fun _ => none)) rfl).trans (.of_eq ?_))
  · rw [serve_map, bind_map_left, Machine.from]
    refine Like.same ((relayed_inv (H := M) (mk := fun (_ : Unit) g => g) (Inv := fun _ _ => True) rfl (fun q _ g _ => .of_eq ?_)
      (fun q t _ g _ bad => ?_) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) _ _ () _ _ _ trivial).bind fun a b ⟨e, w, g, e', lg, _⟩ => ?_)
    · rw [onward, serve_call]; exact (id_map _).symm
    · have := (serve_law (k := paired (fun q z => (watching r t.1.1 t.1.2 q z).via asking) M) (fun u : (Links Φ × Table Γ) × Pools Γ => ((u.1.1.1, u.1.1.2.1, u.1.1.2.2, u.1.2), pools g u.2))
        (watching_hosted bad) (couple r (shown t.1.1) q t.2.1) (((t.2.2.1, t.2.2.2.1, t.2.2.2.2.1), t.2.2.2.2.2), g.shared.1)).map fun z => ((z.1.1, t.1, z.1.2, z.2.1), z.2.2)
      rw [serve_paired, ← via_serve, Functor.map_map, Functor.map_map] at this
      refine .trans (.of_eq ?_) (this.trans ?_)
      · simp only [T, simulating, via_map, serve_map]; rfl
      · simp only [ν, PMF.map_comp]
        exact mapped _ (fun y : (_ × Coupled Φ) × (Links Φ × Table Γ) × Pools Γ => (y.1.1, put t.1 (y.1.2, y.2))) fun z : _ × T.State × Unit × Pools Γ => ((z.1, z.2.1), pools g z.2.2.2)
    · rw [e, e', lg, verdict_eq]; exact .refl _
  · subst e; exact .mapL (.self _ fun _ _ => ⟨rfl, rfl⟩)
  · subst e; dsimp only; split
    · exact .pure ⟨rfl, rfl⟩
    · exact .both _ fun _ _ => ⟨rfl, rfl⟩
  · simp only [Machine.from, Machine.flagged, or_false, id_map']

end Glaze.Game.Joined.OnEngine.Wire
