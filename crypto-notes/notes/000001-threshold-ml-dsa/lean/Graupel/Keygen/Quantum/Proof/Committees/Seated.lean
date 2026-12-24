import Graupel.Keygen.Quantum.Proof.Committees.All
import Graupel.Keygen.Quantum.Proof.Game.CodeNet
/-! # The system of a committee is the game with keys from the KEM -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Committees
open Classical Function Common Common.Threshold Common.Channels Whole Links MoulinUnaided MoulinUnaided.EngineWire
open Moulin.Engine (Crs)
open Program (rules)
open Counts (via_congr)
open Cut (session)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} {L : Limits} {n : ℕ} {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] {party : Fin σ.U → Fin N}
  {G : K₀ → Written.Input (OnKem.format J) κ → Key} {Φ : Rooted J.late} {β γ : Type}

variable (J loads F Q κ σ) in
abbrev Netted := Named.Open (Own.Later J loads F Q) J.engine (Two (Exchange.Ans J (κ := κ) (σ := σ)) (Game.Hashing.Ans J.engine))
/-- How the game names its oracles and streams. -/
def bySide : (y : (Own.Later J loads F Q).Z ⊕ (Exchange J (κ := κ) (σ := σ) ⊕ Game.Hashing J.engine) ⊕ EngineWire.Read (Program.setup T N C R)) →
    Prog ((Game.Outer J ⊕ Exchange J (κ := κ) (σ := σ)) ⊕ Bool × J.Plain) (Two (Two (Game.Outer.Ans J) (Exchange.Ans J)) fun _ => Broad)
      (Two (Own.Later J loads F Q).V (Two (Two (Exchange.Ans J) (Game.Hashing.Ans J.engine)) fun _ => Wide.Ans J.engine) y)
  | .inl (.inl z) => .ask (.inl (.inl (.inl (.inl z)))) .ret
  | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
  | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
  | .inr (.inl (.inl z)) => .ask (.inl (.inr z)) .ret
  | .inr (.inl (.inr (.inl y))) => .ask (.inl (.inl (.inl (.inr y)))) fun v => .ret (Game.Raw.value y v)
  | .inr (.inl (.inr (.inr y))) => Early.part (fun x => .ask (.inl (.inl (.inl (.inr x)))) fun v => .ret (Game.Raw.value x v)) y
  | .inr (.inr y) => .ask (.inr (y.1 = some (session y.2).2.2, .inl y.2)) fun r => .ret r.1
variable (party G Φ) in
/-- The layers of keys around a program of the network, on all oracles of the game. -/
def layered (p : Netted J loads F Q κ σ β) (u : Links.Below J (κ := κ) (σ := σ)) :
    Prog (Game.Oracles J) (Game.Oracles.Ans J) (β × Links.Below J (κ := κ) (σ := σ)) :=
  let keys := u.2.1.1; let cap := u.2.1.2; let F₀ := OnKem.half party G; let Λ := J.late
  let key (s : Λ.Name) (i : Party) (a : Fin 3) (f : Digest → Coins) :
      Prog ((Game.Oracles J ⊕ Party × (Digest × Digest × Fin 3 ⊕ CoinInput)) ⊕ Λ.Name × Party)
      (Two (Two (Game.Oracles.Ans J) fun _ => Coins) fun _ => Digest) Coins := .ask (.inr (s, i)) fun st =>
    .ask (.inl (.inr (i, .inl (st, Λ.sid s, a)))) fun y => .ret (f y.2.2.1)
  (fun r => (r.1.1.1, r.1.1.2, u.2.1, r.1.2, r.2)) <$> (((((p.via bySide).serve
      (Crossed.gate (O := Game.Outer J) (RO := Game.Outer.Ans J) (Y := Broad) party) u.1).via fun
    | .inl (.inl y) => call y
    | .inl (.inr .keys) => pure fun j => (keys j).1
    | .inl (.inr (.send a)) => pure (cap a).1
    | .inl (.inr (.half j c z)) => pure (F₀ (κ.decaps (keys j).2 c) (.inr (.inl (z, j, c))))
    | .inr ((s, b), p, stored, x) => pure (Crossed.stream J.prf J.flat (‹AddCommGroup Key›.add (F₀ (cap p.slot).2 (.inr (.inr (J.plan.origin s, b, p.both))))
        (F₀ (κ.decaps (keys p.host).2 (p.from !b)) (.inr (.inr (J.plan.origin s, !b, p.both))))) s stored x)).via fun
    | .inl z => .ask (.inl (.inl z)) .ret
    | .inr (.masks s i) => key s i 0 (Λ.own · .masks)
    | .inr (.errors s i h) => key s i 1 fun k => Λ.own (Λ.own k (.errorKey (Λ.digest h))).2.2.1 .errors
    | .inr (.opening s i h x) => key s i 2 (Λ.own · (.opening (Λ.digest h) x))
    | .inr (.coinKey i h x) => .ask (.inl (.inr (i, .inr (.coinKey (Λ.digest h) x)))) .ret).serve
      (keeps fun _ : Λ.Name × Party => unif Digest) u.2.2.1).serve (underKeys Φ.F) u.2.2.2
theorem layered_bind (p : Netted J loads F Q κ σ β) (f : β → Netted J loads F Q κ σ γ) (u) :
    layered party G Φ (p >>= f) u = layered party G Φ p u >>= fun r => layered party G Φ (f r.1) r.2 := by
  simp only [layered, via_bind, serve_seq, _root_.map_bind, bind_map_left]
omit [AddCommGroup Key] in
theorem keys_via (y) (k : Coins → β) (f : β × _ → γ) (t) : f <$> (Prog.ask (.inr y) fun v => .ret (k v)).serve (underKeys (H := Party) Φ.F) t =
    onPublic J (f <$> (Prog.ask (.inr y) fun v => .ret (k v)).serve (underKeys Φ.F) t) := by
  simp only [Prog.serve, underKeys, Common.Channels.Suite.lookup, onPublic]; split <;> rfl
attribute [local irreducible] Game.Raw.value in
theorem layered_call (y u) : layered party G Φ (call y) u = keyed J loads F Q party G Φ y u := by
  rcases y with (z | y | y) | (z | y | ⟨y | y, i⟩) | y
  · rfl
  · simp only [layered, keyed, keying, onPublic, bySide, call, Prog.via, Prog.serve, Prog.bind, Crossed.gate]; (try split) <;> rfl
  · rcases y with ⟨s, i⟩ | ⟨s, i, h⟩ | ⟨s, i, h, x⟩ | ⟨i, h, x⟩ <;>
      simp only [layered, keyed, keying, onPublic, bySide, call, Prog.via, Prog.serve, Prog.bind, Crossed.gate, keeps]
    iterate 3 (cases u.2.2.1 (s, i); exact congrArg (Prog.draw _) (funext fun _ => keys_via ..); exact keys_via ..)
    exact keys_via ..
  · rcases z with (_ | _ | _) | ⟨s, a, v, c⟩
    iterate 3 rfl
    simp only [layered, keyed, keying, onPublic, bySide, call, Prog.via, Prog.serve, Prog.bind, Crossed.gate]; split <;> rfl
  · cases y <;> rfl
  · rfl
  · rfl
  · simp only [layered, keyed, keying, onPublic, bySide, call, Prog.via, Prog.serve, Prog.bind, Crossed.gate]; (try split) <;> rfl
theorem layered_eq (p : Netted J loads F Q κ σ β) (u) : layered party G Φ p u = p.serve (keyed J loads F Q party G Φ) u := by
  induction p using Prog.induction_do generalizing u with
  | hp a => rfl
  | hs β d f ih => exact congrArg (Prog.draw d) (funext fun b => ih b u)
  | hc x f ih => simp only [layered_bind, serve_seq, serve_call, ih, layered_call]
variable (L n) in
/-- The game, before its oracles and streams are named. -/
def netted (A : Player J loads F Q (Exchange.Ans J (κ := κ) (σ := σ))) : Netted J loads F Q κ σ Prop := constants >>= fun s =>
  (A ((), s)).serve (Game.host J loads F Q L n s) ((Program.Fixed.start L s, (J.late.neN.default, []), []), fun _ => none) >>= fun r =>
    (· = true) <$> ((Own.Later J loads F Q).last r.1 r.2.1.2).via fun y => .ask (.inl y) .ret
omit [AddCommGroup Key] in
theorem reading_eq (A : Player J loads F Q (Exchange.Ans J (κ := κ) (σ := σ))) : Game.reading L n A = (netted L n A).via bySide :=
  via_congr (fun y => by rcases y with (_ | _ | _) | (_ | _ | _) | _ <;> rfl) rfl
/-- Code that does not call the engine's G runs under the classical keys. -/
theorem keyed_later (p : Prog (Own.Later J loads F Q).Z (Own.Later J loads F Q).V β) (u : Links.Below J (κ := κ) (σ := σ)) :
    (p.via fun y => .ask (.inl y) .ret).serve (keyed J loads F Q party G Φ) u =
      onPublic J (keying J loads F Q party G Φ (p.via fun y => .ask (.inl y) .ret) u) := by
  rw [keying_eq, onPublic, via_serve, serve_via, serve_via]
  refine congrArg (p.serve · u) (funext₂ fun y u => (bind_ret _).trans ?_)
  exact (bind_ret _).symm
theorem answer_pub (s z) (t : Own.State J loads F Q) (u : Links.Below J (κ := κ) (σ := σ)) :
    (Game.host J loads F Q L n s (.inl (.inl (.base (.inl (.pub z))))) t).serve (keyed J loads F Q party G Φ) u =
      .ask (.inl z) fun r => .ret ((some r, t), u) := by
  show (_ <$> Game.net J.wider (rules T N C R n) L s (Own.Later J loads F Q) (.inl (.inl (.base (.inl (.pub z))))) t.1).serve _ u = _
  rw [Game.net_base, if_pos (by rfl)]; rfl
attribute [local irreducible] constants Game.host Program.Fixed.start drawAll each matrix
theorem derived_layered (p : Netted J loads F Q κ σ Prop) :
    derived Φ (Crossed.real party (OnKem.half party G) J.prf J.flat (p.via bySide)) = sample drawAll >>= fun w => (fun r => r.1 ∧ ¬ r.2.1.2) <$>
      layered party G Φ p ((fun _ => none, False), w, fun _ => none, fun _ => none) := by
  simp only [derived, rooted, aside, Crossed.real, Crossed.gated, layered, via_bind, via_sample, serve_seq, serve_sample, bind_map_left,
    _root_.map_bind, via_map, serve_map, Functor.map_map]
  refine bind_congr fun w => congrArg (fun p => _ <$> Prog.serve _ (Prog.serve _ p _) _) (via_congr (fun y => ?_) (via_congr (fun y => ?_) rfl))
  · rcases y with y | _ | _ | _ | _ <;> rfl
  · rcases y with (_ | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> rfl
omit [AddCommGroup Key]
variable {c : Committee}
theorem layered_seat (l : c.N ≤ 128) (A : (system c).Adversary) (w) : letI := c.add
    (fun r => r.1 ∧ ¬ r.2.1.2) <$> layered c.party c.G c.Φ (netted c.L c.n (seat c A)) ((fun _ => none, False), w, fun _ => none, fun _ => none) =
      constants >>= fun s : Crs (Program.setup c.T c.N c.C c.R) => sample (each 128 fun _ => matrix) >>= fun m => (A (filled s m)).serve
        ((system c).host (filled s m)) (((Program.Fixed.start c.L ((filled s m).at _), (c.J.late.neN.default, []), []),
          fun _ => none), (fun _ => none, False), w, fun _ => none, fun _ => none) >>= fun r => (system c).last r.1 r.2 := by
  let _ := c.add
  rw [layered_eq, netted, serve_seq, constants_serve, bind_map_left, _root_.map_bind]
  refine bind_congr fun s => ?_
  rw [seat, seated_apply]
  simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind]
  refine bind_congr fun m => ?_
  let mv := asMove (loads := c.loads) (F := c.F) (Q := c.Q) (L := c.L) (n := c.n) (party := c.party) (G := c.G) (Φ := c.Φ)
  have e := serve_twice (fun a b => (a, b)) (g := Game.host c.J c.loads c.F c.Q c.L c.n s) (h := keyed c.J c.loads c.F c.Q c.party c.G c.Φ)
    (k := (system c).answer (filled s m)) (fun x a b => by dsimp only; rw [filled_at l]) ((A (filled s m)).via mv)
  have host : (system c).host (filled s m) = fun y u => (mv y).serve ((system c).answer (filled s m)) u := funext₂ fun y u => by
    cases y
    · simp only [mv]; rw [asMove, Prog.serve]; dsimp only; rw [answer_pub]; rfl
    · exact (serve_call ..).symm
  rw [filled_at l, host, ← serve_via, ← e, bind_map_left]
  refine bind_congr fun r => ?_
  rw [serve_map, Functor.map_map, keyed_later]
  exact (via_map ..).symm
theorem chance_system (l : c.N ≤ 128) (A : (system c).Adversary) : letI := c.add
    (system c).chance A = Game.forgery c.L c.n c.party c.G c.Φ (seat c A) := by
  let _ := c.add
  rw [System.chance, System.code_run, Game.forgery, Game.real, reading_eq, derived_layered]
  simp only [layered_seat l, System.run, LawfulMonad.bind_assoc]
  have law : laws Links.Public.dist (system c).ν = Game.Oracles.law c.J := funext fun | .inl _ => rfl | .inr _ => rfl
  rw [law]
  exact (((draw_same _).symm.trans (Prog.Same.right _ fun s => (Prog.Same.right _ fun m => Prog.Same.sample_map _ _ _).trans
    (Prog.Same.sample_comm _ _ _))).trans (Prog.Same.sample_comm _ _ _).symm).pr _
end Graupel.Keygen.Quantum.Committees
