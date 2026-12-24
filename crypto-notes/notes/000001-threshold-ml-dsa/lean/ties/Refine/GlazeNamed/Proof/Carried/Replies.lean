import Refine.GlazeNamed.Proof.Carried.Top.Win
import Refine.GlazeNamed.Statement.Own
/-! # Equal replies -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Common.Threshold.Witness (fixed_bind)
variable {Y : Setup} {α β : Type}

theorem bind_same {p : PMF α} {f f' : α → PMF β} (h : ∀ a ∈ p.support, f a = f' a) : p.bind f = p.bind f' :=
  PMF.ext fun _ => le_antisymm (bind_le fun a ha => (h a ha ▸ le_rfl)) (bind_le fun a ha => (h a ha ▸ le_rfl))
/-- A deal that passes gives each signer a key that passes. -/
theorem keys_dealt {R} (hr : Y.ρ ∈ rows) (ho : Y.Δ.OnRows) (hs : Y.Δ.Sound R) {d} (hd : d ∈ (Common.given (deal Y.ρ) Y.Δ.pass).support) (k P) :
    Keys (Y := Y) fun i => dealt (Γ := Y.G) k d P i := ⟨hr, ho, fun i S ⟨_, hi, r, er, hS, hl, _⟩ => by
  have : Y.Δ.rest (d.heldBy i) S.1 i = Y.Δ.rest d S.1 i := by unfold Dealer.rest; rw [held_twice]
  have row : S.row = r := by rw [Seat.row, Option.mem_def.1 er]; rfl
  show Short (Y.Δ.shape S.row (Y.Δ.rest (d.heldBy i) S.1 i)) ∧ ((Y.Δ.row S.row).checked (Y.Δ.rest (d.heldBy i) S.1 i)
    (Y.Δ.shape S.row (Y.Δ.rest (d.heldBy i) S.1 i))).Passes 49 44.76 0.0159925
  rw [this, row]
  exact hs.check d (passes hs hd) S.1 r hS hl i hi⟩
/-- The first states are related. -/
theorem sim_first (K : Funs Y) (g : Y.Tables) (k : Public) (u : Pair) (d P) : Sim K g (k, u) (fun i => dealt (Γ := Y.G) k d P i) {} {}
    ⟨⟨(k, u), Y.C.toList.map .corrupt⟩, fun i => ((((dealt (Γ := Y.G) k d P i, fun _ => none), 0, fun _ => none), {}), {}), {}⟩ := by
  refine ⟨rfl, rfl, fun i => by simp [Log.Corrupt], rfl, ?_, ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, nofun, ?_, nofun,
    fun _ _ _ => ⟨rfl, rfl⟩⟩
  · simp [joinsOf, List.filterMap_map]
  · simp [answersOf, List.filterMap_map]
  · rintro i run x ⟨o, n, m⟩; simp at m
  · rintro i - id (n | n | ⟨_, n⟩ | ⟨_, n⟩ | n | ⟨_, n⟩)
    exacts [(n rfl).elim, n.elim, n.elim, (nomatch n), n.elim, (n rfl).elim]

theorem replies_eq (K : Calls Y) (g : Y.Tables) (pub dealt) (hf : ∀ y, Coupled K g pub dealt y) (F : α → Hosted Y → β) (F' : α → Config Y.S → β)
    (hF : ∀ a s t c, Sim K g pub dealt s t c → F a s = F' a c) (p : Prog (Y.Point ⊕ Move Y) (Replies Y) α) :
    ∀ s t c, Sim K g pub dealt s t c → ((lawWith (host K g dealt) p s).bind fun z => .pure (F z.1 z.2)) =
      (below g (p.serve (front K.φ pub.1) t) c).bind fun z => .pure (F' z.1.1 z.2) := by
  induction p with
  | ret a =>
    intro s t c h
    rw [lawWith, PMF.pure_bind, show below g ((Prog.ret a).serve (front K.φ pub.1) t) c = .pure ((a, t), c) from rfl, PMF.pure_bind, hF a s t c h]
  | draw l k ih =>
    intro s t c h
    rw [lawWith, PMF.bind_bind, show below g ((Prog.draw l k).serve (front K.φ pub.1) t) c =
      l.bind fun b => below g ((k b).serve (front K.φ pub.1) t) c from rfl, PMF.bind_bind]
    exact congrArg _ (funext fun b => ih b s t c h)
  | ask x k ih =>
    intro s t c h
    obtain ⟨p, e1, e2, hp⟩ := hf x s t c h
    rw [lawWith, Prog.serve, below_bind', PMF.bind_bind, PMF.bind_bind, e1, e2, PMF.bind_map, PMF.bind_map]
    exact bind_same fun a ha => ih _ _ _ _ (hp a ha)

theorem sameReplies_of (h : Handles fun _ => True) : SameReplies := by
  intro Y K R hr ho hs g hg α A
  have e : fixed g (Y.model.play Y.C fun x => Prod.fst <$> (A x).serve (front K.φ x.1.1) {}) = (fixed g Y.S.setup).bind fun d =>
      (below g ((A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)).serve (front K.φ d.1.1) {})
        ⟨⟨d.1, Y.C.toList.map .corrupt⟩, d.2.1, d.2.2⟩).bind fun z => .pure (z.1.1, z.2) := by
    unfold Common.Threshold.Model.play
    rw [fixed_bind]
    refine congrArg _ (funext fun d => ?_)
    show below g (Prog.bind _ _) _ = _
    rw [below_bind']
    dsimp only
    congr 1
    congr!
  rw [e, PMF.map_bind]
  refine bind_same fun x hx => ?_
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  rw [setup_law] at hx
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
  obtain ⟨a, -, d, hd, P, -, rfl⟩ := hx
  refine replies_eq K g _ _ (coupled_all K g _ _ h hg (keys_dealt hr ho hs hd _ P)) (fun o s => (o, s.broke, s.answered))
    (fun o c => (o, false, c.log.events.filterMap fun
      | .step _ _ (.inr (.other (.answer id b _, _))) (.inner (.inner (.response _), _)) _ => some (str id, b) | _ => none))
    (fun o s t c hh => ?_) _ _ _ _ (sim_first K g _ _ d P)
  rw [hh.sound, ← hh.answered, answersOf, List.map_filterMap]
  refine congrArg (fun l => (o, false, l)) (List.filterMap_congr ?_)
  rintro (⟨_, _, _ | _ | _ | ⟨x, _⟩, y, _⟩ | _) - <;> try rfl
  cases x <;> try rfl
  rcases y with _ | ⟨y, o⟩ <;> try rfl
  cases y <;> try rfl
  rename_i y; cases y <;> rfl

end Refine.Glaze.Play
