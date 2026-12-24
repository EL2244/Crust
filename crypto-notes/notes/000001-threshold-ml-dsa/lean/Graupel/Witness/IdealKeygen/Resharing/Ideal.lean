import Graupel.Proof.IdealKeygen.Resharing.Chain
import Graupel.Proof.IdealKeygen.Resharing.Transport
import Graupel.Proof.Resharing.KeyTag
import Graupel.Witness.IdealKeygen.Resharing.Game
/-! # Graupel across resharing after the ideal key generation: oracles and ideal links -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen.Control
open Classical Finset Function Common Common.Threshold
open Common (Nothing)
open Graupel.Control (Sure sure_each law_sure)
open Graupel.Proof.Text (map_twice then_map map_done)
open Graupel.Reshare.Out (cell)
open Graupel.Tamper (Short)
open Graupel.Tamper.Release (Opens)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) {Z α : Type} {V : Z → Type}
attribute [local irreducible] rings Short

/-! ## Oracles -/
theorem still : Still := fun _ _ _ _ _ _ _ _ _ s => by cases s <;> rfl
/-- One register with one state. -/
def plain : Quantum.Regs := ⟨Unit, Unit, Unit, 0⟩
theorem shadow_after (p : Prog Z V α) (ψ : plain.Basis → ℂ) : (Quantum.after p (Quantum.Tree.ret (S := plain))).shadow ψ = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem caps_after (o : Z → Bool) (ok) (p : Prog Z V α) (h : ℕ) (c : Law.Calls o p h) :
    (Quantum.after p (Quantum.Tree.ret (S := plain))).Caps o ok 0 0 h := by
  induction p generalizing h with
  | ret a => trivial
  | draw p k ih => exact fun b m => ih b h (c b m)
  | ask x k ih => exact ⟨c.1, fun r => ih r _ (c.2 r)⟩
theorem quantumWon : QuantumWon := fun E L kem F C c d fits => by
  obtain ⟨b, w⟩ := won E L kem F C Opens c d [] fits
  let B : Attacker F := ⟨plain, fun _ => 1, fun i => Quantum.after (after F c d (forger F []) i) .ret⟩
  have e : B.shadow = after F c d (forger F []) := funext fun _ => shadow_after ..
  refine ⟨B, ⟨?_, fun i => caps_after _ _ _ _ (b i).1⟩, e ▸ fun x => (b x).2, e ▸ w⟩
  simp [B, Quantum.mass, plain]
  rfl

/-! ## Ideal links -/
attribute [local irreducible] each in
theorem shows : Shows := fun _ L kem _ _ _ _ => law_sure (P := fun k : Rings L kem.shown => ∀ s, (k.1 s).2 = (k.2 s).dk) _ fun _ => by
  refine Sure.via (g := fun e => e.elim) (fun e => e.elim) ?_
  have one : Sure (V := Nothing) (fun e => e.elim) (sample kem.shown.keygen) fun k => k.1.2 = k.2 := fun _ m => by
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rfl
  have all := sure_each fun _ : L.Place => sure_each fun _ : Party => one
  unfold rings
  exact all.bind fun k m _ _ _ _ s => m s.1 s.2
theorem ideal_named (B) : (prfs F false).chance ((toPrf F C 6).run B) = Common.Game.chance (named F C 0 sound) B := by
  rw [Keys.prfs_false, Keys.named_eq, Keys.hidden_low (by omega), ← Keys.wins_renamed (ν := Keys.lawL) (ν' := Keys.lawS)
    (fun c => (.inl c.1, c.2)) (fun _ => id) (fun a b h => by cases a; cases b; simpa using h) fun _ => PMF.map_id _, Keys.storeRun_via]
  rfl
/-- Two tails that agree on the program after the change give one game. -/
theorem whole_after (ora) {t t' : Tail F V} (c d p)
    (h : ∀ k x κ T, t (scene C k x κ d) (moved _ (rest (p T))) = t' (scene C k x κ d) (moved _ (rest (p T)))) :
    whole F C ora t (after F c d p) = whole F C ora t' (after F c d p) :=
  bind_congr fun k => bind_congr fun y => congrArg (Prog.draw _) (funext fun κ => if_congr Iff.rfl (h k y.2 κ _) rfl)
/-- A program that calls oracles alone ends over any stores as in the real run. -/
theorem run_quiet (s : Scene L kem) (apart : Apart (s.prims F) (Trace.first s.k.1 s.κ.table)) (box) (q : Player (s.prims F))
    (quiet : q.Calls (!·.isOracle) 0) :
    (run (s.prims F) C cell box s.κ s.k.1 s.x (s.k, Vault.start C 6 s.k.2) q >>= fun r => (fun a => id (sound a r.2.1.2.1.2)) <$>
      (Release.verdict _ (Apart (s.prims F)) r.1 r.2.1.1 r.2.2).via cell : Prog _ (Out.Joint V) _) = (played F C Opens s q).via cell := by
  induction q with
  | ret f =>
    simp only [run, played, Prog.serve, Release.verdict, Model.forged, then_map, map_done, Hop.via_map, Hop.via_bind, Hop.via_pure, map_twice]
    refine congrArg (Prog.bind ((Model.valid _ _ 4 f).via cell)) (funext fun a => congrArg Prog.ret ?_)
    simp [sound, Vault.start, Vault.Fits, start, Out.begun, apart]
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (quiet b))
  | ask x k ih =>
    cases x
    case oracle => exact congrArg (Prog.ask _) (funext fun r => ih r (quiet.2 r))
    all_goals cases quiet.1
theorem idealWon : IdealWon := fun E L kem F C c d msg fits apart => by
  have := chain E L kem F C _ _ _ _ (fun c : Spot L kem.CT => c.2.dist) 6 (1 ≤ 0) (hidden 0 fun c => call (Sum.inr c))
    (fun g => Release.verdict (F.naming g) (Apart (F.naming g))) false sound id (after F c d (forger F msg)) (fun _ => rfl) fun _ _ _ => rfl
  rw [id_map, Hop.composes] at this
  refine (ideal_named ..).trans (this.trans ?_)
  rw [← (won E L kem F C Opens c d msg fits).2, moved_eq, ← Hop.Moment.tables.1 _ _ _ _ (Out.Joint Spot.Ans) Oracles.dist
    (laws Oracles.dist fun c : Spot L kem.CT => c.2.dist) Sum.inl (fun _ => id) _ Sum.inl_injective fun _ => PMF.map_id _]
  refine congrArg (fun p => (lazy _ p _ true).toReal) ((whole_after F C cell c d _ fun k x κ T => ?_).trans (whole_via F C call cell ..).symm)
  exact run_quiet F C _ (apart _ _) _ _ ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
theorem metIdeal : MetIdeal := fun E L kem few => by
  let F : Prims E L kem.CT :=
    ⟨fun | .inr (.committee _ _ r _) => fun _ => .ofNat 256 (r + 1) | _ => 0, fun _ x => x.dist.support_nonempty.some⟩
  refine ⟨F, fun h ek t => ?_⟩
  have kinds (x) (m : x ∈ (Trace.first ek t : Trace E L).hashed) : x = .inl (.sharing t.toPublished (L.t 0) (L.n 0)) ∧
      ((F.naming (title h t)).hash x 0).val = 0 ∨ ∃ r, x = .inr (roster ek r) ∧ ((F.naming (title h t)).hash x 0).val = r.val + 1 := by
    simp only [Trace.hashed, Trace.first, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_singleton] at m
    rcases m with ⟨_, rfl, rfl⟩ | ⟨_, ⟨_, ⟨r, -, rfl⟩, ⟨⟩⟩, rfl⟩
    exacts [.inl ⟨rfl, by cases h <;> rfl⟩, .inr ⟨r, rfl, Nat.mod_eq_of_lt (by omega)⟩]
  intro x m y n e
  rcases kinds x m with ⟨u, a⟩ | ⟨r, u, a⟩ <;> rcases kinds y n with ⟨v, b⟩ | ⟨r', v, b⟩ <;> rw [e] at a
  exacts [u.trans v.symm, by omega, by omega, by rw [u, v, show r = r' from Fin.ext (by omega)]]
end Graupel.Reshare.AfterKeygen.Control
