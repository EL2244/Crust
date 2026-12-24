import MoulinHelped.Probed.Light
import MoulinHelped.Probed.Proof.Algorithm
import MoulinHelped.Proof.LightSimulator.Top
/-! # The light simulator answers tests as the first one does -/
open Common.Hop MoulinMajority MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.Probed
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.KeyOnly
open MoulinHelped.LightSimulator hiding mode host simulator run_cut forging finding trimmed
open Shared.Gauss (Key)
open Common.Hop (tools)
open Quantum (Same)
open Common (lawWith_bind)
variable {G : Setup} {α β σ : Type} {g : (x : Call) → σ → PMF (x.Reply × σ)}

abbrev heavy (G : Setup) := modeProbed (G := G) Sim.hooks Sim.firstCommit
theorem test_or (x : Move G) : (∃ c r, x = .online (.peek c r)) ∨
    (∀ z, lightHost x z = LightSimulator.host x z) ∧ ∀ z, host (heavy G) x z = host (real G) x z := by
  cases x with
  | online y => cases y <;> first | exact .inr ⟨fun _ => rfl, fun _ => rfl⟩ | exact .inl ⟨_, _, rfl⟩
  | _ => exact .inr ⟨fun _ => rfl, fun _ => rfl⟩
theorem step' (hG : G.Ok) {w : World G} {Λ} (i : Inv w) (f : LightSimulator.Fair w Λ) (x : Move G) (z s) {V V' : x.Reply → GameState G → σ → PMF β} (H : Joins V V') :
    (Λ.bind fun L => (lawWith g (host (heavy G) x (retab w L, z)) s).bind fun r => V r.1.1 r.1.2 r.2) =
      (lawWith g (lightHost x (w, z)) s).bind fun r => V' r.1.1 r.1.2 r.2 := by
  rcases test_or x with ⟨c, r, rfl⟩ | ⟨e, e'⟩
  · refine (congrArg Λ.bind (funext fun L => host_law (μ := heavy G) (.online (.peek c r)) (retab w L) z s V)).trans ?_
    refine (quiet H (p' := (answer Task.plan (heavy G) (.online (.peek c r)) w).run z) (fun L _ => .of_eq ?_)
      (leaves_then (fun _ _ => by exact ⟨i, f⟩) (leaves_any _)) s).trans (host_law (μ := heavy G) (.online (.peek c r)) w z s V').symm
    simp only [answer, StateT.run_map, Functor.map_map]
    rfl
  · simp only [e, e']; exact LightSimulator.step hG i f x z s H
theorem served' (hG : G.Ok) (last : α → State G → OverIdeal β) (p : Prog (Move G) Move.Reply α) : Joins (α := Unit)
    (fun _ z s => lawWith g (p.serve (host (heavy G)) z >>= fun r => last r.1 r.2.2) s)
    fun _ z s => lawWith g (p.serve lightHost z >>= fun r => last r.1 r.2.2) s := by
  intro _ w z s Λ i f
  induction p generalizing w z s Λ with
  | ret a => exact PMF.bind_const Λ (lawWith g (last a z) s)
  | draw q k ih => exact (PMF.bind_comm ..).trans (congrArg _ (funext fun b => ih b w z s Λ i f))
  | ask x k ih =>
    have u (h : (x : Move G) → GameState G → OverIdeal (x.Reply × GameState G)) (z) :
        lawWith g ((Prog.ask x k).serve h z >>= fun r => last r.1 r.2.2) s =
          (lawWith g (h x z) s).bind fun r => lawWith g ((k r.1.1).serve h r.1.2 >>= fun r => last r.1 r.2.2) r.2 :=
      (congrArg (lawWith g · s) (LawfulMonad.bind_assoc (h x z) _ _)).trans (lawWith_bind ..)
    simp only [u]
    exact step' hG i f x z s (V := fun y z s => lawWith g ((k y).serve (host (heavy G)) z >>= fun r => last r.1 r.2.2) s)
      (V' := fun y z s => lawWith g ((k y).serve lightHost z >>= fun r => last r.1 r.2.2) s) fun y w z s Λ i f => ih y w z s Λ i f
theorem trimmed_same (hG : G.Ok) (all : Bool) (A : Adversary G Win) : Same ((lightTrimmed G all).run A ()) ((trimmedProbed G all).run A ()) := by
  have e (h : (x : Move G) → GameState G → OverIdeal (x.Reply × GameState G)) : ((A ()).serve (fun x z => lowered (h x z)) .init >>= fun r =>
      lowered (Sim.last (trim all r.1) r.2.2)) = lowered ((A ()).serve h .init >>= fun r => Sim.last (trim all r.1) r.2.2) := by
    rw [lowered_serve, lowered_bind]
  refine Same.aside _ ((Same.of_eq (e _)).trans (Same.trans (fun σ h s => ?_) (Same.of_eq (e _).symm)))
  rw [lowered_law, lowered_law]
  refine (served' hG (fun o => Sim.last (trim all o)) (A ()) () (GameState.init : GameState G).1 _ s (pure []) nofun ⟨fun L m => ?_, fun I j _ _ => ?_⟩).symm.trans (PMF.pure_bind ..)
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact ⟨rfl, fun _ _ _ _ _ => rfl⟩
  · exact ((PMF.pure_bind ([] : Tabs G) fun L => (unif (Table G)).map (put I j · L)).trans (PMF.map_const (unif (Table G)) [])).symm
theorem steps_light' (all : Bool) {c : Call ⊕ Empty → Bool} {A B w : ℕ} (ha : ∀ z, (c (.inl (.ora z))).toNat ≤ A)
    (hb : ∀ x, x.isOra = false → (c (.inl x)).toNat ≤ B) (hw : A * 1024 + 32 * B ≤ w) :
    (lightTrimmed G all).Steps Move.isOra c (fun z => z.1.Oks ∧ z.2.Tame) w := by
  have u := steps_simProbed (G := G) ha hb hw
  refine ⟨u.first, fun x s n hs => ?_, fun o => u.last _⟩
  rcases test_or x with ⟨_, _, rfl⟩ | ⟨e, -⟩
  · exact u.host _ s n hs
  · exact (congrArg (fun p : OverIdeal (x.Reply × GameState G) => Law.Spends c (lowered p) w fun y _ => y.2.1.Oks ∧ y.2.2.Tame) (e s)).mpr ((steps_light (G := G) ha hb hw).host x s n hs)
theorem leads_light' (all : Bool) : ShapedAbove (lightTrimmed G all) Move.isOra Call.isOra (fun _ => ()) (fun _ => True) id 1024 32 1 False := by
  refine ⟨ansSim, _, ⟨fun s x h => ?_, reads_sim.weigh⟩,
    steps_light' all (A := 1) (B := 0) (fun _ => le_rfl) (fun x h => by show (Call.isOra x).toNat ≤ 0; rw [h]; rfl) (by norm_num),
    steps_light' all (A := 0) (B := 1) (fun _ => le_of_eq rfl) (fun x _ => Bool.toNat_le _) (by norm_num), fun _ _ => trivial, False.elim⟩
  cases x with
  | online y => cases y <;> first | rfl | cases h
  | _ => cases h
theorem passes_light' (all : Bool) : KeyOnly.Forwards (lightTrimmed G all) Move.isOra Call.isOra := fun x s h => by
  rcases x with _ | _ | _ | _ | (z | _ | _ | _) <;> first | exact .inr ⟨.inl (.ora z), rfl, rfl, rfl⟩ | cases h
theorem light : Light := fun G all κ hG => by
  have same (A : Adversary G Win) (i) : Same ((lightTrimmed G all).run A i) ((simulatorProbed G).run (fun i => trim all <$> A i) i) :=
    run_trimmedProbed all A ▸ trimmed_same hG all A
  refine ⟨⟨fun A i => ?_, fun _ => rfl, ?_, ?_, ?_⟩, fun A i => ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [lightForging, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
    exact (run_same _ (run_same _ (run_same _ (same A))) i).trans (.of_eq (forger_eq ..))
  · exact joined κ (leads_light' all) (leads_for _) (made_solver (I' := (Key × Mat) × Vec 6 Fq) _ _ (·.1) (·.1.2) (·.2)) (fun _ => le_max_left ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))
  · exact KeyOnly.Forwards.comp (L := lightTrimmed G all) (passes_light' all) (.comp (passes_one _ κ) (.comp (L := coreFor _) (L' := solverFor _ _) (passes_core _) (passes_sis _)))
  · simp only [lightFinding, tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
    exact run_same _ (run_same _ (run_same _ (same A))) i
  · exact joined κ (leads_light' all) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl
  · exact kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind))
  · exact KeyOnly.Forwards.comp (L := lightTrimmed G all) (passes_light' all) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))
theorem lightAlgorithms : LightAlgorithms := fun G all κ ok => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  have : Nonempty Pair := ⟨0⟩
  obtain ⟨sm, -⟩ := KeyOnly.shapes G κ
  obtain ⟨⟨-, -, a, b, c⟩, -, -, a', b', c'⟩ := light G all κ ok
  exact ⟨Hop.Shaped.reduction a (fun _ => rfl) rfl b (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Common.Out) (.inr (.inr ⟨c, le_rfl⟩)),
    Hop.Shaped.reduction a' (fun _ => rfl) rfl b' (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Common.Out) (.inr (.inr ⟨c', le_rfl⟩))⟩
end MoulinHelped.Probed
