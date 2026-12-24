import Refine.Graupel.Proof.GameWin
import Refine.Graupel.Proof.TablesGraupel
/-! # The bound carries to the code -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset Function
  MeasureTheory

theorem calls_pure {Q α : Type} {R : Q → Type} (o : Q → Bool) (a : α) (m : ℕ) : (pure a : Prog Q R α).Calls o m := trivial
theorem calls_map_call {Q α : Type} {R : Q → Type} (o : Q → Bool) (x : Q) (f : R x → α) (m : ℕ) (h : (o x).toNat ≤ m) :
    (f <$> (call x : Prog Q R (R x))).Calls o m := Prog.Calls.map ⟨h, fun _ => trivial⟩

theorem Coupled.refl_support {α : Type} (p : PMF α) : Coupled (fun a b => a = b ∧ a ∈ p.support) 1 0 p p :=
  Coupled.of_joint (p.map fun a => (a, a)) (by rw [PMF.map_comp]; exact PMF.map_id p) (by rw [PMF.map_comp]; exact PMF.map_id p)
    fun c hc => by
      rw [PMF.support_map] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      exact ⟨rfl, ha⟩

namespace Deployment
variable (D : Deployment)
/-- The relay makes one call of the model's game for a call of the oracle, and none for another move. -/
theorem host_oracle_calls (x : D.Moves) (w : Record) : (D.host x w).Calls Move.isOracle (1 * (Move.isOracle x).toNat) := by
  cases x with
  | oracle z => exact calls_map_call _ _ _ _ (by simp [Move.isOracle])
  | corrupt i => exact calls_pure _ _ _
  | ideal _ y => exact y.elim
  | step i r x =>
    simp only [host]
    repeat' (first | exact calls_pure _ _ _ | exact calls_map_call _ _ _ _ (by simp [Move.isOracle]) | split)
/-- The relay makes at most one move of another kind for a move of another kind, and none for a call of the oracle. -/
theorem host_other_calls (x : D.Moves) (w : Record) :
    (D.host x w).Calls (!Move.isOracle ·) (1 * (!Move.isOracle x).toNat) := by
  cases x with
  | oracle z => exact calls_map_call _ _ _ _ (by simp [Move.isOracle])
  | corrupt i => exact calls_pure _ _ _
  | ideal _ y => exact y.elim
  | step i r x =>
    simp only [host]
    repeat' (first | exact calls_pure _ _ _ | exact calls_map_call _ _ _ _ (by simp [Move.isOracle]) | split)
variable (O : Table')
/-- A dealt key's secrets, and the first states of its parties. -/
theorem dealt_of {d : Table × (Party → State D.E)} (hd : d ∈ (Common.fixed O (deal D.F D.T D.N)).support) (i : Party) :
    D.Dealt O (d.2 i).secrets ∧ (d.2 i).secrets.id = i ∧ (d.2 i).run = (fun _ => .idle) ∧ (d.2 i).batch = (fun _ => none) ∧
      (d.2 i).secrets.table = d.1 ∧ (d.2 i).secrets.handle = D.F.hash (.sharing (d.2 i).secrets.table.toPublished D.T D.N) := by
  simp only [deal, keyGen, Common.Threshold.Witness.fixed_bind, PMF.mem_support_bind_iff] at hd
  obtain ⟨κ, h1, _, _, _, _, hdd⟩ := hd
  obtain ⟨ρ, _, seed, _, A', hA, h2⟩ := h1
  iterate 9 obtain ⟨_, _, h2⟩ := h2
  rw [fixed_pure, PMF.support_pure, Set.mem_singleton_iff] at h2 hdd
  rw [show Common.fixed O (call (Oracle.expandA ρ) : Prog Oracle Oracle.Ans _) = PMF.pure (O (.expandA ρ)) from rfl,
    PMF.support_pure, Set.mem_singleton_iff] at hA
  subst hdd h2 hA
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
/-- The first states of the two games. -/
theorem link_start {d : Table × (Party → State D.E)} (hd : ∀ i, D.Dealt O (d.2 i).secrets ∧ (d.2 i).secrets.id = i ∧
      (d.2 i).run = (fun _ => .idle) ∧ (d.2 i).batch = (fun _ => none) ∧ (d.2 i).secrets.table = d.1 ∧
      (d.2 i).secrets.handle = D.F.hash (.sharing (d.2 i).secrets.table.toPublished D.T D.N)) (C : Finset Party) :
    D.Link O ⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2 i).secrets, ()⟩
      ⟨fun i => (if i ∈ C then some (d.2 i) else none).isSome, [], fun _ _ => .idle, fun _ _ => none, D.file d.1⟩
      ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩ := by
  have hc : ∀ i, Log.Corrupt (S := D.schemeWith (D.codeStep O)) ⟨d.1, C.toList.map .corrupt⟩ i ↔ i ∈ C := fun i => by
    simp [Log.Corrupt]
  have hc' : ∀ i, Log.Corrupt (S := scheme D.F D.T D.N) ⟨d.1, C.toList.map .corrupt⟩ i ↔ i ∈ C := fun i => by
    simp [Log.Corrupt]
  have hs : ∀ i r c, ¬ Log.Started (S := D.schemeWith (D.codeStep O)) ⟨d.1, C.toList.map .corrupt⟩ i r c := by
    simp [Log.Started]
  have hs' : ∀ i r c, ¬ Log.Started (S := scheme D.F D.T D.N) ⟨d.1, C.toList.map .corrupt⟩ i r c := by
    simp [Log.Started]
  have hn : ∀ i r y, ¬ Log.Noted (S := D.schemeWith (D.codeStep O)) ⟨d.1, C.toList.map .corrupt⟩ i r y := by
    simp [Log.Noted]
  have hn' : ∀ i r y, ¬ Log.Noted (S := scheme D.F D.T D.N) ⟨d.1, C.toList.map .corrupt⟩ i r y := by
    simp [Log.Noted]
  refine ⟨rfl, fun i => ?_, fun i => ?_, ?_, ?_, ?_, fun i r => ?_, fun i r c h => (hs' i r c h).elim,
    fun i r c h => (hs i r c h).elim, fun i r y => ?_, fun i r y h => (hn i r y h).elim, fun i _ => ?_,
    fun i r o y h => by simp at h, fun i r v y h => by simp at h, fun i r o y v y' h => by simp at h,
    fun i => by rw [(hd i).2.2.2.2.1]⟩
  · rw [hc]; by_cases h : i ∈ C <;> simp [h]
  · rw [hc']; by_cases h : i ∈ C <;> simp [h]
  · simp [commandsOf]
  · simp [Capped]
  · simp [commandsOf]
  · simp [hs, hs']
  · simp [hn, hn']
  · obtain ⟨hdl, hid, hrun, hbatch, -, hh⟩ := hd i
    refine ⟨rfl, hdl, ⟨fun hi => ⟨_, if_pos hi, D.stored O _ hdl.T hdl.N hi hdl.A hh⟩, fun hi => if_neg (not_lt.2 hi)⟩, rfl, rfl, fun r _ => ⟨rfl, by simp [hrun], rfl⟩, fun r hi => ?_, fun _ => ⟨fun r => ⟨rfl, rfl⟩,
      fun rid => ⟨rfl, by simp [hbatch]⟩⟩, fun rid => by simp [hbatch, machine], fun rid b hb => by simp [machine] at hb,
      fun rid t ht => by simp at ht, fun r rid hr => by simp [Phase.holds] at hr, fun rid hb => by simp [machine] at hb,
      fun r r' rid hr => by simp [Phase.holds] at hr⟩
    simp only [machine, HeldRel]
theorem link_first {d : Table × (Party → State D.E)} (hd : d ∈ (Common.fixed O (deal D.F D.T D.N)).support) (C : Finset Party) :
    D.Link O ⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2 i).secrets, ()⟩
      ⟨fun i => (if i ∈ C then some (d.2 i) else none).isSome, [], fun _ _ => .idle, fun _ _ => none, D.file d.1⟩
      ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩ := D.link_start O (D.dealt_of O hd) C
/-- **At a fixed table** the forgery on the crate's calls is no likelier than the relayed one on the model's steps. -/
theorem forge_le (h : Parties) (moment : Moment) (C : Finset Party) (A : D.Attacker) :
    D.forgeAt moment C A O ≤ (model D.F D.T D.N).adv (.fixed O) C (_root_.Graupel.goal D.F D.T D.N moment) (D.relay A) := by
  unfold forgeAt Model.adv Env.Pr
  simp only []
  rw [Env.law_fixed, Env.law_fixed]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [← mean_ind_true, ← mean_ind_true]
  suffices c : Coupled (fun a b : Prop => a → b) 1 0 (Common.fixed O ((D.modelWith (D.codeStep O)).game C
      (D.goal (D.codeStep O) moment) fun v => (A v).via (D.pass (D.codeStep O))))
      (Common.fixed O ((model D.F D.T D.N).game C (_root_.Graupel.goal D.F D.T D.N moment) (D.relay A))) by
    simpa using c (fun a => ind a) (fun b => ind b) (fun a => ind_le_one a) fun a b r => by
      by_cases ha : a
      · simp [ind, ha, r ha]
      · simp [ind, ha]
  let vC (d : Table × (Party → State D.E)) : Table × (Party → Option D.Machine) :=
    (d.1, fun i => if i ∈ C then some (D.machine (d.2 i).secrets) else none)
  let serveC (d : Table × (Party → State D.E)) := ((A (vC d)).via (D.pass (D.codeStep O))).serve
    (D.modelWith (D.codeStep O)).answer ⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2 i).secrets, ()⟩
  let serveM (d : Table × (Party → State D.E)) := (D.relay A (d.1, fun i => if i ∈ C then some (d.2 i) else none)).serve
    (model D.F D.T D.N).answer ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩
  have eC : Common.fixed O ((D.modelWith (D.codeStep O)).game C (D.goal (D.codeStep O) moment)
      fun v => (A v).via (D.pass (D.codeStep O))) = (Common.fixed O (deal D.F D.T D.N)).bind fun d =>
        (Common.fixed O (serveC d)).bind fun r => Common.fixed O ((D.goal (D.codeStep O) moment) r.1 r.2) := by
    simp only [Model.game, Model.play, Common.Threshold.Witness.fixed_bind, fixed_map', PMF.bind_map, PMF.bind_bind]
    rfl
  have eM : Common.fixed O ((model D.F D.T D.N).game C (_root_.Graupel.goal D.F D.T D.N moment) (D.relay A)) =
      (Common.fixed O (deal D.F D.T D.N)).bind fun d =>
        (Common.fixed O (serveM d)).bind fun r => Common.fixed O ((_root_.Graupel.goal D.F D.T D.N moment) r.1 r.2) := by
    simp only [Model.game, Model.play, Common.Threshold.Witness.fixed_bind, PMF.bind_bind]
    rw [show (scheme D.F D.T D.N).setup = (fun d => (d.1, d.2, ())) <$> deal D.F D.T D.N from rfl]
    refine (congrArg (fun p => PMF.bind p _) (fixed_map' O _ _)).trans ?_
    refine (PMF.bind_map (Common.fixed O (deal D.F D.T D.N))
      (fun d => ((d.1, d.2, ()) : Table × (Party → State D.E) × (scheme D.F D.T D.N).Shared)) _).trans ?_
    congr 1; funext d
    simp only [Function.comp, serveM]
  rw [eC, eM]
  suffices H : ∀ d ∈ (Common.fixed O (deal D.F D.T D.N)).support, Coupled (fun a b : Prop => a → b) 1 0
      ((Common.fixed O (serveC d)).bind fun r => Common.fixed O ((D.goal (D.codeStep O) moment) r.1 r.2))
      ((Common.fixed O (serveM d)).bind fun r => Common.fixed O ((_root_.Graupel.goal D.F D.T D.N moment) r.1 r.2)) by
    have := (Coupled.refl_support (Common.fixed O (deal D.F D.T D.N))).bind (Rel₂ := fun a b : Prop => a → b)
      (k₂ := 1) (ε₂ := 0)
      (f := fun d => (Common.fixed O (serveC d)).bind fun r => Common.fixed O ((D.goal (D.codeStep O) moment) r.1 r.2))
      (f' := fun d => (Common.fixed O (serveM d)).bind fun r => Common.fixed O ((_root_.Graupel.goal D.F D.T D.N moment) r.1 r.2))
      fun d d' hdd => hdd.1 ▸ H d hdd.2
    simpa using this
  intro d hd
  have hserve : Coupled (fun r r' => r.1 = r'.1 ∧ ∃ w, D.Link O r.2 w r'.2) 1 0
      (Common.fixed O (serveC d)) (Common.fixed O (serveM d)) := by
    have eCs : Common.fixed O (serveC d) = lawWith (D.hostC O) (A (vC d))
        ⟨⟨d.1, C.toList.map .corrupt⟩, fun i => D.machine (d.2 i).secrets, ()⟩ := by
      simp only [serveC, serve_via]; exact fixed_serve O _ _ _
    have eMs : Common.fixed O (serveM d) = (lawWith (D.hostM O) (A (vC d))
        (⟨fun i => (if i ∈ C then some (d.2 i) else none).isSome, [], fun _ _ => .idle, fun _ _ => none, D.file d.1⟩,
          ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩)).map fun r => (r.1, r.2.2) := by
      simp only [serveM, relay, serve_map, serve_serve_pair]
      rw [fixed_map', fixed_map', fixed_serve, PMF.map_comp]
      congr 2
      refine congrArg A (Prod.ext rfl (funext fun i => ?_))
      show Option.map _ (if i ∈ C then _ else _) = if i ∈ C then _ else _
      by_cases hi : i ∈ C
      · rw [if_pos hi, if_pos hi]; rfl
      · rw [if_neg hi, if_neg hi]; rfl
    rw [eCs, eMs, ← PMF.map_id (lawWith (D.hostC O) _ _)]
    refine Coupled.map ((D.run_coupled O h _ _ _ _ (D.link_first O hd C)).mono (fun a b x => ?_) le_rfl le_rfl)
    obtain ⟨x1, _, x2⟩ := x
    exact ⟨x1, _, x2⟩
  have := hserve.bind (Rel₂ := fun a b : Prop => a → b) (k₂ := 1) (ε₂ := 0)
    (f := fun r => Common.fixed O ((D.goal (D.codeStep O) moment) r.1 r.2))
    (f' := fun r => Common.fixed O ((_root_.Graupel.goal D.F D.T D.N moment) r.1 r.2)) fun r r' hr => by
    obtain ⟨e1, w, hl⟩ := hr
    simp only [e1]
    exact D.win_coupled O moment r'.1 r.2 w r'.2 hl
  simpa using this
end Deployment

theorem carried_of (h : Parties) : Carried := by
  intro D moment C A
  refine ⟨fun O => D.forge_le O h moment C A, measurable_pr_oracle _, integral_pr_oracle _, fun n hA v => ?_, fun m hA v => ?_⟩
  · exact Prog.Calls.map (by simpa using Prog.Calls.serve (D.host_oracle_calls) (hA _) _)
  · exact Prog.Calls.map (by simpa using Prog.Calls.serve (D.host_other_calls) (hA _) _)
end Refine.Graupel
