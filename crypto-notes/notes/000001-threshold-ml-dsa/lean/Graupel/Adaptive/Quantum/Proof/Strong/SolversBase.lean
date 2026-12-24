import Graupel.Adaptive.Quantum.Proof.Strong.Count
/-! # The strong forms under adaptive corruption: the weight of the calls of the layers -/
noncomputable section
namespace Graupel.Adaptive.Strong.Count
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof Graupel.Proof.Hops.Tool
open Common (Layer Nothing Sends onBelow)
open Graupel.Proof.Whole (Pays byMark sided costs_add costs_call costs_map costs_via costs_of_calls)
open Graupel.Proof.Sign (planted_counts marking_use Tries)
open Graupel.Release (recorded recorded_profile recorded_own)
open Graupel.Release.Marks (Points calls_beaten)

section
variable {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {L : Layer I R α I' R' α'}
  {L' : Layer I' R' α' I'' R'' α''} {w : Q → ℕ} {u : Q' → ℕ} {u' : Q'' → ℕ} {e a a' b b' : ℕ} {Inv : L.σ → Prop} {Inv' : L'.σ → Prop}
  {φ : L.σ → ℕ} {φ' : L'.σ → ℕ}
/-- Two funded layers, where the last step of the upper one makes no call. -/
theorem funded_comp (h : Funded L w (sided u e) Inv φ a b) (h' : Funded L' u (sided u' e) Inv' φ' a' b') (idle : ∀ y s, ∃ z, L.last y s = pure z) :
    Funded (L.comp L') w (sided u' e) (fun s => Inv s.1 ∧ Inv' s.2) (fun s => φ s.1 + φ' s.2) (a' + a) b' := by
  refine ⟨fun i k => (spent_right (add_assoc a' a k ▸ h'.first i (a + k))).bind fun y j v => Spent.map
      ((h'.inner (d := 0) (h.first y.1 k) v.1 (by have := v.2; omega)).mono fun r j ⟨n, c, hr, lj⟩ => ⟨⟨c.1, hr⟩, by have := c.2; dsimp only; omega⟩),
    fun x ⟨s, t⟩ k n v l => Spent.map ((h'.inner (d := 0) (h.host x s k (n - φ' t) v.1 (by dsimp only at l; omega)) v.2
      (by dsimp only at l ⊢; omega)).mono fun r j ⟨n, c, hr, lj⟩ => ⟨⟨c.1, hr⟩, by have := c.2; dsimp only; omega⟩), fun y ⟨s, t⟩ v => ?_⟩
  obtain ⟨z, e⟩ := idle y s
  show Whole.Costs _ ((L.last y s).serve _ t >>= _) _
  rw [e]
  exact Spent.costs (P := fun _ _ => True) (spent_right (spent_of (h'.last z t v.2) (leaves_true _) le_rfl fun _ _ _ _ => trivial))
variable {β β' ν : Type} {start : ν} {next : (x : Q) → L.σ → R x × L.σ → ν → ν} {last : β → L.σ → ν → Prog (Q' ⊕ L.Z) (Two R' L.V) β'}
theorem pays_recorded (h : Pays L u e w a b) (l : ∀ y s n, Whole.Costs (sided u e) (last y s n) b') :
    Pays (recorded L start next last) u e w a b' := ⟨fun i => costs_map (h.first i), fun x s => costs_map (h.host x s.1), fun _ _ => l ..⟩
end
section
variable {Z γ ρ β κ σ α δ I I' Q' : Type} {V : Z → Type} {R' : Q' → Type} {C : Sign.Caps}
  {L : Layer I (Signer.Call.Reply (γ := γ) C V ρ) Sign.Output I' R' α} {view : L.σ → Signer.State κ β σ} {key : κ → PK}
  {last : Sign.Output → L.σ → Points → Prog (Q' ⊕ L.Z) (Two R' L.V) δ} {o' : Q' → Bool}
theorem pointed_profile {c} (h : L.Profile Signer.Call.isOra o' c) : (pointed L view key last).Profile Signer.Call.isOra o' c :=
  recorded_profile h fun x _ _ _ hx => by cases x <;> first | rfl | cases hx
end

/-! ## The layers above the ideal signer -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
theorem funded_front (d g e : ℕ) {w : Wide.Call E → ℕ} (l : ∀ x, w x ≤ byMark Wide.Call.isOra d g x) :
    Funded (front F T N) (moves F T N d (16384 * d + 967866 * g)) (sided w e) (·.Named)
      (fun s => potential d g s.log.Corrupt s.notes 0) (3 * d) 0 := by
  have le (y : Wide.Call E ⊕ Empty) : sided w e y ≤ wideRate d g y := by
    rcases y with x | z; exacts [l x, z.elim]
  have one (z : Query) : Whole.Costs (sided w e) (Falls.wide (E := E) (.ora z)) d := costs_call _ (l _)
  refine ⟨fun i k => spent_of (c := 3 * d) (L := fun y : Given E × Falls.Holding F T N =>
      y.2.Named ∧ y.2.notes = ⟨fun _ _ => none, fun _ => [], [], []⟩) (Whole.costs_le (one _) (fun _ => costs_add (one _) fun _ =>
        costs_add (m := 0) (one _) fun _ => trivial) (by omega)) (fun _ _ _ => ⟨fun _ => rfl, rfl⟩) (Nat.le_add_right ..) fun y j h u => ⟨h.1, ?_⟩,
    fun x s k n v r => ?_, fun _ _ _ => trivial⟩
  · simp only [potential, h.2, Notes.due, Notes.load, List.length_nil, ite_self, sum_const_zero, add_zero, mul_zero, zero_mul]
    omega
  by_cases hx : x.isOracle
  · rcases x with z | _ | _ | _ <;> try cases hx
    have : potential d g s.log.Corrupt s.notes 0 + k + d ≤ n := r
    exact Spent.map (spent_of (one z) (leaves_true _) (by omega) fun _ _ _ _ => ⟨v, by dsimp only; omega⟩)
  · obtain ⟨c, a, b, f⟩ := priced_fronting (d := d) (g := g) x s 0 hx v
    have r' : potential d g s.log.Corrupt s.notes 0 + k + (16384 * d + 967866 * g) ≤ n := by
      rwa [moves, byMark, if_neg hx] at r
    have up : potential d g s.log.Corrupt s.notes (0 + 1) ≤ potential d g s.log.Corrupt s.notes 0 + (16384 * d + 967866 * g) := by
      have w : spare s.log.Corrupt ≤ 128 := (card_le_univ _).trans (by simp)
      have := Nat.mul_le_mul_right (7505 * g) w
      unfold potential
      nlinarith
    exact spent_of (b.weaken le le_rfl) f (by omega) fun r j u q => ⟨u.1, by have := u.2; omega⟩
/-- The weight of a move that is no oracle call, where a message to the ideal signer weighs g and a private call 1. -/
def perMove (g : ℕ) : ℕ := 16384 * 2 + 967866 * (142 + 3 * g + 17665 * 1)
theorem funded_central (g : ℕ) : ∃ Inv φ, Funded (Steady.Solver.central F T N) (moves F T N 2 (perMove g))
    (sided (Signer.Call.rate 1 0 g) 1) Inv φ 12 0 :=
  ⟨_, _, funded_comp (funded_comp (funded_front F T N 2 (142 + 3 * g + 17665 * 1) 1
    (w := Wide.Steady.rate 1 1 (35 * 1 + g + 128 * 0) 1) fun x => by unfold Wide.Steady.rate byMark; split_ifs <;> omega)
    (Wide.Steady.funded_imitate F T N) fun _ _ => ⟨_, rfl⟩) (Sums.Steady.funded_toSign E T 1 0 g 1) fun _ _ => ⟨_, rfl⟩⟩
theorem funded_tableless (g : ℕ) : ∃ Inv φ, Funded (Steady.Solver.tableless F T N) (moves F T N 2 (perMove g))
    (sided (Signer.Call.rate 1 0 g) 1) Inv φ 12 0 :=
  let ⟨_, _, h⟩ := funded_central F T N g
  ⟨_, _, funded_comp h (Signer.pays_core caps engine 1 0 g 1 le_rfl).funded fun _ _ => ⟨_, rfl⟩⟩
theorem funded_fresh (g : ℕ) : ∃ Inv φ, Funded (Steady.Solver.freshBlocks F T N) (moves F T N 2 (perMove g))
    (sided (Signer.Call.rate 1 0 g) 1) Inv φ 12 0 :=
  let ⟨_, _, h⟩ := funded_tableless F T N g
  ⟨_, _, funded_comp h (Signer.pays_inner caps 1 0 g 1 le_rfl).funded fun _ _ => ⟨_, rfl⟩⟩

/-! ## The layers that play the ideal signer -/
section
variable {Q : Type} {R : Q → Type} (rows : Sign.Holder → Prog Q R (Sign.Rowed engine))
/-- The signing steps on a table from below, with the record. -/
abbrev tabling := pointed (κ := Sign.Plant engine × Sign.Holder × GeneratorSeed) (Signer.tabled caps engine true rows) id (·.2.1.pk)
  fun o (s : Signer.State ..) n => n.beaten ((Sign.planted caps engine s.1).hash s.2.1.2) s.1.2.1.pk o
theorem pays_tabling : Pays (tabling rows) (fun _ => 0) 1 (Signer.Call.rate 1 0 133) 0 6 :=
  pays_recorded (Signer.pays_tabled caps engine true rows) fun o s n => Signer.private_costs
    (calls_beaten n _ ((planted_counts (R := R) caps engine _ 1 (fun _ => le_rfl) s.1).hash _) o) le_rfl
theorem sends_tabling (one : ∀ k, Law.Calls (fun _ => true) (rows k) 1) (B) : Sends (fun _ => false) ((tabling rows).run B) 1 := by
  have b := planted_counts (R := R) caps engine (onBelow fun _ => !false) 0 fun _ => le_rfl
  have round (D stage x s) : Law.Calls (onBelow fun _ => !false) ((Signer.real caps engine (R := Two R (Sign.Top.Ans engine))
      (fun z => call (Sum.inr (Sum.inl (Sum.inl z)))) D).serve stage x s) 0 := by
    refine Signer.calls_real engine (fun z => ?_) ..; exact ⟨le_rfl, fun _ => trivial⟩
  refine Pass.sends_layer (pointed_profile (Signer.tabled_profile caps engine true rows)) (recorded_own
    (L := Signer.tabled caps engine true rows) (fun _ => 0) (fun i => Law.spends_of_calls (n := 1 * 1) ?_ le_rfl fun _ _ _ => Nat.zero_le _)
    (fun x s k hx _ => Law.spends_of_calls (k := 0) ?_ k.zero_le fun _ m _ => m.zero_le)
    (fun o s n => calls_beaten (d := 0) n _ ((b s.1).hash _) o) B)
  · exact Sign.drawn fun _ => Sign.drawn fun k => calls_le (m := 0) (calls_via (k := 1) (one k) fun _ => calls_one _) (fun _ => trivial) le_rfl
  · rcases x with _ | x | x | x
    · exact (hx rfl).elim
    · exact Law.calls_map.2 (Law.calls_map.2 ((b s.1).serve s.1.2.1.pk (.more x) nofun s.2.1))
    · exact Law.calls_map.2 (Law.calls_map.2 ((b s.1).serve s.1.2.1.pk (.use (.moment x)) nofun s.2.1))
    · exact Law.calls_map.2 (Law.calls_map.2 (round ..))
end
theorem opening_asks (B) : Asks (toOpening.run B ()) 1 := by
  refine sends_tabling _ ?_ B ()
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks (B) : Asks (toCircular.run B ()) 1 := by
  refine sends_tabling _ ?_ B ()
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
theorem pays_blocks : Pays toBlocks (fun _ => 0) 1 (Signer.Call.rate 1 0 133) 0 6 := by
  unfold toBlocks pointed
  refine pays_recorded (Signer.pays_blocks caps engine true) fun o s n => Signer.private_costs (n := 6 * 1) ?_ le_rfl
  exact calls_beaten n _ ((marking_use caps engine (fun _ => call ()) _ 1 (fun _ => le_rfl) s.1).hash s.2.1.2) o
theorem blocks_asks (B) : Asks (toBlocks.run B ()) (2 ^ 64) := by
  have old (y : Sign.Call Sign.Mid Sign.Batch) (hy : ¬ y.isOra) (s : Signer.State (Sign.Holder × GeneratorSeed) engine.Block Sign.Marks) (k)
      (l : caps.blocks - s.2.1.1.blocks.length ≤ k) := Law.spends_map.1 (Two.Sign.marking_step caps engine
    (R := fun _ : Unit => Streams × engine.Block) (fun _ => call ()) (onBelow fun _ => !false) 0 (1 * 1) k (fun _ => le_rfl)
    (fun K => calls_via (c := fun _ => true) (k := 1) (calls_one _) fun _ => calls_one _) y hy (s.1, s.2.1)
    (fun s j => caps.blocks - s.2.1.blocks.length ≤ j) ⟨Nat.zero_le _, fun s' _ a _ i => by rw [a]; dsimp only; omega⟩
    fun n room => ⟨by dsimp only at room; omega, fun s' _ a _ i => by rw [a]; dsimp only at room ⊢; omega⟩)
  have round (D stage x s) : Law.Calls (onBelow fun _ => !false) ((Signer.real caps engine
      (R := Two (fun _ : Unit => Streams × engine.Block) Sign.Mid.Ans) (fun z => call (Sum.inr (Sum.inl z))) D).serve stage x s) 0 := by
    refine Signer.calls_real engine (fun z => ?_) ..; exact ⟨le_rfl, fun _ => trivial⟩
  refine Pass.sends_layer (m := caps.blocks) (pointed_profile (Signer.blocks_profile caps engine true)) (recorded_own
    (L := Signer.toBlocks caps engine true) (fun s => caps.blocks - s.2.1.1.blocks.length) (fun _ _ _ _ _ => le_rfl) (fun x s k hx l => ?_)
    (fun o s n => Law.calls_mono (calls_beaten n _ ((marking_use caps engine (fun _ => call ()) _ 0 (fun _ => le_rfl) s.1).hash s.2.1.2) o)
      (Nat.zero_le _)) B) ()
  rcases x with _ | x | x | x
  · exact (hx rfl).elim
  · exact Law.spends_map.2 (Law.spends_map.2 (old (.more x) nofun s k l))
  · exact Law.spends_map.2 (Law.spends_map.2 (old (.use (.moment x)) nofun s k l))
  · exact Law.spends_map.2 (Law.spends_map.2 (Law.spends_of_calls (round ..) k.zero_le fun _ _ i => l.trans i))
theorem pays_lock : Pays toLock (byMark Centre.Call.isOracle 1 16) 1 (Signer.Call.rate 1 0 144) 0 6 := by
  have u (z) : Law.Calls (onBelow Centre.Call.isOracle) (Signer.below caps engine z) 1 := calls_one _
  have u' (z) : Law.Calls (!onBelow Centre.Call.isOracle ·) (Signer.below caps engine z) 0 := calls_call _ le_rfl
  unfold toLock pointed
  refine pays_recorded (Signer.pays_lock caps engine true) fun o s n => ?_
  exact (costs_of_two (a := 1) (b := 16)
    (calls_beaten (d := 1) n _ (Sign.Boxed.calls_read s.2.1.2 u) o) (calls_beaten (d := 0) n _ (Sign.Boxed.calls_read s.2.1.2 u') o)).weaken
      (by rintro (x | ⟨⟨⟩⟩); exact le_rfl) le_rfl
theorem profile_forger : (Release.Marks.toForger caps engine).Profile Sign.Call.isOra (fun _ => true) (max · 1) :=
  Solver.shaped_profile (Release.Marks.forger_shaped caps engine)
theorem funded_forger : ∃ Inv, Funded (Release.Marks.toForger caps engine) (byMark Sign.Call.isOra 1 66)
    (sided (byMark (fun _ => true) 1 0) 1) Inv (fun _ => 0) 66 66 :=
  ⟨_, funded_steps profile_forger le_rfl le_rfl (Release.Marks.forger_shaped caps engine).2⟩
section
variable {I Q α : Type} {R : Q → Type} {L : Layer I R α Sign.Given (Signer.InReply caps) Sign.Output} {o : Q → Bool} {A : I → Prog Q R α} {n : ℕ}
theorem owns_forger (h : Owns L o (sided (Signer.Call.rate 1 0 67) 1) A n) : ((L.comp (Signer.late caps engine)).comp
    (Release.Marks.toForger caps engine)).Own o (Solver.oracles fun _ => true) A (n + 132) :=
  let ⟨_, c⟩ := funded_forger
  ((h.comp (Signer.pays_late caps engine 1 0 66 1).funded).comp c).own (by rintro (_ | _) <;> rfl) (by omega)
set_option exponentiation.threshold 600 in
theorem owns_lock (m) (h : Owns L o (sided (Signer.Call.rate 1 0 144) 1) A n) :
    ((L.comp toLock).comp (Centre.reduction (Sign.setup caps engine) m)).Own o (Solver.oracles fun _ => false) A (n + 38) :=
  let ⟨_, c⟩ := Signer.funded_centre caps engine m
  ((h.comp pays_lock.funded).comp c).own (by rintro (_ | _) <;> rfl) (by omega)
theorem profile_lock : toLock.Profile Signer.Call.isOra Centre.Call.isOracle id := pointed_profile (Signer.profile_lock caps engine true)
end

/-! ## The reduction to MSIS -/
theorem costs_answer {d : ℕ} (x : Move (scheme F T N)) (g) : Whole.Costs (fun _ => d) ((model F T N).answer x g) (moves F T N d (16384 * d) x) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · exact costs_map (costs_call _ le_rfl)
  · rw [Model.answer]
    refine Whole.costs_ite (fun _ => Whole.costs_drawn fun c => Whole.costs_then (Whole.costs_serve (w := sided (fun _ => d) 0) ?_
      (costs_via (w := fun _ => d) (fun _ => costs_call _ le_rfl) (Whole.costs_elim (by exact trivial) fun y => costs_map (costs_via
        (w := callRate d d) ?_ (rated_step' ..)))) _) le_rfl) trivial
    · rintro (z | z) s
      exacts [costs_map (costs_call _ le_rfl), z.elim]
    · rintro (z | x | ⟨j, x⟩)
      exacts [costs_call _ le_rfl, trivial, costs_call _ le_rfl]
  · trivial
  · exact x.elim
theorem planted_costs {w : Bytes → ℕ} {e : ℕ} (a) (z : Query) : Whole.Costs (sided w e) (planted a z) e := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
  case inl.expandA => simp only [planted]; split_ifs; exacts [trivial, costs_call _ le_rfl]
  all_goals exact costs_call _ le_rfl
theorem pays_toMsis (n) {w : Bytes → ℕ} {e : ℕ} : Pays (toMsis F T N n) w e (moves F T N e (16384 * e)) (e * 3) (e * (7 * 1 * n)) :=
  ⟨fun a => costs_map (costs_via (w := fun _ => e) (fun _ => planted_costs a _) (costs_of_calls (c := fun _ => true)
    (fun _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => (mul_one e).ge)), fun x s => costs_map (costs_via (planted_costs s.1) (costs_answer F T N x s.2)),
    fun _ s => costs_map (OneMore.Solver.costs_marked n (fun _ => planted_costs s.1 _) ..)⟩
theorem profile_toMsis (n) : (toMsis F T N n).Profile Move.isOracle (fun _ => false) fun _ => 1 := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  refine ⟨planted s.1 z, by simp only [toMsis, Model.answer, Hop.via_map, Functor.map_map, Sign.Table.via_call]; rfl, fun _ => ?_⟩
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _
  case inl.expandA => simp only [planted]; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Adaptive.Strong.Count
