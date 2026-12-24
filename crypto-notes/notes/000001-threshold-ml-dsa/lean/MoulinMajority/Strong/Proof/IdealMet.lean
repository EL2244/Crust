import MoulinMajority.Strong.Proof.IdealWitness
/-! # The premises of the bounds at the ideal signer can be met -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Output Finds Stage verdict)
open scoped ENNReal
open IdealSigner (Call)
open Moulin.Proof.Chain (few table table_mem table_h full pk0 serve_map' blank)
open Shared.Gauss.Live (mem_bind mem_pure mem_map mem_lazy Goes Play script onGame fixed_lower)
open Shared.Gauss.Top (wins_by script_calls)
open MoulinMajority.Strong.Ideal
attribute [local irreducible] least sampleInBall first points logRatio Coin.gn each pickOffset
def none0 : Caps := ⟨1, 0, 1, 1⟩
theorem key0 (cls) : (some 0, [blank cls]) ∈ (fixed table (IdealSigner.answer none0 (IdealSigner.step none0) (.key cls) [])).support := answer_key cls
theorem does0 {x k v k'} (h : Does none0 x k v k') :
    (some v, [k']) ∈ (fixed table (IdealSigner.answer none0 (IdealSigner.step none0) (.under 0 x) [k])).support :=
  Shared.Gauss.Live.mem_map (fun | some r => (some r.1, [k].set 0 r.2) | none => (none, [k])) h
theorem low {x l rel r} (h : r ∈ (fixed table (IdealSigner.answer none0 (IdealSigner.step none0) x l)).support) :
    (r.1, r.2, shown l x r.1 ++ rel) ∈ (fixed (onGame table) ((idealGame none0).host x (l, rel))).support :=
  fixed_lower table _ ▸ Shared.Gauss.Live.mem_map (fun y => (y.1, y.2, shown l x y.1 ++ rel)) h
theorem met : ∃ B n M, Sizes none0 M ∧ n ≤ 2 ^ 260 ∧ (∀ i, Law.Calls Call.isOra (B i) n) ∧ Common.Sends Call.isOra B M ∧
    0 < (idealGame none0).chance B := by
  have go : ∃ k, Goes (onGame table) (idealGame none0).host ([], []) opening ([k], []) ∧ k.live = some (pk0, 0) :=
    ⟨_, .cons (low (key0 _)) (.cons (low (does0 (does_move1 ⟨rfl, Nat.zero_le _, .inl rfl⟩)))
      (.cons (low (does0 (does_omega rfl))) (.cons (low (does0 (does_opens rfl rfl rfl))) (.nil _)))), rfl⟩
  obtain ⟨k, go, e⟩ := go
  let o : ℕ × Many := (0, [], [⟨take 48 full, 0, fun _ => false⟩])
  refine ⟨fun _ => (fun _ => o) <$> script opening, opening.length, opening.length, ⟨rfl, by decide, by decide, by simp [opening]⟩, by simp [opening]; omega,
    fun _ => script_calls _ o _, fun _ => script_calls _ o _, ?_⟩
  refine wins_by (idealGame none0) table table_mem o (y := ((), ([], []))) (Shared.Gauss.Live.mem_pure _ _) go (fixed_lower table _ ▸ ?_)
  simp only [o, Option.elim, List.getElem?_cons_zero, Option.bind_some, e]
  have r (y) : fixed table (call (Box.Ora.h y) : Box.X Out) = .pure full := congrArg PMF.pure (table_h y)
  rw [fixed_outnumber (H := fun _ => full) r, decide_eq_true]
  · exact (PMF.mem_support_pure_iff ..).2 rfl
  refine ⟨?_, List.nodup_singleton _, by simp⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  unfold okAt; generalize take 48 full = c
  exact ⟨⟨by simp [size, centred], rfl⟩, by simp [KeyOnly.weight]⟩
open Moulin.Proof.Chain (offset mu0 gv0 wide) in
def whole : Play Call.Reply := opening ++ [⟨.under 0 (.use (.block 0 fun _ => offset)), some fun i => (Reduction.tries0 Class.c32.row i).e⟩,
  ⟨.under 0 (.use (.commit 0 0 [] 0)), some 0⟩, ⟨.under 0 (.use (.test 0 0 0)), some gv0⟩, ⟨.under 0 (.use (.release 0 0)), some (some 0)⟩]
theorem step_then {s : Listed} {x r s' l} {P : Listed → Prop} (h : (r, s') ∈ (fixed (onGame table) ((idealGame none0).host x s)).support)
    (h' : ∃ s'', Goes (onGame table) (idealGame none0).host s' l s'' ∧ P s'') :
    ∃ s'', Goes (onGame table) (idealGame none0).host s (⟨x, r⟩ :: l) s'' ∧ P s'' := let ⟨s'', u, v⟩ := h'; ⟨s'', .cons h u, v⟩
theorem then_does {x k v k' rel l} {P : Listed → Prop} (h : Does none0 x k v k')
    (h' : ∃ s'', Goes (onGame table) (idealGame none0).host (([k'], shown [k] (.under 0 x) (some v) ++ rel) : Listed) l s'' ∧ P s'') :
    ∃ s'', Goes (onGame table) (idealGame none0).host (([k], rel) : Listed) (⟨.under 0 x, some v⟩ :: l) s'' ∧ P s'' :=
  step_then (low (does0 h)) h'
theorem goes_whole : ∃ k, Goes (onGame table) (idealGame none0).host ([], []) whole ([k], [(0, Chain.mu0)]) ∧ k.live = some (pk0, 0) := by
  suffices h : ∃ s : Listed, Goes (onGame table) (idealGame none0).host (([], []) : Listed) whole s ∧
      ∃ k, s = ([k], [(0, Chain.mu0)]) ∧ k.live = some (pk0, 0) by
    obtain ⟨_, go, k, rfl, e⟩ := h; exact ⟨k, go, e⟩
  simp only [whole, opening, List.cons_append, List.nil_append]
  refine step_then (s' := (([blank .c32], []) : Listed)) (low (key0 _)) ?_
  refine then_does (does_move1 ⟨rfl, Nat.zero_le _, .inl rfl⟩) ?_
  refine then_does (does_omega rfl) ?_
  refine then_does (does_opens rfl rfl rfl) ?_
  refine then_does (does_use rfl (mem_block Nat.one_pos)) ?_
  refine then_does (does_use rfl (mem_next1 rfl rfl (Chain.tries0_y _) Nat.one_pos)) ?_
  refine then_does (does_use rfl (mem_next2 rfl rfl rfl rfl)) ?_
  refine then_does (does_use rfl (mem_next3 rfl rfl rfl (Chain.tries0_y _))) ?_
  exact ⟨_, .nil _, _, rfl, rfl⟩
def listedOnce : Game Unit Call.Reply (ℕ × Many) := Game.on Ora.law (pure ((), [], []))
  (fun x (σ : List KeyState × List (ℕ × Bytes)) => (fun y => (y.1, y.2, shown σ.1 x y.1 ++ σ.2)) <$> IdealSigner.answer none0 (IdealSigner.step none0) x σ.1)
  fun o σ => (σ.1[o.1]?.bind (·.live)).elim (pure false) fun k =>
    (· && decide (σ.2.length = 1)) <$> outnumber (fun y => call (Ora.h y)) k.1 (fun mu => σ.2.count (o.1, mu)) o.2
theorem two_win : 0 < listedOnce.chance fun _ =>
    (fun _ => ((0, [], [⟨take 48 full, 0, fun _ => false⟩, ⟨take 48 full, 1, fun _ => false⟩]) : ℕ × Many)) <$> script whole := by
  obtain ⟨k, go, e⟩ := goes_whole
  refine wins_by listedOnce table table_mem _ (y := ((), ([], []))) (Shared.Gauss.Live.mem_pure _ _) go (fixed_lower table _ ▸ ?_)
  simp only [Option.elim, List.getElem?_cons_zero, Option.bind_some, e]
  have r (y) : fixed table (call (Box.Ora.h y) : Box.X Out) = .pure full := congrArg PMF.pure (table_h y)
  rw [Hop.fixed_map, fixed_outnumber (H := fun _ => full) r, PMF.pure_map, decide_eq_true]
  · exact (PMF.mem_support_pure_iff ..).2 rfl
  have small (z : Vec 5 Fq) (hz : z = 0 ∨ z = 1) : size (centred z) < 524288 - 196 := by
    refine lt_of_le_of_lt (b := 1) (Finset.sup_le fun p _ => ?_) (by norm_num)
    rcases hz with rfl | rfl
    · show ((0 : Fq).valMinAbs).natAbs ≤ 1; decide +kernel
    · show ((1 : Fq).valMinAbs).natAbs ≤ 1; decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    have ok (z) (hz : z = 0 ∨ z = 1) : okAt (fun _ => full) pk0 [] ⟨take 48 full, z, fun _ => false⟩ := by
      unfold okAt; generalize take 48 full = c
      exact ⟨⟨small z hz, rfl⟩, by simp [KeyOnly.weight]⟩
    exact ⟨ok _ (.inl rfl), ok _ (.inr rfl)⟩
  · refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩
    exact zero_ne_one (α := Fq) (congrFun (congrArg Sig.z (List.mem_singleton.1 h)) 0)
  · exact_mod_cast (List.count_le_length (l := [((0 : ℕ), Chain.mu0)])).trans_lt (by simp)
open Shared.Gauss.Top (layered layered_shadow after_caps mass_one map_map) in
theorem met_quantum : ∃ (B : Quantum.Attacker Unit Call Call.Reply (ℕ × Many)) (h M : ℕ), Sizes none0 M ∧ 1 + 1 + h ≤ 100 ∧
    B.Caps Call.isOra 1 1 1 h ∧ Common.Sends Call.isOra B.shadow M ∧ 0 < (idealGame none0).chance B.shadow := by
  have go : ∃ k, Goes (onGame table) (idealGame none0).host ([], []) opening ([k], []) ∧ k.live = some (pk0, 0) :=
    ⟨_, .cons (low (key0 _)) (.cons (low (does0 (does_move1 ⟨rfl, Nat.zero_le _, .inl rfl⟩)))
      (.cons (low (does0 (does_omega rfl))) (.cons (low (does0 (does_opens rfl rfl rfl))) (.nil _)))), rfl⟩
  obtain ⟨k, go, e⟩ := go
  let o : ℕ × Many := (0, [], [⟨take 48 full, 0, fun _ => false⟩])
  let p : Prog Call Call.Reply (ℕ × Many) := (fun _ => o) <$> script opening
  have s (i) : (layered (.ora (.h [])) p : Quantum.Attacker Unit Call Call.Reply (ℕ × Many)).shadow i =
      (fun _ => o) <$> script (⟨.ora (.h []), full⟩ :: opening) :=
    (layered_shadow _ p i).trans (congrArg _ (funext fun r => (Shared.Gauss.Top.map_map _ (fun _ => o) _).symm))
  refine ⟨layered (.ora (.h [])) p, opening.length, opening.length + 1, ⟨rfl, by decide, by decide, by simp [opening]⟩, by simp [opening],
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (script_calls _ o _)⟩⟩,
    fun i => s i ▸ script_calls _ o _, ?_⟩
  rw [show (layered (.ora (.h [])) p : Quantum.Attacker Unit Call Call.Reply (ℕ × Many)).shadow = _ from funext s]
  have go' : Goes (onGame table) (idealGame none0).host (([], []) : Listed) (⟨.ora (.h []), full⟩ :: opening) ([k], []) :=
    Goes.cons (x := Call.ora (.h [])) (s' := (([], []) : Listed)) (Shared.Gauss.Live.mem_pure (onGame table) (full, (([], []) : Listed))) go
  refine wins_by (idealGame none0) table table_mem o (y := ((), ([], []))) (Shared.Gauss.Live.mem_pure _ _) go' (fixed_lower table _ ▸ ?_)
  simp only [o, Option.elim, List.getElem?_cons_zero, Option.bind_some, e]
  have r (y) : fixed table (call (Box.Ora.h y) : Box.X Out) = .pure full := congrArg PMF.pure (table_h y)
  rw [fixed_outnumber (H := fun _ => full) r, decide_eq_true]
  · exact (PMF.mem_support_pure_iff ..).2 rfl
  refine ⟨?_, List.nodup_singleton _, by simp⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  unfold okAt; generalize take 48 full = c
  exact ⟨⟨by simp [size, centred], rfl⟩, by simp [KeyOnly.weight]⟩
theorem ideal_met : Ideal.Met := ⟨met, met_quantum, _, fun _ => Hop.leaves_map _ fun _ => rfl, two_win⟩
end MoulinMajority.Strong
