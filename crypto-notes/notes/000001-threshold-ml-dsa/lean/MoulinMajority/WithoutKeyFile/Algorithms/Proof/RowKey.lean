import MoulinMajority.WithoutKeyFile.Algorithms.Model.CombinedSolvers
import MoulinMajority.WithoutKeyFile.Proof.Combined.WatchSteps
open Common.Hop MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove MoulinMajority.Reduction MoulinMajority.WithoutKeyFile.OnBytes
open Common (Layer Nothing onBelow)
open Common.Hop (tools lasts)
variable {G : Setup}

def ansMeet (_ : Unit) : (x : Play G) → Prog (Call G ⊕ Empty) (Two Approvals.Reply Nothing) (Play.Reply x)
  | .inl y => .ask (.inl y) .ret
  | .inr _ => .ret none
theorem leads_meeting (k : Kit G) (ok : k.Ok) (n j : ℕ) {α : Type} :
    ShapedAbove (meeting k (coordinator (G := G) n) α) Play.isOra Approvals.isOra (fun _ => ()) (fun _ => True) id (2 ^ 22) 128 j False := by
  obtain ⟨s1, s2⟩ := meeting_steps k (α := α) (steady_hub ok.1 n)
  refine ⟨ansMeet, _, ⟨fun s x hx => ?_, fun t x m hx => ?_⟩, (all_below Approvals.isOra).symm ▸ s1, s2, fun _ _ => trivial,
    fun h => h.elim⟩
  · rcases x with (w | x) | a
    · cases hx
    · cases x
      case ora | fn => rfl
      all_goals cases hx
    · cases hx
  · rcases x with y | a
    · exact ⟨hx, le_rfl, fun _ => trivial⟩
    · cases hx

def ansGate (_ : Unit) : (x : Call G) → Prog (ByteMove G ⊕ Empty) (Two ByteMove.Reply Nothing) (Approvals.Reply x)
  | .inl _ => .ret none
  | .inr y => .ask (.inl y) .ret
theorem leads_gate (k : Kit G) (j : ℕ) :
    ShapedAbove (approvalLayer k fun o : End G => tested o.1) Approvals.isOra ByteMove.isOra (fun _ => ()) (fun _ => True) id 32 1 j False := by
  have one (x : ByteMove G) : x.isOra.toNat ≤ true.toNat := Bool.toNat_le _
  have s1 := Join.gate_steps k (fun o : End G => tested o.1) ByteMove.isOra 32
    (fun x s => Law.calls_mono (Join.calls_less (Join.answer_cnt k x s).1 one) (by norm_num)) fun a s => Join.calls_less (small_tested a s).1 one
  have s2 := Join.gate_steps k (fun o : End G => tested o.1) (!ByteMove.isOra ·) 1 (fun x s => (Join.answer_cnt k x s).2.1)
    fun a s => Law.calls_mono (small_tested a s).2.1 (Nat.zero_le _)
  refine ⟨ansGate, _, ⟨fun s x hx => ?_, fun t x m hx => ?_⟩, (all_below ByteMove.isOra).symm ▸ s1, s2, fun _ _ => trivial,
    fun h => h.elim⟩
  · rcases x with w | x
    · cases hx
    · cases x
      case ora | fn => rfl
      all_goals cases hx
  · rcases x with w | y
    · cases hx
    · exact ⟨hx, le_rfl, fun _ => trivial⟩

def ansMap (_ : Unit) (x : ByteMove G) : Prog (ByteMove G ⊕ Empty) (Two ByteMove.Reply Nothing) x.Reply := .ask (.inl x) .ret
theorem leads_map {α β : Type} (f : α → β) (j : ℕ) :
    ShapedAbove (Join.mapping (G := G) f) ByteMove.isOra ByteMove.isOra (fun _ => ()) (fun _ => True) id 0 1 j False :=
  ⟨ansMap, fun _ => True, ⟨fun _ _ _ => rfl, fun _ _ _ hx => ⟨hx, le_rfl, fun _ => trivial⟩⟩,
    ⟨fun _ => trivial, fun x _ h _ => ⟨(show x.isOra.toNat ≤ 0 by simpa using h), fun _ => trivial⟩, fun _ _ _ => trivial⟩,
    ⟨fun _ => trivial, fun x _ _ _ => ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩, fun _ _ => trivial,
    fun h => h.elim⟩

variable (G : Setup) (k : Kit G) (κ : ℕ)
theorem made_key (hk : k.Ok) : Shaped ((reducer k Win).comp ((simulator G).comp ((oneKey G.caps κ).comp ((keyFree G.caps).comp (toMLWE G.caps)))))
    ByteMove.isOra (fun _ => false) (fun s => (storeData s.1.2.2, (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (Chain.Written G.caps ·.2.2.2.2) (fun _ => 2 * max 2 1) (2 ^ 41 + (2 ^ 30 + 1) * 4522) 4 False := by
  have inner : Shaped ((simulator G).comp ((oneKey G.caps κ).comp ((keyFree G.caps).comp (toMLWE G.caps))))
      Move.isOra (fun _ => false) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Chain.Written G.caps ·.2.2.2)
      (fun _ => 2) _ 4 False := made_drop (Chain.widen (c' := fun _ => 2) ((Shaped.comp'' tools lasts (j := 2) (by omega)
      (leads_sim profiles G 2 True) (.comp'' tools lasts (by omega) (leads_one True _ κ) (.comp'' tools lasts (by omega)
        (leads_core le_rfl True _) (Reduction.made_key le_rfl True lasts _)))).mono
        (le_of_eq rfl) fun _ d => d.2.2.2) fun _ => by simp)
  exact (Shaped.comp'' tools lasts (by omega) (leads_reducer reducer_steps hk) inner).mono (le_of_eq (by norm_num)) fun _ d => d.2
theorem made_sis (hk : k.Ok) : Shaped ((reducer k Win).comp ((simulator G).comp ((oneKey G.caps κ).comp ((keyFree G.caps).comp (toSelfTarget G.caps)))))
    ByteMove.isOra (fun _ => true) (fun s => (storeData s.1.2.2, (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (Chain.Written G.caps ·.2.2.2.2) (fun n => 2 * max (max n 2) 1) (2 ^ 41 + (2 ^ 30 + 1) * 4522) 4 False := by
  have inner : Shaped ((simulator G).comp ((oneKey G.caps κ).comp ((keyFree G.caps).comp (toSelfTarget G.caps))))
      Move.isOra (fun _ => true) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Chain.Written G.caps ·.2.2.2)
      (max · 2) _ 4 False := made_drop (Chain.widen (c' := (max · 2)) ((Shaped.comp'' tools lasts (j := 2) (by omega)
      (leads_sim profiles G 2 True) (.comp'' tools lasts (by omega) (leads_one True _ κ) (.comp'' tools lasts (by omega)
        (leads_core le_rfl True _) (Reduction.made_sis le_rfl True lasts _)))).mono
        (le_of_eq rfl) fun _ d => d.2.2.2) fun _ => by simp only [id]; omega)
  exact (Shaped.comp'' tools lasts (by omega) (leads_reducer reducer_steps hk) inner).mono (le_of_eq (by norm_num)) fun _ d => d.2

theorem rows : Lattice := by
  intro G k n κ hk C up
  refine ⟨?_, ?_⟩
  · refine ((Shaped.comp'' tools lasts (by omega) (leads_meeting k hk n 4) (Shaped.comp'' tools lasts (by omega) (leads_gate k 4)
      (Shaped.comp'' tools lasts (by omega) (leads_map _ 4) (made_key G k κ hk)))).mono (w' := 2 ^ 52) (by norm_num)
      fun _ d => d.2.2.2).solver''' tools lasts (fun A => ?_) rfl (fun h => h.elim) fun h => h.elim
    simp only [up, reduced, reducer, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, meeting_run, Join.mapping_run, front]
    rfl
  · refine ((Shaped.comp'' tools lasts (by omega) (leads_meeting k hk n 4) (Shaped.comp'' tools lasts (by omega) (leads_gate k 4)
      (Shaped.comp'' tools lasts (by omega) (leads_map _ 4) (made_sis G k κ hk)))).mono (w' := 2 ^ 52) (by norm_num)
      fun _ d => d.2.2.2).solver''' tools lasts (fun A => ?_) rfl (fun h => h.elim) fun h => h.elim
    simp only [up, reduced, reducer, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, meeting_run, Join.mapping_run, front]
    rfl
end MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls
