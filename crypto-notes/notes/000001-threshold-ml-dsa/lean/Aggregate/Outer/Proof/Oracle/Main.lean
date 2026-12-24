import Aggregate.Outer.Proof.Oracle.Accept
import Aggregate.Outer.Proof.Oracle.Step
import Aggregate.Outer.Proof.Oracle.Zero
open Compressed

namespace Aggregate.Iop.Oracle

theorem _root_.Compressed.DB.put_of_ne_acc {C V : Type} (D : DB C V) {c j : C} (h : c ≠ j) (u : V) :
    D.put j u c = D c := by
  simp [DB.put, h]

section Programs

variable {C V W : Type} {K : ℕ} [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V]

omit [AddCommGroup V] in
theorem mass_nonneg_acc (ψ : Reg C V W K → ℂ) : 0 ≤ mass ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Prog.score_mono_end_acc (h : C → V) {f g : DB C V → ℝ} (hfg : ∀ D, f D ≤ g D)
    (atCall : DB C V → C → ℝ) (P : Prog C V W K) (ψ : Reg C V W K → ℂ) (D : DB C V) :
    P.score h f atCall ψ D ≤ P.score h g atCall ψ D := by
  induction P generalizing ψ D with
  | stop => exact mul_le_mul_of_nonneg_right (hfg D) (mass_nonneg_acc ψ)
  | call c next ih => exact add_le_add le_rfl (ih _ _ _)
  | layer slots next ih => exact ih _ _
  | act m op next ih => exact Finset.sum_le_sum fun o _ => ih o _ _

theorem Prog.prob_mono_event_acc (P : Prog C V W K) (ψ : Reg C V W K → ℂ) {E E' : DB C V → Prop}
    (hE : ∀ D, E D → E' D) : P.prob ψ E ≤ P.prob ψ E' := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => ?_) (Nat.cast_nonneg _)
  refine Prog.score_mono_end_acc h (fun D => ?_) _ P ψ _
  by_cases h1 : E D
  · simp [h1, hE D h1]
  · by_cases h2 : E' D <;> simp [h1, h2]

end Programs

variable {T : Sorts}

theorem Chain.last_ne_hash_acc (ch : Chain T) (s : T.Salt) (l : T.Lab) (w : T.Ws) :
    Cell.hash s l w ≠ ch.last := by
  cases ch <;> simp [Chain.last]

namespace Game

variable {G : Game T} {D D' : DB (Cell T) T.Val}

theorem Points.of_hash_acc (hD : ∀ s l w, D (.hash s l w) = D' (.hash s l w)) {ch : Chain T} {p : Pos}
    {dg : T.Dig} (h : G.Points D ch p dg) : G.Points D' ch p dg := by
  induction h with
  | cap hpre hcap => exact Points.cap hpre hcap
  | kid _ hres hk ih =>
    obtain ⟨lab, u, hs, hu, hd⟩ := hres
    exact Points.kid ih ⟨lab, u, hs, hD _ _ _ ▸ hu, hd⟩ hk

theorem Linked.of_eq_acc {ch : Chain T} (h : G.Linked D ch)
    (hD : ∀ pre ∈ ch.prefixes.tail, D pre.last = D' pre.last) : G.Linked D' ch := by
  induction ch with
  | first st => trivial
  | next c k m ih =>
    obtain ⟨hc, u, hu, hk⟩ := h
    exact ⟨ih hc fun pre hp => hD pre (List.mem_of_mem_tail hp), u,
      hD c c.self_mem_prefixes_acc ▸ hu, hk⟩

theorem Ready.of_put_last_acc {ch : Chain T} {u : T.Val} (h : G.Ready (D.put ch.last u) ch)
    (hn : (ch.prefixes.map Chain.last).Nodup) : G.Ready D ch := by
  have hD : ∀ s l w, D.put ch.last u (.hash s l w) = D (.hash s l w) := fun s l w =>
    D.put_of_ne_acc (ch.last_ne_hash_acc s l w) u
  obtain ⟨hl, hr, hmsgList, com, hcom⟩ := h
  refine ⟨hl.of_eq_acc fun pre hp => D.put_of_ne_acc (fun he => ?_) u, hr, fun i hi => ?_,
    com, fun hleaf => ⟨(hcom hleaf).1, fun p hp => ?_⟩⟩
  · cases ch with
    | first st => simp [Chain.prefixes] at hp
    | next c k m => exact (List.nodup_cons.mp hn).1 (he ▸ List.mem_map_of_mem hp)
  · obtain ⟨ρ, hf, v, hv, hd⟩ := hmsgList i hi
    exact ⟨ρ, hf, v, hD _ _ _ ▸ hv, hd⟩
  · obtain ⟨dg, hpts, lab, v, hs, hv, hd⟩ := (hcom hleaf).2 p hp
    exact ⟨dg, hpts.of_hash_acc hD, lab, v, hs, hD _ _ _ ▸ hv, hd⟩

end Game

theorem _root_.Compressed.DB.within_put_acc {C V : Type} {D : DB C V} {j : C} (hj : D j = none) (u : V) :
    D.Within (D.put j u) := by
  intro c v hc
  have hne : c ≠ j := fun h => by simp [h, hj] at hc
  exact (D.put_of_ne_acc hne u).trans hc

theorem lastChance_le_luck_acc (hU : UniqueStmt) (hS : StepStmt) [Fintype T.Val] {G : Game T}
    {N : Nums} {luck : DB (Cell T) T.Val → Cell T → ℚ} (hR : Rules G N) (hOk : N.Ok)
    (hCh : Charges G luck) (D D' : DB (Cell T) T.Val) (j : Cell T) (hW : D.Within D')
    (hj : D' j = none) : G.system.lastChance D' j ≤ luck D j := by
  by_cases hex : ∃ u ch, G.system.Edge D' j u ch ∧ G.system.last ch = j
  · obtain ⟨u, ch, ⟨hst, hbad, -⟩, hlast⟩ := hex
    obtain rfl : Chain.last ch = j := hlast
    have hready : G.Ready D' ch :=
      Game.Ready.of_put_last_acc hbad.1 ((hU T G N _ hR hst).2.1 ch hbad.1.1)
    refine ((hS T G N hR hOk).2 D' ch hj hready.1).trans ?_
    split_ifs with hext
    · exact hCh.1 _ _
    · exact hCh.2 D D' ch hW (fun h => hst (h.mono_acc (DB.within_put_acc hj u))) hj hready hext
  · have he : {u | ∃ ch, G.system.Edge D' j u ch ∧ G.system.last ch = j} = ∅ :=
      Set.eq_empty_of_forall_notMem fun u hu => hex ⟨u, hu⟩
    have h0 : G.system.lastChance D' j = 0 := by
      rw [System.lastChance, he]
      simp [chance]
    exact h0 ▸ hCh.1 D j

theorem define_of_steps (hU : UniqueStmt) (hS : StepStmt) (hRows : RowsStmt) (hZ : ZeroStmt) :
    DefineStmt := by
  intro T W _ _ _ _ K G N luck P ψ q d n hR hOk hCh hCaps hmass
  have hMeets := (hS T G N hR hOk).1
  have hluck := lastChance_le_luck_acc hU hS hR hOk hCh
  refine ⟨fun hLift a e ha he => ?_, fun hq => ?_⟩
  · exact (P.prob_mono_event_acc ψ fun D h D' hW => Game.pp_of_miss_acc hR h hW).trans
      (hLift _ _ W K G.system N luck P ψ q d n a e hMeets (hRows _ _ _ N hMeets hOk) hOk hluck
        hCaps hmass ha he)
  · subst hq
    exact (P.prob_mono_event_acc ψ fun D h => Game.pp_of_miss_acc hR h D.within_refl_acc).trans
      (hZ _ _ W K G.system N luck P ψ d n hMeets hOk (fun D j => hluck D D j D.within_refl_acc)
        hCaps hmass)

theorem define_define : DefineStmt :=
  define_of_steps define_unique define_step define_rows define_zero

end Aggregate.Iop.Oracle
