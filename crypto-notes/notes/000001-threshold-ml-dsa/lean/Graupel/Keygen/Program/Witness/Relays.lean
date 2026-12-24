import Graupel.Keygen.Program.Witness.Played
import Graupel.Keygen.Program.Witness.Paths
import Graupel.Keygen.Program.Witness.Counts
import Graupel.Keygen.Program.Proof.Committee
/-! # Relayed sessions pass with true rows -/
noncomputable section
namespace Graupel.Keygen.Program.Witness
open Classical Finset Common Whole
open Moulin.Engine (Scene Outputs nth)
open MoulinUnaided.EngineWire (Suite Wider Asks)
open MoulinUnaided.EngineWire.Played (plays session trimmed)
attribute [local irreducible] layout session held outputs

theorem refuses : Refuses := by
  refine ⟨fun _ => congrArg Prog.ret (eq_false nofun), fun x y d e key ne sum => congrArg Prog.ret (eq_false ?_)⟩
  rintro ⟨_, ⟨⟩, d', -, q⟩
  replace q := sum.symm.trans q
  refine ne (funext fun c => (smul_eq_zero.1 ?_).resolve_right key)
  have k : d.key + 0 = d'.key := congrArg (·.2.1.1) q
  have v : d.value c + e c = d'.value c := congrArg (·.1 c) q
  have m : d.value c • d.key + 0 = d'.value c • d'.key := congrArg (·.2.1.2 c) q
  rwa [← k, ← v, add_zero d.key, add_smul, add_right_inj, eq_comm] at m
theorem on_zero {T N C R} : (setup T N C R).on 0 = univ := filter_true_of_mem fun _ _ => rfl
theorem sum_nth {N} (hN : N ≤ 128) (f : Fin N → Held) : ∑ j : Party, nth f j = ∑ i, f i :=
  (sum_of_injOn (Fin.castLE hN) (Fin.castLE_injective hN).injOn (fun _ _ => mem_univ _)
    (fun j _ n => dif_neg fun lt => n ⟨⟨j, lt⟩, mem_coe.2 (mem_univ _), rfl⟩) fun i _ => (nth_cast hN f i).symm).symm
/-- An entry with the exact shares of the honest parties is taken, and the rows of the corrupt parties then win. -/
theorem won {T N C R} (h : Sized T N C) {D : Scene (setup T N C R)} (lay : D.L = layout D.t) (old : D.t.old = univ) {a}
    (exact : Exact D (fun _ => -1) a) (out : ∀ j ∈ D.t.old, (a j).out = some outputs) {e : Outputs (setup T N C R)} (task : e.t = D.t)
    (shares : ∀ j ∈ D.t.old \ (setup T N C R).C, e.shares j = outputs.held.map (D.share j (a j).σ)) :
    let K := (rest noted T N C R).after layout; ∃ k, K.enter () e (none, []) = pure (some (), k) ∧ K.last (∑ j,
      (if j ∈ (D.t.old ∪ D.t.new) ∩ (setup T N C R).C then some (trimmed D.t j (a j)) else none).elim 0 (rows D j)) k = pure true := by
  obtain ⟨d, hd, sum⟩ := rows_true lay (old ▸ card_pos.1 (by have := h.1; have := h.2.1; simp; omega)) exact
  refine ⟨_, if_pos (task ▸ old), congrArg Prog.ret (@decide_eq_true _ (propDecidable _) ⟨_, rfl, d, hd, ?_⟩)⟩
  rw [← sum, old, sum_nth h.2.2.1, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [MoulinUnaided.Engine.honestPart, task, old, mem_sdiff, mem_inter, mem_union, mem_univ, true_and, true_or] at out shares ⊢
  by_cases c : j ∈ (setup T N C R).C
  · rw [if_neg (not_not.2 c), if_pos c, held_nil, zero_add, trimmed]
    split_ifs <;> simp only [Option.elim_some, rows, out]
  · rw [if_pos c, if_neg c, shares j c, Option.elim_none, add_zero]
theorem hands : Hands := by
  intro T N R n h hR hn t
  let K := rest noted T N ∅ R
  rw [real_eq (K.after layout) _ _ _ rfl fun _ => ⟨_, rfl⟩]
  refine relays_pos (ρ := rules T N ∅ R n) (t := t) (n := 14) (U := (K.after layout).upper) (E := fun w => (K.after layout).last 0 w.1 = pure true) () (setup_ok h)
    ⟨nofun, on_zero.ge, by simpa using h.2.1, by decide⟩ hn (by simp) (MoulinUnaided.Joined.Witness.ruled K layout) (fits _ t)
    (plain (empty_subset _)) (gives_outputs t) hR (fun _ _ => by exact id)
    (((K.law_step layout _ _).trans (K.law_pure _ _)).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) fun s a e exact out he r hr => ?_
  obtain ⟨k, enter, last⟩ := won h rfl rfl exact out he.1 fun j hj => (he.2.2.1 j (mem_sdiff.1 hj).1).1
  cases (PMF.mem_support_pure_iff ..).1 (((K.law_step layout _ _).trans ((congrArg (K.law · _) enter).trans (K.law_pure _ _))) ▸ hr)
  rwa [sum_eq_zero fun j _ => by rw [if_neg (by simp)]; rfl] at last
theorem asks {T N C R} {Γ : Suite (setup T N C R)} (Φ : Wider Γ) (n t) (hR : 22 * N + 1 ≤ R) :
    Asks (relay Φ n t) (22 * N + 1) (N * (21 * N + 25)) :=
  ⟨fun _ => ((calls_session (a := 1) (b := 0) (fun x => by cases x <;> simp) ..).mono (le_of_eq (by ring))).map,
    fun _ => ((calls_session (a := 0) (b := 1) (fun x => by cases x <;> simp) ..).mono (le_of_eq (by ring))).map, hR⟩
theorem relayed : Relayed := fun T N C R n Γ Φ L h hR hn first tries => ⟨by
  let K := rest noted T N C R
  have ht : (⟨.make 0⟩ : Moulin.Engine.Task (setup T N C R)).Ok := ⟨fun _ e => by cases e; simpa [on_zero] using h.2.1, trivial⟩
  obtain ⟨Idle, idle, go⟩ := plays _ K.face Γ Φ (rules T N C R n) L _
  obtain ⟨a, _, e, w, d, _, -, ⟨rfl, exact⟩, out, he, -, -, -, p⟩ := go (fun y => Φ.F default y.2) (fun _ => True) _ _ _ _ 14 _ (setup_ok h) ht
    idle id (fun _ => ⟨hR, tries⟩) ((Nat.zero_add _).trans_le (((card_le_univ _).trans_eq (Fintype.card_fin _)).trans hn))
    (if_pos first.symm) (fits ..) (plain Subset.rfl) (fun _ _ _ _ _ => trivial)
    (ends_exact (setup_ok h) ht (fits ..) (plain Subset.rfl) (gives_outputs _))
  obtain ⟨k, enter, last⟩ := won h rfl (by exact on_zero) exact out he.1 fun j hj => (he.2.2.1 j hj).1
  exact wins (K.after layout) (fun _ => .init) rfl enter last (by
    rw [relay, serve_map]
    exact (p (fun _ => ()) () []).map _), asks Φ n _⟩
end Graupel.Keygen.Program.Witness
