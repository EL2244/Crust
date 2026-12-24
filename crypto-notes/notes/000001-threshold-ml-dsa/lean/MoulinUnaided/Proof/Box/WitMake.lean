import MoulinUnaided.Proof.Box.WitBatch
import MoulinUnaided.Proof.Box.WitKey
import MoulinUnaided.Proof.Box.WitNum
open Moulin
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {s s' s₀ : State G} {h j : Party G} {P : Finset (Party G)} {key : StoredShare} {k : Pair} {ρ : ℕ}
  {y : WideInputs G}

theorem broken_eq (s : State G) : fixed O (broken () s) = PMF.pure (decide (s.Broken O)) := by
  have e (l : List (Party G × StoredShare)) : fixed O (l.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho) : X _) =
      PMF.pure (l.map fun x => (x.2, O (.a x.2.rho))) := by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.mapM_cons, fixed_bind, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind, ih]; rfl
  rw [broken, fixed_bind, e, PMF.pure_bind, fixed_pure]
  exact congrArg _ (decide_eq_decide.2 (by simp only [State.Broken, List.forall_mem_map]))
theorem not_broken (e : ∀ x ∈ s.reports, s.Whole (O (.a x.2.rho)) x.2 k) : fixed O (broken () s) = PMF.pure false := by
  rw [broken_eq, decide_eq_false fun ⟨_, n⟩ => n ⟨k, fun x hx _ _ => e x hx⟩]
theorem Wrote.first {rid} (w : Wrote s₀ s rid key) (hh : h ∈ G.on 0 \ G.C) :
    ∃ j ∈ G.on 0 \ G.C, s.stored[0]? = some (j, key) := by
  obtain ⟨x, l, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((w.recs (h, key)).2 ⟨hh, rfl⟩))
  obtain ⟨a, b⟩ := (w.recs x).1 (e ▸ List.mem_cons_self)
  exact ⟨x.1, a, by rw [e, ← b]; rfl⟩

def draw (κ : Moulin.F) : Draw := ⟨signs1, 1, 1, 1, 1, 1, fun _ => κ, fun _ => κ, κ, fun _ => κ, (fun _ => 2, fun _ => 2), 1⟩
def named1 (G : Setup) : WideInputs G := ⟨fun _ => (fun _ => 1, fun _ => 1), 0⟩
variable {κ : Moulin.F}
theorem wide_cases (e : Redrawn ρ P h (named1 G) (draw κ).wide (draw κ).ψq y) (j : Party G) :
    ∃ c : ℤ, (c = 1 ∨ c = 2) ∧ y.wide j = (fun _ => c, fun _ => c) := by
  rw [e.1]
  by_cases c : j = h
  · exact ⟨2, .inr rfl, c ▸ update_self ..⟩
  · exact ⟨1, .inl rfl, update_of_ne c ..⟩
theorem small_wides (e : Redrawn ρ P h (named1 G) (draw κ).wide (draw κ).ψq y) (hP : #P ≤ 7) : Small (wides P y) := by
  have b (f : Mv ℤ → ℤ) (hf : ∀ c, f (fun _ => c, fun _ => c) = c) : |∑ j ∈ P, f (y.wide j)| ≤ 15 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 2 fun j _ => ?_).trans (by rw [nsmul_eq_mul]; omega))
    obtain ⟨c, rfl | rfl, e⟩ := wide_cases e j <;> rw [e, hf] <;> norm_num
  exact ⟨fun i => by rw [wides, Prod.fst_sum, Finset.sum_apply]; exact b (·.1 i) fun _ => rfl,
    fun l => by rw [wides, Prod.snd_sum, Finset.sum_apply]; exact b (·.2 l) fun _ => rfl⟩
theorem differ' (e : Redrawn ρ P h (named1 G) (draw κ).wide (draw κ).ψq y) (x : Conversion Fp) (p : Prop) (j : Party G) :
    (∀ i, (x.sent p (y.wide j)).1 i ≠ (x.sent p 0).1 i) ∧ ∀ l, (x.sent p (y.wide j)).2 l ≠ (x.sent p 0).2 l := by
  obtain ⟨c, hc, e⟩ := wide_cases e j
  have : (c : Fp) ≠ 0 := by
    rcases hc with rfl | rfl
    exacts [Int.cast_one.trans_ne one_ne_zero, Int.cast_two.trans_ne two_ne]
  rw [e]; exact differ (fun _ => this) fun _ => this
theorem full_table {b : Fin 256} (h0 : b ≠ 0) (h1 : b.val ≠ 128) : (fun _ => b : Dig) ≠ 0 ∧
    (∀ ω, table (.tie (fun _ => b) ω) ≠ table (.tie 0 ω) ∧ ∀ l i, (table (.tie (fun _ => b) ω) l i).val ≠ 128) ∧
    ∀ j, (∀ i, ((named1 G).wide j).1 i ≠ 0) ∧ ∀ l, ((named1 G).wide j).2 l ≠ 0 :=
  ⟨fun e => h0 (congrFun e 0), fun _ => ⟨fun e => h0 (congrFun (congrFun e 0) 0), fun _ _ => h1⟩,
    fun _ => ⟨fun _ => one_ne_zero, fun _ => one_ne_zero⟩⟩
theorem tz_one (δ) : (draw κ).Tz table δ = fun _ => ((q + 1 : ℕ) : Fp) := by
  rw [← opened_one, ← key_one']; rfl
theorem small_tz {n : ℕ} (e : n < 2 ^ 20 * q) : ((n : ℕ) : Fp).val < 2 ^ 20 * q := by
  rwa [ZMod.val_cast_of_lt (e.trans (by norm_num))]
theorem gate_one (hG : G.Ok) (hl : lead (G.on 0) = some h) (least : Least (G.on 0) h) (hR : 0 < G.R) (hc : 0 < G.coins)
    (hP : #(G.on 0) ≤ 7) (κ : Moulin.F) : ∃ x o s₀ y, Runs table (keyGate ⟨fun _ => 1, 0, x, named1 G⟩) .init (some o) s₀ ∧
      Full table (G.on 0) 0 ⟨fun _ => 1, 0, x, named1 G⟩ o.2 s₀ ∧ Born h (draw κ) y o s₀ ∧ Fine h (draw κ) y ∧
      Redrawn 0 (G.on 0) h (named1 G) (draw κ).wide (draw κ).ψq y := by
  obtain ⟨x, gate⟩ := born hG hl least hR hc
  obtain ⟨o, s₀, y, a, -, b, e⟩ := gate table (draw κ) (fun _ => 1) (named1 G)
  obtain ⟨f1, f2, f3⟩ := full_table (G := G) (b := 1) (by decide) (by decide)
  refine ⟨x, o, s₀, y, a, ⟨f1, f2, f3, fun j hj => ?_⟩, b, ⟨hG, hl, least, key_one' ▸ (passes_one _).2, small_wides e hP⟩, e⟩
  obtain ⟨z, te, d, dw, own, -, -, -, hm, -⟩ := b.rows
  exact ⟨_, (hm j hj).2, _, .inl ⟨_, congrArg PartyRun.stage (hm j hj).1⟩, differ' e _ _ j⟩
theorem key_true {o} (F : Fine h (draw κ) y) (b : Born h (draw κ) y o s₀) : ∃ s key, Runs table (keyRun o 0) s₀ (some ()) s ∧
    Wrote s₀ s o.1.rid key ∧ Keyed table s key key1 ∧ fixed table (broken () s) = PMF.pure false ∧
    key = (draw κ).key y 0 ((draw κ).Tz table 0) := by
  obtain ⟨s, a, w, kd⟩ := key_whole (O := table) F b (key_one' ▸ (passes_one _).1) fun i => by
    rw [tz_one]; exact small_tz (by norm_num)
  exact ⟨s, _, a, w, key_one' ▸ kd, not_broken fun x hx => by rw [((w.reports x).1 hx).2]; exact kd.2.1, rfl⟩
theorem makes (hG : G.Ok) (hl : lead (G.on 0) = some h) (least : Least (G.on 0) h) (hR : 0 < G.R) (hc : 0 < G.coins)
    (hP : #(G.on 0) ≤ 7) : ∃ x s₀ s key y rid, Makes table ⟨fun _ => 1, 0, x, named1 G⟩ s key key1 ∧ Wrote s₀ s rid key ∧
      fixed table (broken () s) = PMF.pure false ∧ key.run = 0 ∧ key.home = 0 ∧ key.dq = key1.1 - (wides (G.on 0) y).1 ∧
      (∀ j, (s.held 0 j).2 = dealt 0 (G.on 0) y j) ∧ Redrawn 0 (G.on 0) h (named1 G) (draw 1).wide (draw 1).ψq y := by
  obtain ⟨x, o, s₀, y, a, fl, b, F, e⟩ := gate_one hG hl least hR hc hP 1
  obtain ⟨s, key, a', w, kd, br, rfl⟩ := key_true F b
  obtain ⟨Δ, hh⟩ := b.held
  exact ⟨x, s₀, s, _, y, _, ⟨o, s₀, a, fl, a', kd, app_one⟩, w, br, rfl, rfl, key_one' ▸ rfl, fun j => by rw [w.held, hh], e⟩

theorem curve_two {F V : Type} [CommRing F] [Inv F] [AddCommGroup V] [Module F V] (hC : G.C = ∅) (ht : G.t ρ = 2) (v : V)
    (ψ : Fin 127 → V) (j : Party G) : curve F ρ v ψ j = v + node F (some j) • ψ 0 := by
  have : ({e | e.val + 1 + 0 < 2} : Finset (Fin 127)) = {0} := by
    ext e; rw [mem_filter, mem_singleton, Fin.ext_iff, Fin.val_zero, and_iff_right (mem_univ e)]; omega
  simp only [curve, lag, hC, ht, inter_empty, prod_empty, one_smul, card_empty, this, sum_singleton, Fin.val_zero, zero_add,
    pow_one]
theorem spread_of (hG : G.Ok) (hC : G.C = ∅) (ht : G.t ρ = 2) (hh : h ∈ P)
    (e : Redrawn ρ P h (named1 G) (draw κ).wide (draw κ).ψq y) (j : Party G) :
    (dealt ρ P y j).1 + modq (k.1 - (wides P y).1) ≠ modq k.1 := fun z => by
  have z := congrFun z 0
  rw [e.2, curve_two hC ht, wides, e.1, sum_update_of_mem hh] at z
  have c : ((#(P \ {h}) : ℕ) : Fq) + 1 = #P := by rw [← card_sdiff_add_card_eq_card (singleton_subset_iff.2 hh)]; simp
  simp [dealt, WideInputs.«at», named1, draw, Mv.modq, modq, ← c] at z
  refine @node_ne Fq (@ZMod.instField q ⟨prime_q⟩) G wideQ hG j ?_
  linear_combination z
theorem lead_eq (hC : G.C = ∅) (hh : h ∈ P) (least : Least P h) : lead P = some h := by
  have all : P \ G.C = P := by rw [hC, sdiff_empty]
  obtain ⟨j, e⟩ := Option.isSome_iff_exists.1 (lead_isSome.2 ⟨h, all.symm ▸ hh⟩)
  rw [e, le_antisymm (lead_le e h (all.symm ▸ hh)) (least j (all ▸ lead_mem e))]
end MoulinUnaided.Box.Wit
