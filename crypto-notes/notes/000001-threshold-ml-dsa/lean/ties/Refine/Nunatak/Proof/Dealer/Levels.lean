import Refine.Nunatak.Proof.Dealer.Chain
import Refine.Nunatak.Proof.Dealer.Congr
import Refine.Nunatak.Statement.Check
import Nunatak.Engine.Proof.Check.HidesTop
/-! # The five levels of the dealer's proof -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt)

theorem weightsFrom_lt (w : Weights gfField) {j : ℕ} (h : j < relCap) : weightsFrom w j = w ⟨j, h⟩ := dif_pos h
theorem place32 (f : ℕ → Fin 256) (p : ℕ) : Check.place Check.gfReading f 0 p = 32 * p := by
  induction p with
  | zero => rfl
  | succ p ih => show Check.place Check.gfReading f 0 p + 32 = _; rw [ih]; omega
theorem drawn32 (f : ℕ → Fin 256) (p : ℕ) : Check.drawn Check.gfReading f 0 p = elemAt f (32 * p) := by
  rw [← place32 f p]; rfl
variable [nunatak.Ext] {p : Plan} {s : Sid} {g : Oracle} {tr : Bytes}
/-- The weights of the oracle's coin are the model's. -/
theorem agrees_oracle (L : Check.GfLaws) (G : Answers tr p g) {sid d g₀} (hs : bytes sid.val = b64Bytes s)
    (hd : toB64 (bytes d.val) = g₀) (C : Check.Coins Check.gfReading) {n : ℕ} (hn : n ≤ relCap)
    (hC : C.w = weightsFrom (g (.coin s [g₀] [])).1) (k : ℕ) :
    Check.Agrees Check.gfReading nunatak.field.Gf256.Insts.NunatakFieldFieldU8 C n k (.Oracle sid d) := fun _ m e => by
  obtain ⟨v, ev, l, w⟩ := WP.spec_imp_exists (G.first sid d m s g₀ hs (by rw [← hd, b64Bytes_toB64 (by simp)]) (e ▸ hn))
  show nunatak.field.Gf256.Insts.NunatakFieldFieldU8.oracle_weights sid d m ⦃ _ ⦄
  rw [show nunatak.field.Gf256.Insts.NunatakFieldFieldU8.oracle_weights sid d m = ok v from L.2.2.2.2 sid d m v ev]
  refine (WP.spec_ok _).2 ⟨l.trans e, fun _ _ => trivial, fun i hi => ?_⟩
  have li : i < v.val.length := by omega
  have := w ⟨i, hi.trans_le hn⟩ v.val[i] (List.getElem?_eq_getElem li)
  rw [hC, Check.rd, List.getElem?_eq_getElem li]
  exact this.trans (weightsFrom_lt _ (hi.trans_le hn)).symm
variable {pr : List ℕ} {u v : List U8} {st₁ st₂ : Stream gfField} {salt : B32} {g₀ : B64} (l₁ l₂ : ℕ → Bit)
/-- The model's levels as a function of the points. -/
abbrev levelsOf (g : Oracle) (s : Sid) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (st₁ st₂ : Stream gfField) (g₀ : B64) :=
  Check.Field.level gfField pr u v l₁ l₂ (weightsFrom (g (.coin s [g₀] [])).1) st₁ (st₂ 0)
/-- Level i of the model's proof, for i below 5. -/
def proofLevel (lv : (Fin 5 → gfField.E) → Fin 5 → LevelVals gfField) (g : Oracle) (s : Sid) (salt : B32) (g₀ : B64) (i : ℕ) :
    LevelVals gfField := lv (chainAfter g s lv salt g₀ i).2 ⟨i % 5, Nat.mod_lt _ (by norm_num)⟩
omit [nunatak.Ext] in
theorem proofLevel_zero {u v : ℕ → Bit} {i : ℕ} (hi : i < 5) (j : Fin 128) (hj : Check.count pr.sum i ≤ j.val) :
    proofLevel (levelsOf g s pr u v l₁ l₂ st₁ st₂ g₀) g s salt g₀ i j = 0 :=
  if_neg (show ¬ j.val < Check.count pr.sum (i % 5) by rw [Nat.mod_eq_of_lt hi]; omega)
theorem run_levels_spec (H : Check.Proves Check.gfReading nunatak.field.Gf256.Insts.NunatakFieldFieldU8) (L : Check.GfLaws)
    (G : Answers tr p g) (G' : Digests p s g) (ns : pr.sum = dealerSlots p) (cap : pr.sum ≤ 2 ^ 20 ∧ pr.length ≤ 2 ^ 20)
    (run : nunatak.engine.DealerRun) (sid) (hs : bytes sid.val = b64Bytes s)
    (hP : ∀ C, Check.ProverAt run.prover pr u v C 0 (R := Check.gfReading)) {f₁ f₂}
    (h₁ : Mldsa.Gives run.with_v1 f₁ 0 ∧ Draws st₁ f₁) (h₂ : Mldsa.Gives run.with_v2 f₂ 0 ∧ Draws st₂ f₂)
    (hl : run.levels.val = []) (hc : Chained run.chain salt s [g₀]) :
    nunatak.engine.run_levels run sid ⦃ o => ∃ r, o = .Ok r ∧
      let lv := levelsOf g s pr (Check.tab Check.gfReading u) (Check.tab Check.gfReading v) l₁ l₂ st₁ st₂ g₀
      bytes r.chain.digests.val = (chainAfter g s lv salt g₀ 5).1.flatMap b64Bytes ∧
      bytes r.levels.val = levelsBytes (dealerSlots p) (proofLevel lv g s salt g₀) 5 ⦄ := by
  set lv := levelsOf g s pr (Check.tab Check.gfReading u) (Check.tab Check.gfReading v) l₁ l₂ st₁ st₂ g₀ with hlv
  let C : Check.Coins Check.gfReading := ⟨weightsFrom (g (.coin s [g₀] [])).1, (chainAfter g s lv salt g₀ 5).2,
    Check.drawn Check.gfReading f₁ 0 (Check.offset pr.sum 4), Check.drawn Check.gfReading f₂ 0 0⟩
  have m := usize_big
  have loop : nunatak.engine.run_levels_loop ⟨0#usize, nunatak.params.LEVELS⟩ sid run true .Proof ⦃ r => r.2.1 = true ∧
      bytes r.1.chain.digests.val = (chainAfter g s lv salt g₀ 5).1.flatMap b64Bytes ∧
      bytes r.1.levels.val = levelsBytes (dealerSlots p) (proofLevel lv g s salt g₀) 5 ⦄ := by
    unfold nunatak.engine.run_levels_loop
    have five : nunatak.params.LEVELS.val = 5 := by simp [nunatak.params.LEVELS]
    refine index_loop (fun y : Span × nunatak.engine.DealerRun × Bool × nunatak.Abort =>
        nunatak.engine.run_levels_loop.body sid y.1 y.2.1 y.2.2.1 y.2.2.2)
      (fun k y => y.2.1 = true ∧ Check.ProverAt y.1.prover pr u v C k ∧
        Mldsa.Gives y.1.with_v1 f₁ (Check.place Check.gfReading f₁ 0 (Check.used pr.sum k)) ∧
        Mldsa.Gives y.1.with_v2 f₂ (Check.place Check.gfReading f₂ 0 (if k = 5 then 1 else 0)) ∧
        Chained y.1.chain salt s (chainAfter g s lv salt g₀ k).1 ∧
        bytes y.1.levels.val = levelsBytes (dealerSlots p) (proofLevel lv g s salt g₀) k) _ _ _ _ (by simp)
      ⟨rfl, hP C, h₁.1, h₂.1, hc, by rw [hl]; rfl⟩ ?_ ?_
    · rintro i it it' ⟨r, _, why⟩ hi en ⟨rfl, a, b, c, d, e⟩
      rw [five] at hi
      dsimp only at a b c d e
      simp only [nunatak.engine.run_levels_loop.body, en, bind_tc_ok, if_true, nunatak.engine.DealerRun.level, bind_assoc_eq]
      step with chain_coin_spec G sid hs r.chain.digests.deref (by rw [deref_val, d.digests]) (chainAfter_length i.val)
        (by omega) as ⟨x, hx⟩
      have ag : Check.Agrees Check.gfReading nunatak.field.Gf256.Insts.NunatakFieldFieldU8 C pr.length i.val x ∧
          ¬ Check.WrongCoin Check.gfReading i.val x := by
        split at hx
        · rename_i z
          obtain ⟨y, rfl, w⟩ := hx
          rw [z] at w
          exact ⟨agrees_oracle L G hs (List.head_eq_of_cons_eq w) C (cap.2.trans (by decide)) rfl _, fun n => n z⟩
        · rename_i z
          obtain ⟨y, rfl, w⟩ := hx
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero z
          refine ⟨fun _ _ => ⟨trivial, ?_⟩, fun n => n.elim z fun n => point_not_node _ ((congrArg (Check.IsNode gfOf) w).mp n)⟩
          simp only [hj, Nat.succ_sub_one] at w ⊢
          exact w.trans (chainAfter_last (by omega)).symm
      obtain ⟨⟨o, P, s₁, s₂⟩, eo, post⟩ := WP.spec_imp_exists (H.prover_level r.prover pr u v C i.val x _ _ f₁ f₂ 0 0 a ag.1
        (fun _ => trivial) (fun _ => trivial) b c rfl rfl)
      cases o with
      | Err _ => exact post.elim (fun x => absurd x.1 (by omega)) fun x => absurd x.2.1 ag.2
      | Ok y =>
        obtain ⟨h5, -, a', msg, b', c'⟩ := post
        have cnt := count_le' cap.1 (k := i.val) (by omega)
        have fi : (⟨i.val % 5, Nat.mod_lt _ (by norm_num)⟩ : Fin 5) = ⟨i.val, h5⟩ := Fin.ext (Nat.mod_eq_of_lt h5)
        have my : bytes y.val = levelBytes (Check.count (dealerSlots p) i.val) (proofLevel lv g s salt g₀ i.val) := by
          rw [msg, ← ns]
          refine List.flatMap_congr fun j hj => congrArg fieldBytes ?_
          have lj : j < 128 := by have := List.mem_range.1 hj; omega
          refine Eq.trans ?_ (dif_pos lj).symm
          rw [proofLevel, fi]
          refine Eq.trans ?_ (level_gf cap.1 _ _ 0 0 l₁ l₂ _ _ _ (fun j => (h₁.2 j).trans (drawn32 f₁ j).symm) ⟨i.val, h5⟩ ⟨j, lj⟩)
          rw [h₂.2 0]
          exact congrFun (Check.levelReads _ _ pr _ _ 0 0 _ _ _ _ _ ⟨i.val, h5⟩ fun k hk =>
            chainAfter_point k hk (by omega) le_rfl) j
        have ny : y.val.length = 32 * Check.count (dealerSlots p) i.val := by
          rw [← bytes_length, my]; exact blocks_length _ _
        have nl : r.levels.val.length = 32 * Check.offset (dealerSlots p) i.val := by rw [← bytes_length, e, levelsBytes_length]
        have off := offset_le cap.1 (k := i.val) (by omega)
        rw [ns] at cnt off
        simp only [eo, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
        step with chain_add_spec d G' ⟨i.val, h5⟩ (chainAfter_length _) y.deref (by rw [deref_val, ny])
          (by rw [deref_val]; omega) as ⟨ch, hch⟩
        step with append_spec r.levels y.deref (by rw [deref_val]; omega) as ⟨w, ew⟩
        step
        refine ⟨_, rfl, rfl, a', b', c', ?_, ?_⟩
        · have z := levelOf_levelBytes (proofLevel lv g s salt g₀ i.val) (n := Check.count (dealerSlots p) i.val)
            (fun j hj => by rw [proofLevel, fi]; exact if_neg (by rw [ns]; exact Nat.not_lt.2 hj)) [] [] rfl
          rw [List.nil_append, List.append_nil, ← my] at z
          rw [deref_val] at hch
          simp only [chainAfter]
          rw [show lv (chainAfter g s lv salt g₀ i.val).2 _ = proofLevel lv g s salt g₀ i.val from rfl, fi, ← z]
          exact hch
        · rw [ew, bytes_append, e, deref_val, my, levelsBytes, levelsBytes, List.range_succ, List.flatMap_append,
            List.flatMap_singleton]
    · rintro it it' ⟨r, _, why⟩ en ⟨rfl, -, -, -, d, e⟩
      rw [five] at d e
      simp only [nunatak.engine.run_levels_loop.body, en, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, rfl, d.digests, e⟩
  unfold nunatak.engine.run_levels
  step with loop as ⟨r, b, w, hb, x, y⟩
  rw [if_pos hb]
  exact (WP.spec_ok _).2 ⟨r, rfl, x, y⟩

end Refine.Nunatak.Engine
