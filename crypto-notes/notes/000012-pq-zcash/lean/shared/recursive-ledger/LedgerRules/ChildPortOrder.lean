import LedgerRules.UniqueRun
import LedgerRules.ConfigEventAll
import LedgerRules.ChildLinearWires
import LedgerRules.ChildOrderTest
/-! The order condition for the history child: port, mask and tree 0 precede every coin that is read; the wires of the row's BLAKE3 call are linear in committed bits; only p12 is uncommitted. -/
open Classical
namespace CompiledCircuits.MaskedVerifierText
open TowerField TowerProofs TowerProofs.ChildLayoutSteps
open Rows (In Out)
open CompiledCircuits.HiddenVerifierText (On Bd)
variable {N : HF} {C : Log In Cell} {t : Text} {A : (ℕ → K) → Prop} {σ : ℕ → K}
/-- L (newest first) is one hash chain of the log: each input holds the output of the step before -/
def Ch (N : HF) (C : Log In Cell) : List (In × Cell) → Prop | [] => True | e :: L => N.Tx C L e.1 ∧ C e
theorem go_chain : ∀ {l μ a v L suf o}, N.fmt.Acc C () (TowerProofs.ChildLayoutSteps.norm (go t A l μ a) v) (N.past L) suf o → On σ o → Ch N C L → ∃ M, N.past L ++ suf = N.past (M ++ L) ∧ Ch N C (M ++ L) ∧ M.reverse.map (w8 ·.1) = l.map (mw σ)
  | [], _, _, _, _, _, _, h, _, c => ⟨[], by simp [(nil_acc h).1], c, rfl⟩
  | _ :: _, _, _, _, L, _, _, h, p, _ => by
    obtain ⟨z, r, y, c, _, _, _, _, rfl, ⟨L', x, e⟩, m, u, h⟩ := step_acc h
    obtain ⟨rfl, rfl, f⟩ := spl' e; cases past_inj f
    obtain ⟨M, a, b, d⟩ := go_chain (L := (z, c) :: L) h p ⟨x, m⟩
    exact ⟨M ++ [(z, c)], by simpa [HF.past] using a, by simpa using b, by simp [← d, mw, w8_on fun e n => p e (go_sub h (u (List.mem_append_right _ n)))]⟩
theorem rootNone {n} (h : ∀ i < n, N.cm i = 0) (k : N.cm n ≠ 0) : ∀ L : List (In × Cell), (L.length ≤ n → roots (N.past L) = []) ∧ (n < L.length → (roots (N.past L))[0]? = some (((L.reverse.map (·.1)).take (n + 1)).drop (n + 1 - N.cm n)))
  | [] => ⟨fun _ => rfl, nofun⟩
  | e :: L => by
    have i := rootNone h k L; simp only [HF.past, roots_append, roots, HF.rroot, List.append_nil, HF.rs, List.length_map, List.length_cons]
    refine ⟨fun l => by simp [i.1 (by omega), h L.length (by omega)], fun l => ?_⟩
    obtain rfl | l := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l)
    · rw [i.1 le_rfl, if_neg k, List.take_of_length_le (l := List.map _ _) (by simp), List.reverse_take]; simp
    · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 (i.2 l)).1, i.2 l, List.reverse_cons, List.map_append, List.take_append_of_le_length (by simp; omega)]
/-- ORDER -/
theorem order {n tr a} (k : firstOk t n = true) (h : (hf t).fmt.Acc C () (TowerProofs.ChildLayoutSteps.norm (go t A t.sp 0 []) default) [] tr a) (p : On σ a) : ∃ L, tr = (hf t).past L ∧ Ch (hf t) C L ∧ let z := L.reverse.map (·.1)
    n < z.length ∧ (z.take 7).flatMap w8 = (HiddenChild.pc t).map σ ∧ (roots tr)[0]? = some ((z.take (n + 1)).drop 7) := by
  obtain ⟨L, e, c, w⟩ := go_chain (L := []) h p trivial; simp only [firstOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at k
  have l : L.length = t.sp.length := by simpa using congrArg List.length w
  rw [List.append_nil] at e c; obtain rfl : tr = _ := e; have b : (hf t).cm n = n - 6 := k.1.2.2
  have := k.1.1; have := k.1.2.1
  refine ⟨L, rfl, c, by simp; omega, ?_, ((rootNone (n := n) (fun i j => ?_) (by omega) L).2 (by omega)).trans (by rw [b, show n + 1 - (n - 6) = 7 by omega])⟩
  · rw [HiddenChild.pc, List.map_flatMap, List.flatMap_def, List.flatMap_def, List.map_take, List.map_take, List.map_map]; exact congrArg (fun x => (List.take 7 x).flatten) w
  · have := k.2 (t.sp[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [List.getElem?_take, j])); simpa [show i < t.sp.length by omega] using this.1
end CompiledCircuits.MaskedVerifierText
namespace LedgerRules.ChainCircuits.ChildWeights
open First ByteBridge BlakeCompression
def s0 : List ℕ := [89, 90, 91, 92, 85, 86, 87, 88, 95, 96, 93, 94, 81, 82, 83, 84]
def m0 : List ℕ := 63 :: .replicate 15 0
/-- the names of the 560 inner words and of the last state -/
def nmW := (First.run 0 (gN adds nodes 64) 7 m0 ([], s0)).getD default
theorem nm_ok : ok adds nodes 352 64 s0 m0 = true := by decide +kernel
/-- WIRES of the call finB ka j = cmp 0 (lf 32 10) ka (j, 0, 0, 0) 0 of a live row -/
theorem wires {L : Tab} (H : L.Holds) {i} (hi : i < L.R) (s : L.s2 i 24 = true) : let φ := lin nodes 352 (L.T i)
    First.run 0 gW 7 (toL (un ⟨L.T i 270 &&& 0xffffff, 0, 0, 0⟩ .z)) ([], toL (un (L.ka i) ⟨IV.a, IV.b, 0, lf 32 10⟩)) = some (nmW.1.map φ, nmW.2.map φ) := by
  obtain ⟨v, z, hv, N, B⟩ := H.add i hi
  obtain ⟨-, -, -, a4, a5, a6, a7, a8, -⟩ := q7; unfold Tab.s2 at s
  replace a4 := H.at hi a4; replace a5 := H.at hi a5; replace a6 := H.at hi a6; replace a7 := H.at hi a7; replace a8 := H.at hi a8
  eqn a4 [s]; eqn a5 [s]; eqn a6 [s]; eqn a7 [s]; eqn a8 [s]
  have w := hi_zero (Nat.lt_trans (low_lt (L.T i 270)) (by omega)); have u : v 63 = lo (L.T i 270 &&& 0xffffff) := (hv 62 (by omega)).trans (by rw [← lo_ww, ← a4]; rfl)
  dsimp only; rw [nmW, ← wires_lin nm_ok z hv N (fun e m => (B e m).eq) ((hv 63 (by omega)).trans (by rw [u, ← UInt32.zero_xor (a := lo _), ← w, ← hi_ww, ← a4]; rfl))]
  have e : ∀ h < 352, v (h + 1) = _ := hv
  simp only [s0, m0, List.map, List.replicate, z, u, e 80, e 81, e 82, e 83, e 84, e 85, e 86, e 87, e 88, e 89, e 90, e 91, e 92, e 93, e 94, e 95, Nat.reduceLT, half, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, if_true, Nat.reduceEqDiff, if_false, ← a5, ← a6, ← a7, ← a8, toL, un, w]; rfl
/-- UNCOMMITTED: the relation reads the permutation only at out i lam, on limbs of the row -/
theorem only_p12 {L : Tab} {Kq} (h : ∀ i lam, Kq ((List.range 21).map fun ln => match inSrc lam ln with | some w => L.T i w | none => 0) = L.out i lam) : Tab.Holds {L with Kp := Kq} ↔ L.Holds := by
  have e : ∀ i lam q ka a b c, Tab.Eqn {L with Kp := Kq} i lam q ka a b c ↔ L.Eqn i lam q ka a b c := fun i lam _ _ _ _ _ => by unfold Tab.Eqn; rw [← h i lam]; rfl
  have s : ∀ n, Tab.stSum {L with Kp := Kq} n = L.stSum n := fun n => by induction n <;> simp [Tab.stSum, *]
  exact ⟨fun x => ⟨fun _ a _ b _ c _ d => (e ..).1 (x.1 _ a _ b _ c _ d), s _ ▸ x.2, x.3, x.4⟩, fun x => ⟨fun _ a _ b _ c _ d => (e ..).2 (x.1 _ a _ b _ c _ d), (s _).trans x.2, x.3, x.4⟩⟩
end LedgerRules.ChainCircuits.ChildWeights
namespace CompiledCircuits.HiddenChild
open TowerField TowerProofs LedgerRules.ChainCircuits LedgerRules.ChainCircuits.ChildWeights LedgerRules.ChainCircuits.First BlakeCompression BlakeCipher ByteBridge
/-- the arithmetic of the text names no coin of round 0 (step 6) -/
theorem no_coin (S a s s' r) : inOf S ((a, s) :: r) = inOf S ((a, s') :: r) := by
  have d : ∀ x k, 0 < k → List.drop k (x :: r) = r.drop (k - 1) := fun _ k h => by cases k; omega; rfl
  simp (disch := omega) only [inOf, sl, d, List.take_succ_cons, List.take_zero, List.flatMap_cons]
attribute [local irreducible] text MaskedVerifierText.go ChildOpening.recOf MaskedVerifierText.DecU MaskedVerifierText.L0 TowerProofs.HiddenFolds.Lv.Cand nmW
/-- f lies near the first tree of tr, a run in the log on the words σ (list or unique decode) -/
def At (pk : W4) (D : Finset (Rows.In × TowerProofs.ChildLayoutSteps.Cell)) (σ : ℕ → K) (tr : (MaskedVerifierText.hf (text (SP pk))).fmt.Tr) (f : ℕ → FF) : Prop := let t := text (SP pk); let l := MaskedVerifierText.L0 HiddenFolds.s0 64 8 54 ((pc t).map σ)
  (∃ a, (MaskedVerifierText.hf t).fmt.Acc (· ∈ D) () (TowerProofs.ChildLayoutSteps.norm (MaskedVerifierText.go t (Ar (SP pk)) t.sp 0 []) default) [] tr a ∧ HiddenVerifierText.On σ a) ∧ ∃ u ∈ ((MaskedVerifierText.hf t).fmt.tabs (· ∈ D) () tr)[0]?, l.Cand HiddenFolds.ptE 7 (l.orc [u] 0) f
theorem Got.at {pk D σ f} (g : Got pk D σ f) : ∃ tr, At pk D σ tr f := have ⟨tr, a, h, p, d⟩ := g; ⟨tr, ⟨a, h, p⟩, MaskedVerifierText.DecU.near (by decide) d⟩
/-- FIRST -/
theorem first {pk n D σ tr f} (k : MaskedVerifierText.firstOk (text (SP pk)) n = true) (g : At pk D σ tr f) : let N := MaskedVerifierText.hf (text (SP pk)); let x := (pc (text (SP pk))).map σ; let T := tabOf 14 pk x ((RH pk).W f)
    (∃ L, tr = N.past L ∧ MaskedVerifierText.Ch N (· ∈ D) L ∧ let z := L.reverse.map (·.1); n < z.length ∧ (z.take 7).flatMap TowerProofs.ChildLayoutSteps.w8 = x ∧
      let l := MaskedVerifierText.L0 HiddenFolds.s0 64 8 54 x; l.Cand HiddenFolds.ptE 7 (l.orc [N.fmt.tab (· ∈ D) () 0 ((z.take (n + 1)).drop 7)] 0) f) ∧
    (∀ a s s' r, inOf (SP pk) ((a, s) :: r) = inOf (SP pk) ((a, s') :: r)) ∧
    (∀ i a z, z < 64 → (ChildWeights.tb (T.T i a) z ↔ HiddenFolds.cd (f (OracleLayers.gath (kap 12 2) ((z + 64 * a) / 32 + 1024 * i))) ((z + 64 * a) % 32) = 1)) ∧
    (∀ U U' h, lin nodes 352 (fun i => U i ^^^ U' i) h = lin nodes 352 U h ^^^ lin nodes 352 U' h) ∧
    (T.Holds → ∀ i < T.R, T.s2 i 24 → let j := T.T i 270 &&& 0xffffff; let φ := lin nodes 352 (T.T i); w4 (T.T i) 240 = finB (T.ka i) j ∧
      First.run 0 gW 7 (First.toL (un ⟨j, 0, 0, 0⟩ .z)) ([], First.toL (un (T.ka i) ⟨IV.a, IV.b, 0, lf 32 10⟩)) = some (nmW.1.map φ, nmW.2.map φ)) ∧
    ∀ Kq, (∀ i lam, Kq ((List.range 21).map fun ln => match inSrc lam ln with | some w => T.T i w | none => 0) = T.out i lam) → (Tab.Holds {T with Kp := Kq} ↔ T.Holds) := by
  obtain ⟨⟨a, h, p⟩, u, m, d⟩ := g; obtain ⟨L, rfl, c, l, x, r⟩ := MaskedVerifierText.order k h p
  refine ⟨⟨L, rfl, c, l, x, ?_⟩, no_coin _, fun i a z l => ?_, lin_xor _ _, fun H i hi s => ⟨(f_live H hi s).2.2.2.2.1, wires H hi s⟩, fun _ => only_p12⟩
  · rw [Fmt.tabs, List.getElem?_mapIdx, r] at m; cases m; exact d
  · simp only [tabOf, tb_ofB _ _ _ le_rfl, l, decide_true, Bool.true_and, decide_eq_true_eq]; rfl
#print axioms first
#print axioms LedgerRules.ChainCircuits.First.run_rnds
end CompiledCircuits.HiddenChild
