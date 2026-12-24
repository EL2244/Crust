import TowerProofs.LogBefore
import LedgerRules.ChildPortOrder
open Classical
namespace LedgerRules.ChainCircuits.ChildWeights
open First ByteBridge BlakeCompression
/-- dead rows: the same names, on a state with IV, counter, length, flags all 0 -/
theorem wires0 {L : Tab} (H : L.Holds) {i} (hi : i < L.R) (s : L.s2 i 24 = false) : let φ := lin nodes 352 (L.T i)
    First.run 0 gW 7 (toL (un ⟨L.T i 270 &&& 0xffffff, 0, 0, 0⟩ .z)) ([], toL (un (L.ka i) ⟨0, 0, 0, 0⟩)) = some (nmW.1.map φ, nmW.2.map φ) := by
  obtain ⟨v, z, hv, N, B⟩ := H.add i hi
  obtain ⟨-, -, -, a4, a5, a6, a7, a8, -⟩ := q7; unfold Tab.s2 at s
  have k : (bU false = 1) = False := by decide
  replace a4 := H.at hi a4; replace a5 := H.at hi a5; replace a6 := H.at hi a6; replace a7 := H.at hi a7; replace a8 := H.at hi a8
  eqn a4 [s, k, if_false, Bool.false_eq_true]; eqn a5 [s, k, if_false, Bool.false_eq_true]; eqn a6 [s, k, if_false, Bool.false_eq_true]; eqn a7 [s, k, if_false, Bool.false_eq_true]; eqn a8 [s, k, if_false, Bool.false_eq_true]
  have w := hi_zero (Nat.lt_trans (low_lt (L.T i 270)) (by omega)); have u : v 63 = lo (L.T i 270 &&& 0xffffff) := (hv 62 (by omega)).trans (by rw [← lo_ww, ← a4]; rfl)
  dsimp only; rw [nmW, ← wires_lin nm_ok z hv N (fun e m => (B e m).eq) ((hv 63 (by omega)).trans (by rw [u, ← UInt32.zero_xor (a := lo _), ← w, ← hi_ww, ← a4]; rfl))]
  have e : ∀ h < 352, v (h + 1) = _ := hv
  simp only [s0, m0, List.map, List.replicate, z, u, e 80, e 81, e 82, e 83, e 84, e 85, e 86, e 87, e 88, e 89, e 90, e 91, e 92, e 93, e 94, e 95, Nat.reduceLT, half, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, if_true, Nat.reduceEqDiff, if_false, ← a5, ← a6, ← a7, ← a8, toL, un, w]; rfl
#print axioms wires0
/-- the statement is blind to the function: it holds for a table whose lane is BLAKE3 -/
example (L : Tab) (Kq) : let M : Tab := {L with Kp := fun l => cmp (l.getD 0 0) (l.getD 1 0) IV IV IV}; (∀ i lam, Kq ((List.range 21).map fun ln => match inSrc lam ln with | some w => M.T i w | none => 0) = M.out i lam) → (Tab.Holds {M with Kp := Kq} ↔ M.Holds) := only_p12
end LedgerRules.ChainCircuits.ChildWeights
namespace CompiledCircuits.HiddenChild
open TowerField TowerProofs LedgerRules.ChainCircuits LedgerRules.ChainCircuits.ChildWeights
theorem off : ∀ u, ¬ MaskedVerifierText.Slice u (ByteBridge.lf 32 10).toBitVec ∧ ¬ MaskedVerifierText.Slice u (ByteBridge.lf 40 27).toBitVec := fun _ => ⟨fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide)⟩
/-- round 0 ends at step 6 and the steps 7..n-1 end no round -/
theorem rnd0 {t : MaskedVerifierText.Text} {n} (k : MaskedVerifierText.firstOk t n = true) : ∃ s b, rounds t.sp [] = (pc t, s) :: rounds (t.sp.drop n) b := by
  simp only [MaskedVerifierText.firstOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at k
  have h : ∀ i (j : i < n), (t.sp[i]'(by omega)).hi = decide (i = 6) := fun i j => by
    have := k.2 (t.sp[i]'(by omega), i) (List.mem_zipIdx_iff_getElem?.2 (by simp [List.getElem?_take, j])); have := this.2.2.2.2; dsimp only at this; by_cases c : i = 6 <;> simp_all
  have g : ∀ (u r : List MaskedVerifierText.Sp) b, (∀ s ∈ u, s.hi = false) → rounds (u ++ r) b = rounds r (b ++ u.flatMap fun s => List.range' (256 * s.b + 168) 8) := fun u r => by
    induction u with | nil => simp | cons s u ih => exact fun b a => by rw [List.cons_append, rounds, if_neg (by simp [a]), ih _ fun _ m => a _ (.tail _ m)]; simp
  have l : 6 < t.sp.length := by omega
  have e : t.sp = t.sp.take 6 ++ t.sp[6] :: (((t.sp.take n).drop 7) ++ t.sp.drop n) := by
    rw [← List.drop_append_of_le_length (by simp; omega), List.take_append_drop, ← List.drop_eq_getElem_cons, List.take_append_drop]
  refine ⟨t.sp[6], ((t.sp.take n).drop 7).flatMap fun s => List.range' (256 * s.b + 168) 8, (congrArg (rounds · []) e).trans ?_⟩
  rw [g _ _ _ (fun s m => ?_), rounds, if_pos (by rw [h 6 k.1.1]; rfl), g _ _ _ (fun s m => ?_), pc, List.take_succ_eq_append_getElem l, List.flatMap_append, List.flatMap_singleton, List.nil_append, List.nil_append]
  · obtain ⟨i, c, rfl⟩ := List.getElem_of_mem m; simp at c ⊢; rw [h _ (by omega)]; simp; omega
  · obtain ⟨i, c, rfl⟩ := List.getElem_of_mem m; simp at c ⊢; rw [h _ (by omega)]; simp; omega
#print axioms rnd0
/-- a step that passes the test hands the rest of the verifier nothing of its cell but, if hi, four words bound to columns 180..183 -/
theorem go_blind {t A} {s : MaskedVerifierText.Sp} {l μ a} (h : s.cm = 0 ∧ s.sq = [] ∧ s.ix.isEmpty ∧ s.g = 0) : MaskedVerifierText.go t A (s :: l) μ a = .send 8 fun m => .coin 0 fun c => MaskedVerifierText.go t A l (if s.b = t.mb then (MaskedVerifierText.pad 8 m).getD t.mi 0 else μ)
    (a ++ (List.range' (256 * s.b + 168) 8).zip (MaskedVerifierText.pad 8 m) ++ if s.hi then (List.range' (256 * s.b + 180) 4).zip (c 0).hi.l else []) := by
  rw [MaskedVerifierText.go]; simp [h.1, h.2.1, List.isEmpty_iff.1 h.2.2.1, h.2.2.2, MaskedVerifierText.pos, MaskedVerifierText.reads]
#print axioms go_blind
/-- the symbols of f are the sums of their bits -/
theorem bits {pk D σ tr f} (g : At pk D σ tr f) (i) : f i = ∑ z ∈ Finset.range 32, HiddenFolds.TF z * HiddenFolds.cd (f i) z :=
  have ⟨_, _, _, c⟩ := g; HiddenFolds.cd_ex.choose_spec.2 _ (HiddenFolds.Lv.ds (HiddenFolds.q_ok HiddenFolds.hcChild.1.2.1 _ _) HiddenFolds.φ (fun _ => HiddenFolds.φ_pt _) (HiddenFolds.dec0_fix 64) c i)
#print axioms bits
attribute [local irreducible] text MaskedVerifierText.go MaskedVerifierText.L0 nmW
/-- firstCoins: first, and the coin clauses -/
theorem firstCoins {pk n D σ tr f} (k : MaskedVerifierText.firstOk (text (SP pk)) n = true) (o : okAll (chid pk) = true) (g : At pk D σ tr f) : let t := text (SP pk); let R := RH pk; let T := tabOf 14 pk ((pc t).map σ) (R.W f); type_of% (first k g) ∧
    (∃ b, ∀ s, inp (SP pk) = inOf (SP pk) ((pc t, s) :: rounds (t.sp.drop n) b)) ∧
    (∀ i < n, ∀ s ∈ t.sp[i]?, ∀ l μ a, MaskedVerifierText.go t (Ar (SP pk)) (s :: l) μ a = .send 8 fun m => .coin 0 fun c => MaskedVerifierText.go t (Ar (SP pk)) l (if s.b = t.mb then (MaskedVerifierText.pad 8 m).getD t.mi 0 else μ)
      (a ++ (List.range' (256 * s.b + 168) 8).zip (MaskedVerifierText.pad 8 m) ++ if i = 6 then (List.range' (256 * s.b + 180) 4).zip (c 0).hi.l else [])) ∧
    (t.mi = 6 ∧ (∀ s ∈ sl t.sp 6 1, s.b = t.mb) ∧ ∀ s ∈ t.sp.drop 7, s.b ≠ t.mb) ∧ (∀ i, f i = ∑ z ∈ Finset.range 32, HiddenFolds.TF z * HiddenFolds.cd (f i) z) ∧ type_of% off ∧
    (∀ (H : T.Holds) i (l : i < T.R) (s : T.s2 i 24 = false), type_of% (wires0 H l s)) ∧
    R.nr = 12 ∧ (∀ w a j, R.st w a 0 = KeccakLincheck.wire 15 (R.pl a) w ∧ R.st w a (j + 1) = KeccakPerm.layB 0 1 (R.st w a j) (KeccakPerm.RC.getD (12 + j) 0)) ∧ ∀ x w, R.tb x w = ⟨fun n z q => TowerProofs.ip 15 (R.A z q) (w n),
      fun j n z q => TowerProofs.ip 15 (R.B j z q) (w n) + R.P x j q + (if q / 2 ^ 4 ≤ 4 then 1 else 0) * KeccakLincheck.dt (R.ou j) (R.st (w n) (q % 2 ^ 4) 12), fun k j n z q => TowerProofs.ip 15 (R.C k j z q) (w n)⟩ := by
  obtain ⟨s, b, e⟩ := rnd0 k; refine ⟨first k g, ⟨b, fun _ => by rw [inp, e, no_coin]⟩, fun i l s m _ _ _ => ?_, ?_, bits g, off, fun H _ l s => wires0 H l s, rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  · have := of_decide_eq_true (List.all_eq_true.1 (Bool.and_eq_true_iff.1 k).2 (s, i) (List.mem_zipIdx_iff_getElem?.2 (by rwa [List.getElem?_take_of_lt l]))); rw [go_blind ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩]; simp only [show s.hi = true ↔ i = 6 from this.2.2.2.2]
  · have := (Bool.and_eq_true_iff.1 o).1; simp only [okS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, a⟩, b⟩, c⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := this; exact ⟨c.2.2.2, fun s m => (a s m).2, fun s m => (b s m).1⟩
theorem ch_drop {N C} : ∀ (M : List _) {L}, MaskedVerifierText.Ch N C (M ++ L) → MaskedVerifierText.Ch N C L
  | [], _, h => h
  | _ :: M, L, h => ch_drop M (by have : N.Tx C (M ++ L) _ := h.1; generalize M ++ L = u at this ⊢; cases this with | start => trivial | more a b => exact ⟨a, b⟩)
/-- Log time: w = the log in time order. If w has no flips and the call e of step n (the first coin) is new, the older log l already holds steps 0..n-1 and the whole table of tree 0 -/
theorem first_time {pk n σ tr f} {w : List _} (k : MaskedVerifierText.firstOk (text (SP pk)) n = true) (g : At pk (fs w) σ tr f) : let N := MaskedVerifierText.hf (text (SP pk)); N.sig.NoFlip w → ∃ M e L, tr = N.past (M ++ e :: L) ∧ L.length = n ∧ e ∈ w ∧
    ∀ m l, w = m ++ e :: l → e ∉ l → (∀ x ∈ L, x ∈ l) ∧ ∀ r ∈ (roots tr)[0]?, N.fmt.tab (· ∈ fs w) () 0 r = N.fmt.tab (· ∈ fs l) () 0 r := fun h => by
  obtain ⟨⟨a, u, p⟩, -⟩ := g; obtain ⟨L, rfl, c, l, -, r⟩ := MaskedVerifierText.order k u p; simp only [List.length_map, List.length_reverse] at l
  obtain ⟨M, e, L, rfl, rfl⟩ : ∃ M e L', L = M ++ e :: L' ∧ L'.length = n := ⟨L.take (L.length - n - 1), L[L.length - n - 1], L.drop (L.length - n - 1 + 1), by simp, by simp; omega⟩
  have d := ch_drop M c; refine ⟨M, e, L, rfl, rfl, mem_fs.1 d.2, ?_⟩; rintro m l rfl x
  have q := of_decide_eq_true (Bool.and_eq_true_iff.1 k).1
  have z : ∀ M, (roots ((MaskedVerifierText.hf (text (SP pk))).past (M ++ e :: L)))[0]? = (roots ((MaskedVerifierText.hf (text (SP pk))).past L ++ [.msg e.1] ++ ((MaskedVerifierText.hf (text (SP pk))).rs (L.map (·.1)) e.1).map .root))[0]? ∧ 0 < (roots ((MaskedVerifierText.hf (text (SP pk))).past (M ++ e :: L))).length := fun M => by
    induction M with
    | nil => exact ⟨by simp [TowerProofs.ChildLayoutSteps.HF.past, roots_append, roots], by simp only [List.nil_append, TowerProofs.ChildLayoutSteps.HF.past, roots_append, TowerProofs.ChildLayoutSteps.HF.rroot, TowerProofs.ChildLayoutSteps.HF.rs, List.length_map]; rw [if_neg (by omega)]; simp⟩
    | cons y M i => simp only [List.cons_append, TowerProofs.ChildLayoutSteps.HF.past, List.append_assoc, roots_append (TowerProofs.ChildLayoutSteps.HF.past ..)] at i ⊢; exact ⟨(List.getElem?_append_left i.2).trans i.1, by rw [List.length_append]; omega⟩
  have y := (MaskedVerifierText.hf _).fmt.tab_before (x := ()) x h ⟨L, d.1, rfl⟩ ((z M).1.symm.trans r); obtain ⟨L', t, v⟩ := y.1
  cases MaskedVerifierText.past_inj (MaskedVerifierText.spl' v).2.2; exact ⟨fun x m => mem_fs.1 (t.is.2 x m), fun _ m => by cases r.symm.trans m; exact y.2⟩
#print axioms first_time
#print axioms firstCoins
end CompiledCircuits.HiddenChild
