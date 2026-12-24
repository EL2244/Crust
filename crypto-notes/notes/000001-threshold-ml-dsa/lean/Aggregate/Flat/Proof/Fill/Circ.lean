import Aggregate.Flat.Proof.Fill.Ends
import Aggregate.Flat.Proof.Fill.RunA
import Aggregate.Flat.Proof.Fill.RunB
import Aggregate.Flat.Proof.Fill.RunC
import Aggregate.Flat.Proof.Fill.RunD
import Aggregate.Flat.Proof.Fill.RunE
import Aggregate.Flat.Proof.Fill.RunF
import Aggregate.Flat.Proof.Fill.RunG
import Aggregate.Flat.Proof.Slot
open Aggregate.Circuit.Rounds.Zerocheck

/-! # A prover fills a slot -/

namespace Aggregate.Full
open Aggregate.Circuit Aggregate.Circuit.Ring Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Flat

/-- All terms and the constant lie under the mask. -/
def within (m : W) (e : WordExpr) : Bool := Nat.beq (e.konst &&& ~~~m).toNat 0 && e.terms.all fun
  | .rot _ k r => Nat.beq (k.rotateLeft r &&& ~~~m).toNat 0
  | .spread _ _ k => Nat.beq (k &&& ~~~m).toNat 0
theorem within_bit {m : W} {e : WordExpr} (h : within m e = true) (z : ℕ → W) {i : ℕ} (hi : i < 64)
    (hm : m.getLsbD i = false) : (e.eval z).getLsbD i = false := by
  have off {k : W} (h : Nat.beq (k &&& ~~~m).toNat 0 = true) : k.getLsbD i = false := by
    have := congrArg (·.getLsbD i) (BitVec.eq_of_toNat_eq (y := 0) (Nat.eq_of_beq_eq_true h))
    simpa only [BitVec.getLsbD_and, BitVec.getLsbD_not, hm, hi, decide_true, Bool.not_false, Bool.and_true,
      BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero] using this
  rw [within, Bool.and_eq_true, List.all_eq_true] at h
  rw [WordExpr.eval, BitVec.getLsbD_xor, off h.1, Bool.false_xor]
  have h2 := h.2
  clear h
  generalize e.terms = l at h2
  induction l with
  | nil => simp [evalTerms]
  | cons t l ih =>
    rw [evalTerms, BitVec.getLsbD_xor, ih fun t ht => h2 t (List.mem_cons_of_mem _ ht), Bool.xor_false]
    have := h2 t List.mem_cons_self
    cases t with
    | rot j k r => rw [Term.eval, rotl_and, BitVec.getLsbD_and, off this, Bool.and_false]
    | spread j b k => rw [Term.eval]; split_ifs; exacts [off this, BitVec.getLsbD_zero]
theorem b3_within : (decodeList ++ countList).all (fun x => within x.2.2.2 x.1 && within x.2.2.2 x.2.2.1) = true := by
  decide +kernel
theorem units_ranked : circuit.units.length = 10 ∧ ∀ k : Fin 10, ∀ u ∈ circuit.units[k.val]?, u.t0 = 24 * k ∧ u.rc = RC ∧
    ∀ l : Fin 25, (u.input l).terms.all (fun t => Nat.blt (hi (word t)) (hi (24 * k))) = true := by decide +kernel

theorem eval_low {n : ℕ} {z z' : ℕ → W} (h : Below rank n z z') {e : WordExpr}
    (he : e.terms.all (fun t => Nat.blt (hi (word t)) n) = true) : e.eval z = e.eval z' := by
  have e0 : ∀ w, (hot hi n e).eval w = 0 := fun w => by
    rw [hot, List.filter_eq_nil_iff.2 fun t ht a => by
      have := List.all_eq_true.1 he t ht
      rw [Nat.blt_eq] at this; rw [Nat.ble_eq] at a; omega]
    simp [WordExpr.eval, evalTerms]
  rw [eval_split hi n e, eval_split hi n e z', e0, e0, cold_congr rank hi rank_le le_rfl h]
theorem rank_state {l t : ℕ} (hl : l < 25) (ht : t < 240) (s : ℕ) : rank (l * 256 + t) s = hi t := by
  have a : (l * 256 + t) % 256 = t := by omega
  simp only [rank, hi, a, Nat.mod_eq_of_lt (show t < 256 by omega), Nat.blt_eq.mpr (show l * 256 + t < 6400 by omega),
    Nat.blt_eq.mpr (show t < 6400 by omega), Nat.blt_eq.mpr ht, cond_true]

/-- The parts that `on` names define their bits, beside rules `G` for other bits. -/
theorem rows_filled (on : ℕ → Bool) (G : ℕ → ℕ → Option ((ℕ → W) → Bool))
    (hG : ∀ j s, ∀ f ∈ G j s, ∀ z z', Below rank (rank j s) z z' → f z = f z') (z₀ : ℕ → W) : ∃ z : ℕ → W,
    (∀ j, ∀ s < 64, (free j s && on (tag j)) = false → (z j).getLsbD s = (G j s).elim ((z₀ j).getLsbD s) (· z)) ∧
    ∀ k < 8, on k = true → ∀ x ∈ part k, ∀ i < 64, x.2.getLsbD i = true → At x.1 z i := by
  have runs : ∀ k < 8, Runs k := fun k hk => by
    interval_cases k; exacts [runs0, runs1, runs2, runs3, runs4, runs5, runs6, runs7]
  have mem {k} (h : k ∈ (List.range 8).filter on) : k < 8 ∧ on k = true := by simpa using h
  have spec := fun k (hk : k ∈ (List.range 8).filter on) => run_spec (runs k (mem hk).1) (by simp)
  have mono {k x i p} (hk : k ∈ (List.range 8).filter on)
      (o : out rank lo hi (fun j s => free j s && Nat.beq (tag j) k) x i = some p) :
      out rank lo hi (fun j s => free j s && on (tag j)) x i = some p ∧ tag p.1 = k :=
    ⟨out_mono (fun _ _ h => by
      rw [Bool.and_eq_true] at h ⊢; exact ⟨h.1, Nat.eq_of_beq_eq_true h.2 ▸ (mem hk).2⟩) o,
      Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ ▸ (out_lt o).1).2⟩
  obtain ⟨z, h1, h2⟩ := solve_rows (free := fun j s => free j s && on (tag j)) (lo := lo) rank_le
    (l := ((List.range 8).filter on).flatMap fun k => places (part k))
    (fun e he => by
      simp only [places, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at he
      obtain ⟨_, -, _, -, i, hi, rfl⟩ := he; exact hi.1)
    (fun e he => by
      obtain ⟨k, hk, he⟩ := List.mem_flatMap.1 he
      obtain ⟨p, o, -⟩ := (spec k hk).1 e he
      rw [(mono hk o).1]; rfl)
    (List.pairwise_flatMap.2 ⟨fun k hk => ((spec k hk).2.imp_of_mem fun {a b} ha hb h => by
        obtain ⟨p, o, -⟩ := (spec k hk).1 a ha
        obtain ⟨p', o', -⟩ := (spec k hk).1 b hb
        rwa [(mono hk o).1, (mono hk o').1, ← o, ← o']),
      (List.pairwise_lt_range.filter on).imp_of_mem fun {k k'} hk hk' lt a ha b hb h => by
        obtain ⟨p, o, -⟩ := (spec k hk).1 a ha
        obtain ⟨p', o', -⟩ := (spec k' hk').1 b hb
        rw [(mono hk o).1, (mono hk' o').1, Option.some.injEq] at h
        exact lt.ne ((mono hk o).2.symm.trans (h ▸ (mono hk' o').2))⟩) G hG z₀
  refine ⟨z, h1, fun k hk ho x hx i hi hm => h2 (x.1, i) ?_⟩
  simp only [places, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨k, ⟨hk, ho⟩, x, hx, i, ⟨hi, hm⟩, rfl⟩

/-- The rule for a bit of a state: one round on the state before it, or on the input of its unit. -/
def turn (U : List Call) (j s : ℕ) : Option ((ℕ → W) → Bool) := if h : j < 6400 ∧ j % 256 < 240 ∧ s < 64 then
  (U[j % 256 / 24]?).map fun u z => rnd (u.prev tl z (j % 256 % 24)) (RC.getD (j % 256 % 24) 0)
    ⟨j / 256 % 5, Nat.mod_lt _ (by norm_num)⟩ ⟨j / 256 / 5, by omega⟩ ⟨s, h.2.2⟩ else none
theorem round_low {U : List Call} {j s : ℕ} {f} (hf : f ∈ turn U j s) {w w' : ℕ → W}
    (t0 : ∀ k : Fin 10, ∀ u ∈ U[k.val]?, u.t0 = 24 * k)
    (h0 : ∀ k : Fin 10, j % 256 = 24 * k → ∀ u ∈ U[k.val]?, ∀ l, (u.input l).eval w = (u.input l).eval w')
    (h1 : j % 256 < 240 → j % 256 % 24 ≠ 0 → ∀ l < 25, ∀ s, (w (l * 256 + (j % 256 - 1))).getLsbD s =
      (w' (l * 256 + (j % 256 - 1))).getLsbD s) : f w = f w' := by
  simp only [turn] at hf
  split_ifs at hf with h
  swap
  · cases hf
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hf
  refine congrArg (fun A => rnd A _ _ _ _) ?_
  unfold Call.prev
  split_ifs with c
  · funext x y s
    exact congrArg (·.getLsbD s) (h0 ⟨j % 256 / 24, by omega⟩ (by simp only; omega) u hu _)
  · funext x y s
    have := x.2
    have := y.2
    have := h1 h.2.1 c (x + 5 * y) (by omega) s
    rwa [show j % 256 - 1 = u.t0 + j % 256 % 24 - 1 by rw [t0 ⟨j % 256 / 24, by omega⟩ u hu]; simp only; omega] at this
theorem round_ok {U : List Call} (len : U.length = 10) (t0 : ∀ k : Fin 10, ∀ u ∈ U[k.val]?, u.t0 = 24 * k ∧ u.rc = RC)
    {z z₀ : ℕ → W} (h : ∀ j < 6400, j % 256 < 240 → ∀ s < 64,
      (z j).getLsbD s = (turn U j s).elim ((z₀ j).getLsbD s) (· z)) : ∀ u ∈ U, u.Ok tl z := fun u hu r hr => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
  have hk' : k < 10 := len ▸ hk
  obtain ⟨t0, rc⟩ := t0 ⟨k, hk'⟩ _ (List.getElem?_eq_getElem hk)
  simp only at t0
  have r24 : r < 24 := by rw [rc] at hr; exact hr
  funext x y s
  have := x.2
  have := y.2
  have a : ((x + 5 * y) * 256 + (24 * k + r)) % 256 = 24 * k + r := by omega
  have b : ((x + 5 * y) * 256 + (24 * k + r)) / 256 = x + 5 * y := by omega
  show (z ((x + 5 * y) * 256 + (_ + r))).getLsbD s = _
  rw [t0, h _ (by omega) (by omega) s s.2]
  simp only [turn, a, b, show (24 * k + r) / 24 = k by omega, show (24 * k + r) % 24 = r by omega,
    List.getElem?_eq_getElem hk, Option.map_some]
  rw [dif_pos ⟨by omega, by omega, s.2⟩, Option.elim_some]
  have one (A : St) {c c' x x' y y'} (e : c = c') (e1 : x = x') (e2 : y = y') :
      rnd A c x y s = rnd A c' x' y' s := by rw [e, e1, e2]
  exact one _ (by simp only [rc, List.getD_eq_getElem _ _ (show r < RC.length from r24)])
    (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))
theorem state_kept {j : ℕ} (h : j < 6400) (h' : j % 256 < 240) (s : ℕ) : free j s = false := by
  simp only [free, Nat.blt_eq.mpr h, cond_true]
  exact Bool.eq_false_iff.2 fun a => by rw [Nat.blt_eq] at a; omega
theorem block_kept {j s : ℕ} (h : 7168 ≤ j) (hc : isC j s = false) : free j s = false := by
  simp only [free, hc, Bool.cond_eq_ite, Nat.blt_eq, if_neg (show ¬ j < 6400 by omega), Bool.or_false]
  exact Bool.eq_false_iff.2 fun a => by rw [Nat.blt_eq] at a; omega

/-- Each choice of the last 1,024 words, apart from the planes of `c`, extends to the states and to all defined bits. -/
theorem filled (z₀ : ℕ → W) : ∃ z : ℕ → W,
    (∀ j, 7168 ≤ j → ∀ s < 64, isC j s = false → (z j).getLsbD s = (z₀ j).getLsbD s) ∧
    (∀ u ∈ circuit.units, u.Ok circuit.tl z) ∧ ∀ k < 8, ∀ x ∈ part k, ∀ i < 64, x.2.getLsbD i = true → At x.1 z i := by
  obtain ⟨z, h1, h2⟩ := rows_filled (fun _ => true) (turn circuit.units) (fun j s f hf w w' hb => by
    have h : j < 6400 ∧ j % 256 < 240 := by
      by_contra h; rw [turn, dif_neg (by omega)] at hf; cases hf
    rw [show j = j / 256 * 256 + j % 256 by omega, rank_state (by omega) h.2] at hb
    refine round_low hf (fun k u hu => (units_ranked.2 k u hu).1)
      (fun k e u hu l => eval_low hb (e ▸ (units_ranked.2 k u hu).2.2 l)) fun a b l hl s => hb _ _ ?_
    rw [rank_state hl (by omega)]
    exact (by decide +kernel : ∀ t < 240, t % 24 ≠ 0 → hi (t - 1) < hi t) _ a b) z₀
  refine ⟨z, fun j hj s hs hc => ?_, round_ok units_ranked.1
    (fun k u hu => ⟨(units_ranked.2 k u hu).1, (units_ranked.2 k u hu).2.1⟩)
    fun j a b s hs => h1 j s hs (by rw [state_kept a b, Bool.false_and]), fun k hk => h2 k hk rfl⟩
  rw [h1 j s hs (by rw [block_kept hj hc, Bool.false_and]), turn, dif_neg (by omega), Option.elim_none]

/-- All defined bits hold. -/
def Defined (z : ℕ → W) : Prop := ∀ k < 8, ∀ x ∈ part k, ∀ i < 64, x.2.getLsbD i = true → At x.1 z i
/-- The same, apart from the selector and the glue. -/
def Later (z : ℕ → W) : Prop := ∀ k < 8, 0 < k → ∀ x ∈ part k, ∀ i < 64, x.2.getLsbD i = true → At x.1 z i
variable {z : ℕ → W}
theorem ok_of {x : AndW} (h : ∀ i < 64, x.2.2.2.getLsbD i = true → At x z i)
    (hm : ∀ i < 64, x.2.2.2.getLsbD i = false → (x.1.eval z).getLsbD i = false ∧ (x.2.2.1.eval z).getLsbD i = false) :
    x.Ok z := BitVec.eq_of_getLsbD_eq fun i hi => by
  cases c : x.2.2.2.getLsbD i
  · rw [BitVec.getLsbD_and, (hm i hi c).1, (hm i hi c).2, Bool.false_and]
  · exact h i hi c
theorem Defined.ok (h : Defined z) {k : ℕ} (hk : k < 8) {x : AndW} (hx : (x, x.2.2.2) ∈ part k)
    (hp : x ∈ row0 [] ++ glueAnds ++ selAnds ++ sibAnds8 sL) : x.Ok z :=
  ok_of (h k hk _ hx) fun i _ c => ⟨(pre_masked [] x hp z i c).1, (pre_masked [] x hp z i c).2.2⟩
theorem Later.ok (h : Later z) {k : ℕ} (hk : k < 8) (k0 : 0 < k) {x : AndW} (hx : (x, x.2.2.2) ∈ part k)
    (hp : x ∈ row0 [] ++ glueAnds ++ selAnds ++ sibAnds8 sL) : x.Ok z :=
  ok_of (h k hk k0 _ hx) fun i _ c => ⟨(pre_masked [] x hp z i c).1, (pre_masked [] x hp z i c).2.2⟩
theorem mem_full {l : List AndW} {x : AndW} (h : x ∈ l) : (x, x.2.2.2) ∈ full l := List.mem_map_of_mem h

theorem part_two : part 2 = full (step3 sLF) := by unfold part part2; simp only [List.getD_cons_succ, List.getD_cons_zero]
theorem part_seven : part 7 = full countList.dropLast := by
  unfold part part5; simp only [List.getD_cons_succ, List.getD_cons_zero]

theorem Defined.carries (h : Defined z) : ∀ g < 96, (row1W g).Ok z := fun g hg =>
  ok_of (h 0 (by omega) (row1W g, _) (mem_full (by
    simp only [List.mem_append, glueF, List.mem_map, List.mem_range]; exact .inl (.inr ⟨g, hg, rfl⟩))))
    fun i hi c => by rw [show (row1W g).2.2.2 = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes] at c; simp [hi] at c
theorem glue_of (one : ∀ g < 96, (row1W g).Ok z)
    (hx : ∀ g < 96, ∀ e, (nib (z (mw g)) e).b1 = true → nK (nib (z (jw g)) e) (nib (z (mw g)) e) = 0) :
    (∀ x ∈ glueAnds, x.Ok z) := by
  have two : ∀ g < 96, ∀ e, nRow2 (nib (z (jw g)) e) (nib (z (mw g)) e) (nib (z (cw g)) e) := fun g hg e => by
    obtain ⟨-, b, c⟩ := nib_complete _ _ (hx g hg e)
    rwa [c _ ((row1_iff _ _ _).1 ((row1W_ok z g).1 (one g hg)) e)]
  simp only [glueAnds, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  rintro x ⟨p, hp, rfl | rfl | rfl⟩
  exacts [one _ (by omega), one _ (by omega), (row2W_ok z p).2 ((row2_iff ..).2 ⟨two _ (by omega), two _ (by omega)⟩)]

/-- The counter's rows, apart from its last byte. -/
theorem Later.counts (h : Later z) : (step1 sLF = (step1 sLF).take 63 ++ [rowB8 sLF 31] ∧
    (∀ x ∈ (step1 sLF).take 63, x.Ok z) ∧ ∀ i < 56, i % 8 < 7 → At (rowB8 sLF 31) z i) ∧
    (∀ v < 32, (rowA8 sLF v).Ok z) ∧ ∀ k < 255, ∀ i < 7, At (rowB8 sLF (k / 8)) z (8 * (k % 8) + i) := by
  have e1 : step1 sLF = (step1 sLF).take 63 ++ [rowB8 sLF 31] := by
    rw [step1_eq8, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.singleton_append (l := [_]),
      ← List.append_assoc, List.take_left' (by simp [List.length_flatMap])]
  have e2 : (step1 sLF).drop 63 = [rowB8 sLF 31] := by
    rw [e1, List.drop_left' (by rw [List.length_take, step1_length8]; rfl)]
  have early : ∀ x ∈ (step1 sLF).take 63, x.Ok z := fun x hx =>
    h.ok (k := 1) (by omega) (by omega) (List.mem_append_left _ (List.mem_append_left _ (mem_full hx)))
      (by rw [sL_eq, sibAnds8]; simp [List.mem_of_mem_take hx])
  have idx : ∀ v < 32, rowA8 sLF v ∈ (step1 sLF).take 63 ∧ (v < 31 → rowB8 sLF v ∈ (step1 sLF).take 63) := fun v hv => by
    rw [step1_eq8, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.singleton_append (l := [_]),
      ← List.append_assoc, List.take_left' (by simp [List.length_flatMap])]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨if h : v < 31 then .inl ⟨v, h, .inl rfl⟩ else .inr (by rw [show v = 31 by omega]), fun h => .inl ⟨v, h, .inr rfl⟩⟩
  have late : ∀ i < 56, i % 8 < 7 → At (rowB8 sLF 31) z i := fun i hi h7 =>
    h 1 (by omega) (by omega) (rowB8 sLF 31, _) (List.mem_append_left _ (List.mem_append_right _ (by
      rw [e2]; exact List.mem_singleton_self _))) i (by omega) (by
      rw [BitVec.getLsbD_and, getLsbD_low _ _ (by norm_num), show (rowB8 sLF 31).2.2.2 = 0x7f#64 * B0 from rfl, c7f_bit (by omega)]
      simp [hi, h7])
  refine ⟨⟨e1, early, late⟩, fun v hv => early _ (idx v hv).1, fun k hk i hi => ?_⟩
  by_cases c : k / 8 < 31
  · exact congrArg (·.getLsbD (8 * (k % 8) + i)) (early _ ((idx _ (by omega)).2 c))
  · rw [show k / 8 = 31 by omega]; exact late _ (by omega) (by omega)

attribute [local irreducible] countList decodeList in
/-- All rows hold, if the selector and the glue hold, the hints are few and SampleInBall ends. -/
theorem Later.rows (h : Later z) (m : List Octet) (h0 : ∀ x ∈ row0 m, x.Ok z) (hg : ∀ x ∈ glueAnds, x.Ok z)
    (sel : ∀ x ∈ selAnds, x.Ok z) (hw : hintCount z ≤ 55) (hn : nacc (sbyte8 sLF z) 256 = 49) : ∀ x ∈ ands m, x.Ok z := by
  obtain ⟨⟨e1, early, late⟩, hA, hB⟩ := h.counts
  have last := last_byte sLF z hA hB hn
  have sib : ∀ x ∈ sibAnds8 sL, x.Ok z := fun x hx => by
    have hp : x ∈ row0 [] ++ glueAnds ++ selAnds ++ sibAnds8 sL := List.mem_append_right _ hx
    rw [sL_eq, sibAnds8] at hx
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · rw [e1, List.mem_append, List.mem_singleton] at hx
      refine hx.elim (early x) fun e => ok_of (fun i hi c => ?_) fun i _ c =>
        ⟨(pre_masked [] x hp z i c).1, (pre_masked [] x hp z i c).2.2⟩
      rw [e, show (rowB8 sLF 31).2.2.2 = 0x7f#64 * B0 from rfl, c7f_bit hi, decide_eq_true_eq] at c
      rw [e]
      by_cases d : i < 56
      · exact late i d c
      · rw [show i = 8 * 7 + (i - 56) by omega]; exact last _ (by omega)
    · exact h.ok (k := 1) (by omega) (by omega) (List.mem_append_right _ (mem_full hx)) hp
    · exact h.ok (k := 2) (by omega) (by omega) (by rw [part_two]; exact mem_full hx) hp
    · exact h.ok (k := 3) (by omega) (by omega) (List.mem_append_left _ (mem_full hx)) hp
  have linear : ∀ e, lin e ∈ part3 → e.eval z &&& low 49 = 0 := fun e he => BitVec.eq_of_getLsbD_eq fun i hi => by
    cases c : (low 49).getLsbD i
    · simp [c]
    · have := h 3 (by omega) (by omega) _ he i hi c
      simp only [At, lin, eval_kc] at this
      simpa [c] using this.symm
  have b3 : ∀ x ∈ decodeList ++ countList, (∀ i < 64, x.2.2.2.getLsbD i = true → At x z i) → x.Ok z := fun x hx a => by
    have := List.all_eq_true.1 b3_within x hx
    rw [Bool.and_eq_true] at this
    exact ok_of a fun i hi c => ⟨within_bit this.1 z hi c, within_bit this.2 z hi c⟩
  refine fun x hx => (List.mem_append.1 hx).elim (fun hx => ?_) fun hx => ?_
  · obtain ⟨m1, l1⟩ := linear_spec _ (pre_masked m) (linCol sL.proj) 49 (by norm_num)
    obtain ⟨m2, l2⟩ := linear_spec _ m1 (linSp sL.proj) 49 (by norm_num)
    obtain ⟨-, l3⟩ := linear_spec _ m2 (linSign sL.proj) 49 (by norm_num)
    refine (l3 z).2 ⟨(l2 z).2 ⟨(l1 z).2 ⟨fun x hx => ?_, ?_⟩, ?_⟩, ?_⟩ x hx
    · simp only [List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx
      exacts [h0 x hx, hg x hx, sel x hx, sib x hx]
    all_goals exact linear _ (by rw [sL_eq]; simp [part3])
  · rw [show b3Ands = decodeAnds ++ countAnds from rfl, decodeAnds_eq, countAnds_eq, List.mem_append] at hx
    rcases hx with hx | hx
    · refine b3 x (List.mem_append_left _ hx) ?_
      have : ∀ k < 3, k = min 2 ((floor lo x - 131232) / 9600) → (x, x.2.2.2) ∈ third k := fun k _ e =>
        List.mem_filter.2 ⟨mem_full hx, e ▸ Nat.beq_refl _⟩
      generalize min 2 ((floor lo x - 131232) / 9600) = k, min_le_left 2 ((floor lo x - 131232) / 9600) = hk at this
      interval_cases k
      exacts [h 4 (by omega) (by omega) _ (this 0 (by omega) rfl), h 5 (by omega) (by omega) _ (this 1 (by omega) rfl),
        h 6 (by omega) (by omega) _ (this 2 (by omega) rfl)]
    · refine last_borrow z (fun y hy => b3 y (List.mem_append_right _ (List.mem_of_mem_dropLast hy)) ?_) hw x hx
      have : (y, y.2.2.2) ∈ part 7 := by rw [part_seven]; exact mem_full hy
      exact fun i hi c => h 7 (by omega) (by omega) (y, y.2.2.2) this i hi c

/-- The filled slot meets the circuit, if the glue holds, the hints are few and SampleInBall ends. -/
theorem Defined.meets (h : Defined z) (hu : ∀ u ∈ circuit.units, u.Ok circuit.tl z) (hg : ∀ x ∈ glueAnds, x.Ok z)
    (hw : hintCount z ≤ 55) (hs : (sibCap Shake.shake256 264 (ctB z)).isSome) : circuit.check z := by
  have h0 : ∀ x ∈ row0 [], x.Ok z := fun x hx => h.ok (k := 0) (by omega) (mem_full (by simp [hx])) (by simp [hx])
  have sel : ∀ x ∈ selAnds, x.Ok z := fun x hx => by
    rw [← List.take_append_drop 33 selAnds, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h.ok (k := 0) (by omega) (mem_full (by simp [hx])) (by simp [List.mem_of_mem_take hx])
    · have s0 := row0_sel [] z h0
      rw [sw26, if_neg (by simp)] at s0
      rw [selAnds, List.drop_left' (by simp), List.mem_singleton] at hx
      rw [hx, pushW_ok, eval_wd, s0]
      simp
  exact ⟨hu, rows_of.2 (Later.rows (fun k hk _ => h k hk) [] h0 hg sel hw (taken sLF z (n := 33) (by omega) le_rfl
    (by rwa [← sL_eq, ← stream_eq (parts hu).1 (parts hu).2.1 (by simp) h0 (sel_rows z sel).1])))⟩

end Aggregate.Full
