import Refine.LargeEngine.Statement.Reached
import Refine.LargeEngine.Witness.Answer
import Refine.LargeEngine.Witness.Lists
/-! # Rounds of the coordinator in turn -/
noncomputable section
namespace Refine.LargeEngine.Reached
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program (Plan Code Step)
open seed_engine (Abort)
open Common (Bytes)
open Proof

/-! ## Sums over texts of zeros -/
abbrev Flat (p : ℕ) := {g : Grid // g.planes = p}
def flat (K : ℕ) {p : ℕ} (g : Flat p) (m : ℕ → ℕ) : Summing := (g.1, noughts K m)
section
variable {K p : ℕ} (ρ : Ring) (bits a count : ℕ) (g : Flat p)
theorem uses_from {x : ℕ × ℕ} (hj : x.1 < K) : Uses (flat K (p := p)) (fun m => addFrom ρ bits a count (flat K g m) x) (count * bits) := by
  obtain ⟨n, hn, b, e⟩ := eats_values ρ bits count
  refine ⟨Pi.single x.1 n, fun i => by rw [Pi.single_apply]; split <;> omega, ⟨g.1.setPlane x.2 fun i => g.1.val x.2 i +
    if a ≤ i ∧ i < a + count then (b.getD (i - a) 0 : ℕ) else 0, g.2⟩, fun m => ?_⟩
  have : (noughts K (Pi.single x.1 n + m)).set x.1 (List.replicate (m x.1) false) = noughts K m :=
    List.ext_getElem (by simp [noughts]) fun i _ _ => by by_cases c : x.1 = i <;> simp [noughts, c]
  simp only [addFrom, flat]
  rw [show (noughts K (Pi.single x.1 n + m)).getD x.1 [] = List.replicate (n + m x.1) false by simp [noughts, hj], e, ← this]
  rfl
theorem uses_points (h : p ≤ K * coords ρ) : Uses (flat K (p := p)) (fun m => addPoints ρ bits a count (flat K g m)) (p * (count * bits)) :=
  (Uses.fold (fun _ => count * bits) ((List.range g.1.planes).map fun k => (k / coords ρ, k)) (fun g' x hx => uses_from ρ bits a count g' (by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact Nat.div_lt_of_lt_mul (by have := List.mem_range.1 hk; have := g.2; rw [Nat.mul_comm]; omega))) g).mono (by simp [g.2, Function.comp_def])
theorem uses_terms : Uses (flat K (p := p)) (fun m => addTerms ρ bits a count (flat K g m)) (K * p * (count * bits)) := by
  have := (Uses.fold (put := flat K) (fun _ => count * bits) ((List.range (K * g.1.planes)).map fun k => (k / g.1.planes, k % g.1.planes))
    (fun g' x hx => uses_from ρ bits a count g' (by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.1 hk))) g).mono (M := K * p * (count * bits)) (by simp [g.2, Function.comp_def])
  refine cast (congrArg (Uses _ · _) (funext fun m => ?_)) this
  rw [addTerms, show (flat K g m).2.length = K by simp [flat, noughts]]
  rfl
end
theorem terms_le {t : points.Terms} (v : Valid t) (ρ : Ring) {p : ℕ} (h : p ≤ t.slots.val * lanes ρ) (n : ℕ) :
    t.n.val * p * (n * bitsOf ρ) ≤ 2 ^ 25 * n := by
  have := v.small
  have : t.n.val * p ≤ 2 ^ 8 * 2 ^ 10 := Nat.mul_le_mul (by omega) (h.trans (by cases ρ <;> simp only [lanes] <;> omega))
  have b : n * bitsOf ρ ≤ n * 2 ^ 7 := Nat.mul_le_mul_left _ (by cases ρ <;> simp [bitsOf])
  exact (Nat.mul_le_mul this b).trans (by omega)
theorem points_le {t : points.Terms} (v : Valid t) (ρ : Ring) (n : ℕ) : t.n.val * coords ρ * (n * bitsOf ρ) ≤ 2 ^ 25 * n := by
  have := v.small
  have : t.n.val * coords ρ ≤ 2 ^ 11 := by cases ρ <;> simp only [coords] <;> omega
  have b : n * bitsOf ρ ≤ n * 2 ^ 7 := Nat.mul_le_mul_left _ (by cases ρ <;> simp [bitsOf])
  exact (Nat.mul_le_mul this b).trans (by omega)

/-! ## Places -/
variable {d : Desk}
theorem uses_gates (hP : Formed d.plan) (a) {c : Class} (hc : ClassOk d.plan d.round c) (k : ℕ) :
    Uses (table d.plan.terms.n.val) (fun m => d.gates (table d.plan.terms.n.val a m) c k) (2 ^ 25 * c.lanes) := by
  have small := hP.terms.small
  let K := d.plan.terms.n.val
  let g : Grid := if d.plan.values then .zero (d.values c.ring).rows c.lanes else .zero (d.values c.ring).cols c.lanes
  have add : ∀ (x : Flat g.planes) i n, Uses (flat K (p := g.planes)) (fun m =>
      (if d.plan.values then addTerms else addPoints) c.ring (bitsOf c.ring) i n (flat K x m)) (2 ^ 25 * n) := fun x i n => by
    split
    · exact (uses_terms ..).mono (terms_le hP.terms c.ring (by simp [g, *, Desk.values, reader]) n)
    · have e : g.planes = K * coords c.ring := by
        simp [g, *, Desk.values, reader, Refine.LargeEngine.Proof.Supply.allWeights_length, Nat.mul_div_cancel_left _ hP.terms.slots.1, K]
      exact (uses_points _ _ _ _ _ e.le).mono (by rw [e]; exact points_le hP.terms _ n)
  unfold Desk.gates
  dsimp only [table]
  refine Uses.mono (Uses.bind (Uses.fold (put := fun (x : Flat g.planes × Grid × ℕ) m => (flat K x.1 m, x.2)) (fun st : Step => 2 ^ 25 * st.count.val)
    (c.steps.map (stepAt d.plan)) (fun x st _ => ?_) (⟨g, rfl⟩, .zero (d.values c.ring).cols c.lanes, 0)) (M := 0) fun x => ?_) ?_
  · dsimp only
    split
    · exact (add ..).map fun y => ⟨(y, _), fun _ => rfl⟩
    · exact Uses.none (put := fun (x : Flat g.planes × Grid × ℕ) m => (flat K x.1 m, x.2)) (x.1, x.2.1, x.2.2 + st.count.val)
  · exact ⟨0, fun _ => le_rfl, (_, _), fun _ => by rw [zero_add]; dsimp only [Desk.handed, table, flat]; rfl⟩
  · rw [List.sum_map_mul_left, List.map_map, hc.lanes]; rfl
theorem uses_place (hP : Formed d.plan) (bits : OnBits d.plan) (a) {c : Class × ℕ} (hc : ClassOk d.plan d.round c.1) :
    Uses (table d.plan.terms.n.val) (fun m => d.place (table d.plan.terms.n.val a m) c) (2 ^ 25 * c.1.lanes) := by
  obtain ⟨hi, -, -, kind⟩ := hc.steps _ hc.head
  unfold Desk.place
  dsimp only
  split
  · unfold Desk.byValues
    dsimp only [table]
    refine Uses.mono (Uses.bind (uses_terms (K := d.plan.terms.n.val) _ _ _ _ ⟨.zero _ _, rfl⟩) (M := 0) fun x =>
      ⟨0, fun _ => le_rfl, (_, _), fun _ => by rw [zero_add]; dsimp only [Desk.handed, table, flat]; rfl⟩) ?_
    refine (terms_le hP.terms _ ?_ _).trans (Nat.mul_le_mul_left _ (hc.lanes ▸ List.single_le_sum (by simp) _ (List.mem_map_of_mem hc.head)))
    have := hP.terms.slots.1
    have : 1 ≤ lanes (stepAt d.plan (c.1.steps.headD 0)).ring := by cases (stepAt d.plan (c.1.steps.headD 0)).ring <;> simp [lanes]
    show sentPlanes _ _ ≤ _
    unfold sentPlanes
    split <;> nlinarith
  · split
    swap
    · exact uses_gates hP a hc _
    rename_i e
    have ok := (hP.steps _ hi).2.2.2.2
    cases s : (stepAt d.plan (c.1.steps.headD 0)).kind <;> simp only [kindNumber, s, e] at kind ok <;> try omega
    have := ok.2.2.2.2.1.2.1 ▸ bits.1 _ (Build.nodeAt_mem ok.2.2.2.2.1.1)
    rw [this] at ok
    simp at ok
theorem lanes_sum (P : Plan) (round : ℕ) : ((classes P round).map (·.lanes)).sum ≤ 12 * mass P := classes_sum _ fun kind ρ => by
  have := steps_sum P (group_nodup P round kind ρ) fun i hi => (mem_group.1 hi).1
  unfold groupClasses
  dsimp only
  split
  · simp only [List.map_map, Function.comp_def]; omega
  · split <;> simp <;> omega

/-! ## Rounds -/
variable [W : Fact Words64]
/-- Messages of zeros pass, if the heads take h bytes of each and the rest is read. -/
theorem answer_zeros (hP : Formed d.plan) {h : ℕ} (hh : h < 2 ^ 40) (heads : ∀ len : ℕ → ℕ, (∀ j, h ≤ len j) →
      ∃ x, d.heads (stage d.plan d.round) ((List.range d.plan.terms.n.val).map fun j => zeros (len j)) = .ok (x, h))
    (read : Uses (fun (a : _ × Bits) m => (table d.plan.terms.n.val a.1 m, a.2))
      (fun m => d.read (stage d.plan d.round) (table d.plan.terms.n.val (List.replicate d.plan.terms.n.val [], d.held) m)) (2 ^ 47)) :
    ∃ (m : Slice (alloc.vec.Vec U8)) (y : _), m.val.length = d.plan.terms.n.val ∧ (∀ b ∈ m.val, b.val.length < 2 ^ 48) ∧
      d.answer (owned m.val) = .ok y := by
  have small := hP.terms.small
  obtain ⟨n, hn, a, e⟩ := read
  let K := d.plan.terms.n.val
  let len (j : ℕ) := h + (n j + 7) / 8
  have lt : ∀ j, len j < 2 ^ 48 := fun j => by have := hn j; simp only [len]; omega
  have v : ∀ j, (LargeEngine.vec (List.replicate (len j) 0#u8)).val = List.replicate (len j) 0#u8 := fun j =>
    Build.vec_val (by have := lt j; simp; omega)
  have all := Build.vec_val (l := (List.range K).map fun j => LargeEngine.vec (List.replicate (len j) 0#u8)) (by simp [K]; omega)
  obtain ⟨m, em⟩ : ∃ m : Slice _, m.val = _ := ⟨_, (deref_val _).trans all⟩
  have own : owned m.val = (List.range K).map fun j => zeros (len j) := by simp [em, owned, v, zeros, bytes, byte]
  have texts : ((owned m.val).map fun b => textOf (b.drop h)) = noughts K (n + fun j => 8 * ((n j + 7) / 8) - n j) := by
    rw [own, List.map_map]
    exact List.map_congr_left fun j _ => by simpa [zeros, len] using zero_text (n j)
  obtain ⟨x, ex⟩ := heads len fun _ => Nat.le_add_right ..
  refine ⟨m, ?_⟩
  simp only [exists_and_left]
  refine ⟨by simp [em, K], fun b hb => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 (em ▸ hb); rw [v, List.length_replicate]; exact lt j, ?_⟩
  unfold Desk.answer
  dsimp only
  rw [← own] at ex
  rw [ex]
  simp only [Bind.bind, Except.bind]
  rw [if_neg (by simp [own, zeros, len]), texts, show d.read _ ⟨noughts K _, _, _⟩ = _ from e _]
  dsimp only
  rw [if_neg (by
    rintro ⟨l, hl, c⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
    exact c (spent _))]
  exact ⟨_, rfl⟩
theorem heads_macs (c : d.round ≤ 2 ∨ stage d.plan d.round = .Echo) (len : ℕ → ℕ) (h : ∀ j, 32 * (d.plan.terms.n.val - 1) ≤ len j) :
    ∃ x, d.heads (stage d.plan d.round) ((List.range d.plan.terms.n.val).map fun j => zeros (len j)) = .ok (x, 32 * (d.plan.terms.n.val - 1)) :=
  ⟨_, by rw [Desk.heads, if_pos c, macSums, if_pos (by simp [zeros, h])]; rfl⟩
theorem uses_shown (hP : Formed d.plan) (σ : places.Stage) (a) :
    Uses (fun (t : Bits) m => (t, noughts d.plan.terms.n.val m)) (fun m => d.shownBy σ (table d.plan.terms.n.val a m)) (2 ^ 47) := by
  unfold Desk.shownBy
  dsimp only [table]
  refine (Uses.fold (put := fun (t : Bits) m => (t, noughts d.plan.terms.n.val m)) (fun _ => 2 ^ 37) _ (fun t y hy => ?_) []).mono ?_
  · obtain ⟨-, h1, h2⟩ := shown_small hP σ _ (List.of_mem_zip hy).1
    dsimp only
    split
    · exact ((uses_points _ _ _ _ ⟨.zero _ _, rfl⟩ le_rfl).map fun x => by dsimp only [flat]; exact ⟨_, fun _ => rfl⟩).mono
        ((points_le hP.terms _ _).trans (by omega))
    · have := hP.terms.slots.1
      exact ((uses_terms _ _ _ _ ⟨.zero _ _, rfl⟩).map fun x => by dsimp only [flat]; exact ⟨_, fun _ => rfl⟩).mono
        ((terms_le hP.terms _ (show y.1.2.1 ≤ _ by rw [h2 ‹_›]; cases y.1.1 <;> simp only [lanes] <;> omega) _).trans (by omega))
  · have := (Reply.shown_ok hP σ).1
    simp
    omega
theorem heads_lists (hP : Formed d.plan) (bits : OnBits d.plan) (c : 2 < d.round) {σ} (e : stage d.plan d.round = σ) (hσ : σ = .Form ∨ σ = .Last)
    (len : ℕ → ℕ) (h : ∀ j, ownBytes (partsAt d.plan σ) + 32 * (d.plan.terms.n.val - 1) ≤ len j) :
    ∃ x, d.heads (stage d.plan d.round) ((List.range d.plan.terms.n.val).map fun j => zeros (len j)) =
      .ok (x, ownBytes (partsAt d.plan σ) + 32 * (d.plan.terms.n.val - 1)) := by
  have plain := parts_plain hP bits σ
  rw [Desk.heads, e, if_neg (by rcases hσ with rfl | rfl <;> simp <;> omega), if_pos hσ, List.map_map,
    List.map_congr_left (g := fun _ => zeros (ownBytes (partsAt d.plan σ) + 32 * (d.plan.terms.n.val - 1))) fun j _ => by simp [zeros, h],
    List.map_const', List.length_range, listRelayed, if_pos (by simp [zeros]), handed_zeros plain (Nat.le_add_right ..), openParts_zeros _ plain]
  exact ⟨_, rfl⟩
/-- The coordinator answers each round after the first. -/
theorem answers (hP : Formed d.plan) (bits : OnBits d.plan) (low : mass d.plan < 2 ^ 18) (h : 2 ≤ d.round) :
    ∃ (m : Slice (alloc.vec.Vec U8)) (y : _), m.val.length = d.plan.terms.n.val ∧ (∀ b ∈ m.val, b.val.length < 2 ^ 48) ∧
      d.answer (owned m.val) = .ok y := by
  have small := hP.terms.small
  have := hP.last
  by_cases c : d.round ≤ d.plan.last.val
  · have e : stage d.plan d.round = .Places := by unfold stage; rw [if_neg (by omega), if_pos c]
    have read : Uses (fun (a : _ × Bits) m => (table d.plan.terms.n.val a.1 m, a.2))
        (fun m => d.read (stage d.plan d.round) (table d.plan.terms.n.val (List.replicate d.plan.terms.n.val [], d.held) m)) (2 ^ 47) := by
      simp only [e, Desk.read, reduceCtorEq, if_false, if_true]
      refine ((Uses.fold _ _ (fun a x hx => uses_place hP bits a (class_ok (List.fst_mem_of_mem_zipIdx hx))) _).map fun a => ⟨(a, []), fun _ => rfl⟩).mono ?_
      have := lanes_sum d.plan d.round
      rw [List.sum_map_mul_left, map_fst fun c : Class => c.lanes]
      omega
    by_cases c : d.round ≤ 2
    · exact answer_zeros hP (by omega) (heads_macs (.inl c)) read
    · exact answer_zeros hP (h := 0) (by omega) (fun _ _ => ⟨_, by rw [Desk.heads, e, if_neg (by simp [c]), if_neg (by simp), if_neg (by simp)]; rfl⟩) read
  have read : Uses (fun (a : _ × Bits) m => (table d.plan.terms.n.val a.1 m, a.2))
      (fun m => d.read (stage d.plan d.round) (table d.plan.terms.n.val (List.replicate d.plan.terms.n.val [], d.held) m)) (2 ^ 47) := by
    have := stage_cases d.plan d.round
    simp only [Desk.read, show stage d.plan d.round ≠ .Deal by grind, show stage d.plan d.round ≠ .Places by grind, if_false]
    dsimp only [table]
    refine (uses_shown hP _ (List.replicate d.plan.terms.n.val [], d.held)).map fun a => ?_
    exact ⟨((List.replicate d.plan.terms.n.val [], d.held), a), fun _ => rfl⟩
  by_cases e : stage d.plan d.round = .Echo
  · exact answer_zeros hP (by omega) (heads_macs (.inr e)) read
  by_cases f : stage d.plan d.round = .Form ∨ stage d.plan d.round = .Last
  · have := (parts_small hP bits (stage d.plan d.round)).2.1
    exact answer_zeros hP (by omega) (heads_lists hP bits (by omega) rfl f) read
  · exact answer_zeros hP (h := if stage d.plan d.round = .Notes then 32 else 0) (by split <;> omega)
      (fun _ _ => ⟨_, by rw [Desk.heads, if_neg (by simp [e]; omega), if_neg f]; rfl⟩) read
/-- Rounds in turn from the first one. -/
theorem answers_on {r} (hr : IsDesk r d) (hd : d.Ready) (bits : OnBits d.plan) (low : mass d.plan < 2 ^ 18) (zero : d.round = 0) :
    ∀ n ≤ rounds d.plan, ∃ x, Relation.ReflTransGen Desk.Goes d x ∧ (∃ r, IsDesk r x) ∧ x.Ready ∧ x.plan = d.plan ∧ x.round = n
  | 0, _ => ⟨d, .refl, ⟨r, hr⟩, hd, rfl, zero⟩
  | n + 1, hn => by
    obtain ⟨x, a, ⟨r, hr⟩, hx, e, rfl⟩ := answers_on hr hd bits low zero n (by omega)
    rw [← e] at bits low hn ⊢
    have go : ¬ x.Ended := by unfold Desk.Ended; omega
    obtain ⟨m, y, m1, m2, ey⟩ : ∃ (m : Slice (alloc.vec.Vec U8)) (y : _), m.val.length = x.plan.terms.n.val ∧ (∀ b ∈ m.val, b.val.length < 2 ^ 48) ∧
        Desk.answer { x with round := x.round + 1 } (owned m.val) = .ok y := by
      by_cases c : x.round = 0
      · have := hx.held
        rw [if_pos (.inl c)] at this
        rw [c, this]
        exact answered hx.plan.1 bits low _
      · exact answers (d := { x with round := x.round + 1 }) hx.plan.1 bits low (by dsimp only; omega)
    obtain ⟨⟨o, r'⟩, -, h⟩ := spec_imp_exists (((((relays_holds W.out).2 r m m2).2 x hr hx).2.2.2 go m1))
    rw [ey] at h
    have same : y.2.plan = x.plan ∧ y.2.round = x.round + 1 := by
      simp only [Desk.answer, Bind.bind, Except.bind] at ey
      repeat' split at ey
      all_goals cases ey <;> exact ⟨rfl, rfl⟩
    exact ⟨y.2, a.tail ⟨⟨r, hr⟩, hx, go, m, y.1, m1, m2, ey⟩, ⟨r', h.2.1⟩, h.2.2, same⟩

end Refine.LargeEngine.Reached
