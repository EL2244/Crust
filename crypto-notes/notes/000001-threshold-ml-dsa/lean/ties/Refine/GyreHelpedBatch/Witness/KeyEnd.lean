import Refine.GyreHelpedBatch.Witness.Group
import Refine.GyreHelpedBatch.Witness.Service
import Refine.GyreHelpedBatch.Witness.Outside
import Refine.GyreHelpedBatch.Main.Keygen
import Refine.GyreHelpedBatch.Main.KeyJoin
import Refine.GyreHelped.Proof.Exists
import GyreHelped.Engine.Proof.Key.Counts
import GyreHelped.Engine.Proof.Outputs
/-! # A helper ends key generation

The run is not an honest one. The oracles are constants, the shows of batch 1 open as one, and the lists of the other helpers are made up
to fit, with the seed of a published key. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Witness.KeyEnd
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open Polynomial hiding ofFn
open gyre_helped hiding Ext
open List (ofFn)
open gyre_helped.wire (Abort)
open KeyJoin
set_option maxRecDepth 100000

/-! ## Batches -/
section Batch
variable {g : Geometry} {α : Type} {O : Oracles} {p : Part g α} {x : Helper g}
theorem speak_view {r x'} (h : x.speak O p = .ok (r, x')) : x.view <+: x'.view := by
  rcases speak_cases h with ⟨_, _, _, -, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, -, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨_, -, rfl, -⟩
  exacts [List.prefix_append .., List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl]
theorem toss_view : x.view <+: (x.toss O p).view := by
  rcases toss_cases (O := O) (w := p) x with ⟨_, _, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  exact List.prefix_append ..
theorem fold_view (bs : List Bytes) (x : Helper g) : x.view <+: (bs.foldl (fun y b => (y.round O p b).2) x).view := by
  induction bs generalizing x with
  | nil => exact List.prefix_rfl
  | cons b bs ih =>
    refine .trans ?_ (ih _)
    rcases round_cases O p x b with ⟨_, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, _, _, s, e⟩ | ⟨-, _, _, _, h, s, e⟩ <;> simp only [e]
    · exact List.prefix_rfl
    · exact List.prefix_rfl
    · exact List.prefix_rfl
    · exact speak_view (x := namedAs O p x b) s
    · refine .trans ?_ (toss_view.trans (speak_view s))
      rcases hear_cases h with ⟨_, _, _, -, -, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩ | ⟨_, _, _, -, -, -, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ |
        ⟨_, _, _, -, -, -, -, rfl⟩ <;> exact List.prefix_append ..
theorem fold_over (h : x.stage = .passed ∨ x.stage = .failed) (bs : List Bytes) : bs.foldl (fun y b => (y.round O p b).2) x = x := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, show x.round O p b = (.error .Step, x) by rcases h with h | h <;> rw [Helper.round, h]]; exact ih
/-- Short messages lead to a pass on a view that begins with V. -/
def Passes (O : Oracles) (p : Part g α) (V : List (Input g.κ)) (x : Helper g) : Prop :=
  ∃ bs : List Bytes, (∀ b ∈ bs, GyreHelped.Small b) ∧ (bs.foldl (fun y b => (y.round O p b).2) x).stage = .passed ∧
    V <+: (bs.foldl (fun y b => (y.round O p b).2) x).view
theorem Passes.of {V b r x'} (hb : GyreHelped.Small b) (h : x.round O p b = (r, x')) (h' : Passes O p V x') : Passes O p V x := by
  obtain ⟨bs, h1, h2⟩ := h'
  exact ⟨b :: bs, by simpa using ⟨hb, h1⟩, by rw [List.foldl_cons, h]; exact h2⟩
theorem Passes.heard {V b x₁ r x'} (st : x.stage = .running) (hb : GyreHelped.Small b) (h : x.hear O p b = .ok x₁)
    (e : (x₁.toss O p).speak O p = .ok (r, x')) (h' : Passes O p V x') : Passes O p V x :=
  .of (r := .ok r) hb (by rw [Helper.round, st]; simp only [h, Except.bind, e]) h'
theorem started (h : Reach O p (.new g)) : Passes O p [] ((Helper.new g).round O p p.task).2 := by
  obtain ⟨_ | ⟨b, bs⟩, h1, h2⟩ := h
  · cases h2
  · by_cases e : b = p.task
    · exact ⟨bs, fun c hc => h1 c (List.mem_cons_of_mem _ hc), e ▸ h2, List.nil_prefix⟩
    · rw [List.foldl_cons, fold_over (.inr (by simp [Helper.round, Helper.new, e]))] at h2
      simp [Helper.round, Helper.new, e] at h2
end Batch

@[irreducible] def ones (n : ℕ) : List (Fin 1 → Fq) := List.replicate n 1
theorem ones_length (n : ℕ) : (ones n).length = n := by rw [ones, List.length_replicate]
/-- The key circuit has a result when all shows open as one. -/
theorem circuit_ones (pub : (Fin 1 → Fq) →ₗ[Fq] Fq) (τ : ℕ → Fq) : ∃ v₁ k₁ v₂ k₂, Key.circuit pub τ = .ask v₁ k₁ ∧ k₁ (ones 5904) = .ask v₂ k₂ ∧
    (∃ o, k₂ (ones 5640) = .ret (some o)) ∧ v₁.length = 5904 ∧ v₂.length = 5640 ∧ ∀ s ∈ v₁ ++ v₂, s.pairs.length ≤ 1 := by
  have one (n m i) (h : i < m) (h' : m ≤ n) : Key.lane ((ones n).getD i 0) = 1 := by
    rw [ones, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]; rfl
  have pl (n m) (o : ℕ → Fq) (h : m ≤ n) (h' : ∀ i < n, o i = 1) : ∃ f, Gyre.Circuit.places n m (o · ≠ 0) = some f := by
    unfold Gyre.Circuit.places
    dsimp only
    rw [List.filter_eq_self.2 fun i hi => by simp [h' i (List.mem_range.1 hi)], if_pos (by simpa using h)]
    exact ⟨_, rfl⟩
  obtain ⟨f₁, e₁⟩ := pl 264 256 _ (by decide) fun i hi => one 5904 264 i hi (by decide)
  obtain ⟨f₂, e₂⟩ := pl 5640 5632 _ (by decide) fun i hi => one 5640 5640 i hi le_rfl
  have sq : Gyre.Circuit.AllSquares 264 fun i => Key.lane ((ones 5904).getD i 0) := fun i hi => by
    dsimp only; rw [one 5904 264 i hi (by decide)]; exact ⟨1, (one_mul _).symm⟩
  have cu : Gyre.Circuit.AllCubes 5640 fun i => Key.lane ((ones 5640).getD i 0) := fun i hi => ⟨1, by
    dsimp only; rw [one 5640 5640 i hi le_rfl, one_pow]⟩
  refine ⟨_, _, _, _, rfl, rfl, ?_, by simp only [List.length_append, List.length_map, List.length_range],
    by simp only [List.length_map, List.length_range], ?_⟩
  · rw [Key.bits, Key.trits, if_pos sq, if_pos cu, e₁, e₂]
    exact ⟨_, rfl⟩
  · simp only [List.mem_append, List.mem_map]
    rintro s ((⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) <;> exact le_rfl
def opening : List (Input 1) := [.dealt, .taken, .shown (ones 5904), .shown (ones 5640)]
theorem live {M h : ℕ} (pub : (Fin 1 → Fq) →ₗ[Fq] Fq) (τ τ' V a) (hV : opening <+: V)
    (e : (batch (Key.geo M h) pub 11560 11544 τ τ' (Key.circuit pub τ)).run V = .pass a) : ∃ o, a = some o := by
  obtain ⟨U, rfl⟩ := hV
  obtain ⟨v₁, k₁, v₂, k₂, e0, e1, ⟨o, e2⟩, l1, l2, -⟩ := circuit_ones pub τ
  refine ⟨o, Outputs.batch_results (g := Key.geo M h) (pub := pub) (n := 11560) (nC := 11544) (τ := τ) (τ' := τ') (P := (· = some o))
    (c := .ask v₁ fun _ => .ask v₂ fun _ => .ret (some o)) (V := opening ++ U) (fun _ _ => rfl) ?_⟩
  rw [← e, e0, run_append, run_append]
  simp [opening, batch, Plan.run, Plan.after, Circ.plan, ones_length, l1, l2, e1, e2]
theorem first_passes [Wide] [Streams] {M h : ℕ} {O : Oracles} (hv : Valid (Key.geo M h)) (hh : 1 ≤ h) (hO : ∀ l p n, O.values l p n = 1)
    (w : Part (Key.geo M h) (Option (Key.Out1 Fq))) (hz : w.z = keySizes) (hc : w.c = Key.circuit w.pub) :
    Passes O w opening ((Helper.new _).round O w w.task).2 := by
  obtain ⟨k1, k2, m1, m2, -⟩ := hv.bounds
  have zr : w.z.randoms = 11560 ∧ w.z.covers = 11544 := by rw [hz]; exact ⟨rfl, rfl⟩
  have ln : (w.nonce O).length = 64 := List.length_ofFn
  have plan (τ τ') : w.planOf τ τ' = .deal w.z.randoms w.z.covers (.take ((w.c τ).plan (w.ending τ τ') [])) := by
    rw [Part.planOf, batch, if_neg (by omega)]; rfl
  rw [show (Helper.new _).round O w w.task = (.ok (1 :: w.nonce O), { Helper.new _ with stage := .nonces }) by
    simp only [Helper.round, Helper.new, if_true]]
  have lb : (List.replicate M (w.nonce O)).flatten.length = 64 * M := by simp [ln, mul_comm]
  have own : ((List.replicate M (w.nonce O)).flatten.drop (64 * w.me)).take 64 = w.nonce O := by
    obtain ⟨n, hn⟩ : ∃ n, M = w.me + (n + 1) := ⟨M - w.me - 1, by have : w.me.val < M := w.me.2; omega⟩
    rw [show List.replicate M (w.nonce O) = List.replicate w.me (w.nonce O) ++ w.nonce O :: List.replicate n (w.nonce O) by
      rw [← List.replicate_succ, ← List.replicate_add, ← hn], List.flatten_append, List.drop_left' (by simp [ln, mul_comm]),
      List.flatten_cons, List.take_left' ln]
  generalize hr : ofFn (O.digest (label "batch") [w.kid, w.task, (List.replicate M (w.nonce O)).flatten]) = rid
  refine .of (x' := ⟨.running, rid, rid, [.dealt], [w.first], [], 0⟩) (b := (List.replicate M (w.nonce O)).flatten)
    (by unfold GyreHelped.Small; rw [lb]; change M ≤ 128 at m2; omega) (by
      simp only [Helper.round, lb, own, hr, ne_eq, not_true, if_false, Helper.speak, node_eq, plan]; rfl) ?_
  have due (i : Fin M) : sentCount w.first i w.me ≤ 2 ^ 19 := (sent_le hv w.first 0 i w.me).trans (by simp [Part.first, zr])
  have rd := read_routed (n := fun i => sentCount w.first i w.me) (v := fun i => List.replicate (sentCount w.first i w.me) 0)
    (t := fun _ => List.replicate 32 0) (fun i => ⟨by simp, by simp⟩) fun i => (due i).trans_lt (by norm_num)
  generalize hg : (fun i => List.replicate (sentCount w.first i w.me) (0 : Fq)) = got at rd
  generalize hτ : Deal.tape (Key.geo M h) (streams O w.me w.key rid 1) got w.me = τ
  obtain ⟨v₁, k₁, v₂, k₂, e0, e1, ⟨o, e2⟩, l1, l2, few⟩ := circuit_ones w.pub τ
  have held (dg V cs more n) (h : 1 ≤ takesIn V) : (Helper.held O w ⟨.running, rid, dg, V, cs, got :: more, n⟩ 0).1 = τ := by
    rw [Helper.held, if_pos (by exact h)]; exact hτ
  have r2 (τ') : (w.planOf τ τ').run [.dealt, .taken] = (Circ.ask v₁ k₁).plan (w.ending τ τ') [] := by rw [plan, hc, e0]; rfl
  have r3 (τ') : (w.planOf τ τ').run [.dealt, .taken, .shown (ones 5904)] = (Circ.ask v₂ k₂).plan (w.ending τ τ') (v₁.zip (ones 5904)) := by
    rw [show [.dealt, .taken, .shown (ones 5904)] = [.dealt, .taken] ++ [Input.shown (ones 5904)] from rfl, run_append, r2, ← e1]
    simp [Plan.run, Plan.after, Circ.plan, ones_length, l1]
  have r4 (τ') : (w.planOf τ τ').run opening = (Circ.ret (some o)).plan (w.ending τ τ') (v₁.zip (ones 5904) ++ v₂.zip (ones 5640)) := by
    rw [show opening = [.dealt, .taken, .shown (ones 5904)] ++ [Input.shown (ones 5640)] from rfl, run_append, r3, ← e2]
    simp [Plan.run, Plan.after, Circ.plan, ones_length, l2]
  have nd (dg V n) (h : 1 ≤ takesIn V) := (node_eq O w ⟨.running, rid, dg, V, [w.first], [got], n⟩).trans
    (congrArg (fun t => (w.planOf t _).run V) (held dg V _ [] n h))
  have rl (n) (h : n < 2 ^ 20) : readLanes 1 n (wire ((ones n).flatMap ofFn)) = some (ones n) ∧ GyreHelped.Small (wire ((ones n).flatMap ofFn)) := by
    have := read_lanes (ones n) (by rw [ones_length]; omega)
    exact ⟨by rwa [ones_length] at this, by unfold GyreHelped.Small; rw [wire_length, lanes_length, ones_length]; omega⟩
  have n2 (dg n) := (nd dg [.dealt, .taken] n (by simp [takesIn])).trans (r2 _)
  have n3 (dg n) := (nd dg [.dealt, .taken, .shown (ones 5904)] n (by simp [takesIn])).trans (r3 _)
  refine .heard (x₁ := ⟨.running, rid, rid, [.dealt, .taken], [w.first], [got], 0⟩) rfl (b := routed got fun _ => List.replicate 32 0)
    (hg ▸ routed_small' m2 fun i => ⟨by simpa using due i, by simp⟩) (by
      unfold Helper.hear
      simp only [node_eq, plan, Plan.run, List.foldl, Plan.after, List.getLastD_cons, List.getLastD_nil, rd]
      rfl) (by rw [toss_eq (by rw [n2]; simp [Circ.plan]), Helper.speak, n2]; rfl) ?_
  refine .heard rfl (rl 5904 (by norm_num)).2 (by unfold Helper.hear; simp only [n2, Circ.plan, l1, (rl 5904 (by norm_num)).1]; rfl)
    (x' := ⟨.running, rid, ofFn (O.digest (label "common") [rid, wire ((ones 5904).flatMap ofFn)]), [.dealt, .taken, .shown (ones 5904)],
      [w.first], [got], 0 + (v₁.map (·.pairs.length)).sum⟩)
    (by refine Eq.trans (congrArg (Helper.speak O w) (toss_eq fun _ _ e => by cases (n3 _ _).symm.trans e)) ?_
        exact (congrArg (Helper.speak O w) rfl).trans (by rw [Helper.speak]; erw [n3]; rfl)) ?_
  have s1 := GyreHelped.Engine.Witness.pairs_le v₁ fun s hs => few s (List.mem_append_left _ hs)
  have s2 := GyreHelped.Engine.Witness.pairs_le v₂ fun s hs => few s (List.mem_append_right _ hs)
  generalize ofFn (O.digest _ _) = d₃
  obtain ⟨r, y', e, bs, h1, h2⟩ := reach_run hv hh hO (rid := rid) (c₀ := w.first) (got := got) 1 (.ret (some o)) 0
    (v₁.zip (ones 5904) ++ v₂.zip (ones 5640)) (ofFn (O.digest (label "common") [d₃, wire ((ones 5640).flatMap ofFn)])) opening
    (0 + (v₁.map (·.pairs.length)).sum + (v₂.map (·.pairs.length)).sum) (by simp [takesIn, opening])
    (by rintro dg V cs more n τ' h _ rfl; rw [held _ _ _ _ _ h]; exact r4 τ')
    (by
      rw [List.map_append, List.sum_append, Nat.zero_add]
      congr 2 <;> exact List.ext_getElem (by simp [ones_length, l1, l2]) fun i _ _ => by simp)
    rfl trivial (by simp [zr, ones_length, l1, l2]) (by omega)
  exact .heard rfl (rl 5640 (by norm_num)).2 (by unfold Helper.hear; simp only [n3, Circ.plan, l2, (rl 5640 (by norm_num)).1]; rfl) e
    ⟨bs, h1, h2, (toss_view.trans (speak_view e)).trans (fold_view bs y')⟩

/-! ## Lists that fit -/
section Lines
variable {M : ℕ} (j : Fin M) (z : ℕ → Fq) (v : List (Fq × ℕ))
/-- Columns on lines through the own point and the value z at 0. -/
def lines (a : Fin M) : List Fq := v.mapIdx fun i e => (C (z i) + C (e.1 - z i) * X).eval (helperPt a)
theorem lines_at (a : Fin M) {i} (h : i < v.length) : (lines z v a).getD i 0 = (C (z i) + C ((v.getD i (0, 0)).1 - z i) * X).eval (helperPt a) := by
  rw [lines, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_mapIdx, List.getD_eq_getElem _ _ h]
theorem line_degree (a b : Fq) : (C a + C b * X).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
theorem lines_own (hj : j.val = 0) : lines z v j = v.map (·.1) :=
  List.ext_getElem (by simp [lines]) fun i _ _ => by simp [lines, helperPt, hj]
theorem lines_fit (hd : ∀ e ∈ v, 1 ≤ e.2) : ∀ i < v.length, FitsOn univ (v.getD i (0, 0)).2 fun a : Fin M => (lines z v a).getD i 0 := fun i h =>
  ⟨_, (line_degree ..).trans (hd _ (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)), fun a _ => (lines_at z v a h).symm⟩
theorem lines_zero (h2 : 2 ≤ M) (hM : M ≤ 128) {i} (h : i < v.length) : ((polysOf M v.length (lines z v)).getD i 0).eval 0 = z i := by
  have inj := Deal.helper_inj (M := M) (by omega)
  rw [polysOf, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range,
    eq_of_natDegree_lt_card_of_eval_eq (throughPts _) (C (z i) + C ((v.getD i (0, 0)).1 - z i) * X) inj
      (fun a => (throughPts_eval inj _ a).trans (lines_at z v a h)) (by
        have := throughPts_natDegree_le inj (d := 1) (by omega) ⟨_, line_degree .., fun a _ => (lines_at z v a h).symm⟩
        have := line_degree (z i) ((v.getD i (0, 0)).1 - z i)
        rw [Fintype.card_fin]; omega)]
  simp
end Lines

/-! ## The party -/
abbrev flat1 : Oracles := ⟨0, 0, 1⟩
variable [Wide] [Streams] {w : Member} {j : Fin w.c.M} {y : Party w.c}
/-- Short messages lead to the end. -/
def Finishes (w : Member) (y : Party w.c) : Prop :=
  ∃ bs : List Bytes, (∀ b ∈ bs, GyreHelped.Small b) ∧ (bs.foldl (fun y b => (y.round flat1 flat w b).2) y).phase = .done
omit [Wide] [Streams] in
theorem Finishes.of {b} (hb : GyreHelped.Small b) (h : Finishes w (y.round flat1 flat w b).2) : Finishes w y := by
  obtain ⟨bs, h1, h2⟩ := h
  exact ⟨b :: bs, by simpa using ⟨hb, h1⟩, h2⟩
omit [Wide] [Streams] in
theorem Finishes.helps (hj : j.val = w.me) {b z} (hp : y.phase = .deals ∨ y.phase = .circuit ∨ y.phase = .middle ∨ y.phase = .products ∨ y.phase = .final)
    (hb : GyreHelped.Small b) (e : y.helps flat1 w j b = .ok z) (h : Finishes w z.2) : Finishes w y := by
  have hm : w.me < w.c.M := hj ▸ j.2
  obtain rfl : j = ⟨w.me, hm⟩ := Fin.ext hj
  refine .of hb ?_
  unfold Party.round
  rcases hp with hp | hp | hp | hp | hp <;> simp only [hp, dif_pos hm, e] <;> exact h
omit [Wide] [Streams] in
theorem Finishes.mid (hj : j.val = w.me) {b y₁ r y'} (hp : y.phase = .middle) (hb : GyreHelped.Small b) (e : y.hear flat1 w j b = .ok y₁)
    (e' : (y₁.toss flat1 w j).speak flat1 w j = .ok (r, y')) (h : Finishes w y') : Finishes w y :=
  .helps hj (.inr (.inr (.inl hp))) hb (z := (r, y')) (by rw [Party.helps, hp]; simp only [e, Except.bind, e']) h
omit [Wide] [Streams] in
/-- A batch that passes takes the party on. -/
theorem feed {α : Type} {p : Part w.c.geo α} {V} (set : Helper w.c.geo → Party w.c)
    (more : ∀ x b r x', GyreHelped.Small b → x.round flat1 p b = (.ok r, x') → x'.stage ≠ .passed → Finishes w (set x') → Finishes w (set x))
    (last : ∀ x b r x', GyreHelped.Small b → x.round flat1 p b = (.ok r, x') → x'.stage = .passed → V <+: x'.view → Finishes w (set x))
    {x} (hx : x.stage ≠ .passed) (h : Passes flat1 p V x) : Finishes w (set x) := by
  obtain ⟨bs, h1, h2, h3⟩ := h
  induction bs generalizing x with
  | nil => exact absurd h2 hx
  | cons b bs ih =>
    rw [List.foldl_cons] at h2 h3
    have ok : ∃ r, (x.round flat1 p b).1 = .ok r := by
      rcases round_cases flat1 p x b with ⟨_, e⟩ | ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, _, _, -, e⟩ | ⟨-, _, _, _, -, -, e⟩
      · rw [e, fold_over (.inr rfl)] at h2; cases h2
      · exact absurd e hx
      all_goals exact ⟨_, by rw [e]⟩
    obtain ⟨r, e⟩ := ok
    by_cases c : (x.round flat1 p b).2.stage = .passed
    · rw [fold_over (.inl c)] at h3
      exact last x b r _ (h1 b List.mem_cons_self) (Prod.ext e rfl) c h3
    · exact more x b r _ (h1 b List.mem_cons_self) (Prod.ext e rfl) c (ih c (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) h2 h3)
omit [Wide] [Streams] in
theorem task_round {g α} (p : Part g α) : (Helper.new g).round flat1 p p.task = (.ok (1 :: p.nonce flat1), { Helper.new g with stage := .nonces }) := by
  simp only [Helper.round, Helper.new, if_true]
variable (hj : j.val = w.me) (h0 : j.val = 0) (hh : w.c.h = 1) (hl : w.c.l = 1) (hN : w.c.N ≤ 64)
theorem heard_list (z : ℕ → Fq) {v k} (n : y.node flat1 w j = .list v k) (h0 : j.val = 0) (hv : v.length ≤ 64) (hd : ∀ e ∈ v, 1 ≤ e.2) :
    ∃ b, GyreHelped.Small b ∧ y.hear flat1 w j b = .ok ((y.absorb flat1 w b).after w [.listed (polysOf w.c.M v.length (lines z v))]) := by
  have m := w.bounds.2.2.2.2.1
  have sz := flatten_le (n := 2 ^ 9) (fun a : Fin w.c.M => wire (lines z v a)) fun a => by rw [wire_length, lines, List.length_mapIdx]; omega
  have : w.c.M * 2 ^ 9 ≤ 128 * 2 ^ 9 := Nat.mul_le_mul_right _ m
  refine ⟨le 4 w.c.M ++ (ofFn fun a => wire (lines z v a)).flatten, by
    unfold GyreHelped.Small; rw [List.length_append, le_length]; exact (Nat.add_le_add_left (sz.trans this) 4).trans_lt (by norm_num), ?_⟩
  rw [Party.hear, n]
  simp only []
  rw [read_lists (by simp [lines]) (by omega)]
  simp only []
  rw [if_neg (not_not.2 (lines_own j z v h0))]
  exact if_pos (lines_fit z v hd)
theorem unsealed_zero (s : ℕ) (L : Fin w.c.M → List Fq) {own} (ho : L j = own) (hL : ∀ a, (L a).length = own.length) (hn : own.length ≤ 2 ^ 14) :
    GyreHelped.Small (routed L fun _ => List.replicate 32 0) ∧
      y.unsealed flat1 w j s own (routed L fun _ => List.replicate 32 0) = .ok (L, y.absorb flat1 w ((ofFn L).flatMap three)) := by
  refine ⟨routed_small w.bounds.2.2.2.2.1 fun a => ⟨(hL a).trans_le hn, List.length_replicate⟩, ?_⟩
  rw [Party.unsealed, read_routed (fun a => ⟨hL a, List.length_replicate⟩) fun _ => by omega]
  exact if_pos ⟨ho, fun _ _ => by show List.replicate 32 (0 : Fin 256) = ofFn (0 : Fin 32 → Fin 256); decide⟩
theorem heard_sealed (z : ℕ → Fq) {v k} (n : y.node flat1 w j = .sealed v k) (h0 : j.val = 0) (hv : v.length ≤ 2 ^ 14) (hd : ∀ e ∈ v, 1 ≤ e.2) :
    ∃ b, GyreHelped.Small b ∧ y.hear flat1 w j b = .ok (sealedAs flat1 w y v.length (lines z v)) := by
  obtain ⟨a, e⟩ := unsealed_zero (y := y) (j := j) (y.seals w) (lines z v) (lines_own j z v h0) (by simp [lines]) (by simpa using hv)
  refine ⟨_, a, ?_⟩
  rw [Party.hear, n]
  simp only [e, Except.bind]
  exact if_pos (lines_fit z v hd)
include hj in
omit [Wide] [Streams] in
theorem ends_final (hp : y.phase = .final) : Finishes w y := by
  have m := w.bounds.2.2.2.2.1
  refine .helps hj (by simp [hp]) (b := List.replicate (32 * w.c.M) 0) (by unfold GyreHelped.Small; rw [List.length_replicate]; omega)
    (z := ([], { y with phase := .done })) ?_ ⟨[], by simp, rfl⟩
  rw [Party.helps, hp]
  simp only [List.length_replicate, ne_eq, not_true, if_false]
  refine if_pos fun a _ => ?_
  have := a.2
  rw [List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
  show List.replicate 32 (0 : Fin 256) = ofFn (0 : Fin 32 → Fin 256)
  decide
include hj hh hN in
theorem ends_products {a c k} (n : y.node flat1 w j = .deal a c k) : ∃ r y', y.speak flat1 w j = .ok (r, y') ∧ Finishes w y' := by
  have hv : Valid w.c.geo := geo_valid ⟨w.valid, fun _ => [], fun _ => [], fun _ => [], fun _ _ => []⟩
  refine ⟨_, { y with phase := .products, two := ((Helper.new _).round flat1 (y.second flat1 w j) (y.second flat1 w j).task).2 },
    by rw [Party.speak]; simp only [n, Party.relay, task_round, Except.bind]; rfl, ?_⟩
  refine feed (p := y.second flat1 w j) (V := []) (fun x => { y with phase := .products, two := x }) (fun x b r x' hb e c h => ?_)
    (fun x b r x' hb e c _ => ?_) (by rw [task_round]; simp) (started (reach_any hv hh.ge (fun _ _ _ => rfl) 11 (fun τ => ?_) (fun τ => ?_) ?_ ?_ ?_))
  · exact .helps hj (by simp) hb (z := (r, { y with phase := .products, two := x' })) (by
      rw [Party.helps]; simp only [Party.relay]; erw [e]; simp only [Except.bind, if_neg c]) h
  · exact .helps hj (by simp) hb (z := Party.finish flat1 w { y with phase := .products, two := x' } j) (by
      rw [Party.helps]; simp only [Party.relay]; erw [e]; simp only [Except.bind, if_pos c]) (ends_final hj rfl)
  · exact Key.counts.2.2.1 _ lock slots w.c.N _ _ τ
  · refine And.intro (fun s hs => ?_) fun _ => trivial
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hs
    have := List.getElem_mem hi
    generalize (Key.prodShows _ _ _ _)[i] = s at this
    simp only [Key.prodShows, List.mem_flatMap, List.mem_map] at this
    obtain ⟨_, -, _, -, _, -, rfl⟩ := this
    simp [Key.Slots.mulShow]
  · show 0 + w.c.N * 256 * 11 + (w.c.N * 256 * 11 + 0) ≤ 2 ^ 19
    omega
  · show (w.c.N * 256 * 11 + 0) * 11 ≤ 2 ^ 28
    omega
  · show (ofFn _).length < 2 ^ 32
    rw [List.length_ofFn]; norm_num
include hj h0 hh hl hN in
theorem ends_middle {o F} (hp : y.phase = .middle) (s0 : y.seals w = 0) (n : y.node flat1 w j = tailC w j o F 0) : Finishes w y := by
  obtain ⟨-, -, -, m2, m, -⟩ := w.bounds
  have deg {n} (f : Fin n → Fq) : ∀ e ∈ (List.ofFn f).map (·, w.c.h), 1 ≤ e.2 := fun e he => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; exact hh.ge
  obtain ⟨rho, A, hA⟩ := GyreHelped.Witness.expands
  obtain ⟨b₁, a₁, e₁⟩ := heard_list 0 n h0 (by simp) (deg _)
  generalize hy₁ : Party.after w (y.absorb flat1 w b₁) _ = y₁ at e₁
  have n₁ : y₁.node flat1 w j = .coin .form fun δ => .echo (tailF w j o F 0 δ) := by
    rw [← hy₁, Party.absorb, node_next y, n, tailC, Plan.after_list_listed, if_pos (polys_length ..)]
  obtain ⟨δ, t₁⟩ : ∃ δ, y₁.toss flat1 w j = y₁.after w [.coin δ] := by
    unfold Party.toss
    rw [n₁, show y₁.view = y.view ++ [_] by rw [← hy₁]; rfl, List.getLast?_concat]
    exact ⟨_, rfl⟩
  generalize hy₂ : y₁.after w [.coin δ] = y₂ at t₁
  have n₂ : y₂.node flat1 w j = .echo (tailF w j o F 0 δ) := by rw [← hy₂, node_next y₁ y₁.dg, n₁]; rfl
  have p₂ : y₂.phase = .middle ∧ y₂.seals w = 0 := by rw [← hy₂, seals_after, ← hy₁, seals_after]; exact ⟨hp, s0⟩
  refine .mid hj hp a₁ e₁ (y' := y₂) (by rw [t₁, Party.speak]; simp only [n₂]; rfl) ?_
  obtain ⟨a₂, e₂⟩ := unsealed_zero (y := y₂) (j := j) 4 (fun _ => []) rfl (fun _ => rfl) (by simp)
  generalize hy₃ : Party.after w (y₂.absorb flat1 w ((ofFn fun _ : Fin w.c.M => ([] : List Fq)).flatMap three)) [.echoed] = y₃
  have n₃ : y₃.node flat1 w j = tailF w j o F 0 δ := by rw [← hy₃, Party.absorb, node_next y₂, n₂]; rfl
  have p₃ : y₃.phase = .middle ∧ y₃.seals w = 0 := by rw [← hy₃, seals_after]; exact p₂
  refine .mid hj p₂.1 a₂ (y₁ := y₃) (by rw [Party.hear, n₂]; simp only [e₂, Except.map, hy₃]) (y' := y₃)
    (by rw [toss_same (fun _ _ e => by cases n₃.symm.trans e), Party.speak]; simp only [n₃, tailF]; rfl) ?_
  obtain ⟨b₃, a₃, e₃⟩ := heard_list 0 n₃ h0 (by simp) (fun e he => by
    simp only [List.mem_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at he
    rcases he with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> dsimp only <;> omega)
  generalize hy₄ : Party.after w (y₃.absorb flat1 w b₃) _ = y₄ at e₃
  have n₄ : y₄.node flat1 w j = tailR w j o F 0 := by
    rw [← hy₄, Party.absorb, node_next y₃, n₃, tailF, Plan.after_list_listed, if_pos (polys_length ..), if_pos]
    intro e he i hi s hs
    obtain rfl : i = 0 := by simpa using hi
    obtain rfl : s = 0 := by simpa [hl] using hs
    rw [Nat.cast_zero, neg_zero, lines_zero _ _ m2 m (by simp; omega), lines_zero _ _ m2 m (by simp; omega)]
    rfl
  have p₄ : y₄.phase = .middle ∧ y₄.seals w = 0 := by rw [← hy₄, seals_after]; exact p₃
  refine .mid hj p₃.1 a₃ e₃ (y' := y₄)
    (by rw [toss_same (fun _ _ e => by cases n₄.symm.trans e), Party.speak]; simp only [n₄, tailR, p₄.2]; rfl) ?_
  let z (i : ℕ) : Fq := if h : i < 32 then ((rho ⟨i, h⟩).val : ℕ) else 0
  obtain ⟨b₄, a₄, e₄⟩ := heard_sealed z n₄ h0 (by simp) (deg _)
  have az (b : Fin 32) : (Key.atZero 32 (polysOf w.c.M ((ofFn o.rho).map (·, w.c.h)).length (lines z ((ofFn o.rho).map (·, w.c.h)))) b).val =
      (rho b).val := by
    rw [Key.atZero, lines_zero _ _ m2 m (by simp)]
    simp only [z, dif_pos b.2]
    exact ZMod.val_cast_of_lt ((rho b).2.trans (by norm_num [q]))
  have er : Key.rhoOf (Key.atZero 32 (polysOf w.c.M ((ofFn o.rho).map (·, w.c.h)).length (lines z ((ofFn o.rho).map (·, w.c.h))))) = rho :=
    funext fun b => Fin.ext (by rw [Key.rhoOf, az]; exact Nat.mod_eq_of_lt (rho b).2)
  generalize hy₅ : sealedAs flat1 w y₄ _ _ = y₅ at e₄
  have n₅ : y₅.node flat1 w j = tailT w j o F 0 rho := by
    rw [← hy₅, sealedAs_node, n₄, tailR, Plan.after_sealed_sealed, if_pos (polys_length ..), if_pos fun b => by rw [az]; exact (rho b).2, er]
  have p₅ : y₅.phase = .middle ∧ y₅.rho = rho := by rw [← hy₅, sealedAs, if_pos p₄.2]; exact ⟨p₄.1, er⟩
  refine .mid hj p₄.1 a₄ e₄ (y' := y₅) (by
    rw [toss_same (fun _ _ e => by cases n₅.symm.trans e), Party.speak]
    simp only [n₅, tailT]
    exact if_neg fun h => by rw [p₅.2, GyreHelpedBatch.expand, hA] at h; cases h.2) ?_
  obtain ⟨b₅, a₅, e₅⟩ := heard_sealed 0 n₅ h0 (by rw [List.length_map, List.length_ofFn]; norm_num) (deg _)
  generalize hy₆ : sealedAs flat1 w y₅ _ _ = y₆ at e₅
  obtain ⟨a, c, k, n₆⟩ : ∃ a c k, y₆.node flat1 w j = .deal a c k := by
    rw [← hy₆, sealedAs_node, n₅, tailT, Plan.after_sealed_sealed, if_pos (polys_length ..), tailB, batch, if_neg (by omega)]
    exact ⟨_, _, _, rfl⟩
  obtain ⟨r, y', e, h⟩ := ends_products hj hh hN n₆
  exact .mid hj p₅.1 a₅ e₅ (by rw [toss_same fun _ _ e => by cases n₆.symm.trans e]; exact e) h
include hj h0 hh hl hN in
theorem ends_deals (hp : y.phase = .deals) (hv : y.view = []) : Finishes w y := by
  have bd := w.bounds
  have gv : Valid w.c.geo := geo_valid ⟨w.valid, fun _ => [], fun _ => [], fun _ => [], fun _ _ => []⟩
  let x : {x : Fin w.c.parties → List Fq // ∀ p : Fin w.c.parties, (x p).length = (y.sent flat1 w p 0 j).length} :=
    ⟨fun p => y.sent flat1 w p 0 j, fun _ => rfl⟩
  have sz := flatten_le (n := 2 ^ 15) (fun p => wire (x.1 p)) fun p => by
    have := count_le w.c p
    rw [wire_length]
    simp only [x, Party.sent, Deal.formSent]
    split_ifs <;> simp [List.length_flatMap, Deal.forms]
    omega
  have : w.c.parties * 2 ^ 15 ≤ 1152 * 2 ^ 15 := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨x', e⟩ : ∃ x', read (fun x : {x : Fin w.c.parties → List Fq // ∀ p : Fin w.c.parties, (x p).length = (y.sent flat1 w p 0 j).length} =>
      (ofFn fun p => wire (x.1 p)).flatten) (ofFn fun p => wire (x.1 p)).flatten = some x' := ⟨_, dif_pos ⟨x, rfl⟩⟩
  generalize hy : ({ y with phase := .circuit, got := fun p => if h : p < w.c.parties then x'.1 ⟨p, h⟩ else [] } : Party w.c) = y'
  have v' : y'.view = [] ∧ y'.phase = .circuit := hy ▸ ⟨hv, rfl⟩
  refine .helps hj (.inl hp) (b := (ofFn fun p => wire (x.1 p)).flatten) (by unfold GyreHelped.Small; omega)
    (z := (_, { y' with one := ((Helper.new _).round flat1 (y'.first flat1 w j) (y'.first flat1 w j).task).2 }))
    (by rw [Party.helps, hp]; simp only [e, Party.relay, task_round, Except.bind]; rw [← hy]) ?_
  refine feed (p := y'.first flat1 w j) (V := opening) (fun x => { y' with one := x }) (fun x b r x' hb e c h => ?_)
    (fun x b r x' hb e c hV => ?_) (by rw [task_round]; simp) (first_passes gv hh.ge (fun _ _ _ => rfl) _ rfl rfl)
  · exact .helps hj (.inr (.inl v'.2)) hb (z := (r, { y' with one := x' })) (by
      rw [Party.helps]; simp only [v'.2, Party.relay]; erw [e]; simp only [Except.bind, if_neg c]) h
  · obtain ⟨a, na⟩ := round_passed (O := flat1) (p := y'.first flat1 w j) (x := x) (b := b) (by rw [e]) (by rw [e]; exact c)
    rw [e] at na
    obtain ⟨o, rfl⟩ := live _ _ _ _ _ hV na
    generalize hu : Party.absorb flat1 w { y' with phase := .middle, one := x' } x'.dg = u
    have n : u.node flat1 w j = tailC w j o (u.forms flat1 w j) 0 := by
      rw [Party.node, rest_some flat1 w j u (o := o) (by rw [← hu, Party.drawn]; erw [na]), show u.view = [] from hu ▸ v'.1]; rfl
    refine .helps hj (.inr (.inl v'.2)) hb (z := (_, u)) (by
      rw [Party.helps]; simp only [v'.2, Party.relay]; erw [e]; simp only [Except.bind, if_pos c, hu]
      rw [Party.speak]; simp only [n, tailC]; rfl) (ends_middle hj h0 hh hl hN (by rw [← hu]; rfl) (by rw [Party.seals, show u.view = [] from hu ▸ v'.1]; rfl) n)
include hj h0 hh hl hN in
theorem ends_start (raw) (hn : w.c.parties = 3) (ht : GyreHelped.Small w.task) : Finishes w (w.start flat1 raw) := by
  have hm : w.me < w.c.M := hj ▸ j.2
  have m0 : w.me = 0 := hj ▸ h0
  obtain ⟨o₁, l₁, e₁, n₁, m₁⟩ : ∃ o l, (w.start flat1 raw).link.first flat1 flat = .ok (o, l) ∧ l.n = 3 ∧ l.me = 0 :=
    ⟨_, _, if_pos fun _ _ => rfl, hn, m0⟩
  obtain ⟨o₂, l₂, e₂, n₂, m₂⟩ : ∃ o l, l₁.second flat1 flat (List.replicate 6272 0) = .ok (o, l) ∧ l.n = 3 ∧ l.me = 0 :=
    ⟨_, _, if_pos ⟨by rw [n₁, List.length_replicate], fun _ _ => ⟨rfl, rfl⟩⟩, n₁, m₁⟩
  obtain ⟨k, e₃⟩ : ∃ k, l₂.third flat1 flat (List.replicate 3200 0) = .ok k := by
    have pe : l₂.peers = [1, 2] := by rw [Linking.peers, n₂, m₂]; decide
    unfold Linking.third
    simp only []
    rw [if_neg (by rw [n₂, List.length_replicate]; decide), if_neg (not_not.2 ?_)]
    · exact ⟨_, if_pos fun _ _ => rfl⟩
    · intro p hp
      have lt : l₂.peers.idxOf p < 2 := by have := List.idxOf_lt_length_of_mem hp; rw [pe] at this ⊢; exact this
      rw [Linking.part, List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
      show List.replicate 32 (0 : Fin 256) = ofFn (0 : Fin 32 → Fin 256)
      decide
  have s (n) (h : n < 2 ^ 20) : GyreHelped.Small (List.replicate n (0 : Fin 256)) := by unfold GyreHelped.Small; rw [List.length_replicate]; omega
  generalize List.replicate 6272 (0 : Fin 256) = b₂, s 6272 (by norm_num) = s₂ at e₂
  generalize List.replicate 3200 (0 : Fin 256) = b₃, s 3200 (by norm_num) = s₃ at e₃
  refine .of ht ?_
  rw [show (Party.round flat1 flat w (w.start flat1 raw) w.task).2 = { w.start flat1 raw with phase := .keys, link := l₁ } by
    unfold Party.round; simp only [show (w.start flat1 raw).phase = .start from rfl, if_true, e₁, Except.map]]
  refine .of s₂ ?_
  rw [show (Party.round flat1 flat w { w.start flat1 raw with phase := .keys, link := l₁ } b₂).2 =
    { w.start flat1 raw with phase := .ciphers, link := l₂ } by unfold Party.round; simp only [e₂, Except.map]]
  refine .of s₃ ?_
  rw [show (Party.round flat1 flat w { w.start flat1 raw with phase := .ciphers, link := l₂ } b₃).2 =
    { w.start flat1 raw with phase := .deals, link := l₂, lasting := k.1, runKey := k.2 } by
      unfold Party.round; simp only [e₃, Except.map, if_pos hm]]
  exact ends_deals hj h0 hh hl hN rfl rfl

/-! ## The translated party -/
def trio : Committee := ⟨3, 2, 3, 1, 1, 1, true⟩
def keyOf (p : ℕ) : Bytes := List.replicate 1568 (.ofNat 256 p)
/-- The party after a list of messages. -/
def turns [Streams] : keygen.Party → List (Slice U8) → Result keygen.Party
  | x, [] => ok x
  | x, b :: l => do let r ← x.round b; turns r.2 l
omit [Wide] [Streams] in
/-- **A helper ends.** In setting A with three parties, outside calls that compute some oracles and KEM, and some messages, take the translated party 0 from its making to its end,
where it gives a public value, a holder's key and a helper's key. -/
theorem helper_done [wd : Wide] : ∃ (X : Streams) (O : Oracles) (K : Kem) (raw : _), Outside X O K raw ∧ ∃ (task : Array U8 32#usize) (keys : alloc.vec.Vec (alloc.vec.Vec U8)) (own : Array U8 64#usize)
    (seed : Array U8 32#usize) (bs : List (Slice U8)) (x₀ x : keygen.Party),
    keygen.Party.new ⟨3#usize, 2#usize, 3#usize, 1#usize, 1#usize, 1#usize, true⟩ 0#usize task keys own seed = ok (.Ok x₀) ∧ turns x₀ bs = ok x ∧
    x.step = .Done ∧ (∃ p x', x.take_public = ok (some p, x')) ∧ (∃ k x', keygen.Party.impl.holder_key x = ok (some k, x')) ∧
    ∃ k x', keygen.Party.impl.helper_key x = ok (some k, x') := by
  obtain ⟨X, hX⟩ := any_outside wd flat1 flat 0
  obtain ⟨task, et⟩ := exists_array 32#usize (b := List.replicate 32 0) (by simp)
  obtain ⟨own, eo⟩ := exists_array 64#usize (b := List.replicate 64 0) (by simp)
  obtain ⟨keys, ek⟩ := exists_map (f := fun s : alloc.vec.Vec U8 => bytes s.val) (l := (List.range 3).map keyOf) (by simp [GyreHelped.Small])
    fun b hb => exists_bytes (by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hb; rw [GyreHelped.Small, keyOf, List.length_replicate]; norm_num)
  have nd : ((List.range 3).map keyOf).Nodup := List.Nodup.map_on (fun p hp q hq h => by
    have h' := (List.replicate_right_inj (by decide)).1 h
    rw [List.mem_range] at hp hq
    revert h'; interval_cases p <;> interval_cases q <;> decide) List.nodup_range
  have named : Names flat ⟨trio, by simp [Committee.Valid, trio], 0, by decide, List.replicate 32 0, keyOf, List.replicate 64 0,
      List.replicate 32 0⟩ ⟨3#usize, 2#usize, 3#usize, 1#usize, 1#usize, 1#usize, true⟩ 0#usize task keys own task :=
    ⟨⟨rfl, rfl⟩, ⟨et, eo, et⟩, ⟨ek, by rw [owned, ek]; exact nd⟩, fun p _ => List.length_replicate, rfl⟩
  have short : ∀ k ∈ keys.val, k.val.length < 2 ^ 21 := fun k hk => by
    have : bytes k.val ∈ (List.range 3).map keyOf := ek ▸ List.mem_map_of_mem hk
    obtain ⟨p, -, e⟩ := List.mem_map.1 this
    have := congrArg List.length e
    rw [keyOf, List.length_replicate, bytes, List.length_map] at this
    omega
  obtain ⟨r, e₀, hr⟩ := WP.spec_imp_exists (generates wd X flat1 flat 0 hX _ 0#usize task keys own task short)
  cases r with
  | Err e => exact absurd ⟨_, named⟩ hr.2
  | Ok x₀ =>
    obtain ⟨w, nm, R, r₀, hR⟩ := hr
    have hc : trio = w.c := nm.shape.1
    have hm : 0 = w.me := nm.shape.2
    have m3 : w.c.M = 3 := hc ▸ rfl
    obtain ⟨bs, h1, h2⟩ := ends_start (w := w) (j := ⟨0, by omega⟩) hm rfl (hc ▸ rfl) (hc ▸ rfl) (hc ▸ by decide) 0 (hc ▸ rfl)
      (by rw [← nm.seeds.1, et]; simp [GyreHelped.Small])
    have go : ∀ (bs : List Bytes) x y, (∀ b ∈ bs, GyreHelped.Small b) → R x y →
        ∃ ss x', turns x ss = ok x' ∧ R x' (bs.foldl (fun y b => (y.round flat1 flat w b).2) y) := fun bs => by
      induction bs with
      | nil => exact fun x y _ h => ⟨[], x, rfl, h⟩
      | cons b bs ih =>
        intro x y hs h
        obtain ⟨s, rfl⟩ := exists_slice (hs b List.mem_cons_self)
        obtain ⟨⟨r, x'⟩, e1, -, h'⟩ := WP.spec_imp_exists ((hR x y h).2 s (by simpa [GyreHelped.Small] using hs _ List.mem_cons_self))
        obtain ⟨ss, x'', a, c⟩ := ih x' _ (fun b hb => hs b (List.mem_cons_of_mem _ hb)) h'
        exact ⟨s :: ss, x'', by rw [turns, e1, bind_tc_ok]; exact a, c⟩
    obtain ⟨ss, x, a, c⟩ := go bs x₀ _ h1 r₀
    have en := (hR _ _ c).1
    refine ⟨X, _, _, _, hX, task, keys, own, task, ss, x₀, x, e₀, a, ((WP.spec_ok _).1 en.step).1.2 h2, ?_, ?_, ?_⟩
    · obtain ⟨⟨_ | o, x'⟩, e, ho⟩ := WP.spec_imp_exists en.key
      exacts [absurd h2 ho, ⟨o, x', e⟩]
    · obtain ⟨⟨_ | o, x'⟩, e, ho⟩ := WP.spec_imp_exists en.holder
      exacts [absurd ⟨h2, .inl (hc ▸ rfl)⟩ ho, ⟨o, x', e⟩]
    · obtain ⟨⟨_ | o, x'⟩, e, ho⟩ := WP.spec_imp_exists en.helper
      exacts [absurd ⟨h2, by omega⟩ ho, ⟨o, x', e⟩]
end Refine.GyreHelpedBatch.Witness.KeyEnd
