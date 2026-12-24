import MoulinMajority.Sealed.Adaptive.Keys.Witness.Stores
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Met
import MoulinMajority.Witness.NonzeroKey.Facts
import MoulinMajority.Witness.Runs.MoreSigAll
import Moulin.Proof.Gauss.Top.Wit
/-! # The goals can be reached, and the bound on falls is needed -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Witness (large large_members large_bears)
open MoulinMajority.Witness.Keyed (s₁ key_facts)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
variable {G : Setup} {α : Type} {o : Tables G} {W : Gear G}

/-- The steps and falls of one path, as a list. -/
theorem scripted (p : Net W α) (w) : ∃ xs : List (Threshold.Move (layered W)), ∀ (β : Type) (a : β) y, ran o (script xs a y) w = (a, (ran o p w).2) ∧
    Law.Calls Threshold.Move.isOracle (script xs a y) 0 ∧ ∀ c n, Law.Calls c p n → Law.Calls c (script xs a y) n := by
  induction p generalizing w with
  | ret a => exact ⟨[], fun _ _ _ => ⟨rfl, trivial, fun _ _ _ => trivial⟩⟩
  | draw q k ih =>
    obtain ⟨xs, e⟩ := ih q.support_nonempty.some w
    exact ⟨xs, fun β a y => ⟨(e β a y).1, (e β a y).2.1, fun c n u => (e β a y).2.2 c n (u _ q.support_nonempty.some_mem)⟩⟩
  | ask x k ih =>
    obtain ⟨xs, e⟩ := ih (eval o ((model W).answer x w)).1 (eval o ((model W).answer x w)).2
    cases h : x.isOracle
    · exact ⟨x :: xs, fun β a y => ⟨by rw [ran_ask o x k, ← (e β a y).1]; exact ran_ask .., ⟨by rw [h]; rfl, fun _ => (Nat.zero_sub _).symm ▸ (e β a y).2.1⟩,
        fun c n u => ⟨u.1, fun _ => (e β a y).2.2 c _ (u.2 _)⟩⟩⟩
    · obtain ⟨z, rfl⟩ : ∃ z, x = .oracle z := by cases x <;> first | exact ⟨_, rfl⟩ | cases h
      exact ⟨xs, fun β a y => ⟨(e β a y).1, (e β a y).2.1, fun c n u => Law.calls_mono ((e β a y).2.2 c _ (u.2 _)) (Nat.sub_le ..)⟩⟩
/-- A table that is chosen for g and T. -/
def chosen (g : (z : Ora) → z.Ans) (T : Table G) : Tables G
  | .inl (.inl z) => g z
  | .inl (.inr (.hash _)) => (0 : Dig)
  | .inl (.inr (.streams _ a b)) => T a b
  | .inr (.wide _) => fun _ => OnBytes.Witness.tbWide
  | z => (Oracle.law G z).support_nonempty.some
theorem chosen_is (g) (T : Table G) : Chosen g T (chosen g T) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ => MoulinMajority.Sealed.Keys.wideOf_zero⟩
theorem decodes : Decodes := fun G => ⟨some_gear G, fun g T => ⟨_, chosen_is g T⟩⟩
theorem fixed_left (p : X α) : fixed o (p.via fun z => .ask (.inl (.inl z)) .ret) = fixed (fun z => o (.inl (.inl z))) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (PMF.bind q) (funext ih)
  | ask z k ih => exact ih _
attribute [local irreducible] verify digest in
/-- At the table with a constant H, Verify takes a short response under each key. -/
theorem verify_flat (e : ∀ z, o (.inl (.inl z)) = Chain.table z) (pub k m) :
    fixed o ((layered W).verify pub k m ⟨take 48 Chain.full, 0, fun _ => false⟩) = .pure True := by
  have ok (k : PK) := MoulinMajority.Witness.More.verify_short k m (z := 0) (Finset.sup_le fun i _ => by simp [centred])
  have hh : Adaptive.hash = MoulinMajority.hash := rfl
  show fixed _ (Prog.via _ _) = _
  rw [fixed_left, funext e]
  simp only [KeyOnly.accepts, fixed_bind, call, fixed, PMF.pure_bind, hh, fixed_eval _ (MoulinMajority.Witness.More.noDraw_verify _ _ _), fixed_pure]
  exact congrArg PMF.pure (eq_true ⟨ok _, by simp [KeyOnly.weight]⟩)
/-- The path on which the goals are reached. -/
theorem winning : ∃ W : Gear large, (∀ n ≤ 2 ^ 129, Fits W n (2 ^ 56)) ∧ ∀ F, #F ≤ 63 → ∃ (xs : List (Threshold.Move (layered W))) (f : Claim) (i : _) (u : _) (v : _) (o : _) (z : _),
    (∀ (α : Type) (a : α), (∀ y, Law.Calls Threshold.Move.isOracle (script xs a y) 0) ∧ Paced (script xs a) (70 * 128) univ.offDiag 1 ∧
      ∀ y, (a, z) ∈ outcomes o (script xs a y) (opening W 0 0 0)) ∧
    (∀ (α : Type) (win : Goal (layered W) α) a, fixed o (win a z) = .pure True → fixed o (amid F win a z) = .pure True) ∧ fixed o (forged f z) = .pure True ∧
    ∀ a ∈ [Guess.key f.1 s₁, .modP i f.1 u, .modQ i f.1 v], fixed o (exposed a z) = .pure True := by
  obtain ⟨W, dec, hW, fits, -, -, ok, -⟩ := fits_large
  obtain ⟨T, N, key, c, few, -, run⟩ := made_run large_ready Chain.table key_facts.1 key_facts.2.2.1 0
  refine ⟨W, fits, fun F hF => ?_⟩
  let at' (i : Party large) : Option ℕ := if i ∈ F then some 2 else none
  obtain ⟨z, r, -, e⟩ := run W dec (chosen Chain.table T) 0 0 0 at' hW (chosen_is ..).weak (ok _ _ _) (large_bears (le_trans (le_of_eq (congrArg card (by ext i; simp [at']))) hF))
  obtain ⟨xs, s⟩ := scripted (o := chosen Chain.table T) (making W dec N at') (opening W 0 0 0)
  have fl : fallen z.w.log = F := by ext i; simp [mem_fallen, (e.fell i).1, at']
  obtain ⟨i, -, si⟩ := exists_mem_notMem_of_card_lt_card (s := F) (t := univ) (hF.trans_lt (by rw [card_fin]; decide))
  obtain ⟨κ, rc, -⟩ := e.stored i (by rw [fl, large_members]; simpa using si)
  have keep (P : Vals → Prop) (u : P (curve (large.f 0) c (large.point i))) : Keeps z.w i key P := 
    ⟨mem_fallen.not.1 (fl ▸ si), (key, curve (large.f 0) c (large.point i), κ), by rw [rc]; exact List.mem_singleton_self _, rfl, u⟩
  have pc := paced (W := W) (dec := dec) (F := at') few
  refine ⟨xs, (key, [], ⟨take 48 Chain.full, 0, fun _ => false⟩), i, both fun k => (curve (large.f 0) c (large.point i) k).1, fun k => (curve (large.f 0) c (large.point i) k).2,
    chosen Chain.table T, z.w, fun α a => ⟨fun y => (s α a y).2.1, ⟨fun y => (s α a y).2.2 _ _ (pc.1 y), fun y => ⟨fun j => (s α a y).2.2 _ _ ((pc.2 y).1 j), (s α a y).2.2 _ _ (pc.2 y).2⟩⟩,
      fun y => mem_of_ran _ (by rw [(s α a y).1, r])⟩, fun α win a u => ?_, ?_, fun a m => ?_⟩
  · rw [amid, fixed_bind, u, PMF.pure_bind]
    refine congrArg PMF.pure (eq_true ⟨trivial, fl, fun j m => ?_⟩)
    obtain ⟨a, b, c, -, d, -, f⟩ := (e.fell j).2 2 (if_pos m) (large_members ▸ mem_univ _) one_le_two (by omega)
    exact ⟨a, b, c, d, f le_rfl⟩
  · rw [forged, fixed_bind, verify_flat fun _ => rfl, PMF.pure_bind]
    exact congrArg PMF.pure (eq_true ⟨trivial, e.budget.2.2.1, e.budget.2.2.2 _, e.budget.1, e.budget.2.1⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [congrArg PMF.pure (eq_true ⟨⟨e.budget.2.2.1, e.secret.2.1⟩, e.budget.1, e.budget.2.1⟩), congrArg PMF.pure (eq_true ⟨keep _ rfl, e.budget.1, e.budget.2.1⟩),
      congrArg PMF.pure (eq_true ⟨keep _ fun _ => rfl, e.budget.1, e.budget.2.1⟩)]
theorem Paced.more {A : Threshold.Adversary (layered W) α} {M M' P r} (h : Paced A M P r) (e : M ≤ M') : Paced A M' P r := ⟨fun y => Law.calls_mono (h.1 y) e, h.2⟩
theorem canBeWon : CanBeWon := by
  obtain ⟨W, fits, h⟩ := winning
  refine ⟨W, fits _ (by norm_num), fun F hF => ?_⟩
  obtain ⟨xs, f, i, u, v, o, z, a, b, c, d⟩ := h F hF
  refine ⟨xs, f, s₁, i, u, v, fun α y => ⟨(a α y).1, Paced.more (a α y).2.1 (by norm_num)⟩, fun win m => ?_,
    fun y my win m => ?_⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m <;> rcases m with rfl | rfl
  exacts [chance_pos ((a _ f).2.2 _) c, chance_pos ((a _ f).2.2 _) (b _ _ _ c), chance_pos ((a _ y).2.2 _) (d y my), chance_pos ((a _ y).2.2 _) (b _ _ _ (d y my))]
open Shared.Gauss.Top (mass_one after_caps layered_shadow) in
theorem canBeWonQuantum : CanBeWonQuantum := by
  obtain ⟨W, fits, h⟩ := winning
  refine ⟨W, fits _ (by norm_num), fun F hF => ?_⟩
  obtain ⟨xs, f, -, -, -, o, z, a, b, c, -⟩ := h F hF
  obtain ⟨u, v, m⟩ := a _ f
  let y₀ : (Sessions.types large Unit).Pub × (Party large → Option (layered W).State) := (([], ()), fun _ => none)
  have s := funext (layered_shadow (I := (Sessions.types large Unit).Pub × (Party large → Option (layered W).State)) (Threshold.Move.oracle (.inl (.inl (.h [])))) (script xs f y₀))
  refine ⟨Shared.Gauss.Top.layered (.oracle (.inl (.inl (.h [])))) (script xs f y₀), _, xs, f, ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (u y₀)⟩⟩, s, ?_⟩
  rw [show Quantum.Attacker.shadow _ = _ from s]
  exact ⟨⟨fun _ => ⟨Nat.zero_le _, fun _ => Law.calls_mono (v.1 y₀) (show _ ≤ 2 ^ 56 - 0 by norm_num)⟩, fun _ => ⟨fun i => ⟨Nat.zero_le _, fun _ => (v.2 y₀).1 i⟩, le_rfl, fun _ => (v.2 y₀).2⟩⟩,
    chance_pos (o := o) (m y₀) (b _ _ _ c)⟩

/-! ## The bound on falls -/
theorem point_back (fit : G.Fit) {F : Finset (Party G)} (sub : F ⊆ G.members 0) {f : ℕ} (many : f + 1 ≤ #F) {r : Row} {s : Pair} (rng : InRange s) {c : ℕ → Vals}
    (zero : c 0 = keyAndGram r s) {v : Party G → Vals} (h : ∀ j ∈ F, v j = curve f c (G.point j)) : (both fun k => (MoulinMajority.through G.point F v 0 k).1.valMinAbs) = s := by
  have e : MoulinMajority.through G.point F v 0 = c 0 := by
    rw [show MoulinMajority.through G.point F v 0 = MoulinMajority.through G.point F (fun j => curve f c (G.point j)) 0 from sum_congr rfl fun j m => by rw [h j m],
      through_curve (x := G.point) (s := F) ((fit.2 0).1.injOn.mono sub) (fun a _ => (fit.1 a).2) many]
    simp [curve, sum_range_succ']
  rw [e, zero]; exact Adaptive.Witness.key_back r rng
theorem pastBound : PastBound := by
  refine ⟨fun G W w ρ h b => absurd (b.1 ρ) (not_le.2 h), fun G hG g s B hs hb => ?_⟩
  obtain ⟨T, N, key, c, -, near, run⟩ := made_run hG g hs hb B
  refine ⟨T, N, key, near, fun W dec o K h x F hW ch ok sub hF => ?_⟩
  obtain ⟨z, r, t, e⟩ := run W dec o K h x (fun _ => none) hW ch ok fun _ => by simp
  have up (i) : ¬ z.w.log.Corrupt i := by simp [(e.fell i).1]
  obtain ⟨w, r', st, ev, ag⟩ := ran_falls (o := o) F id injective_id z.w up
  have fl : fallen w.log = F := by ext j; simpa [mem_fallen, Log.Corrupt, ev] using fun m => (up j m).elim
  have rn (t rid) : Ran w.log t rid ↔ Ran z.w.log t rid := by simp [Ran, ev]
  refine ⟨w, mem_of_ran o ((ran_then o r).trans ((ran_then o r').trans (congrArg (·, w) ?_))), fl, fun b => ?_, ?_, by simpa only [Capped, rn] using e.budget.2.1, fun t' rid v => ?_, fun i m => ?_⟩
  · refine point_back hG.1 sub hF.ge hs e.secret.2.2 fun j m => ?_
    obtain ⟨κ, rc, -⟩ := e.stored j (mem_sdiff.2 ⟨sub m, mem_fallen.not.2 (up j)⟩)
    simp [m, rc]
  · have : #(G.members 0 ∩ fallen w.log) ≤ G.f 0 := b.1 0
    rw [fl, inter_eq_right.2 sub] at this
    omega
  · obtain ⟨i, run, y, u, n, m, v⟩ := e.budget.2.2.1
    exact congrArg PMF.pure (eq_true ⟨⟨i, run, y, u, n, (ev _).2 (.inl m), v⟩, e.secret.2.1⟩)
  · obtain ⟨rfl, rfl⟩ := t.marks _ _ ((rn ..).1 v)
    obtain ⟨j, mj, u⟩ := one_stands hG (C := F) (sizes hG).2 subset_rfl ((card_le_card inter_subset_right).trans hF.le)
    exact ⟨j, everyone_born ▸ mj, mem_fallen.not.1 (fl ▸ u), ag .. ▸ (t.line ..).1⟩
  · obtain ⟨κ, rc, -⟩ := e.stored i (mem_sdiff.2 ⟨(mem_sdiff.1 m).1, mem_fallen.not.2 (up i)⟩)
    exact ⟨mem_fallen.not.1 (fl ▸ (mem_sdiff.1 m).2), _, by rw [st, rc]; exact List.mem_singleton_self _, rfl, trivial⟩
end MoulinMajority.Adaptive.Sealed.Keys.Witness
