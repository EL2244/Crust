import Rime.Proof.Bound.Base
import Rime.Turns.Proof.Parted
import Rime.Turns.Proof.Whole.Top
import Rime.Turns.Statement
/-! # Rime in turns: the bound for any gains -/
open Common Common.Hop Rime.Constants Rime.Core Rime.Recorded
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound
open Rime.Masked (setting Session)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {form : Form} {quorum : Bool}

section Fit
variable (g : Group (setting ρ W)) (a : Share (setting ρ W)) (room : Room) {c : Ask (setting ρ W) (Point ρ W T) → Bool}
theorem rime_calls {c₀ : Ask (setting ρ W) (Masked.Point ρ W) → Bool} {n : ℕ} (x s) (h : Law.Calls c₀ (Masked.step g a room x s.base) n)
    (e : ∀ y, Law.Calls c (lift y) (c₀ y).toNat) : Law.Calls c (rime (T := T) g a room x s) n := by
  refine Law.calls_map.2 ?_
  generalize Masked.step g a room x s.base = p at h
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact calls_le (p := lift y) (e y) (fun r => ih r (h.2 r)) (by have := h.1; omega)
theorem step_calls {m d : ℕ} (hr : ∀ x s, Law.Calls c (rime (T := T) g a room x s) m) (hH : ∀ x, Law.Calls c (H x) d)
    (hf : ∀ y, Law.Calls c (fips y) d) (hk : ∀ j p ap, j ≠ a.i → Law.Calls c (key j p ap) d) (big : 3 * d ≤ m) (x s) :
    Law.Calls c (step form g a room x s) (m + (ρ.n + 2) * d) := by
  have der (S c') : Law.Calls c (derived (T := T) g a S c') (d + (ρ.n * d + 0)) := calls_add (hH _) fun _ => calls_add (calls_each fun p => by
    split_ifs with h; exacts [hk _ _ _ (mem_erase.1 h).1, trivial]) fun _ => trivial
  have e : (ρ.n + 2) * d = ρ.n * d + 2 * d := Nat.add_mul ..
  cases x with
  | offer => exact Law.calls_mono (hr _ _) (by omega)
  | commit u salt => exact calls_ite trivial (Law.calls_map.2 (Law.calls_mono (hr _ _) (by omega)))
  | approve Wk ctx M =>
    rw [step]; split_ifs with h
    · refine Law.calls_mono (n := d + (d + 0) + (d + (ρ.n * d + 0))) (calls_add (Share.calls_digest' hf _ _) fun _ => calls_add (hH _) fun _ =>
        calls_add (calls_each fun j => ?_) fun _ => trivial) (by omega)
      split_ifs with m; exacts [hk _ _ _ fun u => h.1 (u ▸ m), trivial]
    · trivial
  | reveal u S Wk cms sum ctx M =>
    refine calls_ite (calls_add (hr _ _) fun r => ?_) trivial
    split
    · exact calls_ite (Law.calls_mono (calls_add (m := 0) (calls_add (der _ _) fun _ => hH _) fun _ => trivial) (by omega)) trivial
    · trivial
  | sign u sd ak =>
    unfold step; dsimp only; split
    · exact calls_ite (Law.calls_mono (calls_add (der _ _) fun _ => calls_ite (hr _ _) trivial) (by omega)) trivial
    · exact Law.calls_mono (hr _ _) (by omega)
end Fit
theorem fit (h : ρ ∈ allowed) {U : PieceSet (setting ρ W)} {i} (f : Bound.Fit U i) : Keygen.Fit (signer ρ W T form quorum) U i (work ρ) :=
  ⟨(row_sizes ρ h).1, (row_sizes ρ h).2.1, f.honest, f.sub, f.lead, f.small, fun x => inferInstanceAs (Countable x.Ans), f.sound, fun g a r x l =>
    ⟨Law.calls_mono (step_calls g a r (d := 1) (fun x s => rime_calls g a r x s (Share.works ρ W g a r x s.base) fun y => by
        cases y <;> exact calls_one _) (fun _ => calls_one _) (fun _ => calls_one _) (fun _ _ _ _ => Law.calls_map.2 (calls_one _))
        (by have := Share.work_ge ρ; omega) x l) (by unfold work; omega),
      Law.calls_mono (step_calls g a r (d := 0) (fun x s => rime_calls g a r x s (masked_step g a r x s.base) fun y => by
        rcases y with _ | _ | u | ⟨j, u⟩ <;> first | exact none_call rfl | (cases u <;> exact calls_call _ le_rfl))
        (fun _ => none_call rfl) (fun _ => none_call rfl) (fun _ _ _ h => none_map (none_call (by simp [Barred, h]))) le_rfl x l) (by omega)⟩⟩

theorem layers : Layers := ⟨tools, Keygen.claims.1, Keygen.claims.2.1, Keygen.claims.2.2.1, Sess.bound tools, Sess.two tools, Sess.triesShape,
  Share.sessions tools, Share.shape, boundOpen tools, boundMasked tools, holdsOpen, holdsMasked, Recorded.opens, Recorded.masked⟩
theorem lit (L : Lights) (form : Form) (U : PieceSet (setting ρ W)) (quorum : Bool) : Light form (down (T := T) form U quorum) := by
  cases quorum; exacts [(L ρ W T form U).2, (L ρ W T form U).1]
theorem few {U : PieceSet (setting ρ W)} {i} (h : ρ ∈ allowed) (f : Bound.Fit U i) : 0 < ρ.t ∧ #W.C < ρ.t :=
  have z := (row_sizes ρ h).1
  ⟨z, (card_le_card f.sub).trans_lt (by have e : #U.1 = ρ.t - 1 := U.2; change #U.1 < ρ.t; omega)⟩
theorem added_mono {v : Gains} (p : Pos v) (N : ℕ) {x y : ℝ} (h : x ≤ y) : added ρ quorum v N x ≤ added ρ quorum v N y := by
  unfold added; split_ifs
  · have := ((p 1 (N + 2)).1 (1 / 2 ^ 256) (by positivity)).1
    exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) this) (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl) 2
  · exact h
theorem dealt_le (D : Delayed) (P : Direct) (L : Lights) (h : ρ ∈ allowed) {U : PieceSet (setting ρ W)} {i} (f : Bound.Fit U i) {y : Choice}
    (ok : y.Ok) (B : Player ρ W T form quorum) (v : Gains) (N : ℕ) (p : Pos v) (b : v.Bounds Dealt.Call.isOra B) (n : Sends Dealt.Call.isOra B N) :
    (dealtGame (signer ρ W T form quorum) .released U).chance B ≤ added ρ quorum v N
      (masked U y (weakEnd form quorum) ((down form U quorum).run B) (v.under (max · 2) (3 * (N + 2))) N) := by
  obtain ⟨t, c⟩ := few h f
  obtain ⟨pr, own⟩ := lit L form U quorum
  have b' := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ pr).1 (by cases quorum <;> exact ⟨Above.start (0, 0, fun _ => (W.identity.gen 0).1)⟩) B v _ (own B N n).1 b
  have n' := (own B N n).2
  have rel := masked_le layers h f ok false _ _ N (pos_under p _ _) b' n'
  cases quorum
  · exact (P ρ W T form U t c false B).trans rel
  have z : (joined form U true).chance B ≤ masked U y (weakEnd form true) ((late form U).run B) (v.under (max · 2) (3 * (N + 2))) N := by
    refine (D ρ W T form U t c B).trans ?_
    cases form
    · exact whole ρ h W U i y f ok _ _ N (pos_under p _ _) b' n'
    · exact rel
  obtain ⟨a, l⟩ := passed ρ W T form U t c B v N b n
  have near := Gates.hides ρ W T _ _ _ a l
  simp only [Gains.under, max_self, one_mul, add_zero] at near
  refine (boxed ρ W T form U t c B).trans ((chains.2.2.2 _ _ _ _ (Hop.chance_nonneg _ _) near).trans ?_)
  have hx := ((p 1 (N + 2)).1 (1 / 2 ^ 256) (by positivity)).1
  have s := parted ρ W T form U t c B v N b n
  rw [added, if_pos rfl]
  refine pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hx) (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl) 2
  exact add_le_add (s.trans (add_le_add z le_rfl)) le_rfl
theorem exact_le (D : Delayed) (P : Direct) (L : Lights) (h : ρ ∈ allowed) {U : PieceSet (setting ρ W)} {i} (f : Bound.Fit U i) {y : Choice}
    (ok : y.Ok) (strong : Bool) (A : Adversary ρ W T form quorum) {v : Gains} {N : ℕ} (p : Pos v) (b : v.Bounds Call.isOra A)
    (n : Sends Call.isOra A N) : forgeChance strong A ≤ exactBound U i y strong A v N := by
  have F := fit (T := T) (form := form) (quorum := quorum) h f
  refine (layers.key _ _ _ U i _ A v N F p b n).trans (layers.grows _ _ _ U i _ A v N _ _ p fun r _ => ?_)
  obtain ⟨reads, Inv, -, -, s, s'⟩ := layers.profiled _ _ U i _ r F
  obtain ⟨b', n'⟩ := pass tools ⟨(⟨fun _ => none, none, [], [], [], none, none, [], fun _ => (signer ρ W T form quorum).empty, []⟩,
    Data.box _ ⟨0, 0, 0, none, none, [], none, none⟩, fun _ => (W.identity.gen 0).1)⟩ reads s s' b n
  rw [one_mul] at n'
  have k := dealt_le D P L h f ok _ _ _ (pos_under p _ _) b' n'
  change (dealtGame _ (win strong) U).chance ((toDealt _ U i r).run A) ≤ _
  cases strong
  · exact k.trans (le_add_of_nonneg_right (by simp [win]))
  · exact (layers.two _ _ U _).trans (add_le_add k (by simp [win]))
theorem classical_of (D : Delayed) (P : Direct) (L : Lights) : ClassicalBound := fun _ h _ _ _ _ _ _ f _ ok strong A q _ c n =>
  exact_le D P L h f ok strong A (pos_counted q) ((tools.meets _ _ _ _ _).1 A q c) n
theorem quantum_of (D : Delayed) (P : Direct) (L : Lights) : QuantumBound := fun _ h _ _ _ _ _ _ f _ ok strong F q d c _ k n =>
  exact_le D P L h f ok strong _ (pos_quantum q d c) ((tools.meets _ _ _ _ _).2 F q d c k) n
theorem solvers_of (L : Lights) : Solvers := ⟨Bound.host, fun _ h _ _ form quorum U _ f =>
  ⟨fun r => ⟨rowsKey tools Hop.lasts Keygen.claims.2.2.2.2.1 Keygen.claims.2.2.2.2.2 (fit h f) r,
    asksKey tools Keygen.claims.2.2.2.2.1 Keygen.claims.2.2.2.2.2 (fit h f) r, msis tools Hop.lasts (fit h f) r⟩, lit L form U quorum⟩⟩
end Rime.Turns
