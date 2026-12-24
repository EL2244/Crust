import MoulinUnaided.Statement.AdaptiveComposed
import MoulinUnaided.Proof.CheapToCore
/-! # The counts of the reduction, and the joined claim -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Prog.Calls Classical
section
variable {c : Core.Call → Bool} {a b : ℕ} (ha : ∀ z, (c (.oracle z)).toNat ≤ a) (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b)
theorem calls_once (n : Memo) (p : Place) {q : Cored (Option Val)} (h : q.Calls c b) : (n.once p q).Calls c b := by
  unfold Memo.once; cases n.got p.ctx; exacts [h.map, trivial]
include hb in
theorem calls_core (n : Memo) (B : Board) (bad : ℕ → Prop) (p : Place) : (n.core B bad p).Calls c (4 * b) := by
  have one (n : Memo) (r) : (n.one r).Calls c b := calls_once _ _ (core_msg hb _ rfl)
  have two (n : Memo) (r W p) : (n.two r W p).Calls c (b + b) := bind (one n r) fun _ => calls_once _ _ (core_msg hb _ rfl)
  have three (n : Memo) (r W p v) : (n.three r W p v).Calls c (b + b + b) :=
    bind (two n r W p) fun _ => calls_once _ _ (core_msg hb _ rfl)
  cases p <;> simp only [Memo.core]
  case seedCheck r => cases n.got (Place.seedCheck r).ctx; exacts [(core_msg hb _ rfl).map.mono (by omega), trivial]
  case lastCheck => exact (calls_once _ _ (core_msg hb _ rfl).map).mono (by omega)
  case check => exact (calls_once _ _ (core_msg hb _ rfl).map).mono (by omega)
  case one => exact (one ..).mono (by omega)
  case two => exact (two ..).mono (by omega)
  case three => exact (three ..).mono (by omega)
  case four => exact bind_le (three ..) (fun _ => calls_once _ _ (core_msg hb _ rfl)) (by omega)
  all_goals trivial
include ha hb in
theorem calls_answer (Q : Caps) (bad caller x z) : (answer Q shadow bad caller x z).Calls c (a + 4 * b) := by
  obtain ⟨B, n⟩ := z
  cases x <;> simp only [answer]
  case keying => exact Prog.Calls.ite (Prog.Calls.map (sample_bind fun _ => bind_le (core_msg hb _ rfl) (fun _ => pure _ 0) (by omega))) trivial
  case batch =>
    split
    · exact Prog.Calls.ite (Prog.Calls.map (bind_le (core_ora ha _) (fun _ => sample_bind fun _ =>
        Prog.Calls.bind (core_msg hb _ rfl) fun _ => pure _ 0) (by omega))) trivial
    · trivial
  case read => exact Prog.Calls.ite ((calls_core hb ..).map.map.mono (by omega)) trivial
  case test => exact Prog.Calls.ite ((calls_core hb ..).map.map.mono (by omega)) trivial
  all_goals trivial
end
attribute [local irreducible] Core.pickOn in
theorem calls_step (c : Core.Call ⊕ Ask → Bool) (a b : ℕ) (ha : ∀ z, (c (.inl (.oracle z))).toNat ≤ a) (hb : ∀ y, (c (.inr y)).toNat ≤ b)
    (run x) : (step viaCore run x).Calls c (35 * a + 2 * b) := by
  have res (y : Ask) : (Common.call (R := Two Core.Call.Reply Ask.Ans) (.inr y)).Calls c b := ⟨hb y, fun _ => trivial⟩
  have ora {α : Type} {q : Prog IdealSigner.Oracle IdealSigner.Oracle.Answer α} {k : ℕ} (h : q.Calls (fun _ => true) k) :
      (onOracles (Ask := Ask) (Ans := Ask.Ans) (q.via viaCore)).Calls c (a * k) := by
    rw [onOracles, via_via]
    refine Prog.Calls.via (k := a) (fun z => ?_) h
    exact (show (Common.call (R := Two Core.Call.Reply Ask.Ans) (.inl (.oracle z))).Calls c a from ⟨ha z, fun _ => trivial⟩).mono (by simp)
  rcases x with (⟨_, t⟩ | ⟨_, _, t⟩ | ⟨_, _, _, t⟩ | _ | t) | x
  · cases t <;> first | trivial | exact (res _).map.mono (by omega)
  · cases t <;> first | trivial | exact (res _).map.mono (by omega)
  · cases t with
    | attempt => exact bind_le (res _) (fun _ => Prog.Calls.ite (res _).map trivial) (by omega)
    | _ => trivial
  · trivial
  · cases t with
    | batch => exact bind_le (res _) (fun _ => Prog.Calls.ite (res _).map trivial) (by omega)
    | _ => trivial
  · cases x with
    | opened r => exact bind_le (ora (k := 2) ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩) (fun _ => (res _).map) (by omega)
    | W r W =>
      refine bind_le (res _) (fun y => ?_) (b := a * (35 * 1) + b) (by omega)
      cases y with
      | none => trivial
      | some y =>
        refine Prog.Calls.bind (ora (calls_pickOn (fun _ => Prog.Calls.call _) ..)) fun o => ?_
        cases o; exacts [trivial, (res _).map]
    | go p => exact bind_le (ora (k := 1) (by cases p <;> first | trivial | exact ⟨by simp, fun _ => trivial⟩)) (fun _ => (res _).map) (by omega)
    | _ => exact (res _).map.mono (by omega)
theorem calls_host {c : Core.Call → Bool} {a b : ℕ} (ha : ∀ z, (c (.oracle z)).toNat ≤ a)
    (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b) (Q : Caps) (x g) : (host Q x g).Calls c (42 * a + 12 * b) := by
  obtain ⟨w, B, n⟩ := g
  cases x <;> simp only [host]
  · exact (core_ora ha _).map.mono (by omega)
  · refine Prog.Calls.ite (Prog.Calls.map ((Prog.Calls.serve_two (o := Sum.elim Core.Call.isOracle fun _ => false) (k := a)
      (k' := a + 4 * b) (fun y s => ?_) (calls_step _ 1 0 (fun _ => le_rfl) (fun _ => le_rfl) _ _)
      (calls_step _ 0 1 (fun _ => le_rfl) (fun _ => le_rfl) _ _) _).mono (by omega))) trivial
    rcases y with y | y
    · refine (Prog.Calls.call y).map.mono ?_
      cases e : y.isOracle
      · simp only [Sum.elim_inl, e, Bool.false_eq_true, if_false]; exact (hb y e).trans (by omega)
      · simp only [Sum.elim_inl, e, if_true]; cases y <;> first | exact ha _ | cases e
    · exact calls_answer ha hb Q _ _ y s
  · trivial
  · exact Prog.Calls.ite ((calls_answer ha hb Q _ _ _ _).map.mono (by omega)) trivial
theorem cheap_holds : Cheap := fun Q =>
  ⟨fun x h => (by cases x <;> first | exact ⟨.oracle _, id, rfl, fun _ => rfl⟩ | cases h),
    fun x s => calls_host (a := 1) (b := 0) (fun _ => le_rfl) (fun y h => by simp [h]) Q x s,
    fun x s => calls_host (a := 0) (b := 1) (fun _ => le_rfl) (fun y _ => Bool.toNat_le _) Q x s⟩
theorem composes_of (on : Signing) : Composes := by
  intro ideal Q C A α n M range calls sends cap
  obtain ⟨f', e'⟩ := simulator_eq Q
  let first : (Unit × (ℕ → Option Unit)) × Log (scheme Q) × Board × Memo :=
    (((), fun i => if i ∈ C then some () else .none), ⟨(), C.toList.map .corrupt⟩, .empty, ⟨0, 0, 0, fun _ => .none⟩)
  have L := lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ first (fun r : Forgery τ' × _ => (r.1.msg, r.1.sig)) (cheap_holds Q)
  have e : toCore Q C A = (layerOf first (host Q) fun r : Forgery τ' × _ => (r.1.msg, r.1.sig)).run A :=
    funext fun _ => (L.1 A).symm
  obtain ⟨h₁, h₂⟩ := L.2.1 A n M calls sends
  obtain ⟨h₃, h₄⟩ := (lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ f' _ (Core.cheap Q)).2.1 _ _ _ h₁ h₂
  rw [← e, ← e'] at h₃ h₄
  obtain ⟨f, l, m⟩ := ideal Q.signer α _ (n + 462 * M) (96 * M) range (fun i => law_mono (h₃ i) (by omega))
    (fun i => law_mono (h₄ i) (by omega)) (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (96 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := on Q C A
  unfold Caps.extra reduction
  simp only [Caps.signer] at f l m o ⊢
  exact ⟨by linarith, by linarith⟩
theorem small_holds : Small := fun Q n M h1 hr hb ha hn => by
  have x : hashed n M ≤ 2 ^ 193 := by
    have : ((n + 462 * M + 64 * (96 * M + 2) : ℕ) : ℝ) ≤ (2 ^ 193 : ℕ) := Nat.cast_le.2 (by omega)
    unfold hashed; push_cast at this; linarith
  have x0 : 1 ≤ hashed n M := by unfold hashed; have := n.cast_nonneg (α := ℝ); have := M.cast_nonneg (α := ℝ); linarith
  have y : hashed n M * (hashed n M - 1) ≤ 2 ^ 193 * 2 ^ 193 := mul_le_mul x (by linarith) (by linarith) (by positivity)
  have c : Q.checks ≤ (128 * (2 + 2 * 2 ^ 22 + 2 ^ 55) + 2 ^ 22 + 2 ^ 55 + 2 ^ 60 : ℕ) / 16476570255361 ^ 3 := by
    rw [Caps.checks, show ((Moulin.P : ℕ) : ℝ) = 16476570255361 by norm_num]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : Q.names * (2 + 2 * Q.resharings + Q.batches) ≤ 128 * (2 + 2 * 2 ^ 22 + 2 ^ 55) := Nat.mul_le_mul h1 (by omega)
    exact_mod_cast (by omega)
  have z : hashed n M * (hashed n M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 193 * 2 ^ 193 / 2 / 2 ^ 512 := by gcongr
  have w : (2 : ℝ) ^ 193 * 2 ^ 193 / 2 / 2 ^ 512 = 1 / 2 ^ 127 := by
    rw [show (2 : ℝ) ^ 512 = 2 ^ 193 * 2 ^ 193 * 2 ^ 126 by rw [← pow_add, ← pow_add]]; norm_num
  exact (add_le_add (z.trans_eq w) c).trans (by norm_num)
end MoulinUnaided.Adaptive
