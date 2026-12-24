import Refine.SeedEngineFirm.Proof.Desk.Moves
/-! # The desk: round_firm and round_with -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngineFirm.Desk (Move naming sole partAt repliesAt shownAt)
variable {P : Plan} {c : relay.Relay} {x : Desk}

theorem keeps_iff : Keeps P c x ↔ Holds P c x ∧ Sound P x :=
  ⟨fun K => ⟨⟨K.engine, K.desk⟩, K.logs, K.turn⟩, fun ⟨H, S⟩ => ⟨H.engine, H.desk, S.logs, S.turn⟩⟩
theorem moved_next (m : List Bytes) (r : ℕ) : (moved P x m r).2.next = x.next := by
  have o : (opened x).next = x.next := congrArg (·.next) opened_same.2
  have listed (y : Desk) (t a b rings f) : (Desk.listed P y t a b rings f).2.next = y.next := by
    obtain ⟨_, e⟩ := listed_same (P := P) (m := t) y a b rings f
    rw [e]
  unfold moved
  split
  · refine naming_snd (·.next = x.next) o ?_
    split
    exacts [o, (listed ..).trans o]
  split
  · obtain ⟨_, q⟩ | ⟨-, -, q⟩ := round_cases (P := P) (x := opened x) (m := m) (r := r) <;> rw [q]
    · exact o
    obtain ⟨_, q⟩ | ⟨_, _, q, -⟩ := ending_cases (P := P) (x := opened x) (m := m) (r := r) <;> rw [q] <;> exact o
  · rw [unlock_same, o]

variable (W : Words64) (B : Below) (h : FirmOk P)
include W B h
theorem round_firm_spec (H : Holds P c x) (S : Sound P x) (m : Messages) :
    relay.firm.Relay.round_firm c m ⦃ o c' => Does P (coordinateFirm P x (Rust.owned m.val)) o c' ⦄ := by
  have M := umax W
  have few := h.kind.2.2.2.2.2
  have lt := H.targets
  have order (d : ∀ r ∈ x.next, (Rust.owned m.val).length ≠ (ranks P).length ∨ rounds P + (if P.run then 0 else 1) < r) :
      (ok (.Err .Order, c) : Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) firm.Fault × relay.Relay))
        ⦃ o c' => Does P (coordinateFirm P x (Rust.owned m.val)) o c' ⦄ := by
    rw [step_order d]; exact (spec_ok _).2 ⟨trivial, H⟩
  unfold relay.firm.Relay.round_firm
  step with rounds_spec c.plan as ⟨n, hn⟩
  rw [H.engine.plan] at hn
  step as ⟨e, he⟩
  refine spec_bind (B.reads c.plan).1 fun b hb => ?_
  rw [H.engine.plan, h.kind.1] at hb
  rw [if_pos hb]
  refine spec_ite (fun d => order fun _ _ => .inl (by simpa [nums, lt, ranks] using d)) fun d1 => ?_
  have hm : m.val.length = (allTargets P).length := by simpa [nums, lt] using d1
  have fl : (UScalar.cast_fromBool .Usize c.plan.run).val = if P.run then 1 else 0 := by rw [H.engine.plan]; cases P.run <;> simp
  rw [lift, bind_tc_ok]
  refine spec_bind (Usize.sub_spec (by rw [fl]; split <;> omega)) fun z ⟨hz, _⟩ => ?_
  have hz : z.val = rounds P + if P.run then 0 else 1 := by rw [hz, fl]; split <;> omega
  have nx := H.engine.next.1
  refine spec_ite (fun d => order fun r hr => .inr ?_) fun d2 => ?_
  · rw [Option.mem_def.1 hr] at nx
    simp only [nums, Option.getD_some] at d nx
    omega
  simp only [nums] at d2
  have z1 : z.val ≤ rounds P + 1 := by rw [hz]; split <;> omega
  obtain ⟨r, er⟩ : ∃ r, x.next = some r := by
    cases e : x.next with
    | none => rw [e] at nx; simp at nx; omega
    | some r => exact ⟨r, rfl⟩
  have nr : c.next.val = r := by simpa [er] using nx
  have turn : ¬ ((Rust.owned m.val).length ≠ (ranks P).length ∨ rounds P + (if P.run then 0 else 1) < r) := by simp [hm, ranks]; omega
  obtain ⟨o1, o2⟩ := S.starts er (by omega)
  obtain ⟨o3, o4⟩ := opened_same (x := x)
  obtain ⟨-, t2, t3⟩ := S.turn r er (by omega)
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  refine spec_bind (Pₘ := fun y => Holds P { c with desk := { c.desk with views := y.1, log := y.2, passed := none } } (opened x)) ?_ ?_
  · have emp : c.desk.views.val.isEmpty ↔ x.views = [] := by simp [← H.desk.1]
    unfold opened
    refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 (by
      rw [if_neg (mt emp.2 d)]; exact ⟨H.on _, H.desk.1, H.desk.2.1, H.desk.2.2.1, rfl, H.desk.2.2.2.2⟩)
    have e0 : c.desk.views.val = [] := by simpa using d
    have l0 : c.desk.log.val.length = 0 := by rw [← List.length_map, H.desk.2.1, S.logs.1, emp.1 d]; rfl
    step as ⟨v, hv⟩
    step as ⟨l, hl⟩
    rw [if_pos (emp.1 d)]
    exact ⟨H.on _, by simp [hv, e0, H.engine.g], by simp [hl, ← H.desk.2.1], H.desk.2.2.1, rfl, H.desk.2.2.2.2⟩
  rintro ⟨v, l⟩ H1
  refine spec_bind (Pₘ := fun y => (y.2.1 = true ↔ r = 0) ∧ Does P (moved P x (Rust.owned m.val) r) y.2.2 y.1) ?_ ?_
  · unfold moved
    refine spec_ite (fun d => ?_) fun d => ?_
    · have r0 : r = 0 := by rw [← nr, d]; rfl
      rw [if_pos r0]
      exact spec_bind (join_spec W B H1 m hm (by rw [o2, r0]; rfl) (by simpa [o3, ranks] using S.logs.2.2))
        fun ⟨o, c'⟩ q => (spec_ok _).2 ⟨by simp [r0], q⟩
    have r0 : r ≠ 0 := fun z => d (UScalar.eq_of_val_eq (by rw [nr, z]; rfl))
    rw [if_neg r0]
    refine spec_bind (Pₘ := fun y => Does P (if r ≤ rounds P then (opened x).round P (Rust.owned m.val) r else (opened x).unlock P (Rust.owned m.val)) y.2 y.1)
      (spec_ite (fun d => ?_) fun d => ?_) fun ⟨c', o⟩ q => (spec_ok _).2 ⟨by simp [r0], q⟩ <;> simp only [nums] at d
    · rw [if_pos (by omega)]
      exact spec_bind (places_spec W B h H1 m hm (by omega) (by omega) nr (by omega) (by omega) fun z =>
        by simpa [o3, ranks] using S.logs.2.2.resolve_left (t2 z)) fun ⟨o, c'⟩ q => (spec_ok _).2 q
    · have run : P.run = false := by cases e : P.run; rfl; simp [e] at hz; omega
      rw [if_neg (by omega)]
      refine spec_bind (locks_spec W B h H1 m hm run (by omega) fun p hp => ?_) fun ⟨o, c'⟩ q => (spec_ok _).2 q
      have := (lock_facts h hp).1
      exact o4 ▸ t3 (by omega) p hp
  rintro ⟨c', joins, o⟩ ⟨j, a, H2⟩
  dsimp only at j a H2
  have n2 : c'.next.val = r := by simpa [moved_next, er] using H2.engine.next.1
  have emp : c.desk.commits.val.isEmpty ↔ x.commits = [] := by simp [← H.desk.2.2.1]
  rw [step_eq' er turn]
  refine spec_bind (Pₘ := fun b => (b = true ↔ r = 0 ∧ x.commits = [])) (spec_ite (fun d => (spec_ok _).2 (by simp [emp, j.1 d]))
    fun d => (spec_ok _).2 (by simp [mt j.2 d])) fun b hb => ?_
  have fl : (UScalar.cast_fromBool .Usize (¬ b)).val = if r = 0 ∧ x.commits = [] then 0 else 1 := by
    cases b
    · rw [if_neg (by simpa using hb)]; simp
    · rw [if_pos (hb.1 rfl)]; simp
  rw [lift, bind_tc_ok]
  refine spec_bind (Usize.add_spec (by rw [fl]; split <;> omega)) fun k hk => ?_
  have fin (n : Usize) (y : Option ℕ) (e : n.val = y.getD Usize.max) (le : ∀ k ∈ y, k ≤ rounds P + 2) :
      Does P ((moved P x (Rust.owned m.val) r).1, { (moved P x (Rust.owned m.val) r).2 with next := y }) o { c' with next := n } :=
    ⟨a, ⟨H2.engine.plan, H2.engine.targets, H2.engine.g, ⟨e, le⟩, H2.engine.publics, H2.engine.tags⟩, H2.desk⟩
  cases o with
  | Err f =>
    have : (moved P x (Rust.owned m.val) r).1.toBool = false := by
      generalize (moved P x (Rust.owned m.val) r).1 = u at a
      cases u; rfl; cases f <;> exact a.elim
    simp only [core.result.Result.is_err, core.result.Result.is_ok, bind_tc_ok, Bool.not_false, if_true, this, Bool.false_eq_true, false_and, if_false]
    exact (spec_ok _).2 (fin _ _ (by simp) (by simp))
  | Ok f =>
    have : (moved P x (Rust.owned m.val) r).1.toBool = true := by
      generalize (moved P x (Rust.owned m.val) r).1 = u at a
      cases u; exact a.elim; rfl
    simp only [core.result.Result.is_err, core.result.Result.is_ok, bind_tc_ok, Bool.not_true, this, Bool.false_eq_true, true_and, if_false]
    refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ (fun _ _ => rfl) _ _) fun b3 h3 => ?_
    rw [H2.desk.2.2.2.1] at h3
    refine spec_ite (fun d => (spec_ok _).2 ?_) fun d => (spec_ok _).2 ?_
    · rw [if_neg (by simpa [h3] using d)]
      exact fin _ _ (by simp) (by simp)
    · rw [if_pos (by simpa [h3] using d)]
      refine fin _ _ ?_ fun u hu => ?_
      · rw [hk, n2, fl, Option.getD_some]; split <;> omega
      · rw [← Option.some.inj hu]; split <;> omega
omit W h in
theorem relays : RelaysFirm := by
  intro W P c x m h K y
  obtain ⟨H, S⟩ := keeps_iff.1 K
  have all {c x} (H : Holds P c x) (S : Sound P x) : relay.firm.Relay.round_firm c m
      ⦃ e c' => Answers e (coordinateFirm P x y).1 ∧ Keeps P c' (coordinateFirm P x y).2 ⦄ :=
    spec_mono (round_firm_spec W B h H S m) fun ⟨_, _⟩ ⟨a, b⟩ => ⟨a, keeps_iff.2 ⟨b, S.moves h _⟩⟩
  refine ⟨all H S, fun b => ?_, ?_⟩
  · unfold relay.firm.Relay.round_with coordinateWith
    refine spec_bind (Pₘ := fun z => (z = true ↔ b.val = [])) (by simp [core.slice.Slice.is_empty]) fun z hz => spec_ite (fun d => ?_) fun d => ?_
    · rw [if_pos (.inl (by rw [hz.1 d]; rfl))]
      exact (spec_ok _).2 ⟨trivial, K⟩
    refine spec_bind ((B.reads c.plan).2.2.2.2.2 c.next).2.1 fun n hn => ?_
    rw [H.engine.plan, H.engine.next.1] at hn
    refine spec_ite (fun e => ?_) fun e => ?_ <;> simp only [nums, hn] at e
    · rw [if_pos (.inr (by simpa using e))]
      exact (spec_ok _).2 ⟨trivial, K⟩
    rw [if_neg (show ¬ (bytes b.val = [] ∨ _) from not_or.2 ⟨fun q => d (hz.2 (bytes_injective q)), by rwa [bytes_length]⟩)]
    exact spec_bind (to_vec_spec b) fun v hv => all ⟨H.on _, H.desk.1, H.desk.2.1, H.desk.2.2.1, H.desk.2.2.2.1, congrArg bytes hv⟩ ⟨S.logs, S.turn⟩
  · have M := umax W
    have few := h.kind.2.2.2.2.2
    unfold relay.Relay.round
    step with rounds_spec c.plan as ⟨n, hn⟩
    rw [H.engine.plan] at hn
    step as ⟨e, he⟩
    refine spec_bind (B.reads c.plan).1 fun b hb => ?_
    rw [H.engine.plan, h.kind.1] at hb
    rw [if_pos hb]
    exact (spec_ok _).2 ⟨rfl, rfl⟩

end Refine.SeedEngineFirm.Proof.Desk
