import Rime.Estimates.Proof.ShownShape
import Rime.Estimates.Repair.Proof.ShownPlan
import Rime.Proof.Tools.All
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Shown
open Rime.Estimates.Shown
open Classical Finset Function Shared.Games Common Rime.Tool
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W))

export Rime.Estimates.Shown (calls_sum calls_reply count)
section Marks
variable {c : Rest.Dealt.Call (Low ρ W) ⊕ Dig → Bool} {a b : ℕ} (hf : ∀ y, Law.Calls c (below (.f y)) a)
  (hs : ∀ gid, Law.Calls c (side gid) a) (hb : ∀ x, ¬ isOra' x → Law.Calls c (below x) b)
export Rime.Estimates.Shown (calls_loads calls_request)
include hf hs hb in
theorem calls_host (x s) (hx : ¬ isOra x) : Law.Calls c (host C' x s) (a * 8 + (ρ.n + 1) * b) := by
  have l : b ≤ (ρ.n + 1) * b := Nat.le_mul_of_pos_left b (by omega)
  cases x with
  | s | f => exact absurd rfl hx
  | tries | deal => exact Law.calls_map.2 (Law.calls_mono (hb _ nofun) (by omega))
  | load => trivial
  | request => exact Law.calls_map.2 (Law.calls_mono (calls_request hf hb ..) (by omega))
  | name gid sid vs =>
    have k : count s.kept (parties (Gs ρ W)) * b ≤ ρ.n * b :=
      Nat.mul_le_mul_right b (List.countP_le_length.trans (List.length_finRange ..).le)
    rw [host]
    refine calls_ite (Law.calls_mono (calls_add (hs _) fun _ => calls_add (n := 0) (calls_sample _) fun _ =>
      calls_add (calls_loads hb ..) fun _ => calls_add (m := 0) (hb _ nofun) fun _ => trivial) ?_) trivial
    rw [Nat.add_mul]; omega
include hf hs hb in
theorem steps {w : ℕ} (e : a * 8 + (ρ.n + 1) * b = w) : (toShown C').Steps isOra c (fun _ => True) w :=
  ⟨fun _ => trivial, fun x s hx _ => spends_of (e ▸ calls_host C' hf hs hb x s hx) (leaves_true _), fun _ _ _ => trivial⟩
end Marks

theorem reads : (toShown C').Reads isOra isOra' (fun _ => ()) (fun _ => ans) (max · 1) := by
  refine ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩
  · cases x <;> first | rfl | cases hx
  · cases x with
    | s x => cases x <;> first | exact weigh_side _ (le_max_right _ _) | exact weigh_below rfl (le_max_left _ _)
    | f y => exact weigh_below rfl (le_max_left _ _)
    | _ => cases hx
theorem coded (j : ℕ) (hj : 1 ≤ j) : Coded isOra isOra' (fun _ : Unit => ans (ρ := ρ) (W := W)) j := by
  intro G _ code
  refine ⟨fun _ => code Dig, fun _ _ h => h, fun _ x hx => ?_⟩
  cases x with
  | f y => exact .inl ⟨.f y, id, rfl, rfl, fun _ => rfl⟩
  | s x =>
    cases x with
    | estimate gid =>
      refine .inr ⟨rfl, ?_⟩
      split_ifs
      · exact ⟨0, fun _ => congrArg Prog.ret (zero_add _).symm⟩
      · exact ⟨by omega, fun _ => trivial⟩
    | _ => first
      | exact .inl ⟨.s (.handle _), id, rfl, rfl, fun _ => rfl⟩ | exact .inl ⟨.s (.token ..), id, rfl, rfl, fun _ => rfl⟩
      | exact .inl ⟨.s (.nonce ..), id, rfl, rfl, fun _ => rfl⟩ | exact .inl ⟨.s (.coin ..), id, rfl, rfl, fun _ => rfl⟩
      | exact .inl ⟨.s (.mask ..), id, rfl, rfl, fun _ => rfl⟩ | exact .inl ⟨.s (.commit ..), id, rfl, rfl, fun _ => rfl⟩
      | exact .inl ⟨.s (.session ..), id, rfl, rfl, fun _ => rfl⟩ | exact .inl ⟨.s (.challenges ..), id, rfl, rfl, fun _ => rfl⟩
  | _ => cases hx
theorem shape : Shape := fun ρ W C' => by
  refine ⟨reads C', steps C' (a := 1) (b := 0) (fun _ => calls_one _) (fun _ => calls_one _)
      (fun x hx => calls_call _ (congrArg Bool.toNat (eq_false_of_ne_true hx)).le) (by omega),
    steps C' (a := 0) (b := 1) (fun _ => calls_call _ le_rfl) (fun _ => calls_call _ le_rfl) (fun _ _ => calls_one _) (by omega),
    coded, fun y hy => ?_⟩
  cases y with
  | f y => exact ⟨.f y, rfl, rfl⟩
  | s x =>
    cases x with
    | commit gid i sd => exact ⟨.s (.commit gid i sd), rfl, rfl⟩
    | _ => exact ⟨.s (.estimate 0), rfl, rfl⟩
  | _ => cases hy

export Rime.Estimates.Shown (left count_update)
theorem spends_host (x) (s : Above ρ W) (m : ℕ) (hx : ¬ isOra x) :
    Law.Spends (onBelow (!isOra' ·)) (host C' x s) (left s (m + 1)) fun y r => left y.2 m ≤ r := by
  have same : left s m ≤ left s (m + 1) := by unfold left; omega
  have one {α β : Type} {p : U ρ W α} {f : α → β × Above ρ W} (h : Law.Calls (onBelow (!isOra' ·)) p 1)
      (e : ∀ r, (f r).2.hints = s.hints ∧ (f r).2.kept = s.kept) :
      Law.Spends (onBelow (!isOra' ·)) (f <$> p) (left s (m + 1)) fun y r => left y.2 m ≤ r :=
    Law.spends_map.2 (Law.spends_of_calls h (by unfold left; omega) fun r k l => by
      unfold left at l ⊢; rw [(e r).1, (e r).2]; omega)
  cases x with
  | s | f => exact absurd rfl hx
  | tries | deal => exact one (calls_one _) fun r => by cases r <;> exact ⟨rfl, rfl⟩
  | request i l free x =>
    exact one (calls_request (a := 0) (b := 1) (fun _ => calls_call _ le_rfl) (fun _ _ => calls_one _) ..) fun _ => ⟨rfl, rfl⟩
  | load i E k =>
    have := count_update s.kept i (some (E, k)) (parties (Gs ρ W))
    have := List.nodup_iff_count_le_one.1 (List.nodup_finRange ρ.n) i
    show left _ m ≤ left s (m + 1)
    split
    · split_ifs
      · simp only [left, parties] at *; split_ifs <;> omega
      · exact same
    · exact same
  | name gid sid vs =>
    rw [host]
    split_ifs with h
    · refine Law.spends_bind.2 (Law.spends_of_calls (k := 0) (calls_call _ le_rfl) (Nat.zero_le _) fun _ n₁ l₁ => ?_)
      refine Law.spends_bind.2 (Law.spends_of_calls (k := 0) (calls_sample _) (Nat.zero_le _) fun _ n₂ l₂ => ?_)
      simp only [left, h.2.1, if_true] at l₁
      refine Law.spends_bind.2 (Law.spends_of_calls (calls_loads (b := 1) (fun _ _ => calls_one _) ..) (by omega) fun _ n₃ l₃ => ?_)
      refine Law.spends_bind.2 (Law.spends_of_calls (calls_one _) (by omega) fun _ n₄ l₄ => ?_)
      show m + 0 ≤ n₄
      omega
    · exact same
theorem budget (N : ℕ) : (toShown C').Budget isOra (onBelow (!isOra' ·)) left N N :=
  ⟨fun _ => show left _ N ≤ N by simp [left, count], spends_host C', fun _ _ _ => trivial⟩
theorem passed : Passed := fun ρ W C' B N h => by
  have P := tools.passes _ _ _ _ _ _ _ _ (toShown C') _ _ _ (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (reads C')).1
  refine ⟨fun v hv => P.1 ⟨⟨0, [], none, fun _ => none, none, fun _ => ⟨none, none⟩⟩⟩ B v _
    ((tools.owns _ _ _ _ _ _ _ _ _ _ _ B N h).1 _ 8 (steps C' (a := 1) (b := 0) (fun _ => calls_one _) (fun _ => calls_one _)
      (fun x hx => calls_call _ (congrArg Bool.toNat (eq_false_of_ne_true hx)).le) (by omega))) hv,
    P.2.1 B N ((tools.owns _ _ _ _ _ _ _ _ _ _ _ B N h).2.1 _ N (budget C' N))⟩
end Rime.Estimates.Repair.Shown
