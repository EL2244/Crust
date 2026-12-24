import HelpedWhiteout.Proof.PassTools
import HelpedWhiteout.Proof.PlanGame
/-! # Counts of calls in the public part and in the front -/
noncomputable section
namespace HelpedWhiteout.Pass
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w : ℕ} {α : Type} {a k e n : ℕ}

/-! ## The public part -/
/-- A weight for oracle calls, one for tests of tags, and one for calls that reach the sessions. -/
def weight (a k e : ℕ) : Hook G → ℕ | .ask _ => a | .tag _ => 0 | .check .. => k | _ => e
def isSession : Hook G → Bool | .ask _ | .tag _ | .check .. => false | _ => true
section Steps
variable {c : Hook G → Bool}
theorem calls_within {s : Mem G} {p x f} (h : Ok s x → ∀ b, Law.Calls c (f b) n) : Law.Calls c (within s p x f) n := by
  unfold within; split_ifs with o
  exacts [calls_elim trivial (h o), trivial]
variable (h : ∀ y, (c y).toNat ≤ weight a k e y)
include h
theorem calls_allTrue (J u tag) : Law.Calls c (allTrue J u tag) (G.N * k) :=
  Law.calls_map.2 (calls_each fun _ => calls_ite (calls_call _ (h _)) trivial)
theorem calls_step (tr) (s : Mem G) (x : Move G) (hx : ¬ x.isAsk) : Law.Calls c (step tr s x) (a + G.N * k + (G.most + 1) * e) := by
  have tags {J : Finset (Party G)} {u : Party G → Word G} : Law.Calls c (row J fun j => call (Hook.tag (u j)) : Code G _) 0 :=
    calls_row (k := 0) _ fun _ => calls_call _ (h _)
  have l : e ≤ (G.most + 1) * e := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  cases x with
  | ask x => exact (hx rfl).elim
  | peek => trivial
  | start => trivial
  | restore => trivial
  | hello => exact fun _ _ => calls_within fun _ _ => trivial
  | deal p r keep =>
    refine calls_le (n := a) (m := (G.most + 1) * e) (calls_call _ (h _)) (fun d => calls_within fun ok b => calls_ite ?_ trivial) (by omega)
    obtain ⟨_, -, sh, -⟩ := ok
    refine calls_le (calls_each (n := e) fun _ => ?_) (fun _ => calls_add (m := 0) tags fun _ => trivial)
      (Nat.mul_le_mul_right _ (sh.2.2.2.1.2.trans (Nat.le_succ _)))
    exact calls_ite (Law.calls_map.2 (calls_call _ (h _))) (Law.calls_map.2 (calls_call _ (h _)))
  | admit =>
    exact calls_within fun _ _ => calls_elim trivial fun _ =>
      calls_le (m := 0) (calls_allTrue h ..) (fun _ => calls_ite trivial trivial) (by omega)
  | reveal =>
    exact calls_le (n := a) (m := e) (calls_call _ (h _)) (fun _ => calls_within fun _ _ => calls_elim trivial fun _ =>
      calls_add (m := 0) (calls_call _ (h _)) fun _ => trivial) (by omega)
  | answer =>
    exact calls_within fun _ _ => calls_elim trivial fun _ => calls_elim trivial fun _ =>
      calls_le (n := e) (m := 0) (calls_call _ (h _)) (fun _ => trivial) (by omega)
  | close => exact calls_within fun _ _ => calls_elim trivial fun _ => calls_le (m := 0) tags (fun _ => trivial) (by omega)
  | settle =>
    exact calls_within fun _ _ => calls_le (m := 0) (calls_elim trivial fun _ => calls_allTrue h ..)
      (fun _ => calls_ite trivial trivial) (by omega)
variable (last : Input G → Output w → Mem G → Code G α)
theorem desk_first (i) : Law.Calls (onBelow c) ((desk last).first i) a := Law.calls_map.2 (calls_call _ (h _))
theorem desk_host (x s) (hx : ¬ x.isAsk) : Law.Calls (onBelow c) ((desk last).host x s) (a + G.N * k + (G.most + 1) * e) :=
  Law.calls_map.2 (calls_up (calls_step h _ _ x hx))
/-- The calls that a run of the public part makes. -/
theorem desk_calls {d q qS : ℕ} (hl : ∀ i f s, Law.Calls c (last i f s) d) {𝒜 : Adversary G w} (s : Sends Move.isAsk 𝒜 qS)
    (hq : a = 0 ∨ ∀ i, Law.Calls Move.isAsk (𝒜 i) q) (i) :
    Law.Calls c ((desk last).run 𝒜 i) (a + (a * q + (a + G.N * k + (G.most + 1) * e) * qS + d)) := by
  have host (o : Move G → Bool) (ho : a = 0 ∨ o = Move.isAsk) (x t) : Law.Calls (onBelow c) ((desk last).host x t)
      (a * (o x).toNat + (a + G.N * k + (G.most + 1) * e) * (!x.isAsk).toNat) := by
    by_cases hx : x.isAsk
    · obtain ⟨y, rfl⟩ : ∃ y, x = .ask y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
      refine Law.calls_map.2 (calls_up (Law.calls_map.2 (calls_call _ ((h _).trans ?_))))
      rcases ho with rfl | rfl <;> simp [weight, Move.isAsk]
    · exact Law.calls_mono (desk_host h last x t hx) (by simp [hx])
  rcases hq with rfl | hq
  · exact calls_run _ (desk_first h last) (host (fun _ => false) (.inl rfl)) (fun _ _ => calls_up (hl ..)) (fun _ => calls_unmarked _) s i
  · exact calls_run _ (desk_first h last) (host _ (.inr rfl)) (fun _ _ => calls_up (hl ..)) hq s i
end Steps
theorem weight_ask (y : Hook G) : (Plan.Hook.isAsk y).toNat ≤ weight 1 0 0 y := by cases y <;> exact le_rfl
theorem weight_check (y : Hook G) : (Plan.Hook.isCheck y).toNat ≤ weight 0 1 0 y := by cases y <;> exact le_rfl
theorem weight_session (y : Hook G) : (isSession y).toNat ≤ weight 0 0 1 y := by cases y <;> exact le_rfl
theorem desk_profile (last : Input G → Output w → Mem G → Code G α) : (desk last).Profile Move.isAsk Plan.Hook.isAsk id := by
  intro x s hx
  obtain ⟨y, rfl⟩ : ∃ y, x = .ask y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
  exact ⟨call (Sum.inl (Hook.ask y)), rfl, fun _ => weigh_below rfl le_rfl⟩

/-! ## The front -/
theorem outer_calls {c : Sessions.Call G → Bool} (h : ∀ y, (c y).toNat ≤ if y.isAsk then a else e) (key) (x : Hook G) (s) :
    Law.Calls (onBelow c) (outer key x s) (a * (Plan.Hook.isAsk x).toNat + e * (isSession x).toNat) := by
  have side (z : Side G) (n) : Law.Calls (onBelow c) (side z) n := calls_call _ (Nat.zero_le _)
  have ask (y : Sessions.Call G) (hy : y.isAsk) : Law.Calls (onBelow c) (session y) (a * 1 + e * 0) :=
    calls_call _ (by simpa [hy] using h y)
  have other (y : Sessions.Call G) (hy : y.isAsk = false) : Law.Calls (onBelow c) (session y) (a * 0 + e * 1) :=
    calls_call _ (by simpa [hy] using h y)
  rcases x with (y | r | ⟨x, sd⟩ | ⟨k, x⟩) | _ | _ | _ | _ | _ | _
  · exact Law.calls_map.2 (ask _ rfl)
  · exact Law.calls_map.2 (side ..)
  · exact Law.calls_map.2 (ask _ rfl)
  · exact Law.calls_map.2 (calls_ite (side ..) (side ..))
  · exact calls_add (m := 0) (other _ rfl) fun _ => calls_add (m := 0) (calls_handsOut (fun _ => side ..) ..) fun _ => trivial
  · exact Law.calls_map.2 (other _ rfl)
  · exact Law.calls_map.2 (other _ rfl)
  · refine calls_add (m := 0) (other _ rfl) fun o => ?_
    rcases o with _ | _ | ⟨ct, c, z⟩
    exacts [trivial, trivial, calls_ite (calls_add (m := 0) (calls_handsIn (fun _ => side ..) ..) fun _ => trivial) trivial]
  · exact Law.calls_map.2 (side ..)
  · exact Law.calls_map.2 (side ..)
theorem outer_profile (α : Type) : (outerLayer G α).Profile Plan.Hook.isAsk Sessions.Call.isAsk (max · 1) := by
  intro x s hx
  rcases x with (y | r | ⟨x, sd⟩ | ⟨k, x⟩) | _ | _ | _ | _ | _ | _
  · exact ⟨session (.h y), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
  · exact ⟨side (.order r), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
  · exact ⟨session (.com x sd), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
  · exact ⟨if Known x.ends ∧ k = s.1 x.ends then side (.cell x) else side (.keyed k x), Functor.map_map ..,
      fun _ => weigh_ite (weigh_side _ (le_max_right ..)) (weigh_side _ (le_max_right ..))⟩
  all_goals cases hx
end HelpedWhiteout.Pass
