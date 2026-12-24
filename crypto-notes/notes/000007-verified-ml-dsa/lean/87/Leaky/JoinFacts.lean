import Leaky.Mid
import Signer.Split
import Signer.JoinOne
/-! The events: no fault, a reply, and a bound on the queries. -/
namespace MlDsa.Signer.Leaky.J
open Skel Skel.Prog Classical Spec Join
open Cover (Rets rets_bind rets_map)
attribute [local irreducible] MlDsa.hash Fips.expandA Fips.sampleInBall

theorem shows_reveals (p : Pass) (w1 : Bytes) (fz fr : List Bool) : ∃ l : List (List Nat), shows p w1 fz fr = l.map .reveal := by
  unfold shows
  split
  · exact ⟨[_, _, _, _, _, _], rfl⟩
  · exact ⟨[_, _, _, _], rfl⟩
def Told (p : Pass × Events) : Prop := ∃ l : List (List Nat), p.2 = l.map .reveal
theorem pass_told (A s t μ ρ κ) : Rets Told (pass A s t μ ρ κ) :=
  rets_bind _ fun _ => rets_bind _ fun _ => rets_bind _ fun _ => shows_reveals ..
theorem upTo_rets {Q A α : Type} {p : α → Prop} (stops : α → Bool) {f : Nat → Prog Q A α} (h : ∀ κ, Rets p (f κ)) (n κ : Nat) :
    Rets (fun l => ∀ a ∈ l, p a) (upTo stops f n κ) := by
  induction n generalizing κ with
  | zero => exact fun _ h => nomatch h
  | succ n ih =>
    refine (h κ).bind fun a ha => ?_
    split
    · exact fun b hb => List.mem_singleton.1 hb ▸ ha
    · exact (ih _).map fun l hl b hb => (List.mem_cons.1 hb).elim (· ▸ ha) (hl b)
theorem events_told {l : List (Pass × Events)} (h : ∀ a ∈ l, Told a) :
    ∃ r : List (List Nat), events l = r.map .reveal ++ [.reply (l.getLast?.elim [] (·.1.sig)) []] := by
  have : ∃ r : List (List Nat), l.flatMap (·.2) = r.map .reveal := by
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons p l ih =>
      obtain ⟨a, ha⟩ := h p List.mem_cons_self
      obtain ⟨b, hb⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      exact ⟨a ++ b, by rw [List.flatMap_cons, ha, hb, List.map_append]⟩
  obtain ⟨r, e⟩ := this
  exact ⟨r, by unfold events; rw [e]⟩
theorem signMu_calm (sk μ rnd : Bytes) : Rets Calm (signMu sk μ rnd) := by
  refine rets_bind _ fun A => ?_
  split
  · exact calm_of (by simp [Ev.isFault]) (by simp)
  · refine rets_bind _ fun ρ => (upTo_rets _ (fun κ => pass_told _ _ _ _ _ κ) 1024 0).bind fun l hl => ?_
    obtain ⟨r, e⟩ := events_told hl
    show Calm (events l)
    rw [e]
    refine calm_of (fun v hv => ?_) (by simp)
    rcases List.mem_append.1 hv with k | k
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 k; rfl
    · rw [List.mem_singleton.1 k]; rfl
theorem sign_calm (x : Bool) (sk M rnd : Bytes) : Rets Calm (sign x sk M rnd) := by
  unfold sign
  split
  · split
    · exact signMu_calm ..
    · exact calm_of (by simp [Ev.isFault]) (by simp)
  · split
    · exact calm_of (by simp [Ev.isFault]) (by simp)
    · exact rets_bind _ fun μ => signMu_calm ..
theorem keygen_fine (ξ : Bytes) : Rets (fun l => Calm l ∧ True) (keygen ξ) :=
  (Join.keygen_fine ξ).map fun _ h => ⟨⟨h.1.1, nofun⟩, trivial⟩
theorem keygen_noCoin (ξ : Bytes) : NoCoin (keygen ξ) := (Join.keygen_noCoin ξ).bind fun _ => trivial
theorem keygen_budget (ξ : Bytes) : Budget (fun _ => 1) (keygen ξ) 1019 := Orc.budget_map (Join.keygen_budget ξ) _
theorem pass_budget (A s t μ ρ κ) : Budget (fun _ => 1) (pass A s t μ ρ κ) 77 := by
  have m : Budget (fun _ => 1) (mask ρ κ) 70 :=
    (budget_list (f := fun z => hash .shake256 z 640) (fun z => Orc.budget_hash _ z 640) 7 _).bind (m := 0) fun _ => trivial
  exact m.bind (m := 7) fun y => (Orc.budget_one _ (by decide)).bind (m := 6) fun ct =>
    (Orc.sampleInBall_budget _).bind (m := 0) fun _ => trivial
theorem signMu_budget (sk μ rnd : Bytes) : Budget (fun _ => 1) (signMu sk μ rnd) 79745 := by
  refine (Orc.expandA_budget _).bind (m := 78849) fun A => ?_
  split
  · trivial
  · exact (Orc.budget_one _ (Nat.le_refl _)).bind (m := 78848) fun ρ =>
      (upTo_budget _ (fun κ => pass_budget _ _ _ _ _ κ) 1024 0).bind (m := 0) fun _ => trivial
theorem sign_budget (x : Bool) (sk M rnd : Bytes) : Budget (fun _ => 1) (sign x sk M rnd) (2 ^ 17) := by
  unfold sign
  split
  · split
    · exact (signMu_budget ..).mono (by decide)
    · trivial
  · split
    · trivial
    · exact ((Orc.budget_one _ (Nat.le_refl _)).bind fun μ => signMu_budget sk μ rnd).mono (by decide)
theorem step_budget (w : World) (c : Cmd) : Budget (fun _ => 1) (step exec w c) (work c) := by
  cases c with
  | xof p => exact ⟨Nat.le_refl 1, fun _ => trivial⟩
  | make => exact fun ξ _ => Orc.budget_map ((keygen_budget _).mono (by simp only [work, Cmd.isXof, Cmd.isMake, Cmd.isSign]; omega)) _
  | sign g q x msg rnd =>
    simp only [step]
    split
    · exact Orc.budget_map ((sign_budget ..).mono (by simp only [work, Cmd.isXof, Cmd.isMake, Cmd.isSign]; omega)) _
    · trivial
  | expose g => trivial
  | again g =>
    simp only [step]
    split
    · exact Orc.budget_map ((keygen_budget _).mono (by simp only [work, Cmd.isXof, Cmd.isMake, Cmd.isSign]; omega)) _
    · trivial
theorem step1_budget (w : World) (c : Cmd) : Budget (fun _ => 1) (step1 w c) (work c) := by
  unfold step1
  split
  · split
    · exact step_budget ..
    · trivial
  · exact budget_fail _ _
  · exact budget_fail _ _
  · exact step_budget ..
/-- No command sets the flag; make adds at most a key, sign at most an entry of the log. -/
theorem step_rets (w : World) (c : Cmd) : Rets (fun r => r.2.fault = w.fault ∧ r.2.keys.length = w.keys.length + c.isMake ∧
    r.2.log.length ≤ w.log.length + c.isSign ∧ ∀ g ∈ w.exposed, g ∈ r.2.exposed) (step exec w c) := by
  cases c with
  | xof p => exact fun _ => ⟨rfl, rfl, Nat.le_refl _, fun _ a => a⟩
  | expose g => exact ⟨rfl, rfl, Nat.le_refl _, fun _ a => List.mem_cons_of_mem _ a⟩
  | again g =>
    simp only [step]
    split
    · exact (keygen_fine _).map fun l h => ⟨by simp only [h.1.1, Bool.or_false], rfl, Nat.le_succ _, fun _ a => a⟩
    · exact ⟨rfl, rfl, Nat.le_succ _, fun _ a => a⟩
  | make =>
    exact fun ξ _ => (keygen_fine _).map fun l h =>
      ⟨by simp only [h.1.1, Bool.or_false], List.length_append, Nat.le_refl _, fun _ a => a⟩
  | sign g q x msg rnd =>
    simp only [step]
    split
    · exact (sign_calm ..).map fun l h => ⟨by simp only [h.1, Bool.or_false], rfl, Nat.le_refl _, fun _ a => a⟩
    · exact ⟨rfl, rfl, Nat.le_succ _, fun _ a => a⟩
theorem step1_rets (w : World) (c : Cmd) : Rets (fun r => r.2.fault = w.fault ∧ r.2.log.length ≤ w.log.length + c.isSign) (step1 w c) := by
  unfold step1
  split
  · split
    · exact (step_rets ..).mono fun _ h => ⟨h.1, h.2.2.1⟩
    · exact ⟨rfl, Nat.le_refl _⟩
  · exact Cover.rets_fail _
  · exact Cover.rets_fail _
  · exact (step_rets ..).mono fun _ h => ⟨h.1, h.2.2.1⟩
end MlDsa.Signer.Leaky.J
