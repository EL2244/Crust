import SpongeKem.RouteDef
import Oracle.VerifyA
/-! The inputs of H for late shifts, challenges, encrypted shares of the response and parts are plain. -/
namespace Threshold.Moulin.Ora.Rt.Calm
open E2E MM Fields Classical Skel Skel.Prog
variable {Q A α β : Type} {p : Q → Prop}

theorem asks_then {T : Prog Q A α} {f : α → Prog Q A β} (h : Asks p T) (hf : ∀ x, Asks p (f x)) : Asks p (T.bind f) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b => ih b (h b)
theorem plain_of {x : Bytes} (h : x.length = 52 ∨ x.length = 1088) : Plain x := ⟨fun j => by have := j.2.2.2; dsimp only at this; omega, by omega⟩
theorem six_length (x : List FP) : (six x).length = 5 * x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [six, List.flatMap_cons, List.length_append, ← six, ih, List.length_cons]; simp only [tab, List.length_map, List.length_range]; omega
theorem plain_six (a c : Nat) {x : List FP} (h : x.length = 10) : Plain (a :: six x ++ [c]) :=
  plain_of (.inl (by rw [List.length_append, List.length_cons, six_length, h]; rfl))
theorem plain_w1 (μ : Y) (w) : Plain (bytesOf μ ++ Sig.Encode.w1Encode w) :=
  plain_of (.inr (by
    rw [List.length_append, Sig.Encode.w1Encode_rows, Sig.Encode.length_flatMap_const _ _ 128 fun _ => Sig.Encode.length_simpleBitPack 4 _,
      List.length_range, E2E.PF.bytesOf_length]))
theorem plain_ask {x : Bytes} (h : Plain x) : Asks Plain (E2E.askH x) := ⟨h, fun _ => trivial⟩
theorem plain_all : ∀ {l : List Bytes}, (∀ x ∈ l, Plain x) → Asks Plain (E2E.askAll l)
  | [], _ => trivial
  | x :: _, h => asks_then (plain_ask (h x List.mem_cons_self)) fun _ =>
      asks_then (plain_all fun y m => h y (List.mem_cons_of_mem _ m)) fun _ => trivial
theorem plain_tab {n : Nat} {f : Nat → Bytes} (h : ∀ c, Plain (f c)) : Asks Plain (E2E.askAll (tab n f)) :=
  plain_all fun _ m => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 m; exact h c
attribute [local irreducible] E2E.askAll in
theorem plain_seed (E : Env) (A : Mat) (μ : Y) {ψ : List FP} (h : ψ.length = 10) : ∀ l, Asks Plain (pickSeed E A μ ψ l)
  | [] => trivial
  | x :: l => asks_then (plain_ask (plain_six _ _ h)) fun _ =>
      asks_then (plain_all fun _ m => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 m; exact plain_w1 ..) fun _ =>
      asks_then (plain_seed E A μ h l) fun _ => trivial
theorem ten {γ : Type} (f : Nat → γ) : (tab 10 f).length = 10 := by simp [tab]
theorem plain_picks (E A R cs wh μ G e I) : Asks Plain (picksOf E A R cs wh μ (valV G e (10, 0)).p I) :=
  asks_then (plain_seed _ _ _ (ten _) _) fun _ => trivial
attribute [local irreducible] E2E.askAll in
theorem plain_shut (o key I y) : Asks Plain (shut o key I y) := by
  cases y <;> exact asks_then (plain_tab fun _ => plain_six _ _ (ten _)) fun _ => trivial
end Threshold.Moulin.Ora.Rt.Calm
