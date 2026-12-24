import NistP.GoSmall.Seam.Numbers
/-! # inRange, reduce, inverseGeneric -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

/-- The variable that holds the modulus. -/
def modulus (c : Params) (F : Forms) (m : ℕ) : String := (if m = c.p then "p" else "n") ++ F.name ++ "m"

theorem owned {α} {c : Params} {m} (o : m = c.p ∨ m = c.n) (g : String → List α) :
    (if m = c.p then g ("p" ++ F.name ++ "m") else if m = c.n then g ("n" ++ F.name ++ "m") else []) = g (modulus c F m) := by
  unfold modulus; split
  · rfl
  · rw [if_pos (o.resolve_left ‹_›)]

theorem cross_inRange {m a f} (o : m = C.toParams.p ∨ m = C.toParams.n) :
    Crosses h lanes (target arm b) ⟨"modulus.inRange", [.const m, .dat a], f, 1⟩ ⟨.inRange m, [.words (.dat a)], [], 1, []⟩ := by
  refine crosses_via (pkg_mem arm b) (text_prog arm .modulus) (pkg_serving ..) (fun _ => "modulus.inRange") (some (modulus C.toParams F m)) (p := ⟨[], false, none, "dat"⟩) (fun _ => [numberOf (.dat a)]) (some f) ?_
    (by laid_data) fun R Q sh known _ ι ν s _ _ _ => ⟨.of (n := f + 1) ?_ rfl, by sized_data, ?_⟩
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> kernel_rfl
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> rcases o with rfl | rfl <;> cases arm <;> kernel_rfl
  · rw [show key "modulus.inRange" (some (modulus C.toParams F m)) [] = "modulus.inRange@" ++ modulus C.toParams F m by rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> rcases o with rfl | rfl <;> kernel_rfl]
    exact via_value (fun _ _ => .rfl) (fun _ => rfl) (texts_act (arm := arm) h (.inRange m) (_, _, _) (by simp only [texts]; rw [owned o fun v => [(Text.modulus, fn ("modulus.inRange@" ++ v) [.i 9] false true, fun _ : List W => True)]]; exact .head _))

theorem cross_reduce {m a f} (o : m = C.toParams.p ∨ m = C.toParams.n) :
    Crosses h lanes (target arm b) ⟨"modulus.reduce", [.const m, .dat a], f, 1⟩ ⟨.reduce m, [.words (.dat a)], [], 9, []⟩ := by
  refine crosses_via (pkg_mem arm b) (text_prog arm .modulus) (pkg_serving ..) (fun _ => "modulus.reduce") (some (modulus C.toParams F m)) (p := ⟨[], false, none, "dat"⟩) (fun _ => [resultAt f, numberOf (.dat a)]) none ?_
    (by laid_data) fun R Q sh known _ ι ν s _ _ _ => ⟨.of (n := f + 1) ?_ rfl, by sized_data, ?_⟩
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> kernel_rfl
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> rcases o with rfl | rfl <;> cases arm <;> kernel_rfl
  · rw [show key "modulus.reduce" (some (modulus C.toParams F m)) [] = "modulus.reduce@" ++ modulus C.toParams F m by rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> rcases o with rfl | rfl <;> kernel_rfl]
    exact via_result (xs := [.dat a]) (lies := false) (fun _ _ => .rfl) (fun _ => rfl) (.inl rfl) fun X _ => .on (texts_act (arm := arm) h (.reduce m) (_, _, _)
      (by simp only [texts]; rw [owned o fun v => [(Text.modulus, fn ("modulus.reduce@" ++ v) [.o 9, .i 9], fun _ : List W => True)]]; exact .head _)) X

theorem cross_inverse {m a f} {i : ℤ} (o : m = C.toParams.p ∨ m = C.toParams.n) (hi : i = 0 ∨ i = 1) :
    Crosses h lanes (target arm b) ⟨"modulus.inverseGeneric", [.const m, .dat a, .int i], f, 1⟩
      ⟨.inverse m (if m = C.toParams.n then 2 ^ (64 * F.words - 1) else 1) false (i = 1), [.words (.dat a)], [], 9, []⟩ := by
  refine crosses_via (pkg_mem arm b) (text_prog arm .modulus) (pkg_serving ..) (fun _ => (if decide (i = 1) then "inversePublic_" else "inverse_") ++ modulus C.toParams F m) none (p := ⟨[], false, none, "dat"⟩) (fun _ => [resultAt f, numberOf (.dat a)]) none ?_
    (by laid_data) fun R Q sh known _ ι ν s _ _ _ => ⟨.of (n := f + 1) ?_ rfl, by sized_data, ?_⟩
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> kernel_rfl
  · rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> rcases o with rfl | rfl <;> rcases hi with rfl | rfl <;> cases arm <;> kernel_rfl
  · rw [show ∀ n, key n none [] = n from fun n => by simp [key]]
    exact via_result (xs := [.dat a]) (lies := true) (fun _ _ => .rfl) (fun _ => rfl) (.inl rfl) fun X _ => .on (texts_act (arm := arm) h _ (_, _, _)
      (by simp only [texts, if_true]; rw [owned o fun v => [(Text.modulus, fn ((if decide (i = 1) then "inversePublic_" else "inverse_") ++ v) [.o 9, .i 9] true, fun _ : List W => True)]]; exact .head _)) X

end NistP.GoSmall.Seam
