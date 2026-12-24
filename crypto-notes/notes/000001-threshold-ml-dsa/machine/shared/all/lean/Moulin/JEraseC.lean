import Moulin.JEraseDef
import Lang.CostBudget
/-! The erased run keeps to the static cost. -/
namespace Threshold.Moulin
open Skel Lang
namespace CostM
abbrev G0 : Graded (StateT ES Orc) := gradedState ES
abbrev G1 : Graded (OptionT (StateT ES Orc)) := G0.opt
theorem tell (e : Ev Bytes) : G1.G 0 (tell e) fun _ => True := fun _ _ _ => trivial
theorem word : G1.G 0 word fun _ => True := fun _ _ _ => trivial
theorem value (s : St) (e : Expr) : G1.G 0 (valueM s e) fun v => v = (e.eval s).getD 0 :=
  G1.bind0 (tell _) fun _ _ => G1.pure rfl
theorem shown (s : St) (e : Expr) : G1.G 0 (shownM s e) fun v => v = (e.eval s).getD 0 :=
  G1.bind0 (value s e) fun _ h => G1.bind0 (tell _) fun _ _ => G1.pure h
theorem region {Γ : Sizes} {s : St} (hs : Sized Γ s) (x : Slice) :
    G1.G 0 (regionM s x) fun r => ∀ n, x.bound Γ = some n → min r.len (s.arr r.a).size ≤ n :=
  G1.bind0 (shown _ _) fun off _ => G1.bind0 (shown _ _) fun len hl => G1.pure fun n hn => by
    show min len (s.arr x.a).size ≤ n
    unfold Slice.bound at hn
    split at hn
    · rename_i k hk; rw [hk] at hl; cases hn; subst hl; exact Nat.min_le_left ..
    · exact Nat.le_trans (Nat.min_le_right ..) (hs _ _ hn)

theorem exec (c : Stmt) {Γ : Sizes} {s : St} (hs : Sized Γ s) {n : Nat} (hn : cost Γ c = some n) :
    G1.G n (execM (m := Orc) (fun q => .ask q .ret) c s) (Sized Γ) := by
  induction c generalizing Γ s n with
  | skip => cases hn; exact G1.pure hs
  | seq a b iha ihb =>
    simp only [cost, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ := hn
    exact G1.bind (iha hs hx) fun t ht => ihb ht hy
  | set x e => cases hn; exact G1.bind0 (value _ _) fun _ _ => G1.pure hs
  | put a i e =>
    cases hn
    exact G1.bind0 (shown _ _) fun _ _ => G1.bind0 (value _ _) fun _ _ => G1.pure (hs.change _ _ fun _ => by simp [wr])
  | ite c a b iha ihb =>
    simp only [cost, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ := hn
    refine G1.bind0 (shown _ _) fun v _ => ?_
    by_cases h : v = 0
    · simp only [h, if_true]; exact G1.mono (ihb hs hy) (Nat.le_max_right ..) fun _ h => h
    · simp only [h, if_false]; exact G1.mono (iha hs hx) (Nat.le_max_left ..) fun _ h => h
  | «for» i lo hi body ih =>
    simp only [cost, Option.bind_eq_some_iff] at hn
    obtain ⟨x, hx, hn⟩ := hn
    refine G1.bind0 (shown _ _) fun l hl => G1.bind0 (shown _ _) fun h hh =>
      G1.mono (G0.loop (I := Sized Γ) (fun k t ht => ih (s := t.set i k) ht hx) _ _ _ hs) ?_ fun _ h => h
    unfold times at hn
    split at hn
    · cases hn; exact Nat.le_refl _
    · split at hn
      · cases hn; subst hl; subst hh; exact Nat.le_refl _
      · cases hn; subst hh; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
      · cases hn
  | call h body res x args arrs ih =>
    refine G1.bind0 (G1.mapM0 (value s) _) fun vs _ => G1.bind0
      (G1.mapM (region hs) (fun l k => Under (l.map (·.bound Γ)) (k.map s.read)) .nil ?_ arrs) fun rs hrs =>
      G1.bind (b := 0) (ih (Sized.frame hrs h vs) (by rwa [cost] at hn)) fun t _ =>
      G1.bind0 (value _ _) fun _ _ => G1.pure ?_
    · intro l k a b hR hb
      rw [List.map_append, List.map_append]
      refine hR.append (.cons (fun n hn => Nat.le_trans ?_ (hb n hn)) .nil)
      simp only [St.read, slice, Array.size_extract]; omega
    · cases x <;> exact hs.back _ _ _ _
  | xof d dst parts =>
    simp only [cost, Option.map_eq_some_iff] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    exact G1.bind0 (G1.mapM0 (region hs) _) fun _ _ => G1.bind0 (region hs _) fun r hr =>
      G1.bind0 (tell _) fun _ _ => G1.mono (G1.bind (b := 0)
        (G0.lift (G0.xof (ask := fun q => StateT.lift (Prog.ask q .ret : Orc Chunk)) (fun _ _ => ⟨Nat.le_refl _, fun _ => trivial⟩) _ _ _))
        fun _ _ => G1.pure (hs.write _ _)) (by have := hr k hk; omega) fun _ h => h
  | reveal x e => cases hn; exact G1.bind0 (value _ _) fun _ _ => G1.bind0 word fun _ _ => G1.pure hs
  | reveals dst src =>
    cases hn
    exact G1.bind0 (region hs _) fun _ _ => G1.bind0 (region hs _) fun _ _ => G1.bind0 word fun _ _ => G1.pure (hs.write _ _)
  | commit a b c =>
    cases hn
    exact G1.bind0 (region hs _) fun _ _ => G1.bind0 (region hs _) fun _ _ => G1.bind0 (tell _) fun _ _ => G1.pure hs
  | reply a b =>
    cases hn
    exact G1.bind0 (region hs _) fun _ _ => G1.bind0 (region hs _) fun _ _ => G1.bind0 (tell _) fun _ _ => G1.pure hs
  | stop => cases hn; exact G0.fail
end CostM
end Threshold.Moulin
