import Lang.CostSound
import Lang.EraseTree
/-! The erased run keeps to the static cost as well. -/
namespace MlDsa.Lang

def gradedK : Graded K where
  G n x P := ∀ k j, (∀ v, P v → (k v).Asks j) → (x k).Asks (n + j)
  pure h k j hk := Sim.Asks.mono (hk _ h) (Nat.le_add_left ..)
  bind := fun {_ _ a b _ _ _ _} hx hf k j hk => by
    rw [Nat.add_assoc]; exact hx _ _ fun v hv => hf v hv k j hk
  mono h hn hP k j hk := Sim.Asks.mono (h k j fun v hv => hk v (hP v hv)) (Nat.add_le_add_right hn _)

namespace CostK
theorem leak (e : Leak) : gradedK.G 0 (K.leak e) fun _ => True := fun _ _ hk => Sim.Asks.mono (hk () trivial) (Nat.le_add_left ..)
theorem mark : gradedK.G 0 K.mark fun _ => True := fun _ _ hk x => by
  cases x <;> exact Sim.Asks.mono (hk _ trivial) (Nat.le_add_left ..)
theorem ask (q : XQ) : gradedK.G 1 (Sim.ask q : K Chunk) fun _ => True := fun _ j hk =>
  ⟨Nat.le_add_right .., fun y => Sim.Asks.mono (hk y trivial) (by omega)⟩
theorem value (s : St) (e : Expr) : gradedK.G 0 (value' s e) fun v => v = (e.eval s).getD 0 :=
  gradedK.bind0 (leak _) fun _ _ => gradedK.pure rfl
theorem shown (s : St) (e : Expr) : gradedK.G 0 (shown' s e) fun v => v = (e.eval s).getD 0 :=
  gradedK.bind0 (value s e) fun _ h => gradedK.bind0 (leak _) fun _ _ => gradedK.pure h
theorem region {Γ : Sizes} {s : St} (hs : Sized Γ s) (x : Slice) :
    gradedK.G 0 (region' s x) fun r => ∀ n, x.bound Γ = some n → min r.len (s.arr r.a).size ≤ n :=
  gradedK.bind0 (shown _ _) fun off _ => gradedK.bind0 (shown _ _) fun len hl => gradedK.pure fun n hn => by
    show min len (s.arr x.a).size ≤ n
    unfold Slice.bound at hn
    split at hn
    · rename_i k hk; rw [hk] at hl; cases hn; subst hl; exact Nat.min_le_left ..
    · exact Nat.le_trans (Nat.min_le_right ..) (hs _ _ hn)
theorem loop {c : Nat} {I : St → Prop} {f : Nat → St → K St} (h : ∀ k s, I s → gradedK.G c (f k s) I)
    (n k : Nat) (s : St) (hs : I s) : gradedK.G (n * c) (loop' f n k s) I := by
  induction n generalizing k s with
  | zero => exact gradedK.mono (gradedK.pure hs) (Nat.zero_le _) fun _ h => h
  | succ n ih =>
    exact gradedK.mono (gradedK.bind (h k s hs) fun t ht => ih (k + 1) t ht) (by simp [Nat.succ_mul, Nat.add_comm]) fun _ h => h

theorem exec (c : Stmt) {Γ : Sizes} {s : St} (hs : Sized Γ s) {n : Nat} (hn : cost Γ c = some n) :
    gradedK.G n (exec' c s) (Sized Γ) := by
  induction c generalizing Γ s n with
  | skip => cases hn; exact gradedK.pure hs
  | seq a b iha ihb =>
    simp only [cost, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ := hn
    exact gradedK.bind (iha hs hx) fun t ht => ihb ht hy
  | set x e => cases hn; exact gradedK.bind0 (value _ _) fun _ _ => gradedK.pure hs
  | put a i e =>
    cases hn
    exact gradedK.bind0 (shown _ _) fun _ _ => gradedK.bind0 (value _ _) fun _ _ =>
      gradedK.pure (hs.change _ _ fun _ => by simp [wr])
  | ite c a b iha ihb =>
    simp only [cost, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
    obtain ⟨x, hx, y, hy, rfl⟩ := hn
    refine gradedK.bind0 (shown _ _) fun v _ => ?_
    by_cases h : v = 0
    · simp only [h, if_true]; exact gradedK.mono (ihb hs hy) (Nat.le_max_right ..) fun _ h => h
    · simp only [h, if_false]; exact gradedK.mono (iha hs hx) (Nat.le_max_left ..) fun _ h => h
  | «for» i lo hi body ih =>
    simp only [cost, Option.bind_eq_some_iff] at hn
    obtain ⟨x, hx, hn⟩ := hn
    refine gradedK.bind0 (shown _ _) fun l hl => gradedK.bind0 (shown _ _) fun h hh =>
      gradedK.mono (loop (I := Sized Γ) (fun k t ht => ih (s := t.set i k) ht hx) _ _ _ hs) ?_ fun _ h => h
    unfold times at hn
    split at hn
    · cases hn; exact Nat.le_refl _
    · split at hn
      · cases hn; subst hl; subst hh; exact Nat.le_refl _
      · cases hn; subst hh; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
      · cases hn
  | call h body res x args arrs ih =>
    refine gradedK.bind0 (gradedK.mapM0 (value s) _) fun vs _ => gradedK.bind0
      (gradedK.mapM (region hs) (fun l k => Under (l.map (·.bound Γ)) (k.map s.read)) .nil ?_ arrs) fun rs hrs =>
      gradedK.bind (b := 0) (ih (Sized.frame hrs h vs) (by rwa [cost] at hn)) fun t _ =>
      gradedK.bind0 (value _ _) fun _ _ => gradedK.pure ?_
    · intro l k a b hR hb
      rw [List.map_append, List.map_append]
      refine hR.append (.cons (fun n hn => Nat.le_trans ?_ (hb n hn)) .nil)
      simp only [St.read, slice, Array.size_extract]; omega
    · cases x <;> exact hs.back _ _ _ _
  | xof d dst parts =>
    simp only [cost, Option.map_eq_some_iff] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    exact gradedK.bind0 (gradedK.mapM0 (region hs) _) fun _ _ => gradedK.bind0 (region hs _) fun r hr =>
      gradedK.bind0 (leak _) fun _ _ => gradedK.mono (gradedK.bind (b := 0) (gradedK.xof ask _ _ _) fun _ _ =>
        gradedK.pure (hs.write _ _)) (by have := hr k hk; omega) fun _ h => h
  | reveal x e => cases hn; exact gradedK.bind0 (value _ _) fun _ _ => gradedK.bind0 mark fun _ _ => gradedK.pure hs
  | reveals dst src =>
    cases hn
    exact gradedK.bind0 (region hs _) fun _ _ => gradedK.bind0 (region hs _) fun _ _ =>
      gradedK.bind0 mark fun _ _ => gradedK.pure (hs.write _ _)
  | reply a b =>
    cases hn
    exact gradedK.bind0 (region hs _) fun _ _ => gradedK.bind0 (region hs _) fun _ _ =>
      gradedK.bind0 mark fun _ _ => gradedK.pure hs
  | stop => cases hn; exact fun _ _ _ => trivial
end CostK

theorem erase_asks {p : Proc} {ins : List Bytes} (hl : ins.length = p.head.params.length) {n : Nat} (hn : p.cost = some n) :
    (erase p ins).Asks n :=
  CostK.exec _ (Sized.frame (under_none (by simpa using hl)) _ _) hn (fun _ => .done) 0 fun _ _ => trivial

theorem eraseEntry_asks {p : Proc} (hl : p.head.params.length = 4) {n : Nat} (hn : p.cost = some n)
    (inp msg : Bytes) (priv coins : Nat) : (eraseEntry p inp msg priv coins).Asks n :=
  erase_asks (p := p) (ins := [_, _, _, _]) hl.symm hn

end MlDsa.Lang
