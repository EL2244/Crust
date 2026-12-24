import Rime.BoundSessions.Proof.KeyGeneration.DrawKeyed
import Rime.Proof.KeyGeneration.DrawSigma
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Couple
export Rime.Keygen.Couple (Cp Cq DrawY KTab cp_next drawLaw tabled tabled_le val_call)
end Rime.BoundSessions.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Keygen.Couple
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {S S' : Type}
scoped instance (priority := high) sameCell : DecidableEq (Ora T ⊕ Cell G) := fun _ _ => propDecidable _
section
variable {lv lv' : ℕ} {h : Host T S} {h' : Host T S'} {A : S → S' → Prop} {s : Box' T}
attribute [local irreducible] Cp Cq
theorem deal_of_draw (l : lv ≤ 2) (l' : lv' ≤ 2) (b : ∀ z, Cq h h' A (fun _ => A) (base z) (base z))
    (d : ∀ m V x, Even h h' A (drawOf lv s m V x) (drawOf lv' s m V x)) (m x) : Even h h' A (dealOf lv s m x) (dealOf lv' s m x) :=
  fun D N n => by
    simp only [dealOf, show ¬ 3 ≤ lv by omega, show ¬ 3 ≤ lv' by omega, if_false]
    exact cp_got n fun V _ => cp_next (d m V .role D N n) fun r => cp_up (b (.h (.dealDraw r x)))
theorem atoms_of_draw (l : lv ≤ 2) (l' : lv' ≤ 2) (b : ∀ z, Cq h h' A (fun _ => A) (base z) (base z))
    (d : ∀ m V x, Even h h' A (drawOf lv s m V x) (drawOf lv' s m V x)) : Atoms C' ld lv lv' h h' A s := by
  have e := deal_of_draw l l' b d
  have a : ¬ 3 ≤ lv := by omega
  have a' : ¬ 3 ≤ lv' := by omega
  refine ⟨by omega, by omega, fun z _ => b z, fun m => e m _, fun D N n => ?_, fun i D N n => ?_, fun m D N n => ?_, fun V _ D N n => ?_⟩
  · simp only [coinOf, a, a', if_false]; exact cp_got n fun m _ => e m .coin D N n
  · simp only [rootOf, a, a', if_false]; exact cp_next (starOf_even i D N n) fun m => e m .root D N n
  · simp only [kemOf, a, a', if_false]; exact cp_got n fun V _ => cp_map' (d m V .kem D N n)
  · simp only [siOf, a, a', if_false]; exact cp_next (starOf_even ld D N n) fun m => e m (.opening V) D N n
theorem si_of_draw (l : lv ≤ 2) (l' : lv' ≤ 2) (b : ∀ z, Cq h h' A (fun _ => A) (base z) (base z))
    (d : ∀ m V x, Even h h' A (drawOf lv s m V x) (drawOf lv' s m V x)) (V) : Even h h' A (siOf ld lv s V) (siOf ld lv' s V) :=
  fun D N n => by
    simp only [siOf, show ¬ 3 ≤ lv by omega, show ¬ 3 ≤ lv' by omega, if_false]
    exact cp_next (starOf_even ld D N n) fun m => deal_of_draw l l' b d m (.opening V) D N n
end
theorem worth_same (c : Win) (lv : ℕ) {h : Host T S} {h' : Host T S'} {A : S → S' → Prop} {t t'} (a : A t t')
    (e : ∀ z, Cq h h' A (fun _ => A) (call z) (call z)) (B : Caller T) : worth₂ C' ld c lv h h t B ≤ worth₂ C' ld c lv h' h' t' B := by
  rw [← worth_eq, ← worth_eq]; exact cq_same e _ t t' _ _ a fun _ _ _ _ => le_rfl
def drawRoute : Route T (DrawY G)
  | .inl (.h (.draw n V x)) => id <$> toBox (.ask n (V, x))
  | .inr (.draw m V x) => if h : m < G.W.qRun then id <$> toBox (.eval ⟨m, h⟩ (V, x) trivial) else side _
  | z => side z
def look (e : Bool) (U : Tab (Below T)) (K : KTab G (DrawY G)) : Tab (Below T)
  | .inl (.h (.draw n V x)) => K (.base n (V, x))
  | .inr (.draw m V x) => if h : m < G.W.qRun ∧ ¬ e then K (.own ⟨m, h.1⟩ (V, x)) else U (.inr (.draw m V x))
  | .inr (.sigma m) => if h : m < G.W.qRun ∧ e then K (.name ⟨m, h.1⟩) else U (.inr (.sigma m))
  | z => U z
def OnSide (e : Bool) : Ora T ⊕ Cell G → Prop
  | .inl (.h (.draw ..)) => False | .inr (.draw m ..) => ¬ (m < G.W.qRun ∧ ¬ e) | .inr (.sigma m) => ¬ (m < G.W.qRun ∧ e) | _ => True
variable {e : Bool} {U : Tab (Below T)} {K : KTab G (DrawY G)}
theorem look_aside {z} (a : OnSide e z) : look e U K z = U z := by
  unfold look; split <;> first | rfl | exact a.elim | exact dif_neg a
theorem look_side {z v} (a : OnSide e z) : look e (update U z v) K = update (look e U K) z v := by
  funext y
  by_cases i : y = z
  · subst i; rw [look_aside a, update_self, update_self]
  · rw [update_of_ne i]; unfold look; split <;> first | rfl | exact update_of_ne i .. | (split <;> first | rfl | exact update_of_ne i ..)
theorem look_box {z} {k : Keyed.Cell Dig (Fin G.W.qRun) (Dig × DrawName G)} {v v'} (self : look e U (update K k v) z = v')
    (n : ∀ n V x, k = .base n (V, x) → z = .inl (.h (.draw n V x))) (o : ∀ m V x, k = .own m (V, x) → z = .inr (.draw m V x))
    (n' : ∀ m, k = .name m → z = .inr (.sigma m)) : look e U (update K k v) = update (look e U K) z v' := by
  funext y
  by_cases i : y = z
  · subst i; rw [self, update_self]
  · rw [update_of_ne i]; unfold look; split
    · exact update_of_ne (fun j => i (n _ _ _ j.symm).symm) ..
    · split
      · exact update_of_ne (fun j => i (o _ _ _ j.symm).symm) ..
      · rfl
    · split
      · exact update_of_ne (fun j => i (n' _ j.symm).symm) ..
      · rfl
    · rfl
theorem look_base {n V x v} : look e U (update K (.base n (V, x)) v) = update (look e U K) (.inl (.h (.draw n V x))) v :=
  look_box (by simp [look]) (fun _ _ _ j => by cases j; rfl) (fun _ _ _ j => by cases j) fun _ j => by cases j
theorem look_own {m V x v} : look false U (update K (.own m (V, x)) v) = update (look false U K) (.inr (.draw m V x)) v :=
  look_box (by simp [look]) (fun _ _ _ j => by cases j) (fun _ _ _ j => by cases j; rfl) fun _ j => by cases j
theorem look_name {m v} : look true U (update K (.name m) v) = update (look true U K) (.inr (.sigma m)) v :=
  look_box (by simp [look]) (fun _ _ _ j => by cases j) (fun _ _ _ j => by cases j) fun _ j => by cases j; rfl
theorem route_side {z : Ora T ⊕ Cell G} (a : OnSide false z) : drawRoute z = side z := by
  unfold drawRoute; split
  · exact a.elim
  · exact dif_neg (by simpa [OnSide] using a)
  · rfl
theorem not_aside {z : Ora T ⊕ Cell G} (a : ¬ OnSide e z) : (∃ n V x, z = .inl (.h (.draw n V x))) ∨
    (¬ e ∧ ∃ m : Fin G.W.qRun, ∃ V x, z = .inr (.draw m V x)) ∨ (e ∧ ∃ m : Fin G.W.qRun, z = .inr (.sigma m)) := by
  unfold OnSide at a; split at a
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr (.inl ⟨(not_not.1 a).2, ⟨_, (not_not.1 a).1⟩, _, _, rfl⟩)
  · exact .inr (.inr ⟨(not_not.1 a).2, ⟨_, (not_not.1 a).1⟩, rfl⟩)
  · simp at a
theorem route_eval (m : Fin G.W.qRun) (V x) : drawRoute (T := T) (.inr (.draw m V x)) = id <$> toBox (.eval m (V, x) trivial) := dif_pos m.2
theorem look_none : look (T := T) e (fun _ => none) (fun _ => none) = fun _ => none := by
  funext z; unfold look; split <;> first | rfl | (split <;> rfl)
theorem late_le (c : Win) (B : Caller T) :
    worth₂ C' ld c 2 (late (drawLaw G) drawRoute) (late (drawLaw G) drawRoute) (fun _ => none, [], fun _ => none) B ≤
    worth₂ C' ld c 2 (tabled (lawOf T)) (tabled (lawOf T)) (fun _ => none) B := by
  refine worth_same c 2 (A := fun t t' => t.2.1 = [] ∧ look false t.1 t.2.2 = t') ⟨rfl, look_none⟩ (fun z => ?_) B
  rintro ⟨U, s, K⟩ _ F F' ⟨rfl, rfl⟩ k
  rw [val_call (tabled _)]
  by_cases a : OnSide false z
  · rw [through_side _ (route_side a)]
    exact tabled_le id (PMF.map_id _) (by simp [look_aside a]) (fun v _ => k _ _ _ ⟨rfl, rfl⟩) fun _ v => k _ _ _ ⟨rfl, by exact look_side (U := U) (K := K) (v := some v) a⟩
  · rcases not_aside a with ⟨n, V, x, rfl⟩ | ⟨-, m, V, x, rfl⟩ | ⟨i, -⟩
    · rw [through_box (x := .ask n (V, x)) _ id rfl]
      refine (val_ask _ _ (Keyed.Cell.base n (V, x)) ..).le.trans (tabled_le (z := Keyed.Cell.base n (V, x)) (z' := Sum.inl (Ora.h (.draw n V x))) id (PMF.map_id _) (by simp [look]) (fun v _ => ?_) fun _ v => ?_) <;> rw [val_ret]
      exacts [k _ _ _ ⟨rfl, rfl⟩, k _ _ _ ⟨rfl, by exact look_base (U := U) (K := K) (v := some v)⟩]
    · rw [through_box (x := .eval m (V, x) trivial) _ id (route_eval m V x)]
      refine (val_ask _ _ (Keyed.Cell.own m (V, x)) ..).le.trans (tabled_le (z := Keyed.Cell.own m (V, x)) (z' := Sum.inr (Cell.draw m V x)) id (PMF.map_id _) (by simp [look]) (fun v _ => ?_) fun _ v => ?_) <;> rw [val_ret]
      exacts [k _ _ _ ⟨rfl, rfl⟩, k _ _ _ ⟨rfl, by exact look_own (U := U) (K := K) (v := some v)⟩]
    · cases i
end Rime.BoundSessions.Keygen.Couple
