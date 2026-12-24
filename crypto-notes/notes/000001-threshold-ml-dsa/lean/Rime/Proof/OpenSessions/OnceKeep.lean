import Rime.Proof.OpenSessions.Base
import Rime.Proof.OpenSessions.OnceCalm
import Rime.Proof.OpenSessions.OnceRel
open Common Common.Hop
noncomputable section
namespace Rime.Sess.Once
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {α β γ δ : Type}
abbrev VL (ℓ : Line) (W : World ℓ.n) := Dealt.Ora.Ans (T := Sig ℓ W)
abbrev PL (ℓ : Line) (W : World ℓ.n) := Prog (Dealt.Ora (Sig ℓ W)) (VL ℓ W)
abbrev PR (ℓ : Line) (W : World ℓ.n) := Prog (Bytes ⊕ Own ℓ W) (Low ℓ W)
abbrev left (p : PL ℓ W α) (T : Tab (VL ℓ W)) := avg (lazyT Dealt.Ora.law p T)
abbrev right (p : PR ℓ W α) (T : Tab (Low ℓ W)) := avg (lazyT (laws fipsLaw Own.law) p T)
def Agree (T : Tab (VL ℓ W)) (T' : Tab (Low ℓ W)) : Prop := (∀ x, T (.s x) = T' (.inr (.h x))) ∧ ∀ y, T (.f y) = T' (.inl y)
def Same (T T₁ : Tab (VL ℓ W)) : Prop := ∀ i u, T₁ (.own i u) = T (.own i u)
def Keep (p : PL ℓ W α) (p' : PR ℓ W β) (S : α → β → Prop) : Prop := ∀ T T' F F', Agree T T' →
  (∀ a b T₁ T₁', S a b → Agree T₁ T₁' → Same T T₁ → F (a, T₁) ≤ F' (b, T₁')) → left p T F ≤ right p' T' F'
theorem Keep.pure {S : α → β → Prop} {a b} (h : S a b) : Keep (Pure.pure a : PL ℓ W α) (Pure.pure b) S := fun T T' F F' g k => by
  simp only [left, right, lazyT_pure, avg_pure]; exact k _ _ _ _ h g fun _ _ => rfl
theorem Keep.bind {p : PL ℓ W α} {p' : PR ℓ W β} {S S'} {f : α → PL ℓ W γ} {f' : β → PR ℓ W δ} (h : Keep p p' S)
    (h' : ∀ a b, S a b → Keep (f a) (f' b) S') : Keep (p >>= f) (p' >>= f') S' := fun T T' F F' g k => by
  simp only [left, right, lazyT_bind, avg_bind]
  exact h T T' _ _ g fun a b T₁ T₁' s g₁ e => h' a b s T₁ T₁' F F' g₁ fun _ _ _ _ s' g₂ e' =>
    k _ _ _ _ s' g₂ fun i u => (e' i u).trans (e i u)
theorem Keep.map {p : PL ℓ W α} {p' : PR ℓ W α} (f : α → β) (h : Keep p p' Eq) : Keep (f <$> p) (f <$> p') Eq :=
  h.bind fun _ _ e => .pure (congrArg f e)
theorem Keep.sample (q : PMF α) : Keep (Common.sample q : PL ℓ W α) (Common.sample q) Eq := fun T T' F F' g k => by
  simp only [left, right, Common.sample, lazyT_draw, avg_bind, lazyT_ret, avg_pure]
  exact avg_le_avg fun a _ => k _ _ _ _ rfl g fun _ _ => rfl
theorem put_same {Z : Type} {V : Z → Type} {i : DecidableEq Z} (T : Tab V) (z v) : @update _ _ i T z v z = v := update_self ..
theorem put_other {Z : Type} {V : Z → Type} {i : DecidableEq Z} {T : Tab V} {z z' v} (h : z' ≠ z) : @update _ _ i T z v z' = T z' :=
  update_of_ne h ..
theorem keep_s (x : Pt ℓ W) : Keep (call (R := VL ℓ W) (.s x)) (call (R := Low ℓ W) (.inr (.h x))) Eq := fun T T' F F' g k => by
  cases e : T (.s x) with
  | some v =>
    rw [left, right, call, call, lazyT_ask_some _ e, lazyT_ask_some _ ((g.1 x).symm.trans e), lazyT_ret, lazyT_ret, avg_pure, avg_pure]
    exact k _ _ _ _ rfl g fun _ _ => rfl
  | none =>
    rw [left, right, call, call, lazyT_ask_none _ e, lazyT_ask_none _ ((g.1 x).symm.trans e), avg_bind, avg_bind]
    refine avg_le_avg fun v _ => ?_
    rw [lazyT_ret, lazyT_ret, avg_pure, avg_pure]
    refine k _ _ _ _ rfl ⟨fun y => ?_, fun y => ?_⟩ fun i u => update_of_ne (by simp) ..
    · by_cases c : y = x
      · subst c; exact (put_same ..).trans (put_same (V := Low ℓ W) T' (.inr (.h y)) (some v)).symm
      · exact (put_other (by simpa using c)).trans ((g.1 y).trans (put_other (by simpa using c)).symm)
    · exact (put_other (by simp)).trans ((g.2 y).trans (put_other (by simp)).symm)
theorem keep_f (x : Bytes) : Keep (call (R := VL ℓ W) (.f x)) (call (R := Low ℓ W) (.inl x)) Eq := fun T T' F F' g k => by
  cases e : T (.f x) with
  | some v =>
    rw [left, right, call, call, lazyT_ask_some _ e, lazyT_ask_some _ ((g.2 x).symm.trans e), lazyT_ret, lazyT_ret, avg_pure, avg_pure]
    exact k _ _ _ _ rfl g fun _ _ => rfl
  | none =>
    rw [left, right, call, call, lazyT_ask_none _ e, lazyT_ask_none _ ((g.2 x).symm.trans e), avg_bind, avg_bind]
    refine avg_le_avg fun v _ => ?_
    rw [lazyT_ret, lazyT_ret, avg_pure, avg_pure]
    refine k _ _ _ _ rfl ⟨fun y => ?_, fun y => ?_⟩ fun i u => update_of_ne (by simp) ..
    · exact (put_other (by simp)).trans ((g.1 y).trans (put_other (by simp)).symm)
    · by_cases c : y = x
      · subst c; exact (put_same ..).trans (put_same (V := Low ℓ W) T' (.inl y) (some v)).symm
      · exact (put_other (by simpa using c)).trans ((g.2 y).trans (put_other (by simpa using c)).symm)
theorem keep_via (q : P α) : Keep (q.via (real (ℓ := ℓ) (W := W)).f) (q.via fips) Eq := by
  induction q with
  | ret a => exact .pure rfl
  | draw p k ih => exact (Keep.sample p).bind fun a _ e => e ▸ ih a
  | ask y k ih => exact (keep_f y).bind fun a _ e => e ▸ ih a
theorem keep_lift (q : Prog Empty Nothing α) : Keep (ℓ := ℓ) (W := W) (lift q) (lift q) Eq := by
  induction q with
  | ret a => exact .pure rfl
  | draw p k ih => exact (Keep.sample p).bind fun a _ e => e ▸ ih a
  | ask e => exact e.elim
theorem base_false {Q : Type} {R : Q → Type} (x : Pt ℓ W) : (base false x : Side R ℓ W _) = own (.h x) := by cases x <;> rfl
abbrev plain (ℓ : Line) (W : World ℓ.n) : Sim ℓ W (Low ℓ W) := drawn (fun x _ => base false x) fips
def fresh (ℓ : Line) (W : World ℓ.n) : Sim ℓ W (Low ℓ W) := { plain ℓ W with
  seeds := fun gid i => do
    let _ ← look (plain ℓ W) (.offer gid i (← up (sample (unif Seed))))
    up (sample (unif _)) }
theorem keep_h (x : Pt ℓ W) (K K') : Keep (real.h x K) ((fresh ℓ W).h x K') Eq := by
  change Keep _ (base false x) _; rw [base_false]; exact keep_s x
def KeepM {α : Type} (p : M ℓ W (VL ℓ W) α) (p' : M ℓ W (Low ℓ W) α) : Prop := ∀ K, Keep (p K) (p' K) Eq
theorem closed_keep : Closed real (fresh ℓ W) KeepM where
  pure _ _ := .pure rfl
  bind h h' K := (h K).bind fun a _ e => e ▸ h' a.1 a.2
  look x K := (keep_h x K K).map _
  ask x K := (keep_h x K K).map _
  mu _ _ _ := (keep_f _).bind fun _ _ e => e ▸ (keep_f _).bind fun _ _ e => e ▸ .pure rfl
  number _ _ := .pure rfl
  close st _ _ K := by cases st <;> exact (keep_h _ K K).map _
  «show» _ _ _ _ := .pure rfl
  renew _ _ _ _ _ := .pure rfl
  results g a k c pad U _ := by
    change Keep (_ <$> eager _ g a k c pad U) (_ <$> eager _ g a k c pad U) _
    rw [eager_via, eager_via fips]; exact (keep_via _).map _
  eager g a k c pad U _ := by
    change Keep (_ <$> eager _ g a k c pad U) (_ <$> eager _ g a k c pad U) _
    rw [eager_via, eager_via (fresh ℓ W).f]; exact (keep_via _).map _

def Grows {Q : Type} {R : Q → Type} {α : Type} (p _p' : M ℓ W R α) : Prop := ∀ K, Leaves (fun r => K.log ⊆ r.2.log) (p K)
theorem grows_up {Q : Type} {R : Q → Type} (p p' : Prog Q R α) : Grows (ℓ := ℓ) (W := W) (up p) (up p') :=
  fun _ => leaves_map _ fun _ => List.Subset.refl _
theorem grows_look {Q : Type} {R : Q → Type} (m : Sim ℓ W R) (x) : Grows (look m x) (look m x) := fun K =>
  leaves_map _ fun v => by cases mark x v <;> [exact List.Subset.refl _; exact List.subset_cons_self ..]
theorem closed_grows : Closed (real (ℓ := ℓ) (W := W)) real Grows where
  pure _ _ := List.Subset.refl _
  bind h h' K := leaves_bind (h K) fun r hr => leaves_mono (h' r.1 r.2) fun _ e => List.Subset.trans hr e
  look x := grows_look _ x
  ask _ _ := leaves_map _ fun _ => List.Subset.refl _
  mu _ _ _ := leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => List.subset_cons_self ..
  number _ _ := List.Subset.refl _
  close _ _ _ _ := leaves_map _ fun _ => List.subset_cons_self ..
  «show» _ _ _ _ := List.Subset.refl _
  renew _ _ _ _ _ := List.Subset.refl _
  results _ _ _ _ _ _ := grows_up _ _
  eager _ _ _ _ _ _ := grows_up _ _
theorem grows_seeds (gid) (i : Parties ℓ) : Grows (W := W) (real.seeds gid i) (real.seeds gid i) :=
  closed_grows.bind (grows_up _ _) fun _ => closed_grows.bind (grows_look _ _) fun _ => grows_up _ _
theorem grows_step (C' g a room x s) : Grows (W := W) (step real C' g a room x s) (step real C' g a room x s) :=
  closed_grows.step _ _ _ _ _ _ (grows_seeds _ _) (fun _ => grows_up _ _) (fun _ _ => grows_up _ _) fun _ _ => List.Subset.refl _
theorem Clear.of {K K' : Kept ℓ W} (h : K'.Clear) (e : K.log ⊆ K'.log) : K.Clear := fun a ha b hb => h a (e ha) b (e hb)

theorem avg_add (p : PMF α) (F : α → ℝ≥0∞) (c : ℝ≥0∞) : avg p (fun a => F a + c) = avg p F + c := by
  simp only [avg, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem avg_le_one (p : PMF α) {F : α → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 :=
  (avg_le_avg fun a _ => h a).trans (avg_const ..).le
theorem avg_zero (p : PMF α) {F : α → ℝ≥0∞} (h : ∀ a ∈ p.support, F a = 0) : avg p F = 0 :=
  le_antisymm ((avg_le_avg fun a ha => (h a ha).le).trans (avg_const ..).le) zero_le
def Trip (P : Kept ℓ W → Tab (VL ℓ W) → Prop) (p : M ℓ W (VL ℓ W) α) (p' : M ℓ W (Low ℓ W) α)
    (P' : α → Kept ℓ W → Tab (VL ℓ W) → Prop) (c : ℝ≥0∞) : Prop := ∀ K T T' F F', P K T → Agree T T' → (∀ r, F r ≤ 1) →
  (∀ r, ¬ r.1.2.Clear → F r = 0) → (∀ a K₁ T₁ T₁', Agree T₁ T₁' → P' a K₁ T₁ → F ((a, K₁), T₁) ≤ F' ((a, K₁), T₁')) →
  left (p K) T F ≤ right (p' K) T' F' + c
variable {P P₀ : Kept ℓ W → Tab (VL ℓ W) → Prop} {P' P₁ : α → Kept ℓ W → Tab (VL ℓ W) → Prop}
  {P'' : β → Kept ℓ W → Tab (VL ℓ W) → Prop} {p : M ℓ W (VL ℓ W) α} {p' : M ℓ W (Low ℓ W) α} {c c' : ℝ≥0∞}
theorem Trip.bind {f : α → M ℓ W (VL ℓ W) β} {f'} (h : Trip P p p' P' c) (h' : ∀ a, Trip (P' a) (f a) (f' a) P'' c')
    (g : ∀ a, Grows (f a) (f a)) : Trip P (p >>= f) (p' >>= f') P'' (c + c') := fun K T T' F F' k ag one zero le => by
  simp only [left, right, run_bind, lazyT_bind, avg_bind]
  refine (h K T T' _ (fun r => right (f' r.1.1 r.1.2) r.2 F' + c') k ag (fun r => avg_le_one _ one) (fun r n => avg_zero _
    fun y hy => zero y fun cl => n (Clear.of cl (leaves_of_path (g r.1.1 r.1.2) y hy)))
    fun a K₁ T₁ T₁' ag k => h' a K₁ T₁ T₁' F F' k ag one zero le).trans (le_of_eq ?_)
  rw [right, avg_add, add_assoc, add_comm c']; rfl
theorem Trip.mono (h : Trip P p p' P' c) (i : ∀ K T, P₀ K T → P K T) (i' : ∀ a K T, P' a K T → P₁ a K T) (l : c ≤ c') :
    Trip P₀ p p' P₁ c' := fun K T T' F F' k ag one zero le =>
  (h K T T' F F' (i K T k) ag one zero fun a K₁ T₁ T₁' ag k => le a K₁ T₁ T₁' ag (i' _ _ _ k)).trans (add_le_add le_rfl l)
theorem Trip.keep (h : KeepM p p') (i : ∀ K T, P K T → Leaves (fun r => ∀ T₁, Same T T₁ → P' r.1 r.2 T₁) (p K)) :
    Trip P p p' P' 0 := fun K T T' F F' k ag _ _ le => by
  rw [add_zero]
  refine le_trans (avg_le_avg (F' := fun r => if ∀ T₁, Same T T₁ → P' r.1.1 r.1.2 T₁ then F r else 0) fun r hr =>
    (if_pos (leaves_of_path (i K T k) r hr)).ge) (h K T T' _ F' ag fun a b T₁ T₁' e ag s => ?_)
  subst e; split
  · exact le _ _ _ _ ag (‹∀ T₁, Same T T₁ → _› T₁ s)
  · exact zero_le
theorem Trip.clash (g : Grows p p) (h : Trip (fun K T => P K T ∧ K.Clear) p p' P' c) : Trip P p p' P' c :=
  fun K T T' F F' k ag one zero le => by
  by_cases cl : K.Clear
  · exact h K T T' F F' ⟨k, cl⟩ ag one zero le
  · exact (avg_zero _ fun y hy => zero y fun c => cl (Clear.of c (leaves_of_path (g K) y hy))).le.trans zero_le
end Rime.Sess.Once
