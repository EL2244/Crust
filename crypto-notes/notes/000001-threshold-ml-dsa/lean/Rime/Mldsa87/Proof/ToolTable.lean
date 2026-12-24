import Common.Hops.Proof.Table
import Rime.Mldsa87.Proof.ToolSpec
open Common.Hop.Moment
noncomputable section
namespace Rime.Kit
open Classical Function Common
variable {O X F β : Type} {VO : O → Type} {νO : (z : O) → PMF (VO z)}

section Halves
variable {Y Y' : X → Type} {μ : (x : X) → PMF (Y x)} {μ' : (x : X) → Y x → PMF (Y' x)}
def split (T : Tab (Two VO fun x => Y x × Y' x)) : Tab (Two VO (Two Y fun c : (x : X) × Y x => Y' c.1))
  | .inl z => T (.inl z)
  | .inr (.inl x) => (T (.inr x)).map fun y : Y x × Y' x => y.1
  | .inr (.inr c) => (T (.inr c.1)).bind fun y : Y c.1 × Y' c.1 => if y.1 = c.2 then some y.2 else none
theorem lazy_halvedBy (p : Prog (O ⊕ X) (Two VO fun x => Y x × Y' x) β) (T : Tab (Two VO fun x => Y x × Y' x)) :
    lazy (laws νO (laws μ fun c : (x : X) × Y x => μ' c.1 c.2)) (p.via halvedBy) (split T) =
      lazy (laws νO fun x => (μ x).bind fun y => (μ' x y).map (y, ·)) p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
  | ask y k ih =>
    let W := Two VO (Two Y fun c : (x : X) × Y x => Y' c.1)
    rcases y with z | x
    · cases h : T (.inl z) with
      | some v => exact (lazy_ask_some (V := W) (z := .inl z) (T := split T) _ h).trans ((ih v T).trans (lazy_ask_some k h).symm)
      | none =>
        refine (lazy_ask_none (V := W) (z := .inl z) (T := split T) _ h).trans (Eq.trans ?_ (lazy_ask_none k h).symm)
        refine congrArg _ (funext fun v => Eq.trans (congrArg _ (funext fun y => ?_)) (ih v _))
        rcases y with y | y | y
        · by_cases c : y = z
          · subst c; simp only [split, upd_self]
          · rw [upd_ne (by simpa using c), split, split, upd_ne (by simpa using c)]
        all_goals rw [upd_ne (by simp), split, split, upd_ne (by simp)]
    · have l : split T (.inr (.inl x)) = (T (.inr x)).map fun y : Y x × Y' x => y.1 := rfl
      have r (u : Y x) : split T (.inr (.inr ⟨x, u⟩)) =
        (T (.inr x)).bind fun y : Y x × Y' x => if y.1 = u then some y.2 else none := rfl
      cases h : T (.inr x) with
      | some v =>
        have r' := r v.1
        rw [h] at l r'
        exact (lazy_ask_some (V := W) (z := .inr (.inl x)) _ l).trans ((lazy_ask_some (V := W) (z := .inr (.inr ⟨x, v.1⟩)) _
          (r'.trans (if_pos rfl))).trans ((ih v T).trans (lazy_ask_some k h).symm))
      | none =>
        simp only [h] at l r
        refine (lazy_ask_none (V := W) (z := .inr (.inl x)) _ l).trans (Eq.trans ?_ (lazy_ask_none k h).symm)
        refine Eq.trans ?_ (PMF.bind_bind (μ x) _ _).symm
        refine congrArg _ (funext fun y => (lazy_ask_none (V := W) (z := .inr (.inr ⟨x, y⟩)) _
          ((upd_ne (by simp)).trans (r y))).trans (Eq.trans ?_ (PMF.bind_map (μ' x y) _ _).symm))
        refine congrArg _ (funext fun y' => Eq.trans (congrArg _ (funext fun c => ?_)) (ih (y, y') _))
        rcases c with c | c | ⟨c, u⟩
        · rw [upd_ne (by simp), upd_ne (by simp), split, split, upd_ne (by simp)]
        · by_cases d : c = x
          · subst d; rw [upd_ne (by simp), upd_self, split, upd_self]; rfl
          · rw [upd_ne (by simp), upd_ne (by simpa using d), split, split, upd_ne (by simpa using d)]
        · by_cases d : c = x
          · subst d
            by_cases e : u = y
            · subst e; rw [upd_self, split, upd_self]; exact (if_pos rfl).symm
            · rw [upd_ne (by simpa using e), upd_ne (by simp), r, split, upd_self]; exact (if_neg (Ne.symm e)).symm
          · rw [upd_ne (by simp [d]), upd_ne (by simp), split, split, upd_ne (by simpa using d)]
theorem halves : Halves := fun O X β VO νO Y Y' μ μ' p => by
  rw [← lazy_halvedBy]; congr 1; funext y; rcases y with y | y | y <;> rfl
end Halves

variable {U : F → Type}
theorem lazy_given (ν : (f : F) → PMF (U f)) (g : (f : F) → U f) (p : Prog (O ⊕ F) (Two VO U) β) (T : Tab VO) :
    lazy (laws νO ν) p (beside T fun f => some (g f)) = lazy νO (p.via (given g)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with z | f
    · change _ = lazy νO (.ask z fun v => (k v).via (given g)) T
      cases h : T z with
      | some v => rw [lazy_ask_some _ h]; exact (lazy_ask_some k (T := beside T _) h).trans (ih v T)
      | none =>
        refine (lazy_ask_none k (T := beside T _) h).trans (Eq.trans ?_ (lazy_ask_none _ h).symm)
        exact congrArg _ (funext fun v => (congrArg _ (@beside_left _ _ _ _ (_) T _ z v)).trans (ih v _))
    · exact (lazy_ask_some k (T := beside T fun f => some (g f)) rfl).trans (ih (g f) T)
theorem wholes : Wholes := fun O F β VO νO U _ _ _ p => by
  simp only [← lazy_given fun f => unif (U f)]
  refine (fill_all (V := Two VO U) (e := Sum.inr) Sum.inr_injective (fun _ => rfl) (fun _ => rfl)
    (fun g => beside (fun _ => none) fun f => some (g f)) (fun _ _ => rfl) (fun g z c => ?_) p).symm
  rcases z with z | f
  exacts [rfl, absurd rfl (c f)]
end Rime.Kit
