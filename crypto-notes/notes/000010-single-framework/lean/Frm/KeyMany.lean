import Frm.KeyPool
import Frm.KeyReshA
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pb In X Out HX HY J : Type}

abbrev Adv (Pb In Out HX HY : Type) := Pb → Prog (HX ⊕ In) (HY ⊕ Out) (In × Out)
/-- Calls for the key j go to the signer, and the others are answered with the keys k. -/
noncomputable def relay (F : Alg X Pb In Out HX HY) (j : J) (k : J → X) (_ : Unit) :
    HX ⊕ (J × In) → Prog (HX ⊕ In) (HY ⊕ Out) ((HY ⊕ Out) × Unit)
  | .inl x => (call (.inl x)).map fun a => (a, ())
  | .inr m => if m.1 = j then (call (.inr m.2)).map fun a => (a, ()) else (inL (F.eval (k m.1) m.2)).map fun o => (.inr o, ())
/-- The adversary against one key: it draws the other keys and bets on j. -/
noncomputable def single (F : Alg X Pb In Out HX HY) (x0 : X) (u : List J) (j : J) (B : Adv (J → Pb) (J × In) Out HX HY) :
    Adv Pb In Out HX HY := fun pk =>
  .coin (prodF (setAt (fun _ => F.gen) j (Dist.pure x0)) (fun _ => x0) u) fun k =>
    ((B fun i => if i = j then pk else F.pub (k i)).via (relay F j k) ()).bind fun r =>
      if r.1.1.1 = j then .ret (r.1.1.2, r.1.2) else Prog.fail

noncomputable def signer (F : Alg X Pb In Out HX HY) (k : X) (l : List In) : HX ⊕ In → Prog HX HY ((HY ⊕ Out) × List In)
  | .inl x => (call x).map fun y => (.inl y, l)
  | .inr m => (F.eval k m).map fun o => (.inr o, m :: l)
theorem cma_eq (F : Alg X Pb In Out HX HY) (vf) (uY : List HY) (B : Adv Pb In Out HX HY) : cma F vf uY B = F.gen.E fun k =>
    ((B (F.pub k)).run (wrap (signer F k) (lazy uY)) ([], [])).E fun r =>
      if r.1.1 ∈ r.2.1 then 0 else ((vf (F.pub k) r.1.1 r.1.2).run (lazy uY) r.2.2).E fun x => ind x.1 := by
  refine E_congr _ fun k => ?_
  show Dist.E _ _ = _
  rw [E_out, E_pure, E_run_bind, ← E_run_via]
  refine E_congr _ fun r => ?_
  dsimp only; split
  · exact E_ret _ _ _ _
  · rfl
theorem run_inL_sig (F : Alg X Pb In Out HX HY) (uY : List HY) (k : X) (l : List In) {α : Type} (P : Prog HX HY α) (τ) (G) :
    ((inL P).run (wrap (signer F k) (lazy uY)) (l, τ)).E G = (P.run (lazy uY) τ).E fun r => G (r.1, (l, r.2)) :=
  E_inL (st := wrap (signer F k) (lazy uY)) (s1 := lazy uY) (fun τ => (l, τ))
    (fun _ _ _ => (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_call _ _ _ _))) P τ G

theorem one_le (F : Alg X Pb In Out HX HY) (uY : List HY) (x0 : X) (u : List J) (j : J) (k : J → X) (x : X)
    (T : Prog (HX ⊕ (J × In)) (HY ⊕ Out) ((J × In) × Out)) (g : (J × In) × Out → Table HX HY → Rat) (g0 : ∀ a τ, 0 ≤ g a τ) :
    (T.run (wrap (signer (many F x0 u) (setAt k j x)) (lazy uY)) ([], [])).E
        (fun r => if r.1.1.1 = j then (if r.1.1 ∈ r.2.1 then 0 else g r.1 r.2.2) else 0) ≤
      (T.run (wrap (relay F j k) (wrap (signer F x) (lazy uY))) ((), ([], []))).E fun r =>
        if r.1.1.1 = j then (if r.1.1.2 ∈ r.2.2.1 then 0 else g r.1 r.2.2.2) else 0 := by
  refine run_sim (fun s s' => s.2 = s'.2.2 ∧ ∀ m ∈ s'.2.1, (j, m) ∈ s.1) ?_ T _ _ ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩ _ _ ?_ ?_
  · rintro ⟨l, τ⟩ ⟨⟨⟩, l', τ'⟩ q ⟨e, h⟩ f f' hf _
    dsimp only at e h; subst e
    rw [E_wrap, E_wrap]
    rcases q with y | ⟨i, m⟩
    · refine le2 ((E_run_map _ _ _ _ _).trans (E_call _ _ _ _)) ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans
        ((E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_call _ _ _ _))))) (E_mono _ fun r => hf _ _ _ ⟨rfl, h⟩)
    · simp only [relay, signer, many]
      by_cases c : i = j
      · subst c
        rw [if_pos rfl, setAt_self]
        refine le2 (E_run_map _ _ _ _ _) ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ((E_wrap _ _ _ _ _ _).trans
          (E_run_map _ _ _ _ _)))) (E_mono _ fun r => hf _ _ _ ⟨rfl, fun m' hm => ?_⟩)
        exact (List.mem_cons.1 hm).elim (fun z => z ▸ List.mem_cons_self) fun z => List.mem_cons_of_mem _ (h _ z)
      · rw [if_neg c, setAt_ne _ _ c]
        exact le2 (E_run_map _ _ _ _ _) ((E_run_map _ _ _ _ _).trans (run_inL_sig F uY x l' _ _ _))
          (E_mono _ fun r => hf _ _ _ ⟨rfl, fun m' hm => List.mem_cons_of_mem _ (h _ hm)⟩)
  · rintro ⟨⟨i, m⟩, o⟩ t t' ⟨e, h⟩
    dsimp only; split
    · next c =>
      subst c
      by_cases a : m ∈ t'.2.1
      · rw [if_pos (h m a), if_pos a]; exact Rat.le_refl
      · rw [if_neg a, ← e]; split
        · exact g0 _ _
        · exact Rat.le_refl
    · exact Rat.le_refl
  · intro r; split
    · split
      · exact Rat.le_refl
      · exact g0 _ _
    · exact Rat.le_refl

theorem pick_le {u : List J} {j : J} (hj : j ∈ u) {a : Rat} (ha : 0 ≤ a) : a ≤ lsum u fun i => if j = i then a else 0 := by
  have nn : ∀ l : List J, 0 ≤ lsum l fun i => if j = i then a else 0 := fun l => by
    induction l with
    | nil => exact Rat.le_refl
    | cons x l ih => rw [lsum_cons]; split <;> grind
  induction u with
  | nil => cases hj
  | cons x l ih =>
    rw [lsum_cons]
    by_cases c : j = x
    · rw [if_pos c]; have := nn l; grind
    · rw [if_neg c]; have := ih ((List.mem_cons.1 hj).resolve_left c); grind

/-- **Many keys.** A forgery under one of the keys is a forgery of one of the adversaries single j. -/
theorem cma_many (F : Alg X Pb In Out HX HY) (vf : Pb → In → Out → Prog HX HY Bool) (uY : List HY) (x0 : X) {u : List J}
    (hn : u.Nodup) (hu : ∀ j, j ∈ u) (B : Adv (J → Pb) (J × In) Out HX HY) :
    cma (many F x0 u) (fun p m o => vf (p m.1) m.2 o) uY B ≤ lsum u fun j => cma F vf uY (single F x0 u j B) := by
  have nn : ∀ p m o τ, 0 ≤ ((vf p m o).run (lazy uY) τ).E fun x => ind x.1 := fun _ _ _ _ => E_nonneg _ fun _ => ind_nonneg _
  rw [cma_eq]
  refine Rat.le_trans (E_mono _ fun k => E_mono _ fun r => pick_le (hu r.1.1.1) (by split; exact Rat.le_refl; exact nn _ _ _ _)) ?_
  simp only [E_lsum]
  refine lsum_le fun j _ => ?_
  rw [cma_eq]
  refine le2 (prodF_extract _ _ hn (hu j) x0 _) rfl (E_mono _ fun x => ?_)
  refine le2 rfl (E_coin _ _ _ _ _) (E_mono _ fun k => ?_)
  have e : (many F x0 u).pub (setAt k j x) = fun i => if i = j then F.pub x else F.pub (k i) := funext fun i => by
    show F.pub (setAt k j x i) = _; unfold setAt; split <;> rfl
  rw [e, E_run_bind]
  refine le2 (E_congr _ fun r => ?_) ((E_congr _ fun r => ?_).trans (E_run_via (relay F j k) _ _ () _ _)) (one_le F uY x0 u j k x _
    (fun a τ => ((vf (F.pub x) a.1.2 a.2).run (lazy uY) τ).E fun y => ind y.1) fun _ _ => nn _ _ _ _)
  · split
    · next c => simp only [c, if_true]
    · rfl
  · split
    · exact E_ret _ _ _ _
    · exact E_run_fail _ _ _

end Frm.Key
