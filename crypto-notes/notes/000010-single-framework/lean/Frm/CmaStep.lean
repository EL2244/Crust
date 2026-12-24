import Frm.StdInv
import Frm.CmaDef
namespace Frm.Ev
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In HX HY K Out α : Type}
abbrev FS (K Pt In HX HY : Type) := K × Table HX HY × List (Appr Pt In) × List Pt
variable (F : Alg K Pb In Out HX HY) (P : Pol Pt) (once : Bool) (uY : List HY)

noncomputable def sS : Step (FS K Pt In HX HY) (TQ Pt In HX) (TA Pt Pb In Out HY) := (F.res P once uY).sys.step
section
variable (k : K) (τ : Table HX HY) (l : List (Appr Pt In)) (g : List Pt) (G : TA Pt Pb In Out HY × FS K Pt In HX HY → Rat)
theorem s_hashL (x : HX) : (sS F P once uY (k, τ, l, g) (.inl (.hash x))).E G =
    (lazy uY τ x).E fun r => G (.inl (.y r.1), (k, r.2, l, g)) :=
  (sys_inl (F.res P once uY) (k, τ, l, g) (.hash x) G).trans
    (E_map (fun r : HY × Table HX HY => ((.y r.1 : SB Pb HY), ((k, r.2, l, g) : FS K Pt In HX HY))) (lazy uY τ x) _)
theorem s_hashR (x : HX) : (sS F P once uY (k, τ, l, g) (.inr (.hash x))).E G =
    (lazy uY τ x).E fun r => G (.inr (.y r.1), (k, r.2, l, g)) :=
  (sys_inr (F.res P once uY) (k, τ, l, g) (.hash x) G).trans
    (E_map (fun r : HY × Table HX HY => ((.y r.1 : FC Pt Pb In Out HY), ((k, r.2, l, g) : FS K Pt In HX HY))) (lazy uY τ x) _)
theorem s_approve (a) : (sS F P once uY (k, τ, l, g) (.inl (.approve a))).E G = G (.inl .unit, (k, τ, a :: l, g)) :=
  (sys_inl (F.res P once uY) (k, τ, l, g) (.approve a) G).trans
    (E_pure ((.unit : SB Pb HY), ((k, τ, a :: l, g) : FS K Pt In HX HY)) _)
theorem s_key (i) : (sS F P once uY (k, τ, l, g) (.inl (.key i))).E G =
    G (.inl (.key (if i ∈ g then some (F.pub k) else none)), (k, τ, l, g)) :=
  (sys_inl (F.res P once uY) (k, τ, l, g) (.key i) G).trans
    (E_pure ((.key (if i ∈ g then some (F.pub k) else none) : SB Pb HY), ((k, τ, l, g) : FS K Pt In HX HY)) _)
theorem s_appr : (sS F P once uY (k, τ, l, g) (.inr .appr)).E G = G (.inr (.appr l), (k, τ, l, g)) :=
  (sys_inr (F.res P once uY) (k, τ, l, g) .appr G).trans
    (E_pure ((.appr l : FC Pt Pb In Out HY), ((k, τ, l, g) : FS K Pt In HX HY)) _)
theorem s_pub : (sS F P once uY (k, τ, l, g) (.inr .pub)).E G = G (.inr (.pub (F.pub k)), (k, τ, l, g)) :=
  (sys_inr (F.res P once uY) (k, τ, l, g) .pub G).trans
    (E_pure ((.pub (F.pub k) : FC Pt Pb In Out HY), ((k, τ, l, g) : FS K Pt In HX HY)) _)
theorem s_give (i) : (sS F P once uY (k, τ, l, g) (.inr (.give i))).E G = G (.inr .unit, (k, τ, l, i :: g)) :=
  (sys_inr (F.res P once uY) (k, τ, l, g) (.give i) G).trans
    (E_pure ((.unit : FC Pt Pb In Out HY), ((k, τ, l, i :: g) : FS K Pt In HX HY)) _)
theorem s_eval (m) : (sS F P once uY (k, τ, l, g) (.inr (.eval m))).E G = if P.Signed once l m then
    ((F.eval k m).run (lazy uY) τ).E fun r => G (.inr (.out r.1), (k, r.2, l, g)) else 0 := by
  refine (sys_inr (F.res P once uY) (k, τ, l, g) (.eval m) G).trans ?_
  show (if P.Signed once l m then ((F.eval k m).run (lazy uY) τ).map
    (fun r => ((.out r.1 : FC Pt Pb In Out HY), ((k, r.2, l, g) : FS K Pt In HX HY))) else .zero).E _ = _
  split
  · exact E_map _ _ _
  · exact E_zero_dist _
end

theorem E_viaHash (U : Prog HX HY α) (k : K) (τ : Table HX HY) (l g) (G : α → Rat) :
    ((viaHash U).run (sS F P once uY) (k, τ, l, g)).E (fun r => G r.1) = (U.run (lazy uY) τ).E fun r => G r.1 := by
  induction U generalizing τ with
  | ret x => simp only [viaHash, Prog.run, E_pure]
  | ask x c ih => simp only [viaHash, Prog.run, E_bind]; rw [s_hashL]; exact E_congr _ fun r => ih r.1 r.2
  | coin d c ih => simp only [viaHash, Prog.run, E_bind]; exact E_congr _ fun b => ih b τ

def noted {A : Type} (l : List (Appr Pt In)) : SH Pt In HX ⊕ A → List (Appr Pt In) | .inl (.approve x) => x :: l | _ => l
theorem E_note {σ A C : Type} (st : Step σ (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C)) (l) (s : σ) (q) (f) :
    (wrap note st (l, s) q).E f = (st s q).E fun r => f (r.1, (noted l q, r.2)) := by
  rw [E_wrap]
  refine (E_ask st q _ s _).trans (E_congr _ fun r => (E_ret st _ _ _).trans ?_)
  rcases q with (_ | _ | _) | _ <;> rfl

noncomputable def signer (k : K) (l : List In) : HX ⊕ In → Prog HX HY ((HY ⊕ Out) × List In)
  | .inl x => (call x).map fun y => (.inl y, l)
  | .inr m => (F.eval k m).map fun o => (.inr o, m :: l)
noncomputable def lo (k : K) : Step (List In × Table HX HY) (HX ⊕ In) (HY ⊕ Out) := wrap (signer F k) (lazy uY)
theorem lo_l (k : K) (sg τ x) (G) : (lo F uY k (sg, τ) (.inl x)).E G = (lazy uY τ x).E fun r => G (.inl r.1, (sg, r.2)) :=
  (E_wrap (signer F k) (lazy uY) sg τ (.inl x) G).trans ((E_run_map (lazy uY) (call x) _ τ _).trans (E_call _ _ _ _))
theorem lo_r (k : K) (sg τ m) (G) : (lo F uY k (sg, τ) (.inr m)).E G =
    ((F.eval k m).run (lazy uY) τ).E fun r => G (.inr r.1, (m :: sg, r.2)) :=
  (E_wrap (signer F k) (lazy uY) sg τ (.inr m) G).trans (E_run_map (lazy uY) (F.eval k m) _ τ _)
theorem lo_hash (k : K) (sg τ) (x : HX) (G) : ((inL (call x) : Prog (HX ⊕ In) (HY ⊕ Out) HY).run (lo F uY k) (sg, τ)).E G =
    (lazy uY τ x).E fun r => G (r.1, (sg, r.2)) := by
  simp only [inL, call, Prog.run, E_bind]; rw [lo_l]; simp only [inL, Prog.run, E_pure]
theorem lo_eval (k : K) (sg τ) (m : In) (G) : ((inR (call m) : Prog (HX ⊕ In) (HY ⊕ Out) Out).run (lo F uY k) (sg, τ)).E G =
    ((F.eval k m).run (lazy uY) τ).E fun r => G (r.1, (m :: sg, r.2)) := by
  simp only [inR, call, Prog.run, E_bind]; rw [lo_r]; simp only [inR, Prog.run, E_pure]

def Link (k : K) (a : List (Appr Pt In) × FS K Pt In HX HY) (b : (List (Appr Pt In) × List Pt) × (List In × Table HX HY)) : Prop :=
  a.2.1 = k ∧ a.1 = b.1.1 ∧ a.2.2.2 = b.1 ∧ a.2.2.1 = b.2.2 ∧ ∀ m ∈ b.2.1, P.Signed once b.1.1 m

theorem link_step (k : K) (a b) (q) (h : Link P once k a b) (f f') (hf : ∀ x t t', Link P once k t t' → f (x, t) ≤ f' (x, t'))
    (h0 : ∀ r, 0 ≤ f' r) : (wrap note (sS F P once uY) a q).E f ≤ (wrap (toImpl (F.pub k)) (lo F uY k) b q).E f' := by
  obtain ⟨l0, k', τ, l1, gv1⟩ := a
  obtain ⟨⟨l, gv⟩, sg, τ'⟩ := b
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  cases h3
  subst h1 h2 h4
  rw [E_note, E_wrap]
  rcases q with (x | a | i) | (x | _ | _ | i | m)
  · rw [s_hashL]; simp only [toImpl, E_run_map]; rw [lo_hash]
    exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, rfl, rfl, h5⟩
  · rw [s_approve]; simp only [toImpl, E_ret]
    exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, fun m hm => Std.signed_cons (h5 m hm) a⟩
  · rw [s_key]; simp only [toImpl, E_ret]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, h5⟩
  · rw [s_hashR]; simp only [toImpl, E_run_map]; rw [lo_hash]
    exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, rfl, rfl, h5⟩
  · rw [s_appr]; simp only [toImpl, E_ret]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, h5⟩
  · rw [s_pub]; simp only [toImpl, E_ret]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, h5⟩
  · rw [s_give]; simp only [toImpl, E_ret]; exact hf _ _ _ ⟨rfl, rfl, rfl, rfl, h5⟩
  · rw [s_eval]; simp only [toImpl, E_run_map]; rw [lo_eval]
    split
    · next c => exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, rfl, rfl, fun m' hm =>
        (List.mem_cons.1 hm).elim (fun e => e ▸ c) (h5 m')⟩
    · exact E_nonneg _ fun _ => h0 _

end Frm.Ev
