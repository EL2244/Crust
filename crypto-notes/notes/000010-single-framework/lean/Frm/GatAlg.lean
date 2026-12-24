import Frm.GatDef
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Lss
set_option linter.unusedSectionVars false
variable {Pt R K Pb L X O M ι κ α β Q Z σ : Type} [CommRing K] [Mod K X] [Mod K O]

def Always (p : α → Prop) : Prog Q Z α → Prop
  | .ret x => p x
  | .ask _ k => ∀ a, Always p (k a)
  | .coin d k => ∀ b, d.Supp b → Always p (k b)
theorem Always.mono_run {p : α → Prop} {T : Prog Q Z α} (h : Always p T) (st : Step σ Q Z) (s : σ) {G G' : α × σ → Rat}
    (e : ∀ r, p r.1 → G r ≤ G' r) : (T.run st s).E G ≤ (T.run st s).E G' := by
  induction T generalizing s with
  | ret x => simp only [Prog.run, E_pure]; exact e _ h
  | ask q k ih => simp only [Prog.run, E_bind]; exact E_mono _ fun r => ih r.1 (h r.1) r.2
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_mono_supp fun b hb => ih b (h b hb) s
theorem always_fail (p : α → Prop) : Always p (Prog.fail : Prog Q Z α) := fun b _ => b.elim
theorem Always.bind {p : α → Prop} {p' : β → Prop} {T : Prog Q Z α} (h : Always p T) {k : α → Prog Q Z β}
    (e : ∀ x, p x → Always p' (k x)) : Always p' (T.bind k) := by
  induction T with
  | ret x => exact e x h
  | ask q c ih => exact fun a => ih a (h a)
  | coin d c ih => exact fun b hb => ih b (h b hb)
theorem Always.map {p : α → Prop} {p' : β → Prop} {T : Prog Q Z α} (h : Always p T) {f : α → β} (e : ∀ x, p x → p' (f x)) :
    Always p' (T.map f) := h.bind e
theorem always_true (T : Prog Q Z α) : Always (fun _ => True) T := by
  induction T with
  | ret x => trivial
  | ask q c ih => exact ih
  | coin d c ih => exact fun b _ => ih b
theorem Always.inL {Q₂ Z₂ : Type} {p : α → Prop} {T : Prog Q Z α} (h : Always p T) :
    Always p (inL T : Prog (Q ⊕ Q₂) (Z ⊕ Z₂) α) := by
  induction T with
  | ret x => exact h
  | ask q c ih => rw [Comp.inL]; intro a; cases a with
    | inl y => exact ih y (h y)
    | inr _ => exact always_fail _
  | coin d c ih => rw [Comp.inL]; exact fun b hb => ih b (h b hb)
theorem always_read1 {Y : Type} (c : Cache Pb Y) (i : Pt) (g : Nat) : Always (fun r => Ext c r.2) (read1 c i g) := fun a => by
  cases a with
  | none => exact Ext.refl _
  | some x => exact Lss.keep_ext _ _ _
theorem always_readAll {Y : Type} (i : Pt) : ∀ (l : List Nat) (c : Cache Pb Y), Always (fun r => Ext c r.2) (readAll i l c)
  | [], _ => Ext.refl _
  | g :: l, c => (always_read1 c i g).bind fun x hx => by
    split
    · have := (always_readAll i l x.2).map (f := id) (p' := fun r => Ext c r.2) fun r hr => hx.trans hr
      have e : ∀ T : SP Pt Pb Y (Bool × Cache Pb Y), T.map id = T := fun T => by
        induction T with
        | ret _ => rfl
        | ask q k ih => exact congrArg _ (funext ih)
        | coin d k ih => exact congrArg _ (funext ih)
      rwa [e] at this
    · exact hx
def Grows (ps ps' : Pt → St Pt R Pb L X O) : Prop := ∀ j, Ext (ps j).sh (ps' j).sh
theorem grows_put (ps : Pt → St Pt R Pb L X O) (i : Pt) {t : St Pt R Pb L X O} (h : Ext (ps i).sh t.sh) : Grows ps (put ps i t) :=
  fun j => by
    by_cases e : j = i
    · subst e; rw [put_self]; exact h
    · rw [put_ne _ _ e]; exact Ext.refl _
theorem always_paH (S : Par Pt R K) (B : BoxPar Pt X O) (ps : Pt → St Pt R Pb L X O) (q : BH Pt L X O) :
    Always (fun r => Grows ps r.2) (paH S B ps q) := by
  refine Always.map (p := fun r => Ext (ps (who q)).sh r.2.sh) ?_ fun x hx => grows_put _ _ hx
  cases q with
  | info i g => exact (always_read1 _ i g).inL.map fun _ h => h
  | opn i r =>
    simp only [onCall]; split
    · refine (always_readAll i r.G _).inL.bind fun x hx => ?_
      split
      · exact (always_true _).map fun _ _ => hx
      · exact hx
    · exact Ext.refl _
  | get i r => exact Ext.refl _
theorem always_paN (S : Par Pt R K) (B : BoxPar Pt X O) (ps : Pt → St Pt R Pb L X O) (q : Dlv Pt R L X O) :
    Always (fun r => Grows ps r.2) (paN S B ps q) := by
  unfold paN; split
  · exact fun _ => Ext.refl _
  · refine Always.map (p := fun r => Ext (ps q.1).sh r.2.sh) ?_ fun x hx => grows_put _ _ hx
    unfold onList; split
    · exact (always_true _).map fun b _ => by cases b <;> exact Ext.refl _
    · exact Ext.refl _

section
variable [Mod K M]
theorem msum_append (l l' : List ι) (f : ι → M) : msum K (l ++ l') f = msum K l f + msum K l' f := by
  induction l with
  | nil => exact (Mod.zero_add (K := K) _).symm
  | cons i l ih => rw [List.cons_append, msum_cons, msum_cons, ih, Mod.add_assoc (K := K)]
theorem msum_map (l : List ι) (h : ι → κ) (f : κ → M) : msum K (l.map h) f = msum K l fun i => f (h i) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, msum_cons, msum_cons, ih]
theorem msum_flat (l : List ι) (h : ι → List κ) (f : κ → M) : msum K (l.flatMap h) f = msum K l fun i => msum K (h i) f := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, msum_append, msum_cons, ih]
theorem msum_perm {l l' : List ι} (h : l.Perm l') (f : ι → M) : msum K l f = msum K l' f := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [msum_cons, msum_cons, ih]
  | swap i j l =>
    simp only [msum_cons]
    rw [← Mod.add_assoc (K := K), ← Mod.add_assoc (K := K), Mod.add_comm (K := K) (f j)]
  | trans _ _ a b => exact a.trans b
theorem msum_split (l : List ι) (p : ι → Bool) (f : ι → M) :
    msum K l f = msum K (l.filter fun i => !p i) f + msum K (l.filter p) f := by
  rw [← msum_append]
  exact msum_perm (List.perm_append_comm.trans (List.filter_append_perm p l)).symm f
theorem last_eq (y e c v p : M) (h : y + e + c = v) :
    y + Mod.smul (-1 : K) p = v + Mod.smul (-1 : K) c + Mod.smul (-1 : K) (e + p) := by
  subst h
  rw [Mod.add_assoc (K := K) (y + e) c, add_neg, madd_zero (K := K), Mod.smul_add, Mod.add_assoc (K := K) y e,
    ← Mod.add_assoc (K := K) e, add_neg, Mod.zero_add (K := K)]
end

end Frm.Sum
