import Moulin.JBoxDef
import Model.RO.Stmt2
import Model.SB.Prob
import Oracle.Octets
import Lang.Eval
/-! The store over the oracle on Pt and the store of the model, step by step. -/
namespace Threshold.Moulin
open Skel Skel.Dist Skel.Prog E2E E2E.RO Fields MM Classical
attribute [local irreducible] unifT

theorem big_unif : unifT Big = unif (univ Big) := by unfold unifT; rfl
theorem y_unif : unifT Y = unif (univ Y) := by unfold unifT; rfl
theorem look_inst {X A : Type} (i j : DecidableEq X) (τ : Table X A) (x : X) : @look X A i τ x = @look X A j τ x := by
  rw [Subsingleton.elim i j]
theorem keep_some {X A : Type} [i : DecidableEq X] {τ : Table X A} {x : X} {a : A} (h : look τ x = some a) (b : A) : keep τ x b = τ := by
  unfold keep; rw [look_inst _ i, h]; rfl
theorem keep_none {X A : Type} [i : DecidableEq X] {τ : Table X A} {x : X} (h : look τ x = none) (b : A) :
    keep τ x b = (x, b) :: τ := by
  unfold keep; rw [look_inst _ i, h]; rfl
theorem lazy_pair {X X' A A' : Type} [DecidableEq X] [DecidableEq X'] {u : List A} {u' : List A'} {φ : A → A'}
    (hφ : ∀ g : A' → Rat, (unif u).E (fun a => g (φ a)) = (unif u').E g) {τ : Table X A} {x : X} {τ' : Table X' A'} {x' : X'}
    (h : look τ' x' = (look τ x).map φ) {F : A × Table X A → Rat} {G : A' × Table X' A' → Rat}
    (h1 : ∀ a, look τ x = some a → look τ' x' = some (φ a) → F (a, τ) = G (φ a, τ'))
    (h2 : look τ' x' = none → ∀ a, F (a, (x, a) :: τ) = G (φ a, (x', φ a) :: τ')) : (lazy u τ x).E F = (lazy u' τ' x').E G := by
  cases e : look τ x with
  | some a => rw [e] at h; rw [E_lazy_some e, E_lazy_some h]; exact h1 a e h
  | none => rw [e] at h; rw [E_lazy_none e, E_lazy_none h, ← hφ]; exact E_congr _ (h2 h)
theorem E_bigY (g : Y → Rat) : (unif (univ Big)).E (fun b => g b.y) = (unif (univ Y)).E g := by
  rw [← big_unif, ← y_unif]; exact SB.E_y g

/-- The tables of the store are those of the oracle. -/
structure Tab (s : BK) (τ : Table Pt Big) : Prop where
  h : ∀ x, look s.1.τ x = (look τ (.h x)).map Big.y
  ro : ∀ c, look s.1.ro c = look τ (.ro c)
  hedge : ∀ p, look s.1.hedges p = (look τ (.hedge p)).map Big.y
  key : ∀ p, s.2.keys p = (look τ (.key p)).map keysOf
  made : s.2.made = []
theorem tab_nil : Tab ({}, {}) [] := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

noncomputable def kstep (nk : Nat) : Step (KSt K.toKem) (KemQ K.toKem) (KemA K.toKem) := (kemSys K.toKem nk 0 true).step
theorem kstep_ek (nk : Nat) (k : KSt K.toKem) (p : Party) :
    kstep nk k (.ek p) = withKey K.toKem nk k p fun s x => .pure (.ek x.1, s) := rfl
theorem kstep_dec (nk : Nat) {k : KSt K.toKem} (h : k.made = []) (p : Party) (ct : Bytes) :
    kstep nk k (.dec p ct) = withKey K.toKem nk k p fun s x => .pure (.key (K.dec x.2 ct), s) := by
  obtain ⟨a, b, c, d⟩ := k
  subst h
  unfold kstep kemSys withKey
  rfl
section
variable (nk : Nat) (f : (BA K × BK) × Table Pt Big → Rat) (f' : (BA K × BSt K) × KSt K.toKem → Rat)
def Sm (x : PP (BA K × BK)) (τ : Table Pt Big) (y : KP K (BA K × BSt K)) (k : KSt K.toKem) : Prop :=
  (x.run (lazy (univ Big)) τ).E f = (y.run (kstep nk) k).E f'
variable {nk f f'} {s : BK} {τ : Table Pt Big}
theorem ro_sm (h : Tab s τ) (c : RCall) {F : BK → Big → PP (BA K × BK)} {G : BSt K → Big → KP K (BA K × BSt K)}
    (hF : ∀ (t : BSt K) b τ', Tab (t, s.2) τ' → Sm nk f f' (F (t, s.2) b) τ' (G t b) s.2) :
    Sm nk f f' (roP s c F) τ (roAt s.1 c G) s.2 := by
  unfold Sm roP roAt
  simp only [run, E_bind]
  refine lazy_pair (φ := id) (fun _ => rfl) ((h.ro c).trans (Option.map_id_apply ..).symm) (fun a _ e => ?_) fun e a => ?_
  · dsimp only; rw [keep_some e]; exact hF s.1 a τ h
  · dsimp only; rw [keep_none e]
    exact hF _ a _ ⟨fun x => by simpa [look] using h.h x, fun x => by simp only [look, Pt.ro.injEq, h.ro, id],
      fun x => by simpa [look] using h.hedge x, fun x => by simpa [look] using h.key x, h.made⟩
theorem key_sm (h : Tab s τ) (p : Party) {β : Type} {F : BK → Bytes × Bytes → PP (BA K × BK)}
    {D : KSt K.toKem → Bytes × Bytes → Dist β} {g : β → Rat}
    (hF : ∀ (k : KSt K.toKem) x τ', Tab (s.1, k) τ' → ((F (s.1, k) x).run (lazy (univ Big)) τ').E f = (D k x).E g) :
    ((keyP nk s p F).run (lazy (univ Big)) τ).E f = (withKey K.toKem nk s.2 p D).E g := by
  unfold keyP withKey
  cases e : s.2.keys p with
  | some x => exact hF s.2 x τ h
  | none =>
    dsimp only
    split
    · rw [E_run_fail, E_zero_dist]
    · have n : look τ (.key p) = none := by have := h.key p; rw [e] at this; exact Option.map_eq_none_iff.1 this.symm
      simp only [run, E_bind, E_map]
      rw [E_lazy_none n]
      refine Eq.trans (E_congr _ fun b => hF _ (keysOf b) _ ⟨fun x => by simpa [look] using h.h x, fun x => by simpa [look] using h.ro x,
        fun x => by simpa [look] using h.hedge x, fun x => ?_, h.made⟩) ?_
      · by_cases c : x = p
        · subst c; simp [look, E2E.upd]
        · have c' : ¬ p = x := fun z => c z.symm
          simpa [look, E2E.upd, c, c'] using h.key x
      · refine (E_bigY fun y => (D { s.2 with keys := E2E.upd s.2.keys p (some (Kem.keyGen (bytesOf y))), nk := s.2.nk + 1 }
          (Kem.keyGen (bytesOf y))).E g).trans ?_
        rw [← y_unif]
        exact Orc.unifT_bytes 64 fun z => (D { s.2 with keys := E2E.upd s.2.keys p (some (Kem.keyGen z)), nk := s.2.nk + 1 }
          (Kem.keyGen z)).E g
variable (hf : ∀ a s τ, Tab s τ → f ((a, s), τ) = f' ((a, s.1), s.2))
include hf
theorem ret_sm (h : Tab s τ) (a : BA K) : Sm nk f f' (.ret (a, s)) τ (.ret (a, s.1)) s.2 := by
  unfold Sm; simp only [run, E_pure]; exact hf a s τ h
theorem give_sm (h : Tab s τ) (v : Bytes) : Sm nk f f' (giveP s v) τ (s.1.give v) s.2 :=
  ret_sm (s := ({ s.1 with vals := s.1.vals ++ [v] }, s.2)) hf ⟨h.h, h.ro, h.hedge, h.key, h.made⟩ _
theorem enc_sm (h : Tab s τ) (sv : Nat) (tk : Tk) (i j : Place) (e : Bytes) :
    Sm nk f f' (encP' s sv tk i j e) τ (encOn s.1 sv tk i j e) s.2 :=
  ro_sm h _ fun t b _ h => ret_sm (s := ({ t with vals := t.vals ++ [bytesOf (encI e (coinsOf b)).2] }, s.2)) hf
    ⟨h.h, h.ro, h.hedge, h.key, h.made⟩ _
omit hf in
theorem tags_sm (th : Y) (i : Place) (w : Wt) (l : List (Place × Nat)) {k : KSt K.toKem} {t : BSt K} (h : Tab (t, k) τ)
    {F : BK → List Bytes → PP (BA K × BK)} {G : BSt K → List Bytes → KP K (BA K × BSt K)}
    (hF : ∀ (t : BSt K) b τ', Tab (t, k) τ' → Sm nk f f' (F (t, k) b) τ' (G t b) k) :
    Sm nk f f' (tagsP th i w l (t, k) F) τ (tagsAt th i w l t G) k := by
  induction l generalizing t τ F G with
  | nil => exact hF t [] τ h
  | cons x l ih => exact ro_sm (s := (t, k)) h _ fun t a τ h => ih h fun t r τ h => hF t _ τ h
theorem box_sm (cd : Codec) (cm : Nat) (h : Tab s τ) (q : BQ K) : Sm nk f f' (boxP cd nk cm s q) τ (box cd cm s.1 q) s.2 := by
  cases q with
  | hash x =>
    unfold Sm boxP box
    simp only [run, E_bind, E_pure]
    refine lazy_pair E_bigY (h.h x) (fun a _ e => ?_) fun e a => ?_
    · dsimp only; rw [keep_some e]; exact hf _ s τ h
    · dsimp only; rw [keep_none e]
      refine hf _ ({ s.1 with τ := (x, a.y) :: s.1.τ }, s.2) _ ⟨fun z => ?_, fun z => by simpa [look] using h.ro z,
        fun z => by simpa [look] using h.hedge z, fun z => by simpa [look] using h.key z, h.made⟩
      by_cases c : x = z
      · subst c; simp [look]
      · simpa [look, c] using h.h z
  | hedge p =>
    unfold Sm boxP box
    simp only [run, E_bind]
    refine lazy_pair E_bigY (h.hedge p) (fun a _ e => ?_) fun e a => ?_
    · dsimp only; rw [keep_some e]; exact give_sm (nk := nk) hf h _
    · dsimp only; rw [keep_none e]
      refine give_sm (nk := nk) (s := ({ s.1 with hedges := (p, a.y) :: s.1.hedges }, s.2)) hf ⟨fun z => by simpa [look] using h.h z,
        fun z => by simpa [look] using h.ro z, fun z => ?_, fun z => by simpa [look] using h.key z, h.made⟩ _
      by_cases c : p = z
      · subst c; simp [look]
      · simpa [look, c] using h.hedge z
  | ek p =>
    unfold Sm boxP box
    simp only [run, E_bind, kstep_ek]
    exact key_sm h p fun k x τ h => by rw [E_pure]; exact ret_sm (nk := nk) hf h _
  | dec p ct =>
    unfold Sm boxP box
    simp only [run, E_bind, kstep_dec nk h.made]
    exact key_sm h p fun k x τ h => by
      rw [E_pure]; exact give_sm (nk := nk) hf h _
  | enc sv tk i j p =>
    unfold Sm boxP box
    simp only [run, E_bind, kstep_ek]
    refine key_sm h p fun k x τ h => ?_
    rw [E_pure]
    dsimp only
    split
    · exact enc_sm (nk := nk) hf h ..
    · split
      · rw [E_run_fail, E_run_fail]
      · exact enc_sm (nk := nk) (s := ({ s.1 with cnt := E2E.upd s.1.cnt p (s.1.cnt p + 1) }, k)) hf ⟨h.h, h.ro, h.hedge, h.key, h.made⟩ ..
  | ro c => unfold boxP box; refine ro_sm h _ fun t _ _ h => ?_; exact ret_sm (s := (t, s.2)) hf h _
  | derive x c => unfold boxP box; refine ro_sm h _ fun t _ _ h => ?_; exact give_sm (s := (t, s.2)) hf h _
  | encTo sv tk i j e => exact enc_sm hf h ..
  | pair a b i j cx lo hi =>
    unfold boxP box; refine ro_sm h _ fun t _ _ h => ?_
    refine ro_sm (s := (t, s.2)) h _ fun t _ _ h => ?_
    exact give_sm (s := (t, s.2)) hf h _
  | eval x c => unfold boxP box; refine ro_sm h _ fun t _ _ h => ?_; exact ret_sm (s := (t, s.2)) hf h _
  | check x c n tag => unfold boxP box; refine ro_sm h _ fun t _ _ h => ?_; exact ret_sm (s := (t, s.2)) hf h _
  | vkey th i w l => exact tags_sm th i w l (k := s.2) (t := s.1) h fun t _ _ h => give_sm (s := (t, s.2)) hf h _
  | «seal» sk th i w m hs => unfold boxP box; refine ro_sm h _ fun t _ _ h => ?_; exact ret_sm (s := (t, s.2)) hf h _
  | sum sk b => exact ret_sm hf h _
  | mention y | tell y => exact ret_sm hf h _
end

theorem via_sm (cd : Codec) (nk cm : Nat) {α : Type} (T : BP K α) (s : BK) (τ : Table Pt Big) (h : Tab s τ)
    (f : (α × BK) × Table Pt Big → Rat) (f' : α × BK → Rat) (hf : ∀ a s τ, Tab s τ → f ((a, s), τ) = f' (a, s)) :
    ((T.via (boxP cd nk cm) s).run (lazy (univ Big)) τ).E f = (T.run (Prog.wrap (box cd cm) (kstep nk)) s).E f' := by
  induction T generalizing s τ with
  | ret a => simp only [via, run, E_pure]; exact hf a s τ h
  | coin d k ih => simp only [via, run, E_bind]; exact E_congr _ fun b => ih b s τ h
  | ask q k ih =>
    rw [via, E_run_bind, run, E_bind, Prog.wrap, E_map]
    exact box_sm (fun a s τ h => ih a s τ h) cd cm h q
end Threshold.Moulin
