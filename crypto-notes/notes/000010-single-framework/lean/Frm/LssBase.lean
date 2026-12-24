import Frm.LssAlg
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Classical

inductive TgH (Pt Z : Type) | send (i : Pt) (x : Z) | check (j : Pt) (x : Z)
/-- Ideal tags on payloads of type Z. The adversary reads all payloads. A tag is valid if its sender is corrupt or has sent
this payload. -/
noncomputable def tags {Pt : Type} (cor : Pt → Bool) (Z : Type) : Res (TgH Pt Z) Bool Unit (List (Pt × Z)) where
  σ := List (Pt × Z)
  init := .pure []
  hon l q := match q with
    | .send i x => .pure (true, (i, x) :: l)
    | .check j x => .pure (decide (cor j = true ∨ (j, x) ∈ l), l)
  adv l _ := .pure (l, l)
def checkEach {Pt Z : Type} (x : Pt → Z) : List Pt → Prog (TgH Pt Z) Bool Bool
  | [] => .ret true
  | j :: l => .ask (.check j (x j)) fun b => if b then checkEach x l else .ret false
noncomputable def lookup {α β : Type} (l : List (α × β)) (r : α) : Option β := (l.find? fun x => x.1 = r).map (·.2)
def who {Pt L X O : Type} : BH Pt L X O → Pt | .info i _ => i | .opn i _ => i | .get i _ => i
def getLog {Pt L X O A C : Type} : Prog (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) (List (Pt × Req Pt L X O × O)) :=
  .ask (.inl .log) fun a => match a with | .inl (.log l) => .ret l | _ => Prog.fail

section sides
variable {Q B Q₂ B₂ σ τ α N D A C : Type}
def both (a : Step σ Q B) (b : Step τ Q₂ B₂) : Step (σ × τ) (Q ⊕ Q₂) (B ⊕ B₂) := fun s q => match q with
  | .inl h => (a s.1 h).map fun r => (.inl r.1, (r.2, s.2))
  | .inr h => (b s.2 h).map fun r => (.inr r.1, (s.1, r.2))
theorem E_bothL (a : Step σ Q B) (b : Step τ Q₂ B₂) (P : Prog Q B α) (s : σ) (t : τ) (G) :
    ((inL P).run (both a b) (s, t)).E G = (P.run a s).E fun r => G (r.1, (r.2, t)) :=
  E_inL (st := both a b) (fun s => (s, t)) (fun _ _ _ => E_map _ _ _) P s G
theorem E_bothR (a : Step σ Q B) (b : Step τ Q₂ B₂) (P : Prog Q₂ B₂ α) (s : σ) (t : τ) (G) :
    ((inR P).run (both a b) (s, t)).E G = (P.run b t).E fun r => G (r.1, (s, r.2)) :=
  E_inR (st := both a b) (fun t => (s, t)) (fun _ _ _ => E_map _ _ _) P t G
def onAdv (net : τ → N → Prog Q B (D × τ)) (st : Step σ Q B) (ad : Step σ A C) : Step (τ × σ) (N ⊕ A) (D ⊕ C) :=
  fun s q => match q with
    | .inl n => (wrap net st s n).map fun r => (.inl r.1, r.2)
    | .inr a => (ad s.2 a).map fun r => (.inr r.1, (s.1, r.2))
theorem E_onAdvR (net : τ → N → Prog Q B (D × τ)) (st : Step σ Q B) (ad : Step σ A C) (P : Prog A C α) (t : τ) (s : σ) (G) :
    ((inR P).run (onAdv net st ad) (t, s)).E G = (P.run ad s).E fun r => G (r.1, (t, r.2)) :=
  E_inR (st := onAdv net st ad) (fun s => (t, s)) (fun _ _ _ => E_map _ _ _) P s G
theorem on_adv {H' B' : Type} (π : Proto H' B' N D Q B) (Z : Res Q B A C) : (π.on Z).adv = onAdv π.net Z.hon Z.adv := by
  funext s q; cases q <;> rfl
theorem par_hon {A₂ C₂ : Type} (Z : Res Q B A C) (Y : Res Q₂ B₂ A₂ C₂) : (Z.par Y).hon = both Z.hon Y.hon := by
  funext s q; cases q <;> rfl
theorem par_adv {A₂ C₂ : Type} (Z : Res Q B A C) (Y : Res Q₂ B₂ A₂ C₂) : (Z.par Y).adv = both Z.adv Y.adv := by
  funext s q; cases q <;> rfl
end sides

section maps
variable {α β : Type}
theorem put_keep {γ : Type} (φ : β → γ) (g : α → β) (i : α) {t : β} (h : φ t = φ (g i)) (j : α) : φ (put g i t j) = φ (g j) := by
  by_cases e : j = i
  · subst e; rw [put_self, h]
  · rw [put_ne _ _ e]
def Ext (g g' : α → Option β) : Prop := ∀ a, (g a).isSome → g' a = g a
theorem Ext.refl (g : α → Option β) : Ext g g := fun _ _ => rfl
theorem Ext.trans {g g' g'' : α → Option β} (h : Ext g g') (h' : Ext g' g'') : Ext g g'' := fun a ha => by
  have := h a ha; rw [h' a (by rw [this]; exact ha), this]
theorem Ext.some {g g' : α → Option β} (h : Ext g g') {a : α} (ha : (g a).isSome) : (g' a).isSome := by rw [h a ha]; exact ha
end maps

section cache
variable {Pb X : Type}
theorem keep_ext (c : Cache Pb X) (g : Nat) (x : Pb × X) : Ext c (c.keep g x) := fun a ha => by
  unfold Cache.keep; split
  · rfl
  · exact put_ne _ _ fun e => by subst e; contradiction
theorem keep_ne (c : Cache Pb X) {g a : Nat} (x : Pb × X) (h : a ≠ g) : (c.keep g x) a = c a := by
  unfold Cache.keep; split
  · rfl
  · exact put_ne _ _ h
theorem keep_new {c : Cache Pb X} {g : Nat} (x : Pb × X) (h : ¬ (c g).isSome) : (c.keep g x) g = some x := by
  unfold Cache.keep; rw [if_neg h, put_self]
theorem Ext.val {c c' : Cache Pb X} (h : Ext c c') (x0 : X) {g : Nat} (hg : (c g).isSome) : c'.val x0 g = c.val x0 g := by
  simp only [Cache.val, h g hg]
end cache

section steps
variable {Pt Pb L X O Z A C σ : Type}
noncomputable def tgH (cor : Pt → Bool) : Step (List (Pt × Z)) (TgH Pt Z) Bool := (tags cor Z).hon
def tgA : Step (List (Pt × Z)) Unit (List (Pt × Z)) := fun l _ => .pure (l, l)
theorem tgH_send (cor : Pt → Bool) (l : List (Pt × Z)) (i x) : tgH cor l (.send i x) = .pure (true, (i, x) :: l) := rfl
theorem tgH_check (cor : Pt → Bool) (l : List (Pt × Z)) (j x) :
    tgH cor l (.check j x) = .pure (decide (cor j = true ∨ (j, x) ∈ l), l) := rfl
theorem E_checkEach (cor : Pt → Bool) (x : Pt → Z) (T : List (Pt × Z)) (l : List Pt) (G) :
    ((checkEach x l).run (tgH cor) T).E G = G (decide (∀ j ∈ l, cor j = true ∨ (j, x j) ∈ T), T) := by
  induction l with
  | nil => simp [checkEach, run]
  | cons j l ih =>
    simp only [checkEach, run, tgH_check, E_bind, E_pure]
    by_cases hj : cor j = true ∨ (j, x j) ∈ T
    · simp only [hj, decide_true, if_true, ih, List.forall_mem_cons, true_and]
    · simp only [hj, decide_false, Bool.false_eq_true, if_false, run, E_pure, List.forall_mem_cons, false_and]
abbrev SS (σ Pt Pb X : Type) := Step σ (Pt × Nat) (Option (Pb × X))
noncomputable def bxH (B : BoxPar Pt X O) : BSt Pt Pb L X O → BH Pt L X O → SP Pt Pb X (BB Pb O × BSt Pt Pb L X O) := (box B).hon
noncomputable def bxN (B : BoxPar Pt X O) : BSt Pt Pb L X O → BN Pt L X O → SP Pt Pb X (BD Pt L X O × BSt Pt Pb L X O) := (box B).net
variable (B : BoxPar Pt X O) (b : BSt Pt Pb L X O) (i : Pt) (r : Req Pt L X O)
theorem bxH_info (g : Nat) : bxH B b (.info i g) = (read1 b.c i g).map fun x => (.pub x.1, { b with c := x.2 }) := rfl
theorem bxH_opn : bxH B b (.opn i r) = if B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then
    (readAll i r.G b.c).map fun x =>
      (.bit x.1, { b with c := x.2, log := if x.1 then (i, r, r.fn (x.2.val B.x0)) :: b.log else b.log })
    else .ret (.bit false, b) := rfl
theorem bxH_get : bxH B b (.get i r) = .ret (.val (if (i, r) ∈ b.allowed then some (r.fn (b.c.val B.x0)) else none), b) := rfl
theorem bxN_log : bxN B b .log = .ret (.log b.log, b) := rfl
theorem bxN_allow : bxN B b (.allow i r) = if b.Asked i r ∧ ∀ j ∈ r.W, B.cor j = false → b.Asked j r then
    .ret (.bit true, { b with allowed := (i, r) :: b.allowed }) else .ret (.bit false, b) := rfl
theorem E_getLog (st : SS σ Pt Pb X) (ad : Step σ A C) (s : σ) (G) :
    ((getLog (A := A) (C := C)).run (onAdv (bxN B) st ad) (b, s)).E G = G (b.log, (b, s)) := by
  simp only [getLog, run, onAdv, wrap, bxN_log, E_bind, E_map, E_pure]
end steps

end Frm.Lss
