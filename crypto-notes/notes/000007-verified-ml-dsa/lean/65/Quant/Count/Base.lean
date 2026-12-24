import Quant.Count.Stmt
import Quant.Up
/-! Families of programs and of algorithms that read a table, and their laws. -/
namespace MlDsa.Quant.Cnt
open Skel Skel.Q Skel.Dist Classical
open Problems (Sb)
open Cover (Rets)
abbrev Key := Fin 48 → Fin 256
abbrev Str := Fin 256 → Fin 256
variable {X Y Q A Q' A' α β τ : Type} {R : Reg X Y}

/-- A family of classical programs with at most k reads, for answers that meet ok. -/
inductive VP (ok : A → Prop) : Nat → (Sb → Prog Q A α) → Prop
  | ret {k} (x : α) : VP ok k fun _ => .ret x
  | ask {k} (q : Q) {f : Sb → A → Prog Q A α} : (∀ a, ok a → VP ok k (f · a)) → VP ok k fun sb => .ask q (f sb)
  | coin {k} {β : Type} (d : Dist β) {f : Sb → β → Prog Q A α} : (∀ b, d.Supp b → VP ok k (f · b)) → VP ok k fun sb => .coin d (f sb)
  | read {k} (c : Key) {F : Sb → Prog Q A α} : (∀ s, VP ok k fun sb => F (setAt sb c s)) → VP ok (k + 1) F
  | more {k k'} {F : Sb → Prog Q A α} : VP ok k' F → k' ≤ k → VP ok k F
/-- The same for algorithms. The rule same holds only if sm does. -/
inductive W (ok : A → Prop) (sm : Prop) : Nat → (Sb → QP R Q A α) → Prop
  | ret {k} (x : α) : W ok sm k fun _ => .ret x
  | ask {k} (q : Q) {f : Sb → A → QP R Q A α} : (∀ a, ok a → W ok sm k (f · a)) → W ok sm k fun sb => .ask q (f sb)
  | coin {k} {β : Type} (d : Dist β) {f : Sb → β → QP R Q A α} : (∀ b, d.Supp b → W ok sm k (f · b)) →
      W ok sm k fun sb => .coin d (f sb)
  | meas {k} {β : Type} (I : Ins R β) {f : Sb → β → QP R Q A α} : (∀ o, W ok sm k (f · o)) → W ok sm k fun sb => .meas I (f sb)
  | qry {k} (u : Table X Y) {f : Sb → QP R Q A α} : W ok sm k f → W ok sm k fun sb => .qry u (f sb)
  | read {k} (c : Key) {F : Sb → QP R Q A α} : (∀ s, W ok sm k fun sb => F (setAt sb c s)) → W ok sm (k + 1) F
  | call {k} (at' : R.B → Key) (σ : Str → R.B → R.B) {f : Sb → QP R Q A α} : (∀ s b, at' (σ s b) = at' b ∧ σ s (σ s b) = b) →
      W ok sm k f → W ok sm (k + 1) fun sb => .meas (perm fun b => σ (sb (at' b)) b) fun _ => f sb
  | more {k k'} {F : Sb → QP R Q A α} : W ok sm k' F → k' ≤ k → W ok sm k F
  | same {k} {F F' : Sb → QP R Q A α} : sm → W ok sm k F' → (∀ sb, Same (F sb) (F' sb)) → W ok sm k F
/-- Results meet p, for answers that meet ok. -/
def RetsK (ok : A → Prop) (p : α → Prop) : Prog Q A α → Prop
  | .ret x => p x
  | .ask _ k => ∀ a, ok a → RetsK ok p (k a)
  | .coin d k => ∀ b, d.Supp b → RetsK ok p (k b)
/-- Coins only. -/
def NoAsk : Prog Q A α → Prop
  | .ret _ => True
  | .ask .. => False
  | .coin _ k => ∀ b, NoAsk (k b)
def PE (P P' : Prog Q A α) : Prop := (∀ (σ : Type) (st : Step σ Q A) s g, (P.run st s).E g = (P'.run st s).E g) ∧ NoAsk P'
theorem E_pos {d : Dist α} {f : α → Rat} {b : α} (hb : d.Supp b) (hf : ∀ x, 0 ≤ f x) (p : 0 < f b) : 0 < d.E f := by
  obtain ⟨w, hw, wp⟩ := hb
  have a := le_lsum_of_mem (f := fun z : α × Rat => z.2 * f z.1) (fun z hz => Rat.mul_nonneg (d.nn z hz) (hf _)) hw
  have c : 0 < w * f b := Rat.mul_pos wp p
  exact Rat.not_le.1 fun n => Rat.not_le.2 c (Rat.le_trans a n)
theorem one_nonneg (p : Prop) : (0 : Rat) ≤ if p then 1 else 0 := by split <;> decide +kernel
theorem supp_of_pos {d : Dist α} {y : α} (h : 0 < d.E fun z => if z = y then 1 else 0) : d.Supp y :=
  byContradiction fun n => Rat.not_le.2 h (E_le_const d Rat.le_refl fun z hz => by
    exact le_of_eq' (if_neg fun e : z = y => n (e ▸ hz)))
/-- The weight of the result a, for a program without queries. -/
noncomputable def wt (P : Prog Q A α) (a : α) : Rat :=
  (P.run (fun (_ : Unit) _ => Dist.zero) ()).E fun r => if r.1 = a then 1 else 0
theorem wt_coin (d : Dist β) (k : β → Prog Q A α) (a : α) : wt (.coin d k) a = d.E fun b => wt (k b) a := by
  simp only [wt, Prog.run, E_bind]
theorem bud_fore {P : Prog Q A α} {K : α → QP R Q A β} {c cq n a} (h : ((QP.ofProg P).bind K).Budget c cq n) (p : 0 < wt P a) :
    (K a).Budget c cq n := by
  induction P with
  | ret x =>
    simp only [wt, Prog.run, E_pure] at p
    by_cases e : x = a
    · exact e ▸ h
    · rw [if_neg e] at p; exact absurd p (by decide +kernel)
  | ask q g ih =>
    simp only [wt, Prog.run, E_bind, E_zero_dist] at p
    exact absurd p (by decide +kernel)
  | coin d g ih =>
    rw [wt_coin] at p
    exact byContradiction fun x => Rat.not_le.2 p (E_le_const d Rat.le_refl fun b hb => Rat.not_lt.1 fun z => x (ih b (h b hb) z))
theorem bud_back {P : Prog Q A α} {K : α → QP R Q A β} {c cq n} (hn : NoAsk P) (h : ∀ a, 0 < wt P a → (K a).Budget c cq n) :
    ((QP.ofProg P).bind K).Budget c cq n := by
  induction P with
  | ret x => exact h x (by simp only [wt, Prog.run, E_pure, if_true]; decide +kernel)
  | ask q g ih => exact hn.elim
  | coin d g ih =>
    exact fun b hb => ih b (hn b) fun a p => h a (by
      rw [wt_coin]; exact E_pos hb (fun _ => E_nonneg _ fun _ => one_nonneg _) p)
abbrev any : A → Prop := fun _ => True
def sb0 : Sb := fun _ _ => 0

variable {ok : A → Prop} {ok' : A' → Prop} {k m n : Nat}
theorem uses_of {F : Sb → QP R X Y α} (h : W any True k F) : Uses k F := by
  induction h with
  | ret x => exact .ret x
  | ask q _ ih => exact .ask q fun a => ih a trivial
  | coin d _ ih => exact .coin d ih
  | meas I _ ih => exact .meas I ih
  | qry u _ ih => exact .qry u ih
  | read c _ ih => exact .read c ih
  | call a σ h _ ih => exact .call a σ h ih
  | more _ h ih => exact .same ih h fun _ => ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ b => b⟩
  | same _ _ h ih => exact .same ih (Nat.le_refl _) h
theorem set_set (sb : Sb) (c c' : Key) (s s' : Str) (h : c' ≠ c) :
    setAt (setAt sb c' s') c s = setAt (setAt sb c s) c' s' := funext fun z => by
  unfold setAt
  by_cases a : z = c
  · rw [if_pos a, if_neg (a ▸ h.symm), if_pos a]
  · rw [if_neg a]; split <;> rfl
theorem retsK_of {p : α → Prop} {P : Prog Q A α} (h : Rets p P) : RetsK ok p P := by
  induction P with
  | ret x => exact h
  | ask q f ih => exact fun a _ => ih a (h a)
  | coin d f ih => exact fun b hb => ih b (h b hb)
theorem retsK_true (P : Prog Q A α) : RetsK ok (fun _ => True) P := by
  induction P with
  | ret x => trivial
  | ask q f ih => exact fun a _ => ih a
  | coin d f ih => exact fun b _ => ih b
theorem VP.set {F : Sb → Prog Q A α} (h : VP ok k F) (c : Key) (s : Str) : VP ok k fun sb => F (setAt sb c s) := by
  induction h with
  | ret x => exact .ret x
  | ask q _ ih => exact .ask q ih
  | coin d _ ih => exact .coin d ih
  | more _ h ih => exact .more ih h
  | read c' h ih =>
    by_cases e : c' = c
    · subst e; exact .more (h s) (Nat.le_succ _)
    · exact .read c' fun s' => by simpa only [set_set _ c c' s s' e] using ih s'
theorem VP.const (P : Prog Q A α) : VP ok k fun _ => P := by
  induction P with
  | ret x => exact .ret x
  | ask q f ih => exact .ask q fun a _ => ih a
  | coin d f ih => exact .coin d fun b _ => ih b
theorem VP.of_eq {F : Sb → Prog Q A α} (h : ∀ sb, F sb = F sb0) : VP ok k F := by
  rw [show F = fun _ => F sb0 from funext h]; exact .const _
/-- A family that depends on the entries at l alone. -/
theorem VP.loc (l : List Key) {F : Sb → Prog Q A α} (h : ∀ sb sb' : Sb, (∀ c ∈ l, sb c = sb' c) → F sb = F sb') (hl : l.length ≤ k) :
    VP ok k F := by
  refine .more ?_ hl
  clear hl
  induction l generalizing F with
  | nil => exact .of_eq fun sb => h _ _ fun _ m => nomatch m
  | cons c l ih =>
    refine .read c fun s => ih fun sb sb' e => h _ _ fun z hz => ?_
    unfold setAt
    split
    · rfl
    · next a => exact e z ((List.mem_cons.1 hz).resolve_left a)
theorem VP.bindK {p : α → Prop} {P : Sb → Prog Q A α} {K : Sb → α → Prog Q A β} (h : VP ok m P) (hp : ∀ sb, RetsK ok p (P sb))
    (hK : ∀ a, p a → VP ok n (K · a)) : VP ok (m + n) fun sb => (P sb).bind (K sb) := by
  induction h generalizing K with
  | ret x => exact .more (hK x (hp sb0)) (by omega)
  | ask q _ ih => exact .ask q fun a ha => ih a ha (fun sb => hp sb a ha) hK
  | coin d _ ih => exact .coin d fun b hb => ih b hb (fun sb => hp sb b hb) hK
  | more _ h ih => exact .more (ih hp hK) (by omega)
  | read c _ ih => exact .more (.read c fun s => ih s (fun _ => hp _) fun a ha => (hK a ha).set c s) (by omega)
theorem VP.bind {P : Sb → Prog Q A α} {K : Sb → α → Prog Q A β} (h : VP ok m P) (hK : ∀ a, VP ok n (K · a)) :
    VP ok (m + n) fun sb => (P sb).bind (K sb) := h.bindK (fun _ => retsK_true _) fun a _ => hK a
/-- A first part that reads nothing. -/
theorem VP.after (P : Prog Q A α) {K : Sb → α → Prog Q A β} (hK : ∀ a, VP ok n (K · a)) : VP ok n fun sb => P.bind (K sb) :=
  .more ((VP.const (k := 0) P).bind hK) (by omega)
theorem VP.map {P : Sb → Prog Q A α} (h : VP ok m P) (g : α → β) : VP ok m fun sb => (P sb).map g :=
  h.bind (n := 0) fun a => .ret (g a)
/-- Under a wrapper that reads nothing. -/
theorem VP.via {U : Sb → Prog Q A α} (h : VP any m U) (f : τ → Q → Prog Q' A' (A × τ)) (t : τ) :
    VP ok' m fun sb => (U sb).via f t := by
  induction h generalizing t with
  | ret x => exact .ret (x, t)
  | ask q _ ih => exact VP.after (f t q) fun r => ih r.1 trivial r.2
  | coin d _ ih => exact .coin d fun b hb => ih b hb t
  | more _ h ih => exact .more (ih t) h
  | read c _ ih => exact .read c fun s => ih s t
end MlDsa.Quant.Cnt
