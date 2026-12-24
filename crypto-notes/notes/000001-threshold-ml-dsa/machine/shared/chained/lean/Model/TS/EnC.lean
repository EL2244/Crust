import Model.TS.SimR
import Model.TR.EnE
import Model.PG.C
namespace E2E.TS.En
set_option linter.unusedSectionVars false
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.PG
open E2E.TR E2E.TR.En
attribute [local irreducible] unifT
variable {K : Kem1} [Tb K] {α β : Type}

def cq (a b : Nat) : SQ K → Nat | .idl _ c => ccL a b c | _ => 0
structure MBL (a b : Nat) (P : α → Prop) (T : M K α) (n : Nat) : Prop where
  out : ∀ x, BI (cq a b) (fun r => P r.1) (T x) n
variable {a b : Nat}
theorem MBL.ret {P : α → Prop} {v : α} {n : Nat} (h : P v) : MBL (K := K) a b P (.ret v) n := ⟨fun _ => h⟩
theorem MBL.fail {P : α → Prop} {n : Nat} : MBL (K := K) a b P .fail n := ⟨fun _ => bi_fail _⟩
theorem MBL.mono {P : α → Prop} {T : M K α} {n m : Nat} (h : MBL a b P T n) (e : n ≤ m) : MBL a b P T m := ⟨fun x => (h.out x).mono e⟩
theorem MBL.bind {P : α → Prop} {P' : β → Prop} {T : M K α} {f : α → M K β} {n m : Nat} (h : MBL a b P T n)
    (hf : ∀ v, P v → MBL a b P' (f v) m) : MBL a b P' (T.bind f) (n + m) := ⟨fun x => BI.bind (h.out x) fun r hr => (hf r.1 hr).out r.2⟩
theorem MBL.then {P' : β → Prop} {T : M K α} {f : α → M K β} {m : Nat} (h : MBL a b ttL T 0) (hf : ∀ v, MBL a b P' (f v) m) :
    MBL a b P' (T.bind f) m := (h.bind fun v _ => hf v).mono (by omega)
theorem MBL.ite {P : α → Prop} {p : Prop} [Decidable p] {T T' : M K α} {n : Nat} (h : p → MBL a b P T n) (h' : ¬ p → MBL a b P T' n) :
    MBL a b P (if p then T else T') n := by
  split
  · exact h ‹_›
  · exact h' ‹_›
theorem MBL.get {P : α → Prop} {k : ISt K → M K α} {n : Nat} (h : ∀ s, MBL a b P (k s) n) : MBL a b P (.get k) n :=
  ⟨fun x => (h x.1).out x⟩
theorem MBL.last {P : α → Prop} {P' : β → Prop} {T : M K α} {f : α → M K β} {n : Nat} (h : MBL a b P T n)
    (hf : ∀ v, P v → MBL a b P' (f v) 0) : MBL a b P' (T.bind f) n := h.bind hf
theorem MBL.seq {P : α → Prop} {P' : β → Prop} {T : M K α} {f : α → M K β} {n k : Nat} (m : Nat) (h : MBL a b P T n)
    (e : n + m ≤ k) (hf : ∀ v, P v → MBL a b P' (f v) m) : MBL a b P' (T.bind f) k := (h.bind hf).mono e
theorem mb_gam (k : GK K) : MBL a b ttL (gam k) 0 := ⟨fun _ => ⟨Nat.le_refl _, fun r => by cases r <;> first | trivial | exact bi_fail _⟩⟩
theorem mb_free (k : GK K) : MBL a b ttL (free k) 0 := ⟨fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩⟩
theorem mb_learn (k : GK K) (v : Big) : MBL a b ttL (learn k v) 0 := ⟨fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩⟩
theorem mb_look (k : GK K) : MBL a b ttL (look' k) 0 := .ite (fun _ => mb_gam k) fun _ => (mb_free k).then fun _ => mb_gam k
theorem mb_idlP {pl} {q : Cmd} {n : Nat} (hq : ccL a b q = n) : MBL (K := K) a b ttL (idlP pl q) n := ⟨fun _ =>
  ⟨Nat.le_of_eq hq, fun r => by cases r <;> first | trivial | exact bi_fail _⟩⟩
theorem mb_idl {q : Cmd} {n : Nat} (hq : ccL a b q = n) : MBL (K := K) a b ttL (idl q) n := (mb_idlP hq).last fun _ _ => .ret trivial
theorem mb_idlMsg {pl} {q : Cmd} (hq : ccL a b q = b) : MBL (K := K) a b ttL (idlMsg pl q) b :=
  (mb_idlP hq).last fun v _ => by split; exact .ret trivial; exact .fail
theorem mb_eachM {f : α → M K β} {n : Nat} (h : ∀ v, MBL a b ttL (f v) n) : ∀ l : List α, MBL a b ttL (eachM f l) (n * l.length)
  | [] => .ret trivial
  | v :: l => ((h v).bind fun _ _ => (mb_eachM h l).last fun _ _ => .ret trivial).mono (by
      rw [List.length_cons, Nat.mul_succ]; omega)
theorem mb_each0 {f : α → M K β} (h : ∀ v, MBL a b ttL (f v) 0) (l : List α) : MBL a b ttL (eachM f l) 0 :=
  (mb_eachM h l).mono (by simp)
theorem locImpl_bud (cd nk cm sh) (x : SB K) (q : BQ K) : BI (cq a b) ttL (locImpl cd nk cm sh x q) (a * hcL q) := by
  have same : ∀ n, BI (cq a b) ttL (.ask (.box x q) fun a => match a with | .res r => .ret r | _ => Prog.fail : Prog (SQ K) (SA K) (BA K × SB K)) n :=
    fun _ => ⟨Nat.zero_le _, fun a => by cases a <;> first | trivial | exact bi_fail _⟩
  have g : ∀ (k : GK K) (f : Big → BA K) n, BI (cq a b) ttL (((gam k).bind fun z => .ret (f z)) x) n := fun k f n =>
    (((mb_gam k).last (P' := ttL) fun _ _ => .ret trivial).out x).mono (Nat.zero_le _)
  have g' : ∀ (k : GK K) (f : Big → BA K) n, BI (cq a b) ttL (((look' k).bind fun z => .ret (f z)) x) n := fun k f n =>
    (((mb_look k).last (P' := ttL) fun _ _ => .ret trivial).out x).mono (Nat.zero_le _)
  unfold locImpl
  split
  · exact (((mb_idl (n := a) rfl).last (P' := ttL) fun v _ => by split; exact .ret trivial; exact .fail).out x).mono (by simp [hcL])
  · exact bi_ite (fun _ => g' ..) fun _ => same _
  · exact bi_ite (fun _ => g' ..) fun _ => same _
  · exact bi_ite (fun _ => same _) fun _ => bi_ite (fun _ => g ..) fun _ => trivial
  · exact same _
theorem mb_loc {cd nk cm} {σ : Sh K} {P : α → Prop} {T : BP K α} {n : Nat} (h : BI hcL P T n) :
    MBL a b P (loc cd nk cm σ T) (a * n) := by
  induction T generalizing n with
  | ret v => exact ⟨fun _ => h⟩
  | coin d k ih => exact ⟨fun x c hc => (ih c (h c hc)).out x⟩
  | ask q k ih =>
    refine ⟨fun x => ?_⟩
    have h1 := h.1
    refine (BI.bind (locImpl_bud cd nk cm σ.shown x q) fun r _ => (ih r.1 (h.2 r.1)).out r.2).mono ?_
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left a (by omega)
theorem mb_loc0 {cd nk cm} {σ : Sh K} {P : α → Prop} {T : BP K α} (h : NHL P T) : MBL a b P (loc cd nk cm σ T) 0 := mb_loc h

end E2E.TS.En
