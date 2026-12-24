import Frm.SumMain
import Frm.RunMore
namespace Frm.Sum
open Skel Skel.Prog Comp Classical

section paid
variable {Q Y Q' Y' α β τ : Type} {c : Q → Nat}
/-- Along every path the calls are paid from the credit n, and the result meets R with the credit that is left. -/
def Paid (c : Q → Nat) : Prog Q Y α → Nat → (α → Nat → Prop) → Prop
  | .ret x, n, R => ∃ m, m ≤ n ∧ R x m
  | .ask q k, n, R => c q ≤ n ∧ ∀ a, Paid c (k a) (n - c q) R
  | .coin d k, n, R => ∀ b, d.Supp b → Paid c (k b) n R
theorem Paid.frame {P : Prog Q Y α} {n n' R} {R' : α → Nat → Prop} (h : Paid c P n R) (m : Nat) (hn : n + m ≤ n')
    (hR : ∀ x k, k ≤ n → R x k → R' x (k + m)) : Paid c P n' R' := by
  induction P generalizing n n' with
  | ret x => obtain ⟨k, a, b⟩ := h; exact ⟨k + m, by omega, hR x k a b⟩
  | ask q k ih =>
    have := h.1
    exact ⟨by omega, fun a => ih a (h.2 a) (by omega) fun x j hj => hR x j (by omega)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb) hn hR
theorem Paid.bind {P : Prog Q Y α} {n R} {f : α → Prog Q Y β} {R' : β → Nat → Prop} (h : Paid c P n R)
    (hf : ∀ x m, R x m → Paid c (f x) m R') : Paid c (P.bind f) n R' := by
  induction P generalizing n with
  | ret x => obtain ⟨k, a, b⟩ := h; exact (hf x k b).frame 0 a fun _ _ _ z => z
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem Paid.map {P : Prog Q Y α} {n} {f : α → β} {R' : β → Nat → Prop} (h : Paid c P n fun x => R' (f x)) :
    Paid c (P.map f) n R' := h.bind fun _ m z => ⟨m, Nat.le_refl _, z⟩
theorem Paid.budget {P : Prog Q Y α} {n R} (h : Paid c P n R) : Budget c P n := by
  induction P generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem paid_of {P : Prog Q Y α} {k n : Nat} {R : α → Nat → Prop} (h : Budget c P k) (m : Nat) (hn : k + m ≤ n) (hR : ∀ x, R x m) :
    Paid c P n R := by
  induction P generalizing k n with
  | ret x => exact ⟨m, by omega, hR x⟩
  | ask q f ih => have := h.1; exact ⟨by omega, fun a => ih a (h.2 a) (by omega)⟩
  | coin d f ih => exact fun b hb => ih b (h b hb) hn
theorem paid_fail {n} {R : α → Nat → Prop} : Paid c (Prog.fail : Prog Q Y α) n R := fun b => b.elim
theorem paid_inR {c : Q' ⊕ Q → Nat} {P : Prog Q Y α} {n R} (h : Paid (fun q => c (.inr q)) P n R) :
    Paid c (inR P : Prog (Q' ⊕ Q) (Y' ⊕ Y) α) n R := by
  induction P generalizing n with
  | ret x => exact h
  | ask q k ih =>
    unfold inR
    refine ⟨h.1, fun a => ?_⟩
    cases a with
    | inr y => exact ih y (h.2 y)
    | inl _ => exact paid_fail
  | coin d k ih => exact fun b hb => ih b (h b hb)
/-- Each call q brings the credit c' q, and the state t keeps the credit that I names. -/
def Owes (impl : τ → Q' → Prog Q Y (Y' × τ)) (I : τ → Nat → Prop) (c' : Q' → Nat) (c : Q → Nat) : Prop :=
  ∀ t q n, I t n → Paid c (impl t q) (n + c' q) fun r => I r.2
theorem Paid.via {impl : τ → Q' → Prog Q Y (Y' × τ)} {I c'} (hi : Owes impl I c' c) {P : Prog Q' Y' α} {n R} (h : Paid c' P n R)
    {t m} (ht : I t m) : Paid c (P.via impl t) (n + m) fun r k => ∃ k₁ k₂, k₁ + k₂ ≤ k ∧ R r.1 k₁ ∧ I r.2 k₂ := by
  induction P generalizing n t m with
  | ret x => obtain ⟨k, a, b⟩ := h; exact ⟨k + m, by omega, k, m, Nat.le_refl _, b, ht⟩
  | ask q k ih =>
    have := h.1
    refine ((hi t q m ht).frame (n - c' q) (by omega) (R' := fun r j => ∃ j', j' + (n - c' q) = j ∧ I r.2 j')
      fun _ j _ z => ⟨j, rfl, z⟩).bind fun r j ⟨j', e, z⟩ => ?_
    exact (ih r.1 (h.2 r.1) z).frame 0 (by omega) fun _ _ _ z => z
  | coin d k ih => exact fun b hb => ih b (h b hb) ht
variable {H B A C A' C' A'' C'' : Type}
theorem owes_of {S : Simu A' C' A C} {c' : A' → Nat} {c : A → Nat} (h : S.Cost c' c) : Owes S.step (fun _ _ => True) c' c :=
  fun t q n _ => paid_of (h t q) n (by omega) fun _ => trivial
theorem Owes.comp {S : Simu A'' C'' A' C'} {S₂ : Simu A' C' A C} {I I₂ c'' c'} {c : A → Nat} (h : Owes S.step I c'' c')
    (h₂ : Owes S₂.step I₂ c' c) : Owes (S.comp S₂).step (fun t n => ∃ k₁ k₂, k₁ + k₂ ≤ n ∧ I t.1 k₁ ∧ I₂ t.2 k₂) c'' c :=
  fun t q _ ⟨_, _, e, a, b⟩ => Paid.map (((h t.1 q _ a).via h₂ b).frame 0 (by omega) fun _ _ _ z => z)
theorem Owes.absorb {S : Simu A' C' A C} {I} {c' : H ⊕ A' → Nat} {c : H ⊕ A → Nat}
    (h : Owes S.step I (fun a => c' (.inr a)) fun a => c (.inr a)) (h0 : I S.t0 0) (hh : ∀ x, c (.inl x) ≤ c' (.inl x))
    {T : Prog (H ⊕ A') (B ⊕ C') α} {n : Nat} (hT : Budget c' T n) : Budget c (S.absorb T) n :=
  budget_map (Paid.budget (n := n + 0) (Paid.via (I := I) (fun t q m z => match q with
    | .inl x => Paid.map (paid_of (budget_inL (budget_call (fun q => c (.inl q)) x)) m (by have := hh x; omega) fun _ => z)
    | .inr a => Paid.map (paid_inR (h t a m z))) (paid_of hT 0 (Nat.le_refl _) (R := fun _ _ => True) fun _ => trivial) h0)) _
end paid

variable {Pt Pb In Sl X O HX HY A C A' C' : Type} {Γ : Prg Pt Pb In Sl X O HX HY} {L : Nat} (kind : Nat → Kind) (h b o : Nat) (c : A → Nat)
/-- u for a bind or a report, h for a call of H, and c for the calls at the source. -/
def tCost (h u : Nat) (c : A → Nat) : TI Pt In Sl O HX A → Nat
  | .inr (.inr _) => h | .inr (.inl a) => c a | .inl (.bind ..) => u | .inl (.ext ..) => u | _ => 0
def OpnI (o : Nat) (t : FSt Pt Pb In Sl X O) (n : Nat) : Prop :=
  ∃ l : List Sl, o * l.length ≤ n ∧ ∀ a, t.ln a ≠ none → t.tv a = none → a ∈ l
theorem truth_paid {t : FSt Pt Pb In Sl X O} {n a} (m) (ok : Bool) (I : OpnI o t n) (ha : t.ln a ≠ none) :
    Paid (iCost h b o c) (if ok then truth t a m else .ret (Γ.o0, t) : EP Pt Pb In Sl O HX HY A C _) n
      fun r k => OpnI o r.2 k ∧ r.2.ln = t.ln := by
  split
  · unfold truth; split
    · exact ⟨n, Nat.le_refl _, I, rfl⟩
    · next e =>
      obtain ⟨l, h1, h2⟩ := I
      have m := h2 a ha e
      have len := List.length_erase_of_mem m
      have pos := List.length_pos_of_mem m
      have ar : o * (l.erase a).length + o = o * l.length := by rw [len, ← Nat.mul_succ]; congr 1; omega
      refine ⟨by simp only [iCost]; omega, fun y => ?_⟩
      dsimp only; split
      · refine ⟨_, Nat.le_refl _, ⟨l.erase a, by simp only [iCost]; omega, fun a' z w => ?_⟩, rfl⟩
        by_cases k : a' = a
        · subst k; simp [put_self] at w
        · exact (List.mem_erase_of_ne k).2 (h2 a' z ((put_ne _ _ k).symm.trans w))
      · exact paid_fail
  · exact ⟨n, Nat.le_refl _, I, rfl⟩
theorem next_budget (hL : Γ.Calls L) (a p m vs) :
    Budget (iCost h b o c) (inR (inR (Γ.next a p m vs).prog) : EP Pt Pb In Sl O HX HY A C _) (h * L) :=
  budget_inR (budget_inR (by simpa [iCost] using (hL a p m vs).scale h))
theorem OpnI.push {t : FSt Pt Pb In Sl X O} {n} (I : OpnI o t n) (a l) :
    OpnI o ({ t with ln := put t.ln a l, tv := put t.tv a none } : FSt Pt Pb In Sl X O) (n + o) := by
  obtain ⟨l', h1, h2⟩ := I
  refine ⟨a :: l', by rw [List.length_cons, Nat.mul_succ]; omega, fun a' z w => ?_⟩
  by_cases k : a' = a
  · exact k ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h2 a' (fun e => z ((put_ne _ _ k).trans e)) ((put_ne _ _ k).symm.trans w))
theorem simT_owes (hL : Γ.Calls L) (d : Dist O) :
    Owes (simT Γ kind d A C).step (OpnI o) (tCost h (h * L + (b + o)) c) (iCost h b o c) := fun t q n I => by
  rcases q with (_ | ⟨i, g⟩ | ⟨a, m⟩ | a | ⟨a, v⟩) | x
  · exact ⟨Nat.zero_le _, fun _ => ⟨n, Nat.le_refl _, I⟩⟩
  · refine ⟨Nat.zero_le _, fun y => ?_⟩
    dsimp only; split <;> exact ⟨n, Nat.le_refl _, I⟩
  · refine ⟨by simp only [iCost, tCost]; omega, fun y => ?_⟩
    dsimp only; split
    · exact Paid.map (paid_of (next_budget h b o c hL ..) (n + o) (by simp only [iCost, tCost]; omega) fun _ => I.push ..)
    · exact paid_fail
    · exact ⟨n, by simp only [iCost, tCost]; omega, I⟩
  · simp only [simT]; split
    · next l e =>
      split
      · refine (truth_paid h b o c l.m l.ok I (by rw [e]; nofun)).bind fun r k ⟨⟨l', h1, h2⟩, z⟩ _ _ => ⟨k, Nat.le_refl _, l', h1, fun a' y => h2 a' ?_⟩
        by_cases w : a' = a
        · rw [w, z, e]; nofun
        · exact fun u => y ((put_ne _ _ w).trans u)
      · exact ⟨n, Nat.le_refl _, I⟩
    · exact ⟨n, Nat.le_refl _, I⟩
  · simp only [simT]; split
    · next l p e _ =>
      split
      · refine ((truth_paid h b o c l.m l.ok I (by rw [e]; nofun)).frame (h * L + (b + o)) (Nat.le_refl _)
          (R' := fun r k => ∃ j, j + (h * L + (b + o)) = k ∧ OpnI o r.2 j) fun _ k _ z => ⟨k, rfl, z.1⟩).bind fun r k ⟨j, e, z⟩ => ?_
        exact Paid.map (paid_of (next_budget h b o c hL ..) (j + o) (by omega) fun _ => z.push ..)
      · exact ⟨n, Nat.le_add_right _ _, I⟩
    · exact ⟨n, Nat.le_add_right _ _, I⟩
  · refine ⟨by cases x <;> exact Nat.le_add_left _ _, fun _ => ⟨n, by cases x <;> simp [iCost, tCost], I⟩⟩

/-- The number of steps that the simulator has passed on for slot a, and that a party has begun. -/
def passed (t : SSt Pt Pb In Sl X O) (a : Sl) : Nat := match t.len a with | some k => k + 1 | none => 0
def lvl : Ph Pt Pb In X O → Nat | .at _ _ _ cl _ => cl.length + 1 | _ => 0
def StepI (u : Nat) (t : SSt Pt Pb In Sl X O) (n : Nat) : Prop := ∃ l : List Sl, u * l.length ≤ n ∧
  (∀ e ∈ t.log, e.2.chk.length + 1 ≤ passed t e.2.r.lab.1 + l.count e.2.r.lab.1) ∧ ∀ j a, lvl (t.ph j a) ≤ passed t a + l.count a
theorem take_out (a : Sl) : ∀ (j : Nat) (l : List Sl), j ≤ l.count a →
    ∃ l' : List Sl, l'.length + j = l.length ∧ l'.count a + j = l.count a ∧ ∀ b, b ≠ a → l'.count b = l.count b
  | 0, l, _ => ⟨l, rfl, rfl, fun _ _ => rfl⟩
  | j + 1, l, k => by
    obtain ⟨l', h1, h2, h3⟩ := take_out a j l (by omega)
    have m : a ∈ l' := List.count_pos_iff.1 (by omega)
    have := List.length_erase_of_mem m
    have := List.length_pos_of_mem m
    have := List.count_erase_self (a := a) (l := l')
    exact ⟨l'.erase a, by omega, by omega, fun b z => (List.count_erase_of_ne z).trans (h3 b z)⟩
variable (u : Nat)
theorem opnT_budget (a : Sl) : Budget (tCost h u c) (opnT a : TP Pt Pb In Sl O HX HY A C _) 0 :=
  budget_ask0 rfl fun y => by split; trivial; exact budget_fail _ _
theorem sync_budget (a : Sl) : ∀ l k res, Budget (tCost h u c) (sync a l k res : TP Pt Pb In Sl O HX HY A C _) (u * l.length)
  | [], _, _ => trivial
  | v :: l, k, res => by
    refine (Prog.Budget.bind (opnT_budget h c u a) (m := u * (v :: l).length) fun _ => ?_).mono (by omega)
    exact ⟨by simp [tCost, Nat.mul_succ], fun _ => (sync_budget a l _ _).mono (by simp [tCost, Nat.mul_succ])⟩
theorem look_paid {t : SSt Pt Pb In Sl X O} {n i x} (I : StepI u t n) (m : (i, x) ∈ t.log) :
    Paid (tCost h u c) (lookS t x : TP Pt Pb In Sl O HX HY A C _) n fun r => StepI u r.2 := by
  simp only [lookS]; split
  · exact ⟨n, Nat.le_refl _, I⟩
  next k =>
  obtain ⟨l, h1, h2, h3⟩ := I
  have e : ∃ j z, passed t x.r.lab.1 + j = x.chk.length + 1 ∧ j = z + ((vals x.chk).drop ((t.len x.r.lab.1).getD 0)).length ∧
      Budget (tCost h u c) (bindT (t.len x.r.lab.1).isSome x.r.lab.1 x.r.lab.2.1 : TP Pt Pb In Sl O HX HY A C _) (u * z) := by
    unfold passed; revert k
    cases t.len x.r.lab.1 with
    | none => exact fun _ => ⟨_, 1, Nat.zero_add _, by simp [vals]; omega, by simp [tCost], fun _ => trivial⟩
    | some y => exact fun k => ⟨x.chk.length - y, 0, by simp at k ⊢; omega, by simp [vals], trivial⟩
  obtain ⟨j, z, e1, e2, e3⟩ := e
  obtain ⟨l', a1, a2, a3⟩ := take_out x.r.lab.1 j l (by have := h2 _ m; dsimp only at this; omega)
  have ar : u * l'.length + (u * z + u * ((vals x.chk).drop ((t.len x.r.lab.1).getD 0)).length) = u * l.length := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← e2, a1]
  refine (paid_of e3 (n - u * z) (by omega) (R := fun _ k => k = n - u * z) fun _ => rfl).bind fun _ _ e => ?_
  subst e
  refine (paid_of (sync_budget h c u ..) (u * l'.length) (by omega) (R := fun _ k => k = u * l'.length) fun _ => rfl).bind fun res _ e => ?_
  subst e
  have up : ∀ a v, v ≤ passed t a + l.count a → v ≤ passed
      ({ t with len := put t.len x.r.lab.1 (some x.chk.length), res := put t.res x.r.lab.1 res } : SSt Pt Pb In Sl X O) a + l'.count a :=
    fun a v hv => by
      by_cases w : a = x.r.lab.1
      · subst w; simp only [passed, put_self] at e1 hv ⊢; omega
      · simp only [passed, put_ne _ _ w, a3 a w] at hv ⊢; exact hv
  exact Paid.map (paid_of (opnT_budget h c u _) _ (Nat.le_of_eq (Nat.zero_add _)) fun _ =>
    ⟨l', Nat.le_refl _, fun y hy => up _ _ (h2 y hy), fun j a => up _ _ (h3 j a)⟩)

def slotOf : Act Sl In O → Sl | .begin a _ => a | .report a _ => a
/-- Calls of H cost h. A request that is not on slot a with at most v claims costs w. -/
noncomputable def pCost (h w : Nat) (a : Sl) (v : Nat) : SH' Pt In Sl X O HX → Nat
  | .inr _ => h | .inl (.inr (_, x)) => if x.r.lab.1 = a ∧ x.chk.length ≤ v then 0 else w | _ => 0
theorem infos_budget (w a v) (i : Pt) : ∀ l, Budget (pCost h w a v) (infos i l : SP' Pt Pb In Sl X O HX HY _) 0
  | [] => trivial
  | _ :: l => budget_ask0 rfl fun y => by
    split
    · exact budget_map (infos_budget w a v i l) _
    · trivial
theorem advance_paid (hL : Γ.Calls L) (w i a p W m cl) :
    Paid (pCost h w a cl.length) (advance Γ kind i a p W m cl) (h * L) fun y _ => lvl y ≤ cl.length + 1 :=
  (paid_of (budget_inR (by simpa [pCost] using (hL a p m _).scale h)) 0 (Nat.le_refl _) (R := fun _ _ => True) fun _ => trivial).bind
    fun y k _ => by
      cases y with
      | none => exact ⟨k, Nat.le_refl _, Nat.zero_le _⟩
      | some φ =>
        dsimp only; split
        · exact ⟨k, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨by simp [pCost, req], fun _ => ⟨_, Nat.le_refl _, Nat.le_refl _⟩⟩
theorem party_paid (hL : Γ.Calls L) (w ok i) (s : PS Pt Pb In Sl X O) (x) :
    Paid (pCost h w (slotOf x) (lvl (s.ph (slotOf x)))) (party Γ kind ok i s x) (h * L)
      fun y _ => lvl (y.ph (slotOf x)) ≤ lvl (s.ph (slotOf x)) + 1 ∧ ∀ a, a ≠ slotOf x → y.ph a = s.ph a := by
  have same : ∀ n, Paid (pCost h w (slotOf x) (lvl (s.ph (slotOf x)))) (.ret s : SP' Pt Pb In Sl X O HX HY _) n
      fun y _ => lvl (y.ph (slotOf x)) ≤ lvl (s.ph (slotOf x)) + 1 ∧ ∀ a, a ≠ slotOf x → y.ph a = s.ph a :=
    fun n => ⟨n, Nat.le_refl _, Nat.le_succ _, fun _ _ => rfl⟩
  cases x with
  | begin a m =>
    simp only [party, slotOf] at same ⊢; split
    · next e =>
      refine (paid_of (infos_budget h w ..) (h * L) (by omega) (R := fun _ k => k = h * L) fun _ => rfl).bind fun y _ k => ?_
      subst k
      split
      · split
        · rw [e]
          exact Paid.map ((advance_paid kind h hL w i a _ _ m []).frame 0 (Nat.le_refl _) fun y _ _ z =>
            ⟨by dsimp only; rw [put_self]; exact z, fun _ k => put_ne _ _ k⟩)
        · exact same _
      · exact same _
    · exact same _
  | report a v =>
    simp only [party, slotOf] at same ⊢; split
    · next p W m cl φ e =>
      have := advance_paid kind h hL w i a p W m (cl ++ [(φ, v)])
      rw [List.length_append] at this
      rw [e]
      exact Paid.map (this.frame 0 (Nat.le_refl _) fun y _ _ z => ⟨by dsimp only; rw [put_self]; exact z, fun _ k => put_ne _ _ k⟩)
    · exact same _
theorem hold_budget (i : Pt) (g : Nat) : Budget (tCost h u c) (hold i g : TP Pt Pb In Sl O HX HY A C _) 0 :=
  budget_ask0 rfl fun a => by split; trivial; exact budget_fail _ _
theorem holdAll_budget (i : Pt) : ∀ l, Budget (tCost h u c) (holdAll i l : TP Pt Pb In Sl O HX HY A C _) 0
  | [] => trivial
  | g :: l => Prog.Budget.bind (m := 0) (hold_budget h c u i g) fun x => by
    split
    · exact holdAll_budget i l
    · trivial
variable (P : Pol Pt) (B : BoxPar Pt X O) (Q' : GReq Pt (Lab Sl In) X O → Prop)
theorem impl_owes (w a v) (t0 : GLog Pt In Sl X O) : Owes (impl (Pb := Pb) (HX := HX) (HY := HY) (C := C) B Q')
    (fun t n => w ≤ n ∨ ∀ e ∈ t, e ∈ t0 ∨ (e.2.r.lab.1 = a ∧ e.2.chk.length ≤ v)) (pCost h w a v) (tCost h u c) := fun t q n I => by
  rcases q with ((⟨i, g⟩ | _ | _) | ⟨i, x⟩) | x
  · exact Paid.map (paid_of (hold_budget h c u i g) n (by omega) fun _ => I)
  · exact paid_fail
  · exact paid_fail
  · simp only [impl]; split
    · refine Paid.map (paid_of (holdAll_budget h c u i _) _ (Nat.le_of_eq (Nat.zero_add _)) fun y => ?_)
      simp only [pCost]; split
      · next k =>
        refine I.imp id fun z e m => ?_
        split at m
        · exact (List.mem_cons.1 m).elim (fun r => .inr (r ▸ k)) (z e)
        · exact z e m
      · exact .inl (Nat.le_add_left _ _)
    · exact ⟨n, Nat.le_add_right _ _, I⟩
  · exact Paid.map (paid_of (budget_inR (budget_inR (budget_call (fun _ => h) x))) n (by simp only [pCost]; omega) fun _ => I)
/-- k for an activation of a party, h for a call of H, c at the source, and nothing at the resource for sums. -/
def aCost {N : Type} (h k : Nat) (c : A → Nat) : (Pt × Act Sl In O) ⊕ ((N ⊕ A) ⊕ HX) → Nat :=
  Sum.elim (fun _ => k) (Sum.elim (Sum.elim (fun _ => 0) c) fun _ => h)
theorem simS_owes (hL : Γ.Calls L) : Owes (simS Γ kind P B Q' A C).step (StepI u) (aCost h (h * L + u) c) (tCost h u c) := fun t q n I => by
  rcases q with ⟨i, x⟩ | (((_ | _) | (_ | x)) | a) | x
  · simp only [simS]; split
    · exact ⟨n, Nat.le_add_right _ _, I⟩
    refine ⟨Nat.zero_le _, fun y => ?_⟩
    dsimp only; split
    · next ap =>
      refine Paid.map (((party_paid kind h hL (h * L + 1) P.ok i ⟨ap, t.ph i⟩ x).via (impl_owes h c u B Q' _ _ _ t.log) (m := 0)
        (.inr fun _ m => .inl m)).frame (n + u) (by simp only [aCost, tCost, Sum.elim_inl]; omega) fun r k hk ⟨_, k₂, e, ⟨p1, p2⟩, lg⟩ => ?_)
      obtain ⟨l, h1, h2, h3⟩ := I
      have lg := lg.resolve_left (by omega)
      have cnt : ∀ a, l.count a ≤ (slotOf x :: l).count a := fun a => by rw [List.count_cons]; omega
      have own := h3 i (slotOf x)
      refine ⟨slotOf x :: l, by rw [List.length_cons, Nat.mul_succ]; omega, fun e m => ?_, fun j a => ?_⟩
      · show _ ≤ passed t _ + _
        rcases lg e m with m | ⟨m1, m2⟩
        · have := h2 e m; have := cnt e.2.r.lab.1; omega
        · rw [m1, List.count_cons_self]; dsimp only at m2; omega
      · show lvl (put t.ph i r.1.ph j a) ≤ passed t _ + _
        have := h3 j a; have := cnt a
        by_cases w : j = i
        · subst w; rw [put_self]
          by_cases w' : a = slotOf x
          · subst w'; rw [List.count_cons_self]; dsimp only at p1; omega
          · rw [p2 a w']; dsimp only; omega
        · rw [put_ne _ _ w]; omega
    · exact paid_fail
  · exact ⟨n, Nat.le_refl _, I⟩
  · exact ⟨n, Nat.le_refl _, I⟩
  · exact ⟨n, Nat.le_refl _, I⟩
  · simp only [simS]; split
    · next k => exact k.1.elim fun _ m => Paid.map (look_paid h c u I m)
    · exact ⟨n, Nat.le_refl _, I⟩
  · exact Paid.map (paid_of (budget_inR (budget_inL (budget_call c a))) n (by simp only [aCost, Sum.elim_inl, Sum.elim_inr]; omega) fun _ => I)
  · exact Paid.map (paid_of (budget_inR (budget_inR (budget_call (fun _ => h) x))) n (by simp only [aCost, Sum.elim_inr]; omega) fun _ => I)

/-- **Calls of the simulator for conditional release**: in all, at most 2 L calls of H, one bind and one opn for each activation
of a party, for every simulator σ of the layer. -/
theorem simAll_budget (hL : Γ.Calls L) (d : Dist O) (σ : Simu A' C' _ _) {H B' α : Type} (cH : H → Nat)
    {T : Prog (H ⊕ ((Pt × Act Sl In O) ⊕ (A' ⊕ HX))) (B' ⊕ (Unit ⊕ (C' ⊕ HY))) α} {n : Nat}
    (hT : Budget (Sum.elim cH (Sum.elim (fun _ => h * L + (h * L + (b + o))) (Sum.elim (fun _ => 0) fun _ => h))) T n) :
    Budget (Sum.elim cH (iCost h b o fun _ : A => 0)) ((simAll (C := C) Γ kind P B Q' d σ).absorb T) n := by
  have cost : ((σ.left HX HY).right (Pt × Act Sl In O) Unit).Cost
      (Sum.elim (fun _ => h * L + (h * L + (b + o))) (Sum.elim (fun _ => 0) fun _ => h)) (aCost h (h * L + (h * L + (b + o))) fun _ => 0) :=
    Simu.Cost.right _ (Simu.Cost.left _ (fun t x => by
      have : (fun a : (BN Pt (Lab Sl In) X O ⊕ GN Pt (Lab Sl In) X O) ⊕ A => Sum.elim (fun _ => 0) (fun _ => 0) a) = fun _ => 0 :=
        funext fun a => by cases a <;> rfl
      exact this ▸ budget_zero _ _) fun _ => Nat.le_refl _) fun _ => Nat.le_refl _
  exact Owes.absorb (c := Sum.elim cH (iCost h b o fun _ : A => 0))
    (c' := Sum.elim cH (Sum.elim (fun _ => h * L + (h * L + (b + o))) (Sum.elim (fun _ => 0) fun _ => h)))
    (((owes_of cost).comp (simS_owes kind h _ _ P B Q' hL)).comp (simT_owes kind h b o _ hL d))
    ⟨0, 0, Nat.le_refl _, ⟨0, 0, Nat.le_refl _, trivial, [], Nat.le_refl _, nofun, fun _ _ => Nat.zero_le _⟩,
      [], Nat.le_refl _, fun _ z => absurd rfl z⟩ (fun _ => Nat.le_refl _) hT

end Frm.Sum
