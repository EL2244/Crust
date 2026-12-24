import Adaptive.GuessDef
import Moulin.QRun
/-! Budgets of the static adversary, and its meaning around a quantum one. -/
namespace Threshold.Moulin.Guess
open Skel Skel.Q Classical
open E2E (Y)
variable {Q σ C τ F α β : Type} {G : Face Q σ C τ} {m : Machine Q σ} {V W : Num → Com} {R : World σ → τ → τ → Prop}

def Face.cost (G : Face Q σ C τ) (f : Cmd Q → Nat) (c : C) : Nat := ((G.cmd c).map f).getD 0
/-- f gives x to queries, y to claims and at least y to other calls, and reads no number of a process. -/
structure Flat (f : Cmd Q → Nat) (x y : Nat) : Prop where
  xof : ∀ p, f (.xof p) = x
  claim : ∀ p e, f (.claim p e) = y
  more : ∀ q, q.isCall = 1 → y ≤ f q
  call : ∀ h h' e a b, f (.call h e a b) = f (.call h' e a b)
  copy : ∀ h h' k, f (.copy h k) = f (.copy h' k)
theorem flat_xof : Flat (Q := Q) Cmd.isXof 1 0 := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => Nat.zero_le _, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem flat_call : Flat (Q := Q) Cmd.isCall 0 1 := ⟨fun _ => rfl, fun _ _ => rfl, fun _ h => Nat.le_of_eq h.symm, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem flat_make : Flat (Q := Q) Cmd.isMake 0 0 := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => Nat.zero_le _, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem flat_run : Flat (Q := Q) Cmd.isKeyRun 0 0 := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => Nat.zero_le _, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem flat_gen : Flat (Q := Q) Cmd.isKeygen 0 0 :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => Nat.zero_le _, fun _ _ _ _ _ => rfl, fun _ _ k => by cases k <;> rfl⟩
theorem lift_bud {c : C → Nat} {up : Cmd Q → C} {x : Nat} (h : ∀ p, c (up (.xof p)) = x) {U : Prog Q Y α} {n : Nat}
    (hU : U.Budget (fun _ => 1) n) : (lift up U).Budget c (x * n) := by
  induction U generalizing n with
  | ret a => trivial
  | coin d k ih => exact fun b hb => ih b (hU b hb)
  | ask p k ih =>
    have : 1 ≤ n := hU.1
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [lift]
    refine ⟨by rw [h, Nat.mul_succ]; omega, fun a => ?_⟩
    cases a with
    | y y => exact (ih y (hU.2 y)).mono (by rw [h, Nat.mul_succ]; simp)
    | seen l => exact fun b _ => b.elim
theorem owner_call {v : World σ} {q : Cmd Q} {p : Id} (h : owner v q = some p ∨ v.actor q = some p) : q.isXof = 0 ∧ q.isCall = 1 := by
  cases q <;> first | exact ⟨rfl, rfl⟩ | exact h.elim nofun nofun
theorem claims_bud {c : C → Nat} {y : Nat} (h : ∀ p e, c (G.up (.claim p e)) = y) (v : World σ) : ∀ l : List Id, (claims G v l).Budget c (y * l.length)
  | [] => trivial
  | x :: l => ⟨by rw [h, List.length_cons, Nat.mul_succ]; omega, fun _ => (claims_bud h v l).mono (by rw [h, List.length_cons, Nat.mul_succ]; omega)⟩
section
variable {A B B' S : Type} {c : C → Nat} {Φ : α → Nat}
/-- On each path, the costs and Φ of the result add up to n at most. -/
def Pays (c : C → Nat) (Φ : α → Nat) : Prog C A α → Nat → Prop
  | .ret x, n => Φ x ≤ n
  | .ask q k, n => c q ≤ n ∧ ∀ a, Pays c Φ (k a) (n - c q)
  | .coin d k, n => ∀ b, d.Supp b → Pays c Φ (k b) n
theorem pays_after {U : Prog C A β} {f : β → Prog C A α} {j : Nat} (hf : ∀ x n, j ≤ n → Pays c Φ (f x) n) :
    ∀ {i n}, U.Budget c i → i + j ≤ n → Pays c Φ (U.bind f) n := by
  induction U with
  | ret x => exact fun _ h => hf x _ (by omega)
  | ask q k ih => exact fun h e => ⟨by have := h.1; omega, fun a => ih a (h.2 a) (by have := h.1; omega)⟩
  | coin d k ih => exact fun h e b z => ih b (h b z) e
theorem Pays.bind {U : Prog C A α} {f : α → Prog C A β} {j : Nat} (hf : ∀ x, (f x).Budget c (Φ x + j)) :
    ∀ {n}, Pays c Φ U n → (U.bind f).Budget c (n + j) := by
  induction U with
  | ret x => exact fun h => (hf x).mono (Nat.add_le_add_right h _)
  | ask q k ih => exact fun h => ⟨by have := h.1; omega, fun a => (ih a (h.2 a)).mono (by have := h.1; omega)⟩
  | coin d k ih => exact fun h b z => ih b (h b z)
theorem Pays.bindQ {X : Reg XQ Y} {U : Prog C A α} {f : α → QP X C A β} {j s : Nat} (hf : ∀ x, (f x).Budget c s (Φ x + j)) :
    ∀ {n}, Pays c Φ U n → ((QP.ofProg U).bind f).Budget c s (n + j) := by
  induction U with
  | ret x => exact fun h => (hf x).mono (Nat.add_le_add_right h _)
  | ask q k ih => exact fun h => ⟨by have := h.1; omega, fun a => (ih a (h.2 a)).mono (by have := h.1; omega)⟩
  | coin d k ih => exact fun h b z => ih b (h b z)
variable {i : S → B → Prog C A (B' × S)} {Ψ : S → Nat} {c' : B → Nat} (hi : ∀ s q, Pays c (Ψ ·.2) (i s q) (Ψ s + c' q))
include hi
theorem via_pays {U : Prog B B' α} : ∀ {n} s, U.Budget c' n → (U.via i s).Budget c (Ψ s + n) := by
  induction U with
  | ret x => exact fun _ _ => trivial
  | ask q k ih => exact fun s h => ((hi s q).bind fun r : B' × S => ih r.1 r.2 (h.2 r.1)).mono (by have := h.1; omega)
  | coin d k ih => exact fun s h b z => ih b s (h b z)
theorem viaQ_pays {X : Reg XQ Y} {j : Nat} {U : QP X B B' α} : ∀ {n} s, U.Budget c' j n → (U.via i (fun _ => []) s).Budget c j (Ψ s + n) := by
  induction U with
  | ret x => exact fun _ _ => trivial
  | ask q k ih => exact fun s h => ((hi s q).bindQ fun r : B' × S => ih r.1 r.2 (h.2 r.1)).mono (by have := h.1; omega)
  | coin d k ih => exact fun s h b z => ih b s (h b z)
  | meas I k ih => exact fun s h o => ih o s (h o)
  | qry u k ih => exact fun s h => ⟨by have := h.1; omega, (ih s h.2).mono (by have := h.1; omega)⟩
end
/-- A command on an own party pays for one later claim. -/
theorem hold_bud (hL : Laws G m V R) {K : Nat} (hK : ∀ e s x, (m.exec e s x).Budget (fun _ => 1) K) {f : Cmd Q → Nat} {x y : Nat}
    (hf : Flat f x y) (u : State σ τ × List Id) (c : Adaptive C) : Pays (G.cost f) (y * ·.2.2.length) (hold G m V u c)
      (y * u.2.length + (c.cost (G.cost f) 0 + x * K * c.cost (G.cost Cmd.isCall) 0)) := by
  obtain ⟨z, u⟩ := u
  have up : ∀ q, G.cost f (G.up q) = f q := fun q => by rw [Face.cost, hL.cmd]; rfl
  cases c with
  | corrupt p => simp only [hold]; split; exact Nat.le_add_right ..; split; exact fun b _ => b.elim; exact Nat.le_add_right ..
  | base c =>
    simp only [hold, Adaptive.cost]
    split
    · exact Nat.le_add_right ..
    split
    · next p e =>
      obtain ⟨q', e1, e2⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 e).1
      have one : G.cost Cmd.isCall c = 1 := by rw [Face.cost, e1]; exact (owner_call (.inl e2)).2
      have st : (G.st m z.1 z.2 c).Budget (fun _ => 1) K := by
        unfold Face.st
        split
        · trivial
        · next q i =>
          obtain ⟨q'', a, b⟩ := hL.who _ _ _ _ i
          cases e1.symm.trans a
          have := owner_call (.inl ((b z.2.1).2.1.symm.trans e2))
          exact Orc.budget_map ((Blk.step_budget m _ K hK _ q).mono (by rw [this.1, this.2]; omega)) _
      have : y ≤ G.cost f c := by rw [Face.cost, e1]; exact hf.more _ (owner_call (.inl e2)).2
      exact pays_after (j := y * (u.length + 1)) (fun _ _ => id) (lift_bud (fun p => (up _).trans (hf.xof p)) st) (by rw [one, Nat.mul_succ]; omega)
    · have fw : G.cost f (((G.cmd c).map fun q => G.up (shift V z.2.1 q)).getD c) = G.cost f c := by
        cases e : G.cmd c with
        | none => rfl
        | some q =>
          rw [Option.map_some, Option.getD_some, up, Face.cost, e]
          cases q <;> first | exact hf.call .. | exact hf.copy .. | rfl
      have ln := List.length_eq_countP_add_countP (fun x => (G.inner z.2.1 z.2.2 c).any (Due z.1 z.2.1 x ·)) (l := u)
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at ln
      refine pays_after (j := G.cost f c + y * (u.filter fun x => ¬ (G.inner z.2.1 z.2.2 c).any (Due z.1 z.2.1 x ·)).length) (fun _ n h => ?_)
        (claims_bud (fun p e => (up _).trans (hf.claim p e)) _ _) ?_
      · exact ⟨by rw [fw]; omega, fun _ => Nat.le_sub_of_add_le (by rw [fw, Nat.add_comm]; exact h)⟩
      · have := congrArg (y * ·) ln
        simp only [Nat.mul_add] at this
        omega
section
variable {s : Sets} (hL : Laws G m (fixed W s) R) {K : Nat} (hK : ∀ e s x, (m.exec e s x).Budget (fun _ => 1) K) {f : Cmd Q → Nat} {x y : Nat}
  (hf : Flat f x y) {t : τ} {a n : Nat}
include hL hK hf
theorem held_bud {A : Prog (Adaptive C) (Ans ⊕ Loot σ) F} (h : A.Budget (Adaptive.cost (G.cost f) 0) a)
    (h' : A.Budget (Adaptive.cost (G.cost Cmd.isCall) 0) n) : (held G m t W s A).Budget (G.cost f) (a + x * K * n) :=
  Orc.budget_map ((via_pays (Ψ := (y * ·.2.length)) (hold_bud hL hK hf) _ (h.add (h'.scale _))).mono (Nat.le_of_eq (Nat.zero_add _))) _
theorem heldQ_bud {X : Reg XQ Y} {cq : Nat} {A : QP X (Adaptive C) (Ans ⊕ Loot σ) F} (h : A.Budget (Adaptive.cost (G.cost f) 0) cq a)
    (h' : A.Budget (Adaptive.cost (G.cost Cmd.isCall) 0) 0 n) : (heldQ G m t W s A).Budget (G.cost f) cq (a + x * K * n) :=
  ((viaQ_pays (j := cq + x * K * 0) (Ψ := (y * ·.2.length)) (hold_bud hL hK hf) _ (h.add (h'.scale _))).mono
    (Nat.le_of_eq (Nat.zero_add _))).map _
end

section
variable {X : Reg XQ Y} {A B A' B' : Type}
theorem plain_bind {T : QP X A B α} {f : α → QP X A B β} (h : Plain T) (hf : ∀ a, Plain (f a)) : Plain (T.bind f) := by
  induction T with
  | ret x => exact hf x
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact fun a => ih a (h a)
  | meas I k ih => exact fun a => ih a (h a)
  | qry u k ih => exact ⟨h.1, ih h.2⟩
theorem plain_of (T : Prog A B α) : Plain (.ofProg T : QP X A B α) := by
  induction T with
  | ret x => trivial
  | ask q k ih => exact ih
  | coin d k ih => exact ih
theorem plain_via (i : τ → A → Prog A' B' (B × τ)) {T : QP X A B α} (h : Plain T) (t : τ) : Plain (T.via i (fun _ => []) t) := by
  induction T generalizing t with
  | ret x => trivial
  | ask q k ih => exact plain_bind (plain_of _) fun r => ih r.1 (h r.1) r.2
  | coin d k ih => exact fun a => ih a (h a) t
  | meas I k ih => exact fun a => ih a (h a) t
  | qry u k ih => exact ⟨by rw [h.1]; rfl, ih h.2 t⟩
end
variable {G : Face XQ σ C τ} {m : Machine XQ σ} {X : Reg XQ Y} {A : QP X (Adaptive C) (Ans ⊕ Loot σ) F} {t : τ} {s : Sets}
theorem plain_held (h : Plain A) : Plain (heldQ G m t W s A) := plain_bind (plain_via _ h _) fun _ => trivial
theorem hold_xof (hL : Laws G m V R) (z : State σ τ × List Id) (p : XQ) :
    hold G m V z (.base (G.up (.xof p))) = .ask (G.up (.xof p)) fun a => .ret (.inl a, z) := by
  have a := fun n => hL.aux (.xof p) z.1.2.1 z.1.2.2 n trivial
  simp only [hold, hL.cmd, Option.bind_some, World.actor, owner, (a 0).1, fun n => (a n).2, Option.any_some,
    show ∀ x, decide (Due z.1.1 z.1.2.1 x (.xof p)) = false from fun _ => decide_eq_false id, keep_none,
    Bool.false_eq_true, not_false_eq_true, decide_true, keep_all]
  rw [if_neg (fun h => h ⟨nofun, fun _ e => by cases e; trivial⟩)]
  rfl
theorem late_via (hL : Laws G m V R) (z : State σ τ × List Id) (U : Prog XQ Y α) :
    (asLate G.up U).via (hold G m V) z = (lift G.up U).map (·, z) := by
  induction U with
  | ret a => rfl
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  | ask p k ih =>
    rw [asLate, Prog.via, hold_xof hL, lift]
    refine congrArg (Prog.ask _) (funext fun a => ?_)
    cases a with
    | y y => exact ih y
    | seen l => exact congrArg (Prog.coin (Dist.zero : Dist Empty)) (funext fun b => b.elim)
theorem held_den (hL : Laws G m (fixed W s) R) : held G m t W s (A.den (asLate G.up)) = (heldQ G m t W s A).den (lift G.up) := by
  unfold held heldQ QP.den
  rw [pvia_bind, late_via hL, Orc.map_bind', Orc.bind_map']
  refine congrArg _ (funext fun h => ?_)
  rw [← QP.born_via]
  exact (QP.born_bind_ofProg h _ (fun x : F × State σ τ × List Id => .ret x.1) _).symm
theorem lift_id (U : Prog XQ Y α) : lift id U = asXof U := by
  induction U with
  | ret a => rfl
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  | ask p k ih =>
    rw [lift, asXof]
    refine congrArg (Prog.ask _) (funext fun a => ?_)
    cases a with
    | y y => exact ih y
    | seen l => rfl
theorem lift_base (U : Prog XQ Y α) : lift Timed.base U = (asXof U).mapQ .base := by
  induction U with
  | ret a => rfl
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  | ask p k ih =>
    rw [lift, asXof, Prog.mapQ]
    refine congrArg (Prog.ask _) (funext fun a => ?_)
    cases a with
    | y y => exact ih y
    | seen l => exact congrArg (Prog.coin (Dist.zero : Dist Empty)) (funext fun b => b.elim)
end Threshold.Moulin.Guess
