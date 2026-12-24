import Signer.JoinCode
import Signer.JoinOne
import Quant.Up
import Quant.Born
/-! The wrappers commute with the meaning of an algorithm, and their budgets. -/
namespace MlDsa.Signer.Join
open Skel Skel.Q Skel.Dist Classical Spec
open Problems (Y)
variable {G : Reg XQ Y} {Q A Q' A' α β τ : Type}

theorem den_via (l : Orc (XQ → Y) → Prog Q A (XQ → Y)) (l' : Orc (XQ → Y) → Prog Q' A' (XQ → Y))
    (f : τ → Q → Prog Q' A' (A × τ)) (t : τ) (h : ∀ P, (l P).via f t = (l' P).map (·, t)) (T : QP G Q A α) (g : α × τ → β) :
    ((T.den l).via f t).map g = ((T.via f (fun _ => []) t).map g).den l' := by
  have e : (T.den l).via f t = (T.via f (fun _ => []) t).den l' := by
    unfold QP.den
    rw [Quant.pvia_bind, h, Orc.map_bind']
    exact congrArg _ (funext fun g => (QP.born_via g f T t _).symm)
  rw [e]
  exact (QP.den_bind_ofProg l' _ fun x => Prog.ret (g x)).symm
theorem den_budget {c : Q → Nat} {cq n : Nat} (l : Orc (XQ → Y) → Prog Q A (XQ → Y)) (h : ∀ P, Prog.Budget c (l P) 0)
    {T : QP G Q A α} (hT : T.Budget c cq n) : Prog.Budget c (T.den l) n :=
  ((h _).bind fun g => Quant.born_budget g hT _).mono (Nat.le_of_eq (Nat.zero_add n))
theorem lift_pass (impl : τ → Cmd → Prog Cmd Ans (Ans × τ)) (t : τ)
    (hx : ∀ p, impl t (.xof p) = .ask (.xof p) fun a => .ret (a, t)) (P : Orc α) : (lift P).via impl t = (lift P).map (·, t) := by
  induction P with
  | ret a => rfl
  | ask p k ih =>
    rw [lift, Prog.via, hx]
    refine congrArg (Prog.ask (Cmd.xof p)) (funext fun a => ?_)
    cases a with
    | y y => exact ih y
    | seen l => exact congrArg (Prog.coin _) (funext fun b => b.elim)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem lift_through {X : Type} (f : Unit → Cmd × X → Ans → Ans × Unit) (x : X) (hx : ∀ p a, f () (.xof p, x) a = (a, ())) (P : Orc α) :
    ((lift P).mapQ (·, x)).via (fun w q => .ask q.1 fun a => .ret (f w q a)) () = (lift P).map (·, ()) := by
  induction P with
  | ret a => rfl
  | ask p k ih =>
    rw [lift, Prog.mapQ, Prog.via]
    refine congrArg (Prog.ask (Cmd.xof p)) (funext fun a => ?_)
    rw [Orc.ret_bind, hx]
    cases a with
    | y y => exact ih y
    | seen l => exact congrArg (Prog.coin _) (funext fun b => b.elim)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem through_den {X : Type} (f : Unit → Cmd × X → Ans → Ans × Unit) (x : X) (hx : ∀ p a, f () (.xof p, x) a = (a, ()))
    (T : QP G (Cmd × X) Ans α) : Processor.through f () (T.den fun U => (lift U).mapQ (·, x)) = (Processor.throughQ f () T).den lift :=
  den_via _ _ _ _ (lift_through f x hx) T _
theorem one_den (code : Entry → Lang.Proc) (T : AdvQ G) (g : Nat) : one code (T.den lift) g = (oneQ code T g).den lift := by
  unfold one oneQ
  rw [den_via lift lift _ _ (lift_pass _ _ fun _ => rfl), den_via lift lift _ _ (lift_pass _ _ fun _ => rfl)]
theorem game_den (T : QP G Cmd Ans α) (fin : α × World → Orc Bool) :
    V (((T.den lift).via step1 {}).bind fin) = val uY [] ((T.via step1 (fun _ => []) {}).bind fun r => .ofProg (fin r)) :=
  Quant.val_den full_uY lift step1 {} (fun l _ S s F => by rw [lift_via _ fun _ => rfl, Prog.E_run_map]) T fin
theorem through_id {X : Type} (T : Prog (Cmd × X) Ans α) : Processor.through (fun _ _ a => (a, ())) () T = T.mapQ (·.1) := by
  unfold Processor.through
  induction T with
  | ret a => rfl
  | ask q k ih => exact congrArg (Prog.ask q.1) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem via_mapQ {W : Type} (e : Q → Q') (st : W → Q' → Orc (A × W)) (T : Prog Q A α) (w : W) :
    (T.mapQ e).via st w = T.via (fun w c => st w (e c)) w := by
  induction T generalizing w with
  | ret a => rfl
  | ask q k ih => simp only [Prog.mapQ, Prog.via, ih]
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b w)

/-- q queries of which each call in superposition is one, s such calls, k keys and n signing calls. -/
structure Bud (T : QP G Cmd Ans α) (q s k n : Nat) : Prop where
  plain : Quant.Plain T
  xof : T.Budget Cmd.isXof 1 q
  sup : T.Budget (fun _ => 0) 1 s
  make : T.Budget Cmd.isMake 0 k
  sign : T.Budget Cmd.isSign 0 n
variable {T : QP G Cmd Ans α} {q s k n : Nat}
theorem Bud.work (h : Bud T q s k n) : T.Budget work 1 (q + 2 ^ 17 * (k + n)) := h.xof.add ((h.make.add h.sign).scale (2 ^ 17))
theorem Bud.wrap (h : Bud T q s k n) (f : τ → Cmd → Prog Cmd Ans (Ans × τ)) (t : τ) (g : α × τ → β)
    (hf : ∀ t c, (f t c).Budget Cmd.isXof (Join.work c) ∧ (f t c).Budget Cmd.isMake c.isMake ∧ (f t c).Budget Cmd.isSign c.isSign) :
    Bud ((T.via f (fun _ => []) t).map g) (q + 2 ^ 17 * (k + n)) s k n where
  plain := Quant.plain_map (Quant.plain_via _ h.plain _) _
  xof := (h.work.via _ (fun t c => (hf t c).1) t).map _
  sup := (h.sup.via _ (fun _ _ => budget_zero _) t).map _
  make := (h.make.via _ (fun t c => (hf t c).2.1) t).map _
  sign := (h.sign.via _ (fun t c => (hf t c).2.2) t).map _
theorem lift_three {U : Orc α} {m : Nat} (h : U.Budget (fun _ => 1) m) (a b : Nat) :
    (lift U).Budget Cmd.isXof m ∧ (lift U).Budget Cmd.isMake a ∧ (lift U).Budget Cmd.isSign b :=
  ⟨(lift_budget (k := 1) (fun _ => Nat.le_refl 1) h).mono (by omega), (lift_free (fun _ => rfl) U).mono (Nat.zero_le _),
    (lift_free (fun _ => rfl) U).mono (Nat.zero_le _)⟩
theorem ask_three {c c' : Cmd} {k : Ans → Prog Cmd Ans α} {m : Nat} (e : c'.isXof = c.isXof ∧ c'.isMake = c.isMake ∧ c'.isSign = c.isSign)
    (hm : c.isXof + m ≤ work c) (h : ∀ a, (k a).Budget Cmd.isXof m ∧ (k a).Budget Cmd.isMake 0 ∧ (k a).Budget Cmd.isSign 0) :
    (Prog.ask c' k).Budget Cmd.isXof (work c) ∧ (Prog.ask c' k).Budget Cmd.isMake c.isMake ∧ (Prog.ask c' k).Budget Cmd.isSign c.isSign :=
  ⟨⟨by omega, fun a => (h a).1.mono (by omega)⟩, ⟨by omega, fun a => (h a).2.1.mono (Nat.zero_le _)⟩,
    ⟨by omega, fun a => (h a).2.2.mono (Nat.zero_le _)⟩⟩
theorem ret_three (c : Cmd) {c' : Cmd} (f : Ans → α) (e : c'.isXof = c.isXof ∧ c'.isMake = c.isMake ∧ c'.isSign = c.isSign) :
    let P : Prog Cmd Ans α := .ask c' fun a => .ret (f a)
    P.Budget Cmd.isXof (work c) ∧ P.Budget Cmd.isMake c.isMake ∧ P.Budget Cmd.isSign c.isSign :=
  ask_three (m := 0) e (Nat.le_add_right ..) fun _ => ⟨trivial, trivial, trivial⟩
theorem leak_budget {code : Entry → Lang.Proc} (C : Fine code) (t : Unit) (c : Cmd) : (addLeak code t c).Budget Cmd.isXof (work c) ∧
    (addLeak code t c).Budget Cmd.isMake c.isMake ∧ (addLeak code t c).Budget Cmd.isSign c.isSign := by
  have call : isCall c → c.isXof + 2 ^ 17 ≤ work c → (addLeak code t c).Budget Cmd.isXof (work c) ∧
      (addLeak code t c).Budget Cmd.isMake c.isMake ∧ (addLeak code t c).Budget Cmd.isSign c.isSign := fun hx hm => by
    rw [addLeak_call t hx]
    refine ask_three ⟨rfl, rfl, rfl⟩ hm fun a => ?_
    rcases a with _ | _ | ⟨x, l⟩
    · exact ⟨trivial, trivial, trivial⟩
    · exact ⟨trivial, trivial, trivial⟩
    · obtain ⟨m, hc, hm⟩ := (Option.any_eq_true _ _).1 (C.cost c.entry)
      have := lift_three ((Lang.feedP_budget (Lang.eraseEntry_asks (C.four _) hc [] (msgOf c).nat (skLen c) 32) (x :: l)).mono
        (of_decide_eq_true hm)) 0 0
      exact ⟨Orc.budget_map this.1 _, Orc.budget_map this.2.1 _, Orc.budget_map this.2.2 _⟩
  cases c with
  | xof p => exact ret_three _ _ ⟨rfl, rfl, rfl⟩
  | expose g => exact ret_three _ _ ⟨rfl, rfl, rfl⟩
  | make => exact call trivial (by decide)
  | again => exact call trivial (by simp only [work, Cmd.isXof, Cmd.isMake, Cmd.isSign]; omega)
  | sign => exact call trivial (by simp only [work, Cmd.isXof, Cmd.isMake, Cmd.isSign]; omega)
theorem absorb_budget (g : Nat) (w : World × Ans) (c : Cmd) : (absorb g w c).Budget Cmd.isXof (work c) ∧
    (absorb g w c).Budget Cmd.isMake c.isMake ∧ (absorb g w c).Budget Cmd.isSign c.isSign := by
  have o := lift_three (step_budget w.1 c) c.isMake c.isSign
  have own := And.intro (Orc.budget_map o.1 fun r => (r.1, r.2, w.2))
    (And.intro (Orc.budget_map o.2.1 fun r => (r.1, r.2, w.2)) (Orc.budget_map o.2.2 fun r => (r.1, r.2, w.2)))
  cases c with
  | xof p => exact ret_three _ _ ⟨rfl, rfl, rfl⟩
  | expose n =>
    simp only [absorb]
    split
    · exact ⟨budget_fail _ _, budget_fail _ _, budget_fail _ _⟩
    · exact own
  | again n =>
    simp only [absorb]
    split
    · exact ⟨trivial, trivial, trivial⟩
    · exact own
  | make =>
    simp only [absorb]
    split
    · exact ret_three _ _ ⟨rfl, rfl, rfl⟩
    · exact own
  | sign n a b m r =>
    simp only [absorb]
    split
    · exact ret_three (.sign n a b m r) _ ⟨rfl, rfl, rfl⟩
    · exact own
theorem Bud.one {code : Entry → Lang.Proc} (C : Fine code) {T : AdvQ G} (h : Bud T q s k n) (g : Nat) :
    Bud (oneQ code T g) (q + 2 ^ 17 * (k + n) + 2 ^ 17 * (k + n)) s k n :=
  (h.wrap _ _ _ (leak_budget C)).wrap _ _ _ (absorb_budget g)
theorem through_bud {X : Type} (f : Unit → Cmd × X → Ans → Ans × Unit) {T : QP G (Cmd × X) Ans α} (hP : Quant.Plain T)
    (hq : T.Budget (·.1.isXof) 1 q) (hs : T.Budget (fun _ => 0) 1 s) (hk : T.Budget (·.1.isMake) 0 k) (hn : T.Budget (·.1.isSign) 0 n) :
    Bud (Processor.throughQ f () T) q s k n :=
  have b : ∀ (c : Cmd → Nat) {cq m}, T.Budget (fun x => c x.1) cq m → (Processor.throughQ f () T).Budget c cq m := fun c _ _ h =>
    (QP.Budget.via (c' := c) (impl := fun w (q : Cmd × X) => .ask q.1 fun a => .ret (f w q a)) _
      (fun _ _ => ⟨Nat.le_refl _, fun _ => trivial⟩) h ()).map _
  ⟨Quant.plain_map (Quant.plain_via _ hP _) _, b _ hq, b (fun _ => 0) hs, b _ hk, b _ hn⟩
end MlDsa.Signer.Join
