import Ogive.Witness.Algebra
/-! # What honest steps send, at each table -/
noncomputable section
namespace Ogive.Witness
open Classical Function Common Common.Hop
open Finset hiding image
set_option maxRecDepth 100000
variable {Γ : Setting} {f : Form} {α : Type} {slots : Bool}

theorem key_twice (a : Key) : a + a = 0 := funext fun _ => two_zero _
theorem eval_H (g : (z : Ora f Γ) → z.Ans) (x : Point f Γ) : Hop.eval (α := no_index x.Ans) g (H x) = g (.inr (.inl x)) := rfl
theorem eval_up (g : (z : Ora f Γ) → z.Ans) (p : Code f Γ α) : Hop.eval g (up p).run = some (Hop.eval g p) := eval_optionLift g p
theorem eval_both (g : (z : Ora (.pairs slots) Γ) → z.Ans) (G) (x : Fin 4 → Pairs.Code slots Γ Key) :
    Hop.eval g (Pairs.both G x) = (Hop.eval g (x (Pairs.seat G 0)), Hop.eval g (x (Pairs.seat G 1))) := by simp only [Pairs.both, eval_bind, eval_pure]
theorem links : Links := by
  intro slots Γ g pid S d x held two
  have h (p) : held p = Hop.eval g (Pairs.link pid S p) := by
    simp only [held, x, Pairs.taken, eval_map]; rw [add_assoc, key_twice, add_zero]
  refine ⟨h, ?_⟩
  rw [show held = fun p => Hop.eval g (Pairs.link pid S p) from funext h]
  refine ⟨fun G => ?_, fun G => ?_, fun G n flag => ?_, fun z => funext fun e => ?_⟩
  · have e : Hop.eval g (halves pid S d G) = ∑ p : Fin 4, if Pairs.groupOf p = G then Hop.eval g (halfOf pid S d G p) else 0 := by
      simp only [halves, eval_map, eval_each, apply_ite (Hop.eval g), eval_pure]
      exact sum_congr rfl fun p _ => if_congr (Fin.ext_iff (a := Pairs.groupOf p)).symm rfl rfl
    let c (p : Fin 4) : Key := g (.inr (.inl (.across (Hop.eval g (Pairs.link pid S p)) d)))
    have e' : Hop.eval g (Pairs.coinOf pid S d G) = Hop.eval g (halves pid S d G) + c (Pairs.seat (G + 1) 0) + c (Pairs.seat (G + 1) 1) := by
      rw [Pairs.coinOf, eval_bind, eval_bind, eval_both, eval_bind, eval_bind]; rfl
    have key (v c : Fin 4 → Key) : ∑ p, (if Pairs.groupOf p = G then v p else c p) =
        ∑ p, (if Pairs.groupOf p = G then v p else 0) + c (Pairs.seat (G + 1) 0) + c (Pairs.seat (G + 1) 1) := by
      simp only [Fin.sum_univ_four]
      fin_cases G <;> simp [Pairs.groupOf, Pairs.seat] <;> abel
    rw [e', e]; exact key _ c
  · have e (b) : Pairs.groupOf (Pairs.seat G b) = G := by fin_cases G <;> fin_cases b <;> rfl
    rw [Pairs.begin, eval_bind, eval_bind, eval_H, eval_both, eval_both, eval_bind, eval_bind]
    fin_cases G <;> rfl
  · rw [Pairs.keys, eval_both, eval_bind, eval_bind]; rfl
  · by_cases he : e.val < 640 <;> simp [join, he, Form.add, Pairs.partOf, half, Fin.sum_univ_two, Pairs.groupOf]
    simp [Nat.sub_add_cancel (not_lt.1 he)]
theorem coded_congr (p : Fin 3) {z z' : Fin 3 → Vec 5 (ZMod p')} (h : ∀ G, G ≠ p + 1 → z G = z' G) (R) : Three.coded p z R = Three.coded p z' R := by
  fin_cases p
  · simp [Three.coded, Form.part, h 0 (by decide), h 2 (by decide)]
  · simp [Three.coded, Form.part, h 0 (by decide), h 1 (by decide)]
  · simp [Three.coded, Form.part, h 1 (by decide), h 2 (by decide)]
theorem sends : Sends := by
  refine ⟨fun Γ g A s S k d₁ n told pid called x pk d' seat n1 h => ?_, fun Γ g A s k d₁ n value l P y z hl hP hy h => ?_⟩
  · let lb : Hash := g (.inr (.inl (.call d' n)))
    let y (G : Fin 3) := ((Hop.eval g (nonce A x.pid S x.toss x.j G)).getD 0).1
    let R : Resp := Hop.eval g (do H (f := .three) (.blind (← F (.common (univ.image S) pid)) lb))
    let pb (p : Fin 3) : Hash := g (.inr (.inl (.asked (((k p).lists d₁).elim 0 (·.more.pb)) (.release n (told p)))))
    let m (p : Fin 3) := Three.coded p (fun G => Three.response (y G) pk.c (Three.triple s S G)) R
    let keys (p : Fin 3) := Hop.eval g (Three.covered pid S p lb)
    have sealed (p : Fin 3) : ∑ l, keys l p = Hop.eval g (Three.sealOf S p lb) := by
      rw [← three_sum (keys · p) p, ← decodes.2.2.2 Γ g pid S lb p, show keys p p = 0 by simp [keys, Three.covered], zero_add, add_comm]
    refine ⟨fun p => (m p + g (.inr (.inl (.mask (pb p) (S p) (Hop.eval g (Three.sealOf S p lb))))), keys p), fun p => ?_, ?_⟩
    · obtain ⟨l, P, coin, d₂, d, done, st, hl, rfl, hP, rfl, rfl, ph, pl, cl⟩ := h p
      simp only [Three.release, eval_orElse, eval_optionBind, eval_need, hl, Option.bind_some, hP, ph, eval_test, if_pos n1, pl, cl, eval_up, eval_bind,
        eval_pure, eval_H, Option.elim_some, pb, m]
      refine congrArg some (Prod.ext (congrArg₂ (· + ·) ?_ (by rw [hl]; rfl)) rfl)
      have o (G) (hG : G ≠ P.p + 1) : Hop.eval g (Three.own P.p fun G => (fun y => Three.response (y.getD 0).1 pk.c (Three.triple s P.S G)) <$>
          nonce A x.pid P.S x.toss x.j G) G = Three.response (y G) pk.c (Three.triple s P.S G) := by
        simp only [Three.own, eval_each, if_neg hG, eval_map, y]
      exact (coded_congr _ o _).trans (congrArg _ (by simp only [R]; rw [eval_bind]; rfl))
    · intro mask
      have (p : Fin 3) : mask p = g (.inr (.inl (.mask (pb p) (S p) (Hop.eval g (Three.sealOf S p lb))))) := by
        simp only [mask]; rw [eval_bind, sealed]; rfl
      simp only [this, add_sub_cancel_right]
      exact decodes.2.2.1 Γ s S y pk.c R seat
  · simp only [Pairs.call, eval_orElse, eval_optionBind, eval_need, hl, hP, hy, Option.bind_some, eval_test] at h
    by_cases c : y.sent ∧ value = y.shown ∧ y.flag
    · simp only [if_pos c, Option.bind_some, eval_up, eval_optionPure, Option.elim_some, Option.some.injEq, Bool.false_eq_true, if_false] at h
      rw [← h]; simp only [Pairs.tested, eval_bind, eval_pure]
    · rw [if_neg c] at h; cases h
section
open Pairs
variable (g : (z : Ora (.pairs slots) Γ) → z.Ans)
theorem list_sends (k : Pairs.Keeper slots Γ) (pk r y) (h : Hop.eval g (Pairs.list k pk r).run = some y) : ∃ P, k.pools r.pid = some P ∧
    y.1 = (Hop.eval g (halfOf r.pid P.S y.2.1 (groupOf P.p) P.p), g (.inr (.inl (.across (Hop.eval g (taken r.pid P.S P.p (P.more.string.getD 0))) y.2.1)))) := by
  simp only [Pairs.list, Ogive.list, eval_optionBind, eval_need, eval_test, eval_up, Option.bind_eq_some_iff] at h
  obtain ⟨⟨d, P, k'⟩, ⟨P', hP, _, -, l, -, _, -, mu, -, d', -, _, -, e⟩, e'⟩ := h
  cases e
  refine ⟨_, hP, ?_⟩
  simp only [eval_bind, eval_pure, eval_H, Option.some.injEq] at e'
  subst e'; rfl
theorem enter_sends (pid) (S : Pairs.Seats slots Γ) (p x d₁ coin y) (h : Hop.eval g (enter pid S p x d₁ none (some coin)).run = some y) :
    let d := g (.inr (.inl (.opened d₁ coin)))
    y.1 = some (Hop.eval g (stream pid S (groupOf p) (.mate d (S p))), g (.inr (.inl (.start (Hop.eval g (taken pid S p x)) d)))) ∧
      y.2.d = d ∧ y.2.ch = Hop.eval g (begin pid S (groupOf p) d) := by
  simp only [enter, eval_optionBind, eval_test, eval_up, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, e⟩ := h
  cases e
  simp only [eval_bind, eval_pure, eval_H, and_self]
theorem bodies_keep (pid) (S : Pairs.Seats slots Γ) (p x w how) (e : Fin 64) : ∀ l m used out c, e.val < m →
    (Hop.eval g (bodies pid S p x w how l m used out c)).1.1 e = out.1 e ∧ (Hop.eval g (bodies pid S p x w how l m used out c)).1.2.1 e = out.2.1 e
  | [], _, _, _, _, _ => ⟨rfl, rfl⟩
  | y :: l, m, used, out, c, h => by
    rw [bodies, eval_bind]
    generalize Hop.eval g (how y) = r
    obtain ⟨flag, z⟩ := r
    cases flag <;> simp only [eval_bind, Bool.false_eq_true, if_true, if_false] <;>
    refine ⟨((bodies_keep pid S p x w how e l _ _ _ _ (by omega)).1).trans ?_, ((bodies_keep pid S p x w how e l _ _ _ _ (by omega)).2).trans ?_⟩ <;>
      exact if_neg fun c => by omega
/-- In three rounds the body at the entry m holds the flag and the key for this flag, under the pad of the chain value. -/
theorem bodies_send (pid) (S : Pairs.Seats slots Γ) (p x how y l) (m : Fin 64) (used out c) :
    let flag := (Hop.eval g (how y)).1; let pad := g (.inr (.inl (.body c.ch (S p) x)))
    (Hop.eval g (bodies pid S p x 0 how (y :: l) m used out c)).1.1 m = (if flag then 1 else 0) + pad.1 ∧
    (Hop.eval g (bodies pid S p x 0 how (y :: l) m used out c)).1.2.1 m = g (.inr (.inl (.key (Hop.eval g (taken pid S p x)) c.d y.1 flag))) + pad.2 := by
  rw [bodies, eval_bind]
  generalize Hop.eval g (how y) = r
  obtain ⟨flag, z⟩ := r
  cases flag <;> simp only [eval_bind, Bool.false_eq_true, if_true, if_false] <;>
  refine ⟨((bodies_keep g pid S p x 0 how m l _ _ _ _ (by omega)).1).trans ?_, ((bodies_keep g pid S p x 0 how m l _ _ _ _ (by omega)).2).trans ?_⟩ <;>
    exact if_pos (by simp)
end
theorem replies : Replies := fun _ _ g => ⟨list_sends g, enter_sends g, bodies_send g⟩
end Ogive.Witness
