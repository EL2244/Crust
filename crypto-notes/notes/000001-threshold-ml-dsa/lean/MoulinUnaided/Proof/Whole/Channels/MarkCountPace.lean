import Moulin.Engine.Party
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.Pace
open Classical Finset
variable {G : Setup} {α β ι : Type} {D n m r r' : ℕ}

def Draws : PartyProg G α → ℕ → Prop
  | .ret _, n => n = 0
  | .coin _ k, n => 0 < n ∧ ∀ i, Draws (k i) (n - 1)
  | .ask (.draw _) k, n => 0 < n ∧ ∀ z, Draws (k z) (n - 1)
  | .ask (.send _) _, _ => False
theorem Draws.bind {p : PartyProg G α} {f : α → PartyProg G β} (h : Draws p n) (hf : ∀ a, Draws (f a) m) : Draws (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => cases (show n = 0 from h); exact (Nat.zero_add m).symm ▸ hf a
  | coin j k ih => exact ⟨Nat.add_pos_left h.1 _, fun i => Nat.sub_add_comm h.1 ▸ ih i (h.2 i)⟩
  | ask x k ih =>
    cases x with
    | draw l => exact ⟨Nat.add_pos_left h.1 _, fun i => Nat.sub_add_comm h.1 ▸ ih i (h.2 i)⟩
    | send s => exact h
theorem Draws.pure (a : α) : Draws (Pure.pure a : PartyProg G α) 0 := rfl
theorem Draws.map {p : PartyProg G α} (f : α → β) (h : Draws p n) : Draws (f <$> p) n := h.bind (m := 0) fun _ => rfl
theorem Draws.to {p : PartyProg G α} (h : Draws p n) (e : n = m) : Draws p m := e ▸ h
theorem Draws.draw (l : Dist) : Draws (Engine.draw (G := G) l) 1 := ⟨Nat.one_pos, fun _ => rfl⟩
theorem Draws.unif (β : Type) [Fintype β] [Nonempty β] : Draws (Coin.unif β : PartyProg G β) 1 := ⟨Nat.one_pos, fun _ => rfl⟩
theorem Draws.below (N : ℕ) : Draws (Engine.below N : PartyProg G ℤ) 1 := ⟨Nat.one_pos, fun _ => rfl⟩
theorem Draws.cube (Λ : ℕ) : Draws (interval Λ : PartyProg G ℤ) 1 := (Draws.below _).map _
theorem Draws.each {j : ℕ} {f : Fin j → PartyProg G β} {u : Fin j → ℕ} (h : ∀ i, Draws (f i) (u i)) :
    Draws (Common.each j f) (∑ i, u i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Fin.sum_univ_succ]
    exact (h 0).bind fun a => (ih fun i => h i.succ).map fun v => (Fin.cons a v : Fin (j + 1) → β)
theorem Draws.family [Fintype ι] {p : ι → PartyProg G β} {u : ι → ℕ} (h : ∀ i, Draws (p i) (u i)) : Draws (Engine.family p) (∑ i, u i) := by
  rw [← (Fintype.equivFin ι).symm.sum_comp]; exact (Draws.each fun _ => h _).map _
theorem Draws.many {j : ℕ} {p : Fin j → PartyProg G β} (h : ∀ i, Draws (p i) n) : Draws (Engine.family p) (j * n) :=
  (Draws.family h).to (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
theorem Draws.elt (d : ℕ) {p : PartyProg G ℤ} (h : Draws p 1) : Draws (Engine.elt d p) (16384 / d) :=
  ((Draws.each (j := 16384 / d) fun _ => h).map fun v => poly d (nth v)).to (by
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
theorem Draws.secrets (j : Party G) (l : Dist) : Draws (Engine.secrets j l) 121344 := by
  have one (d : ℕ) (P : Prop) : Draws (if P then Engine.elt d (Engine.draw l) else Pure.pure 0 : PartyProg G O) (if P then 16384 / d else 0) := by
    split_ifs
    exacts [.elt d (.draw l), rfl]
  refine ((Draws.family fun _ => one _ _).bind fun _ => (Draws.family fun _ => one _ _).bind fun _ => .pure _).to ?_
  have hp (x : Part G) : (if (match x with | .lk _ => False | .rk i _ => i = j | _ => True) then 16384 / x.stride else 0) =
      (if x = .sk then 16384 else 0) + (if x = .uk then 16384 else 0) + (if x = .ck then 16384 else 0) +
      (∑ e : Fin 6, if x = .rk j e then 1024 else 0) + ∑ g : Fin 42, if x = .cn g then 128 else 0 := by
    cases x with
    | rk i e => by_cases h : i = j <;> simp [h, Part.stride]
    | _ => simp [Part.stride]
  have hl (x : Relation G) : (if (match x with | .ko _ | .cl _ => False | .ua i _ => i = j | _ => True) then 16384 / x.stride else 0) =
      (∑ e : Fin 6, if x = .ua j e then 1024 else 0) + (∑ g : Fin 32, if x = .ub g then 1024 else 0) +
      (if x = .ca then 16384 else 0) + ∑ g : Fin 42, if x = .cb g then 128 else 0 := by
    cases x with
    | ua i e => by_cases h : i = j <;> simp [h, Relation.stride]
    | _ => simp [Relation.stride]
  refine (congrArg₂ (· + ·) (sum_congr rfl fun x _ => hp x) (sum_congr rfl fun x _ => hl x)).trans ?_
  simp only [sum_add_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun (x : Part G) (e : Fin 6) => if x = .rk j e then 1024 else 0),
    sum_comm (s := univ) (t := univ) (f := fun (x : Part G) (g : Fin 42) => if x = .cn g then 128 else 0),
    sum_comm (s := univ) (t := univ) (f := fun (x : Relation G) (e : Fin 6) => if x = .ua j e then 1024 else 0),
    sum_comm (s := univ) (t := univ) (f := fun (x : Relation G) (g : Fin 32) => if x = .ub g then 1024 else 0),
    sum_comm (s := univ) (t := univ) (f := fun (x : Relation G) (g : Fin 42) => if x = .cb g then 128 else 0)]
  simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  norm_num
attribute [local irreducible] Draws Engine.family Engine.elt Engine.secrets in
theorem Draws.drawn (j : Party G) : Draws (Engine.drawn j) 3044422 :=
  ((Draws.secrets j .small).bind fun ⟨_, _⟩ =>
    (Draws.many fun _ => .elt 1 (.draw _)).bind fun _ => (Draws.many fun _ => .elt 1 (.draw _)).bind fun _ =>
    (Draws.many fun _ => .elt 1 (.draw _)).bind fun _ => (Draws.many fun _ => .many fun _ => .draw _).bind fun _ =>
    (Draws.many fun _ => .many fun _ => .cube _).bind fun _ => (Draws.many fun _ => .many fun _ => .draw _).bind fun _ =>
    (Draws.many fun _ => .elt 128 (.below _)).bind fun _ =>
    ((Draws.unif _).bind fun _ => (Draws.many fun _ => .draw _).bind fun _ => .pure _).bind fun _ => .pure _).to (by norm_num)

def Paced (D : ℕ) : PartyProg G (Option α) → ℕ → ℕ → Prop
  | .ret a, n, r => a.isSome → r ≤ n
  | .coin _ k, n, r => 0 < n ∧ ∀ i, Paced D (k i) (n - 1) r
  | .ask (.draw _) k, n, r => 0 < n ∧ ∀ z, Paced D (k z) (n - 1) r
  | .ask (.send _) k, _, r => ∀ g, Paced D (k g) D r
theorem Paced.mono {p : PartyProg G (Option α)} (h : Paced D p n r) (l : n ≤ m) (l' : r' ≤ r) : Paced D p m r' := by
  induction p generalizing n m with
  | ret a => exact fun e => l'.trans ((h e).trans l)
  | coin j k ih => exact ⟨h.1.trans_le l, fun i => ih i (h.2 i) (Nat.sub_le_sub_right l 1)⟩
  | ask x k ih =>
    cases x with
    | draw _ => exact ⟨h.1.trans_le l, fun i => ih i (h.2 i) (Nat.sub_le_sub_right l 1)⟩
    | send s => exact fun g => ih g (h g) le_rfl
theorem Paced.bind {p : Steps G α} {f : α → Steps G β} (h : Paced D p.run n m) (hf : ∀ a, Paced D (f a).run m r) :
    Paced D (p >>= f).run n r := by
  show Paced D (p.run >>= fun | some a => (f a).run | none => Pure.pure none) n r
  generalize p.run = q at h
  induction q generalizing n with
  | ret a =>
    cases a with
    | none => exact nofun
    | some a => exact (hf a).mono (h rfl) le_rfl
  | coin j k ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | ask x k ih =>
    cases x with
    | draw _ => exact ⟨h.1, fun i => ih i (h.2 i)⟩
    | send s => exact fun g => ih g (h g)
theorem Paced.pure (a : α) : Paced D (Pure.pure a : Steps G α).run n n := fun _ => le_rfl
theorem Paced.guard (P : Prop) [Decidable P] : Paced D (_root_.guard P : Steps G Unit).run n n := by
  unfold _root_.guard; split
  exacts [fun _ => le_rfl, nofun]
theorem Draws.lift {p : PartyProg G α} (h : Draws p m) (l : m ≤ n) : Paced D (OptionT.lift p : Steps G α).run n (n - m) := by
  induction p generalizing n m with
  | ret a => exact fun _ => Nat.sub_le ..
  | coin j k ih => exact ⟨h.1.trans_le l, fun i => (ih i (h.2 i) (Nat.sub_le_sub_right l 1)).mono le_rfl (by have := h.1; omega)⟩
  | ask x k ih =>
    cases x with
    | draw _ => exact ⟨h.1.trans_le l, fun i => (ih i (h.2 i) (Nat.sub_le_sub_right l 1)).mono le_rfl (by have := h.1; omega)⟩
    | send s => exact h.elim
theorem Paced.flight (s : Sent G) : Paced D (OptionT.lift (Coin.call (Port.send s) : PartyProg G _) : Steps G _).run n D := fun _ _ => le_rfl
theorem Paced.toss (l : 1 ≤ n) : Paced D (Engine.toss : Steps G _).run n (n - 1) := (Draws.unif _).lift l
theorem Paced.opening (e : Echo) (c : Coins G) : Paced D (Engine.opening e c).run n D := fun _ _ => le_rfl
theorem Paced.failure : Paced D (Alternative.failure : Steps G α).run n r := nofun
theorem Paced.five (s : Sent G) :
    Paced D (OptionT.lift (each 5 fun _ => (Coin.call (Port.send s) : PartyProg G _)) : Steps G _).run n 0 :=
  fun _ _ _ _ _ _ => Nat.zero_le _
attribute [local irreducible] Paced Draws family elt secrets
theorem Paced.fly (S : Scene G) (j : Party G) (i : ℕ) (s : Sent G) : Paced D (S.exchange j i s).run n D :=
  (Paced.flight s).bind fun _ => (Paced.guard _).bind fun _ => .pure _
theorem Paced.shows (S : Scene G) (j : Party G) (σ : Var → Fp) (given : Dealt) (fl : Rounds G β) :
    ∀ h seen, Paced D (S.shows j σ given fl h seen).run D D := by
  induction fl with
  | done b => exact fun _ _ => .pure _
  | step toss say v k ih => exact fun _ _ => (Paced.flight _).bind fun _ => (Paced.guard _).bind fun _ => ih _ _ _
theorem Paced.products (S : Scene G) (j : Party G) (y pr) : Paced D (S.products j y pr).run n D :=
  (Paced.guard _).bind fun _ => (Paced.fly ..).bind fun _ => (Paced.guard _).bind fun _ => .pure _
theorem Paced.finish (S : Scene G) (j : Party G) (γ B z pr) : Paced D (S.finish j γ B z pr).run n D :=
  (Paced.guard _).bind fun _ => (Paced.fly ..).bind fun _ => .guard _
theorem Paced.newcomer (j : Party G) (ρ : ℕ) : Paced D (Engine.newcomer j ρ).run 0 0 :=
  (Paced.flight _).bind fun _ => (Paced.flight _).bind fun _ => (Paced.flight _).bind fun _ => (Paced.flight _).bind fun _ =>
    (Paced.guard _).bind fun _ => (Paced.five _).bind fun _ => .pure _
variable (hD : 192 * 16384 + 1 ≤ D)
include hD
theorem Paced.middle (S : Scene G) (j : Party G) (σ given lo) (g : Got G) : Paced D (S.middle j σ given lo g).run D D := by
  refine (Paced.shows ..).bind fun ⟨o, _, _⟩ => ?_
  cases o with
  | none => exact .failure
  | some o => exact (Paced.toss (by omega)).bind fun _ => (Paced.opening ..).bind fun _ => .pure _
theorem Paced.front (S : Scene G) (j : Party G) (x : FirstDraws G) (s) : Paced D (S.front j x s).run 0 D :=
  (Paced.fly ..).bind fun ⟨_, _⟩ => ((Draws.many fun _ => .many fun _ => .elt 1 (.draw _)).lift (by omega)).bind fun _ =>
    (Paced.toss (by omega)).bind fun _ => (Paced.fly ..).bind fun ⟨_, _⟩ => (Paced.guard _).bind fun _ =>
    ((Draws.unif _).lift (by omega)).bind fun _ => ((Draws.many fun _ => .elt 1 (.draw _)).lift (by omega)).bind fun _ =>
    (Paced.products ..).bind fun ⟨_, _⟩ => (Paced.middle hD ..).bind fun ⟨_, _⟩ => .pure _
theorem Paced.back (F : Front G) (j : Party G) (x : FirstDraws G) (s mw me) : Paced D (F.back j x s mw me Engine.toss).run 65536 D :=
  (Paced.guard _).bind fun _ => ((Draws.many fun _ => .many fun _ => .elt 1 (.cube _)).lift (by omega)).bind fun _ =>
    ((Draws.many fun _ => .many fun _ => .elt 1 (.draw _)).lift (by omega)).bind fun _ => (Paced.fly ..).bind fun ⟨_, _⟩ =>
    (Paced.toss (by omega)).bind fun _ => (Paced.opening ..).bind fun _ => (Paced.guard _).bind fun _ =>
    (Paced.finish ..).bind fun _ => .pure _
theorem Paced.member (S : Scene G) (j : Party G) (x : FirstDraws G) : Paced D (S.party j x).run 0 0 :=
  (Paced.front hD ..).bind fun _ => ((Draws.secrets ..).lift (by omega)).bind fun ⟨_, _⟩ =>
    (Paced.back hD ..).mono (by omega) (Nat.zero_le _)
end Moulin.Engine.Pace
