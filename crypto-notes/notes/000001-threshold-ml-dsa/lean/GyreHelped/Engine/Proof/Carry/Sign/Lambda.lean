import GyreHelped.Engine.Proof.Carry.Sign.Family
import GyreHelped.Engine.Proof.Circuit.Prepares
/-! # The bijection of a signing batch

The clear tape of the batch (`clear`) is read from the table through the honest helpers' points. Prepares gives a bijection of the
clear tape and the draws of the batch's lanes; read on the hand-offs' draws of the lanes handed off (`lensRestrict`), and lifted along
the maps of Hides (`exists_lift_family`), it is a bijection of the middle game's draws (`exists_lambda`). -/
noncomputable section
namespace GyreHelped.Engine.SignLift
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

attribute [local irreducible] read

/-- A bijection that keeps a set of values, read through a lens onto that set. -/
def lensRestrict {A B : Type} (Θ : A ≃ A) (get : B → A) (put : B → A → B) (P : A → Prop) (hget : ∀ b, P (get b))
    (hΘ : ∀ a, P a ↔ P (Θ a)) (gp : ∀ b a, P a → get (put b a) = a) (pp : ∀ b a a', put (put b a) a' = put b a')
    (pg : ∀ b, put b (get b) = b) : B ≃ B where
  toFun b := put b (Θ (get b))
  invFun b := put b (Θ.symm (get b))
  left_inv b := by simp only [gp _ _ ((hΘ _).1 (hget b)), Equiv.symm_apply_apply, pp, pg]
  right_inv b := by
    have h : P (Θ.symm (get b)) := (hΘ _).2 (by rw [Equiv.apply_symm_apply]; exact hget b)
    simp only [gp _ _ h, Equiv.apply_symm_apply, pp, pg]

section Defs
variable (E : Rho → Mat) (π : State p L) (rid : Rid p) (ρ : Rho) (V : List (Input p.κ))
/-- The polynomials through the honest helpers' points of the program's random sharings. -/
def tapePoly (ω : Table p L) : ℕ → Fq[X] := cut (prog E rid ρ).n fun u => honestPoly fun j => (read E π rid ρ V ω).1 j u
/-- The program's tape in the clear. -/
def clear (ω : Table p L) : ℕ → Fin p.κ → Fq := fun u => toLanes p.κ (tapePoly E π rid ρ V ω u)
end Defs

/-- Clear tapes that are zero from place `m` on. -/
def Below (κ m : ℕ) : AddSubgroup (ℕ → Fin κ → Fq) where
  carrier := {e | ∀ u, m ≤ u → e u = 0}
  add_mem' ha hb u hu := by rw [Pi.add_apply, ha u hu, hb u hu, add_zero]
  zero_mem' _ _ := rfl
  neg_mem' ha u hu := by rw [Pi.neg_apply, ha u hu, neg_zero]

/-- A bijection of clear tapes and draws of lanes that keeps the tape from place `m` on and the draws of the lanes with no number, read
on the tapes that are zero from `m` on and the numbered draws. -/
theorem exists_restrict {κ m n : ℕ} {I D : Type} (Θ : (ℕ → Fin κ → Fq) × (I → D) ≃ (ℕ → Fin κ → Fq) × (I → D)) (d₀ : D)
    (idx : I → Option (Fin n)) (hinj : ∀ l l' k, idx l = some k → idx l' = some k → l = l')
    (t1 : ∀ x i, m ≤ i → (Θ x).1 i = x.1 i) (keep : ∀ a l, idx l = none → (Θ a).2 l = a.2 l) :
    ∃ Θ' : Below κ m × (Fin n → D) ≃ Below κ m × (Fin n → D), ∀ t ds,
      (Θ' (t, ds)).1.1 = (Θ (t.1, fun l => (idx l).elim d₀ ds)).1 ∧ ∀ k, (∀ l, idx l ≠ some k) → (Θ' (t, ds)).2 k = ds k := by
  let getD (ds : Fin n → D) (l : I) : D := (idx l).elim d₀ ds
  let putD (ds : Fin n → D) (δ : I → D) (k : Fin n) : D := if hk : ∃ l, idx l = some k then δ hk.choose else ds k
  let trunc (τ : ℕ → Fin κ → Fq) : Below κ m := ⟨fun u => if u < m then τ u else 0, fun u hu => if_neg (not_lt.2 hu)⟩
  let P (a : (ℕ → Fin κ → Fq) × (I → D)) : Prop := a.1 ∈ Below κ m ∧ ∀ l, idx l = none → a.2 l = d₀
  have hP : ∀ a, P a ↔ P (Θ a) := fun a => and_congr
    (forall_congr' fun u => forall_congr' fun hu => by rw [t1 a u hu]) (forall_congr' fun l => forall_congr' fun hl => by rw [keep a l hl])
  have gp : ∀ ds δ, (∀ l, idx l = none → δ l = d₀) → getD (putD ds δ) = δ := fun ds δ hδ => funext fun l => by
    cases hl : idx l with
    | none => simp only [getD, hl, Option.elim, hδ l hl]
    | some k =>
      have hk : ∃ l, idx l = some k := ⟨l, hl⟩
      simp only [getD, hl, Option.elim, putD, dif_pos hk, hinj _ _ _ hk.choose_spec hl]
  have tr : ∀ τ ∈ Below κ m, (trunc τ).1 = τ := fun τ hτ => funext fun u => by
    simp only [trunc]; split_ifs with hu
    exacts [rfl, (hτ u (by omega)).symm]
  have hget : ∀ b : Below κ m × (Fin n → D), P (b.1.1, getD b.2) := fun b => ⟨b.1.2, fun l hl => by simp only [getD, hl, Option.elim]⟩
  refine ⟨lensRestrict (B := Below κ m × (Fin n → D)) Θ (fun b => (b.1.1, getD b.2)) (fun b a => (trunc a.1, putD b.2 a.2)) P hget hP
    (fun b a ha => Prod.ext (tr _ ha.1) (gp _ _ ha.2))
    (fun b a a' => Prod.ext rfl (funext fun k => by simp only [putD]; split_ifs <;> rfl))
    (fun b => Prod.ext (Subtype.ext (tr _ b.1.2)) (funext fun k => by
      simp only [putD]; split_ifs with hk
      · simp only [getD, hk.choose_spec, Option.elim]
      · rfl)), fun t ds => ⟨tr _ ((hP _).1 (hget (t, ds))).1, fun k hk => dif_neg fun ⟨l, hl⟩ => hk l hl⟩⟩

theorem lift_zero {M k : ℕ} (C' : Finset (Fin M)) : Deal.lift C' (0 : Fin k → Fq) = 0 := by
  unfold Deal.lift
  rw [show Sum.elim (0 : Fin M → Fq) (0 : Fin k → Fq) = 0 from Sum.elim_zero_zero, map_zero]

section Move
variable {E : Rho → Mat} {π : State p L} {rid : Rid p} {ρ : Rho} {V : List (Input p.κ)} {c1 : Deal.Count}
theorem clear_below (ω : Table p L) : clear E π rid ρ V ω ∈ Below p.κ (prog E rid ρ).n := fun u hu => by
  unfold clear tapePoly
  rw [cut_ge _ hu, map_zero]

theorem honestPoly_add (v w : Fin p.M → Fq) : honestPoly (fun j => v j + w j) = honestPoly v + honestPoly w :=
  map_add (Lagrange.interpolate p.honest helperPt) v w

theorem honestPoly_move (hp : p.Ok) (τ : Fin p.M → ℕ → Fq) (e : ℕ → Fin p.κ → Fq) (u : ℕ) :
    honestPoly (fun j => (τ + (fun j u => (Deal.lift p.C' (e u)).eval (helperPt j)) : Fin p.M → ℕ → Fq) j u) =
      honestPoly (fun j => τ j u) + Deal.lift p.C' (e u) := by
  have e1 : honestPoly (fun j : Fin p.M => (Deal.lift p.C' (e u)).eval (helperPt j)) = Deal.lift p.C' (e u) :=
    honestPoly_eval_self hp ((Hide.lift_low hp.1 (card_C' hp) (e u)).1.trans_lt hp.D₀_lt_honest)
  simp only [Pi.add_apply]
  rw [honestPoly_add, e1]

theorem tapePoly_lt (ω : Table p L) {u : ℕ} (hu : u < (prog E rid ρ).n) :
    tapePoly E π rid ρ V ω u = honestPoly fun j => (read E π rid ρ V ω).1 j u := cut_lt _ hu
theorem tapePoly_ge (ω : Table p L) {u : ℕ} (hu : (prog E rid ρ).n ≤ u) : tapePoly E π rid ρ V ω u = 0 := cut_ge _ hu

theorem Moved.tapePoly (hp : p.Ok) {e : ℕ → Fin p.κ → Fq} (he : ∀ u, (prog E rid ρ).n ≤ u → e u = 0) {ω ω' : Table p L}
    (h : Moved E π rid ρ V e ω ω') (u : ℕ) : tapePoly E π rid ρ V ω' u = tapePoly E π rid ρ V ω u + Deal.lift p.C' (e u) := by
  rcases lt_or_ge u (prog E rid ρ).n with hu | hu
  · have h1 := tapePoly_lt (π := π) (V := V) ω' hu
    have h2 := tapePoly_lt (π := π) (V := V) ω hu
    have h3 := honestPoly_move hp (read E π rid ρ V ω).1 e u
    rw [← h.tape] at h3
    rw [h1, h2, h3]
  · rw [tapePoly_ge ω' hu, tapePoly_ge ω hu, he u hu, lift_zero, add_zero]
theorem Moved.clear (hp : p.Ok) {e : ℕ → Fin p.κ → Fq} (he : ∀ u, (prog E rid ρ).n ≤ u → e u = 0) {ω ω' : Table p L}
    (h : Moved E π rid ρ V e ω ω') : clear E π rid ρ V ω' = clear E π rid ρ V ω + e := by
  funext u s
  simp only [SignLift.clear, h.tapePoly hp he, map_add, Pi.add_apply]
  congr 1
  exact Deal.lift_eval_lane (Deal.hM hp.1) (Deal.hκ hp.1) _ _ s

attribute [local irreducible] tapePoly clear

/-- **The bijection of a signing batch.** The lanes that `idx` numbers take the hand-offs' draws of those numbers. The bijection
moves the table for a clear change `e` under which the run in the clear opens the same values and has the same `D` and void flags,
and gives each live lane so numbered the values of its draw; it keeps the other draws. -/
theorem exists_lambda (hH : Hide.Hides) (hp : p.Ok) (h : Cell E π rid ρ V c1) {n : ℕ}
    (idx : Fin rid.task.val × Fin p.κ → Option (Fin n)) (hinj : ∀ l l' k, idx l = some k → idx l' = some k → l = l') :
    ∃ Λ : Draws p L n ≃ Draws p L n, ∀ x, (Λ x).2.1 = x.2.1 ∧ (Λ x).2.2.1 = x.2.2.1 ∧ (Λ x).2.2.2.1 = x.2.2.2.1 ∧
      (∀ k, (∀ l, idx l ≠ some k) → (Λ x).2.2.2.2 k = x.2.2.2.2 k) ∧
      ∃ e, (∀ u, (prog E rid ρ).n ≤ u → e u = 0) ∧ Moved E π rid ρ V e x.1 (Λ x).1 ∧
        let c := Circuit.groups LinearMap.id rid.task.val (E ρ) (clear E π rid ρ V x.1)
        let c' := Circuit.groups LinearMap.id rid.task.val (E ρ) (clear E π rid ρ V x.1 + e)
        c'.opened = c.opened ∧ ∀ b, (c'.run.2 b).d = (c.run.2 b).d ∧ (c'.run.2 b).void = (c.run.2 b).void ∧
          ∀ s k, idx (b, s) = some k → (c.run.2 b).void s = false →
            (c'.run.2 b).lane s = (x.2.2.2.2 k).lane (E ρ) fun i => (c.run.2 b).d i s := by
  obtain ⟨Θ, t1, t2⟩ := Circuit.prepares p.κ rid.task.val (E ρ) (univ.filter fun l => (idx l).isSome)
  choose Φ hΦ using fun e : Below p.κ (prog E rid ρ).n => exists_move (L := L) hH hp h e.1 e.2
  obtain ⟨Θ', hΘ'⟩ := exists_restrict (m := (prog E rid ρ).n) Θ (0, 0, 0, 0) idx hinj t1 fun a l hl =>
    ((((t2 a.1 a.2).2 l.1).2.2 l.2).2 (.inl (by simp [hl]))).1
  obtain ⟨Λ, hΛ⟩ := exists_lift_family (fun ω : Table p L => (⟨clear E π rid ρ V ω, clear_below ω⟩ : Below p.κ (prog E rid ρ).n)) Φ
    (fun e ω => Subtype.ext ((hΦ e ω).clear hp e.2)) Θ'
  refine ⟨⟨fun x => ((Λ (x.1, x.2.2.2.2)).1, x.2.1, x.2.2.1, x.2.2.2.1, (Λ (x.1, x.2.2.2.2)).2),
    fun x => ((Λ.symm (x.1, x.2.2.2.2)).1, x.2.1, x.2.2.1, x.2.2.2.1, (Λ.symm (x.1, x.2.2.2.2)).2),
    fun x => by simp, fun x => by simp⟩, fun x => ⟨rfl, rfl, rfl, fun k hk => ?_, ?_⟩⟩
  · have e := congrArg Prod.snd (hΛ x.1 x.2.2.2.2).1
    show (Λ (x.1, x.2.2.2.2)).2 k = _
    rw [show (Λ (x.1, x.2.2.2.2)).2 = _ from e]
    exact (hΘ' _ _).2 k hk
  · have hm := hΦ ((Θ' (⟨clear E π rid ρ V x.1, clear_below x.1⟩, x.2.2.2.2)).1 - ⟨clear E π rid ρ V x.1, clear_below x.1⟩) x.1
    rw [← (hΛ x.1 x.2.2.2.2).2] at hm
    refine ⟨_, ((Θ' (⟨clear E π rid ρ V x.1, clear_below x.1⟩, x.2.2.2.2)).1 - ⟨clear E π rid ρ V x.1, clear_below x.1⟩).2, hm, ?_⟩
    rw [AddSubgroup.coe_sub, add_sub_cancel, (hΘ' _ _).1]
    obtain ⟨o1, o2⟩ := t2 (clear E π rid ρ V x.1) fun l => (idx l).elim (0, 0, 0, 0) x.2.2.2.2
    refine ⟨o1, fun b => ⟨(o2 b).1, (o2 b).2.1, fun s k hk hv => ?_⟩⟩
    rw [((o2 b).2.2 s).1, if_pos ⟨by simp [hk], hv⟩]
    simp only [hk, Option.elim]
end Move
end GyreHelped.Engine.SignLift
