import GyreHelped.Engine.Proof.Carry.Sign.Cell
import GyreHelped.Engine.Proof.Carry.SignTheta
import GyreHelped.Engine.Proof.Hide.Main
/-! # The map of Hides, on the table

The honest helpers' tapes and covers of a passed batch, within the counts that it deals, are read from the table (`read`). A change of
them of the kind that `Deal.Moves` realizes (`Good`) is a shift of the batch's honest streams, additive in the change. So each map
`Ψ` of Hides lifts to a one-to-one map of the table that moves only the batch's streams, keeps every honest dealing, and moves the
tapes and covers as `Ψ` does (`exists_move`). -/
noncomputable section
namespace GyreHelped.Engine.SignLift
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- An equivalence of what `read` reads lifts along an additive section that realizes its changes. -/
def liftAlong {Ω S : Type} [AddCommGroup Ω] [AddCommGroup S] (read : Ω → S) (D : S →+ Ω) (G : S → Prop) (hG : ∀ d, G d → G (-d))
    (hr : ∀ ω d, G d → read (ω + D d) = read ω + d) (Ψ : S ≃ S) (hΨ : ∀ a, G (Ψ a - a)) : Ω ≃ Ω where
  toFun ω := ω + D (Ψ (read ω) - read ω)
  invFun ω := ω + D (Ψ.symm (read ω) - read ω)
  left_inv ω := by
    simp only [hr _ _ (hΨ _), add_sub_cancel, Equiv.symm_apply_apply, add_assoc, ← map_add]
    simp
  right_inv ω := by
    have h : G (Ψ.symm (read ω) - read ω) := by simpa using hG _ (hΨ (Ψ.symm (read ω)))
    simp only [hr _ _ h, add_sub_cancel, Equiv.apply_symm_apply, add_assoc, ← map_add]
    simp

/-- A sequence below the place `m`, and zero from there on. -/
def cut {α : Type} [Zero α] (m : ℕ) (f : ℕ → α) (u : ℕ) : α := @ite _ (u < m) (propDecidable _) (f u) 0
theorem cut_lt {α : Type} [Zero α] {m u : ℕ} (f : ℕ → α) (h : u < m) : cut m f u = f u := if_pos h
theorem cut_ge {α : Type} [Zero α] {m u : ℕ} (f : ℕ → α) (h : m ≤ u) : cut m f u = 0 := if_neg (not_lt.2 h)

section Defs
variable (E : Rho → Mat) (π : State p L) (rid : Rid p) (ρ : Rho) (V : List (Input p.κ))
/-- The counts of the batch's take `k`. -/
def cnt (k : ℕ) : Deal.Count := (Hide.dealings ((prog E rid ρ).skeleton p.toGeometry) V).getD k ⟨0, 0⟩
/-- The random sharings and the covers that take `k` extracts. -/
def bR (k : ℕ) : ℕ := (p.M - p.h) * Deal.dealings p.toGeometry (cnt E rid ρ V k).random
def bC (k : ℕ) : ℕ := (p.M - p.h) * Deal.dealings p.toGeometry (cnt E rid ρ V k).cover
/-- What helper `b` holds from its take `k` of the batch in the cell. -/
def heldIn (ω : Table p L) (b : Fin p.M) (k : ℕ) : (ℕ → Fq) × (ℕ → Fq) :=
  ((π.member rid b).map fun y => y.held ω (dealOf rid) y.view k).getD 0
/-- The helpers' tapes and covers of the batch in the cell, within the counts that it deals. -/
def read (ω : Table p L) : Hide.Tapes p.M :=
  (fun j => cut (bR E rid ρ V 0) (heldIn π rid ω j 0).1, fun j => cut (bR E rid ρ V 1) (heldIn π rid ω j 1).1,
    fun j k => cut (bC E rid ρ V k) (heldIn π rid ω j k).2)
/-- A change of a tape by polynomials of degree at most `D₀` that are zero on `C'`, and zero from place `m` on. -/
def LowTape (m : ℕ) (d : Fin p.M → ℕ → Fq) : Prop := ∃ P : ℕ → Fq[X], (∀ u, Hide.LowMove p.toGeometry p.C' (P u)) ∧
  (∀ u, m ≤ u → P u = 0) ∧ d = fun j u => (P u).eval (helperPt j)
/-- A change of the tapes and covers that the batch's takes can make. -/
def Good (d : Hide.Tapes p.M) : Prop := LowTape (bR E rid ρ V 0) d.1 ∧ LowTape (bR E rid ρ V 1) d.2.1 ∧
  (∀ k u, Hide.CoverMove p.toGeometry p.Ch fun j => d.2.2 j k u) ∧ ∀ k u, bC E rid ρ V k ≤ u → ∀ j, d.2.2 j k u = 0
end Defs

/-- The change of take `k`, as polynomials through the honest helpers and vectors of covers. -/
def toMove (k : ℕ) : Hide.Tapes p.M →+ (ℕ → Fq[X]) × (ℕ → Fin p.M → Fq) :=
  AddMonoidHom.mk' (fun d => (fun u => honestPoly fun j => (if k = 0 then d.1 else d.2.1) j u, fun u j => d.2.2 j k u)) fun a b => by
    refine Prod.ext (funext fun u => ?_) rfl
    simp only [honestPoly, Prod.fst_add, Pi.add_apply, ← map_add]
    congr 1
    funext j
    split_ifs <;> rfl

theorem Ch_subset_C' (p : Setup) : p.Ch ⊆ p.C' := subset_union_left
theorem card_C' (hp : p.Ok) : #p.C' = p.h := by
  have hf := Deal.ok_facts hp.1
  have hCh : #p.Ch ≤ p.h := hp.2.2.2.2.1
  unfold Setup.C'
  rw [card_union_of_disjoint (disjoint_left.2 fun j hj hj' => by simp [firstOut, hj] at hj'),
    OneKey.card_firstOut _ (by omega)]
  omega

theorem LowTape.neg {m : ℕ} {d : Fin p.M → ℕ → Fq} (h : LowTape m d) : LowTape m (-d) := by
  obtain ⟨P, h1, h2, rfl⟩ := h
  exact ⟨fun u => -P u, fun u => ⟨by simpa using (h1 u).1, fun j hj => by simp [(h1 u).2 j hj]⟩, fun u hu => by simp [h2 u hu],
    by funext j u; simp⟩
theorem LowTape.poly (hp : p.Ok) {m : ℕ} {d : Fin p.M → ℕ → Fq} (h : LowTape m d) :
    (∀ u, (honestPoly fun j => d j u).natDegree ≤ p.D₀ ∧ ∀ j ∈ p.Ch, (honestPoly fun j => d j u).eval (helperPt j) = 0) ∧
    (∀ u j, (honestPoly fun j => d j u).eval (helperPt j) = d j u) ∧ (∀ j ∈ p.Ch, ∀ u, d j u = 0) ∧ ∀ j u, m ≤ u → d j u = 0 := by
  obtain ⟨P, h1, h2, rfl⟩ := h
  have e : ∀ u, (honestPoly fun j : Fin p.M => (P u).eval (helperPt j)) = P u := fun u =>
    honestPoly_eval_self hp ((h1 u).1.trans_lt hp.D₀_lt_honest)
  simp only [e]
  exact ⟨fun u => ⟨(h1 u).1, fun j hj => (h1 u).2 j (Ch_subset_C' p hj)⟩, fun _ _ => trivial,
    fun j hj u => (h1 u).2 j (Ch_subset_C' p hj), fun j u hu => by rw [h2 u hu, eval_zero]⟩

section Move
variable {E : Rho → Mat} {π : State p L} {rid : Rid p} {ρ : Rho} {V : List (Input p.κ)} {c1 : Deal.Count}

theorem Good.neg {d : Hide.Tapes p.M} (h : Good E rid ρ V d) : Good E rid ρ V (-d) :=
  ⟨h.1.neg, h.2.1.neg, fun k u => ⟨fun j hj => by simp [(h.2.2.1 k u).1 j hj],
    (map_neg (throughLanes p.κ univ) fun j => d.2.2 j k u).trans (by rw [(h.2.2.1 k u).2, neg_zero])⟩, fun k u hu j => by simp [h.2.2.2 k u hu j]⟩
theorem Good.takeMove (hp : p.Ok) {d : Hide.Tapes p.M} (h : Good E rid ρ V d) {k : ℕ} (hk : k < 2) :
    TakeMove ⟨p.M, p.h, p.κ⟩ p.Ch (toMove k d) := by
  refine ⟨fun u => ?_, fun u => h.2.2.1 k u⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  exacts [(h.1.poly hp).1 u, (h.2.1.poly hp).1 u]

theorem Cell.cnt (h : Cell E π rid ρ V c1) : cnt E rid ρ V 0 = ⟨(prog E rid ρ).n, (prog E rid ρ).nC⟩ ∧ cnt E rid ρ V 1 = c1 ∧
    ∀ k, 2 ≤ k → cnt E rid ρ V k = ⟨0, 0⟩ := by
  unfold SignLift.cnt
  rw [h.deals]
  exact ⟨rfl, rfl, fun k hk => List.getD_eq_default _ _ (by simpa using hk)⟩

/-- **A good change is a shift of the batch's honest streams**, additive in the change, which keeps every honest dealing. -/
theorem exists_shift (hp : p.Ok) (h : Cell E π rid ρ V c1) : ∃ D : Hide.Tapes p.M →+ Table p L,
    (∀ d ω, BatchOff rid (ω + D d) ω) ∧ ∀ d, Good E rid ρ V d → ∀ ω : Table p L,
      read E π rid ρ V (ω + D d) = read E π rid ρ V ω + d ∧
      ∀ (x : Proc p p.κ) k i j, x.run = rid.run → k < 2 → i ∉ p.Ch →
        Deal.sent p.toGeometry (cnt E rid ρ V k) (x.streams (ω + D d) (dealOf rid) k) i j =
          Deal.sent p.toGeometry (cnt E rid ρ V k) (x.streams ω (dealOf rid) k) i j := by
  have hlen : 2 ^ 60 ≤ p.len := hp.2.2.2.2.2.2.2.2.2
  obtain ⟨e0, e1, e2⟩ := h.cnt
  obtain ⟨S₀, a0, b0, c0⟩ := exists_take_shift (L := L) (κ := p.κ) hp.1 hp.2.2.2.2.1 hlen rid.run (dealOf rid) (k := 0) (by omega)
    (cnt E rid ρ V 0) (by rw [e0]; exact h.cap)
  obtain ⟨S₁, a1, b1, c1'⟩ := exists_take_shift (L := L) (κ := p.κ) hp.1 hp.2.2.2.2.1 hlen rid.run (dealOf rid) (k := 1) (by omega)
    (cnt E rid ρ V 1) (by rw [e1]; exact h.small)
  refine ⟨S₀.comp (toMove 0) + S₁.comp (toMove 1), fun d ω => ⟨fun sl hsl => ?_, ?_⟩, fun d hd ω => ?_⟩
  · show ω.1 sl + ((S₀ (toMove 0 d)).1 sl + (S₁ (toMove 1 d)).1 sl) = _
    rw [(a0 _).2 sl fun e => hsl ⟨e.1, e.2.1⟩, (a1 _).2 sl fun e => hsl ⟨e.1, e.2.1⟩, add_zero, add_zero]
  · show ω.2 + ((S₀ (toMove 0 d)).2 + (S₁ (toMove 1 d)).2) = _
    rw [(a0 _).1, (a1 _).1, add_zero, add_zero]
  have s0 : ∀ x : Proc p p.κ, x.run = rid.run → x.streams (ω + (S₀.comp (toMove 0) + S₁.comp (toMove 1)) d) (dealOf rid) 0 =
      x.streams (ω + S₀ (toMove 0 d)) (dealOf rid) 0 := fun x hx => by
    rw [← b1 (toMove 1 d) (ω + S₀ (toMove 0 d)) x 0 hx (by omega), add_assoc]; rfl
  have s1 : ∀ x : Proc p p.κ, x.run = rid.run → x.streams (ω + (S₀.comp (toMove 0) + S₁.comp (toMove 1)) d) (dealOf rid) 1 =
      x.streams (ω + S₁ (toMove 1 d)) (dealOf rid) 1 := fun x hx => by
    rw [← b0 (toMove 0 d) (ω + S₁ (toMove 1 d)) x 1 hx (by omega), add_assoc, add_comm (S₁ _)]; rfl
  have m0 := c0 _ (hd.takeMove hp (k := 0) (by omega)) ω
  have m1 := c1' _ (hd.takeMove hp (k := 1) (by omega)) ω
  refine ⟨?_, fun x k i j hx hk hi => ?_⟩
  swap
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [s0 x hx]; exact (m0 x hx).1 i j hi
    · rw [s1 x hx]; exact (m1 x hx).1 i j hi
  have held : ∀ j, j ∉ p.Ch → ∀ k < 2,
      (∀ u < bR E rid ρ V k, (heldIn π rid (ω + (S₀.comp (toMove 0) + S₁.comp (toMove 1)) d) j k).1 u =
        (heldIn π rid ω j k).1 u + ((toMove k d).1 u).eval (helperPt j)) ∧
      ∀ u < bC E rid ρ V k, (heldIn π rid (ω + (S₀.comp (toMove 0) + S₁.comp (toMove 1)) d) j k).2 u =
        (heldIn π rid ω j k).2 u + (toMove k d).2 u j := by
    intro j hj k hk
    obtain ⟨y, hy⟩ := h.mem j hj
    obtain ⟨-, h1, -, h3, -⟩ := member_iff.1 hy
    have ht := h.takes_of hy
    have hc := h.counts j y hy
    simp only [heldIn, hy, Option.map_some, Option.getD_some, Proc.held, h1, if_pos (show k < takesIn y.view by omega)]
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [s0 y h3, hc.1, ← e0]; exact (m0 y h3).2 _ j hj
    · rw [s1 y h3, hc.2, ← e1]; exact (m1 y h3).2 _ j hj
  have bad : ∀ j ∈ p.Ch, ∀ ω k, heldIn π rid ω j k = 0 := fun j hj ω k => by simp [heldIn, h.none j hj]
  have p0 := hd.1.poly hp
  have p1 := hd.2.1.poly hp
  refine Prod.ext (funext fun j => funext fun u => ?_) (Prod.ext (funext fun j => funext fun u => ?_)
    (funext fun j => funext fun k => funext fun u => ?_)) <;> simp only [read, cut, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
    split_ifs with hu
  · by_cases hj : j ∈ p.Ch
    · simp [bad j hj, p0.2.2.1 j hj]
    · rw [(held j hj 0 (by omega)).1 u hu]; exact congrArg _ (p0.2.1 u j)
  · rw [p0.2.2.2 j u (by omega), add_zero]
  · by_cases hj : j ∈ p.Ch
    · simp [bad j hj, p1.2.2.1 j hj]
    · rw [(held j hj 1 (by omega)).1 u hu]; exact congrArg _ (p1.2.1 u j)
  · rw [p1.2.2.2 j u (by omega), add_zero]
  · by_cases hj : j ∈ p.Ch
    · simp [bad j hj, (hd.2.2.1 k u).1 j hj]
    · have hk : k < 2 := by
        by_contra hk
        have := (dealings_le hp.1 0).1
        simp only [bC, e2 k (by omega)] at hu
        rw [show Deal.dealings p.toGeometry 0 = 0 by omega] at hu
        simp at hu
      rw [(held j hj k hk).2 u hu]; rfl
  · rw [hd.2.2.2 k u (by omega), add_zero]

variable (E π rid ρ V) in
/-- The table `ω'` is `ω` moved for the clear change `e`: only the batch's streams move, the program's tape moves by `lift C' e`, each
honest dealing stays, and each honest helper sends the same at every prefix of `V` wherever the premises of Hides hold on `ω`. -/
structure Moved (e : ℕ → Fin p.κ → Fq) (ω ω' : Table p L) : Prop where
  off : BatchOff rid ω' ω
  tape : (read E π rid ρ V ω').1 = (read E π rid ρ V ω).1 + fun j u => (Deal.lift p.C' (e u)).eval (helperPt j)
  sent : ∀ (x : Proc p p.κ) k i j, x.run = rid.run → k < 2 → i ∉ p.Ch →
    Deal.sent p.toGeometry (cnt E rid ρ V k) (x.streams ω' (dealOf rid) k) i j =
      Deal.sent p.toGeometry (cnt E rid ρ V k) (x.streams ω (dealOf rid) k) i j
  sends : ∀ T : ℕ → Fq[X], (∀ u, (T u).natDegree ≤ p.D₀) →
    (∀ j ∉ p.Ch, ∀ u < (prog E rid ρ).n, (read E π rid ρ V ω).1 j u = (T u).eval (helperPt j)) →
    Hide.programShown V <+: Circ.opened ((prog E rid ρ).circ LinearMap.id fun u => toLanes p.κ (T u)) →
    Circ.opened ((prog E rid ρ).circ LinearMap.id fun u => toLanes p.κ (T u) + e u) =
      Circ.opened ((prog E rid ρ).circ LinearMap.id fun u => toLanes p.κ (T u)) →
    ∀ j ∉ p.Ch, ∀ W, W <+: V →
      Hide.sends ((prog E rid ρ).at p.toGeometry j ((read E π rid ρ V ω).1 j) ((read E π rid ρ V ω).2.1 j))
        ((read E π rid ρ V ω).2.2 j) W =
      Hide.sends ((prog E rid ρ).at p.toGeometry j ((read E π rid ρ V ω').1 j) ((read E π rid ρ V ω').2.1 j))
        ((read E π rid ρ V ω').2.2 j) W

/-- **The map of Hides for the clear change `e`, on the table.** -/
theorem exists_move (hH : Hide.Hides) (hp : p.Ok) (h : Cell E π rid ρ V c1) (e : ℕ → Fin p.κ → Fq)
    (he : ∀ u, (prog E rid ρ).n ≤ u → e u = 0) : ∃ Φ : Table p L ≃ Table p L, ∀ ω, Moved E π rid ρ V e ω (Φ ω) := by
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := hH p.toGeometry p.Ch p.C' (prog E rid ρ) V e hp.1 (Ch_subset_C' p) (card_C' hp)
    (signProg_natural _ _ _) (signProg_counted _ _ _) he
  obtain ⟨D, d1, d2⟩ := exists_shift hp h
  have hG : ∀ a, Good E rid ρ V (Ψ a - a) := fun a => by
    refine ⟨⟨fun u => Deal.lift p.C' (e u), fun u => Hide.lift_low hp.1 (card_C' hp) _, fun u hu => ?_, ?_⟩, ?_, h3 a,
      fun k u hu j => sub_eq_zero.2 (h4 a k u hu j)⟩
    · have := (dealings_le hp.1 (prog E rid ρ).n).2
      simp only [bR, h.cnt.1] at hu
      simp only [he u (this.trans hu), Deal.lift]
      rw [show Sum.elim (0 : Fin p.M → Fq) (0 : Fin p.κ → Fq) = 0 from Sum.elim_zero_zero, map_zero]
    · rw [Prod.fst_sub, h1 a, add_sub_cancel_left]
    · obtain ⟨T, t1, t2, t3⟩ := h2 a
      exact ⟨T, t1, t2, by rw [Prod.snd_sub, Prod.fst_sub, t3, add_sub_cancel_left]⟩
  refine ⟨liftAlong (read E π rid ρ V) D (Good E rid ρ V) (fun _ => Good.neg) (fun ω d hd => (d2 d hd ω).1) Ψ hG, fun ω => ?_⟩
  have e1 : read E π rid ρ V (liftAlong (read E π rid ρ V) D (Good E rid ρ V) (fun _ => Good.neg) (fun ω d hd => (d2 d hd ω).1) Ψ hG ω) =
      Ψ (read E π rid ρ V ω) := ((d2 _ (hG _) ω).1).trans (add_sub_cancel _ _)
  exact ⟨d1 _ ω, by rw [e1]; exact h1 _, (d2 _ (hG _) ω).2,
    fun T t1 t2 t3 t4 j hj W hW => by rw [e1]; exact (h5 _ T t1 t2 t3 t4 j hj W hW).2⟩
end Move
end GyreHelped.Engine.SignLift
