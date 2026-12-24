import GyreHelped.Engine.Proof.Carry.Key.Defs
import GyreHelped.Engine.Proof.Carry.Sign.Shift
import GyreHelped.Engine.Proof.Key.Moves
import GyreHelped.Engine.Proof.Basic
/-! # A move of the two takes of a batch of key generation, as a map of the table

A one-to-one map of the honest helpers' tapes and covers of two takes, each of whose moves the streams can carry (`TapeMove`),
lifts to a one-to-one map of the table that moves those two takes alone and keeps every dealing that an honest helper sends
(`lift_pair`). The change of each tape is read as the polynomial through `h + 1` honest helpers. -/
noncomputable section
namespace GyreHelped.Engine.KeyLink
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- A one-to-one map of values that a map reads lifts along an additive shift that realizes each of its moves. -/
def liftAlong {Ω S : Type} [AddCommGroup Ω] [AddCommGroup S] (read : Ω → S) (sh : S →+ Ω) (Ψ : S ≃ S)
    (h₁ : ∀ ω, read (ω + sh (Ψ (read ω) - read ω)) = Ψ (read ω))
    (h₂ : ∀ ω, read (ω + sh (Ψ.symm (read ω) - read ω)) = Ψ.symm (read ω)) : Ω ≃ Ω where
  toFun ω := ω + sh (Ψ (read ω) - read ω)
  invFun ω := ω + sh (Ψ.symm (read ω) - read ω)
  left_inv ω := by
    simp only [h₁, Equiv.symm_apply_apply]
    rw [add_assoc, ← map_add]; simp
  right_inv ω := by
    simp only [h₂, Equiv.apply_symm_apply]
    rw [add_assoc, ← map_add]; simp

/-- Maps that each keep what `other` reads, chosen by it, make one one-to-one map. -/
def fiberEquiv {Ω Θ : Type} (other : Ω → Θ) (Φ : Θ → Ω ≃ Ω) (h : ∀ θ ω, other (Φ θ ω) = other ω) : Ω ≃ Ω where
  toFun ω := Φ (other ω) ω
  invFun ω := (Φ (other ω)).symm ω
  left_inv ω := by simp only [h, Equiv.symm_apply_apply]
  right_inv ω := by
    have : other ((Φ (other ω)).symm ω) = other ω := by
      rw [← h (other ω) ((Φ (other ω)).symm ω), Equiv.apply_symm_apply]
    simp only [this, Equiv.apply_symm_apply]

theorem tapeMove_symm {g : Geometry} {Ch C' : Finset (Fin g.M)} {c₀ c₁ : Deal.Count} {x y : Hide.Tapes g.M}
    (h : TapeMove g Ch C' c₀ c₁ x y) : TapeMove g Ch C' c₀ c₁ y x := by
  have neg : ∀ P, Hide.LowMove g C' P → Hide.LowMove g C' (-P) := fun P hP =>
    ⟨by rw [natDegree_neg]; exact hP.1, fun j hj => by rw [eval_neg, hP.2 j hj, neg_zero]⟩
  refine ⟨fun u => ?_, fun u => ?_, fun k u => ?_, fun j u hu => (h.past₀ j u hu).symm, fun j u hu => (h.past₁ j u hu).symm,
    fun j u hu => (h.coverPast₀ j u hu).symm, fun j u hu => (h.coverPast₁ j u hu).symm, fun j k u hk => (h.coverRest j k u hk).symm⟩
  · obtain ⟨P, hP, e⟩ := h.tape₀ u
    exact ⟨-P, neg P hP, fun j => by rw [e j, eval_neg]; ring⟩
  · obtain ⟨P, hP, e⟩ := h.tape₁ u
    exact ⟨-P, neg P hP, fun j => by rw [e j, eval_neg]; ring⟩
  · obtain ⟨h1, h2⟩ := h.cover k u
    refine ⟨fun j hj => by have := h1 j hj; simp only at this ⊢; linear_combination -this, ?_⟩
    rw [show (fun j => x.2.2 j k u - y.2.2 j k u) = -fun j => y.2.2 j k u - x.2.2 j k u from funext fun j => by simp, map_neg, h2,
      neg_zero]

theorem geo_ok (hp : p.Ok) : (Key.geo p.M p.h).Ok := by
  obtain ⟨⟨hκ, -, hD, hM⟩, -⟩ := hp
  refine ⟨le_rfl, by simp, ?_, hM⟩
  unfold Geometry.D₀ at *
  simp only at *
  omega

theorem cellProc_party (sl : Key.Slots L) (π : State p L) (r : Run p) (b : Fin p.M) :
    (cellProc sl π r b).party = .inl b ∧ (cellProc sl π r b).run = r := by
  unfold cellProc
  cases h : π.keyProc (.inl b) r with
  | none => exact ⟨rfl, rfl⟩
  | some y => exact ⟨(keyProc_mem h).2.1, (keyProc_mem h).2.2⟩

/-- What the helper's process was delivered at take `k`. -/
def cellGot (sl : Key.Slots L) (π : State p L) (r : Run p) (b : Fin p.M) (k : ℕ) : Fin p.M → List Fq :=
  fun i => ((cellProc sl π r b).got.getD k fun _ => []) (.inl i)
theorem cellTape_eq (sl : Key.Slots L) (ω : Table p L) (π : State p L) (r : Run p) (b : Fin p.M) {k : ℕ} (hk : k < 5) :
    cellTape sl ω π r b k = Deal.tape (Key.geo p.M p.h) ((cellProc sl π r b).streams ω (.inr ()) k) (cellGot sl π r b k) b ∧
    cellCover sl ω π r b k = Deal.covers (Key.geo p.M p.h) (keyCount p.N sl.d k) ((cellProc sl π r b).streams ω (.inr ()) k)
      (cellGot sl π r b k) b := by
  have hc : (cellProc sl π r b).counts.getD k ⟨0, 0⟩ = keyCount p.N sl.d k := by
    simp [cellProc, List.getD_eq_getElem?_getD, hk]
  have ht : k < takesIn fiveTakes := hk
  unfold cellTape cellCover Proc.held
  rw [(cellProc_party sl π r b).1]
  simp only [if_pos ht, hc]
  exact ⟨rfl, rfl⟩

/-- The change of the tape and covers of take `i` of a pair, as polynomials through `J (h + 1)` and vectors. -/
def toMove (p : Setup) (i : ℕ) : Hide.Tapes p.M →+ ((ℕ → Fq[X]) × (ℕ → Fin p.M → Fq)) :=
  AddMonoidHom.mk' (fun e => (fun u => Lagrange.interpolate (p.J (p.h + 1)) helperPt fun j => if i = 0 then e.1 j u else e.2.1 j u,
      fun u j => e.2.2 j i u)) fun a b => by
    refine Prod.ext (funext fun u => ?_) rfl
    simp only [Prod.fst_add, Pi.add_apply]
    rw [← map_add]
    congr 1
    funext j
    split_ifs <;> rfl

theorem toMove_spec (hp : p.Ok) {c₀ c₁ : Deal.Count} {x y : Hide.Tapes p.M}
    (h : TapeMove (Key.geo p.M p.h) p.Ch p.C' c₀ c₁ x y) (i : ℕ) :
    SignLift.TakeMove (Key.geo p.M p.h) p.Ch (toMove p i (y - x)) ∧
      ∀ u j, ((toMove p i (y - x)).1 u).eval (helperPt j) = if i = 0 then y.1 j u - x.1 j u else y.2.1 j u - x.2.1 j u := by
  have hM := (geo_ok hp).2.2.2
  have key : ∀ u, ∃ P, Hide.LowMove (Key.geo p.M p.h) p.C' P ∧ (toMove p i (y - x)).1 u = P ∧
      ∀ j, P.eval (helperPt j) = if i = 0 then y.1 j u - x.1 j u else y.2.1 j u - x.2.1 j u := by
    intro u
    obtain ⟨P, hP, e⟩ : ∃ P, Hide.LowMove (Key.geo p.M p.h) p.C' P ∧
        ∀ j, P.eval (helperPt j) = if i = 0 then y.1 j u - x.1 j u else y.2.1 j u - x.2.1 j u := by
      split_ifs
      · obtain ⟨P, hP, e⟩ := h.tape₀ u
        exact ⟨P, hP, fun j => by rw [e j]; ring⟩
      · obtain ⟨P, hP, e⟩ := h.tape₁ u
        exact ⟨P, hP, fun j => by rw [e j]; ring⟩
    refine ⟨P, hP, Deal.interpolate_eq_of_agree _ _ (Deal.helper_inj hM).injOn P
      (Deal.degree_lt_of_natDegree_le hP.1 (by rw [Key.card_Jh p hp]; simp [Geometry.D₀])) fun j _ => ?_, e⟩
    rw [e j]
    split_ifs <;> rfl
  refine ⟨⟨fun u => ?_, fun u => h.cover i u⟩, fun u j => ?_⟩
  · obtain ⟨P, hP, e, -⟩ := key u
    rw [e]
    exact ⟨hP.1, fun j hj => hP.2 j (mem_union_left _ hj)⟩
  · obtain ⟨P, -, e, e'⟩ := key u
    rw [e, e']

/-- The tables agree but at the takes `k` and `k + 1` of run `r`'s key generation. -/
def PairOnly (r : Run p) (k : ℕ) (ω ω' : Table p L) : Prop :=
  ω'.2 = ω.2 ∧ ∀ s : Slot p, ¬ (s.1 = r ∧ s.2.1 = .inr () ∧ (s.2.2.1.val = k ∨ s.2.2.1.val = k + 1)) → ω'.1 s = ω.1 s

/-- **A move of two takes lifts to the table.** -/
theorem lift_pair (hp : p.Ok) (sl : Key.Slots L) (π : State p L) (r : Run p) {k : ℕ} (hk : k + 1 < 5)
    (hc : ∀ i < 2, (keyCount p.N sl.d (k + i)).random + (keyCount p.N sl.d (k + i)).cover ≤ 2 ^ 25)
    (Ψ : Hide.Tapes p.M ≃ Hide.Tapes p.M)
    (hΨ : ∀ x, TapeMove (Key.geo p.M p.h) p.Ch p.C' (keyCount p.N sl.d k) (keyCount p.N sl.d (k + 1)) x (Ψ x)) :
    ∃ Φ : Table p L ≃ Table p L, ∀ ω, cellPair sl (Φ ω) π r k = Ψ (cellPair sl ω π r k) ∧ PairOnly r k ω (Φ ω) ∧
      ∀ (x : Proc p 1) j i, i < 2 → x.run = r → j ∉ p.Ch →
        Deal.sent (Key.geo p.M p.h) (keyCount p.N sl.d (k + i)) (x.streams (Φ ω) (.inr ()) (k + i)) j =
          Deal.sent (Key.geo p.M p.h) (keyCount p.N sl.d (k + i)) (x.streams ω (.inr ()) (k + i)) j := by
  have hg := geo_ok hp
  have hCh : #p.Ch ≤ p.h := hp.2.2.2.2.1
  have hlen : 2 ^ 60 ≤ p.len := hp.2.2.2.2.2.2.2.2.2
  obtain ⟨S₀, s0, o0, m0⟩ := SignLift.exists_take_shift (L := L) (κ := 1) hg hCh hlen r (.inr ()) (k := k) (by omega)
    (keyCount p.N sl.d k) (hc 0 (by omega))
  obtain ⟨S₁, s1, o1, m1⟩ := SignLift.exists_take_shift (L := L) (κ := 1) hg hCh hlen r (.inr ()) (k := k + 1) (by omega) _
    (hc 1 (by omega))
  let sh : Hide.Tapes p.M →+ Table p L := S₀.comp (toMove p 0) + S₁.comp (toMove p 1)
  have hsh : ∀ e ω, ω + sh e = ω + S₀ (toMove p 0 e) + S₁ (toMove p 1 e) := fun e ω => (add_assoc _ _ _).symm
  have st0 : ∀ e ω (x : Proc p 1), x.run = r →
      x.streams (ω + sh e) (.inr ()) k = x.streams (ω + S₀ (toMove p 0 e)) (.inr ()) k := fun e ω x hx => by
    rw [hsh, o1 _ _ x k hx (by omega)]
  have st1 : ∀ e ω (x : Proc p 1), x.run = r →
      x.streams (ω + sh e) (.inr ()) (k + 1) = x.streams (ω + S₁ (toMove p 1 e)) (.inr ()) (k + 1) := fun e ω x hx => by
    rw [hsh, add_right_comm, o0 _ _ x (k + 1) hx (by omega)]
  have main : ∀ ω y, TapeMove (Key.geo p.M p.h) p.Ch p.C' (keyCount p.N sl.d k) (keyCount p.N sl.d (k + 1))
      (cellPair sl ω π r k) y → cellPair sl (ω + sh (y - cellPair sl ω π r k)) π r k = y := by
    intro ω y hy
    obtain ⟨t0, e0⟩ := toMove_spec hp hy 0
    obtain ⟨t1, e1⟩ := toMove_spec hp hy 1
    have run := fun b => (cellProc_party sl π r b).2
    refine Prod.ext (funext₂ fun b u => ?_) (Prod.ext (funext₂ fun b u => ?_) (funext₃ fun b i u => ?_))
    · by_cases h : b ∉ p.Ch ∧ u < filled (Key.geo p.M p.h) (keyCount p.N sl.d k).random
      · have a := ((m0 _ t0 ω _ (run b)).2 (cellGot sl π r b k) b h.1).1 u h.2
        rw [e0, if_pos rfl] at a
        simp only [cellPair, if_pos h] at a ⊢
        rw [(cellTape_eq sl _ π r b (by omega)).1, st0 _ _ _ (run b), a, (cellTape_eq sl _ π r b (by omega)).1]
        ring
      · have z : (cellPair sl ω π r k).1 b u = 0 := if_neg h
        refine (if_neg h).trans ?_
        by_cases hb : b ∈ p.Ch
        · obtain ⟨P, hP, e⟩ := hy.tape₀ u
          rw [e b, z, hP.2 b (mem_union_left _ hb), add_zero]
        · rw [hy.past₀ b u (by simpa [hb] using h), z]
    · by_cases h : b ∉ p.Ch ∧ u < filled (Key.geo p.M p.h) (keyCount p.N sl.d (k + 1)).random
      · have a := ((m1 _ t1 ω _ (run b)).2 (cellGot sl π r b (k + 1)) b h.1).1 u h.2
        rw [e1, if_neg one_ne_zero] at a
        simp only [cellPair, if_pos h] at a ⊢
        rw [(cellTape_eq sl _ π r b (by omega)).1, st1 _ _ _ (run b), a, (cellTape_eq sl _ π r b (by omega)).1]
        ring
      · have z : (cellPair sl ω π r k).2.1 b u = 0 := if_neg h
        refine (if_neg h).trans ?_
        by_cases hb : b ∈ p.Ch
        · obtain ⟨P, hP, e⟩ := hy.tape₁ u
          rw [e b, z, hP.2 b (mem_union_left _ hb), add_zero]
        · rw [hy.past₁ b u (by simpa [hb] using h), z]
    · by_cases h : b ∉ p.Ch ∧ i < 2 ∧ u < filled (Key.geo p.M p.h) (keyCount p.N sl.d (k + i)).cover
      · obtain ⟨hb, hi, hu⟩ := h
        have h : b ∉ p.Ch ∧ i < 2 ∧ u < filled (Key.geo p.M p.h) (keyCount p.N sl.d (k + i)).cover := ⟨hb, hi, hu⟩
        have z : (cellPair sl ω π r k).2.2 b i u = cellCover sl ω π r b (k + i) u := if_pos h
        refine (if_pos h).trans ?_
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · have a := ((m0 _ t0 ω _ (run b)).2 (cellGot sl π r b k) b hb).2 u hu
          rw [Nat.add_zero, (cellTape_eq sl _ π r b (by omega)).2, st0 _ _ _ (run b), a]
          rw [Nat.add_zero, (cellTape_eq sl _ π r b (by omega)).2] at z
          show _ + (y.2.2 b 0 u - (cellPair sl ω π r k).2.2 b 0 u) = _
          rw [z]; ring
        · have a := ((m1 _ t1 ω _ (run b)).2 (cellGot sl π r b (k + 1)) b hb).2 u hu
          rw [(cellTape_eq sl _ π r b (by omega)).2, st1 _ _ _ (run b), a]
          rw [(cellTape_eq sl _ π r b (by omega)).2] at z
          show _ + (y.2.2 b 1 u - (cellPair sl ω π r k).2.2 b 1 u) = _
          rw [z]; ring
      · have z : (cellPair sl ω π r k).2.2 b i u = 0 := if_neg h
        refine (if_neg h).trans ?_
        by_cases hb : b ∈ p.Ch
        · have := (hy.cover i u).1 b hb
          simp only at this
          rw [z, sub_zero] at this
          exact this.symm
        · by_cases hi : i < 2
          · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            · rw [hy.coverPast₀ b u (by simpa [hb] using h), z]
            · rw [hy.coverPast₁ b u (by simpa [hb] using h), z]
          · rw [hy.coverRest b i u (by omega), z]
  refine ⟨liftAlong (fun ω => cellPair sl ω π r k) sh Ψ (fun ω => main ω _ (hΨ _))
    (fun ω => main ω _ (by have := tapeMove_symm (hΨ (Ψ.symm (cellPair sl ω π r k))); rwa [Equiv.apply_symm_apply] at this)),
    fun ω => ⟨main ω _ (hΨ _), ⟨?_, fun s hs => ?_⟩, fun x j i hi hx hj => ?_⟩⟩
  · show (ω + sh _).2 = ω.2
    rw [hsh, Prod.snd_add, Prod.snd_add, (s0 _).1, (s1 _).1, add_zero, add_zero]
  · show (ω + sh _).1 s = ω.1 s
    rw [hsh, Prod.fst_add, Prod.fst_add, Pi.add_apply, Pi.add_apply, (s0 _).2 s fun h => hs ⟨h.1, h.2.1, .inl h.2.2⟩,
      (s1 _).2 s fun h => hs ⟨h.1, h.2.1, .inr h.2.2⟩, add_zero, add_zero]
  · show Deal.sent (Key.geo p.M p.h) _ (x.streams (ω + sh (Ψ (cellPair sl ω π r k) - cellPair sl ω π r k)) _ _) j = _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [Nat.add_zero, st0 _ _ x hx]
      exact funext fun j' => (m0 _ (toMove_spec hp (hΨ _) 0).1 ω x hx).1 j j' hj
    · rw [st1 _ _ x hx]
      exact funext fun j' => (m1 _ (toMove_spec hp (hΨ _) 1).1 ω x hx).1 j j' hj
end GyreHelped.Engine.KeyLink
