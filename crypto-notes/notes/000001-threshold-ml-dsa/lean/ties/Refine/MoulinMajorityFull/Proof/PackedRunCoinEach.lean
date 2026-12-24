import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedRunCoinDefs
import Refine.MoulinMajorityFull.Proof.PackedShapeLayoutRead
open Moulin MoulinMajority moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

def Moves (m m' : Prog) (a b e : ℕ) : Prop := m'.taken false = m.taken false + a ∧ m'.taken true = m.taken true ∧
  m'.count = m.count + b ∧ m'.products = m.products + e
theorem rowsOf_succ {β : Type} (k : ℕ) (f : ℕ → List β) : rowsOf (k + 1) f = rowsOf k f ++ f k := by
  rw [rowsOf, List.range_succ, List.flatMap_append, List.flatMap_singleton]; rfl
theorem rowsOf_congr {β : Type} {k : ℕ} {f g : ℕ → List β} (h : ∀ i < k, f i = g i) : rowsOf k f = rowsOf k g :=
  List.flatMap_congr fun i hi => h i (List.mem_range.1 hi)

theorem each_coin {σ D α : Type} [Inhabited D] {pts : Bool → ℕ → Fp} (get : σ → program.Program) (put : σ → program.Program → σ)
    (gp : ∀ s c, get (put s c) = c) (pp : ∀ s c c', put (put s c) c' = put s c') (s₀ : σ) (pg : put s₀ (get s₀) = s₀)
    (call : circuit.Coin → program.Program → Result (circuit.Coin × program.Program))
    (body : core.ops.range.Range Usize × σ × Slice circuit.Coin →
      Result (ControlFlow (core.ops.range.Range Usize × σ × Slice circuit.Coin) (σ × Slice circuit.Coin)))
    (b1 : ∀ it it' i s cs, Fips.next it = ok (some i, it') → body (it, s, cs) = (do
      let (x, back) ← Slice.index_mut_usize cs i
      let (x1, c1) ← call x (get s)
      ok (cont (it', put s c1, back x1))))
    (b0 : ∀ it s cs, Fips.next it = ok (none, it) → body (it, s, cs) = ok (done (s, cs)))
    {m : Prog} (h : Is (get s₀) m) (f : m.Fine pts) (cs : Slice circuit.Coin) (a b e w : ℕ)
    (Post : Prog → ℕ → circuit.Coin → D → Prop) (hP : ∀ m m' k i x d, Post m i x d → m.Grows m' k → Post m' i x d)
    (Lin : ℕ → Ys → List (MoulinMajority.Program Fp α)) (Lout : D → Ys → List (MoulinMajority.Program Fp α))
    (J : ℕ → program.Program → Prop) (j0 : J 0 (get s₀))
    (hs : ∀ i (hi : i < cs.val.length) c1 m1, J i c1 → Went pts (get s₀) m c1 m1 (w * i) → Moves m m1 (a * i) (b * i) (e * i) →
      call cs.val[i] c1 ⦃ z => J (i + 1) z.2 ∧ ∃ m2 d, Went pts c1 m1 z.2 m2 w ∧ Moves m1 m2 a b e ∧ Post m2 i z.1 d ∧
        ∀ ys, Steps pts ys m1 m2 (Lin i ys) (Lout d ys) ⦄) :
    loop body (⟨0#usize, Slice.len cs⟩, s₀, cs) ⦃ z => (z.1 = put s₀ (get z.1) ∧ J cs.val.length (get z.1)) ∧ ∃ m', ∃ d : ℕ → D,
      Went pts (get s₀) m (get z.1) m' (w * cs.val.length) ∧ Moves m m' (a * cs.val.length) (b * cs.val.length) (e * cs.val.length) ∧
      z.2.val.length = cs.val.length ∧ (∀ i (hi : i < z.2.val.length), Post m' i z.2.val[i] (d i)) ∧
      ∀ ys, Steps pts ys m m' (rowsOf cs.val.length (Lin · ys)) (rowsOf cs.val.length fun i => Lout (d i) ys) ⦄ := by
  refine Fips.range_loop _ cs.val.length (fun k (z : σ × Slice circuit.Coin) => (z.1 = put s₀ (get z.1) ∧ J k (get z.1)) ∧ ∃ m', ∃ d : ℕ → D,
      Went pts (get s₀) m (get z.1) m' (w * k) ∧ Moves m m' (a * k) (b * k) (e * k) ∧ z.2.val.length = cs.val.length ∧
      (∀ i, k ≤ i → z.2.val[i]? = cs.val[i]?) ∧ (∀ i (hi : i < z.2.val.length), i < k → Post m' i z.2.val[i] (d i)) ∧
      ∀ ys, Steps pts ys m m' (rowsOf k (Lin · ys)) (rowsOf k fun i => Lout (d i) ys)) _ _ _ (by simp) (by simp)
    ⟨⟨pg.symm, j0⟩, m, fun _ => default, ⟨h, .refl _, .refl m _, f⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ _ => rfl,
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun ys => ((Quiet.refl m).boards f (.refl m 0) (ys := ys)).steps_nil⟩ ?_ ?_
  · rintro k it it' ⟨s1, cs1⟩ hk en ⟨⟨e1, j1⟩, m1, d1, w1, tk1, l1, same1, done1, st1⟩
    dsimp only at j1 e1 w1 l1 same1 done1
    rw [b1 _ _ _ _ _ en]
    have hk1 : k.val < cs1.val.length := by omega
    step as ⟨x, back, ex, eback⟩
    have hx : x = cs.val[k.val]'(by omega) := by
      have e0 := same1 k.val le_rfl
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem (by omega)] at e0
      simp only [Option.some.injEq] at e0; rw [← e0]; simpa using ex
    rw [hx]
    refine spec_bind (hs k.val hk _ m1 j1 w1 tk1) fun z hz => ?_
    obtain ⟨x', c2⟩ := z
    obtain ⟨j2, m2, d2, w2, tk2, p2, st2⟩ := hz
    refine (spec_ok _).2 ⟨_, rfl, by rw [gp, e1, pp], by rw [gp]; exact j2, m2, fun i => if i = k.val then d2 else d1 i, ?_, ?_, ?_, ?_, ?_, fun ys => ?_⟩
    · rw [gp]; exact (w1.trans w2).mono (by rw [Nat.mul_succ])
    · obtain ⟨a1, a2, a3, a4⟩ := tk1
      obtain ⟨b1, b2, b3, b4⟩ := tk2
      exact ⟨by rw [b1, a1]; ring, b2.trans a2, by rw [b3, a3]; ring, by rw [b4, a4]; ring⟩
    · simp [eback, l1]
    · intro i hi'
      simp only [eback, Slice.set_val_eq]
      rw [List.getElem?_set_ne (by omega)]
      exact same1 i (by omega)
    · intro i hi' hik
      simp only [eback, Slice.set_val_eq] at hi' ⊢
      rw [List.getElem_set]
      split
      · next e => subst e; rw [if_pos rfl]; exact p2
      · next e => rw [if_neg (Ne.symm e)]; exact hP _ _ _ _ _ _ (done1 i (by simpa using hi') (by omega)) w2.grows
    · rw [rowsOf_succ, rowsOf_succ]
      simp only [if_true]
      rw [rowsOf_congr (f := fun i => Lout (if i = k.val then d2 else d1 i) ys) (g := fun i => Lout (d1 i) ys) fun i hi => by
        rw [if_neg (by omega)]]
      exact (st1 ys).append (st2 ys)
  · rintro it ⟨s1, cs1⟩ en ⟨e1, m1, d1, w1, tk1, l1, -, done1, st1⟩
    rw [b0 _ _ _ en]
    exact (spec_ok _).2 ⟨_, rfl, e1, m1, d1, w1, tk1, l1, fun i hi => done1 i hi (l1 ▸ hi), st1⟩
end Refine.MoulinMajorityFull.PackedRun
