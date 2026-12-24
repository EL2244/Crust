import Refine.MoulinMajorityFull.Proof.BatchNew
open Moulin moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

theorem bounds_loop_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts) (cs : alloc.vec.Vec circuit.Coin)
    (K : ℕ → Ys → List (List (Fp × Fp)))
    (hb : ∀ i (hi : i < cs.val.length), (segsOf cs.val[i].comparisons).map (·.length) = List.replicate 15 1 ∧
      (∀ ys, m.SegsAt ys (segsOf cs.val[i].comparisons) (K i ys)) ∧ m.SegsFree (segsOf cs.val[i].comparisons))
    (fit : m.Fits (2 * cs.val.length)) (hc : m.Spare (2 * cs.val.length)) :
    batch.Circuit.run_loop4 ⟨0#usize, alloc.vec.Vec.len cs⟩ cs c ⦃ z => ∃ m', Went pts c m z.2 m' (2 * cs.val.length) ∧
      m'.taken = m.taken ∧ m'.count = m.count + 2 * cs.val.length ∧ m'.products = m.products ∧ z.1.val.length = cs.val.length ∧
      (∀ i (hi : i < z.1.val.length), ∀ (hi' : i < cs.val.length), z.1.val[i] = { cs.val[i] with bounds := z.1.val[i].bounds } ∧
        z.1.val[i].bounds.val = m.count + 2 * i) ∧
      ∀ ys, Boards pts ys m m' ((List.range cs.val.length).flatMap fun i => lanesOf none 2 0 0 0 fun k => resultOf (K i ys) (13 + k)) ⦄ := by
  unfold batch.Circuit.run_loop4
  refine Fips.range_loop _ cs.val.length (fun k (z : alloc.vec.Vec circuit.Coin × program.Program) => ∃ m', Went pts c m z.2 m' (2 * k) ∧
      m'.taken = m.taken ∧ m'.count = m.count + 2 * k ∧ m'.products = m.products ∧ z.1.val.length = cs.val.length ∧
      (∀ i, k ≤ i → z.1.val[i]? = cs.val[i]?) ∧
      (∀ i (hi : i < z.1.val.length), ∀ (hi' : i < cs.val.length), i < k →
        z.1.val[i] = { cs.val[i] with bounds := z.1.val[i].bounds } ∧ z.1.val[i].bounds.val = m.count + 2 * i) ∧
      ∀ ys, Boards pts ys m m' ((List.range k).flatMap fun i => lanesOf none 2 0 0 0 fun k => resultOf (K i ys) (13 + k))) _ _ _
    (by simp) (by simp) ⟨m, ⟨h, .refl c, .refl m _, f⟩, rfl, by simp, rfl, rfl, fun _ _ => rfl,
      fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun ys => by simpa using (Quiet.refl m).boards f (.refl m 0) (ys := ys)⟩ ?_ ?_
  · rintro k it it' ⟨cs1, c1⟩ hk e ⟨m1, w1, t1, n1, p1, l1, same1, done1, bd1⟩
    simp only at w1 l1 same1 done1 bd1
    unfold batch.Circuit.run_loop4.body
    simp only [e, bind_tc_ok]
    have hk1 : k.val < cs1.val.length := by omega
    step as ⟨x, back, ex, eback⟩
    have e0 : cs1.val[k.val]? = cs.val[k.val]? := same1 k.val le_rfl
    have hx : x = cs.val[k.val]'(by omega) := by
      rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem (by omega)] at e0
      simp only [Option.some.injEq] at e0; rw [← e0]; simpa using ex
    obtain ⟨hlen, hK, hfree⟩ := hb k.val (by omega)
    have g1 := w1.grows
    refine spec_bind (bounds_spec w1.is w1.fine (fun ys => hx ▸ (hK ys).grows g1) (hx ▸ hfree.grows g1) (hx ▸ hlen)
      (Fits.after (fit.mono (show 2 * k.val + 2 ≤ 2 * cs.val.length by omega)) g1)
      ⟨by rw [n1]; have := hc.1; omega, by rw [p1]; have := hc.2; omega⟩) fun z hz => ?_
    obtain ⟨x', c2⟩ := z
    obtain ⟨m2, w2, t2, n2, p2, ex', hbd, bd2⟩ := hz
    refine (spec_ok _).2 ⟨_, rfl, m2, (w1.trans w2).mono (by omega), by rw [t2, t1], by rw [n2, n1]; ring, by rw [p2, p1],
      ?_, ?_, ?_, ?_⟩
    · simp [eback, l1]
    · intro i hi'
      simp only [eback, alloc.vec.Vec.set_val_eq]
      rw [List.getElem?_set_ne (by omega)]
      exact same1 i (by omega)
    · intro i hi' hi2 hik
      simp only [eback, alloc.vec.Vec.set_val_eq] at hi' ⊢
      rw [List.getElem_set]
      split
      · rename_i hik'
        subst hik'
        exact ⟨by rw [ex', hx], by rw [hbd, n1]⟩
      · rename_i hik'
        exact done1 i (by simpa using hi') hi2 (by omega)
    · intro ys
      rw [show List.range (k.val + 1) = List.range k.val ++ [k.val] from List.range_succ, List.flatMap_append]
      simpa [hx] using (bd1 ys).trans (bd2 ys)
  · rintro it ⟨cs1, c1⟩ e ⟨m1, w1, t1, n1, p1, l1, same1, done1, bd1⟩
    simp only at w1 l1 same1 done1 bd1
    unfold batch.Circuit.run_loop4.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, m1, w1, t1, n1, p1, l1, fun i hi hi' => done1 i hi hi' (by omega), bd1⟩

end Refine.MoulinMajorityFull.Batch
