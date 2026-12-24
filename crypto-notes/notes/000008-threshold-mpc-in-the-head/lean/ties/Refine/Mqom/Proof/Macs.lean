import Refine.Mqom.Proof.SharingDeal
import Refine.Mqom.Spec.Planes
/-! Key shares, the factors of the tag, and the MACs -/
namespace Refine.Mqom
open Faest hiding Params PK
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom TfCore mqom_threshold Faest.Thr.Shamir Rounds
open Selection.Thr

theorem factors' : Factors := by
  intro P seeded _ n t corrupt w₁ w₂ ξ rows h
  have (side : Usize) (hs : side.val < 2) : key.factors rows side ⦃ y =>
      y.val = if side.val = 0 then [ξ, ξ * ξ] else [ξ * ξ * (ξ * ξ) + w₁, w₂] ⦄ := by
    unfold key.factors
    step*
    obtain e | e : side.val = 0 ∨ side.val = 1 := by omega
    all_goals simp_all [Array.make]
  obtain ⟨x, e1, h1⟩ := spec_imp_exists (this 0#usize (by simp))
  obtain ⟨z, e2, h2⟩ := spec_imp_exists (this 1#usize (by simp))
  refine ⟨x, z, e1, e2, h1, h2, ?_⟩
  simp [Protocol.tag, GF.sumOver, List.finRange_succ, GF.pow_succ, GF.pow_zero]
  grind

theorem secrets_eq : key.SECRETS = 4#usize := by simp [key.SECRETS]

theorem weighs' : Weighs := by
  intro P seeded _ n t corrupt G k q Q i hq hi
  refine spec_imp_exists ?_
  have hs (j : Fin n) (h : Q[j] = true) : j.val < 256 := by
    have := hq j.val
    by_contra hj
    rw [Nat.testBit_lt_two_pow (x := q.val) (Nat.lt_of_lt_of_le (show q.val < 2 ^ 32 by scalar_tac)
      (Nat.pow_le_pow_right (by omega) (by omega)))] at this
    simp [Vector.getD] at this
    exact absurd h (by simpa [show j.val < G.n from j.isLt] using this)
  unfold key.KeyShare.summands sharing.weight key.KeyShare.summands_loop
  step as ⟨v, hv⟩
  step with coeff_spec as ⟨w, hw⟩
  rw [hv, hq.ones, hi, coeff, List.map_map] at hw
  replace hw : w = G.weight (G.members Q) i := hw.trans (weight_points _ i (by scalar_tac) hs)
  rw [← hw, secrets_eq]
  refine spec_mono (fill_loop _ (fun j x => x = w * k.secrets.val[j]!) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro j it it' x _ hj e _ h
    have := h j.val (.inr le_rfl)
    have hj : j.val < 4 := by simpa using hj
    simp only [key.KeyShare.summands_loop.body, e, bind_tc_ok]
    step*
    simp_all
  · intro it it' x e
    simp [key.KeyShare.summands_loop.body, e]
  · refine List.ext_getElem (by simp) fun j h _ => ?_
    simpa [h, show j < 4 by simpa using h] using hr.1 j (by simp) (by simpa using h)

/-- Horner's rule on entries number `c` modulo 4, from entry `k` on. -/
def horner (x : K) (c : Nat) : (k : Nat) → List K → K
  | _, [] => 0
  | k, a :: l => if k % 4 = c then (horner x c (k + 1) l + a) * x else horner x c (k + 1) l

theorem horner_rows (x : K) (c : Fin 4) {u : Nat} (r : Vector (Vector K 4) u) (k : Nat) :
    horner x c (4 * k) (r.toList.flatMap (·.toList)) = GF.sumOver fun d : Fin u => r[d][c] * x ^ (d.val + 1) := by
  obtain ⟨⟨l⟩, rfl⟩ := r
  induction l generalizing k with
  | nil => rfl
  | cons v l ih =>
    have := ih (k + 1)
    have e : (4 * k) % 4 = 0 ∧ (4 * k + 1) % 4 = 1 ∧ (4 * k + 1 + 1) % 4 = 2 ∧ (4 * k + 1 + 1 + 1) % 4 = 3 ∧
      4 * k + 1 + 1 + 1 + 1 = 4 * (k + 1) := by omega
    have s : (GF.sumOver fun d : Fin l.length => l[d][c] * x ^ (d.val + 1 + 1)) =
        (GF.sumOver fun d : Fin l.length => l[d][c] * x ^ (d.val + 1)) * x := by
      rw [GF.mul_comm, ← sumOver_mul]; exact sumOver_congr fun d => by rw [GF.pow_succ _ (d.val + 1)]; grind
    simp only [Vector.toList_mk, List.flatMap_cons, toList_eq_tab v 0, tab, List.range_succ, List.range_zero, List.nil_append,
      List.map_cons, List.map_nil, List.cons_append, horner, e] at this ⊢
    rw [this]
    show _ = GF.sumOver fun d : Fin (l.length + 1) => (v :: l)[d.val][c] * x ^ (d.val + 1)
    simp only [GF.sumOver, List.finRange_succ, List.foldr_cons, List.foldr_map, Fin.val_succ, List.getElem_cons_succ] at s ⊢
    match c with
    | 0 | 1 | 2 | 3 => simp [GF.pow_succ, GF.pow_zero, Vector.getD] at s ⊢; grind

theorem sharesKey' : SharesKey := by
  intro P seeded _ n t corrupt G x r i secrets coins me hx hr hi
  refine spec_imp_exists ?_
  unfold key.shares key.shares_loop0 key.shares_loop1
  step as ⟨g, hg⟩
  step as ⟨p, hp⟩
  have first : loop (fun (iter1, shares1) => key.shares_loop0.body coins p iter1 shares1)
      (⟨0#usize, coins.len⟩, Array.repeat 4#usize g) ⦃ y => ∀ c < 4, y.val[c]! = horner p c 0 coins.val ⦄ := by
    refine index_loop _ (fun k (y : Std.Array K 4#usize) => ∀ c < 4,
      y.val[c]! = horner p c (coins.val.length - k) (coins.val.drop (coins.val.length - k))) _ _ _ _ (by simp) ?_ ?_ ?_
    · intro c hc; simp [hg, horner, hc, -List.reduceReplicate]
    · intro j it it' y hj e h
      have hj : j.val < coins.val.length := by simpa using hj
      simp only [key.shares_loop0.body, e, bind_tc_ok, secrets_eq]
      step as ⟨i2, h2⟩
      step as ⟨u, ha⟩
      have ha : u.val = coins.val.length - (j.val + 1) := by scalar_tac
      step as ⟨i3, h3⟩
      have := Nat.mod_lt u.val (show 0 < 4 by omega)
      step*
      refine ⟨_, rfl, fun c hc => ?_⟩
      rw [← ha, List.drop_eq_getElem_cons (by omega), horner, show u.val + 1 = coins.val.length - j.val by omega, ← h c hc]
      split <;> simp_all
    · intro it it' y e h
      simpa [key.shares_loop0.body, e] using h
  step with first as ⟨y, hy⟩
  rw [secrets_eq]
  have hl : secrets.val.length = 4 := by simp [hx]
  refine spec_mono (fill_loop _ (fun j v => v = y.val[j]! + secrets.val[j]!) _ _ _ (by simp) (by simp) ?_ ?_) fun z hz => ?_
  · intro j it it' x _ hj e _ h
    have := h j.val (.inr le_rfl)
    have hj : j.val < 4 := by simpa using hj
    simp only [key.shares_loop1.body, e, bind_tc_ok]
    step*
    simp_all
  · intro it it' x e
    simp [key.shares_loop1.body, e]
  · refine List.ext_getElem (by simp) fun j h _ => ?_
    have hj : j < 4 := by simpa using h
    have := hz.1 j (by simp) (by simpa using h)
    rw [hy j hj, hr, horner_rows p ⟨j, hj⟩ r 0, hp, hi, GF.add_comm] at this
    simpa [h, hx, hj, Protocol.shareOf, pointOf] using this

theorem mac_shift (δ : Vector K (4 + 2)) (β : K) (a p : Vector K 4) : β + ip δ (plus a p ++ (zeros : Vector K 2)) +
    (Vector.ofFn fun e : Fin 4 => δ[e.val] * p[e]).toList.sum = β + ip δ (a ++ (zeros : Vector K 2)) := by
  simp [ip_two, GF.sumOver, List.finRange_succ, plus_nat, List.ofFn_succ, Vector.toList_ofFn, GF.mul_add]
  grind

theorem macs' : Macs := by
  intro P seeded _ n t corrupt G signers a b c z x y products keys hn hx hy hp hk
  have := usize_big
  have lk : keys.val.length = signers.length := by simpa using congrArg List.length hk
  have : presign.coefficients x y products keys ⦃ out => out.val = a.toList ++
      signers.flatMap (fun j => [G.mac c[j] b zeros + (z j).toList.sum, c[j].δ[4], c[j].δ[5]]) ⦄ := by
    unfold presign.coefficients presign.coefficients_loop
    step
    step with a_spec as ⟨u, hu⟩
    subst hu
    step
    step with extend_spec as ⟨v, hv⟩
    · exact fun _ _ => rfl
    · simp [alloc.vec.Vec.with_capacity, hx]; omega
    refine index_loop _ (fun k (o : alloc.vec.Vec K) => o.val.length = 4 + 3 * k ∧ o.val = a.toList ++ (signers.take k).flatMap
      (fun j => [G.mac c[j] b zeros + (z j).toList.sum, c[j].δ[4], c[j].δ[5]])) _ _ _ _ (by simp)
      (by simp [hv, hx, alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro i it it' o hi e ⟨hl, ho⟩
      have hi : i.val < signers.length := by simpa [lk] using hi
      have h1 := flatMap_slice (fun j => (z j).toList) (k := 4) signers (by simp) hi
      have h2 : keys.val[i.val].val = c[signers[i.val]].δ.toList ++ [c[signers[i.val]].β] := by
        have := congrArg (·[i.val]?) hk
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (lk ▸ hi), Option.map_some] at this
        exact Option.some.inj this
      have lp : products.val.length = 4 * signers.length := by rw [hp, length_flatMap' (k := 4)]; simp
      have h3 (e : Nat) (he : e < 4) : products.val[4 * i.val + e]'(by omega) = (z signers[i.val])[e] := by
        simpa [← hp, he, show 4 * i.val + e < products.val.length by omega] using congrArg (·[e]?) h1
      simp only [presign.coefficients_loop.body, e, bind_tc_ok, List.take_succ_eq_append_getElem hi, List.flatMap_append, Std.lift,
        ← List.append_assoc, ← ho]
      step* 22
      step with extend_spec as ⟨o', ho'⟩
      · exact fun _ _ => rfl
      refine ⟨_, rfl, by simp [ho', hl]; omega, ?_⟩
      have h0 := h3 0 (by omega)
      have := h3 1 (by omega)
      have := h3 2 (by omega)
      have := h3 3 (by omega)
      rw [List.flatMap_singleton]
      generalize c[signers[i.val]] = d, z signers[i.val] = w at *
      obtain ⟨δ, β, e1, e2⟩ : ∃ (δ : Vector K (4 + 2)) (β : K), d.δ = δ ∧ d.β = β := ⟨_, _, rfl, rfl⟩
      rw [show G.mac d b zeros = d.β + ip d.δ (b ++ (zeros : Vector K 2)) from rfl]
      simp only [e1, e2] at h2 ⊢
      replace h2 := (congrArg (·.val) key1_post).trans h2
      rw [toList_eq_tab δ 0] at h2
      simp only [Nat.add_zero] at h0
      rw [toList_eq_tab _ 0] at hy
      rw [toList_eq_tab w 0]
      clear hp key1_post
      simp [*, ip_two, GF.sumOver, List.finRange_succ, tab, List.range_succ, Array.make, Vector.getD, GF.add_zero,
        GF.add_assoc, zeros, GF.mul_zero]
    · rintro it it' o e ⟨-, h⟩
      simpa [presign.coefficients_loop.body, e, lk] using h
  obtain ⟨out, e, h⟩ := spec_imp_exists this
  refine ⟨out, e, h, ?_⟩
  rintro p rfl hz
  rw [h, pick_ticketRows, ticketOf, toList_eq_tab a 0]
  have get (i) : (G.ticket a c).getD i 0 = (a.toList ++ (c.toList.map (G.mac · a zeros) ++
      (c.toList.map (·.δ[4]) ++ c.toList.map (·.δ[5])))).getD i 0 := by
    simp only [Protocol.ticket, Vector.getD, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getD_eq_getElem?_getD]
    simp [Vector.toList]
    rfl
  simp only [get]
  congr 1
  · simp [tab, List.range_succ, toList_eq_tab a 0]
  · refine List.flatMap_congr fun j _ => ?_
    have := j.isLt
    have : G.mac c[j] (plus a p) zeros + (z j).toList.sum = G.mac c[j] a zeros := by
      rw [hz]
      exact mac_shift c[j].δ c[j].β a p
    rw [this]
    simp [show ¬j.val + n + n < n by omega, List.getElem_append, List.getElem?_append, Nat.add_assoc, show ¬j.val + n < n by omega, show ¬j.val + (n + n) < n by omega,
      show j.val + (n + n) - n = j.val + n by omega]

end Refine.Mqom
