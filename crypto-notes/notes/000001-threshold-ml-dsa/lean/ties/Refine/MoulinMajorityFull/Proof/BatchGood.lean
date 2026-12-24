import Refine.MoulinMajorityFull.Proof.BatchCrossAll
open moulin_majority_full.batch moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

def boundAt (m : Prog) (x : circuit.Coin) (k : ℕ) : Moulin.Fp := m.values.getD (x.bounds.val + k) 0
def BitsAt (m : Prog) (x : circuit.Coin) : Prop := ∀ k < 2, boundAt m x k = 0 ∨ boundAt m x k = 1
def goodOf (m : Prog) (x : circuit.Coin) : Option ℕ := (List.range 2).find? fun k => boundAt m x k = 1
def keptAttempts (m : Prog) (v : List circuit.Coin) (made tied : List (Option program.Masked)) (K : ℕ) : List ℕ :=
  (List.range K).filter fun i => match (v[i]?).bind (goodOf m) with
    | some c => (made[i]?.join).isSome && (tied[2 * i + c]?.join).isSome
    | none => false

theorem keptAttempts_succ (m : Prog) (v : List circuit.Coin) (made tied : List (Option program.Masked)) (n : ℕ) :
    keptAttempts m v made tied (n + 1) = keptAttempts m v made tied n ++ (if (match (v[n]?).bind (goodOf m) with
      | some c => (made[n]?.join).isSome && (tied[2 * n + c]?.join).isSome
      | none => false) then [n] else []) := by
  unfold keptAttempts
  rw [List.range_succ, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]

theorem good_loop_spec {c : program.Program} {m : Prog} (h : Is c m) (v : alloc.vec.Vec circuit.Coin) (starts : alloc.vec.Vec Usize)
    (made tied : alloc.vec.Vec (Option program.Masked)) (tries : alloc.vec.Vec Revealed)
    (hs : starts.val.length = v.val.length) (hm : made.val.length = v.val.length) (ht : tied.val.length = 2 * v.val.length)
    (hb : ∀ i (hi : i < v.val.length), v.val[i].bounds.val + 2 ≤ m.values.length)
    (htr : tries.val.length + v.val.length ≤ Usize.max) (hK : 2 * v.val.length + 2 ≤ Usize.max) :
    batch.Circuit.run_loop6 v c starts made tied tries 0#usize (.Ok none) ⦃ z =>
      ((¬ ∀ i (hi : i < v.val.length), BitsAt m v.val[i]) → z.2 = .Err (.Failed .SquareOrBit)) ∧
      ((∀ i (hi : i < v.val.length), BitsAt m v.val[i]) → ∃ r, z.2 = .Ok r ∧ ∃ l : List Revealed, z.1.val = tries.val ++ l ∧
        List.Forall₂ (fun (s : Revealed) (i : ℕ) => s.number.val = i ∧ ∃ c, (v.val[i]?).bind (goodOf m) = some c ∧
          starts.val[i]? = some s.nx ∧ made.val[i]? = some (some s.u) ∧ tied.val[2 * i + c]? = some (some s.coin))
          l (keptAttempts m v.val made.val tied.val v.val.length)) ⦄ := by
  let R : Revealed → ℕ → Prop := fun s i => s.number.val = i ∧ ∃ c, (v.val[i]?).bind (goodOf m) = some c ∧
    starts.val[i]? = some s.nx ∧ made.val[i]? = some (some s.u) ∧ tied.val[2 * i + c]? = some (some s.coin)
  let J : alloc.vec.Vec (Option program.Masked) × alloc.vec.Vec (Option program.Masked) × alloc.vec.Vec Revealed × Usize ×
      core.result.Result (Option Usize) End → Prop := fun x =>
    x.2.2.2.1.val ≤ v.val.length ∧ x.1.val.length = v.val.length ∧ x.2.1.val.length = 2 * v.val.length ∧
    (∀ j, x.2.2.2.1.val ≤ j → x.1.val[j]? = made.val[j]?) ∧ (∀ j, 2 * x.2.2.2.1.val ≤ j → x.2.1.val[j]? = tied.val[j]?) ∧
    (∀ o, x.2.2.2.2 = .Ok o → (∀ i (hi : i < x.2.2.2.1.val), ∀ (hi' : i < v.val.length), BitsAt m v.val[i]) ∧
      ∃ l, x.2.2.1.val = tries.val ++ l ∧ l.length ≤ x.2.2.2.1.val ∧ List.Forall₂ R l (keptAttempts m v.val made.val tied.val x.2.2.2.1.val)) ∧
    (∀ e, x.2.2.2.2 = .Err e → e = .Failed .SquareOrBit ∧ ¬ ∀ i (hi : i < v.val.length), BitsAt m v.val[i])
  unfold batch.Circuit.run_loop6
  refine loop.spec_decr_nat (fun x => v.val.length - x.2.2.2.1.val) J _ _ _ ?_ ?_
  · rintro ⟨md, td, tr, n, gd⟩ hJ
    obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ := hJ
    dsimp only at j1 j2 j3 j4 j5 j6 j7
    change batch.Circuit.run_loop6.body v c starts md td tr n gd ⦃ _ ⦄
    unfold batch.Circuit.run_loop6.body
    by_cases hn : n.val < v.val.length
    · rw [if_pos (show n < alloc.vec.Vec.len v by scalar_tac)]
      cases gd with
      | Err e =>
        simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
        obtain ⟨e1, e2⟩ := j7 e rfl
        exact ⟨fun _ => by rw [e1], fun hall => absurd hall e2⟩
      | Ok o0 =>
        obtain ⟨b1, l, b2, b3, b4⟩ := j6 o0 rfl
        simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
        rw [vec_index_eq v n hn]
        simp only [bind_tc_ok]
        refine spec_bind (good_spec h (hb n.val hn)) fun r hr => ?_
        by_cases hbits : BitsAt m v.val[n.val]
        · have hr' : ∃ o, r = .Ok o ∧ o.map (·.val) = goodOf m v.val[n.val] := by
            have c1 : ∀ k < 2, m.values.getD (v.val[n.val].bounds.val + k) 0 = 0 ∨
                m.values.getD (v.val[n.val].bounds.val + k) 0 = 1 := hbits
            simp only at hr
            rw [if_pos c1] at hr
            exact hr
          obtain ⟨o, rfl, ho⟩ := hr'
          cases o with
          | none =>
            simp only [bind_tc_ok]
            step as ⟨n1, hn1⟩
            refine ⟨?_, by omega⟩
            simp only [J]
            refine ⟨by omega, j2, j3, fun j hj => j4 j (by omega), fun j hj => j5 j (by omega), fun o' _ => ⟨fun i hi hi' => ?_, l, b2,
              by omega, ?_⟩, fun e he => by cases he⟩
            · by_cases q : i < n.val
              · exact b1 i q hi'
              · have : i = n.val := by omega
                subst this; exact hbits
            · rw [hn1, keptAttempts_succ]
              have gn : (v.val[n.val]?).bind (goodOf m) = none := by
                rw [List.getElem?_eq_getElem hn]; simpa using ho.symm
              simpa [gn] using b4
          | some c1 =>
            have hg : goodOf m v.val[n.val] = some c1.val := by rw [← ho]; rfl
            have hc1 : c1.val < 2 := by
              unfold goodOf at hg
              have := List.mem_of_find?_eq_some hg; simpa using this
            have gn : (v.val[n.val]?).bind (goodOf m) = some c1.val := by
              rw [List.getElem?_eq_getElem hn]; simpa using hg
            simp only [show c1 < CANDIDATES by unfold CANDIDATES; scalar_tac, if_true]
            unfold CANDIDATES
            step as ⟨i1, hi1⟩
            step as ⟨i2, hi2⟩
            have hi2' : i2.val = 2 * n.val + c1.val := by rw [hi2, hi1]
            step as ⟨p1, e1, eb⟩
            obtain ⟨o1, back⟩ := p1
            dsimp only at e1 eb ⊢
            have eo1 : tied.val[2 * n.val + c1.val]? = some o1 := by
              have := j5 (2 * n.val + c1.val) (by omega)
              rw [List.getElem?_eq_getElem (by omega)] at this
              rw [e1, ← this]; simp [hi2']
            step as ⟨p3, e3, eb3⟩
            obtain ⟨o3, back1⟩ := p3
            dsimp only at e3 eb3 ⊢
            have eo3 : made.val[n.val]? = some o3 := by
              have := j4 n.val le_rfl
              rw [List.getElem?_eq_getElem (by omega)] at this
              rw [e3, ← this]
            have keq : keptAttempts m v.val made.val tied.val (n.val + 1) = keptAttempts m v.val made.val tied.val n.val ++
                (if (o3.isSome && o1.isSome) then [n.val] else []) := by
              rw [keptAttempts_succ, gn]; simp [eo3, eo1]
            have lenmd : (md.set n none).val.length = v.val.length := by simp [alloc.vec.Vec.set_val_eq, j2]
            have lentd : (td.set i2 none).val.length = 2 * v.val.length := by simp [alloc.vec.Vec.set_val_eq, j3]
            have unmd : ∀ j, n.val + 1 ≤ j → (md.set n none).val[j]? = made.val[j]? := fun j hj => by
              simp only [alloc.vec.Vec.set_val_eq]; rw [List.getElem?_set_ne (by omega)]; exact j4 j (by omega)
            have untd : ∀ j, 2 * (n.val + 1) ≤ j → (td.set i2 none).val[j]? = tied.val[j]? := fun j hj => by
              simp only [alloc.vec.Vec.set_val_eq]; rw [List.getElem?_set_ne (by omega)]; exact j5 j (by omega)
            have bits1 : ∀ i (hi : i < n.val + 1), ∀ (hi' : i < v.val.length), BitsAt m v.val[i] := fun i hi hi' => by
              by_cases q : i < n.val
              · exact b1 i q hi'
              · have : i = n.val := by omega
                subst this; exact hbits
            rw [eb, eb3]
            cases o1 with
            | none =>
              simp only
              step as ⟨n1, hn1⟩
              refine ⟨?_, by omega⟩
              simp only [J]
              refine ⟨by omega, by rw [lenmd], by rw [lentd], fun j hj => unmd j (by omega), fun j hj => untd j (by omega),
                fun o' _ => ⟨fun i hi hi' => bits1 i (by omega) hi', l, b2, by omega, ?_⟩, fun e he => by simp at he⟩
              rw [hn1, keq]; simpa using b4
            | some coin1 =>
              cases o3 with
              | none =>
                simp only
                step as ⟨n1, hn1⟩
                refine ⟨?_, by omega⟩
                simp only [J]
                refine ⟨by omega, by rw [lenmd], by rw [lentd], fun j hj => unmd j (by omega), fun j hj => untd j (by omega),
                  fun o' _ => ⟨fun i hi hi' => bits1 i (by omega) hi', l, b2, by omega, ?_⟩, fun e he => by simp at he⟩
                rw [hn1, keq]; simpa using b4
              | some u1 =>
                simp only
                rw [vec_index_usize_eq starts n (by omega)]
                simp only [bind_tc_ok]
                have htrl : tr.val.length + 1 ≤ Usize.max := by rw [b2]; simp; omega
                step as ⟨tr', htr'⟩
                step as ⟨n1, hn1⟩
                refine ⟨?_, by omega⟩
                simp only [J]
                refine ⟨by omega, by rw [lenmd], by rw [lentd], fun j hj => unmd j (by omega), fun j hj => untd j (by omega),
                  fun o' _ => ⟨fun i hi hi' => bits1 i (by omega) hi', l ++ [Revealed.mk n (starts.val[n.val]'(by omega)) u1 coin1], by rw [htr', b2, List.append_assoc], by simp; omega, ?_⟩, fun e he => by simp at he⟩
                rw [hn1, keq]
                simp only [Option.isSome_some, Bool.and_self, if_true]
                refine List.rel_append b4 (.cons ⟨rfl, c1.val, gn, ?_, eo3, eo1⟩ .nil)
                rw [List.getElem?_eq_getElem (by omega)]
        · have hr' : r = .Err (.Failed .SquareOrBit) := by
            have c1 : ¬ ∀ k < 2, m.values.getD (v.val[n.val].bounds.val + k) 0 = 0 ∨
                m.values.getD (v.val[n.val].bounds.val + k) 0 = 1 := hbits
            simp only at hr
            rw [if_neg c1] at hr
            exact hr
          subst hr'
          simp only [bind_tc_ok]
          step as ⟨n1, hn1⟩
          refine ⟨?_, by omega⟩
          simp only [J]
          refine ⟨by omega, j2, j3, fun j hj => j4 j (by omega), fun j hj => j5 j (by omega), fun o' ho' => absurd ho' (by simp),
            fun e he => ⟨by simp at he; exact he.symm, fun hall => hbits (hall n.val hn)⟩⟩
    · rw [if_neg (show ¬ n < alloc.vec.Vec.len v by scalar_tac)]
      have hnK : n.val = v.val.length := by omega
      cases gd with
      | Err e =>
        obtain ⟨e1, e2⟩ := j7 e rfl
        exact ⟨fun _ => by rw [e1], fun hall => absurd hall e2⟩
      | Ok o0 =>
        obtain ⟨b1, l, b2, -, b3⟩ := j6 o0 rfl
        refine ⟨fun hn' => absurd (fun i hi => b1 i (by omega) hi) hn', fun _ => ⟨o0, rfl, l, b2, ?_⟩⟩
        rw [show v.val.length = n.val from hnK.symm]; exact b3
  · exact ⟨by simp, hm, ht, fun _ _ => rfl, fun _ _ => rfl, fun o _ => ⟨fun i hi => absurd hi (by simp), [], by simp, by simp,
      by simp [keptAttempts]⟩, fun e he => by cases he⟩

end Refine.MoulinMajorityFull.Batch
