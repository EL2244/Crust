import Model.PF2.LinkC
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] phNo encRespProg

variable {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat}
theorem bit01 (B : HBat) (a t : Nat) (y : Sig.NP Int) : B.bit k a t y = 0 ∨ B.bit k a t y = 1 := by
  unfold HBat.bit Sig.iv; split
  · exact .inr rfl
  · exact .inl rfl
/-- The table after the challenge of phase p in batch b, for the keys c. -/
noncomputable def putG (b p : Nat) (H : List Id) (c : Id → Nat → List FP) (κ : Kap) (x : Ix2) : List FP :=
  match x.2.2 with
  | some y => if (x.1, x.2.1) = (b, p) ∧ y.1 ∈ H ∧ y.2 < 6 then c y.1 y.2 else κ x
  | none => κ x
theorem mem_pairs {H : List Id} {y : Id × Nat} : y ∈ (H.flatMap fun i => (List.range 6).map (i, ·)) ↔ y.1 ∈ H ∧ y.2 < 6 := by
  obtain ⟨i, j⟩ := y
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨a, h, c, d, e, f⟩ => ⟨e ▸ h, f ▸ d⟩, fun h => ⟨i, h.1, j, h.2, rfl, rfl⟩⟩
theorem nodup_pairs {H : List Id} (h : H.Nodup) : (H.flatMap fun i => (List.range 6).map (i, ·)).Nodup := by
  induction H with
  | nil => exact List.nodup_nil
  | cons a H ih =>
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨by simp [List.range_succ], ih h.2, fun x hx y hy e => h.1 ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    subst e; exact (mem_pairs.1 hy).1

attribute [local irreducible] HBat.v HBat.bit HBat.z in
theorem stepK_chalIx (hS : StChalIx) (b : Nat) (I : List Nat) (g : ChalIxIn) : Step1 O E k n (.chalIx b I g) := fun s hI G hG => by
  simp only [funL]; split
  · next B' φ u h =>
    obtain ⟨B, hb, rfl, rfl, rfl, hu, h3⟩ := at_some (O := O) (E := E) (k := k) h
    have hφ := List.mem_of_getElem? hu
    have ok := hI.ph φ hφ; have hp := ok.sh.2.2.2.2.1; have hn := lt_n hI ok.b
    have hB := hI.bat B (List.mem_of_getElem? hb)
    split
    · exact fail_le hG
    · next c =>
      obtain ⟨c1, c2, c3⟩ := Classical.not_not.1 c
      have c3 : g.Ok B.H := c3
      obtain ⟨ys, hy⟩ := Option.ne_none_iff_exists'.1 c1
      generalize hr : (rows3 E k B φ).getD [] = r
      have e : (toP3 O E k s.bats φ).rows = some r := by
        show rows3 E k (batAt _ _) φ = _
        rw [batAt_eq hb, ← hr]; unfold rows3; rw [hy]; rfl
      have eg : (toP3 O E k s.bats φ).g = none := by unfold toP3; rw [c2]; rfl
      have rl : (r.map (·.2.1)).length ≤ 6 := by rw [List.length_map, ← hr]; exact rows_len ok B
      have r01 : ∀ x ∈ r.map (·.2.1), x = 0 ∨ x = 1 := by
        rw [← hr, ← rows_eq φ B B rfl rfl fun _ _ => over_z .., List.map_map]
        intro x hx; obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx; exact bit01 (φ.over B) z.1 z.2.1 z.2.2
      generalize hjs : firstChalIx (r.map (·.2.1)) = js
      have j4 : ∀ j, js = some j → j < 6 := fun j z => first_lt (hjs.trans z)
      let W : (Id → List FP) → (Id → Nat → List FP) → Rat := fun h c => (pool n).keys.E fun κ => G (.terms h,
        ({ (toS3 O E k s).1 with phs := (toS3 O E k s).1.phs.set u { toP3 O E k s.bats φ with g := some ⟨g, js, ksOf O B.H js c⟩ } },
          (toS3 O E k s).2), putG φ.b (phNo φ.I) B.H c (fill s.bats s.phs κ))
      have key := hS B g (phNo φ.I) (r.map (·.2.1)) W hB.1 hB.2 c3 hp rl r01 fun _ x => (tab 61 (encRespPt x)).map O
      refine le_of_eq' (Eq.trans (Eq.trans ?_ key) ?_)
      · simp only [under_coin, under_ret]
        refine E_congr _ fun al => E_congr _ fun lt => ?_
        have t : termsOf k (LPh.over { φ with g := some (g, al, lt) } (φ.over B)) φ.hph g = fun i => if i ∉ B.H then [] else
            tab (60 * g.m) fun e => g.term i e (al e) (nuOf (r.map (·.2.1)) (e % 60 / 10)) +
              padAt ({ B with lt := lt } : HBat).st .late B.H i (8192 * phNo φ.I + e) +
              if e / 60 = g.pos i then ({ B with lt := lt } : HBat).xi (phNo φ.I) i (e % 60) else 0 := by
          funext i; unfold termsOf
          rw [show φ.hph.I = φ.I from rfl]
          have q := congrArg (List.map (·.2.1)) (rows_eq (E := E) (k := k) { φ with g := some (g, al, lt) } (φ.over B) B rfl (setKit_idem ..)
            fun _ _ => (over_z ..).trans (over_z ..))
          rw [List.map_map] at q
          have q' : (φ.hph.rows.map fun x => (LPh.over { φ with g := some (g, al, lt) } (φ.over B)).bit k x.1 x.2.1 x.2.2) =
            r.map (·.2.1) := q.trans (by rw [← hr]; rfl)
          rw [q']
          refine ite_congr rfl (fun _ => rfl) fun _ => ?_
          unfold tab
          refine List.map_congr_left fun e he => ?_
          have he : e < 7680 := by have := List.mem_range.1 he; have := c3.1; omega
          have x1 : (LPh.over { φ with g := some (g, al, lt) } (φ.over B)).d.ex (8192 * phNo φ.I + 10 + e) = al e := by
            show (if _ then (if _ then _ else if _ then _ else _) else _) = _
            rw [if_pos (show _ = phNo φ.I by omega), if_neg (by omega), if_pos (by omega)]
            show al _ = _
            rw [show (8192 * phNo φ.I + 10 + e) % 8192 - 10 = e by omega]
          have x2 := pad_over (φ := { φ with g := some (g, al, lt) }) rfl hp (φ.over B) i he
          have x3 := xi_over (φ := { φ with g := some (g, al, lt) }) rfl hp (φ.over B) i (Nat.mod_lt e (by decide : 0 < 60))
          dsimp only at x2 x3
          have y2 : padAt (LPh.over { φ with g := some (g, al, lt) } (φ.over B)).st .late
              (LPh.over { φ with g := some (g, al, lt) } (φ.over B)).H i (8192 * phNo φ.I + e) =
              padAt ({ B with lt := lt } : HBat).st .late B.H i (8192 * phNo φ.I + e) := by
            generalize 8192 * phNo φ.I + e = m at x2 ⊢; exact x2
          have y3 : (LPh.over { φ with g := some (g, al, lt) } (φ.over B)).xi (phNo φ.I) i (e % 60) =
              ({ B with lt := lt } : HBat).xi (phNo φ.I) i (e % 60) := by
            refine x3.trans ?_
            unfold HBat.xi; generalize 8192 * phNo φ.I + 7680 + e % 60 = m; rfl
          rw [x1, y2, y3]
        rw [t]
        refine E_congr _ fun κ => ?_
        have t1 : fill s.bats (s.phs.set u { φ with g := some (g, al, lt) }) κ = putG φ.b (phNo φ.I) B.H
            (fun i j => if i ∈ B.H ∧ j < 6 then ({ B with lt := lt } : HBat).keyAt g (phNo φ.I) i j else []) (fill s.bats s.phs κ) := by
          funext x
          have old := fill_at hI hφ κ x.2.2
          unfold putG
          conv => lhs; unfold fill
          rw [find_set kf hI.nd hu (a' := { φ with g := some (g, al, lt) }) rfl]
          by_cases z : (x.1, x.2.1) = kf φ
          · rw [if_pos z]
            obtain ⟨x1, x2, x3⟩ := x
            cases z
            dsimp only at old ⊢
            rw [Option.bind_some, batAt_eq hb]
            rw [batAt_eq hb] at old
            cases x3 with
            | none => exact old.symm
            | some y =>
              unfold pickAt at old ⊢
              rw [c2] at old
              by_cases w : y.1 ∈ B.H ∧ y.2 < 6
              · simp only [w, and_self, if_true]; rfl
              · simp only [w, and_false, if_false] at old ⊢; exact old.symm
          · rw [if_neg z]
            have z' : ¬ (x.1, x.2.1) = (φ.b, phNo φ.I) := z
            cases hx : x.2.2 with
            | none => unfold fill; rw [hx]
            | some y => simp only [z', false_and, if_false]; unfold fill; rw [hx]
        show G (_, (⟨_, (s.phs.set u _).map _, _⟩, _), fill _ _ _) = _
        rw [t1, List.map_set]
        have t2 : toP3 O E k s.bats { φ with g := some (g, al, lt) } = { toP3 O E k s.bats φ with g := some ⟨g, js, ksOf O B.H js
            fun i j => if i ∈ B.H ∧ j < 6 then ({ B with lt := lt } : HBat).keyAt g (phNo φ.I) i j else []⟩ } := by
          have : jsOf E k B { φ with g := some (g, al, lt) } = js := by rw [← hjs, ← hr]; rfl
          unfold toP3
          simp only [batAt_eq hb, Option.map_some, this]; rfl
        rw [t2]; rfl
      · unfold rhsK Pool.keys
        rw [resample_list (d := (pool n).law) key_massK _ [] (fun y : Id × Nat => ((φ.b, phNo φ.I, some y) : Ix2)) (nodup_pairs hB.1)
          fun y hy => mem_some hn hp y.1 (mem_pairs.1 hy).2]
        refine E_congr _ fun c => (E_comm _ _ _).trans (E_congr _ fun κ => ?_)
        have t1 : fill s.bats s.phs (putL (fun y : Id × Nat => ((φ.b, phNo φ.I, some y) : Ix2))
            (B.H.flatMap fun i => (List.range 6).map (i, ·)) c κ) = putG φ.b (phNo φ.I) B.H (fun i j => c (i, j)) (fill s.bats s.phs κ) := by
          funext x
          obtain ⟨x1, x2, x3⟩ := x
          by_cases z : ∃ y, x3 = some y ∧ (x1, x2) = (φ.b, phNo φ.I) ∧ y.1 ∈ B.H ∧ y.2 < 6
          · obtain ⟨y, rfl, z1, z2⟩ := z
            cases z1
            rw [fill_at hI hφ, putL_mem _ (fun _ _ e => by cases e; rfl) _ _ (mem_pairs.2 z2)]
            unfold pickAt putG
            rw [c2]; simp only [z2, and_self, if_true]; rfl
          · have a : putG φ.b (phNo φ.I) B.H (fun i j => c (i, j)) (fill s.bats s.phs κ) (x1, x2, x3) = fill s.bats s.phs κ (x1, x2, x3) := by
              unfold putG
              cases x3 with
              | none => rfl
              | some y => exact if_neg fun w => z ⟨y, rfl, w⟩
            rw [a]; unfold fill
            rw [putL_not _ _ _ fun y hy e => z ⟨y, by cases e; exact ⟨rfl, rfl, mem_pairs.1 hy⟩⟩]
        rw [t1]
        simp only [fun3, h3, e, eg, c3, and_self, not_true_eq_false, if_false, hjs, E_run_bind]
        cases js with
        | none => simp only [run, E_bind, E_pure]; rfl
        | some j =>
          have t2 : (B.H.map fun i => (i, putG φ.b (phNo φ.I) B.H (fun i j => c (i, j)) (fill s.bats s.phs κ) (φ.b, phNo φ.I, some (i, j)),
              (tab 61 (encRespPt (putG φ.b (phNo φ.I) B.H (fun i j => c (i, j)) (fill s.bats s.phs κ) (φ.b, phNo φ.I, some (i, j))))).map O)) =
              ksOf O B.H (some j) fun i j => c (i, j) :=
            List.map_congr_left fun i hi => by unfold putG; simp only [hi, j4 j rfl, and_self, if_true]
          simp only [run_openAll hn hp (j4 j rfl), t2, run, E_bind, E_pure]; rfl
  · exact fail_le hG

theorem toPool : StPool := fun hS E k n A O => by
  have inv0 : InvK n ({} : StL) := ⟨Nat.le_refl _, Nat.zero_le _, fun _ h => (nomatch h), fun _ h => (nomatch h), List.nodup_nil⟩
  let g : Sg × (S3 × Kap) → Rat := fun r => (under O (finish E k r.2.1.2.1 r.1 r.2.1.2.2)).E ind
  have main := ksim_up (st := fun s q => under O (funL E k n s q)) (st' := wrap (fun3 E k n) (stR n O)) (cmp O E k n) (InvK n)
    (fun s q r hs hr => (invK_keep s q hs).supp hr) (fun s q hs G hG => by
      have : Step1 O E k n q := by
        cases q with
        | hash x => exact stepK_hash x
        | kg q => exact stepK_kg q
        | sample f K H xk => exact stepK_sample f K H xk
        | psi b I M kn ts => exact stepK_psi b I M kn ts
        | test b I => exact stepK_test b I
        | chalIx b I g => exact stepK_chalIx hS b I g
        | encResp b I i j => exact stepK_encResp b I i j
        | key b I i j x => exact stepK_key b I i j x
      simp only [cmp, wrap, E_map]
      exact this s hs G hG) A {} inv0 g fun _ => E_nonneg _ ind_nonneg
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans main (le_of_eq' ?_))
  · rw [gameL, under_bind, under_via]
    refine E_congr _ fun r => ?_
    simp only [cmp, E_map, g]
    exact (PF.E_one (keys_mass n) _).symm
  · rw [Pool.realGame, under_coin, cmp, E_map]
    refine E_congr _ fun κ => ?_
    rw [under_map, under_via, prog3]
    show _ = (Prog.run (stR n O) _ κ).E fun a => ind a.1
    rw [E_run_bind]
    simp only [run_liftP]
    exact (E_run_via (fun3 E k n) (stR n O) A _ κ g).symm

end E2E.PF2
