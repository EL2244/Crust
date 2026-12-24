import SpongeKem.ReadsN
/-! From single calls of the store with names to the adversary against the KEM. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK
variable {K : Kem1} (Z : Alt K) (cd : Codec)

theorem inj_Sl (x y) (h : tSl Z x = tSl Z y) : x = y := by
  cases x <;> cases y <;> simp only [tSl, reduceCtorEq, Slot.plain.injEq, Slot.row.injEq, Slot.junk.injEq, Slot.hedge.injEq, Slot.ik.injEq,
    Slot.irow.injEq, tN_inj, tK_inj] at h ⊢ <;> first | exact h | exact inj_C Z _ _ h
theorem slots_sim (t : Table (Slot K) Big) (q q') (r : rqN Z q q') :
    Sim (fun q q' => q' = tOQ Z q) (bOA Z) (fun r r' => r.1 = Sum.map id (bOA Z) r'.1 ∧ r'.2 = tT (tSl Z) id r.2)
      (slotsBy t q) (slotsBy (tT (tSl Z) id t) q') := by
  rcases q with (_ | _ | j) | q <;> rcases q' with (_ | _ | j') | q' <;> first | exact False.elim r | skip
  · exact .ret ⟨rfl, rfl⟩
  · exact .ret ⟨rfl, rfl⟩
  · cases (show j' = tSl Z j from r)
    exact .lazy (inj_Sl Z) _ t j fun _ _ => .ret ⟨rfl, rfl⟩
  · exact .ask r fun _ => .ret ⟨rfl, rfl⟩
variable (h : ∀ s q, SimN Z (fun r r' => r' = (fAA Z r.1, tNS Z r.2)) (boxNE Z.enc cd s q) (boxN cd (tNS Z s) (tQA Z q)))
include h
attribute [local irreducible] boxN boxNE in
theorem run_sim (b : Bool) (T : AP K Bool) : ∀ s, SimN Z Eq (runE Z.enc cd b T s) (runN cd b (tA Z T) (tNS Z s)) := by
  induction T with
  | ret x => exact fun s => .ret rfl
  | coin d k ih => exact fun s => .same fun y => ih y s
  | ask q k ih =>
    intro s
    rw [runE, tA, runN]
    refine (h s q).bind fun ⟨a, u⟩ y e => ?_
    subst e
    have i := ih a u
    rw [← bAA_fAA Z a] at i
    cases a with
    | halt => exact .ret rfl
    | a x => simpa only [fAA, bAA, bA_fA] using i
    | _ => exact i
theorem names_of (T : AP K Bool) : Sim (fun q q' => q' = tOQ Z q) (bOA Z) Eq (((runE Z.enc cd true T {}).via slotsBy []).map fun _ => ())
    (kemProgA cd (tA Z T)) :=
  (Sim.via (I := fun t t' => t' = tT (tSl Z) id t) (fun t _ q q' i r => i ▸ slots_sim Z t q q' r) (run_sim Z cd h true T {})
    (t := []) (t' := []) rfl).map fun _ _ _ => rfl
end E2E.AO
