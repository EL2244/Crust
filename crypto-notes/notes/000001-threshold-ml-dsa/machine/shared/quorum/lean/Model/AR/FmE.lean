import Model.AR.Frame
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P Q : RProc K} {m : Inner}
  {ρ : Rec K}

theorem Sound.opened_kind (so : Sound x) {n : KN K} (h : (look x.1.opened n).isSome) : n.opens ≠ none ∨ ∃ th i w ids l, n = .vk th i w ids l := by
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h
  exact (so.opened n v e).imp_right fun ⟨th, i, w, ids, l, a, _⟩ => ⟨th, i, w, ids, l, a⟩
theorem fcalls_handle {R : Par} {i : Id} {pk : Id → Nat} {rk : List (Id × Nat)} {e} (he : e ∈ fcalls R i pk rk) :
    (∃ u ∈ rk, e.1 = u.2) ∨ ∃ j ∈ R.S, j ≠ i ∧ e.1 = pk j := by
  unfold fcalls at he
  rcases List.mem_append.1 he with a | a
  · obtain ⟨u, hu, a⟩ := List.mem_flatMap.1 a
    refine .inl ⟨u, hu, ?_⟩
    rcases List.mem_append.1 a with a | a
    · obtain ⟨l, _, a⟩ := List.mem_flatMap.1 a
      simp only [List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with rfl | rfl <;> rfl
    · obtain ⟨l, _, rfl⟩ := List.mem_map.1 a; rfl
  · split at a
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 a
      exact .inr ⟨j, (List.mem_filter.1 hj).1, by simpa using (List.mem_filter.1 hj).2, rfl⟩
    · cases a
theorem Inv0.opened_call (I : Inv0 c cur s x σ z) {rid e} (q : Two σ Q rid) (he : e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk)
    (nh : ¬ Hot x (x.1.name e.1)) (ho : (look x.1.opened (x.1.name e.1)).isSome) : rid ∈ σ.burnt ∧ ∃ n l h, x.1.name e.1 = .der n (.run rid l h) := by
  obtain ⟨P, u, ρ, sy, _, _, rfl, eq⟩ := I.ground.two_says q
  have k := I.sound.opened_kind ho
  rw [eq] at he
  rcases fcalls_handle he with ⟨v, hv, e1⟩ | ⟨j, hj, ne, e1⟩
  · have d := (sy.rk.2 v hv).2
    rw [← e1] at d
    have : ∃ n l h, x.1.name e.1 = .der n (.run ρ.rid l h) := by
      unfold DerN at d; split at d
      · obtain ⟨_, _, d⟩ := d; rw [d] at k; exact k.elim (fun a => absurd rfl a) fun ⟨_, _, _, _, _, a⟩ => nomatch a
      · exact ⟨_, _, _, d⟩
    obtain ⟨n, l, h, d⟩ := this
    obtain ⟨r, b, _, _, _, f⟩ := ((I.expo _ ho).resolve_left nh).1 (by rw [d]; rfl)
    rw [d] at f; cases f
    exact ⟨b, n, l, h, d⟩
  · obtain ⟨_, _, a | ⟨_, _, _, _, _, _, _, a⟩⟩ := sy.pk j (S_others hj ne)
    · have e1 : e.1 = P.pk j := e1
      rw [e1] at k; revert a k; cases x.1.name (P.pk j) <;> intro k a <;> cases a
      exact k.elim (fun a => absurd rfl a) fun ⟨_, _, _, _, _, a⟩ => nomatch a
    · have e1 : e.1 = P.pk j := e1
      rw [e1, a] at k; exact k.elim (fun a => absurd rfl a) fun ⟨_, _, _, _, _, a⟩ => nomatch a
theorem Inv0.opened_seed (I : Inv0 c cur s x σ z) {n th i a} (nh : ¬ Hot x (.der n (.seed th i a)))
    (ho : (look x.1.opened (.der n (.seed th i a))).isSome) :
    ∃ rid nl rc, Hs x (.first rid nl rc) th ∧ (rid ∈ σ.burnt ∨ Aud c s x σ rid i a) := by
  obtain ⟨Q, rid, b, d, q, e1, e2, e3⟩ := ((I.expo _ ho).resolve_left nh).2 rfl
  obtain ⟨P, u, ρ, sy, _, _, rfl, eq⟩ := I.ground.two_says q
  obtain ⟨_, _, ns, th₁, _, _, _, h1, sd, _⟩ := sy.rid
  rw [eq] at e1 e3
  have := (sd.2 b d e1).2.symm.trans e2
  injection this with _ this; injection this with g1 g2 g3
  subst g1 g2 g3
  exact ⟨_, _, _, h1, e3⟩
theorem Core.wide_seed {u d} (h : Core c s x P u ρ) (e : ρ.seed = some d) : ∃ n th i t cm, x.1.name d = .der n (.seed th i 0) ∧ Hs x (.view t cm) th := by
  have dr : ∀ {P rid th r wd ω}, Drawn x.1 P rid th r wd (some d) ω → x.1.name d = .der (x.1.name P.sv) (.seed th P.i 0) := fun q => by
    unfold Drawn at q; split at q
    · obtain ⟨_, _, a, _, b, _⟩ := q; cases a; exact b
    · cases q.1
  cases h with
  | run _ t | pass _ t => dsimp only at e; exact ⟨_, _, _, _, _, dr (e ▸ t.drawn), t.got.hth⟩
  | _ => cases e
theorem Core.wide_sv {u d} (h : Core c s x P u ρ) (e : ρ.seed = some d) : ∃ th, x.1.name d = .der (x.1.name P.sv) (.seed th P.i 0) := by
  have dr : ∀ {P rid th r wd ω}, Drawn x.1 P rid th r wd (some d) ω → x.1.name d = .der (x.1.name P.sv) (.seed th P.i 0) := fun q => by
    unfold Drawn at q; split at q
    · obtain ⟨_, _, a, _, b, _⟩ := q; cases a; exact b
    · cases q.1
  cases h with
  | run _ t _ _ q | pass _ t _ _ _ _ q => dsimp only at e; have := dr (e ▸ t.drawn); subst q; exact ⟨_, this⟩
  | _ => cases e
/-- Planned keys are not hot. -/
theorem planB_nhot (B : Base c s x) {u e} (co : Core c s x P u ρ) (he : e ∈ planB x.1 ρ) : ¬ Hot x e.1.1 := by
  have sy := B.says co
  unfold planB at he; split at he
  · rename_i d q
    obtain ⟨th, a⟩ := co.wide_sv q
    rw [List.mem_singleton.1 he]; dsimp only; rw [a]; exact fm_nhot B sy.static
  · split at he
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      obtain ⟨_, _, ns, th₁, _, _, _, h1, sd, _⟩ := sy.rid
      rw [sy.entry] at hd
      dsimp only; rw [(sd.2 d.2 d.1 (List.mem_zipIdx_iff_getElem?.1 hd)).2]; exact fm_nhot B sy.static
    · cases he
theorem fcalls_far {R : Par} {i : Id} {pk : Id → Nat} {rk : List (Id × Nat)} {e} (ne : ∀ u ∈ rk, u.1 ≠ i) (he : e ∈ fcalls R i pk rk) :
    (far i e, e.1) ∈ rk ∨ e.1 = pk (far i e) := by
  have lh : ∀ j, j ≠ i → ∀ (k : Nat) (l : Lab), far i (k, l, lo i j, hi i j) = j := fun j n k l => by
    unfold lo hi; split <;> simp [far, n]
  unfold fcalls at he
  rcases List.mem_append.1 he with a | a
  · obtain ⟨u, hu, a⟩ := List.mem_flatMap.1 a
    refine .inl ?_
    rcases List.mem_append.1 a with a | a
    · obtain ⟨l, _, a⟩ := List.mem_flatMap.1 a
      simp only [List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with rfl | rfl <;> simpa [far, ne u hu] using hu
    · obtain ⟨l, _, rfl⟩ := List.mem_map.1 a; rw [lh _ (ne u hu)]; exact hu
  · split at a
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 a
      rw [lh j (by simpa using (List.mem_filter.1 hj).2)]; exact .inr rfl
    · cases a
theorem Ground.call_nhot (B : Ground c s x σ) (q : Q ∈ σ.two) {e} (he : e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk)
    (hc : (c.U.par Q.hd).C (far Q.i e) = false) : ¬ Hot x (x.1.name e.1) := by
  have fo := (B.far_others q he).1
  obtain ⟨P, u, ρ, co, _, eq⟩ := B.two Q q
  have sy := B.toBase.says co
  rw [eq] at he hc fo
  have cold := sy.cold _ fo hc
  rcases fcalls_far (i := P.i) (rk := P.rk) (fun u hu => by
    have : u.1 ∈ partners (c.U.par P.hd) P.i := sy.rk.1 ▸ List.mem_map_of_mem hu
    simpa using (List.mem_filter.1 this).2) he with a | a
  · have d := (sy.rk.2 _ a).2
    unfold DerN at d; split at d
    · rename_i v q; have := cold.sec.1; erw [q] at this; cases this
    · dsimp only at d; rw [d]; exact fun h => Hot.not_cold (n := x.1.name (P.pk (far P.i e))) h cold
  · rw [a]; exact fun h => h.not_cold cold
theorem planS_call {l rid w} (hw : w ∈ planS c.U l x.1 Q rid) : ∃ d ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk,
    (c.U.par Q.hd).C (far Q.i d) = false ∧ w.1.1 = x.1.name d.1 := by
  obtain ⟨d, hd, hw⟩ := List.mem_flatMap.1 hw
  refine ⟨d, (List.mem_filter.1 hd).1, by simpa using (List.mem_filter.1 hd).2, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> rfl
theorem Inv0.planB_known (I : Inv0 c cur s x σ z) (o : Open c s x σ P m ρ) {e} (he : e ∈ planB x.1 ρ) (hu : e.1 ∈ z.used)
    (hb : ρ.seed = none → look σ.blk (ρ.rid, P.i) = some (planB x.1 ρ)) (ho : (look x.1.opened e.1.1).isSome) : e.1 ∈ z.known := by
  obtain ⟨u, co⟩ := o.core
  have sy := I.says co
  have he' := he
  have nh := planB_nhot I.base co he
  unfold planB at he; split at he
  · rename_i d q
    obtain ⟨n, th, i, t, cm, a, b⟩ := co.wide_seed q
    rw [List.mem_singleton.1 he] at ho nh; dsimp only at ho nh; rw [a] at ho nh
    obtain ⟨_, _, _, f, _⟩ := I.opened_seed nh ho
    cases Hs.inj I.sound f b
  · rename_i q
    split at he
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      obtain ⟨_, _, ns, th₁, _, _, _, h1, sd, _⟩ := sy.rid
      rw [sy.entry] at hd
      have nm := (sd.2 d.2 d.1 (List.mem_zipIdx_iff_getElem?.1 hd)).2
      dsimp only at ho nh; rw [nm] at ho nh
      obtain ⟨rid, _, _, f, g⟩ := I.opened_seed nh ho
      cases Hs.inj I.sound f h1
      rcases g with g | g
      · exact I.taught.1 _ g _ hu (.inr ⟨_, _, _, rfl⟩)
      · exact I.taught.2 _ _ _ _ g (hb q) _ he' (by rw [sy.entry]; rfl)
    · cases he
theorem Inv0.used_known (I : Inv0 c cur s x σ z) : ∀ k ∈ z.used, (look x.1.opened k.1).isSome → k ∈ z.known := fun k hk ho => by
  rcases I.used k hk with a | ⟨Q, rid, q, a⟩ | ⟨e, l, a, b⟩ | ⟨P, m, ρ, o, a, b⟩
  · exact a.1
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 a
    obtain ⟨d, hd, hc, e1⟩ := planS_call hw
    obtain ⟨b, n, l, h, f⟩ := I.opened_call q hd (I.ground.call_nhot q.1 hd hc) (e1 ▸ ho)
    exact I.taught.1 rid b _ hk (.inl ⟨n, l, h, e1.trans f⟩)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 b
    obtain ⟨⟨P, m, ρ, o, a1, a2, _, a4⟩, _⟩ := I.blk e.1 e.2 l a
    exact I.planB_known o (a4 ▸ hw) hk (fun _ => by rw [a1, a2, ← a4]; exact a) ho
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 b
    exact I.planB_known o hw hk (fun q => absurd q a) ho

end E2E.AR
