import Model.TR.Frame
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {cur : Option (RProc K)} {s : RWorld K} {x : SB K} {σ : Sh K} {z : RW K} {P Q : RProc K} {m : Inner}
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
    (ho : (look x.1.opened (x.1.name e.1)).isSome) : rid ∈ σ.burnt ∧ ∃ n l h, x.1.name e.1 = .der n (.run rid l h) := by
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
    obtain ⟨r, b, _, _, _, f⟩ := (I.expo _ ho).1 (by rw [d]; rfl)
    rw [d] at f; cases f
    exact ⟨b, n, l, h, d⟩
  · obtain ⟨_, _, a | ⟨_, _, _, _, _, _, _, a⟩⟩ := sy.pk j (S_others hj ne)
    · have e1 : e.1 = P.pk j := e1
      rw [e1] at k; revert a k; cases x.1.name (P.pk j) <;> intro k a <;> cases a
      exact k.elim (fun a => absurd rfl a) fun ⟨_, _, _, _, _, a⟩ => nomatch a
    · have e1 : e.1 = P.pk j := e1
      rw [e1, a] at k; exact k.elim (fun a => absurd rfl a) fun ⟨_, _, _, _, _, a⟩ => nomatch a
theorem Inv0.opened_seed (I : Inv0 c cur s x σ z) {n th i a} (ho : (look x.1.opened (.der n (.seed th i a))).isSome) :
    ∃ rid nl rc, Hs x (.first rid nl rc) th ∧ (rid ∈ σ.burnt ∨ Aud c s x σ rid i a) := by
  obtain ⟨Q, rid, b, d, q, e1, e2, e3⟩ := (I.expo _ ho).2 rfl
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
theorem Inv0.planB_known (I : Inv0 c cur s x σ z) (o : Open c s x σ P m ρ) {e} (he : e ∈ planB x.1 ρ) (hu : e.1 ∈ z.used)
    (hb : ρ.seed = none → look σ.blk (ρ.rid, P.i) = some (planB x.1 ρ)) (ho : (look x.1.opened e.1.1).isSome) : e.1 ∈ z.known := by
  obtain ⟨u, co⟩ := o.core
  have sy := I.says co
  have he' := he
  unfold planB at he; split at he
  · rename_i d q
    obtain ⟨n, th, i, t, cm, a, b⟩ := co.wide_seed q
    rw [List.mem_singleton.1 he] at ho; dsimp only at ho; rw [a] at ho
    obtain ⟨_, _, _, f, _⟩ := I.opened_seed ho
    cases Hs.inj I.sound f b
  · rename_i q
    split at he
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      obtain ⟨_, _, ns, th₁, _, _, _, h1, sd, _⟩ := sy.rid
      rw [sy.entry] at hd
      have nm := (sd.2 d.2 d.1 (List.mem_zipIdx_iff_getElem?.1 hd)).2
      dsimp only at ho; rw [nm] at ho
      obtain ⟨rid, _, _, f, g⟩ := I.opened_seed ho
      cases Hs.inj I.sound f h1
      rcases g with g | g
      · exact I.taught.1 _ g _ hu (.inr ⟨_, _, _, rfl⟩)
      · exact I.taught.2 _ _ _ _ g (hb q) _ he' (by rw [sy.entry]; rfl)
    · cases he
theorem Inv0.used_known (I : Inv0 c cur s x σ z) : ∀ k ∈ z.used, (look x.1.opened k.1).isSome → k ∈ z.known := fun k hk ho => by
  rcases I.used k hk with ⟨Q, rid, q, a⟩ | ⟨e, l, a, b⟩ | ⟨P, m, ρ, o, a, b⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 a
    obtain ⟨d, hd, hw⟩ := List.mem_flatMap.1 hw
    have e1 : w.1.1 = x.1.name d.1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> rfl
    obtain ⟨b, n, l, h, f⟩ := I.opened_call q (List.mem_filter.1 hd).1 (e1 ▸ ho)
    exact I.taught.1 rid b _ hk (.inl ⟨n, l, h, e1.trans f⟩)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 b
    obtain ⟨⟨P, m, ρ, o, a1, a2, _, a4⟩, _⟩ := I.blk e.1 e.2 l a
    exact I.planB_known o (a4 ▸ hw) hk (fun _ => by rw [a1, a2, ← a4]; exact a) ho
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 b
    exact I.planB_known o hw hk (fun q => absurd q a) ho

end E2E.TR
