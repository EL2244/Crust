import RimeCapped.Witness.HonestRun
import RimeCapped.Witness.Algebra
import RimeCapped.Witness.Apart
import RimeCapped.Witness.Samplers
import RimeCapped.Witness.Toy
/-! # The honest run: all compute one input, and the protocol signs -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row} {D : Draws ρ} {O : Ora D} {i : Fin ρ.T} {a : Rho × Mat} {x : Fin ρ.T → Pair} {y : Pair} {ω : ℕ} {gid : Dig} {msg : Bytes}
  {t : Vec 6 Fq} {o : Option Forgery} {S : Fin ρ.T → State ρ}

theorem Crewed.free {α : Type} {p : Crew D α} {S' v} (c : Crewed O i a y p S v S') : Crewed O.free i a y p S v S' :=
  c.imp fun _ c => c.imp fun _ c => ⟨c.1.free, c.2⟩
/-- The pieces of the other parties, and the session that a run of crew plays. -/
theorem crew_ends {l r} (c : Can O.rel ((crew D i ω gid msg (a, l)).serve (answer D i a y) start) r) :
    ∃ x o S, (∀ l, ∃ k ∈ (D.search 64).support, x l = k.elim 0 (·.1)) ∧ r.1.1 = o.getD nothing ∧ r.2 = S i ∧ (∀ l ≠ i, r.1.2 l = S l) ∧
      Crewed O.free i a y (session D i ω a x (∑ l, image a.2 (whole (update x i y l))) gid msg).run
        (fun _ => keyed (∑ l, image a.2 (whole (update x i y l))) gid) o S := by
  obtain ⟨x, hx, u, d, rfl⟩ := (can_crew (inp := (a, l))).1 c
  exact ⟨x, u.1.1, update u.1.2 i u.2, hx, rfl, (update_self i u.2 u.1.2).symm, fun l h => (update_of_ne h ..).symm, (crewed_of d).free⟩
theorem honest_ends {v} (e : Ends O (answer D i) (honest D i ω gid msg) v) :
    ∃ l st, some (v.x, l) ∈ (D.search 64).support ∧ Can O.rel ((crew D i ω gid msg (v.a, l)).serve (answer D i v.a v.x) start) ((v.out, st), v.state) := by
  obtain ⟨l, m, c⟩ := e.unlog
  rw [honest, serve_map] at c
  obtain ⟨u, c, e⟩ := can_map.1 c
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  exact ⟨l, u.1.2, m, e ▸ e' ▸ c⟩
theorem ct_ne (mu w) : O.ct mu w ≠ [] := fun h => by have := congrArg List.length h; rw [Ora.ct, length_take48] at this; cases this
theorem given_eq {k w z σ} : given O ω k msg w z = some σ ↔ (size z < 524288 - 196 ∧
    (∀ p, useHint ((combine k (O.ct (O.mu k msg) w) (O.ch (O.mu k msg) w) w z).h p) (reached k (O.ch (O.mu k msg) w) z p) = w p) ∧
    weight (combine k (O.ct (O.mu k msg) w) (O.ch (O.mu k msg) w) w z).h ≤ ω) ∧ (msg, combine k (O.ct (O.mu k msg) w) (O.ch (O.mu k msg) w) w z) = σ := by
  simp only [given, Option.ite_none_right_eq_some, Option.some.injEq]
/-- What the coordinator gives out is accepted at the input of w. -/
theorem is_verified {v : View ρ Forgery} {w z} (k : v.state.key = some t) (g : given O.free ω (.of v.a t) msg w z = some v.out) (new) :
    weight v.out.2.h ≤ ω ∧ v.out.1 = msg ∧ Is O.rel (Verified D new v) (new v (O.mu (.of v.a t) msg ++ w1Encode w)) := by
  obtain ⟨⟨a, b, c⟩, e⟩ := (given_eq (O := O)).1 g
  obtain ⟨p, p', -⟩ := combine_passes (Q := Empty) (R := fun _ => Unit) O.H (.of v.a t) msg w z b a
  refine ⟨e ▸ c, e ▸ rfl, ?_⟩
  rw [Verified, k, Option.elim]
  refine (is_forged O _ _ _).congr ?_
  have p : w1At (.of v.a t) v.out.2 (O.H v.out.2.ct) = w := e ▸ p
  have p' : size (centred v.out.2.z) < 524288 - 196 := e ▸ p'
  rw [p, show v.out.1 = msg from e ▸ rfl]
  exact propext ⟨And.right, fun h => ⟨⟨p', e ▸ rfl⟩, h⟩⟩
theorem not_verified {v : View ρ Forgery} (e : v.out = nothing) (new) : ¬ Can O.rel (Verified D new v) True := fun c => by
  rw [Verified] at c
  rcases k : v.state.key with _ | t <;> rw [k, Option.elim] at c
  · exact (can_pure.1 c).mp trivial
  · have := (of_eq_true ((is_forged O _ _ _).eq _ c).symm).1.2
    rw [e] at this
    exact ct_ne _ _ this.symm
/-- A run gives nothing, or a signature at a flagged input. -/
theorem signed_or {v} (e : Ends O (answer D i) (honest D i ω gid msg) v) : v.out = nothing ∨ ∃ input, (weight v.out.2.h ≤ ω ∧ v.out.1 = msg ∧
    v.state.approved = [msg] ∧ input ∈ v.state.flagged ∧ v.state.books.res = 1) ∧ ∀ new, Is O.rel (Verified D new v) (new v input) := by
  obtain ⟨l, st, -, c⟩ := honest_ends e
  obtain ⟨x, o, S, -, e₁, e₂, -, c⟩ := crew_ends c
  rcases session_ends rfl c with ⟨rfl, -⟩ | ⟨B, -, ⟨rfl, -⟩ | ⟨j, e, I, r, -, ⟨k, ap, res, fl⟩, g⟩⟩
  iterate 2 exact .inl e₁
  rcases o with _ | σ
  · exact .inl e₁
  rw [← show v.state = S i from e₂] at k ap res fl
  rw [← show v.out = σ from e₁] at g
  have h new := is_verified k g.symm new
  exact .inr ⟨_, ⟨(h fun _ _ => True).1, (h fun _ _ => True).2.1, ap, fl, res⟩, fun new => (h new).2.2⟩

theorem agrees : Agrees := fun ρ D i ω gid msg => by
  refine ⟨odds_zero fun O _ v e c => ?_, odds_zero fun O _ v e c => ?_, fun w => tied ρ D i w _ ▸ odds_zero fun O _ v e c => ?_⟩
  · obtain ⟨l, hl, f, f', ready, ready', j, r, hr, r', hr', s, s', ne⟩ := of_eq_true (can_pure.1 c).symm
    obtain ⟨_, -, c⟩ := e.unlog
    obtain ⟨x, o, S, -, -, e₂, e₃, c⟩ := crew_ends c
    rw [show v.state = S i from e₂] at s
    rw [show v.out.2 l = S l from e₃ l hl] at s'
    rcases session_ends rfl c with ⟨-, h, -⟩ | ⟨B, h, -⟩
    · exact h _ _ _ s
    cases h _ _ _ s; cases h _ _ _ s'
    obtain ⟨e, I, u, L⟩ := Begun.lives_of_ready hr
    rw [Option.mem_def, L.ready, Option.ite_none_right_eq_some] at hr hr'
    cases hr.2; cases hr'.2; exact ne rfl
  · obtain ⟨b, c, h⟩ := can_bind.1 c
    obtain ⟨n, h⟩ := of_eq_true (can_pure.1 h).symm
    obtain ⟨_, p, k⟩ := (signed_or e).resolve_left n
    exact h ((k _).eq _ c ▸ p)
  · rcases signed_or e with n | ⟨_, p, k⟩
    · exact not_verified n _ c
    have := of_eq_true ((k _).eq _ c).symm
    split_ifs at this
    · exact this (by simp [p.2.1, p.2.2.1])
    · exact this p.2.2.2.1

/-- On these answers no step of a session fails. -/
structure Lucky (O : Ora D) (ω : ℕ) (a : Rho × Mat) (X : Fin ρ.T → Pair) (gid : Dig) (msg : Bytes) : Prop where
  commits : ∀ l tk, O.commit l a.2 gid tk ≠ none
  room : ρ.K ≤ ρ.Qa ∧ (Books.empty : Books ρ).Holds ρ.ns ∧ 0 < ρ.Q ∧ 0 < ρ.ns
  flags : ∀ B : Begun O a.2 gid, ∃ j e I r, B.Lives j e I r ∧ ∀ l h, ρ.admits I (sampleInBall (O.H h)) ∧
    D.accept (theta I (sampleInBall (O.H h)) (real (X l)) ((B.Y l j).1, (B.Y l j).2 + r l)) (O.C (.draw (B.tk l) 2 j))
  passes : ∀ (B : Begun O a.2 gid) j e I r, B.Lives j e I r → let k := PK.of a (∑ l, image a.2 (whole (X l)))
    given O ω k msg (B.w j e I r) (ρ.offset e + ∑ l, ((B.Y l j).1 + scale (O.ch (O.mu k msg) (B.w j e I r)) (whole (X l)).1)) ≠ none
theorem Lucky.gives (L : Lucky O ω a (update x i y) gid msg) (hO : O.free = O) (c : Crewed O i a y (session D i ω a x
    (∑ l, image a.2 (whole (update x i y l))) gid msg).run (fun _ => keyed (∑ l, image a.2 (whole (update x i y l))) gid) o S) :
    o.getD nothing ≠ nothing := by
  rcases session_ends hO c with ⟨-, -, ⟨l, tk, h⟩ | h⟩ | ⟨B, -, ⟨-, h⟩ | ⟨j, e, I, r, K, -, g⟩⟩
  · exact absurd h (L.commits l tk)
  · exact absurd ⟨L.room.1, L.room.2.1⟩ h
  · obtain ⟨j, e, I, r, K, f⟩ := L.flags B
    exact absurd ⟨⟨j, fun l => by rw [K.ready]; exact congrArg Option.isSome (if_pos (f l _))⟩, L.room.2.2⟩ h
  · obtain ⟨σ, h⟩ := Option.ne_none_iff_exists'.1 (L.passes B j e I r K)
    rw [g, h, ← (given_eq.1 h).2]
    exact fun h => ct_ne _ _ (congrArg (·.2.ct) h)
theorem Begun.lives {A : Mat} (B : Begun O A gid) {j} (h : ∃ e, (B.sets j e).isSome)
    (f : ∀ l I, (D.finer A (B.Y l j) I (O.C (.draw (B.tk l) 1 j))).isSome) : ∃ e I r, B.Lives j e I r :=
  ⟨h.choose, _, fun l => (D.finer ..).get (f l _), dif_pos h, (Option.some_get h.choose_spec).symm, fun l => (Option.some_get (f l _)).symm⟩
theorem lucky_of_steady {η γ1 γ2 γ β X} (St : Steady D 1) (Sh : Short D η γ1 γ2 γ β) (pl : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome)
    (F : O.Fits) (hX : ∀ l, some (X l) ∈ D.piece.support) : Lucky O.free 1536 a X gid msg := by
  obtain ⟨-, J, n, K, Qa, Q, H⟩ := St.room
  refine ⟨fun l tk h => ?_, ⟨(one_mul _).ge.trans Qa, one_mul ρ.ns ▸ H, Q, n⟩, fun B => ?_, fun B j e I r L => ?_⟩
  · obtain ⟨_, _, e, -⟩ := Apart.commit_some (i := l) St F a.2 gid tk
    cases e.symm.trans h
  · obtain ⟨e, I, r, L⟩ := B.lives (j := ⟨0, n.trans K⟩) ⟨⟨0, J⟩, pl ..⟩ fun l I => St.draws.2.1 ..
    exact ⟨_, e, I, r, L, fun l h => ⟨(St.tests.2 ..).1, St.tests.1 ..⟩⟩
  have d l := Sh.draws a.2 _ _ (B.hY l j)
  have d' l := (d l).2.2 I _ _ (L.2.2 l)
  obtain ⟨u, hu, near⟩ := sums ρ Sh.grids.1 a.2 e I (B.Y · j) r γ 0 0 0 Sh.grids.2.1 Sh.grids.2.2 fun l => ⟨(d' l).1, fun p => ⟨(d l).2.1 p, (d' l).2.2 p⟩⟩
  simp only [sum_add_distrib, add_sub_cancel_right] at hu
  rw [Begun.w, hu]
  refine Option.ne_none_iff_exists'.2 ⟨_, given_eq.2 ⟨⟨?_, hint_of_near ?_, weight_le _⟩, rfl⟩⟩
  · exact ((size_add_le _ _).trans (add_le_add (Sh.sizes.1 e) (size_sum_short _ (fun l => (d l).1) fun l => (Sh.piece _ (hX l)).1))).trans_lt Sh.sizes.2.1
  · refine (gap_short a _ (ρ.offset e) (y := fun l => ((B.Y l j).1, (B.Y l j).2 + r l)) near (fun l => (d' l).2.1) fun l => (Sh.piece _ (hX l)).2).trans_lt ?_
    have := Sh.sizes.2.2
    rw [mul_add] at this; omega
theorem completes (ρ : Row) (D : Draws ρ) (η γ1 γ2 γ β) (St : Steady D 1) (Sh : Short D η γ1 γ2 γ β)
    (pl : ∀ A x keys e, (places (ρ := ρ) A x keys e).isSome) (i gid msg) : odds D (answer D i) (honest D i 1536 gid msg) (Signed D 1536 msg) = 1 := by
  refine odds_one (none_notMem_search St.piece) fun O F v e b c => ?_
  obtain ⟨l, st, m, k⟩ := honest_ends e
  obtain ⟨x, o, S, hx, e₁, -, -, k⟩ := crew_ends k
  have hX l : some (update x i v.x l) ∈ D.piece.support := by
    by_cases h : l = i
    · rw [h, update_self]; exact mem_search m
    obtain ⟨_ | ⟨z, s⟩, m', e⟩ := hx l
    · exact absurd m' (none_notMem_search St.piece)
    · rw [update_of_ne h, e]; exact mem_search m'
  obtain ⟨_, p, s⟩ := (signed_or e).resolve_left fun h => (lucky_of_steady St Sh pl F hX).gives rfl k (e₁.symm.trans h)
  exact (s _).eq _ c ▸ p
attribute [local irreducible] Ball in
set_option linter.constructorNameAsVariable false in
/-- At the small row, the path on which keys, nonces, refinements and pads are 0. -/
theorem small_signs {m : ℕ} (hm : m ≤ 256) : ∃ D : Draws (small m), D.Near smallChoice ∧
    ∀ i gid msg, 0 < odds D (answer D i) (honest D i 55 gid msg) (Signed D 55 msg) := by
  obtain ⟨D, near, pc, s, s', -, h₀, h₁, v₂, m₂, h₂⟩ := samplers_strong (small m) smallChoice le_rfl (by norm_num [smallChoice]) le_rfl
    (by norm_num [smallChoice]) {0}
  refine ⟨D, near, fun i gid msg => ?_⟩
  have a : Rho × Mat := 0
  obtain ⟨v₀, m₀, h₀⟩ := h₀ a.2 0 (mem_singleton_self _) (small_nonce a.2)
  obtain ⟨v₁, m₁, h₁⟩ := h₁ 0 (mem_singleton_self _) a.2 (fun _ => some 0) (small_finer a.2)
  obtain ⟨o, ho⟩ := exists_ball
  let C : (c : Cell (small m)) → c.Ans D := fun
    | .token .. | .view .. | .seeds _ => 0 | .low .. | .high .. => (0, some 0) | .order .. => rowKeys m | .draw _ u _ => ![v₀, v₁, v₂] u
  have pd {γ : Type} [Fintype γ] [Nonempty γ] (v : γ) : (0, some v) ∈ (padded (pure false) γ).support := by
    simp only [padded, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, by simp, false, rfl, v, by simp, rfl⟩
  have hC c : C c ∈ (c.law D).support := by
    rcases c with _ | _ | _ | _ | _ | _ | ⟨_, u, _⟩
    iterate 2 exact PMF.mem_support_uniformOfFintype _
    · rw [Cell.law, s]; exact pd _
    · rw [Cell.law, s']; exact pd _
    iterate 2 exact PMF.mem_support_uniformOfFintype _
    fin_cases u; exacts [m₀, m₁, m₂]
  let O := Ora.of (fun _ => o) C 0
  obtain ⟨l, hl⟩ := D.samples.support_nonempty
  have ms : some (0, [l]) ∈ (D.search 64).support :=
    search_mem (pc ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨0, small_piece, rfl⟩) hl (small_check l)
  have X : update (fun _ => (0 : Pair)) i 0 = fun _ => 0 := update_eq_self i _
  have Y (B : Begun O.free a.2 gid) l j : B.Y l j = 0 := Option.some.inj ((B.hY l j).symm.trans h₀)
  have R {B : Begun O.free a.2 gid} {j e I r} (L : B.Lives j e I r) l : r l = 0 := Option.some.inj ((L.2.2 l).symm.trans (Y B l j ▸ h₁ I))
  have im : image a.2 0 = 0 := by simp [Common.image, modq_zero, app_zero]
  have L : Lucky O.free 55 a (update (fun _ => 0) i 0) gid msg := by
    rw [X]
    refine ⟨fun l tk h => ?_, ⟨le_of_lt (by decide : 2 < 1024), small_holds (by decide : 2 ≤ 4), (by decide : 0 < 1024), two_pos⟩, fun B => ?_,
      fun B j e I r L => ?_⟩
    · have : (every fun j => D.nonce a.2 (O.free.C (.draw tk 0 j))) = some 0 := every_eq_some.2 (funext fun j => h₀)
      rw [Ora.commit, this] at h; cases h
    · obtain ⟨e, I, r, L⟩ := B.lives (j := ⟨0, two_pos⟩) ⟨⟨0, one_pos⟩, by
        rw [Begun.sets, B.low_sum]; simp only [Y, im, index_zero, low_zero, sum_const_zero]; exact small_places_zero hm a.2 _⟩
        fun l I => by rw [Y]; exact congrArg Option.isSome (h₁ I)
      refine ⟨_, e, I, r, L, fun l _ => ⟨ho, ?_⟩⟩
      rw [Y, R L, add_zero]
      exact h₂ _ (small_theta I (sampleInBall o))
    have w : whole 0 = 0 := Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
    have hw : B.w j e I r = highBits 0 := by
      simp only [Begun.w, Y, R L, im, index_zero, steps_zero, sum_const_zero, highs_zero (ρ := small m) rfl]
      funext p; show 0 = useHint false 0; decide +kernel
    have z c : reached (.of a 0) c 0 = 0 := by
      have : scaleUp (high 0) = 0 := by simpa [show Common.low 0 = 0 from funext fun _ => rfl, modq_zero] using scaleUp_high_add_low 0
      simp only [reached, PK.of, this, modq_zero, app_zero, scale_zero, sub_zero]
    simp only [hw, Y, w, im, show (small m).offset e = 0 from rfl, Prod.fst_zero, Prod.snd_zero, scale_zero, add_zero, sum_const_zero]
    refine Option.ne_none_iff_exists'.2 ⟨_, given_eq.2 ⟨⟨by simp [size], hint_of_near (by rw [z]; simp [size, centred]), ?_⟩, rfl⟩⟩
    simp [combine, z, weight]
  obtain ⟨u, c⟩ := can_exists (Ora.of_total (fun _ => o) C 0) (((session D i 55 a (fun _ => 0) _ gid msg).run fun _ => keyed _ gid).serve
    (answer D i a 0) (keyed _ gid))
  have c' := (can_crew (inp := (a, [l]))).2 ⟨fun _ => 0, fun _ => ⟨_, ms, rfl⟩, u, c, rfl⟩
  obtain ⟨log, k⟩ := relog [] (p := honest D i 55 gid msg (a, [l])) (r := (u.1.1.getD nothing, u.2)) (by
    rw [honest, serve_map]; exact can_map.2 ⟨_, c', rfl⟩)
  have e : Ends O (answer D i) (honest D i 55 gid msg) ⟨a, 0, _, _, log⟩ := ⟨[l], ms, k⟩
  obtain ⟨_, p, s⟩ := (signed_or e).resolve_left (L.gives rfl (crewed_of c).free)
  obtain ⟨b, hb⟩ := can_exists (Ora.of_total (fun _ => o) C 0) (Signed D 55 msg ⟨a, 0, _, _, log⟩)
  exact odds_pos hC e (eq_true ((s _).eq _ hb ▸ p) ▸ hb)

theorem signs : Signs := ⟨completes, ⟨fun m => ⟨toy_steady m, toy_short m⟩, toy_places⟩, fun _ _ => small_signs⟩
end RimeCapped.Wit
