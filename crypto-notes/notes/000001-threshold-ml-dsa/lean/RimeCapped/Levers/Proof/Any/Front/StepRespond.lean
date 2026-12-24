import RimeCapped.Levers.Proof.Any.Front.StepRespondMasks
/-! # Any T of N: the step Respond -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest Tag Masked)
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {key : Key G} {b b' h : ℕ} {t : St G} {ω : Hidden G.ρ} {T T' U : Table D} {u : Rec G}
  {S : Signers G} {j : Fin G.ρ.K} {r : Ready G.ρ × Bytes}

/-- The code of the holder, once the tests have passed. -/
theorem respond_run (hu : t.sessions[h]? = some u) (h5 : u.stage = 5) (hS : u.S = some S) (hr : u.ready j = some r)
    (hm : (t.books u.i).MayAnswer (u.first + j % G.ρ.ns)) : (Direct.onRespond D key h j (t.real ω) u.i (u.fill (ω u.run))).run =
      masks D (S.honest.erase u.i) u.last j r.2 r.1.c u.i >>= fun m => pure (some ((fun p => Int.cast ((r.1.y.1 + scale r.1.c (key.answering u.i S)) p)) +
        ∑ l, if u.i < l then m l else -m l, (answered t u j r.1 0 0).real ω)) := by
  have e := real_put (t := t) (h := h) (ω := ω) u ((t.books u.i).answered (u.first + j % G.ρ.ns) r.1.I r.1.c)
  rw [put_self hu, fill_five h5 hS] at e
  rw [fill_five h5 hS, Direct.onRespond, hr, need_bind, Option.elim_some, test_bind, if_pos (by exact hm), lift_bind, Direct.respond, bind_assoc]
  have e' : _ = (answered t u j r.1 0 0).real ω := e
  refine bind_congr fun m => ?_
  rw [pure_bind, ← e']; rfl
/-- The end of the step, on a table that holds all masks of the holder. -/
theorem below_known {X : Aimed G} {n : ℕ} {z : Vec 5 ℤ} (k : Tabs a b t ω T T') (hX : t.aims u.last = some X) (hS : X.S = S)
    (hx : X.hit j = some (r.1.input, r.2, r.1.c)) (hi : u.i ∉ t.done (u.last, j)) (A : Adds (S.honest.erase u.i) u.last j r.2 r.1.c u.i n T U)
    (hb : b + n ≤ b') (known : ∀ l ∈ S.honest.erase u.i, U.mask u.last j r.2 r.1.c u.i l ≠ none) {out : Masked}
    (e : (fun p => Int.cast (z p)) + ∑ l ∈ S.honest.erase u.i, signed U u.last j r.2 r.1.c u.i l = out) :
    Below (Ends a b' t h u ω) 0 (masks D (S.honest.erase u.i) u.last j r.2 r.1.c u.i >>= fun m => pure (some ((fun p => Int.cast (z p)) +
      ∑ l, if u.i < l then m l else -m l, (answered t u j r.1 0 0).real ω))) U (pure (some (out, answered t u j r.1 z out), T')) := by
  subst e
  refine (Below.pure (v := some (_, _)) (b := (some (_, _), T')) ⟨rfl, tabs_answered k hX hS hx hi A hb known⟩).congr ?_ rfl
  rw [run_bind, run_masks known, PMF.pure_bind]
  refine congrArg (fun v => run (pure (some (_ + v, _))) U) ?_
  rw [← sum_subset (subset_univ (S.honest.erase u.i)) fun l _ q => by simp only [if_neg q, neg_zero, ite_self]]
  exact sum_congr rfl fun l q => by simp only [if_pos q, signed]

theorem below_respond (s : t.Sane) (k : Tabs a b t ω T T') (hu : t.sessions[h]? = some u) (h5 : u.stage = 5) (hS : u.S = some S)
    (hr : u.ready j = some r) (hm : (t.books u.i).MayAnswer (u.first + j % G.ρ.ns)) (hb : b + (G.N + 1) ≤ b') :
    Below (Ends a b' t h u ω) 0 (Direct.onRespond D key h j (t.real ω) u.i (u.fill (ω u.run))).run T (respond key t T' u j) := by
  have m := List.mem_of_getElem? hu
  have o := k.toBase.sound
  have w := s.well u m
  have p5 : u.passed = 5 := by have := w.stage; omega
  have team {v : Rec G} (hv : v ∈ t.sessions) (h4 : 4 ≤ v.passed) (e : v.last = u.last) : v.S = some S :=
    (o.view v hv u m (by omega) (by omega) (o.last v hv u m h4 (by omega) e).1).1.trans hS
  obtain ⟨X, hX, hx⟩ := s.ready u m p5
  replace hX : t.aims u.last = some X := hX
  have eS : X.S = S := by
    obtain ⟨⟨v, hv, v1, v2, v3, -⟩, -⟩ := s.aims _ X hX
    exact Option.some.inj (v3.symm.trans (team hv v1 v2))
  have hit : X.hit j = some (r.1.input, r.2, r.1.c) := by
    have := hx j r hr
    simp only [Rec.target, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at this
    obtain ⟨_, -, _, -, x, e, rfl⟩ := this
    exact e
  have hi : u.i ∉ t.done (u.last, j) := fun c => by
    obtain ⟨v, hv, v1, v2, v3, -, v5⟩ := s.done _ _ _ c
    cases s.one_last o hv m (by omega) (by omega) v3 v1
    exact v5 hm.2
  have ms := k.seals.masks _ X hX j _ hit
  rw [eS] at ms
  rw [respond_run hu h5 hS hr hm]
  simp only [respond, hS, hr, Option.elim_some, Option.filter_some, hm, decide_true, if_true]
  by_cases all : S.honest.erase u.i ⊆ t.done (u.last, j)
  · have e : t.done (u.last, j) = S.honest.erase u.i := (Subset.antisymm all fun l c => by
      obtain ⟨v, hv, v1, v2, v3, -⟩ := s.done _ _ _ c
      exact mem_erase.2 ⟨fun q => hi (q ▸ c), v1 ▸ (s.well v hv).mem (by omega) (team hv (by omega) v3)⟩).symm
    have me := w.mem (by omega) hS
    rw [if_pos all, pure_bind]
    exact below_known (n := 0) k hX eS hit hi ⟨.refl _, fun _ _ => rfl, by simp⟩ (by omega)
      (fun l q => mask_comm ▸ ms.1 l (all q) u.i (mem_erase.2 ⟨(mem_erase.1 q).1.symm, me⟩)) (last_sum ms me e)
  rw [if_neg all]
  obtain ⟨l₀, in₀, out₀⟩ := not_subset.1 all
  have z₀ : T.mask u.last j r.2 r.1.c u.i l₀ = none := by
    by_contra c
    rcases k.seals.unread _ _ _ _ _ _ c with q | q <;> rcases le_total u.i l₀ with p | p <;> simp_all
  refine .early (masks D ((S.honest.erase u.i).erase l₀) u.last j r.2 r.1.c u.i) (.left fun v hv => ?_)
  obtain ⟨A, known⟩ := mem_masks hv
  have z₁ : v.2.mask u.last j r.2 r.1.c u.i l₀ = none :=
    (A.frame _ fun l q e => (mem_erase.1 q).1 (pair_inj e).symm).trans z₀
  let z := r.1.y.1 + scale r.1.c (key.answering u.i S)
  let c₀ : Masked := (fun p => Int.cast (z p)) + ∑ l ∈ (S.honest.erase u.i).erase l₀, signed v.2 u.last j r.2 r.1.c u.i l
  let f : Masked ≃ Masked := if u.i < l₀ then Equiv.addLeft c₀ else Equiv.subLeft c₀
  refine .early (call (sealed (pairMask u.last j r.2 r.1.c u.i l₀))) (((Below.fresh (e := fun _ => 0)
    (q := fun x : Masked => pure (some (f x, answered t u j r.1 z (f x)), T')) z₁ fun x => ?_).weaken (by simp)).congr rfl ?_)
  · have gr := Grows.update z₁ x
    refine below_known (n := G.N + 1) k hX eS hit hi ⟨A.grows.trans gr, fun y q => ?_, ?_⟩ hb (fun l q => ?_) ?_
    · rw [update_of_ne (q l₀ in₀)]; exact A.frame y fun l c => q l (mem_of_mem_erase c)
    · refine (Tab.size_update_le _ _ _).trans ?_
      rw [Nat.cast_add_one, ← add_assoc]; exact add_le_add_left A.size _
    · by_cases e : l = l₀
      · subst e; rw [Table.mask, update_self]; nofun
      · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (known l (mem_erase.2 ⟨e, q⟩))
        rw [show Table.mask (update v.2 _ (some x)) u.last j r.2 r.1.c u.i l = some y from gr _ _ hy]; nofun
    · rw [← sum_erase_add _ _ in₀, sum_congr rfl fun l q => signed_grows gr (known l q), ← add_assoc, signed, Table.mask, update_self]
      simp only [f]
      split_ifs
      · rfl
      · exact (sub_eq_add_neg _ _).symm
  · refine ext_mean fun φ => ?_
    rw [mean_bind, mean_bind']
    exact (mean_unif_equiv f fun x => mean (pure (some (x, answered t u j r.1 z x), T')) φ).symm

theorem step_respond (h : ℕ) (j : Fin G.ρ.K) : StepAt D a key (.respond h j) := by
  intro t T' b Q N s _ _
  have hc : cost (G := G) (.respond h j) = G.N + 2 * G.ρ.K + 5 + G.ρ.K * (G.ρ.G * 2) := rfl
  refine matches_take s h 5 (Direct.onRespond D key h j) (fun u _ => respond key t T' u j) le_self_add
    (fun _ _ v q => by cases v <;> first | rfl | simp [number] at q) fun u g hu h5 _ _ => ?_
  have w := s.well u (List.mem_of_getElem? hu)
  obtain ⟨S, -, hS, -⟩ := w.listed (by have := w.stage; omega)
  rcases hr : u.ready j with _ | r
  · exact meets_fail hu le_self_add (fun ω => by rw [fill_five h5 hS, Direct.onRespond, hr]; rfl) (by simp [respond, hS, hr])
  by_cases hm : (t.books u.i).MayAnswer (u.first + j % G.ρ.ns)
  · refine meets_plain (fun _ => 0) ?_ (fun ω T k => below_respond s k hu h5 hS hr hm (by omega)) (by simp)
    exact All.elim (.pure nofun) fun _ => .elim (.pure nofun) fun _ => .ite (.bind fun _ => .pure fun _ e => by cases e; rfl)
      (.bind fun _ => .pure fun _ e => by cases e; rfl)
  · refine meets_fail hu le_self_add (fun ω => ?_) (by simp [respond, hS, hr, hm])
    rw [fill_five h5 hS, Direct.onRespond, hr, need_bind, Option.elim_some, test_bind, if_neg (by exact hm)]
end RimeCapped.Levers.Any.Middle
