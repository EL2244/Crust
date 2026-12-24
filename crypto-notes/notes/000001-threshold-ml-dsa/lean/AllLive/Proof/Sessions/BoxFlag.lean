import AllLive.Proof.Sessions.BoxBind
/-! # Flag keeps the tie -/
noncomputable section
namespace AllLive.Proof.Boxed
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Outer (Side Entry)
open Held (Content)
variable {G : Setting} {α β : Type} {g : Tbl G} {b : Fixed G} {γ : Dig} {s : Front G} {K : Kept G} {E : List (Entry G.r)}
  {cs : List (Content G.r)}

theorem steerAt_spec {r : Row} {f : Bytes → Out} {A T mu w} {p : Pick} (h : steerAt r f A T mu w = some p) :
    p.c = sampleInBall (f p.ctilde) ∧ Filter p.c := by
  simp only [steerAt, Option.map_eq_some_iff] at h
  obtain ⟨j, hj, e⟩ := h
  have := choose_filter hj
  rw [← e]
  exact ⟨by simp only, by simpa only using this⟩
/-- On a complete content the box has the picks that each Flag computes. -/
theorem Both.picks_eq (R : Records g b γ s K) (A : K.Apart) {x c i a e pads p} (B : Both g b γ s K x c) (o : (i, a, e) ∈ K.opened)
    (q : e.ssid = x.ssid) (src : ∀ j, Source g b γ K j (e.cms j) (pads j)) (hp : c.picks = some p) : p = picksAt g b e pads := by
  obtain ⟨all, eq⟩ := B.picks p hp
  rw [eq i a e o q]
  congr 1; funext j
  unfold full; split_ifs with hj
  · exact (R.corrupt hj (src j)).symm
  · obtain ⟨a', e', o', q'⟩ := B.bound j (all j hj)
    obtain rfl := R.session A o' o (q'.trans q.symm)
    exact R.pad A (.inl ⟨a', e', o', (R.opened _ _ _ o').2.2.2.1.symm, (B.opened _ _ _ o' q').2.2⟩) (src j)
theorem not_tested (R : Records g b γ s K) (A : K.Apart) {n : ℕ} {i gid a e} (hs : s.states[n]? = some (i, gid, .revealed a e)) :
    ¬ Tested K i e.ssid := fun ⟨a', e', o, x, q⟩ => by
  obtain ⟨-, -, t1, t2, t3⟩ := R.state _ _ _ _ hs
  obtain ⟨rfl, -⟩ := R.once A (R.tested _ _ _ _ x).1 t2 q
  exact t3 (List.mem_map.2 ⟨_, x, t1⟩)
def marked (c : Content G.r) (i : G.Party) (f : Fin G.r.K → Bool) : Content G.r :=
  { c with flags := update c.flags i (some f), spoilt := c.picks.isNone }
theorem run_flag {m : ℕ} {c i} {a : Tok G.r} {picks : Fin G.r.K → Option Pick} {streams} (hc : cs[m]? = some c) (hy : c.y i = some a.y)
    (new : c.flags i = none) (ch : ∀ k, c.picks.elim (Inner.steered streams k) (fun p => (p k).map (·.c)) = (picks k).map (·.c)) :
    run g (Outer.inner (.flag m i streams)) (below b cs) =
    (testLaw G.r true).map fun u => (some (bitsAt b i a picks u), below b (cs.set m (marked c i (bitsAt b i a picks u)))) := by
  rw [run_inner]
  have hc' : (below b cs).contents[m]? = some c := hc
  simp only [Held.answer, hc', hy, new, ch]
  show (testLaw G.r true).bind _ = _
  refine congrArg _ (funext fun u => ?_)
  have : (fun k => ((picks k).map (·.c)).any fun ch => acceptAt G.r ((below b cs).k.x i) (a.y k) ch (u k)) = bitsAt b i a picks u :=
    funext fun k => by unfold bitsAt; cases picks k <;> rfl
  simp only [comp_apply, ← this]; rfl
theorem tie_marked {n m : ℕ} {i gid a e x c lb picks bits pads} (t : Tie g (b, s, K) E cs) (R : Records g b γ s K)
    (hx : E[m]? = some x) (hc : cs[m]? = some c) (q : x.ssid = e.ssid) (un : ¬ Tested K i e.ssid) :
    Tie g (b, s.put n i gid (.flagged a e lb picks bits), K.test (i, a, e, pads)) E (cs.set m (marked c i bits)) := by
  have te : ∀ y ∈ K.tested, y ∈ (K.test (i, a, e, pads)).tested := fun _ => List.mem_cons_of_mem _
  refine ⟨by simp only [List.length_set, t.length], t.once, t.cover, fun d k j h => (t.sent d k j h).more te, fun j => ?_,
    fun m' x' c' hx' hc' => ?_⟩
  · have := countP_set (y := marked c i bits) (fun c => (c.y j).isSome) hc
    have r := t.room j
    simp only [marked] at this r ⊢
    exact le_of_eq_of_le (by omega) r
  · rcases set_cases hc' with ⟨rfl, rfl⟩ | ⟨ne, hc'⟩
    · obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
      have B := t.both _ _ _ hx hc
      have me : Tested (K.test (i, a, e, pads)) i x'.ssid := ⟨a, e, pads, List.mem_cons_self .., q.symm⟩
      refine ⟨B.opened, B.bound, B.made, B.picks, B.waiting, fun _ => ⟨i, me⟩, fun j f => ?_, fun j f => (B.asked j f).more te,
        fun n' j gd a' e' lb' p' bits' h q' => ?_, B.sent, B.value⟩
      · by_cases ji : j = i
        · exact ji ▸ me
        · exact (B.flags j (by simpa only [marked, update_of_ne ji] using f)).more te
      · rcases put_cases (s := s) h with ⟨-, y⟩ | ⟨-, y⟩
        · cases y
          exact ⟨update_self .., by_contra fun f => un (q ▸ B.asked i (Option.isSome_iff_ne_none.2 f))⟩
        · have ji : j ≠ i := fun ji => by
            obtain ⟨-, -, -, -, o, z, -⟩ := R.state _ _ _ _ y
            exact un ⟨a', e', o, ji ▸ z, q'.trans q⟩
          exact ⟨(update_of_ne ji ..).trans (B.live _ _ _ _ _ _ _ _ y q').1, (B.live _ _ _ _ _ _ _ _ y q').2⟩
    · refine (t.both _ _ _ hx' hc').more rfl (fun _ => rfl) te fun n' j gd a' e' lb' p' bits' h q' => ?_
      refine (put_cases (s := s) h).elim (fun y => ?_) (·.2)
      cases y.2
      exact (ne (place_eq t.once hx' hx (q'.symm.trans q.symm))).elim
theorem asked_flag (n sds) : Asked g (.flag n sds) := fun b s K E cs F F' l t z le => by
  have idle : avg (PMF.pure ((none, s), K)) (fun y => F (y.1.1, b, y.1.2, y.2)) ≤
      avg (PMF.pure ((none, above (b, s, K) E), below b cs)) fun y => F' (y.1.1, y.1.2, y.2) := sure_le (le _ _ _ _ _ fun _ => t)
  rcases hs : s.states[n]? with _ | ⟨i, gid, _ | ⟨a, e⟩ | _ | _⟩
  case none => simp only [step, Outer.answer, hs, above_none hs]; exact idle
  case some.revealed =>
    obtain ⟨K₁, op, ev⟩ := flag_law g summed b (K := K) sds hs
    have R₀ : Records g b (gidOf g s) s K := l.1.records
    obtain ⟨hi, rfl, -, o, -⟩ := R₀.state _ _ _ _ hs
    rw [ev]
    simp only [Outer.answer, above_state hs, view]
    rw [run_bind]
    erw [run_sure (v := fun j => cmAt g K.written (gidOf g s) j (sds j)) fun j => run_commit ..]
    rw [PMF.pure_bind]
    have drop {K'} (gr : Grown g K K') : F (none, b, s.put n i (gidOf g s) .spent, K') ≤
        F' (none, (above (b, s, K) E).spend n i (gidOf g s), below b cs) :=
      (le _ _ _ _ _ fun _ => t.drop gr n i _).trans_eq (by rw [above_drop gr])
    by_cases pass : (fun j => cmAt g K.written (gidOf g s) j (sds j)) = e.cms
    swap
    · erw [if_neg pass, if_neg pass]; exact sure_le (drop op.1)
    erw [if_pos pass, if_pos pass]
    rw [run_bind]
    erw [run_sure (v := padsAt g K (gidOf g s) sds) fun j => run_sure fun k => run_pad ..]
    rw [PMF.pure_bind, run_bind]
    erw [run_sure (v := picksAt g b e (padsAt g K (gidOf g s) sds)) fun k => run_steer ..]
    rw [PMF.pure_bind, run_bind]; erw [run_side]; rw [PMF.pure_bind, run_bind, run_sample, PMF.bind_map, avg_bind', avg_bind']
    set picks := picksAt g b e (padsAt g K (gidOf g s) sds) with hp
    have gr : Grown g K (K₁.note (.s (labelOf e picks)) (g.value (.s (labelOf e picks)))) := op.1.trans (.note _ _)
    refine avg_le_avg fun ok _ => ?_
    cases ok
    · exact sure_le (drop gr)
    simp only [if_true, comp_apply]
    set K₂ := K₁.note (.s (labelOf e picks)) (g.value (.s (labelOf e picks)))
    by_cases A : K₂.Apart
    swap
    · rw [avg_zero _ fun y hy => z _ _ _ fun v => A ?_]; exact bot_le
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact v.2.1
    have R := R₀.later gr.later
    obtain ⟨kw, ks, ko, kt⟩ := gr.fields
    have t₂ : Tie g (b, s, K₂) E cs := t.more rfl rfl ko ks (kt ▸ fun _ => id) fun _ _ _ _ _ _ _ _ => id
    obtain ⟨x, c, q, hx, hc⟩ := t.find (t.cover i e.ssid ⟨a, e, o, rfl⟩)
    have B := t₂.both _ _ _ hx hc
    have un := not_tested R A hs
    rw [run_bind, run_sure (v := fun k => (picks k).map fun p => g.f p.ctilde) fun k => by
      cases picks k
      exacts [rfl, by rw [Option.elim, run_map]; erw [run_fips]; rw [PMF.pure_map]; rfl], PMF.pure_bind, run_map]
    erw [run_flag (a := a) (picks := picks) hc (B.opened i a e (ko ▸ o) q.symm).2.1
      (by_contra fun f => un (q ▸ B.flags i (Option.isSome_iff_ne_none.2 f))) fun k => ?_]
    · simp only [avg_map']
      refine avg_le_avg fun u _ => (le _ _ _ _ _ fun _ => tie_marked t₂ R hx hc q un).trans_eq ?_
      simp only [above, Front.put, List.map_set, Kept.test, kw]
      rfl
    · cases hq : c.picks with
      | some p =>
        rw [B.picks_eq R A (ko ▸ o) q.symm (fun j => (R₀.source op pass j).mono (fun _ => id) fun _ => List.mem_cons_of_mem _) hq]; rfl
      | none =>
        simp only [Option.elim, Inner.steered]
        cases hk : picks k with
        | none => rfl
        | some p =>
          obtain ⟨u, v⟩ := steerAt_spec (hp ▸ hk : picksAt g b e _ k = some p)
          simp only [Option.map_some, ← u, Option.filter_some, v, decide_true, if_true]
  all_goals simp only [step, Outer.answer, hs, above_state hs, view]; exact idle
end AllLive.Proof.Boxed
