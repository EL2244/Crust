import AllLive.Proof.Sessions.BoxBind
/-! # Reveal keeps the tie -/
noncomputable section
namespace AllLive.Proof.Boxed
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Outer (Side Entry)
open Held (Content)
variable {G : Setting} {α β : Type} {g : Tbl G} {b : Fixed G} {γ : Dig} {s : Front G} {K : Kept G} {E : List (Entry G.r)}
  {cs : List (Content G.r)}

section
variable (R : Records g b γ s K) (A : K.Apart) {n : ℕ} {i gid a} {e : Session G.r} (hs : s.states[n]? = some (i, gid, .committed a))
  (lg : (Low.s (.session γ e.mu e.cms e.sum), e.ssid) ∈ K.log) (hc : e.cms i = a.cm)
include R A lg
theorem same_session {j a' e'} (o : (j, a', e') ∈ K.opened) (q : e'.ssid = e.ssid) : e' = e := by
  have := A _ (R.opened _ _ _ o).2.2.2.2.1 _ lg q
  obtain ⟨mu, ssid, cms, sum⟩ := e; obtain ⟨mu', ssid', cms', sum'⟩ := e'
  simp only [Low.s.injEq, Point.session.injEq, true_and] at this q
  obtain ⟨rfl, rfl, rfl⟩ := this; rw [q]
omit lg
include hs
/-- The digest of a state that has not revealed is that of no opened state. -/
theorem closed {j a' e'} (o : (j, a', e') ∈ K.opened) : a'.cm ≠ a.cm := fun q => by
  obtain ⟨-, -, -, t2, t3⟩ := R.state _ _ _ _ hs
  exact t3 (List.mem_map.2 ⟨_, o, Low.tok.inj (A _ (R.opened _ _ _ o).1 _ t2 q)⟩)
include lg hc
/-- No party has flagged a session that an honest party has still to bind. -/
theorem untested (j) : ¬ Tested K j e.ssid := fun ⟨a', e', o, x, q⟩ => by
  obtain ⟨op, src, -⟩ := R.tested _ _ _ _ x
  obtain rfl := same_session R A lg op q
  rcases src i with ⟨a₁, e₁, o₁, q₁, -⟩ | ⟨sd, m, -⟩
  · exact closed R A hs o₁ (q₁.trans hc)
  · cases A _ (R.state _ _ _ _ hs).2.2.2.1 _ m hc.symm
theorem ready_old {x c} (B : Both g b γ s K x c) (q : x.ssid = e.ssid) : Ready g b γ K i e x c := by
  have un := untested R A hs lg hc
  have op (j a' e') (o : (j, a', e') ∈ K.opened) (q' : e'.ssid = e.ssid) :
      e' = e ∧ j ≠ i ∧ c.y j = some a'.y ∧ x.pads j = a'.sw - cellsOf b.k.a.2 a'.y := by
    obtain rfl := same_session R A lg o q'
    exact ⟨rfl, fun ji => closed R A hs o ((R.opened _ _ _ o).2.2.2.1.symm.trans (ji ▸ hc)), (B.opened _ _ _ o q.symm).2⟩
  refine ⟨q, ?_, op, fun j h => q ▸ B.bound j h, ?_, fun f => ?_, fun j => ⟨?_, ?_⟩, un⟩
  · obtain ⟨j, a', e', o, q'⟩ := B.made
    exact (op _ _ _ o (q'.trans q)).1 ▸ (B.opened _ _ _ o q').1
  · by_contra np
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 np
    obtain ⟨a', e', o, q'⟩ := B.bound i ((B.picks p hp).1 i (R.state _ _ _ _ hs).1)
    exact (op _ _ _ o (q'.trans q)).2.1 rfl
  · obtain ⟨j, t⟩ := B.spoilt f; exact un j (q ▸ t)
  · by_contra f; exact un j (q ▸ B.flags j (Option.isSome_iff_ne_none.2 f))
  · by_contra f; exact un j (q ▸ B.asked j (Option.isSome_iff_ne_none.2 f))
end
theorem findIdx_append {x : Entry G.r} {d} (h : d ∈ E.map (·.ssid)) : (E ++ [x]).findIdx (·.ssid = d) = E.findIdx (·.ssid = d) := by
  obtain ⟨e, he, q⟩ := List.mem_map.1 h
  rw [List.findIdx_append, if_pos (List.findIdx_lt_length_of_exists ⟨e, he, by simpa using q⟩)]
/-- The place of a session: an old entry, or a new one at the end. -/
theorem run_place (R : Records g b γ s K) (t : Tie g (b, s, K) E cs) (o : Out) (d : Dig) {mu : Bytes} (hmu : mu = take 64 o) :
    ∃ E₁ cs₁ x c,
    run g (if E.findIdx (·.ssid = d) < E.length then pure (above (b, s, K) E) else do
      Outer.inner (.start fun p => mu.getD p 0); pure { above (b, s, K) E with entries := E ++ [⟨d, 0, 0⟩] }) (below b cs) =
      .pure (above (b, s, K) E₁, below b cs₁) ∧ E₁[E.findIdx (·.ssid = d)]? = some x ∧ cs₁[E.findIdx (·.ssid = d)]? = some c ∧
    x.ssid = d ∧ cs₁.length = E₁.length ∧ (E₁.map (·.ssid)).Nodup ∧ (∀ y ∈ E.map (·.ssid), y ∈ E₁.map (·.ssid)) ∧
    (∀ j, cs₁.countP (fun c => (c.y j).isSome) = cs.countP fun c => (c.y j).isSome) ∧
    (∀ (m' : ℕ) x' c', m' ≠ E.findIdx (·.ssid = d) → E₁[m']? = some x' → cs₁[m']? = some c' → E[m']? = some x' ∧ cs[m']? = some c') ∧
    (E[E.findIdx (·.ssid = d)]? = some x ∧ cs[E.findIdx (·.ssid = d)]? = some c ∨
      d ∉ E.map (·.ssid) ∧ c = ⟨head o, fun _ => none, none, false, fun _ => none, fun _ => none⟩) := by
  subst hmu
  by_cases h : d ∈ E.map (·.ssid)
  · obtain ⟨x, c, q, hx, hc⟩ := t.find h
    exact ⟨E, cs, x, c, by rw [if_pos (List.getElem?_eq_some_iff.1 hx).1]; rfl, hx, hc, q, t.length, t.once, fun _ => id, fun _ => rfl,
      fun _ _ _ _ a a' => ⟨a, a'⟩, .inl ⟨hx, hc⟩⟩
  have e : E.findIdx (·.ssid = d) = E.length := List.findIdx_eq_length.2 fun x hx => by
    simpa using fun q => h (List.mem_map.2 ⟨x, hx, q⟩)
  have old {δ : Type} {l : List δ} {y z : δ} {m : ℕ} (ne : m ≠ l.length) (h : (l ++ [y])[m]? = some z) : l[m]? = some z := by
    rw [List.getElem?_append] at h; split_ifs at h
    · exact h
    · rw [List.getElem?_singleton] at h; split_ifs at h; omega
  refine ⟨E ++ [⟨d, 0, 0⟩], cs ++ [⟨head o, fun _ => none, none, false, fun _ => none, fun _ => none⟩], ⟨d, 0, 0⟩, _, ?_, by simp [e],
    by simp [e, ← t.length], rfl, by simp [t.length], ?_, fun y hy => by rw [List.map_append]; exact List.mem_append_left _ hy,
    fun j => by simp, fun m' x' c' ne a a' => ⟨old (e ▸ ne) a, old (t.length ▸ e ▸ ne) a'⟩, .inr ⟨h, rfl⟩⟩
  · rw [if_neg (e ▸ lt_irrefl _), run_bind, run_inner, getD_take]
    suffices q : s.states.map (view (E ++ [⟨d, 0, 0⟩])) = s.states.map (view E) by
      refine (PMF.pure_bind ..).trans ?_
      simp only [above, q]; rfl
    refine List.map_congr_left fun ⟨j, gd, p⟩ hp => ?_
    cases p <;> try rfl
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hp
    obtain ⟨-, -, -, -, o', y, -⟩ := R.state _ _ _ _ hn
    simp only [view, findIdx_append (t.cover j _ ⟨_, _, (R.tested _ _ _ _ y).1, rfl⟩)]
  · rw [List.map_append, List.map_singleton]
    exact List.nodup_append.2 ⟨t.once, List.nodup_singleton _, fun y hy z hz q => h (by have : y = d := q.trans (List.mem_singleton.1 hz); rwa [← this])⟩
/-- What the layer does once the session has its place `m`. -/
def bindRest (n : ℕ) (i : G.Party) (gid cm : Dig) (sw : G.r.Wraps) (ctx msg : Bytes) (e : Session G.r) (m : ℕ) (s : Outer.State G) :
    Outer.Code G (Option Seed × Outer.State G) := do
  let x := s.entries.getD m ⟨e.ssid, 0, 0⟩
  let pads ← each G.r.N fun j => if j = i then pure 0 else if j ∈ G.C then Outer.side (.pads gid j (e.cms j)) else pure (x.pads j)
  (← Outer.inner (.bind m i (e.sum - ∑ j, pads j - sw))).elim (pure (none, s.spend n i gid)) fun cells => do
    let sd ← sample (unif Seed)
    pure (some sd, { s with
      states := s.states.set n (i, gid, .revealed e), bound := (i, e.ssid, ctx, msg) :: s.bound
      written := update s.written (gid, i, sd) (some (cm, sw - cells))
      entries := s.entries.set m { x with pads := update x.pads i (sw - cells) } })
theorem reveal_split {a : Outer.State G} {n i gid cm sw ctx msg cms sum} (hs : a.states[n]? = some (i, gid, .committed cm sw))
    (c₁ : Room a.bound i) (c₂ : ctx.length < 256 ∧ cms i = cm) : Outer.answer (.reveal n ctx msg cms sum) a =
    digest Outer.fips a.pk (format ctx msg) >>= fun mu => Outer.side (.point (.session gid mu cms sum)) >>= fun ssid : Dig =>
      (if a.entries.findIdx (·.ssid = ssid) < a.entries.length then pure a else do
        Outer.inner (.start fun p => mu.getD p 0); pure { a with entries := a.entries ++ [⟨ssid, 0, 0⟩] }) >>=
      bindRest n i gid cm sw ctx msg ⟨mu, ssid, cms, sum⟩ (a.entries.findIdx (·.ssid = ssid)) := by
  simp only [Outer.answer, hs, c₁, c₂, and_self, if_true]
  refine congrArg _ (funext fun mu => congrArg _ (funext fun ssid => ?_))
  by_cases c : a.entries.findIdx (·.ssid = ssid) < a.entries.length
  · erw [if_pos c, if_pos c]; rfl
  · erw [if_neg c, if_neg c]; rfl
theorem asked_reveal (n ctx msg cms sum) : Asked g (.reveal n ctx msg cms sum) := fun b s K E cs F F' l t z le => by
  have idle : avg (PMF.pure ((none, s), K)) (fun y => F (y.1.1, b, y.1.2, y.2)) ≤
      avg (PMF.pure ((none, above (b, s, K) E), below b cs)) fun y => F' (y.1.1, y.1.2, y.2) := sure_le (le _ _ _ _ _ fun _ => t)
  rcases hs : s.states[n]? with _ | ⟨i, gid, a | _ | _ | _⟩
  case none => simp only [step, Outer.answer, hs, above_none hs]; exact idle
  case some.committed =>
    by_cases c₁ : Room s.bound i
    swap
    · simp only [Outer.answer, above_state hs, view, step, hs, c₁, if_false]; erw [if_neg c₁]; exact idle
    by_cases c₂ : ctx.length < 256 ∧ cms i = a.cm
    swap
    · simp only [Outer.answer, above_state hs, view, step, hs, c₁, c₂, if_true, if_false]; erw [if_pos c₁]
      exact sure_le ((le _ _ _ _ _ fun _ => t.drop (.refl g K) n i gid).trans_eq (by rw [above_drop (.refl g K)]))
    rw [reveal_law g _ b hs c₁ c₂, reveal_split (above_state hs) c₁ c₂]
    set e := sessionAt g b gid ctx msg cms sum
    set K₁ := bindLog g b gid ctx msg cms sum K
    have gr : Grown g K K₁ := grown_bindLog b ..
    by_cases A : K₁.Apart
    swap
    · rw [avg_zero _ fun y hy => z _ _ _ fun v => A ?_]; exact bot_le
      obtain ⟨sd, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact v.2.1
    have R₀ : Records g b (gidOf g s) s K := l.1.records
    have R := R₀.later gr.later
    obtain ⟨hi, rfl, -⟩ := R₀.state _ _ _ _ hs
    obtain ⟨kw, ks, ko, kt⟩ := gr.fields
    have t₁ : Tie g (b, s, K₁) E cs := t.more rfl rfl ko ks (kt ▸ fun _ => id) fun _ _ _ _ _ _ _ _ => id
    obtain ⟨E₁, cs₁, x, c, ru, hx, hc, xd, len, once, sub, cnt, old, from'⟩ :=
      run_place R₀ t (g.f (muIn g.f b.k.pk (format ctx msg))) e.ssid (mu := muAt g b (format ctx msg)) rfl
    have lg : (Low.s (.session (gidOf g s) e.mu e.cms e.sum), e.ssid) ∈ K₁.log := List.mem_cons_self ..
    have rd : Ready g b (gidOf g s) K₁ i e x c := by
      rcases from' with ⟨hx', hc'⟩ | ⟨new, rfl⟩
      · exact ready_old R A hs lg c₂.2 (t₁.both _ _ _ hx' hc') xd
      · exact ⟨xd, ofFn_head (g.f (muIn g.f b.k.pk (format ctx msg))), fun j a' e' o q => (new (t₁.cover j _ ⟨a', e', o, q⟩)).elim, fun _ h => by simp at h, rfl, by simp,
          fun _ => ⟨rfl, rfl⟩, untested R A hs lg c₂.2⟩
    have room : Held.Room G.qs cs₁ i := (cnt i).trans_lt ((t.room i).trans_lt c₁)
    rw [run_bind]; erw [run_digest]; rw [PMF.pure_bind, run_bind]; erw [run_side]; rw [PMF.pure_bind, run_bind]
    dsimp only
    rw [show sideAt g (.point (.session (gidOf g s) (muAt g b (format ctx msg)) cms sum)) = e.ssid from rfl,
      show (above (b, s, K) E).entries = E from rfl, ru, PMF.pure_bind, bindRest, run_bind]
    have gx : (above (b, s, K) E₁).entries.getD (E.findIdx (·.ssid = e.ssid)) ⟨e.ssid, 0, 0⟩ = x := by
      rw [List.getD_eq_getElem?_getD]; exact congrArg (Option.getD · (⟨e.ssid, 0, 0⟩ : Entry G.r)) hx
    erw [gx, run_sure (v := othersAt g (gidOf g s) i e x) fun j => by unfold othersAt; split_ifs; exacts [rfl, run_side _, rfl]]
    rw [PMF.pure_bind, run_bind]
    erw [run_bound _ hc l.2.2 hi rd.new room rd.spoilt]
    rw [PMF.bind_map]
    simp only [PMF.map]
    rw [PMF.bind_comm]
    simp only [avg_bind', comp_def, Option.elim, run_bind, run_sample, PMF.bind_map, run_pure, avg_pure]
    refine avg_le_avg fun y _ => avg_le_avg fun sd _ => (le _ _ _ _ _ fun _ => tie_bound (a := { a with sd := sd, y := y }) R rfl hi len once
      (fun j d o => sub _ (t₁.cover j d o)) t₁.sent (fun j => (cnt j).trans_le (t.room j)) hx hc rd fun m' x' c' ne u v =>
        t₁.both m' x' c' (old _ _ _ ne u v).1 (old _ _ _ ne u v).2).trans_eq ?_
    simp only [above, view_set hx (e' := { x with pads := update x.pads i (a.sw - cellsOf b.k.a.2 y) }) rfl, Front.bind, Front.put,
      List.map_set, Kept.write, kw]
    rfl
  all_goals simp only [step, Outer.answer, hs, above_state hs, view]; exact idle
end AllLive.Proof.Boxed
