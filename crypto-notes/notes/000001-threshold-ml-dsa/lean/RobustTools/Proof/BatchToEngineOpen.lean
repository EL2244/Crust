import RobustTools.Proof.BatchToEngineSend
/-! The spoil, entries, openings and the taking of outputs. -/
noncomputable section
namespace RobustTools.Proof.Batch.Engine
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching} {α β : Type}
variable {w : E.tallies.Table} {x : E.Held} {sim : E.Sim} {s : G.Real} {a : Aux G} {T T₀ : Tape G} {U : Tb₁ E} {i : G.H} {n : ℕ} {L : G.Live}

/-- The parties have not moved, and the relation holds. -/
def Still (w : E.tallies.Table) (x : E.Held) (sim sim' : E.Sim) (s : G.Real) (T : Tape G) (U : Tb₁ E) (t : RS G × Tb₁ E) : Prop :=
  ∃ a', t = (((s, T), a'), U) ∧ Core w x sim' s a' ∧ Grows' sim.runs sim'.runs ∧ sim'.base = sim.base

theorem mem_spoils (ok : Fine E X M) (c : Core w x sim s a) (fr : sim.base.runs = mirrors s) (sane : Sane X M (s, T₀)) (y : G.Request) (rid : G.Dg) :
    ∀ r ∈ (lawWith (below X M) (spoilsH X M up₁ (truly peek₁) y rid (trackOf s y.prog rid) sim) (((s, T), a), U)).support,
      r.1.2 ∨ (Still w x sim r.1.1 s T U r.2 ∧ r.1.1.world rid ≠ none) := by
  intro r hr
  unfold spoilsH at hr
  split_ifs at hr with wd
  · obtain rfl := mem_lawWith_pure.1 hr
    exact .inr ⟨⟨a, rfl, c, fun _ => id, rfl⟩, wd⟩
  rw [up_seq, plusReal, PMF.pure_bind] at hr
  split_ifs at hr with all
  swap
  · obtain rfl := mem_lawWith_pure.1 hr
    exact .inl trivial
  simp only [truly, bind_map_left, peek_seq] at hr
  obtain rfl := mem_lawWith_pure.1 hr
  replace wd := not_not.1 wd
  refine .inr ⟨⟨_, rfl, { c with own := fun j k L q => ?_, base := fun j k L q q' => ?_, spoiled := fun m q => ?_ },
    fun u ⟨j, k, L, q, q'⟩ => ⟨j, k, L, by simp [q], q'⟩, rfl⟩, by simp⟩
  · cases e : sim.runs j k with
    | some L₁ =>
      obtain rfl : L₁ = L := by simpa [e] using q
      obtain ⟨b₁, b₂, z, b₃, b₄⟩ := c.own j k L₁ e
      have ne : L₁.view.rid ≠ rid := fun h => by rw [h, wd] at b₃; cases b₃
      exact ⟨b₁, b₂, z, by simp only [update_of_ne ne, b₃], b₄⟩
    | none =>
      simp only [e, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.bind_eq_some_iff] at q
      obtain ⟨cp, hc, q⟩ := q
      obtain ⟨L₀, lv, rfl⟩ := copied_mirror.1 (show cp ∈ copied (mirror (s.runs j k)) by rw [fr] at hc; exact hc)
      split_ifs at q with b
      obtain rfl : L₀.view.rid = rid := b
      rw [sane.runOn ok.profile lv, Option.map_some, Option.map_some, sane.rebuilt ok.ok ok.profile all.2 lv rfl (c.las j k L₀ lv)] at q
      obtain rfl := Option.some.inj q
      exact ⟨c.base j k L₀ e lv, ⟨L₀, lv, rfl⟩, (_, _, _), by simp only [update_self]; rfl,
        by rw [((sane.behind ok.ok ok.profile all.2).2 j k L₀ lv rfl).1]⟩
  · refine c.base j k L ?_ q'
    cases e : sim.runs j k
    · rfl
    · simp [e] at q
  · by_cases b : m = rid
    · simp [b]
    · simpa [update_of_ne b] using c.spoiled m (q.resolve_right b)

theorem track_law (P : G.Program) (rid : G.Dg) (f : Option G.Track → Prog (Ask₁ E) (Ans₁ E) β) :
    lawWith (below X M) (up₁ (.track P rid) >>= f) (((s, T), a), U) =
      lawWith (below X M) (f (if AllIn (mirrors s) P rid then some (trackOf s P rid) else none)) (((s, T), a), U) := by
  rw [up_seq, plusReal, PMF.pure_bind]; rfl

theorem mem_closes (ok : Fine E X M) (c : Core w x sim s a) (fr : sim.base.runs = mirrors s) (sane : Sane X M (s, T₀)) (u : Course G) :
    ∀ r ∈ (lawWith (below X M) (closesH X M up₁ (truly peek₁) i u sim) (((s, T), a), U)).support, r.1.2.2 ∨ Still w x sim r.1.2.1 s T U r.2 := by
  intro r hr
  unfold closesH at hr
  dsimp only at hr
  split_ifs at hr
  · obtain rfl := mem_lawWith_pure.1 hr
    exact .inr ⟨a, rfl, c, fun _ => id, rfl⟩
  rw [track_law] at hr
  split_ifs at hr
  swap
  · obtain rfl := mem_lawWith_pure.1 hr
    exact .inl trivial
  dsimp only at hr
  rw [up_seq, plusReal, PMF.pure_bind] at hr
  dsimp only at hr
  generalize (¬ a.spoiled u.view.rid ∧ _) = q at hr
  have c' : Core w x { sim with verdict := update sim.verdict u.view.rid (some (u.view, q)) } s
      { a with good := fun v' => a.good v' ∨ (q ∧ v' = u.view) } := { c with
    good := fun rid v e => by
      by_cases b : rid = u.view.rid
      · subst b
        simp only [update_self, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨e₁, e₂⟩ := e
        exact .inr ⟨e₂ ▸ trivial, e₁.symm⟩
      · exact .inl (c.good rid v (by simpa only [update_of_ne b] using e)) }
  split_ifs at hr
  · obtain rfl := mem_lawWith_pure.1 hr
    exact .inr ⟨_, rfl, c', fun _ => id, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    exact (mem_spoils ok c' fr sane _ _ z hz).imp .inr (·.1)

theorem mem_opens (ok : Fine E X M) (c : Core w x sim s a) (fr : sim.base.runs = mirrors s) (sane : Sane X M (s, T₀)) (u : Course G) :
    ∀ r ∈ (lawWith (below X M) (opensH X M up₁ (truly peek₁) u sim) (((s, T), a), U)).support,
      r.1.2 ∨ (Still w x sim r.1.1 s T U r.2 ∧ r.1.1.world u.view.rid ≠ none) := by
  intro r hr
  rw [opensH, track_law] at hr
  split_ifs at hr
  · exact mem_spoils ok c fr sane _ _ r hr
  · obtain rfl := mem_lawWith_pure.1 hr
    exact (Classical.em _).imp_right fun q => ⟨⟨a, rfl, c, fun _ => id, rfl⟩, q⟩

/-- With a run, the known streams are named. -/
theorem Core.named (c : Core w x sim s a) (sane : Sane X M (s, T₀)) (lv : living (s.runs i n) = some L) :
    ∃ k, x.marks = x.hid.2.mix k ∧ sim.bare = Marks.mix 0 k := by
  have := (sane.run lv).choose_spec.2.2.2.2.2
  rw [show s.known = _ from c.known] at this
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ this : x.known.isSome)
  exact ⟨k.2, by simp [Held.marks, hk], by simp [Extra.Sim.bare, c.marks, hk]⟩

theorem own_eq (c : Core w x sim s a) {k : E.Marks} (k₂ : sim.bare = Marks.mix 0 k) (e : (sim.runs i n <|> living (s.runs i n)) = some L)
    (check : Bool) (u : Course G) : entryOf X check u.req.prog u.view (L.world (x.table u.req.prog)) (x.hid.2.mix k) i =
      Tallying.real w (.enter (tag check u.view) i (frame X check u.req.prog u.view) (ownOf X sim s i n check u)) := by
  rw [entry_split c.fit, ownOf, e, k₂, c.table]; rfl

theorem act_entry (ok : Fine E X M) (m check u x' t t') (r : Rel X M w x t x' t') : Act (hostL E) (below X M) (Rel X M w) bad₁ Dead x'
    ((parties X hashL).entry m i n check u x) ((first X M w).entry m i n check u x') t t' := by
  obtain ⟨⟨⟨s, T⟩, a⟩, U⟩ := t'
  obtain ⟨⟨c, rfl⟩, fr, T₀, sane⟩ := r
  replace c : Core w x x'.1.sim s a := c
  refine Upto.still fun r hr => ?_
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  rw [show y.2 = (y.2.1, y.2.2) from rfl, peek_seq, lawWith_sample_seq, PMF.pure_bind] at hr
  obtain rfl := mem_lawWith_pure.1 hr
  simp only [hyb] at hy
  rw [done_law] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  obtain ⟨z, hz', rfl⟩ := mem_lawWith_map.1 hz
  have st : z.1.2.2 ∨ Still w x x'.1.sim z.1.2.1 s T U z.2 := by
    split_ifs at hz'
    · exact mem_closes ok c fr sane u z hz'
    · rw [mem_lawWith_pure.1 hz']; exact .inr ⟨a, rfl, c, fun _ => id, rfl⟩
  rcases st with b | ⟨a', e, c', gr, -⟩
  · exact .inl (.inr (.inr (.inl b)))
  by_cases bh : Behind x'.1.sim i n u
  swap
  · exact .inl (.inr (.inr (.inr (.inr (.inl bh)))))
  by_cases sn : Sane X M z.2.1.1
  swap
  · exact .inl (.inl (.inr sn))
  obtain ⟨⟨cp, hc, -⟩, -⟩ := bh
  obtain ⟨L₀, lv, -⟩ := copied_mirror.1 (show cp ∈ copied (mirror (s.runs i n)) by rw [fr] at hc; exact hc)
  obtain ⟨k, k₁, k₂⟩ := c'.named sane lv
  obtain ⟨L, e₁, e₂⟩ : ∃ L, x.runs i n = some L ∧ (z.1.2.1.runs i n <|> living (s.runs i n)) = some L := by
    cases q : z.1.2.1.runs i n with
    | none => exact ⟨L₀, c'.base i n L₀ q lv, by simpa using lv⟩
    | some L => exact ⟨L, (c'.own i n L q).1, by simp⟩
  clear hr hy hz hz'
  obtain ⟨⟨g, sim', od⟩, t'⟩ := z
  obtain rfl : t' = _ := e
  have c'' : Core w x { sim' with base := { sim'.base with runs := mirrors s } } s a' := { c' with }
  refine .inr ⟨Prod.ext ?_ rfl, ⟨⟨c'', rfl⟩, rfl, _, sn⟩, gr⟩
  refine Eq.trans ?_ (own_eq c'' k₂ e₂ check u)
  simp only [parties, e₁, Option.map_some, Option.getD_some, k₁]

theorem upto_shows (ok : Fine E X M) (m u x' t t') (r : Rel X M w x t x' t') : Upto (fun r => bad₁ r.1.2) (fun r r' => r.1.1 = r'.1.1 ∧
    Rel X M w r.1.2 r.2 r'.1.2 r'.2 ∧ (∀ u, Dead u x' → Dead u r'.1.2) ∧ Dead { u with phase := .dead } r'.1.2)
    (lawWith (hostL E) ((parties X hashL).shows m i n u x) t) (lawWith (below X M) ((first X M w).shows m i n u x') t') := by
  obtain ⟨⟨⟨s, T⟩, a⟩, U⟩ := t'
  obtain ⟨⟨c, rfl⟩, fr, T₀, sane⟩ := r
  replace c : Core w x x'.1.sim s a := c
  refine Upto.still fun r hr => ?_
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_sample_seq, PMF.pure_bind, lawWith_map, done_law, lawWith_pure, PMF.pure_map, PMF.pure_map] at hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  rcases mem_opens ok c fr sane u z hz with b | ⟨⟨a', e, c', gr, -⟩, wd⟩
  · exact .inl (.inr (.inr (.inl b)))
  by_cases bh : Behind z.1.1 i n u
  swap
  · exact .inl (.inr (.inr (.inr (.inl bh))))
  by_cases sn : Sane X M z.2.1.1
  swap
  · exact .inl (.inl (.inr sn))
  obtain ⟨L, q, q₁, q₂⟩ := bh.2 wd
  replace q : z.1.1.runs i n = some L := q
  obtain ⟨b₁, ⟨L₀, lv, -⟩, -⟩ := c'.own i n L q
  obtain ⟨k, k₁, k₂⟩ := c'.named sane lv
  refine .inr ⟨?_, ⟨⟨by rw [e]; exact { c' with }, by rw [e]⟩, rfl, _, sn⟩, gr, i, n, L, q, q₁, congrArg _ q₂⟩
  have tb := c'.own_table q
  rw [q₁, q₂] at tb
  simp only [shownH, b₁, q, Option.map_some, tb, k₁, k₂, Tallying.real, c.fit.2, pick_mix]

theorem act_finish (ok : Fine E X M) (x' t t') (r : Rel X M w x t x' t') : Act (hostL E) (below X M) (Rel X M w) bad₁ Dead x'
    (((), ·) <$> (parties X hashL).finish i n x) (((), ·) <$> (first X M w).finish i n x') t t' := by
  obtain ⟨⟨⟨s, T⟩, a⟩, U⟩ := t'
  obtain ⟨⟨c, rfl⟩, fr, T₀, sane⟩ := r
  replace c : Core w x x'.1.sim s a := c
  simp only [first, sourced, hyb, Functor.map_map]
  refine upto_done (D := Grows' x'.1.sim.runs) ?_
  cases q : x'.1.sim.base.runs i n with
  | live cp =>
    obtain ⟨L, q', rfl⟩ := mirror_live ((congrFun₂ fr i n).symm.trans q)
    replace q' : s.runs i n = .live L := q'
    dsimp only
    split_ifs with wd
    swap
    · exact odd_now
    by_cases len : L.view.len = L.req.prog.last
    swap
    · exact Upto.all fun r hr => by obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr; exact len
    have lv : living (s.runs i n) = some L := by rw [q']; rfl
    have e : x'.1.sim.runs i n = none := by
      cases e : x'.1.sim.runs i n with
      | none => rfl
      | some L' =>
        obtain ⟨-, ⟨L₀, b, b'⟩, z, b'', -⟩ := c.own i n L' e
        obtain rfl := Option.some.inj (lv.symm.trans b)
        rw [← b', show x'.1.sim.world L.view.rid = none from wd.1] at b''
        cases b''
    obtain ⟨nm, pr, -⟩ := sane.run lv
    have tg (p : G.Place) : L.req.prog.target p = none := by
      unfold Program.target
      split
      · exact absurd ⟨_, _, _, ‹_›⟩ ((ok.robust nm _ pr).2.2.1 p)
      · rfl
    have go : ¬ a.spoiled L.view.rid ∧ a.good L.view := ⟨fun b => c.spoiled _ b wd.1, c.good _ _ wd.2⟩
    rw [lawWith_map, lawWith_map, up_law]
    simp only [plusReal, q', if_pos go]
    rw [real_eq (c := .verdict ..) (fun _ h => nomatch h) (fun _ h => nomatch h)]
    simp only [engine, q']
    rw [if_pos ⟨len, fun p b => absurd ((tg p).symm.trans b) nofun, fun c _ => by simp⟩]
    simp only [parties, c.base i n L e lv, Option.elim_some, onTape_pure, lawWith_pure, PMF.pure_map, c.table, c.memory]
    refine Upto.one (.inr ⟨rfl, ⟨{ c with
      memory := rfl, out := fun j k => ?_, own := fun j k L₁ b => ?_, base := fun j k L₁ b b' => ?_, las := fun j k L₁ b => ?_ }, rfl⟩, fun _ => id⟩)
    · simp only [put_eq]
      split_ifs
      exacts [rfl, c.out j k]
    · have ne : ¬ (j = i ∧ k = n) := fun h => by rw [h.1, h.2] at b; exact absurd (e.symm.trans b) nofun
      simp only [put_eq, if_neg ne]
      exact c.own j k L₁ b
    · simp only [put_eq] at b'
      split_ifs at b'
      exacts [(nomatch b'), c.base j k L₁ b b']
    · simp only [put_eq] at b
      split_ifs at b
      exacts [(nomatch b), c.las j k L₁ b]
  | _ => exact odd_now

end RobustTools.Proof.Batch.Engine
