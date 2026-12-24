import ExactSeeds.SlotBatch.Proof.Joined.BesideRunFirst
import ExactSeeds.SlotBatch.Proof.Joined.SignsRun
/-! # If all attempts give output, the run beside corrupt parties gives what the values fix -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Aside
open Classical Finset Function Common Setup TheRun
open SlotRuns (Engine Wire)
open SlotRuns.Engine (sameMasks wires)
open SlotRuns.Proof.Trial (Ran)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap k na ng k' : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {g rid : (J a.2).E.Dg}
  {u : Left J h a} {v : Right J h a} {book : G.H → (J a.2).Book} {as gs : List Name} {pl : G.Plan}

/-- The known masks and blinds of the last digest are those under the name of the batch. -/
theorem masks_named (R : Rel H C s u v) (P : Prepared C x u.1) {j B o} (hB : (u.1.party j).books = [B]) (ho : o ∈ B.out) (i) :
    v.2.1.1.streams.mask ((J a.2).digest o.digest, i) = x.streams.mask ((J a.2).digest B.rid, i) ∧
      v.2.1.1.streams.blind ((J a.2).digest o.digest, i) = x.streams.blind ((J a.2).digest B.rid, i) := by
  obtain ⟨y, hy, hr⟩ := (R.tidy.went _).2 _ (went_of_out R.tidy (R.party j) (n := 0) (B := B) (by rw [hB]; rfl) ho)
  have off := R.desks.offers o.digest
  rw [show u.2.2.1.desk.offers o.digest = some y from hy] at off
  obtain ⟨t, ht, _, -, -, same⟩ := off
  obtain rfl : x.streams = t := by simpa [R.known, P.known] using ht
  exact hr ▸ same i

/-- On each sharing that the run needs, a corrupt online party has the point that the reduction names. -/
theorem points_named (PT : PointsTrue) (S : Set J C a k') (F : Asks k na x as gs pl) (R : Rel H C s u v) (P : Prepared C x u.1)
    (good : AllGive na u.1) (Z : Single C x g v.1 v.2.1) (p : Ended C x g rid u.1)
    (even : ∀ c w t, Wire.batch c w = some 0 → ∃ z y, ∀ j ∈ (J a.2).preparers x.y,
      held C book u.1 j c w t = (G.pts c).fill ((G.slots c).a t) G.plus.1 z y j) {l} (hl : l ∈ x.O) (lc : l ∈ C) {z c y n}
    (need : (v.2.1.1.first (asking x as gs) pl z).Needs c y n) : Setup.points [book l] (x.key l) c y n = v.2.1.1.named l c y n := by
  have many := honest_online S.runs F.toLays
  obtain ⟨j₀, hj₀⟩ := card_pos.1 ((Nat.zero_le _).trans_lt many)
  obtain ⟨B, hB, -⟩ := p j₀ (prepares F.toLays hj₀)
  obtain ⟨name, -, one⟩ := P.one
  have mem (j) (hj : j ∈ x.O \ C) : ((u.1.party j).mem.first (asking x as gs) pl z).Needs c y n := by
    obtain ⟨B', hB', -⟩ := p j (prepares F.toLays hj)
    refine needs_first (m := v.2.1.1) ?_ need
    rw [Z.reqs R, show (u.1.party j).mem.reqs = (u.1.party j).books.map (·.req) from rfl, hB', List.map_singleton,
      ((one j).2 B' (by simp [hB'])).2]
  cases e : Wire.batch c y with
  | none => rw [R.key l c y e, P.known]; simp only [Setup.points, e]; rfl
  | some b =>
    have sure (j) (hj : j ∈ x.O \ C) : Sure (u.1.party j).books c y := by
      obtain ⟨B', hB', -, o', ho', -⟩ := p j (prepares F.toLays hj)
      exact sure_of_needs (sure_asked F R P good hB' ho').1 (sure_asked F R P good hB' ho').2 (mem j hj)
    obtain ⟨B', -, hB', -⟩ := passed_of_sure (sure j₀ hj₀) e
    obtain rfl : b = 0 := by have := (List.getElem?_eq_some_iff.1 hB').1; simpa [hB] using this
    obtain ⟨z', pts, all⟩ := even c y n e
    have slot := (G.slots c).slot n
    have own : Setup.points [book l] (x.key l) c y n = held C book u.1 l c y n := by simp only [held, if_pos lc, Setup.points, e]
    rw [own, all l (F.sets.2.1 hl), ← SeedEngine.Points.fill_mem slot (G.up c (Wire.value a.2 s v.2.1.2.values c y))
      (v.2.1.1.named · c y n) (S.runs.corrupt lc)]
    refine fill_agree slot (P := x.O \ C) (G.plus.2.trans_lt many) (fun j hj => ?_) l
    have := (PT Γ G J h H (fun _ => a.2) C 0 a s (Classical.arbitrary _) k' S u v R j).1 c y n (sure j hj)
      (admitted F R P p good hj c y n (needs_first (m := (u.1.party j).mem) (d' := Classical.arbitrary _) rfl (mem j hj)))
    rw [onWire_same c y fun b hb => by cases e.symm.trans hb; exact (Z.short j).2] at this
    refine (all j (F.sets.2.1 (mem_sdiff.1 hj).1)).symm.trans (Eq.trans ?_ this)
    simp only [held, if_neg (mem_sdiff.1 hj).2, State.points, Setup.points, e]
theorem speaks (PT : PointsTrue) (S : Set J C a k') (F : Asks k na x as gs pl) (R : Rel H C s u v) (P : Prepared C x u.1)
    (good : AllGive na u.1) (Z : Single C x g v.1 v.2.1) (p : Ended C x g rid u.1)
    (mine : ∀ j, (book j).rid = rid ∧ ∃ o ∈ (book j).out, o.digest = g)
    (even : ∀ c w t, Wire.batch c w = some 0 → ∃ z y, ∀ j ∈ (J a.2).preparers x.y,
      held C book u.1 j c w t = (G.pts c).fill ((G.slots c).a t) G.plus.1 z y j) :
    Speaks H C (streamsOf g v.2.1.1) v.2.1.1.named x book (a, image a.2 s) fun w => ∃ z,
      Keeping (X := ⟨H, Γ, G, rule J h, C, 0, k', a, s, S.runs⟩) (v.2.1.1.first (asking x as gs) pl z) w := by
  refine ⟨fun _ e y ⟨z, K⟩ => ⟨z, K.next e y⟩, fun w ⟨z, K⟩ l hl lc => ?_⟩
  obtain ⟨j₀, hj₀⟩ := card_pos.1 ((Nat.zero_le _).trans_lt (honest_online S.runs F.toLays))
  obtain ⟨B, hB, rB, o, ho, dg⟩ := p j₀ (prepares F.toLays hj₀)
  obtain ⟨pad, verdict, -, cover⟩ := R.desks.known.2.2 x.streams (by simp [R.known, P.known])
  have req : w.req = asking x as gs := K.req.symm
  rw [req] at hl
  obtain ⟨rl, ol, hol, dl⟩ := mine l
  have find : byDigest [book l] ((J a.2).digest g) = some 0 := by simp [byDigest, Option.mem_def.1 hol, dl, List.findIdx?_cons]
  have labels (b : ℕ) (lb : b < w.req.attempts.length) :
      (labelled [book l] x.streams).mask (w.seen b).tag = (sameMasks (streamsOf g v.2.1.1)).mask (w.seen b).tag ∧
      (labelled [book l] x.streams).blind (w.seen b).tag = (sameMasks (streamsOf g v.2.1.1)).blind (w.seen b).tag := by
    have lb' : b < as.length := by rwa [req] at lb
    obtain ⟨i, -, -, -, e⟩ := F.names.2.2.2 _ (List.getElem_mem lb')
    have tag : (w.seen b).tag = ((J a.2).digest g, (i : ZMod (2 ^ 16))) := by
      refine (K.names b).2.2.2.2.symm.trans (Eq.trans ?_ (Z.tag i))
      simp [Engine.Mem.first, lb', e]
    have := masks_named R P hB ho (i : ZMod (2 ^ 16))
    rw [dg, rB, ← rl] at this
    simp only [tag, labelled, find, Option.bind_some, List.getElem?_cons_zero, Option.elim_some, sameMasks, streamsOf, this, and_self]
  have gates : w.req.gates ≠ [] := by rw [req]; exact F.gates.1
  exact K.message (w := Setup.points [book l] (x.key l)) (w' := v.2.1.1.named l) (t := labelled [book l] x.streams)
    (t' := sameMasks (streamsOf g v.2.1.1)) gates (fun c y n => points_named PT S F R P good Z p even hl lc) labels pad.symm verdict.symm
    cover.symm l

theorem runGood_of (h₁ : Steps) (h₂ : Stays) (RT : ResponseTrue) (PT : PointsTrue) : RunGood := by
  intro Γ G J h H E C cap a s hid k' S x lead k na ng book u v F R P tape ⟨rid, g, mine, p, even⟩ good D
  obtain ⟨c, ⟨m, st⟩, T, ⟨⟩⟩ := v
  have Z := single S.runs F.toLays R P p D
  have A := asks_part F
  have lst : last lead book = (J a.2).digest g := by
    obtain ⟨-, o, ho, rfl⟩ := mine lead
    rw [last, Option.mem_def.1 ho]; rfl
  rw [lst]
  let Y := trial J h H E cap a s hid (streamsOf g m) m.named S.runs
  let Post (o : Option Sig) (z : Y.St) : Prop := (∃ view, Ran (Y := Y) (x.part na ng) 0 st (o, view) z) ∧ Kept (Y := Y) (x.part na ng) st.values z
  have couple := coupled_until (fun c u v r b => (h₁ Γ G J h H E C cap a s hid k' S c u v trivial r b).mono
    (fun _ _ e => e.imp id fun e => ⟨e.1.symm, e.2⟩) le_rfl le_rfl) (h₂ Γ G J h H E C cap a s hid k' S)
    (x.runPartBeside H C (a, image a.2 s) na ng book ((J a.2).digest g)) R
  refine (couple _ (fun r => ind (¬ (r.2.1 = c ∧ Post r.1 r.2.2.1.2))) (fun _ => ind_le_one _) fun r r' rel =>
    ind_mono fun no yes => ?_).trans ?_
  · obtain ⟨e, R'⟩ := rel.resolve_left no.1
    obtain ⟨ec, ⟨view, ran⟩, kept⟩ := yes
    exact no.2 (e ▸ result_eq RT S F R' (card_pos.1 ((Nat.zero_le _).trans_lt (honest_online S.runs F.toLays)))
      (ec ▸ Z.short) D.rest.2 ran kept)
  rw [one_mul, add_zero]
  refine (mean_lawWith_serve (below J h H E C cap a s hid) (clerk (.plain H E)) _ c ((m, st), T, ())
    fun r => ind (¬ (r.1.2 = c ∧ Post r.1.1 r.2.1.2))).symm.le.trans ?_
  rw [serve_beside (hid := hid) (cap := cap) S.runs _ (speaks PT S A R P good Z p mine even) Z.tag
    (fun i => by rw [Z.reqs R]; rfl) (fun z => ⟨z, keeping_first (X := ⟨H, Γ, G, rule J h, C, 0, k', a, s, S.runs⟩) ..⟩)
    (R.desks.known.2.2 x.streams (R.known.trans (by rw [P.known]; rfl))).2.2.1.symm
    fun j hj => ⟨Z.own A hj, (Z.short j).2, (admits_local (R.party j) ..).2 (admitted A R P p good hj)⟩, mean_lawWith_map,
    mean_below (known := streamsOf g m) (points := m.named) S.runs]
  simp only [true_and]
  have := likely_kept (Y := Y) (T := T) (l := x.plan) (r := x.part na ng) (Z.ready S.runs A R P p good D) (Z.within S.runs A R D)
    (Z.agree S.runs R)
    (fun j _ => by rw [(no_runs R P j).2]; rfl) (fun j => (no_runs R P j).1) (fun _ _ _ _ => by rw [show T = _ from R.tape.trans tape])
    (K := fun o => if ∃ j ∈ x.O \ C, Answer.of (J a.2) (o j) = .refused then pure none else Prod.fst <$> rest Y (x.part na ng) 0 m x.plan o)
    fun o fine => if_neg fun ⟨j, hj, e⟩ => by
      obtain ⟨z, e'⟩ | ⟨z, e'⟩ := fine j hj <;> rw [e'] at e <;> cases e
  rwa [show (x.part na ng).attempts.length = na by simp [Session.part]] at this
end ExactSeeds.SlotBatch.Joined.Proof.Aside
