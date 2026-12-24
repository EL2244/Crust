import ExactSeeds.Joined.Proof.BesideRunFirst
import ExactSeeds.Joined.Proof.SignsRun
/-! # If its attempts give output, the run beside corrupt parties gives what the values fix -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Aside
open Classical Finset Function Common Setup TheRun
open Shares (Engine Wire)
open Shares.Engine (sameMasks wires)
open Shares.Proof.Trial (Ran)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap k na ng k' : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {g rid : (J a.2).E.Dg}
  {u : Left J h a} {v : Right J h a} {book : G.H → (J a.2).Book}

/-- All passes on one name read the same parts as giving output. -/
theorem gives_same (R : Rel H C s u v) {i j B B' o o'} (hB : (u.1.party i).books = [B]) (hB' : (u.1.party j).books = [B'])
    (e : B'.rid = B.rid) (ho : o ∈ B.out) (ho' : o' ∈ B'.out) : (J a.2).gives B'.x o'.shown = (J a.2).gives B.x o.shown := by
  have each {i B o} (hB : (u.1.party i).books = [B]) (ho : o ∈ B.out) :
      (u.2.2.1.desk.state.2 B.rid).map (·.2) = some ((J a.2).gives B.x o.shown) := by
    obtain ⟨-, ⟨Z, hZ, ex, -⟩, -, -, passed, -⟩ := (R.party i).record 0 B (by rw [hB]; rfl)
    obtain ⟨Z', held, y, hZ', hv, -⟩ := passed o ho
    obtain rfl : Z = Z' := Option.some.inj (hZ.symm.trans hZ')
    rw [hv, gives, ← ex, (R.tidy.named _ _ hZ).2.1]; rfl
  exact Option.some.inj ((each hB' ho').symm.trans (e ▸ each hB ho))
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

variable (x g) in
/-- A memory that names the batch by its last digest. -/
def memOf : G.Mem noRule := { Engine.Mem.start G noRule with reqs := [batchOf x], digest := fun _ => some ((J a.2).digest g) }
/-- What the coordinator reads for a corrupt party in a run on the batch is what the ideal game has named. -/
theorem shared (PT : PointsTrue) (S : Set J C a k') (F : x.Lays ∅ k) (R : Rel H C s u v) (P : Prepared C x u.1)
    (good : AllGive na u.1) (le : na ≤ k) (p : Ended C x g rid u.1) (Z : Single C x g v.1 v.2.1)
    (mine : ∀ j, (book j).rid = rid ∧ ∃ o ∈ (book j).out, o.digest = g)
    (even : ∀ c w, Wire.batch c w = some 0 → ∃ z y, ∀ j ∈ (J a.2).preparers x.y, held C book u.1 j c w = (G.pts c).fill 0 G.plus.1 z y j)
    {l} (hl : l ∈ x.O) (lc : l ∈ C) : ∃ B : (J a.2).Book, (∀ i < x.y.r.gates, HasGate [B] (0, i)) ∧ ∀ r : RunReq Γ.N,
      (∀ y ∈ r.attempts, y.1 = 0 ∧ y.2 < na) → (∀ y ∈ r.gates, y.1 = 0 ∧ y.2 < x.y.r.gates) → Shared id (memOf x g) [B] r
        (points [book l] (x.key l)) (v.2.1.1.named l) (labelled [book l] x.streams) (sameMasks (streamsOf g v.2.1.1)) := by
  have many := honest_online S.runs F
  obtain ⟨j₀, hj₀⟩ := card_pos.1 ((Nat.zero_le _).trans_lt many)
  obtain ⟨B, hB, rB, o, ho, dg⟩ := p j₀ (prepares F hj₀)
  obtain ⟨name, -, one⟩ := P.one
  have req : B.req = batchOf x := ((one j₀).2 B (by simp [hB])).2
  obtain ⟨pad, verdict, -⟩ := R.desks.known.2.2 x.streams (by simp [R.known, P.known])
  have gate i (hi : i < x.y.r.gates) : HasGate [B] (0, i) := ⟨B, rfl, by simp [Option.mem_def.1 ho], req ▸ hi⟩
  refine ⟨B, gate, fun r att gts => ⟨by rw [List.map_singleton, req]; rfl, fun ⟨b, i⟩ hy => ?_, fun ⟨b, i⟩ hy => ?_,
    fun c y sure => ?_, fun y hy => ?_, pad.symm, verdict.symm⟩⟩
  · obtain ⟨rfl, hi⟩ := att _ hy
    exact hB ▸ ((R.party j₀).usable.items (0, i)).2.2.2
      ((P.ready j₀ B hB o ho).1 i (hi.trans_le (le.trans_eq F.length.symm)) (good j₀ B (by simp [hB]) o ho i hi))
  · obtain ⟨rfl, hi⟩ := gts _ hy
    exact gate i hi
  · rw [onWire_same (φ := id) c y fun _ _ => rfl]
    cases e : Wire.batch c y with
    | none => rw [R.key l c y e, P.known]; simp only [Setup.points, e]; rfl
    | some b =>
      obtain rfl := sure_zero c y sure b e
      obtain ⟨z, pts, all⟩ := even c y e
      have zero := S.runs.engine.zero c
      have own : Setup.points [book l] (x.key l) c y = held C book u.1 l c y := by simp only [held, if_pos lc, Setup.points, e]
      rw [own, all l (F.sets.2.1 hl), ← SeedEngine.Points.fill_mem zero (G.up c (Wire.value a.2 s v.2.1.2.values c y))
        (v.2.1.1.named · c y) (S.runs.corrupt lc)]
      refine fill_agree zero (P := x.O \ C) (G.plus.2.trans_lt many) (fun j hj => ?_) l
      obtain ⟨B', hB', rB', o', ho', -⟩ := p j (prepares F hj)
      have := (PT Γ G J h H (fun _ => a.2) C 0 a s (Classical.arbitrary _) k' S u v R j).1 c y (hB' ▸ sure_congr ho ho'
        (((one j).2 B' (by simp [hB'])).2.trans req.symm) (gives_same R hB hB' (rB'.trans rB.symm) ho ho') c y sure)
      rw [onWire_same c y fun b hb => by cases e.symm.trans hb; exact (Z.short j).2] at this
      refine (all j (F.sets.2.1 (mem_sdiff.1 hj).1)).symm.trans (Eq.trans ?_ this)
      simp only [held, if_neg (mem_sdiff.1 hj).2, State.points, Setup.points, e]
  · obtain ⟨rl, ol, hol, dl⟩ := mine l
    have find : byDigest [book l] ((J a.2).digest g) = some 0 := by simp [byDigest, Option.mem_def.1 hol, dl, List.findIdx?_cons]
    have := masks_named R P hB ho (y.2 : ZMod (2 ^ 16))
    rw [dg, rB, ← rl] at this
    simp only [labelled, memOf, Engine.Mem.tag, Option.getD_some, find, Option.bind_some, List.getElem?_cons_zero, Option.elim_some,
      sameMasks, streamsOf, this, and_self]
theorem speaks (PT : PointsTrue) (S : Set J C a k') (F : x.Takes ∅ k na ng) (R : Rel H C s u v) (P : Prepared C x u.1)
    (good : AllGive na u.1) (p : Ended C x g rid u.1) (Z : Single C x g v.1 v.2.1)
    (mine : ∀ j, (book j).rid = rid ∧ ∃ o ∈ (book j).out, o.digest = g)
    (even : ∀ c w, Wire.batch c w = some 0 → ∃ z y, ∀ j ∈ (J a.2).preparers x.y, held C book u.1 j c w = (G.pts c).fill 0 G.plus.1 z y j) :
    Speaks C (streamsOf g v.2.1.1) v.2.1.1.named x book (a, image a.2 s) (Keeping (memOf x g) (x.part na ng)) := by
  refine ⟨fun _ _ _ _ K => K.next .., fun w K l hl lc => ?_⟩
  obtain ⟨B, -, sh⟩ := shared PT S F.toLays R P good F.sizes.1.2.1 p Z mine even (l := l) (by rwa [K.req] at hl) lc
  refine (K.sights.message (sh _ (fun y hy => ?_) fun y hy => ?_) l).symm <;> rw [K.req] at hy <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  exacts [⟨rfl, List.mem_range.1 hi⟩, ⟨rfl, (List.mem_range.1 hi).trans_le F.sizes.2.1.2.1⟩]

theorem runGood_of (h₁ : Steps) (h₂ : Stays) (RT : ResponseTrue) (PT : PointsTrue) : RunGood := by
  intro Γ G J h H E C cap a s hid k' S x lead k na ng book u v F R P tape ⟨rid, g, mine, p, even⟩ good D
  obtain ⟨c, ⟨m, st⟩, T, ⟨⟩⟩ := v
  have Z := single S.runs F.toLays R P p D
  have lst : last lead book = (J a.2).digest g := by
    obtain ⟨-, o, ho, rfl⟩ := mine lead
    rw [last, Option.mem_def.1 ho]; rfl
  rw [lst]
  let Y := trial J h H E cap a s hid (streamsOf g m) m.named S.runs
  let Post (o : Option Sig) (z : Y.St) : Prop :=
    (∃ view, Ran (Y := Y) (x.part na ng) 0 st (o, view) z) ∧ Kept (Y := Y) (x.part na ng) st.values z
  have couple := coupled_until (fun c u v r b => (h₁ Γ G J h H E C cap a s hid k' S c u v trivial r b).mono
    (fun _ _ e => e.imp id fun e => ⟨e.1.symm, e.2⟩) le_rfl le_rfl) (h₂ Γ G J h H E C cap a s hid k' S)
    (x.runPartBeside H C (a, image a.2 s) na ng book ((J a.2).digest g)) R
  refine (couple _ (fun r => ind (¬ (r.2.1 = c ∧ Post r.1 r.2.2.1.2))) (fun _ => ind_le_one _) fun r r' rel =>
    ind_mono fun no yes => ?_).trans ?_
  · obtain ⟨e, R'⟩ := rel.resolve_left no.1
    obtain ⟨ec, ⟨view, ran⟩, kept⟩ := yes
    exact no.2 (e ▸ result_eq RT S F R' (ec ▸ Z.short) D.rest.2 ran kept)
  rw [one_mul, add_zero]
  refine (mean_lawWith_serve (below J h H E C cap a s hid) (clerk (.plain H E)) _ c ((m, st), T, ())
    fun r => ind (¬ (r.1.2 = c ∧ Post r.1.1 r.2.1.2))).symm.le.trans ?_
  have start (z) : Keeping (memOf x g) (x.part na ng) (m.first (x.part na ng) z) :=
    keeping_first z (List.mem_map.2 ⟨0, List.mem_range.2 F.sizes.2.1.1, rfl⟩) fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      have l := (List.mem_range.1 hi).trans_le (F.sizes.1.2.1.trans_eq F.length.symm)
      have e : (batchOf x).attempts[i]? = some x.y.r.attempts[i] := List.getElem?_eq_getElem l
      exact ⟨Z.tag i, _, e, by rw [show m.reqs = _ from Z.reqs R]; exact e⟩
  rw [serve_beside (hid := hid) (cap := cap) S.runs _ (speaks PT S F R P good p Z mine even) Z.tag
    (fun i => by rw [Z.reqs R]; rfl) start (R.desks.known.2.2 x.streams (R.known.trans (by rw [P.known]; rfl))).2.2.symm
    fun j hj => ⟨Z.own F hj, (Z.short j).2⟩, mean_lawWith_map, mean_below (known := streamsOf g m) (points := m.named) S.runs]
  simp only [true_and]
  have := likely_kept (Y := Y) (T := T) (Z.ready S.runs F R P p good D) (Z.within S.runs F R D) (Z.agree S.runs R)
    (fun j _ => by rw [(no_runs R P j).2]; rfl) (fun j => (no_runs R P j).1) (fun _ _ _ _ => by rw [show T = _ from R.tape.trans tape])
    (K := fun o => if ∃ j ∈ x.O \ C, Answer.of (J a.2) (o j) = .refused then pure none else Prod.fst <$> rest Y (x.part na ng) 0 m o)
    fun o fine => if_neg fun ⟨j, hj, e⟩ => by
      obtain ⟨z, e'⟩ | ⟨z, e'⟩ := fine j hj <;> rw [e'] at e <;> cases e
  rwa [show (x.part na ng).attempts.length = na by simp [Session.part]] at this
end ExactSeeds.Joined.Proof.Aside
