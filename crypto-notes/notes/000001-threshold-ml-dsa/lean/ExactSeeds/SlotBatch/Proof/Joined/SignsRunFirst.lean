import ExactSeeds.SlotBatch.Proof.Joined.SignsRunClerk
import ExactSeeds.SlotBatch.Proof.Joined.RulesMinds
import ExactSeeds.SlotBatch.Proof.Joined.PointsHeld
/-! # After the batch, the ideal game is ready for the run -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.TheRun
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Proof (Trial)
open SlotRuns.Proof.Trial (Within hot_of_wired)
open ExactSeeds.Proof.Runs (Ready grown here nodup_names wired_laid keptLaid_new)

theorem mapM_back {α β : Type} {f : β → Option α} {t : α → β} : ∀ l : List α, (∀ y ∈ l, f (t y) = some y) → (l.map t).mapM f = some l
  | [], _ => rfl
  | y :: l, h => by
    simp [List.mapM_cons, h y List.mem_cons_self, mapM_back l fun z hz => h z (List.mem_cons_of_mem _ hz)]

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap k na ng k' : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {g : (J a.2).E.Dg}
  {u : Left J h a} {v : Right J h a}

theorem length_eq (F : x.Takes C k na ng) : x.y.r.attempts.length = k := by rw [F.attempts.1]; simp
theorem attempt_lt (F : x.Takes C k na ng) {i : ℕ} (hi : i < na) : i < x.y.r.attempts.length :=
  hi.trans_le (F.sizes.1.2.1.trans_eq (length_eq F).symm)
theorem gate_lt (F : x.Takes C k na ng) {i : ℕ} (hi : i ∈ List.range ng) : i < x.y.r.gates :=
  (List.mem_range.1 hi).trans_le F.sizes.2.1.2.1
theorem mem_request (F : x.Takes C k na ng) {y : Name} (hy : y ∈ (x.part na ng).attempts ++ (x.part na ng).gates) :
    y.1 = 0 ∧ y.2 < 2 ^ 16 := by
  simp only [Session.part, List.mem_append, List.mem_map, List.mem_range] at hy
  have := F.sizes
  obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := hy <;> exact ⟨rfl, by dsimp only; omega⟩
theorem apart (F : x.Takes C k na ng) : Disjoint x.O C := F.honest.mono_left F.sets.2.1
theorem online (f : G.Fits C k') (F : x.Takes C k na ng) : (x.O \ C).Nonempty := by
  rw [sdiff_eq_self_of_disjoint (apart F), ← card_pos, F.sets.2.2.1]
  have := f.profile.online; omega

variable (x g) in
/-- The batch has the number 0 on both sides, and it went on under the digest `g`. -/
structure Zero (k : Clerk J h a.2) (y : Ideal J h) : Prop where
  batch : ∃ spoiled passed, y.2.batches = [⟨batchOf x, true, spoiled, passed⟩]
  digest : y.1.digest 0 = some ((J a.2).digest g)
  known : y.1.known ≠ none
  short : ∀ j, (k.books j).length ≤ 1 ∧ k.number j 0 = 0
  books : ∀ j ∈ (J a.2).preparers x.y, ∃ B, k.books j = [B] ∧ ∃ o ∈ B.out, o.digest = g

theorem zero (f : G.Fits C k') (F : x.Takes C k na ng) (R : Rel H C s u v) (P : Prepared x u.1) (p : Passed x g u.1)
    (D : Drawn J h H C cap s x v.2.1.2) : Zero x g v.1 v.2.1 := by
  obtain ⟨j₀, hj₀⟩ := online f F
  obtain ⟨B, hB, o, ho, rfl⟩ := p j₀ (F.sets.2.1 (mem_sdiff.1 hj₀).1)
  obtain ⟨-, ⟨c, hc, cx, -⟩, -, -, pass, -⟩ := (R.party j₀).record 0 B (by rw [hB]; rfl)
  obtain ⟨c', held, y, hc', hv, first, -⟩ := pass o ho
  obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
  obtain ⟨-, len, -, mem⟩ := R.desks.names
  have hm := mem _ _ hc'
  obtain e | ⟨go, sp, pa, e⟩ := D.batches
  · rw [e] at len
    rw [List.length_eq_zero_iff.1 len.symm] at hm; cases hm
  obtain ⟨n, hn⟩ := List.length_eq_one_iff.1 (show v.1.names.length = 1 by rw [← len, e]; rfl)
  obtain rfl : c'.x = n := by simpa [hn] using hm
  obtain ⟨going, -, -, digest⟩ := (R.desks.stage 0 _ (by rw [e]; rfl)).2.2.2 _ _ hc' (by simp [hn])
  obtain rfl : go = true := going.2 (by simp [hv])
  obtain ⟨name, -, one⟩ := P.one
  have same j (B') (hB' : B' ∈ (u.1.party j).books) : B'.x = c'.x :=
    ((one j).2 B' hB').1.trans (((one j₀).2 B (by simp [hB])).1.symm.trans cx.symm)
  have pair j {B'} (e : (u.1.party j).books = [B']) : ∃ B'', v.1.books j = [B''] ∧ B''.x = B'.x ∧
      B''.out.map hollowOut = B'.out.map hollowOut := by
    have := (R.party j).books
    rw [e] at this
    obtain ⟨B'', l, r, r', e'⟩ := List.forall₂_cons_left_iff.1 this
    obtain rfl := List.forall₂_nil_left_iff.1 r'
    exact ⟨B'', e', r.1, r.2.2.2.1⟩
  refine ⟨⟨sp, pa, e⟩, by rw [digest, ((R.tidy.first _ _ hc').2 _ _ first).1]; rfl,
    fun c => R.desks.known.2.1 (R.tidy.named _ _ hc').2.2.1 (R.desks.known.1.1 c), fun j => ?_, fun j hj => ?_⟩
  · by_cases c : j ∈ (J a.2).preparers x.y
    · obtain ⟨B', e', -⟩ := p j c
      obtain ⟨B'', e'', ex, -⟩ := pair j e'
      exact ⟨by simp [e''], by simp [Clerk.number, e'', ex, same j B' (by simp [e']), hn]⟩
    · have := (R.party j).books
      rw [(one j).1 c] at this
      simp [Clerk.number, List.forall₂_nil_left_iff.1 this]
  · obtain ⟨B', e', o', ho', d⟩ := p j hj
    obtain ⟨B'', e'', -, eo⟩ := pair j e'
    rw [Option.mem_def.1 ho'] at eo
    obtain ⟨o'', h1, h2⟩ := Option.map_eq_some_iff.1 eo
    exact ⟨B'', e'', o'', h1, (congrArg (·.digest) h2).trans d⟩

theorem Zero.tag {k : Clerk J h a.2} {y : Ideal J h} (Z : Zero x g k y) (i : ℕ) :
    y.1.tag (0, i) = ((J a.2).digest g, (i : ZMod (2 ^ 16))) := by simp [Engine.Mem.tag, Z.digest]
theorem Zero.own {k₀ : Clerk J h a.2} {y : Ideal J h} (Z : Zero x g k₀ y) (F : x.Takes C k na ng) {j} (hj : j ∈ x.O) :
    own (k₀.books j) (y.1.naming (x.part na ng) x.plan) = some (x.part na ng) := by
  obtain ⟨B, e, o, ho, d⟩ := Z.books j (F.sets.2.1 hj)
  have back (z : Name) (hz : z ∈ (x.part na ng).attempts ++ (x.part na ng).gates) :
      item (k₀.books j) ((y.1.tag z).1, (y.1.tag z).2.val) = some z := by
    obtain ⟨b, i⟩ := z
    obtain ⟨rfl, l⟩ := mem_request F hz
    rw [Z.tag, ZMod.val_natCast_of_lt l]
    simp [item, byDigest, e, Option.mem_def.1 ho, d, List.findIdx?_cons]
  simp only [Setup.own, Engine.Mem.naming]
  rw [mapM_back (t := y.1.tag) _ fun z hz => back z (List.mem_append_left _ hz),
    mapM_back (t := y.1.tag) _ fun z hz => back z (List.mem_append_right _ hz)]
  rfl

variable (g) in
/-- The streams of the memory, with the masks and blinds of the digest `g` at all digests. -/
def streamsOf (m : G.Mem (rule J h)) : G.Streams :=
  { m.streams with
    mask := fun z => m.streams.mask ((J a.2).digest g, z.2), blind := fun z => m.streams.blind ((J a.2).digest g, z.2) }
theorem reqs_eq (R : Rel H C s u v) (Z : Zero x g v.1 v.2.1) : v.2.1.1.reqs = [batchOf x] := by
  obtain ⟨_, _, e⟩ := Z.batch
  rw [R.desks.names.2.2.1, e]; rfl
theorem agree (f : G.Fits C k') (R : Rel H C s u v) (Z : Zero x g v.1 v.2.1) :
    Trial.Agree (Y := trial J h H E cap a s hid (streamsOf g v.2.1.1) v.2.1.1.named f) v.2.1.1 v.2.1.1 := by
  refine ⟨⟨rfl, rfl, Z.known, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => rfl, fun b l => (R.desks.blank b fun T hT => ?_).1⟩,
    fun ⟨b, i⟩ l => ?_⟩
  · obtain ⟨_, _, e⟩ := Z.batch
    rw [reqs_eq R Z] at l
    rw [e, List.getElem?_eq_none (by simpa using l)] at hT; cases hT
  · obtain rfl : b = 0 := by simpa [reqs_eq R Z] using l
    rw [Z.tag]; exact ⟨rfl, rfl⟩
theorem within (f : G.Fits C k') {known points} (F : x.Takes C k na ng) (R : Rel H C s u v) (Z : Zero x g v.1 v.2.1)
    (D : Drawn J h H C cap s x v.2.1.2) :
    Within (Y := trial J h H E cap a s hid known points f) v.2.1.1 v.2.1.2.values (x.part na ng) := by
  obtain ⟨_, _, e⟩ := Z.batch
  obtain ⟨-, named, kp, fr, m, ω, ζ, val⟩ := D.values _ (by rw [e]; exact List.mem_singleton_self _) rfl
  have z := F.sizes
  have att {y} (hy : y ∈ (x.part na ng).attempts) : ∃ i < k, y = (0, i) ∧ (batchOf x).attempts[i]? = some ((0, i), (0, i)) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have hi := (List.mem_range.1 hi).trans_le z.1.2.1
    exact ⟨i, hi, rfl, by simp [batchOf, F.attempts.1, hi]⟩
  refine ⟨⟨by simp [Session.part]; omega, by simp [Session.part]; omega, fun y hy => ?_⟩, fun y hy => ?_,
    fun y hy => ?_, fun y hy => ?_, fun y hy => by simp [reqs_eq R Z, (mem_request F (List.mem_append_left _ hy)).1]⟩
  · exact (mem_request F hy).2
  · obtain ⟨i, hi, rfl, e'⟩ := att hy
    simp [reqs_eq R Z, val, ExactSeeds.Proof.Runs.laid, grown, here, e']
  · simp [reqs_eq R Z, (mem_request F (List.mem_append_right _ hy)).1]
  · obtain ⟨i, hi, rfl, e'⟩ := att hy
    rw [val]
    have l : i < (batchOf x).attempts.length := hi.trans_eq (length_eq F).symm
    have d : (batchOf x).attempts.getD i default = ((0, i), (0, i)) := by rw [List.getD_eq_getElem?_getD, e']; rfl
    exact hot_of_wired (Y := trial J h H E cap a s hid known points f)
      (wired_laid (E := scene J h H C cap a s) l d keptLaid_new).1
theorem idle (R : Rel H C s u v) (P : Prepared x u.1) (j) : (v.2.1.2.party j).runs = [] ∧ v.2.1.1.runs j = [] := by
  have := (R.party j).sights
  rw [(P.idle j).2] at this
  exact ⟨by rw [(R.party j).minds.runs, (P.idle j).1]; rfl, List.forall₂_nil_left_iff.1 this⟩
theorem ready (f : G.Fits C k') (F : x.Takes C k na ng) (R : Rel H C s u v) (P : Prepared x u.1) (p : Passed x g u.1) (good : AllGive na u.1)
    (Z : Zero x g v.1 v.2.1) (D : Drawn J h H C cap s x v.2.1.2) : Ready (E := scene J h H C cap a s) (x.part na ng) 0 v.2.1.2 := by
  obtain ⟨_, _, e⟩ := Z.batch
  have z := F.sizes
  refine ⟨⟨online f F, F.sets.2.2.1, fun c => (f.profile.opens _ c).1⟩, fun j hj => ?_, fun j _ => by rw [(idle R P j).1]; rfl,
    fun y hy => ?_, fun b d => by rw [D.rest.1]; rfl⟩
  · have hj := (mem_sdiff.1 hj).1
    obtain ⟨B, hB, o, ho, -⟩ := p j (F.sets.2.1 hj)
    obtain ⟨hold, rdy, -⟩ := (R.party j).minds.within 0 (by simp [hB])
    rw [(Z.short j).2] at hold rdy
    refine ⟨hj, F.sets.2.2.1, F.sets.2.2.2.1, F.sets.2.2.2.2, by simpa [Session.part] using z.1.1.ne', nodup_names _,
      by simp [Session.part]; omega, nodup_names _, fun y hy => ?_, fun y hy => ?_, ⟨_, F.sets.2.1, fun y hy => ?_⟩,
      fun c => by rw [(R.party j).minds.approves]; exact P.approves j c, nofun⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      have hi := List.mem_range.1 hi
      rw [rdy]
      exact (P.ready j B hB o ho).1 i (attempt_lt F hi) (good j B (by simp [hB]) o ho i hi)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      rw [hold, (P.ready j B hB o ho).2 i (gate_lt F hi)]; rfl
    · exact ⟨_, by rw [(mem_request F hy).1, e]; rfl, rfl, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact ⟨_, (D.values _ (by rw [e]; exact List.mem_singleton_self _) rfl).1 i (attempt_lt F (List.mem_range.1 hi))⟩
/-- Each online party holds the sharings that the run may read. -/
theorem admitted (F : x.Takes C k na ng) (R : Rel H C s u v) (P : Prepared x u.1) (p : Passed x g u.1) (good : AllGive na u.1) {j} (hj : j ∈ x.O) :
    Admits (u.1.party j).books (x.part na ng) x.plan := by
  obtain ⟨B, hB, o, ho, -⟩ := p j (F.sets.2.1 hj)
  have U := (R.party j).usable.items
  have at₀ : (u.1.party j).books[0]? = some B := by rw [hB]; rfl
  obtain ⟨name, order, one⟩ := P.one
  obtain ⟨bx, req⟩ := (one j).2 B (by simp [hB])
  intro c w t need
  have sure : Sure (u.1.party j).books c w := sure_of_needs (l := x.plan) (d := Classical.arbitrary _) (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
      have hi := List.mem_range.1 hi
      exact (U _).2.2.2 ((P.ready j B hB o ho).1 i (attempt_lt F hi) (good j B (by simp [hB]) o ho i hi)))
    (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
      exact (U _).2.2.1 (by rw [(P.ready j B hB o ho).2 i (gate_lt F hi)]; nofun)) (needs_first (by rfl) need)
  have same : Engine.Mem.first ({ Engine.Mem.start G noRule with reqs := (u.1.party j).books.map (·.req) }) (x.part na ng) x.plan
      (Classical.arbitrary _) = Engine.Mem.first { Engine.Mem.start G noRule with reqs := [x.y.r] } (x.part na ng) x.plan
      (Classical.arbitrary _) := by
    unfold Engine.Mem.first
    congr 1
    funext b
    rcases e : (x.part na ng).attempts[b]? with _ | y
    · rfl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
      simp only [Option.bind_some, Option.map_some, hB, List.map_singleton, req]; rfl
  have held := F.held c w t (same ▸ need)
  unfold Setup.Holds
  rcases e : SlotRuns.Wire.batch c w with _ | b
  · rwa [if_pos e] at held
  obtain ⟨B', -, hB', -⟩ := passed_of_sure sure e
  obtain rfl : b = 0 := by have := (List.getElem?_eq_some_iff.1 hB').1; simpa [hB] using this
  obtain ⟨z, hz, out⟩ := (if_neg (e ▸ nofun)).mp held
  obtain ⟨Z, T, y, back⟩ := behind R.tidy (R.party j) at₀
  obtain rfl : y = x.y := Option.some.inj (back.order.2.1.symm.trans (bx ▸ order))
  obtain ⟨Z', _, _, hZ, -, -, points⟩ := ((R.party j).record 0 B at₀).2.2.2.2.1 o ho
  obtain rfl : Z' = Z := Option.some.inj (hZ.symm.trans back.record.1)
  refine ⟨B, at₀, o, ho, z, hz, ?_⟩
  rw [points, ← back.order.2.2.2]
  simpa using out
end ExactSeeds.SlotBatch.Joined.Proof.TheRun
