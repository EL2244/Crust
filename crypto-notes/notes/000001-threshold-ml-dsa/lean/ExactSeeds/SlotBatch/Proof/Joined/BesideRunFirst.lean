import ExactSeeds.SlotBatch.Proof.Joined.BesideRunClerk
import ExactSeeds.SlotBatch.Proof.Joined.BesideRunLocal
import ExactSeeds.SlotBatch.Proof.Joined.SignsRunFirst
import ExactSeeds.SlotBatch.Proof.Joined.PointsBook
import ExactSeeds.SlotRuns.Proof.TopReduces
/-! # After the batch beside corrupt parties, the ideal game is ready for the run -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Aside
open Classical Finset Function Common Setup TheRun
open SlotRuns (Engine Wire)
open SlotRuns.Engine (sameMasks wires)
open SlotRuns.Proof.Trial (Within hot_of_wired)
open ExactSeeds.Proof.Runs (Ready grown here nodup_names wired_laid keptLaid_new)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap k na ng k' : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {g rid : (J a.2).E.Dg}
  {u : Left J h a} {v : Right J h a} {as gs : List Name} {l : G.Plan}

variable (x as gs) in
/-- The request of the session on the attempts `as` and the gates `gs`. -/
abbrev asking : RunReq Γ.N := ⟨x.msg, x.O, x.S, as, gs, false⟩
variable (x k na as gs l) in
/-- The request names attempts below `na` and gates of the batch, in slots that the key or the batch has. -/
structure Asks : Prop extends x.Lays ∅ k where
  names : as ≠ [] ∧ as.Nodup ∧ as.length ≤ G.most ∧ ∀ y ∈ as, ∃ i < na, i < x.y.r.attempts.length ∧ i < 2 ^ 16 ∧ y = (0, i)
  gates : gs ≠ [] ∧ gs.Nodup ∧ gs.length ≤ G.most ∧ ∀ y ∈ gs, ∃ i < x.y.r.gates, i < 2 ^ 16 ∧ y = (0, i)
  held : ∀ c w t, (Engine.Mem.first ({ Engine.Mem.start G noRule with reqs := [x.y.r] }) (asking x as gs) l (Classical.arbitrary _)).Needs c w t →
    if Wire.batch c w = none then (J a.2).keyed c w t
    else ∃ o ∈ (J a.2).address c w, (Prep.Design.program x.y).out (ring c) (o, (J a.2).slot t) ≠ none
theorem asks_part (F : x.Takes ∅ k na ng) : Asks k na x ((List.range na).map (0, ·)) ((List.range ng).map (0, ·)) x.plan := by
  have z := F.sizes
  refine ⟨F.toLays, ⟨by simpa using z.1.1.ne', nodup_names _, by simpa using z.1.2.2, fun y hy => ?_⟩,
    ⟨by simpa using z.2.1.1.ne', nodup_names _, by simpa using z.2.1.2.2, fun y hy => ?_⟩, F.held⟩ <;>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  exacts [⟨i, List.mem_range.1 hi, attempt_lt F (List.mem_range.1 hi), by have := List.mem_range.1 hi; omega, rfl⟩,
    ⟨i, gate_lt F hi, by have := List.mem_range.1 hi; omega, rfl⟩]
theorem Asks.mem (F : Asks k na x as gs l) {y : Name} (hy : y ∈ as ++ gs) : y.1 = 0 ∧ y.2 < 2 ^ 16 := by
  rcases List.mem_append.1 hy with hy | hy
  exacts [let ⟨_, _, _, q, e⟩ := F.names.2.2.2 y hy; e ▸ ⟨rfl, q⟩, let ⟨_, _, q, e⟩ := F.gates.2.2.2 y hy; e ▸ ⟨rfl, q⟩]
theorem honest_online (f : G.Fits C k') (F : x.Lays ∅ k) : Γ.f < #(x.O \ C) := by
  have := le_card_sdiff C x.O
  have := SlotRuns.Proof.card_le f
  have := F.sets.2.2.1
  have := f.profile.online
  omega
theorem prepares (F : x.Lays ∅ k) {j} (hj : j ∈ x.O \ C) : j ∈ (J a.2).preparers x.y \ C := sdiff_subset_sdiff F.sets.2.1 Subset.rfl hj

variable (C x rid g) in
/-- All honest preparers have passed their one batch, with this name and last digest. -/
def Ended (st : (J a.2).State) : Prop :=
  ∀ j ∈ (J a.2).preparers x.y \ C, ∃ B, (st.party j).books = [B] ∧ B.rid = rid ∧ ∃ o ∈ B.out, o.digest = g
variable (C x g) in
/-- The batch has the number 0 on both sides, and it went on under the digest `g`. -/
structure Single (k : Clerk J h a.2) (y : Ideal J h) : Prop where
  batch : ∃ spoiled passed, y.2.batches = [⟨batchOf x, true, spoiled, passed⟩]
  digest : y.1.digest 0 = some ((J a.2).digest g)
  known : y.1.known ≠ none
  short : ∀ j, (k.books j).length ≤ 1 ∧ k.number j 0 = 0
  books : ∀ j ∈ (J a.2).preparers x.y \ C, ∃ B, k.books j = [B] ∧ ∃ o ∈ B.out, o.digest = g

theorem single (f : G.Fits C k') (F : x.Lays ∅ k) (R : Rel H C s u v) (P : Prepared C x u.1) (p : Ended C x g rid u.1)
    (D : Drawn J h H C cap s x v.2.1.2) : Single C x g v.1 v.2.1 := by
  obtain ⟨j₀, hj₀⟩ := card_pos.1 ((Nat.zero_le _).trans_lt (honest_online f F))
  obtain ⟨B, hB, -, o, ho, rfl⟩ := p j₀ (prepares F hj₀)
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
  · by_cases c : j ∈ (J a.2).preparers x.y \ C
    · obtain ⟨B', e', -⟩ := p j c
      obtain ⟨B'', e'', ex, -⟩ := pair j e'
      exact ⟨by simp [e''], by simp [Clerk.number, e'', ex, same j B' (by simp [e']), hn]⟩
    · have := (R.party j).books
      have none : (u.1.party j).books = [] := by
        by_contra ne
        obtain ⟨B', l, e'⟩ := List.exists_cons_of_ne_nil ne
        exact c (mem_sdiff.2 ⟨by_contra fun d => ne ((one j).1 d), ((R.party j).record 0 B' (by rw [e']; rfl)).1⟩)
      rw [none] at this
      simp [Clerk.number, List.forall₂_nil_left_iff.1 this]
  · obtain ⟨B', e', -, o', ho', d⟩ := p j hj
    obtain ⟨B'', e'', -, eo⟩ := pair j e'
    rw [Option.mem_def.1 ho'] at eo
    obtain ⟨o'', h1, h2⟩ := Option.map_eq_some_iff.1 eo
    exact ⟨B'', e'', o'', h1, (congrArg (·.digest) h2).trans d⟩

theorem Single.tag {k : Clerk J h a.2} {y : Ideal J h} (Z : Single C x g k y) (i : ℕ) :
    y.1.tag (0, i) = ((J a.2).digest g, (i : ZMod (2 ^ 16))) := by simp [Engine.Mem.tag, Z.digest]
theorem Single.own {k₀ : Clerk J h a.2} {y : Ideal J h} (Z : Single C x g k₀ y) (F : Asks k na x as gs l) {j} (hj : j ∈ x.O \ C) :
    own (k₀.books j) (y.1.naming (asking x as gs) l) = some (asking x as gs) := by
  obtain ⟨B, e, o, ho, d⟩ := Z.books j (prepares F.toLays hj)
  have back (z : Name) (hz : z ∈ as ++ gs) :
      item (k₀.books j) ((y.1.tag z).1, (y.1.tag z).2.val) = some z := by
    obtain ⟨b, i⟩ := z
    obtain ⟨rfl, q⟩ := F.mem hz
    rw [Z.tag, ZMod.val_natCast_of_lt q]
    simp [item, byDigest, e, Option.mem_def.1 ho, d, List.findIdx?_cons]
  simp only [Setup.own, Engine.Mem.naming]
  rw [mapM_back (t := y.1.tag) _ fun z hz => back z (List.mem_append_left _ hz),
    mapM_back (t := y.1.tag) _ fun z hz => back z (List.mem_append_right _ hz)]
  rfl
theorem Single.reqs (Z : Single C x g v.1 v.2.1) (R : Rel H C s u v) : v.2.1.1.reqs = [batchOf x] := by
  obtain ⟨_, _, e⟩ := Z.batch
  rw [R.desks.names.2.2.1, e]; rfl
theorem Single.agree (Z : Single C x g v.1 v.2.1) (f : G.Fits C k') (R : Rel H C s u v) :
    SlotRuns.Proof.Trial.Agree (Y := trial J h H E cap a s hid (streamsOf g v.2.1.1) v.2.1.1.named f) v.2.1.1 v.2.1.1 := by
  refine ⟨⟨rfl, rfl, Z.known, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => rfl, fun b l => (R.desks.blank b fun T hT => ?_).1⟩,
    fun ⟨b, i⟩ l => ?_⟩
  · obtain ⟨_, _, e⟩ := Z.batch
    rw [Z.reqs R] at l
    rw [e, List.getElem?_eq_none (by simpa using l)] at hT; cases hT
  · obtain rfl : b = 0 := by simpa [Z.reqs R] using l
    rw [Z.tag]; exact ⟨rfl, rfl⟩
theorem Single.within (Z : Single C x g v.1 v.2.1) (f : G.Fits C k') {known points} (F : Asks k na x as gs l) (R : Rel H C s u v)
    (D : Drawn J h H C cap s x v.2.1.2) :
    Within (Y := trial J h H E cap a s hid known points f) v.2.1.1 v.2.1.2.values (asking x as gs) := by
  obtain ⟨_, _, e⟩ := Z.batch
  obtain ⟨-, named, kp, fr, m, ω, ζ, val⟩ := D.values _ (by rw [e]; exact List.mem_singleton_self _) rfl
  have att {y} (hy : y ∈ as) : ∃ i < x.y.r.attempts.length, y = (0, i) ∧ (batchOf x).attempts[i]? = some ((0, i), (0, i)) := by
    obtain ⟨i, -, hi, -, rfl⟩ := F.names.2.2.2 y hy
    have lt : i < k := by simpa [F.attempts.1] using hi
    exact ⟨i, hi, rfl, by simp [batchOf, F.attempts.1, lt]⟩
  refine ⟨⟨F.names.2.2.1, F.gates.2.2.1, fun y hy => (F.mem hy).2⟩, fun y hy => ?_,
    fun y hy => ?_, fun y hy => ?_, fun y hy => by simp [Z.reqs R, (F.mem (List.mem_append_left _ hy)).1]⟩
  · obtain ⟨i, hi, rfl, e'⟩ := att hy
    simp [Z.reqs R, val, ExactSeeds.Proof.Runs.laid, grown, here, e']
  · simp [Z.reqs R, (F.mem (List.mem_append_right _ hy)).1]
  · obtain ⟨i, hi, rfl, e'⟩ := att hy
    rw [val]
    have d : (batchOf x).attempts.getD i default = ((0, i), (0, i)) := by rw [List.getD_eq_getElem?_getD, e']; rfl
    exact hot_of_wired (Y := trial J h H E cap a s hid known points f)
      (wired_laid (E := scene J h H C cap a s) hi d keptLaid_new).1
theorem no_runs (R : Rel H C s u v) (P : Prepared C x u.1) (j) : (v.2.1.2.party j).runs = [] ∧ v.2.1.1.runs j = [] := by
  have := (R.party j).sights
  rw [(P.idle j).2] at this
  exact ⟨by rw [(R.party j).minds.runs, (P.idle j).1]; rfl, List.forall₂_nil_left_iff.1 this⟩
theorem Single.ready (Z : Single C x g v.1 v.2.1) (f : G.Fits C k') (F : Asks k na x as gs l) (R : Rel H C s u v) (P : Prepared C x u.1)
    (p : Ended C x g rid u.1) (good : AllGive na u.1) (D : Drawn J h H C cap s x v.2.1.2) :
    Ready (E := scene J h H C cap a s) (asking x as gs) 0 v.2.1.2 := by
  obtain ⟨_, _, e⟩ := Z.batch
  refine ⟨⟨card_pos.1 ((Nat.zero_le _).trans_lt (honest_online f F.toLays)), F.sets.2.2.1, fun c => (f.profile.opens _ c).1⟩,
    fun j hj' => ?_, fun j _ => by rw [(no_runs R P j).1]; rfl, fun y hy => ?_, fun b d => by rw [D.rest.1]; rfl⟩
  · have hj := (mem_sdiff.1 hj').1
    obtain ⟨B, hB, -, o, ho, -⟩ := p j (prepares F.toLays hj')
    obtain ⟨hold, rdy, -⟩ := (R.party j).minds.within 0 (by simp [hB])
    rw [(Z.short j).2] at hold rdy
    refine ⟨hj, F.sets.2.2.1, F.sets.2.2.2.1, F.sets.2.2.2.2, F.names.1, F.names.2.1, F.gates.1, F.gates.2.1, fun y hy => ?_, fun y hy => ?_, ⟨_, F.sets.2.1, fun y hy => ?_⟩,
      fun c => by rw [(R.party j).minds.approves]; exact P.approves j (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj').2⟩), nofun⟩
    · obtain ⟨i, hi, lt, -, rfl⟩ := F.names.2.2.2 y hy
      rw [rdy]
      exact (P.ready j B hB o ho).1 i lt (good j B (by simp [hB]) o ho i hi)
    · obtain ⟨i, hi, -, rfl⟩ := F.gates.2.2.2 y hy
      rw [hold, (P.ready j B hB o ho).2 i hi]; rfl
    · exact ⟨_, by rw [(F.mem hy).1, e]; rfl, rfl, rfl⟩
  · obtain ⟨i, -, lt, -, rfl⟩ := F.names.2.2.2 y hy
    exact ⟨_, (D.values _ (by rw [e]; exact List.mem_singleton_self _) rfl).1 i lt⟩
/-- Each honest online party holds the sharings that the run may read. -/
theorem sure_asked (F : Asks k na x as gs l) (R : Rel H C s u v) (P : Prepared C x u.1) (good : AllGive na u.1) {j B o}
    (hB : (u.1.party j).books = [B]) (ho : o ∈ B.out) :
    (∀ z ∈ as, Whole (u.1.party j).books z) ∧ ∀ z ∈ gs, HasGate (u.1.party j).books z := by
  have U := (R.party j).usable.items
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨i, hi, lt, -, rfl⟩ := F.names.2.2.2 z hz
    exact (U _).2.2.2 ((P.ready j B hB o ho).1 i lt (good j B (by simp [hB]) o ho i hi))
  · obtain ⟨i, hi, -, rfl⟩ := F.gates.2.2.2 z hz
    exact (U _).2.2.1 (by rw [(P.ready j B hB o ho).2 i hi]; nofun)
theorem admitted (F : Asks k na x as gs l) (R : Rel H C s u v) (P : Prepared C x u.1) (p : Ended C x g rid u.1) (good : AllGive na u.1) {j}
    (hj : j ∈ x.O \ C) : Admits (u.1.party j).books (asking x as gs) l := by
  obtain ⟨B, hB, -, o, ho, -⟩ := p j (prepares F.toLays hj)
  have at₀ : (u.1.party j).books[0]? = some B := by rw [hB]; rfl
  obtain ⟨name, order, one⟩ := P.one
  obtain ⟨bx, req⟩ := (one j).2 B (by simp [hB])
  intro c w t need
  have sure : Sure (u.1.party j).books c w := sure_of_needs (l := l) (d := Classical.arbitrary _) (sure_asked F R P good hB ho).1
    (sure_asked F R P good hB ho).2 (needs_first (by rfl) need)
  have same : Engine.Mem.first ({ Engine.Mem.start G noRule with reqs := (u.1.party j).books.map (·.req) }) (asking x as gs) l
      (Classical.arbitrary _) = Engine.Mem.first { Engine.Mem.start G noRule with reqs := [x.y.r] } (asking x as gs) l
      (Classical.arbitrary _) := by
    unfold Engine.Mem.first
    congr 1
    funext b
    rcases e : as[b]? with _ | y
    · rfl
    · obtain ⟨i, -, -, -, rfl⟩ := F.names.2.2.2 y (List.mem_of_getElem? e)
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
end ExactSeeds.SlotBatch.Joined.Proof.Aside
