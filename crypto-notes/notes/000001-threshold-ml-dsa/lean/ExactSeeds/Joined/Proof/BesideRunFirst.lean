import ExactSeeds.Joined.Proof.BesideRunClerk
import ExactSeeds.Joined.Proof.BesideRunLocal
import ExactSeeds.Joined.Proof.SignsRunFirst
import ExactSeeds.Joined.Proof.PointsBook
import ExactSeeds.Shares.Proof.TopReduces
/-! # After the batch beside corrupt parties, the ideal game is ready for the run -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Aside
open Classical Finset Function Common Setup TheRun
open Shares (Engine Wire)
open Shares.Engine (sameMasks wires)
open Shares.Proof.Trial (Within hot_of_wired)
open ExactSeeds.Proof.Runs (Ready laid grown here nodup_names wired_laid keptLaid_new)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat}
  {C : Finset G.H} {cap k na ng k' : ℕ} {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {g rid : (J a.2).E.Dg}
  {u : Left J h a} {v : Right J h a}

theorem honest_online (f : G.Fits C k') (F : x.Lays ∅ k) : Γ.f < #(x.O \ C) := by
  have := le_card_sdiff C x.O
  have := Shares.Proof.card_le f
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
theorem Single.own {k₀ : Clerk J h a.2} {y : Ideal J h} (Z : Single C x g k₀ y) (F : x.Takes ∅ k na ng) {j} (hj : j ∈ x.O \ C) :
    own (k₀.books j) (y.1.naming (x.part na ng)) = some (x.part na ng) := by
  obtain ⟨B, e, o, ho, d⟩ := Z.books j (prepares F.toLays hj)
  have back (z : Name) (hz : z ∈ (x.part na ng).attempts ++ (x.part na ng).gates) :
      item (k₀.books j) ((y.1.tag z).1, (y.1.tag z).2.val) = some z := by
    obtain ⟨b, i⟩ := z
    obtain ⟨rfl, l⟩ := mem_part F hz
    have := F.sizes
    rw [Z.tag, ZMod.val_natCast_of_lt (by dsimp only at l; omega)]
    simp [item, byDigest, e, Option.mem_def.1 ho, d, List.findIdx?_cons]
  simp only [Setup.own, Engine.Mem.naming]
  rw [mapM_back (t := y.1.tag) _ fun z hz => back z (List.mem_append_left _ hz),
    mapM_back (t := y.1.tag) _ fun z hz => back z (List.mem_append_right _ hz)]
  rfl
theorem Single.reqs (Z : Single C x g v.1 v.2.1) (R : Rel H C s u v) : v.2.1.1.reqs = [batchOf x] := by
  obtain ⟨_, _, e⟩ := Z.batch
  rw [R.desks.names.2.2.1, e]; rfl
theorem Single.agree (Z : Single C x g v.1 v.2.1) (f : G.Fits C k') (R : Rel H C s u v) :
    Shares.Proof.Trial.Agree (Y := trial J h H E cap a s hid (streamsOf g v.2.1.1) v.2.1.1.named f) v.2.1.1 v.2.1.1 := by
  refine ⟨⟨rfl, rfl, Z.known, ⟨rfl, rfl, rfl⟩, fun _ _ _ _ => rfl, fun b l => (R.desks.blank b fun T hT => ?_).1⟩,
    fun ⟨b, i⟩ l => ?_⟩
  · obtain ⟨_, _, e⟩ := Z.batch
    rw [Z.reqs R] at l
    rw [e, List.getElem?_eq_none (by simpa using l)] at hT; cases hT
  · obtain rfl : b = 0 := by simpa [Z.reqs R] using l
    rw [Z.tag]; exact ⟨rfl, rfl⟩
theorem Single.within (Z : Single C x g v.1 v.2.1) (f : G.Fits C k') {known points} (F : x.Takes ∅ k na ng) (R : Rel H C s u v)
    (D : Drawn J h H C cap s x v.2.1.2) :
    Within (Y := trial J h H E cap a s hid known points f) v.2.1.1 v.2.1.2.values (x.part na ng) := by
  obtain ⟨_, _, e⟩ := Z.batch
  obtain ⟨-, named, kp, fr, m, ω, ζ, val⟩ := D.values _ (by rw [e]; exact List.mem_singleton_self _) rfl
  have z := F.sizes
  have att {y} (hy : y ∈ (x.part na ng).attempts) : ∃ i < k, y = (0, i) ∧ (batchOf x).attempts[i]? = some ((0, i), (0, i)) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have hi := (List.mem_range.1 hi).trans_le z.1.2.1
    exact ⟨i, hi, rfl, by simp [batchOf, F.attempts.1, hi]⟩
  refine ⟨⟨by simpa [Session.part] using z.1.2.2, by simpa [Session.part] using z.2.1.2.2, fun y hy => ?_⟩, fun y hy => ?_,
    fun y hy => ?_, fun y hy => ?_, fun y hy => by simp [Z.reqs R, (mem_part F (List.mem_append_left _ hy)).1]⟩
  · have := (mem_part F hy).2; omega
  · obtain ⟨i, hi, rfl, e'⟩ := att hy
    simp [Z.reqs R, val, laid, grown, here, e']
  · simp [Z.reqs R, (mem_part F (List.mem_append_right _ hy)).1]
  · obtain ⟨i, hi, rfl, e'⟩ := att hy
    rw [val]
    have l : i < (batchOf x).attempts.length := hi.trans_eq F.length.symm
    have d : (batchOf x).attempts.getD i default = ((0, i), (0, i)) := by rw [List.getD_eq_getElem?_getD, e']; rfl
    exact hot_of_wired (Y := trial J h H E cap a s hid known points f)
      (wired_laid (E := scene J h H C cap a s) l d keptLaid_new).1
theorem no_runs (R : Rel H C s u v) (P : Prepared C x u.1) (j) : (v.2.1.2.party j).runs = [] ∧ v.2.1.1.runs j = [] := by
  have := (R.party j).sights
  rw [(P.idle j).2] at this
  exact ⟨by rw [(R.party j).minds.runs, (P.idle j).1]; rfl, List.forall₂_nil_left_iff.1 this⟩
theorem Single.ready (Z : Single C x g v.1 v.2.1) (f : G.Fits C k') (F : x.Takes ∅ k na ng) (R : Rel H C s u v)
    (P : Prepared C x u.1) (p : Ended C x g rid u.1) (good : AllGive na u.1) (D : Drawn J h H C cap s x v.2.1.2) :
    Ready (E := scene J h H C cap a s) (x.part na ng) 0 v.2.1.2 := by
  obtain ⟨_, _, e⟩ := Z.batch
  have z := F.sizes
  refine ⟨⟨card_pos.1 ((Nat.zero_le _).trans_lt (honest_online f F.toLays)), F.sets.2.2.1, fun c => (f.profile.opens _ c).1⟩,
    fun j hj' => ?_, fun j _ => by rw [(no_runs R P j).1]; rfl, fun y hy => ?_, fun b d => by rw [D.rest.1]; rfl⟩
  · have hj := (mem_sdiff.1 hj').1
    obtain ⟨B, hB, -, o, ho, -⟩ := p j (prepares F.toLays hj')
    obtain ⟨hold, rdy, -⟩ := (R.party j).minds.within 0 (by simp [hB])
    rw [(Z.short j).2] at hold rdy
    refine ⟨hj, F.sets.2.2.1, F.sets.2.2.2.1, F.sets.2.2.2.2, by simpa [Session.part] using z.1.1.ne', nodup_names _,
      by simpa [Session.part] using z.2.1.1.ne', nodup_names _, fun y hy => ?_, fun y hy => ?_, ⟨_, F.sets.2.1, fun y hy => ?_⟩,
      fun c => by rw [(R.party j).minds.approves]; exact P.approves j (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj').2⟩), nofun⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      have hi := List.mem_range.1 hi
      rw [rdy]
      exact (P.ready j B hB o ho).1 i (by have := F.length; omega) (good j B (by simp [hB]) o ho i hi)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      rw [hold, (P.ready j B hB o ho).2 i ((List.mem_range.1 hi).trans_le z.2.1.2.1)]; rfl
    · exact ⟨_, by rw [(mem_part F hy).1, e]; rfl, rfl, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact ⟨_, (D.values _ (by rw [e]; exact List.mem_singleton_self _) rfl).1 i
      ((List.mem_range.1 hi).trans_le (z.1.2.1.trans_eq F.length.symm))⟩
end ExactSeeds.Joined.Proof.Aside
