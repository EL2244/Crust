import Refine.SeedEngine.Witness.HonestTable
import Refine.SeedEngine.Proof.Run.SafeBase
import Refine.SeedEngine.Proof.Honest.Round
/-! # The steps of one target on the plan flat go through -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Common (Bytes)
variable {aes : Cipher} {T : Table} {k : keys.Keys} {id g : Bytes} {j done : ℕ} {L : List ℕ} {x : Party}

/-- Target j after round done, with the points of the wires L. -/
structure At (T : Table) (k : keys.Keys) (id g : Bytes) (j done : ℕ) (L : List ℕ) (x : Party) : Prop where
  fixed : x.plan = flat ∧ x.me = j ∧ x.On k ∧ x.rid = id ∧ x.g = g ∧ x.done = done
  bare : x.link = none ∧ (∀ i : ℕ, x.waiting[i]! = []) ∧ (x.mem.handed = fun _ => .none) ∧ x.mem.stars = []
  covers : T.Covers j x.mem
  there : ∀ w ∈ L, (x.mem.points w).There

theorem foldlM_some {α β : Type} {f : β → α → Option β} {p : β → Prop} (h : ∀ b a, p b → ∃ c, f b a = some c ∧ p c) (l : List α) :
    ∀ b, p b → ∃ c, l.foldlM f b = some c ∧ p c := by
  induction l with
  | nil => exact fun b hb => ⟨b, rfl, hb⟩
  | cons a l ih =>
    intro b hb
    obtain ⟨c, e, hc⟩ := h b a hb
    simpa [List.foldlM_cons, e] using ih c hc
theorem mapM_total {α β : Type} {f : α → Option β} (h : ∀ a, ∃ b, f a = some b) (l : List α) : ∃ r, l.mapM f = some r := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨b, e⟩ := h a
    obtain ⟨r, e'⟩ := ih
    exact ⟨b :: r, by simp [List.mapM_cons, e, e']⟩
theorem set_nil {l : List (List ℕ)} (h : ∀ i : ℕ, l[i]! = []) (n i : ℕ) : (l.set n [])[i]! = [] := by
  have := h i
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set] at *
  split
  · split <;> rfl
  · exact this
theorem no_drops {r : ℕ} (hr : r ≤ 2) : dropsAt flat r = [] := by
  have big := @usize_big
  refine List.filter_eq_nil_iff.2 fun w hw => ?_
  have hw : w < flat.nodes.val.length := List.mem_range.1 hw
  have : Usize.max ≤ lastRead flat w := by
    have c : ∀ w < flat.nodes.val.length, ¬ ((node flat w).ring = .Bit ∧ (node flat w).output = false) ∨
        ∃ s ∈ flat.steps.val, ∃ a ∈ s.mask, a.val = w := by decide +kernel
    rcases c w hw with c | ⟨s, hs, a, ha, rfl⟩
    · simpa [c] using Safe.read_own (P := flat) hw
    · exact Safe.read_mask hs ha
  simp only [decide_eq_true_eq]
  omega

/-- prepare goes through. Preparers weigh the rows after round 2. -/
theorem prepares (h : At T k id g j done L x) (hs : x.stage = .Ready) (hc : x.claims = []) (last : done = 2 → x.coins.isSome ∧ L = [0, 1, 2, 4, 6]) :
    ∃ z, x.prepare = .ok (.ok (), z) ∧ At T k id g j done L z ∧ z.stage = .Prepared ∧ (done ≠ 2 → z.claims = []) ∧
      (done = 2 → z.Prepares → z.claims.length = 1) := by
  obtain ⟨⟨e1, e2, on, e3, e4, e5⟩, ⟨b1, b2, b3⟩, cov, th⟩ := h
  obtain ⟨P, me, setup, rid, g', stage, d, mem, link, claims, coins, kept, lists, waiting, print, sum⟩ := x
  dsimp only at e1 e2 e3 e4 e5 b1 b2 b3 cov th hs hc last
  subst e1 e2 e3 e4 e5 b1 hs hc
  have gv : givens flat = [] := List.filter_eq_nil_iff.2 fun w hw => by
    have : ∀ w < flat.nodes.val.length, (node flat w).op ≠ .Given := by decide +kernel
    simpa using this w (List.mem_range.1 hw)
  have wg : flat.weighed.val = 2 := by decide +kernel
  have fl : ∃ f, flat.folds.val = [f] ∧ f.ring = .K ∧ f.blocks.val = [] ∧ f.levels.val = [] ∧ f.last = none ∧ ∀ i ∈ Check.order f,
      (∀ w ∈ reads (line flat i).form, w ∈ [0, 1, 2, 4, 6]) ∧ (∀ a ∈ (line flat i).wire, a.val ∈ [0, 1, 2, 4, 6]) ∧ (line flat i).public = none ∧
      (line flat i).parts.val = [] ∧ (line flat i).dot.isNone :=
    ⟨_, rfl, by decide +kernel⟩
  obtain ⟨f, f0, f1, f2, f3, f4, f5⟩ := fl
  by_cases c : (preparers flat).testBit me ∧ d = 2
  · obtain ⟨co, rfl⟩ := last c.2
    obtain ⟨⟨t, i⟩, rfl⟩ := Option.isSome_iff_exists.1 co
    have rows : Check.RowsThere flat f mem := ⟨fun i hi => ⟨fun w hw => th w ((f5 i hi).1 w hw), fun a ha => th _ ((f5 i hi).2.1 a ha),
      fun u hu => by rw [(f5 i hi).2.2.1] at hu; cases hu⟩, fun a ha => (by rw [f4] at ha; cases ha),
      fun _ _ e he => (by rw [b3.2] at he; cases he), fun i hi => by simp [(f5 i hi).2.2.2.1, Option.isNone_iff_eq_none.1 (f5 i hi).2.2.2.2]⟩
    have grp : ∀ m l, Check.GroupsThere flat f m l := fun m l w => absurd f2 w.1
    simp only [Party.prepare, Party.form, b2, List.foldl_nil, set_nil b2, Party.Prepares, Party.linkStep, Party.Complete, wg, c,
      Party.weighRows, need, draws, Check.batch, Check.Side.batch, Check.checkK]
    simp [gv, f0, f1, wg, rows, grp, pure, Except.pure, Bind.bind, Except.bind, Party.handIn, f3, f4]
    exact ⟨⟨rfl, rfl, on, rfl, rfl, rfl⟩, ⟨rfl, set_nil b2 _, b3⟩, ⟨cov.1, cov.2, cov.3⟩, th⟩
  · simp only [Party.prepare, Party.form, b2, List.foldl_nil, set_nil b2, Party.Prepares, Party.linkStep, Party.Complete, wg, c, need]
    simp [gv, pure, Except.pure, Bind.bind, Except.bind]
    exact ⟨⟨⟨rfl, rfl, on, rfl, rfl, rfl⟩, ⟨rfl, set_nil b2 _, b3⟩, ⟨cov.1, cov.2, cov.3⟩, th⟩, fun a => Bool.eq_false_iff.2 fun b => c ⟨b, a⟩⟩

/-- The message of a round goes out. -/
theorem sends (h : At T k id g j done L x) (hs : x.stage = .Prepared) (hd : done < 2) (hk : k.crews.val = [])
    (hL : ∀ p ∈ places flat (done + 1), ∀ w ∈ (step flat p).mask.toList.map (·.val) ++ (step flat p).form.elim [] reads, w ∈ L) :
    ∃ m y, x.send aes k = .ok (.ok m, y) := by
  obtain ⟨⟨e1, e2, on, e3, e4, e5⟩, ⟨b1, b2, b3⟩, cov, th⟩ := h
  have rd : rounds flat = 2 := by decide +kernel
  have st : ∀ r < 2, ∀ p ∈ places flat (r + 1), (step flat p).kind = .Kept ∧ (step flat p).ring = .Bit ∧ (step flat p).count.val = 70000 ∧
      (step flat p).packed = none ∧ (step flat p).form ≠ none ∧ places flat (r + 1) = [p] := by decide +kernel
  have bare : ∀ r < 2, ∀ p ∈ places flat (r + 1), dotWires (step flat p) = [] ∧ (step flat p).parts.val = [] := by decide +kernel
  have pads : ∃ parts, ((listed (preparers x.plan)).erase x.me).foldlM (init := x.mine.map x.part) (fun v l =>
      Party.padded (padTape k l "seed-engine/pad" (le 2 (x.done + 1) ++ x.g)) l (x.me < l) (x.mine.map (step x.plan)) v 0) = some parts := by
    refine (foldlM_some (p := fun _ => True) (fun v l _ => ?_) _ _ trivial).imp fun _ a => a.1
    have : x.mine = [] ∨ ∃ p ∈ places flat (done + 1), x.mine = [p] := by
      have sub : x.mine.Sublist (places flat (done + 1)) := by rw [Party.mine, e1, e5]; exact List.filter_sublist
      cases e : x.mine with
      | nil => exact .inl rfl
      | cons p l =>
        have hp := sub.subset (e ▸ List.mem_cons_self)
        have := sub.length_le
        rw [(st done hd p hp).2.2.2.2.2, e] at this
        exact .inr ⟨p, hp, by rw [List.length_eq_zero_iff.1 (by simpa using this : l.length = 0)]⟩
    rcases this with e | ⟨p, hp, e⟩
    · simp [e, Party.padded]
    · obtain ⟨-, s1, s2, -⟩ := st done hd p hp
      cases v with
      | nil => simp [e, Party.padded]
      | cons a v =>
        simp only [e, e1, List.map_cons, List.map_nil, Party.padded, s1, s2, nextVec]
        split <;> simp [Option.filter]
  obtain ⟨parts, pads⟩ := pads
  have rnd : ∃ m y, x.round k = .ok (.ok m, y) := by
    have cd : CoversDraw k (x.done + 1) x.g (bundle x.plan (x.done + 1) .Residue) ∧
        CoversDrawS k (x.done + 1) x.g (bundle x.plan (x.done + 1) .Short) := ⟨fun b hb => by simp [hk] at hb, fun b hb => by simp [hk] at hb⟩
    have ow : ¬ ∃ p ∈ places x.plan (x.done + 1), ¬ x.Owed p := by
      rw [e1, e5]
      rintro ⟨p, hp, n⟩
      obtain ⟨s0, -, -, s3, s4, -⟩ := st done hd p hp
      refine n ⟨by simp [e1, s3], fun _ => ?_⟩
      simp only [e1, s0]
      exact ⟨fun a ha => th _ (hL p hp _ (by simp [Option.mem_def.1 ha])), fun c => absurd c s4⟩
    simp only [Party.round, need_bind, if_neg ow, draws_bind, pads, if_pos cd, halts_pure]
    refine ⟨_, _, ⟨?_, by simp [b3.2]⟩, _, rfl, rfl⟩
    rw [e1, e5]
    exact fun p hp _ f hf w hw => th _ (hL p hp _ (by
      simp [bare done hd p hp, nats] at hw; simp [Option.mem_def.1 hf, hw]))
  obtain ⟨m, y, e⟩ := rnd
  have nd : x.done ≠ rounds x.plan := by rw [e1, rd]; omega
  simp only [Party.send, Party.message, on, hs, nd, not_true, if_false, if_true, pure_bind,
    Party.sealedRound_plain (e1 ▸ flat_fields.unguarded), e]
  exact ⟨_, _, rfl⟩

/-- The message of Verdict goes out. -/
theorem sends_last (h : At T k id g j 2 L x) (hs : x.stage = .Prepared) (hc : x.Prepares → x.claims.length = 1) :
    ∃ m y, x.send aes k = .ok (.ok m, y) := by
  obtain ⟨⟨e1, e2, on, e3, e4, e5⟩, ⟨b1, b2, b3⟩, cov, th⟩ := h
  have rd : rounds flat = 2 := by decide +kernel
  have each (z : Party) (e : z.plan = flat) (v : ℕ) : ∃ b, z.toTarget k v = some b := by
    have : checkRings flat = [.K] := by decide +kernel
    obtain ⟨c, e', -⟩ := foldlM_some (p := fun _ => True) (f := fun v' l => (nextVecs (tape k l "seed-engine/verdict"
      (le 1 (allTargets z.plan)[v]! ++ z.g)) 0 (checkRings z.plan)).map (List.zipWith (Vec.move (k.me.val < l)) v'))
      (fun v l _ => by simp [e, this, nextVecs, nextVec]) ((listed (preparers z.plan ||| 2 ^ (allTargets z.plan)[v]!)).erase z.me)
      (if z.Prepares then (z.plan.folds.val.zip z.claims).map (z.blinded v) else (checkRings z.plan).map (.zero · 1)) trivial
    exact ⟨_, by rw [Party.toTarget, covered, e']; rfl⟩
  have fl : flat.folds.val.length = 1 ∧ flat.link.isSome = false ∧ (∃ r a, (node flat 7).op = .Drawn r a ∧ (region flat r.val).stream = .Blind) ∧
      ∀ f ∈ flat.folds.val, flat.weighed.val + f.blocks.val.length ≤ 2 ∧ f.last = none ∧ ∀ w ∈ f.blinds :: f.further.val, w.val = 7 :=
    ⟨rfl, rfl, ⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩
  have ver : ∃ m y, x.verdict aes k = .ok (.ok m, y) := by
    unfold Party.verdict
    dsimp only
    generalize hz : (if x.Prepares then { x with mem := drawn aes x.plan k .Blind x.rid x.mem } else x) = z
    have zp : z.plan = flat := by rw [← hz]; split <;> exact e1
    obtain ⟨out, eo⟩ := mapM_total (each z zp) ((ranks z.plan).filter fun v => z.Prepares ∧ holder z.plan v ≠ z.me)
    obtain ⟨b, eb⟩ := each z zp ((allTargets z.plan).idxOf z.me)
    simp only [need_bind, draws_bind, eo, eb, halts_pure]
    refine ⟨_, _, ?_, _, rfl, _, rfl, rfl⟩
    · intro p
      have p' : x.Prepares := by rw [← hz] at p; split at p <;> assumption
      rw [if_pos p'] at hz
      subst hz
      dsimp only
      rw [e1, b1, e5, fl.1, fl.2.1]
      refine ⟨hc p', nofun, rfl, fun f hf => ⟨(fl.2.2.2 f hf).1, fun a ha => by simp [(fl.2.2.2 f hf).2.1] at ha, fun w hw => ?_⟩⟩
      obtain ⟨r, a, o1, o2⟩ := fl.2.2.1
      simp only [(fl.2.2.2 f hf).2.2 w hw, drawn, drawnOn, o1, o2, if_true, total]
      split <;> simp [Vec.There]
  obtain ⟨m, y, e⟩ := ver
  have nd : x.done = rounds x.plan := by rw [e1, rd, e5]
  simp only [Party.send, Party.message, on, hs, if_pos nd, not_true, if_false, if_true, pure_bind, e]
  exact ⟨_, _, rfl⟩

/-- With no link and no claims, take does not halt. -/
theorem takes {y : Party} (hp : y.plan.seals = none) (on : y.On k) (hs : y.stage = .Sent) (hl : y.link = none) (hc : y.claims = []) (reply : Bytes) :
    ∃ a, y.take aes k reply = .ok a ∧ (a.1 = .ok () → a.2.plan = y.plan ∧ a.2.me = y.me ∧ a.2.On k ∧ a.2.rid = y.rid ∧ a.2.stage = .Ready ∧
      a.2.mem = y.afterReply reply ∧ a.2.link = none ∧ a.2.waiting = y.waiting ∧ a.2.claims = [] ∧ a.2.coins.isSome) := by
  rw [Party.take, if_neg (by rw [hs]; simp), if_pos ⟨on, hs⟩, Party.takenTagged_plain hp, Party.taken]
  split
  · exact ⟨_, rfl, nofun⟩
  split
  · exact ⟨_, rfl, nofun⟩
  simp only [Party.weigh, Party.fold, hl, hc, need, draws, ne_eq, not_true, false_imp_iff, if_true, List.zip_nil_right, List.foldlM_nil]
  exact ⟨_, rfl, fun _ => ⟨rfl, rfl, on, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end Refine.SeedEngine.Batch.Witness
