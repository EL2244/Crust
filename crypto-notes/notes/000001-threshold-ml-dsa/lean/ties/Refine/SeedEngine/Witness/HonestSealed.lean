import Refine.SeedEngine.Witness.HonestRun
import Refine.SeedEngine.Witness.Judging
import Refine.SeedEngine.Witness.Sealed
import Refine.SeedEngine.Proof.Honest.SealedRuns
/-! # A whole honest run under seals, and a round with a sealed list -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Common (Bytes)

/-- Plain keys that agree take seals, with marks that are not zero. -/
theorem sealed_agree {t setup seed k} (h : Valid t) (A : Agree t setup seed k) (hk : ∀ j, (k j).«seal» = none) :
    ∃ k', AgreeSealed t setup seed k' ∧ (fun j => bareKeys (k' j)) = k := by
  have hn := h.2.2.1
  let mark (j l : ℕ) : Array U8 64#usize := .repeat 64#usize (if l = j then 0#u8 else 1#u8)
  let k' (j : ℕ) : keys.Keys := { k j with
    «seal» := some ⟨.repeat 32#usize 0#u8, v ((List.range t.n.val).map (mark j)), .repeat 64#usize 0#u8, 0#u64⟩ }
  have e : (fun j => bareKeys (k' j)) = k := funext fun j => by
    show { k j with «seal» := none } = k j
    rw [← hk j]
  have val (j) : (v ((List.range t.n.val).map (mark j))).val = (List.range t.n.val).map (mark j) := by
    simp only [v, alloc.vec.Vec.from_val]; exact List.take_of_length_le (by simp; omega)
  have at' (j l) (hl : l < t.n.val) : markOf (k' j) l = bytes (mark j l).val := by simp [markOf, k', val, hl]
  refine ⟨k', ⟨fun j hj => ?_, e ▸ A, fun j hj l hl ne => by simp [at', hj, hl, mark, ne, ne.symm]⟩, e⟩
  obtain ⟨F, e1, e2, -⟩ := A.fit j hj
  refine ⟨⟨show Fit (bareKeys (k' j)) by rw [congrFun e j]; exact F, ?_, fun _ => ?_⟩, rfl⟩
  · rintro _ ⟨⟩
    simp [val, k', F.pairs, e1]
  · rw [show (k' j).me.val = j from e2, at' j j hj]
    simp [mark, bytes]
    rfl

/-- The message of Verdict reads no guards. -/
theorem last_lifts {aes P k z w} (tw : Pair P k z w) (on : w.On (bareKeys k)) (hs : w.stage = .Prepared) (hd : w.done = rounds w.plan)
    (h : ∀ a b, ∃ m u, (w.dressed (none, printOf k) a b).send aes k = .ok (.ok m, u)) : ∃ m x, z.send aes k = .ok (.ok m, x) := by
  have on := tw.on' on
  obtain ⟨a, b, rfl⟩ := tw.2
  obtain ⟨m, u, e⟩ := h a b
  obtain ⟨-, u', e1, -⟩ := Party.sent (x := w.dressed (none, printOf k) a b) hs e
  rw [if_pos (by exact hd)] at e1
  have e2 := (w.dressed (none, printOf k) a b).dressed_verdict (P.seals, printOf k) a b aes k
  rw [e1] at e2
  exact ⟨_, _, Party.last_ok (x := w.dressed (P.seals, printOf k) a b) (m := m) (y := u'.dressed (P.seals, printOf k) u'.kept b)
    on hs hd e2⟩
theorem twin_state {P k z w r g} (tw : Pair P k z w) (h : w.plan = barePlan P ∧ w.done + 1 = r ∧ w.g = g ∧ w.stage = .Prepared ∧ Typed (barePlan P) w.mem) :
    z.plan = P ∧ z.done + 1 = r ∧ z.g = g ∧ z.stage = .Prepared ∧ Typed P z.mem := by
  refine ⟨tw.plan.2 h.1, ?_⟩
  obtain ⟨a, b, rfl⟩ := tw.2
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.points, h.2.2.2.2.values, h.2.2.2.2.publics, h.2.2.2.2.handed⟩
theorem twin_covers {aes P k z w j} {T : Table} (tw : Pair P k z w) (h : T.Covers j w.mem ∧ T.Covers j (w.withBlinds aes (bareKeys k)).mem) :
    T.Covers j z.mem ∧ T.Covers j (z.withBlinds aes k).mem := by
  obtain ⟨a, b, rfl⟩ := tw.2
  exact h
theorem claims_bare {P v} (h : ClaimsHold (barePlan P) v) : ClaimsHold P v := h

/-- The plan flat, with all preparers as guards. -/
def kept : Plan := { flat with seals := some ⟨s 15, false, us [], false⟩ }
theorem kept_fields : GuardedFields kept := ⟨flat_fields, by decide +kernel⟩
theorem whole_run (aes : Cipher) : ∃ k T c x z x' m, EndsSealed aes kept k T c x z x' m := by
  obtain ⟨k₀, T, y, c, w, y', m₀, a1, a2, a3, a4, a5, a6, a7, a8, hp, id, L, a9⟩ := batch_met aes
  obtain ⟨setup, seed, A⟩ := a6.keys
  obtain ⟨k, A', rfl⟩ := sealed_agree flat_fields.terms A hp
  obtain ⟨x, go, d, -, h⟩ := Twins.to_sealed kept_fields A' a4
  have : Nonempty Party := ⟨y 0⟩
  choose! z p1 p2 using fun j (hj : j ∈ allTargets kept) => (h j hj).1.symm.step (F := Party.prepare) Party.dressed_prepare (a5 j hj).1
  have each (j) (hj : j ∈ allTargets kept) : ∃ m x', (z j).send aes (k j) = .ok (.ok m, x') := by
    obtain ⟨⟨⟨e1, e2, on, e3⟩, b1, b2, b3⟩, cl⟩ := a9 j hj
    obtain ⟨-, s1, -, s3, -⟩ := a6.state j hj
    exact last_lifts (p2 j hj).symm on s3 (by rw [e1]; omega) fun a b =>
      sends_last ⟨⟨congrArg barePlan e1, e2, ⟨on.1, on.2.1, on.2.2.1, rfl⟩, e3⟩, b1, b2, b3⟩ s3 cl
  choose! m x' e using each
  have mem : flat ∈ plans := by simp [plans]
  exact ⟨k, T, c, x, z, x', m, ⟨a1, (rules_met flat mem).2.1, a2, panels_met flat mem, dealing_met.1 flat mem, a3.shared, a3.spread, a8⟩,
    a3.blinds, go, fun j hj => ⟨p1 j hj, twin_covers (p2 j hj).symm ⟨(a5 j hj).2.1, (a5 j hj).2.2.1⟩⟩,
    ⟨kept_fields, ⟨_, _, A'⟩, fun j hj => twin_state (p2 j hj).symm (a6.state j hj), e⟩, claims_bare (claims_hold a3), nofun⟩

theorem padded_none {t l plus} : ∀ {steps : List Step}, (∀ s ∈ steps, ¬ Sends s l) → ∀ v i, ∃ r, Party.padded t l plus steps v i = some r
  | [], _, _, _ => ⟨_, rfl⟩
  | _ :: _, _, [], _ => ⟨_, rfl⟩
  | s :: rest, h, v :: more, i => by
    obtain ⟨r, e⟩ := padded_none (steps := rest) (fun s hs => h s (by simp [hs])) more i
    exact ⟨_, by rw [Party.padded, if_neg (h s (by simp)), e]; rfl⟩
theorem foldlM_total {α β : Type} {f : β → α → Option β} : ∀ {l : List α}, (∀ a ∈ l, ∀ b, ∃ c, f b a = some c) → ∀ b, ∃ c, l.foldlM f b = some c
  | [], _, b => ⟨b, rfl⟩
  | a :: l, h, b => by
    obtain ⟨c, e⟩ := h a (by simp) b
    simpa [List.foldlM_cons, e] using foldlM_total (l := l) (fun a ha => h a (by simp [ha])) c
theorem round_goes {x : Party} {k parts} (h : ∀ p ∈ places x.plan (x.done + 1), (step x.plan p).form = none ∧ x.Owed p) (hs : x.mem.stars = [])
    (hk : k.crews.val = []) (pads : ((listed (preparers x.plan)).erase x.me).foldlM (init := x.mine.map x.part) (fun v l =>
      Party.padded (padTape k l "seed-engine/pad" (le 2 (x.done + 1) ++ x.g)) l (x.me < l) (x.mine.map (step x.plan)) v 0) = some parts) :
    ∃ b z, x.round k = .ok (.ok b, z) := by
  have cd : CoversDraw k (x.done + 1) x.g (bundle x.plan (x.done + 1) .Residue) ∧
      CoversDrawS k (x.done + 1) x.g (bundle x.plan (x.done + 1) .Short) := ⟨fun b hb => by simp [hk] at hb, fun b hb => by simp [hk] at hb⟩
  have ow : ¬ ∃ p ∈ places x.plan (x.done + 1), ¬ x.Owed p := fun ⟨p, hp, n⟩ => n (h p hp).2
  simp only [Party.round, need_bind, if_neg ow, draws_bind, pads, if_pos cd, halts_pure]
  exact ⟨_, _, ⟨fun p hp _ f hf => by simp [(h p hp).1] at hf, by simp [hs]⟩, _, rfl, rfl⟩
theorem typed_zero {P} (G : GuardedFields P) :
    Typed P ⟨fun _ => .none, fun w => .zero (node P w).ring (node P w).count.val, fun _ => .none, fun _ => .none, []⟩ :=
  ⟨fun _ _ t => absurd rfl t, fun _ hw _ => .zero _ _ (G.node_ring hw) _, fun _ _ t => absurd rfl t, fun _ _ t => absurd rfl t⟩
/-- In round 1 of the adder one holder sends its inputs. -/
theorem one_round (aes : Cipher) : ∃ k x x' m, SendingSealed aes guarded k 1 [] x x' m := by
  have G : GuardedFields guarded := ⟨fields_met adder (by simp [plans]), by decide +kernel⟩
  obtain ⟨k₀, id, A₀, -, hp⟩ := agree guarded.terms G.regular.terms
  obtain ⟨k, A, -⟩ := sealed_agree G.regular.terms A₀ hp
  let x (j : ℕ) : Party := ⟨guarded, j, bytes id.val, [], [], .Prepared, 0, ⟨fun _ => .none,
    fun w => .zero (node guarded w).ring (node guarded w).count.val, fun _ => .none, fun _ => .none, []⟩, none, [], none, [], [], [], printOf (k j), []⟩
  have st : ∀ p ∈ places guarded 1, (step guarded p).kind = .Input (u 2) ∧ (step guarded p).senders.val = 4 ∧ (step guarded p).form.isNone ∧
      (step guarded p).packed.isNone := by decide +kernel
  have each (j) (hj : j ∈ allTargets guarded) : ∃ m x', (x j).send aes (k j) = .ok (.ok m, x') := by
    obtain ⟨F, e1, e2, e3⟩ := A.bare.fit j (G.regular.target_lt hj)
    have cr : (bareKeys (k j)).crews.val = [] := by
      have := F.crews
      rw [e1] at this
      simpa [coversOf, covers, nats, show guarded.terms.slots.val = 1 by decide +kernel] using this
    obtain ⟨parts, pads⟩ := foldlM_total (l := (listed (preparers guarded)).erase j)
      (f := fun v l => Party.padded (padTape (bareKeys (k j)) l "seed-engine/pad" (le 2 1 ++ [])) l (j < l) ((x j).mine.map (step guarded)) v 0)
      (fun l hl v => padded_none (fun s hs c => ((listed_nodup _).mem_erase_iff.1 hl).1 (by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
        have h2 : Sends (step guarded p) j := (of_decide_eq_true h2).1
        rw [Sends, (st p h1).2.1, show 4 = 2 ^ 2 from rfl, Nat.testBit_two_pow, decide_eq_true_eq] at c h2
        exact c.symm.trans h2)) v 0) ((x j).mine.map (x j).part)
    obtain ⟨b, z, e⟩ := round_goes (x := x j) (fun p hp => ⟨Option.isNone_iff_eq_none.1 (st p hp).2.2.1,
      fun c => by simp [x, Option.isNone_iff_eq_none.1 (st p hp).2.2.2] at c, fun _ => by
        simp only [x, (st p hp).1]
        intro a _
        cases (node guarded a.val).ring <;> simp [Vec.zero, Vec.There]⟩) rfl cr pads
    exact ⟨_, _, (Party.send_ok ⟨e2, e3, e1, rfl⟩ rfl (show 0 ≠ rounds guarded by decide +kernel)).2 ⟨b, z, e, rfl, rfl⟩⟩
  have : Nonempty Party := ⟨x 0⟩
  choose! m x' e using each
  exact ⟨k, x, x', m, G, ⟨_, _, A⟩, fun j _ => ⟨rfl, rfl, rfl, rfl, typed_zero G⟩, e⟩

/-- A check reads no guards. -/
theorem judged_lifts {aes P k r c x y M setup seed} (J : Later.Judged aes (barePlan P) k r c x y M) (h : Plain P) (hg : guards P ≠ 0)
    (A : AgreeSealed P.terms setup seed k) : ∃ x y, JudgingSealed aes P k r c x y M := by
  let on (x : Online) : Online := { x with plan := { x.plan with seals := P.seals } }
  have e (x : Online) (k) : (on x).judge aes k c = (fun o => (o.1, on o.2)) <$> x.judge aes k c := by
    unfold Online.judge
    simp only [map_bind]
    rfl
  obtain ⟨g, t, h1, h2⟩ := J.judge
  exact ⟨fun j => on (x j), fun j => on (y j), ⟨h, J.plan.2.1, J.plan.2.2, hg⟩, ⟨_, _, A⟩, ⟨g, t, fun j hj =>
    ⟨by simp only [on, (h1 j hj).1]; rfl, (h1 j hj).2.1, (h1 j hj).2.2.1, by rw [e, (h1 j hj).2.2.2]; rfl⟩, h2⟩, J.zero⟩
/-- The run of JudgingMet, with all parties as guards. -/
def watched : Plan := { judged with seals := some ⟨s 7, false, us [], false⟩ }

theorem sealedRunMet_holds : SealedRunMet := fun aes => by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, T, c, x, z, x', m, h⟩ := whole_run aes
    refine ⟨kept, k, T, c, x, z, x', m, by decide +kernel, h, by decide +kernel, fun e => ?_⟩
    have a : Sealed kept 1 := ⟨_, rfl, .inr (by
      show ¬ ((_ ∧ _ ∧ guards kept &&& (step kept 1).senders.val = guards kept) ∨ if kept.run then _ else false = true ∧ _ ∨ (step kept 1).round.val = 1)
      rw [if_neg (by decide +kernel)]
      rintro (⟨-, -, c⟩ | ⟨c, -⟩ | c) <;> revert c <;> decide +kernel)⟩
    have : (sealers kept 2).testBit 1 := (sendersAt_bit ..).2 ⟨1, List.mem_filter.2 ⟨by decide +kernel, by simpa using a⟩, by unfold Sends; decide +kernel⟩
    simp [e] at this
  · obtain ⟨k, x, x', m, h⟩ := one_round aes
    refine ⟨guarded, k, 1, [], x, x', m, h, by decide +kernel, 2, by decide +kernel, ?_⟩
    have m : 0 ∈ places guarded 1 := by decide +kernel
    have d : Sends (step guarded 0) 2 := by unfold Sends; decide +kernel
    have a : Sealed guarded 0 := ⟨_, rfl, .inl (by decide +kernel)⟩
    have b : SendsLists (step guarded 0) := .inl ⟨u 2, by decide +kernel⟩
    rw [listers, Nat.testBit_and, Bool.and_eq_true, sealers, sendersAt_bit, sendersAt_bit]
    exact ⟨⟨0, by simp [m, a], d⟩, 0, by simp [m, b], d⟩
  · obtain ⟨k₀, id, A₀, -, hp⟩ := agree judged.terms judged_plain.terms
    obtain ⟨k, A, -⟩ := sealed_agree judged_plain.terms A₀ hp
    obtain ⟨y, M, J, ri⟩ := judged_met aes (A.matched judged_plain)
    obtain ⟨x, y, J⟩ := judged_lifts (P := watched) J (by decide +kernel) (by decide +kernel) A
    exact ⟨watched, k, 1, 0, x, y, M, J, by decide +kernel, ri⟩

end Refine.SeedEngine.Batch.Witness
