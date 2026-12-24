import Refine.SeedEngineFirm.Statement.MetRound
import Refine.SeedEngineFirm.Witness.Plays.Facts
import Refine.SeedEngineFirm.Witness.Plans.Run
import Refine.SeedEngineFirm.Witness.Keys.Crews
import Refine.SeedEngineFirm.Proof.Honest.Round.Terms
/-! # Honest senders send a round of a batch and of a run -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Rounds
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
open Build (word vec vec_val word_val most)
open Common (Bytes)
open Met.Plans Met.Plays Honest Honest.Round
variable {aes : Cipher} {P : Plan} {k : keys.Keys} {c : Option firm.crew.Crew} {m : Mem} {j : ℕ}

/-- Holder j before round 1, and after it has prepared. -/
def st (P : Plan) (k : keys.Keys) (c : Option firm.crew.Crew) (m : Mem) (j : ℕ) (stage : run.Stage) : Member :=
  ⟨⟨⟨P, j, bytes k.«name».val, [], [], stage, 0, m, none, [], none, [], [], [[]], printOf k, []⟩, [], []⟩, c, .Working, [[]], [[]], [], ([], []), none, [], [], none⟩
theorem idle {α β : Type} {f : α → β → Halts α} {a : α} : ∀ {l : List β}, (∀ b ∈ l, f a b = .ok a) → l.foldlM f a = .ok a
  | [], _ => rfl
  | b :: l, h => by rw [List.foldlM_cons, h b (by simp)]; exact idle fun b hb => h b (by simp [hb])
theorem prepares (given : ∀ w ∈ givens P, (m.points w).There ∧ ¬ Knows P w j)
    (late : ∀ c < (tallies P).length, ∀ i < (ringsOf P c).length, (testAt P c i).weighed.val ≠ 0) :
    (st P k c m j .Ready).prepare = .ok (.ok (), st P k c m j .Prepared) := by
  have all : (st P k c m j .Ready).toParty.Complete := fun w hw _ => ⟨fun _ => (given w hw).1, fun a => absurd a (given w hw).2⟩
  have e : (st P k c m j .Ready).toParty.prepare = .ok (.ok (), (st P k c m j .Prepared).toParty) := by
    simp only [st] at all
    simp [Party.prepare, st, Party.form, Party.linkStep, Party.weighRows, all, need, pure, Except.pure, Bind.bind, Except.bind]
  have w : (List.range (tallies P).length).foldlM (init := st P k c m j .Prepared) (fun u c => (List.range (ringsOf P c).length).foldlM (init := u)
      fun v i => v.weigh c i) = .ok (st P k c m j .Prepared) :=
    idle fun a ha => idle fun i hi => if_neg (late a (List.mem_range.1 ha) i (List.mem_range.1 hi))
  unfold Member.prepare
  exact halts_bind.2 ⟨_, e, (if_neg (not_not.2 rfl)).trans (halts_bind.2 ⟨_, w, rfl⟩)⟩
theorem sends (on : k.me.val = j ∧ k.terms = P.terms) (p : (st P k c m j .Ready).prepare = .ok (.ok (), st P k c m j .Prepared)) (r : 1 ≤ rounds P)
    (tail : commitIn P 1 = none ∧ revealIn P 1 = none) (stars : m.stars = []) (hand : ∀ p, (m.handed p).There)
    (there : ∀ p ∈ places P 1, (∀ l, (step P p).kind ≠ .Input l) ∧ (∀ a ∈ (step P p).mask, (m.points a.val).There) ∧
      ∀ f ∈ (step P p).form, ∀ a ∈ reads f ++ dotWires (step P p) ++ nats (step P p).parts.val, (m.points a).There) :
    ∃ out y, (st P k c m j .Ready).send aes k = .ok (.ok out, y) := by
  have owed : ¬ ∃ p ∈ places P 1, ¬ (st P k c m j .Prepared).Owed p := fun ⟨p, hp, n⟩ => n ⟨fun _ => (there p hp).2.1, fun _ => by
    split
    exacts [absurd ‹_› ((there p hp).1 _), fun _ => hand p]⟩
  obtain ⟨b, z, e, ez⟩ : ∃ b z, (st P k c m j .Prepared).vectors ((st P k c m j .Ready).words aes k 1) = .ok (.ok b, z) ∧ z.plan = P := by
    unfold Member.vectors
    exact ⟨_, _, need_bind.2 ⟨⟨fun p hp _ => ⟨fun _ => hand p, (there p hp).2.2⟩, by simp [st, stars]⟩, if_neg owed⟩, rfl⟩
  have t : z.tail aes k 1 ((st P k c m j .Ready).words aes k 1) = .ok (.ok [], z) := by
    simp [Member.tail, ez, tail, pure, Except.pure, Bind.bind, Except.bind]
  have : ∃ y, (st P k c m j .Ready).round aes k = .ok (.ok (b ++ []), y) := by
    simp only [Member.round, show (st P k c m j .Ready).done = 0 from rfl, show (st P k c m j .Ready).stage = .Ready from rfl, reduceCtorEq, if_false,
      show (st P k c m j .Ready).plan = P from rfl, if_neg (not_lt.2 r), zero_add, p, e, t, Bind.bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  obtain ⟨y, ey⟩ := this
  refine ⟨b ++ [], y, ?_⟩
  rw [Member.send, if_neg (not_not.2 ⟨on.1, rfl, on.2, rfl⟩), if_neg (by simp [st, Member.now]), if_neg (by simp [st, Member.now]),
    if_pos (by simp [st, Member.now]), ey]
  rfl
theorem all_send (h : FirmOk P) {setup seed} {k : ℕ → keys.Keys} {c : ℕ → Option firm.crew.Crew} {m : ℕ → Mem} (O : OneSetup P.terms setup seed (everyone P.terms) k)
    (crews : (∀ j, c j = none) ∨ ∃ kid, ∀ j ∈ members (preparers P), ∃ a ∈ c j, IsCrew (k j) kid (preparers P) a)
    (p : ∀ j ∈ members (preparers P), (st P (k j) (c j) (m j) j .Ready).prepare = .ok (.ok (), st P (k j) (c j) (m j) j .Prepared))
    (s : ∀ j ∈ members (preparers P), (k j).me.val = j ∧ (k j).terms = P.terms → ∃ out y, (st P (k j) (c j) (m j) j .Ready).send aes (k j) = .ok (.ok out, y)) :
    ∃ out, AllSend aes P k 1 (fun j => st P (k j) (c j) (m j) j .Ready) (fun j => st P (k j) (c j) (m j) j .Prepared) out := by
  have O' : OneSetup P.terms setup seed (preparers P) k := ⟨h.toFramed.preparers_lt, fun j hj => O.2 j (mem_members.2 ⟨(mem_members.1 hj).1, by
    rw [everyone, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (lt_of_member h.toFramed.preparers_lt hj)⟩)⟩
  choose! out ho using fun j hj => s j hj ⟨(O'.2 j hj).2.2.1, (O'.2 j hj).2.1⟩
  exact ⟨out, h, ⟨_, _, O'⟩, crews.imp_left fun a j _ => a j, fun j _ => ⟨rfl, rfl, by simp [st, Member.now], fun _ _ => ⟨rfl, rfl⟩⟩,
    fun j hj => ⟨p j hj, ho j hj⟩⟩
theorem staffed {U : ℕ} (h : U = 15 ∨ U = 7) : Staffed Plans.four U := by
  rcases h with rfl | rfl <;> exact ⟨valid, rfl, rfl, by decide, by decide⟩

/-! ## The batch -/
theorem square_less {U : ℕ} {a b : ℕ → Vec} {u v : Vec} (hm : Degree (deg P)) (h : Shared P .Bit 1 0 U 1 a u) (h' : Shared P .Bit 1 0 U 1 b v) :
    Shared P .Bit 1 0 U 2 (fun j => (((Vec.zero .Bit 1).add ((a j).mul (a j))).sub (b j))) ((u.mul u).sub v) := by
  have fills {y : ℕ → Vec} {w} (h : Shared P .Bit 1 0 U 1 y w) : Shares P .Bit 1 0 U 1 y w := by
    have f (j) (hj : j ∈ members U) : (y j).Fills (deg P) (deg P) .Bit 1 := by
      have l : (y j).ks.length = 1 := h.2.2.1 j hj
      have i := h.2.1 j hj
      revert l i
      cases y j <;> intro l i <;> first | exact ⟨l, .inr ⟨rfl, i⟩⟩ | cases l
    have t := told_bit (Values.told (m := deg P) h.1 okBit)
    refine ⟨t, f, fun i => ⟨?_, ?_, ?_⟩⟩
    · rcases i with _ | i
      · exact h.2.2.2 0 one_pos
      · exact (OnCurve.zero ..).congr (fun j hj => (List.getD_eq_default _ _ (by rw [(f j hj).has.2.2]; omega)).symm)
          (List.getD_eq_default _ _ (by rw [t.has.2.2]; omega)).symm
    all_goals exact (OnCurve.zero ..).congr (fun j hj => by rw [(f j hj).has.2.1]; rfl) (by rw [t.has.2.1]; rfl)
  have z := ((Shares.zero hm (.inl rfl) 1 0 U 2).add hm ((fills h).mul hm (fills h))).sub hm ((fills h').mono (by decide))
  rw [(((fills h).1.mul hm (.inl rfl) (fills h).1).has.2).zero_add] at z
  exact ⟨values_of hm (.inl ⟨.inl rfl, z.1⟩), fun j hj => (z.2.1 j hj).lanes, fun j hj => (z.2.1 j hj).has.2.2, fun i _ => (z.2.2 i).1⟩
theorem batch (aes : Cipher) : ∃ k x rid y, (∃ z m, ∃ e : ℕ → Vec, AllSend aes B k 1 x z m ∧ ∀ p ∈ places B 1, Worth B z p (e p)) ∧
    ∀ j ∈ members (preparers B), (x j).crew.isSome ∧ (x j).mem = Batch.drawn aes B (k j) .Mask rid (Batch.drawn aes B (k j) .Source rid y) := by
  obtain ⟨setup, seed, k, O, -, C⟩ := Keys.crewsMet.1 Plans.four 15 (staffed (.inl rfl))
  have C := C (Array.repeat 64#usize 0#u8)
  have : Nonempty firm.crew.Crew := ⟨(C 0 (by decide)).choose⟩
  choose! c hc using C
  let y : Mem := ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => Batch.bitsOf 512 0, []⟩
  let m (j : ℕ) := Batch.drawn aes B (k j) .Mask [] (Batch.drawn aes B (k j) .Source [] y)
  have s0 := (draws_share aes B setup seed 15 k [] (fun r => (region B r).stream = .Source) (fun _ => y) firmB O 0 (by rw [Plays.b1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide)
    _ _ Plays.b7.2.2.1 (by simp [Plays.b7, word_val])).1
  have s1 := (draws_share aes B setup seed 15 k [] (fun r => (region B r).stream = .Mask) (fun j => Batch.drawn aes B (k j) .Source [] y) firmB O 1
    (by rw [Plays.b1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide) _ _ Plays.b7.2.2.2.1 (by simp [Plays.b7, word_val])).1
  have slots : (region B 0).slot.val = 0 ∧ (region B 1).slot.val = 0 := by simp [B, A6, region, vec_val]
  have keep (j) : (m j).points 0 = (Batch.drawn aes B (k j) .Source [] y).points 0 := by simp [m, Batch.drawn, drawnOn, Plays.b7, word_val]
  simp only [Plays.b7, word_val, Nat.ofNat_pos, pow_pos, slots, show (1 : ℕ) < 2 ^ 32 by decide, show B.terms.f.val = 1 from rfl] at s0 s1
  have there (j) (hj : j ∈ members 15) : ((m j).points 0).There ∧ ((m j).points 1).There :=
    ⟨keep j ▸ ((lensK valid (.inr rfl)).points_have (P := B) nofun one_pos s0 hj).there,
      ((lensK valid (.inr rfl)).points_have (P := B) nofun one_pos s1 hj).there⟩
  have prep (j) : (st B (k j) (some (c j)) (m j) j .Ready).prepare = .ok (.ok (), st B (k j) (some (c j)) (m j) j .Prepared) :=
    prepares (by simp [Plays.b1]) (by simp [Plays.b4, Plays.b5, T, word_val])
  obtain ⟨out, A⟩ := all_send (aes := aes) firmB O (.inr ⟨_, fun j hj => ⟨_, rfl, (hc j hj).1⟩⟩) (fun j _ => prep j) fun j hj on =>
    sends on (prep j) (by simp [Plays.b1]) (by simp [Plays.b5]) rfl (fun _ => Vec.noConfusion) (by
      simp [Plays.b1, Plays.b2, noteStep, keptStep, square, reads, formWires, starWires, dotWires, nats, vec_val, word_val, there j hj])
  obtain ⟨v, sq⟩ : ∃ v, _ := ⟨_, square_less firmB.toFramed.degree s0 s1⟩
  refine ⟨k, _, [], y, ⟨_, out, fun p => if p = 4 then v else partSum B (fun j => (st B (k j) (some (c j)) (m j) j .Prepared).toParty) p, A, fun p hp => ?_⟩,
    fun j _ => ⟨rfl, rfl⟩⟩
  have note (p) (e : step B p = noteStep p) (ne : p ≠ 4) : Worth B (fun j => st B (k j) (some (c j)) (m j) j .Prepared) p
      (if p = 4 then v else partSum B (fun j => (st B (k j) (some (c j)) (m j) j .Prepared).toParty) p) := by
    rw [Worth, if_neg (by simp [e, noteStep]), if_neg ne]
    refine ⟨fun j _ => ?_, rfl⟩
    simp only [Party.part, st, e, noteStep]
    exact values_of (m := 4) (.inr (.inl rfl)) (Pair.told_bits _)
  simp only [Plays.b1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [note _ Plays.b2.1 (by decide), note _ Plays.b2.2.1 (by decide), note _ Plays.b2.2.2.1 (by decide), note _ Plays.b2.2.2.2.1 (by decide), by
    rw [Worth, if_pos (by simp [Plays.b2, keptStep])]
    refine ⟨v, fun _ => .none, ?_, by simp [Plays.b2, keptStep, vec_val], by simp [Plays.b2, keptStep, vec_val]⟩
    simp [Plays.b2, keptStep, decoded, masked, pointsAt, evaluate, square, vec_val, word_val, st, keep, show B.terms.f.val = 1 from rfl]
    exact sq]

/-! ## The run -/
theorem facts9 : places R9.1 1 = [0, 1] ∧ givens R9.1 = [0, 1] ∧ preparers R9.1 = 7 ∧ R9.1.terms = Plans.four ∧ rounds R9.1 = 7 ∧ commitIn R9.1 1 = none ∧
    revealIn R9.1 1 = none ∧ (∀ w < 2, ∀ j, ¬ Knows R9.1 w j) ∧ R9.1.run = true ∧ (∀ p < 2, ¬ IsBare R9.1 p) ∧
    ∀ c < (tallies R9.1).length, ∀ i < (ringsOf R9.1 c).length, (testAt R9.1 c i).weighed.val ≠ 0 := by
  simp [R9, places, givens, preparers, rounds, commitIn, revealIn, Knows, IsBare, tallies, ringsOf, testAt, node, nats, vec_val, word_val, Plans.four,
    List.range_succ, Nat.le_one_iff_eq_zero_or_eq_one]
def opens (ring : Batch.Ring) (p : ℕ) : Step := ⟨word 1, .Open, ring, 1#usize, 7#u32, some (Full.lone (some (word p))), none, none, some (word p), none, none,
  false, 0#usize, none, none, vec [], vec [], 0#u32, 0#usize⟩
theorem steps9 : step R9.1 0 = opens .Residue 0 ∧ step R9.1 1 = opens .Short 1 := by simp [R9, step, vec_val, opens, Full.lone]
theorem online (aes : Cipher) : ∃ k x, (∃ z m, ∃ e : ℕ → Vec, AllSend aes R9.1 k 1 x z m ∧ ∀ p ∈ places R9.1 1, Worth R9.1 z p (e p)) ∧
    ∃ l ∈ loads R9.1 1, l.word.isSome := by
  obtain ⟨setup, seed, k, O, -⟩ := Keys.crewsMet.1 Plans.four 7 (staffed (.inr rfl))
  let e (w : ℕ) : Vec := if w = 0 then .q [1] else .ten [1]
  let m : Mem := ⟨e, e, e, e, []⟩
  have there (w) : (e w).There := by unfold e; split <;> nofun
  have prep (j) : (st R9.1 (k j) none m j .Ready).prepare = .ok (.ok (), st R9.1 (k j) none m j .Prepared) :=
    prepares (fun w hw => ⟨there w, facts9.2.2.2.2.2.2.2.1 w (by simp [facts9] at hw; omega) j⟩) facts9.2.2.2.2.2.2.2.2.2.2
  obtain ⟨out, A⟩ := all_send (aes := aes) grew.1 O (.inl fun _ => rfl) (fun j _ => prep j) fun j _ on =>
    sends on (prep j) (by simp [facts9]) ⟨facts9.2.2.2.2.2.1, facts9.2.2.2.2.2.2.1⟩ rfl there fun p hp =>
      ⟨by simp only [facts9, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp [steps9, opens],
        fun a _ => there _, fun _ _ a _ => there a⟩
  have hm := grew.1.toFramed.degree
  refine ⟨k, _, ⟨_, out, e, A, fun p hp => ?_⟩, ?_⟩
  · simp only [facts9, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rw [Worth, if_pos (by simp [steps9, opens])] <;>
      refine ⟨_, fun _ => .none, ?_, by simp [steps9, opens, vec_val], by simp only [steps9, opens]; rfl⟩ <;>
      simp only [steps9, opens, masked, pointsAt, evaluate, Full.lone, word_val, st, Option.elim, Nat.ofNat_pos, pow_pos,
        show (1 : ℕ) < 2 ^ 32 by decide]
    · exact ⟨values_of hm (Pair.told_of_has (.inl rfl) ⟨rfl, rfl⟩), fun _ _ => trivial, fun _ _ => rfl, fun _ _ => .const ..⟩
    · exact ⟨values_of hm (Pair.told_of_has (.inr (.inr (.inr (.inl (.inl rfl))))) ⟨rfl, rfl⟩), fun _ _ => trivial, fun _ _ => rfl, fun _ _ => .const ..⟩
  · obtain ⟨i, hi, hk⟩ := Proof.Desk.home_exists grew.1.laid le_rfl (by simp [facts9]) (p := 0) (by simp [facts9])
    refine ⟨_, Proof.Desk.load_mem hi, ?_⟩
    rcases Proof.Message.mem_loads (Proof.Desk.load_mem hi) with c | ⟨p, hp, w, c⟩
    · rw [Proof.Message.bundles_word c, facts9.2.2.2.2.2.2.2.2.1]
    · rw [c, Proof.Desk.keys_single, List.mem_singleton] at hk
      subst hk
      rw [c, (Proof.Message.single_run (by simp [IsList, steps9, opens]) (facts9.2.2.2.2.2.2.2.2.2.1 0 (by decide)) facts9.2.2.2.2.2.2.2.2.1).2.1]
      rfl
theorem covered : crewSets Plans.four 15 ≠ [] := by
  have := @usize_big
  have e : covers (Proof.Crew.ranks Plans.four 15) = covers Keys.four := by
    rw [Proof.Crew.ranks, show (members 15).card = 4 by decide, show (⟨.ofNat _ 4⟩ : Usize) = 4#usize from UScalar.eq_of_val_eq (usize_mk_val _ (by omega)),
      show (⟨.ofNat _ (4 - 2 * Plans.four.f.val)⟩ : Usize) = 2#usize from UScalar.eq_of_val_eq (usize_mk_val _ (le_trans (by decide : _ ≤ 4) (by omega)))]
    rfl
  rw [Proof.Crew.crewSets_eq (staffed (.inl rfl)), e, SeedEngine.Witness.covers_four]
  simp

end Refine.SeedEngineFirm.Met.Rounds
namespace Refine.SeedEngineFirm.Proof
open Met Plays Plans
theorem roundsMet : RoundsMet := fun aes =>
  let ⟨k, x, rid, y, a, b⟩ := Rounds.batch aes
  let ⟨k', x', c⟩ := Rounds.online aes
  ⟨⟨B, k, x, rid, y, Plays.finishedB, a, ⟨4, by simp [Plays.b1], by simp [Plays.b2, keptStep]⟩, Rounds.covered, b⟩, _, k', x', grew, c⟩
end Refine.SeedEngineFirm.Proof
