import Refine.MoulinMajorityFull.Solvers.Coordinator.Statement
import Refine.MoulinMajorityFull.Proof.CoordinatorWitnessModel
/-! # The play against a code that blames an honest party -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.ManyKeys
noncomputable section
namespace Refine.MoulinMajorityFull.Blame
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Coordinator Refine.MoulinMajorityFull.Level

abbrev pt (c : Bytes) : Fun := .hash (encode [label "cohort", c])
/-- The attacker asks for the hash of a committee, and names its files. -/
def att {G : Setup} (c : Bytes) (a : (pt c).Ans → ByteBlame.CorruptReply G) : CombinedAdversary G := fun _ =>
  .ask (.inl (.inr (.fn (pt c)))) fun y => .ask (.inr (a y)) fun _ => .ret (.inl (.shareModQ 0 0))
theorem ret_ok : returned (.ok () : Aeneas.Std.Result Unit) = some () := by
  unfold returned; rw [dif_pos ⟨_, rfl⟩]
theorem host_fn {G : Setup} (k : Kit G) (level : ℕ) (c : Bytes) (s) :
    Hop.raise ((Level.whole k level).host (.inr (.fn (pt c))) s) = .ask (.inr (.inr (.inl (pt c)))) fun y => .ret (y, s) := by
  rfl
theorem last_eq {G : Setup} (k : Kit G) (level : ℕ) (x b) (s : (Level.whole k level).σ) :
    ∃ t, Hop.raise ((Level.whole k level).last (.inl (.shareModQ 0 0), some x, b) s) = .ret (decide (BlameFailsOn level x t)) := by
  exact ⟨_, rfl⟩

theorem coded_eq {G : Setup} (k : Kit G) (j) : coded k (blamer G j) 0 = .ask (.inr (some (([], ∅), {}))) fun a =>
    match a.request.bind (MoulinMajority.decodeParts ·.2) with
    | some [c, r] => .ask (.inl (.fn (pt c))) fun y => .ret (if Filed k.K.key a (c, r) (List.ofFn y) then .ok (a.key, { blamed := [j] }, [], []) else .error .off, [], ∅)
    | _ => .ret (.error .off, [], ∅) := by
  unfold coded drive
  refine congrArg _ (funext fun a => ?_)
  show ExceptT.run (match a.request.bind (MoulinMajority.decodeParts ·.2) with
    | some [committee, report] => _ | _ => throw Quit.off : Coordinator.Host G _) ([], ∅) = _
  split
  · rename_i c r h
    refine congrArg _ (funext fun y => ?_)
    show ExceptT.run (if ¬ Filed k.K.key a (c, r) (List.ofFn y) then throw Quit.off else _ : Coordinator.Host G _) ([], ∅) = _
    by_cases f : Filed k.K.key a (c, r) (List.ofFn y)
    · rw [if_neg (not_not.2 f), if_pos f]
      have e : (ofResult (.ok () : Aeneas.Std.Result Unit) : Coordinator.Host G Unit) = pure () := by unfold ofResult; rw [ret_ok]; rfl
      show ExceptT.run (ofResult (.ok () : Aeneas.Std.Result Unit) >>= _ : Coordinator.Host G _) ([], ∅) = _
      rw [e]; rfl
    · rw [if_pos f, if_neg f]; rfl
  · rfl

theorem met_eq {G : Setup} (k : Kit G) (j) (c : Bytes) (r : (pt c).Ans → Bytes) (a : (pt c).Ans → ByteBlame.CorruptReply G) (pk)
    (ha : ∀ y, (a y).request.bind (MoulinMajority.decodeParts ·.2) = some [c, r y]) :
    metOn k (blamer G j) 0 (att c a) pk = .ask (.inr (.fn (pt c))) fun y => .ask (.inr (.fn (pt c))) fun y' =>
      .ret (.inl (.shareModQ 0 0), some (if Filed k.K.key { a y with mute := (a y).mute ∪ ∅ } (c, r y) (List.ofFn y') then .ok ((a y).key, { blamed := [j] }, [], []) else .error .off, [], ∅), false) := by
  unfold metOn att
  rw [coded_eq]
  refine congrArg _ (funext fun y => ?_)
  show OnBytes.upTo k _ (_ <$> (match (a y).request.bind (MoulinMajority.decodeParts ·.2) with
    | some [c, r] => _ | _ => _)) _ = _
  rw [ha y]
  refine congrArg _ (funext fun y' => ?_)
  show Prog.ret (_, _, false || decide (Rare (G := G) (.fn (pt c)) y')) = _
  rw [show decide (Rare (G := G) (.fn (pt c)) y') = false from decide_eq_false id]
  rfl
theorem fb {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw q h ih => show q.bind _ = (q.bind _).bind _; rw [PMF.bind_bind]; exact congrArg _ (funext ih)
  | ask x h ih => exact ih _
theorem step {G : Setup} (k : Kit G) (c : Bytes) (X : Tables) (f : (pt c).Ans → Prog (Approvals.Call G) Approvals.Reply (EndOn G)) (s) (L) :
    fixed (tabW k 1 X) (((Prog.ask (.inr (.fn (pt c))) f).serve (fun x s => Hop.raise ((Level.whole k 1).host x s)) s >>= L : Prog _ _ Bool)) =
    fixed (tabW k 1 X) ((f (X.fn (pt c))).serve (fun x s => Hop.raise ((Level.whole k 1).host x s)) s >>= L) := by
  have e' : (fun x s => Hop.raise ((Level.whole k 1).host x s)) (.inr (.fn (pt c))) s = .ask (.inr (.inr (.inl (pt c)))) fun y => .ret (y, s) := host_fn k 1 c s
  revert e'
  generalize (fun x s => Hop.raise ((Level.whole k 1).host x s)) = H
  intro e'
  show fixed _ (((H (.inr (.fn (pt c))) s).bind fun r => (f r.1).serve H r.2) >>= L) = _
  rw [e']
  rfl
theorem fin {G : Setup} (k : Kit G) (X : Tables) (o : EndOn G) (s) (L) :
    fixed (tabW k 1 X) (((Prog.ret o).serve (fun x s => Hop.raise ((Level.whole k 1).host x s)) s >>= L : Prog _ _ Bool)) = fixed (tabW k 1 X) (L (o, s)) := rfl
theorem control {G : Setup} (k : Kit G) (j) (hj : j ∉ G.corrupt) (c : Bytes) (r : (pt c).Ans → Bytes) (a : (pt c).Ans → ByteBlame.CorruptReply G)
    (ha : ∀ y, (a y).request.bind (MoulinMajority.decodeParts ·.2) = some [c, r y])
    (hf : ∀ y, Filed k.K.key { a y with mute := (a y).mute ∪ ∅ } (c, r y) (List.ofFn y)) (X : Tables) :
    fixed (tabW k 1 X) (Game.play (Level.whole k 1) (metOn k (blamer G j) 0 (att c a))) = PMF.pure true := by
  unfold Game.play Hop.play
  rw [fb]
  have : ∀ y : (MoulinMajority.Party G → Bytes) × (Level.whole k 1).σ, fixed (tabW k 1 X) ((metOn k (blamer G j) 0 (att c a) y.1).serve (fun x s => Hop.raise ((Level.whole k 1).host x s)) y.2 >>=
      fun r => Hop.raise ((Level.whole k 1).last r.1 r.2)) = PMF.pure true := by
    intro y
    rw [met_eq k j c r a _ ha]
    rw [step, step, fin]
    generalize X.fn (pt c) = v
    obtain ⟨t, e⟩ := last_eq k 1 (if Filed k.K.key { a v with mute := (a v).mute ∪ ∅ } (c, r v) (List.ofFn v) then .ok ((a v).key, { blamed := [j] }, [], []) else .error .off, [], ∅) false y.2
    dsimp only
    rw [e, if_pos (hf v)]
    show PMF.pure _ = _
    congr 1
    refine decide_eq_true ⟨fun h => h.elim nofun nofun, ?_⟩
    rintro ⟨⟨key, p, l, ids⟩, z⟩ ⟨-, _, h, h1, h2, h3, -⟩
    cases h
    dsimp only at h1 h2 h3
    subst h2 h3
    exact ⟨Or.inl ⟨le_rfl, Or.inl ⟨j, List.mem_singleton.2 rfl, hj⟩⟩, fun _ _ h => by simp [acct] at h⟩
  exact (congrArg _ (funext this)).trans (PMF.bind_const _ _)

theorem upper_one : upper (fun _ => 1) = 1 := by
  have : MeasureTheory.IsProbabilityMeasure Drawn.dist := by unfold Drawn.dist; infer_instance
  unfold upper
  have : (⨅ (u : Drawn → ENNReal) (_ : Measurable u) (_ : (fun _ => (1 : ENNReal)) ≤ u), ∫⁻ d, u d ∂Drawn.dist) = 1 := by
    apply le_antisymm
    · exact iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le le_rfl (by simp)))
    · refine le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_
      calc (1 : ENNReal) = ∫⁻ _, 1 ∂Drawn.dist := by simp
        _ ≤ _ := MeasureTheory.lintegral_mono hu
  rw [this]; rfl
theorem control_chance {G : Setup} (k : Kit G) (j) (hj : j ∉ G.corrupt) (c : Bytes) (r : (pt c).Ans → Bytes) (a : (pt c).Ans → ByteBlame.CorruptReply G)
    (ha : ∀ y, (a y).request.bind (MoulinMajority.decodeParts ·.2) = some [c, r y])
    (hf : ∀ y, Filed k.K.key { a y with mute := (a y).mute ∪ ∅ } (c, r y) (List.ofFn y)) (rest : Rest) :
    chanceOn k 1 0 (fun _ => blamer G j) rest (att c a) = 1 := by
  unfold chanceOn
  refine Eq.trans (congrArg upper (funext fun d => ?_)) upper_one
  show fixed _ _ true = 1
  rw [control k j hj c r a ha hf]
  exact PMF.pure_apply_self _
/-- One call of the hash, at any level. -/
theorem step' {G : Setup} (k : Kit G) (level : ℕ) (c : Bytes) (X : Tables) (f : (pt c).Ans → Prog (Approvals.Call G) Approvals.Reply (EndOn G)) (s) (L) :
    fixed (tabW k level X) (((Prog.ask (.inr (.fn (pt c))) f).serve (fun x s => Hop.raise ((Level.whole k level).host x s)) s >>= L : Prog _ _ Bool)) =
    fixed (tabW k level X) ((f (X.fn (pt c))).serve (fun x s => Hop.raise ((Level.whole k level).host x s)) s >>= L) := by
  have e' : (fun x s => Hop.raise ((Level.whole k level).host x s)) (.inr (.fn (pt c))) s = .ask (.inr (.inr (.inl (pt c)))) fun y => .ret (y, s) := host_fn k level c s
  revert e'
  generalize (fun x s => Hop.raise ((Level.whole k level).host x s)) = H
  intro e'
  show fixed _ (((H (.inr (.fn (pt c))) s).bind fun r => (f r.1).serve H r.2) >>= L) = _
  rw [e']
  rfl
theorem fin' {G : Setup} (k : Kit G) (level : ℕ) (X : Tables) (o : EndOn G) (s) (L) :
    fixed (tabW k level X) (((Prog.ret o).serve (fun x s => Hop.raise ((Level.whole k level).host x s)) s >>= L : Prog _ _ Bool)) = fixed (tabW k level X) (L (o, s)) := rfl
/-- If the blame is no fault at this level, the play is not lost. -/
theorem calm {G : Setup} (k : Kit G) (level : ℕ) (j) (c : Bytes) (r : (pt c).Ans → Bytes) (a : (pt c).Ans → ByteBlame.CorruptReply G)
    (ha : ∀ y, (a y).request.bind (MoulinMajority.decodeParts ·.2) = some [c, r y])
    (hf : ∀ y, Filed k.K.key { a y with mute := (a y).mute ∪ ∅ } (c, r y) (List.ofFn y))
    (hb : ∀ y, ¬ BlameFails (G := G) level ((a y).key, { blamed := [j] }, [], ∅)) (X : Tables) :
    fixed (tabW k level X) (Game.play (Level.whole k level) (metOn k (blamer G j) 0 (att c a))) = PMF.pure false := by
  unfold Game.play Hop.play
  rw [fb]
  have : ∀ y : (MoulinMajority.Party G → Bytes) × (Level.whole k level).σ, fixed (tabW k level X) ((metOn k (blamer G j) 0 (att c a) y.1).serve (fun x s => Hop.raise ((Level.whole k level).host x s)) y.2 >>=
      fun r => Hop.raise ((Level.whole k level).last r.1 r.2)) = PMF.pure false := by
    intro y
    rw [met_eq k j c r a _ ha]
    rw [step', step', fin']
    generalize X.fn (pt c) = v
    obtain ⟨t, e⟩ := last_eq k level (if Filed k.K.key { a v with mute := (a v).mute ∪ ∅ } (c, r v) (List.ofFn v) then .ok ((a v).key, { blamed := [j] }, [], []) else .error .off, [], ∅) false y.2
    dsimp only
    rw [e, if_pos (hf v)]
    show PMF.pure _ = _
    congr 1
    refine decide_eq_false fun h => hb v ?_
    exact (h.2 (((a v).key, { blamed := [j] }, [], []), ([], ∅)) ⟨rfl, _, rfl, rfl, rfl, rfl, .nil⟩).1
  exact (congrArg _ (funext this)).trans (PMF.bind_const _ _)
theorem upper_zero' : upper (fun _ => 0) = 0 := by
  unfold upper
  have : (⨅ (u : Drawn → ENNReal) (_ : Measurable u) (_ : (fun _ => (0 : ENNReal)) ≤ u), ∫⁻ d, u d ∂Drawn.dist) = 0 :=
    le_antisymm (iInf_le_of_le (fun _ => 0) (iInf_le_of_le measurable_const (iInf_le_of_le le_rfl (by simp)))) zero_le
  rw [this]; rfl
theorem calm_chance {G : Setup} (k : Kit G) (level : ℕ) (j) (c : Bytes) (r : (pt c).Ans → Bytes) (a : (pt c).Ans → ByteBlame.CorruptReply G)
    (ha : ∀ y, (a y).request.bind (MoulinMajority.decodeParts ·.2) = some [c, r y])
    (hf : ∀ y, Filed k.K.key { a y with mute := (a y).mute ∪ ∅ } (c, r y) (List.ofFn y))
    (hb : ∀ y, ¬ BlameFails (G := G) level ((a y).key, { blamed := [j] }, [], ∅)) (rest : Rest) :
    chanceOn k level 0 (fun _ => blamer G j) rest (att c a) = 0 := by
  unfold chanceOn
  refine Eq.trans (congrArg upper (funext fun d => ?_)) upper_zero'
  show fixed _ _ true = 0
  rw [calm k level j c r a ha hf hb]
  simp [PMF.pure_apply]
set_option exponentiation.threshold 2037 in
open Refine.MoulinMajorityFull.Coordinator.Wt in
theorem loses : ∃ A : CombinedAdversary Witness.three, (∀ i, Law.Calls Play.isOra (A i) 1) ∧ Sends Play.isOra A 1 ∧ ∀ r,
    chanceOn quiet 1 0 (fun _ => blamer _ Witness.j1) r A = 1 ∧ chanceOn quiet 0 0 (fun _ => blamer _ Witness.j1) r A = 0 ∧
    chanceOn quiet 1 0 (fun _ => blamer _ ⟨0, by decide⟩) r A = 0 := by
  let r (y : Fin 64 → Fin 256) := Approvals.Report.write ⟨List.ofFn y, List.replicate 64 0, key.rho, key.t, []⟩
  let a (y : Fin 64 → Fin 256) : ByteBlame.CorruptReply Witness.three :=
    ⟨fun _ => [], ∅, key, List.ofFn y, List.replicate 64 0, 4, some ([], encode [committee, r y]), false, textSearch⟩
  have ha : ∀ y, (a y).request.bind (MoulinMajority.decodeParts ·.2) = some [committee, r y] := fun y => by
    have c : committee.length = 4803 := by rw [laid.2.1, card_zero]
    have : (r y).length ≤ 6 * 4425 := report_length (r := ⟨_, _, _, _, _⟩) ⟨List.length_ofFn, List.length_replicate .., .inl rfl⟩
    have big {n : ℕ} (u : n < 2 ^ 20) : n < 2 ^ 2037 := u.trans_le (@Nat.pow_le_pow_right 2 (by decide) 20 2037 (by decide))
    refine Byte.decode_encode _ ((Byte.encode_length_le _ fun p m => big ?_).trans_lt (big ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> omega
    · rewrite [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]; omega
  have hf : ∀ y, Filed quiet.K.key { a y with mute := (a y).mute ∪ ∅ } (committee, r y) (List.ofFn y) := fun y =>
    ⟨laid, (filed (sd := fun _ => []) (mu := ∅)).2.1, fun _ _ => trivial, rfl, List.length_replicate .., [], .inl rfl, rfl⟩
  refine ⟨att committee a, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun rest => ⟨control_chance _ _ (by decide) committee r a ha hf rest,
    calm_chance _ 0 _ committee r a ha hf (fun y h => ?_) rest, calm_chance _ 1 _ committee r a ha hf (fun y h => ?_) rest⟩⟩
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · rcases h with ⟨-, ⟨i, hi, hc⟩ | ⟨e, he, -⟩ | ⟨e, he, -⟩ | ⟨-, hK, -⟩⟩ | ⟨h, -⟩
    · rw [List.mem_singleton.1 hi] at hc; exact hc (by decide)
    · cases he
    · cases he
    · revert hK
      show ¬ #((Witness.three.corrupt ∪ ∅) ∩ Witness.three.members 0) ≤ #(Witness.three.members 0) - Witness.three.threshold 0
      decide
    · omega
end Refine.MoulinMajorityFull.Blame
