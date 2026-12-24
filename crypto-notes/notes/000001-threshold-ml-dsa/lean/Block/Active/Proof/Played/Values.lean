import Block.Active.Proof.Played.Plan
import Block.Active.Proof.Played.ValuesRun
/-! # What the runs of the engine on the path hand to the three parties -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Played
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf dealtOf pubOf Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map' Tried)
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
set_option linter.unusedSectionVars false
variable [Params]
open Block.Joined
open Block.Joined.Layout (opened)
open Block.Joined.Path (extra_mem entryOf MadeZero TriedZero padded_run pathString)
open Block.Witness (mem_bind mem_map mem_each zero_dither level)
open MoulinUnaided.Joined (auth rowOf flat s1_authOf auth_whole)
open MoulinBlock.Engine (Outputs)

theorem com_eq : trio.com 0 = com := congrArg (fun s => (⟨2, s, 0⟩ : Committee τ)) (show Finset.image trio.card {j | trio.home j = 0} = {0, 1, 2} by (first | decide | exact of_decide_eq_true rfl))
theorem trio_ok : trio.Ok {2} := by
  refine ⟨fun _ _ _ h => h, fun ρ => ?_⟩
  rcases ρ with _ | ρ
  · refine .inl (com_eq ▸ ⟨le_rfl, by (first | decide | exact of_decide_eq_true rfl), by (first | decide | exact of_decide_eq_true rfl), ?_⟩)
    convert (by (first | decide | exact of_decide_eq_true rfl) : #(({0, 1, 2} : Finset ℕ).filter (· ∈ ({2} : Finset ℕ))) < 2) using 3 <;> rfl
  · exact .inr ⟨image_eq_empty.2 (filter_eq_empty_iff.2 fun _ _ => nofun), le_rfl, by show 2 ≤ 128; omega⟩
theorem on_eq : G₃.on 0 = univ := filter_true_of_mem fun _ _ => rfl
theorem task_made (key k) : taskOf key k made = .keygen com := congrArg Task.keygen com_eq
theorem task_loaded (x : Draw) (old) : taskOf (keyOn x) level (loaded old) = bat x old := by
  simp only [Joined.taskOf, com_eq, show ({0, 1} : Finset (Fin 3)).image trio.card = {0, 1} by (first | decide | exact of_decide_eq_true rfl)]
theorem made_ok : made.Ok := ⟨fun _ h => by cases h; exact on_eq ▸ (by (first | decide | exact of_decide_eq_true rfl)), trivial⟩
theorem loaded_ok (old) : (loaded old).Ok := ⟨nofun, on_eq ▸ subset_univ _, le_rfl, rfl⟩
theorem clean {j : Fin 3} (h : j ≠ 2) : j ∉ G₃.C := by rw [mem_bad]; revert j; (first | decide | exact of_decide_eq_true rfl)
variable {e : Outputs G₃} (v : Entry)
/-- What honest party `j` gets, for the dithers 0 and the draw `p` of pads. -/
theorem handed_mem (h0 : 0 ∈ e.t.old) (hd : 0 ∈ (dithers (taskOf v.key (coinOf e.told) e.t)).support) (p) :
    ∃ f ∈ (handed v (MoulinBlock.Engine.honestPart e)).support, ∀ j ∈ e.t.old, j ≠ 2 → f j = let t := taskOf v.key (coinOf e.told) e.t; let sh := Joined.Layout.opened e.told
      let r := deliver (· ∈ ({2} : Finset ℕ)) t ⟨0, 0, 0, v.pads, v.padSum, 0, 0⟩ ⟨0, 0, 0, 0⟩ ((0, 0, p), 0) j
      trim t (Live e.t sh) (∃ c ∈ t.receivers, (j : ℕ) ∈ c.parties) ⟨keyingOf (decide (j = 0)) e.t sh (unlisted (e.shares j)),
        batchOf (decide (j = 0)) e.t sh (unlisted (e.shares j)), if e.t.to.isSome then Join.upMv (e.wide j) else 0, r.pads, r.dithers,
        (trio.member e.t.new j).elim 0 fun j => dealtOf e.t sh ((MoulinBlock.Engine.honestPart e).given j), pubOf e.t sh⟩ := by
  refine ⟨_, mem_bind 0 hd (mem_bind _ (extra_mem p) (mem_pure _)), fun j hj ne => (if_pos ⟨fun c => clean ne (mem_bad.2 c),
    .inl (task_S v.key _ e.t ▸ mem_image_of_mem trio.card hj)⟩).trans ?_⟩
  have m : trio.member (MoulinBlock.Engine.honestPart e).t.old j = some j := member_card trio_ok (ρ := 0) (fun _ _ => mem_filter.2 ⟨mem_univ _, rfl⟩) hj
  have c : j ∈ e.t.old \ G₃.C := mem_sdiff.2 ⟨hj, clean ne⟩
  have s : (MoulinBlock.Engine.honestPart e).shares j = e.shares j := if_pos c
  have w : (MoulinBlock.Engine.honestPart e).wide j = e.wide j := if_pos c
  have f {i : Decidable _} : @decide (∀ i ∈ (MoulinBlock.Engine.honestPart e).t.old, j ≤ i) i = decide (j = 0) := by
    rw [decide_eq_decide]; exact ⟨fun h => le_antisymm (h 0 h0) (Fin.zero_le _), fun h _ _ => h ▸ Fin.zero_le _⟩
  simp only [m, Option.elim_some, s, w]
  rw [f]; rfl
variable {E : Outputs G₃}
theorem keyed (he : e.t = made) (told : e.told = E.told) (same : ∀ j ≠ 2, e.shares j = E.shares j ∧ e.wide j = E.wide j ∧ e.given j = E.given j)
    (M : MadeZero (G := box trio {2} 256) E 0) (A) : ∃ f ∈ (handed v (MoulinBlock.Engine.honestPart e)).support, ∃ x, Keyed f
      ⟨keyingOf false made (Joined.Layout.opened E.told) (unlisted (E.shares 2)), 0, Join.upMv (E.wide 2), 0, 0, dealtOf made (Joined.Layout.opened E.told) (E.given 2), 0⟩
      ⟨x, A, 0⟩ := by
  obtain ⟨y, z, tk, β, qm, β', sum, f₁, f₂, f₃⟩ := M
  have old (j) : j ∈ e.t.old := he ▸ (show j ∈ G₃.on 0 from on_eq ▸ mem_univ j)
  have all (j) := f₃ j (show j ∈ G₃.on 0 from on_eq ▸ mem_univ j)
  have to' : e.t.to.isSome := he ▸ rfl
  let x : Keying := ⟨authOf 0 (coords.symm tk), flat rfl z.1, flat rfl z.2.1, qm, (0, z.2.2.1, z.2.2.2, β, β'), 0⟩
  have s₁ : KeyVec.s1 x.M.1 = (Proof.modP 0).1 := s1_authOf 0 _
  obtain ⟨f, hf, at'⟩ := handed_mem v (old 0) (by rw [he, task_made]; exact mem_pure _) 0
  replace at' := fun j => at' j (old j)
  simp only [he, task_made, told] at at'
  refine ⟨f, hf, x, ?_, rfl, fun i hi => ?_, by rw [(all 2).1]; rfl,
    by simp only [dealtOf, (all 2).2.1]; rfl⟩
  · have sum' : y = unlisted (E.shares 0) + unlisted (E.shares 1) + unlisted (E.shares 2) := funext fun o => by
      rw [← sum o, show (box trio {2} 256).on 0 = univ from on_eq, Fin.sum_univ_three]; rfl
    rw [show f 0 = _ from at' 0 (by (first | decide | exact of_decide_eq_true rfl)), show f 1 = _ from at' 1 (by (first | decide | exact of_decide_eq_true rfl)), (same 0 (by (first | decide | exact of_decide_eq_true rfl))).1, (same 1 (by (first | decide | exact of_decide_eq_true rfl))).1]
    show keyingOf true made _ _ + keyingOf false made _ _ + keyingOf false made _ _ = _
    rw [← keyingOf_add, ← keyingOf_add, ← sum']
    have m := move_row (Joined.Layout.opened E.told) z.1 z.2.1 z.2.2.1 z.2.2.2 x.M qm 0 β β' 0 0
    have t := tee_row (Joined.Layout.opened E.told) x.M (flat rfl z.1) (flat rfl z.2.1) 0 z.2.2.1 z.2.2.2 (0 : Fin 238) 0 qm β β'
    rw [s₁, ← f₁] at m
    dsimp only at m t
    rw [← show Layout.teeFrom _ y = _ from f₂] at t
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext m.1 (Prod.ext m.2 t)))
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, i = j := ⟨⟨i, by omega⟩, rfl⟩
    have ne : j ≠ 2 := by rintro rfl; exact absurd hi (by (first | decide | exact of_decide_eq_true rfl))
    obtain ⟨w, g₁, g₂⟩ := all j
    obtain ⟨-, e₂, e₃⟩ := same j ne
    rw [at' j ne, show trio.member made.new j = some j from member_card trio_ok (ρ := 0) subset_rfl (mem_filter.2 ⟨mem_univ _, rfl⟩), e₂, w]
    refine ⟨rfl, (if_pos ⟨com, rfl, (by (first | decide | exact of_decide_eq_true rfl) : ∀ j : Fin 3, (j : ℕ) ∈ com.parties) j⟩).trans (Prod.ext ?_ ?_)⟩
    · exact (congrArg auth (by simp only [MoulinBlock.Engine.honestPart, if_pos to', e₃]; exact g₂)).trans (auth_whole 0 tk)
    · simp only [dealtOf, MoulinBlock.Engine.honestPart, if_pos to', e₃, g₁, Option.elim_some]; rfl
theorem tried (hA : Accepts row (2 ^ 41) 0) (x : Draw) {old} (he : e.t = loaded old) (M : TriedZero (G := box trio {2} 256) e {0, 1} (rowOf (‹Params›).size)) :
    coinOf e.told = level ∧ Live (loaded old) (Joined.Layout.opened e.told) (0 : Fin 238) ∧ ∃ g ∈ (handed ⟨2, keyOn x, 0, 0⟩ (MoulinBlock.Engine.honestPart e)).support,
      (g 0).pub (0 : Fin 238) = pubOf (loaded old) (Joined.Layout.opened e.told) (0 : Fin 238) ∧ ∃ X, Tried (0 : Fin 238) g X ∧ (X.tries (0 : Fin 238)).E = 2 ^ 41 := by
  obtain ⟨lev, y, m, α, mw, n, sum, tk, f₁, f₂⟩ := M
  have att (f) : attemptsOf (loaded old) (Joined.Layout.opened e.told) f (0 : Fin 238) = some (Layout.liveFrom (Joined.Layout.opened e.told) f 0) := by
    show (Layout.blockFrom _ f).attempts 0 = _
    rw [Layout.blockFrom]; dsimp only; rw [tk]; rfl
  have lv : Live (loaded old) (Joined.Layout.opened e.told) (0 : Fin 238) := by rw [Joined.Live, att]; rfl
  let B (j : Fin 3) : BatchShare := batchOf (decide (j = 0)) (loaded old) (Joined.Layout.opened e.told) (unlisted (e.shares j))
  let p : Pads := (fun a => -(fun j => ((B 1).2.2 a).2.1 (.inl (.inl j)), fun j => ((B 1).2.2 a).2.1 (.inl (.inr j))), 0)
  let Y : Try := ⟨0, 2 ^ 41, 0, 0, fun i => mw ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩,
    (fun | .digit g => n.2.2.1 g | .test => n.1 | .cell => n.2.1, n.2.2.2.2, n.2.2.2.1)⟩
  let X : Batch := ⟨auth m, α, fun _ => Y⟩
  have sum' : y = unlisted (e.shares 0) + unlisted (e.shares 1) := funext fun o => by rw [← sum o, sum_pair (by (first | decide | exact of_decide_eq_true rfl))]; rfl
  have tot : B 0 + B 1 = batchOf true (loaded old) (Joined.Layout.opened e.told) y := by rw [sum', batchOf_add]; rfl
  have en := entry_row (Joined.Layout.opened e.told) m α
  dsimp only at en
  rw [← f₁] at en
  have t₀ : (B 0).2.2 (0 : Fin 238) + (B 1).2.2 (0 : Fin 238) = (X.total row).2.2 (0 : Fin 238) := (congrArg (·.2.2 (0 : Fin 238)) tot).trans (by
    simp only [batchOf, att, Option.elim_some]
    rw [f₂]; exact attempt_plus _ _ _ _ m 0 (2 ^ 41) 0 0 mw n)
  have mem {j : Fin 3} (h : j ∈ ({0, 1} : Finset (Fin 3))) : j ∈ e.t.old := he ▸ h
  obtain ⟨g, hg, at'⟩ := handed_mem ⟨2, keyOn x, 0, 0⟩ (mem (by (first | decide | exact of_decide_eq_true rfl)))
    (by rw [he, lev, task_loaded]; exact mem_each fun _ => zero_dither _ _) fun _ => p
  have a₀ := at' 0 (mem (by (first | decide | exact of_decide_eq_true rfl))) (by (first | decide | exact of_decide_eq_true rfl)); have a₁ := at' 1 (mem (by (first | decide | exact of_decide_eq_true rfl))) (by (first | decide | exact of_decide_eq_true rfl))
  have lead : (bat x old).lead (· ∈ ({2} : Finset ℕ)) = 0 := Nat.sInf_eq_zero.2 (.inl (by simp [Task.S]))
  simp only [he, lev, task_loaded, deliver, lead] at a₀ a₁
  have g₀ : g 0 = trim (bat x old) (Live (loaded old) (Joined.Layout.opened e.told)) False ⟨0, B 0, 0, -p, 0, 0, pubOf (loaded old) (Joined.Layout.opened e.told)⟩ :=
    a₀.trans (by simp [Task.S, Task.receivers, keyingOf, B, trim, MoulinBlock.Engine.Task.to, MoulinBlock.Engine.Task.new])
  have g₁ : g 1 = trim (bat x old) (Live (loaded old) (Joined.Layout.opened e.told)) False ⟨0, B 1, 0, p, 0, 0, pubOf (loaded old) (Joined.Layout.opened e.told)⟩ :=
    a₁.trans (by simp [Task.S, Task.receivers, keyingOf, B, trim, MoulinBlock.Engine.Task.to, MoulinBlock.Engine.Task.new])
  refine ⟨lev, lv, g, hg, by rw [g₀]; exact if_pos lv, X, ⟨by rw [g₀, g₁]; exact (congrArg (·.1) tot).trans en.1, by rw [g₀, g₁]; exact (congrArg (·.2.1) tot).trans en.2,
    by simpa only [g₀, g₁, trim, if_pos lv] using t₀, ⟨rfl, rfl, hA⟩, by rw [g₀, g₁]; rfl, ?_, fun i hi => ?_⟩, rfl⟩
  · have z := congrArg (·.2.1) t₀
    simp only [g₀, g₁, trim, Fetched.nonce, if_true, if_pos lv, if_false, Bool.false_eq_true, p, Prod.fst_neg, Pi.neg_apply, neg_neg, sub_zero,
      add_neg_cancel, and_true]
    rw [sub_add_eq_add_sub, ← zero_sub]
    refine congrArg (· - _) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · exact (congrFun z (.inl (.inl j))).trans Int.cast_zero
    · exact (congrFun z (.inl (.inr j))).trans Int.cast_zero
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [g₀, g₁, trim, p]
attribute [local irreducible] handed in
theorem values (hA : Accepts row (2 ^ 41) 0) : Values (pathString (box trio {2} 256)) 0 := by
  refine ⟨fun v hv => ?_, fun old v hv => ?_⟩
  · obtain ⟨a, out, m, o, M, -⟩ := padded_run (G := box trio {2} 256) (box_ok trio_ok) (setup_ok trio_ok) made_ok nofun
      (ρ := (rules 4 : MoulinBlock.Engine.Rules G₃)) (r := rowOf .large) (by exact rfl) v hv
    refine ⟨a, out, m, o, fun e he w A => ?_⟩
    have c {j : Fin 3} (h : j ≠ 2) : j ∈ G₃.on 0 \ G₃.C := mem_sdiff.2 ⟨on_eq ▸ mem_univ _, clean h⟩
    have := keyed w he.1 he.2.1 (fun j h => ⟨(he.2.2.1 j (c h)).1, (he.2.2.1 j (c h)).2, he.2.2.2 j (c h)⟩) (M 0 rfl rfl) A
    rwa [mine, Option.bind_some, o 2 (show 2 ∈ G₃.on 0 from on_eq ▸ mem_univ _)]
  · obtain ⟨a, out, m, o, -, M⟩ := padded_run (G := box trio {2} 256) (box_ok trio_ok) (setup_ok trio_ok) (loaded_ok old) nofun
      (ρ := (rules 4 : MoulinBlock.Engine.Rules G₃)) (r := rowOf (‹Params›).size) (by exact rfl) v hv
    refine ⟨a, out, m, o, fun e he x => tried hA x he.1 ?_⟩
    obtain ⟨lev, y, k, α, mw, n, sum, r⟩ := M _ 0 old 238 rfl
    refine ⟨he.2.1 ▸ lev, y, k, α, mw, n, fun u => (sum_congr rfl fun j hj => ?_).trans (sum u), he.2.1 ▸ r⟩
    exact congrArg (unlisted · u) (he.2.2.1 j (mem_sdiff.2 ⟨hj, clean (by rintro rfl; exact absurd hj (by (first | decide | exact of_decide_eq_true rfl)))⟩)).1
end Block.Active.Played
