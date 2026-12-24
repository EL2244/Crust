import Block.Active.Bought.Proof.Sign
/-! # What the runs of the engine on the path hand to the parties -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Bought
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf batchOf dealtOf pubOf trim Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map')
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
open Block.Active.Played hiding loaded request keygen sign opening signing relay signed Plays Passes Meets taking
set_option linter.unusedSectionVars false
variable [Params]
open Block.Joined
open Block.Joined.Layout (opened)
open Block.Joined.Path (extra_mem entryOf MadeZero TriedZero padded_run pathString)
open Block.Witness (mem_bind mem_map mem_each zero_dither level)
open MoulinUnaided.Joined (auth rowOf flat s1_authOf auth_whole)
open MoulinBlock.Engine (Outputs)
variable {e E : Outputs G₃} (v : Entry)
theorem keyed (he : e.t = made) (told : e.told = E.told) (same : ∀ j ≠ 2, e.shares j = E.shares j ∧ e.wide j = E.wide j ∧ e.given j = E.given j)
    (M : MadeZero (G := box trio {2} 256) E 0) (A) : ∃ f ∈ (handed v (MoulinBlock.Engine.honestPart e)).support, ∃ x, Keyed f
      ⟨keyingOf false made (Joined.Layout.opened E.told) (unlisted (E.shares 2)), 0, Join.upMv (E.wide 2), 0, 0, dealtOf made (Joined.Layout.opened E.told) (E.given 2), 0⟩
      ⟨x, A, 0⟩ ∧ (dealtOf made (Joined.Layout.opened E.told) (E.given 2)).1 = x.M := by
  obtain ⟨y, z, tk, β, qm, β', sum, f₁, f₂, f₃⟩ := M
  have old (j) : j ∈ e.t.old := he ▸ (show j ∈ G₃.on 0 from on_eq ▸ mem_univ j)
  have all (j) := f₃ j (show j ∈ G₃.on 0 from on_eq ▸ mem_univ j)
  have to' : e.t.to.isSome := he ▸ rfl
  let x : Keying := ⟨authOf 0 (coords.symm tk), flat rfl z.1, flat rfl z.2.1, qm, (0, z.2.2.1, z.2.2.2, β, β'), 0⟩
  have s₁ : KeyVec.s1 x.M.1 = (Proof.modP 0).1 := s1_authOf 0 _
  obtain ⟨f, hf, at'⟩ := handed_mem v (old 0) (by rw [he, task_made]; exact mem_pure _) 0
  replace at' := fun j => at' j (old j)
  simp only [he, task_made, told] at at'
  refine ⟨f, hf, x, ⟨?_, rfl, fun i hi => ?_, by rw [(all 2).1]; rfl,
    by simp only [dealtOf, (all 2).2.1]; rfl⟩, (congrArg auth (all 2).2.2).trans (auth_whole 0 tk)⟩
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
theorem task_loaded (x : Draw) (old) : taskOf (keyOn x) Witness.level (loaded old) = bat x old := by
  simp only [Joined.taskOf, com_eq, show ({0, 2} : Finset (Fin 3)).image trio.card = {0, 2} by decide]
theorem in0 : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by decide
theorem in2 : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by decide
theorem n02 : (0 : Fin 3) ≠ 2 := by decide
theorem loaded_ok (old) : (loaded old).Ok := ⟨nofun, on_eq ▸ subset_univ _, le_rfl, rfl⟩
/-- The pad that clears the nonce shares in `B`. -/
def clear (B : BatchShare) : Pads := (fun a => -(fun j => (B.2.2 a).2.1 (.inl (.inl j)), fun j => (B.2.2 a).2.1 (.inl (.inr j))), 0)
theorem tried (x : Draw) {old} (he : e.t = loaded old) (told : e.told = E.told) (same : e.shares 0 = E.shares 0)
    (M : TriedZero (G := box trio {2} 256) E {0, 2} (rowOf (‹Params›).size)) :
    let sh := Joined.Layout.opened E.told; let B₂ := batchOf false (loaded old) sh (unlisted (E.shares 2))
    coinOf e.told = Witness.level ∧ Live (loaded old) (Joined.Layout.opened e.told) (0 : Fin 238) ∧
      ∃ g ∈ (handed ⟨2, keyOn x, fun _ => clear B₂, 0⟩ (MoulinBlock.Engine.honestPart e)).support, ∃ X,
        Tried g (trim (taskOf (keyOn x) (coinOf E.told) (loaded old)) (Live (loaded old) sh) False ⟨0, B₂, 0, clear B₂, 0, 0, pubOf (loaded old) sh⟩) X := by
  intro sh B₂
  obtain ⟨lev, y, m, α, mw, n, sum, tk, f₁, f₂⟩ := M
  have att (f) : attemptsOf (loaded old) sh f (0 : Fin 238) = some (Layout.liveFrom sh f 0) := by
    show (Layout.blockFrom _ f).attempts 0 = _
    rw [Layout.blockFrom]; dsimp only; rw [tk]; rfl
  have lv : Live (loaded old) sh (0 : Fin 238) := by rw [Joined.Live, att]; rfl
  let B (j : Fin 3) : BatchShare := batchOf (decide (j = 0)) (loaded old) sh (unlisted (E.shares j))
  let ζ : Pads := clear B₂
  let Y : Try := ⟨0, 2 ^ 41, 0, 0, fun i => mw ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩,
    (fun | .digit g => n.2.2.1 g | .test => n.1 | .cell => n.2.1, n.2.2.2.2, n.2.2.2.1)⟩
  let X : Batch := ⟨auth m, α, fun _ => Y⟩
  have sum' : y = unlisted (E.shares 0) + unlisted (E.shares 2) := funext fun o => by rw [← sum o, sum_pair n02]; rfl
  have tot : B 0 + B₂ = batchOf true (loaded old) sh y := by rw [sum', batchOf_add]; rfl
  have en := entry_row sh m α
  dsimp only at en
  rw [← f₁] at en
  have t₀ : (B 0).2.2 (0 : Fin 238) + B₂.2.2 (0 : Fin 238) = (X.total row).2.2 (0 : Fin 238) :=
    (congrArg (·.2.2 (0 : Fin 238)) tot).trans (by
      simp only [batchOf, att, Option.elim_some]
      rw [f₂]; exact attempt_plus _ _ _ _ m 0 (2 ^ 41) 0 0 mw n)
  have mem : 0 ∈ e.t.old := he ▸ in0
  obtain ⟨g, hg, at'⟩ := handed_mem ⟨2, keyOn x, fun _ => ζ, 0⟩ mem
    (by rw [he, told, lev, task_loaded]; exact mem_each fun _ => zero_dither _ _) 0
  have a₀ := at' 0 mem n02
  have lead : (bat x old).lead (· ∈ ({2} : Finset ℕ)) = 0 := Nat.sInf_eq_zero.2 (.inl (by simp [Task.S]))
  simp only [he, told, lev, task_loaded, deliver, lead, same] at a₀
  have g₀ : g 0 = trim (bat x old) (Live (loaded old) sh) False ⟨0, B 0, 0, -ζ, 0, 0, pubOf (loaded old) sh⟩ :=
    a₀.trans (by simp [Task.S, Task.receivers, keyingOf, B, sh, trim, MoulinBlock.Engine.Task.to,
      show ({0, 2} : Finset ℕ).erase 0 = {2} by decide])
  refine ⟨told ▸ lev, told ▸ lv, g, hg, X, by rw [g₀]; exact (congrArg (·.1) tot).trans en.1, by rw [g₀]; exact (congrArg (·.2.1) tot).trans en.2,
    by simpa only [g₀, trim, if_pos lv] using t₀, ⟨rfl, rfl, rfl⟩, by rw [g₀]; rfl, ?_, by simp [g₀, trim, ζ, clear], by simp [trim, clear]⟩
  have z := congrArg (·.2.1) t₀
  simp only [g₀, trim, Fetched.nonce, if_true, if_pos lv, if_false, Bool.false_eq_true, ζ, clear, Prod.fst_neg, Pi.neg_apply, neg_neg, sub_zero,
    add_neg_cancel, and_true]
  rw [sub_add_eq_add_sub, ← zero_sub]
  refine congrArg (· - _) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · exact (congrFun z (.inl (.inl j))).trans Int.cast_zero
  · exact (congrFun z (.inl (.inr j))).trans Int.cast_zero
/-- What the two sessions of the engine hand to the parties. -/
def Values (str : Crs G₃) : Prop :=
  Ends (scene (rules 4) str made) (fun a out => ∀ e, Holds (scene (rules 4) str made) a out e → ∀ (v : Entry) A,
    ∃ f ∈ (handed v (MoulinBlock.Engine.honestPart e)).support, ∃ x, Keyed f (mine str (some (a 2))) ⟨x, A, 0⟩ ∧ (mine str (some (a 2))).dealt.1 = x.M) ∧
  ∀ old, Ends (scene (rules 4) str (loaded old)) fun a out => ∃ ζ, ∀ e, Holds (scene (rules 4) str (loaded old)) a out e → ∀ x, coinOf e.told = Witness.level ∧
    Live (loaded old) (Joined.Layout.opened e.told) (0 : Fin 238) ∧ ∃ g ∈ (handed ⟨2, keyOn x, fun _ => ζ, 0⟩ (MoulinBlock.Engine.honestPart e)).support,
      ∃ X, Tried g (share str (keyOn x) old ζ 0 (some (trimmed (loaded old) 2 (a 2)))) X
attribute [local irreducible] handed in
theorem values : Values (pathString (box trio {2} 256)) := by
  refine ⟨fun v hv => ?_, fun old v hv => ?_⟩
  · obtain ⟨a, out, m, o, M, -⟩ := padded_run (G := box trio {2} 256) (box_ok trio_ok) (setup_ok trio_ok) made_ok nofun
      (ρ := (rules 4 : MoulinBlock.Engine.Rules G₃)) (r := rowOf .large) (by exact rfl) v hv
    refine ⟨a, out, m, o, fun e he w A => ?_⟩
    have c {j : Fin 3} (h : j ≠ 2) : j ∈ G₃.on 0 \ G₃.C := mem_sdiff.2 ⟨on_eq ▸ mem_univ _, clean h⟩
    have := keyed w he.1 he.2.1 (fun j h => ⟨(he.2.2.1 j (c h)).1, (he.2.2.1 j (c h)).2, he.2.2.2 j (c h)⟩) (M 0 rfl rfl) A
    rwa [mine, Option.bind_some, o 2 (show 2 ∈ G₃.on 0 from on_eq ▸ mem_univ _)]
  · obtain ⟨a, out, m, o, -, M⟩ := padded_run (G := box trio {2} 256) (box_ok trio_ok) (setup_ok trio_ok) (loaded_ok old) nofun
      (ρ := (rules 4 : MoulinBlock.Engine.Rules G₃)) (r := rowOf (‹Params›).size) (by exact rfl) v hv
    refine ⟨a, out, m, o, ?_, fun e he x => ?_⟩
    swap
    · have := tried x he.1 he.2.1 (he.2.2.1 0 (mem_sdiff.2 ⟨in0, clean n02⟩)).1 (M _ 0 old 238 rfl)
      have q : trimmed (loaded old) 2 (a 2) = { a 2 with given := 0 } := if_neg (by show (2 : Fin 3) ∉ (∅ : Finset (Fin 3)); decide)
      rw [share, Option.bind_some, q]
      dsimp only
      rw [o 2 in2]
      exact this
end Block.Active.Bought
