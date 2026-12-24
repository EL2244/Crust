import RobustTables.Proof.Joined.Whole.TrueOwn

/-! # Statements on values that were sent are zero on the true points -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open Holding' Wiring' Alone
open MoulinTables.Wire.Ends (Names)
open RobustTables.Sworn.Exact (on_sums on_keys on_lanes)
namespace Claiming
/-- The points of a party, without the unused second form of kits and coins. -/
def lean (m : Mine F) : Mine F | some (.kit n) => bare (m (some (.kit n))) | some (.coin n) => bare (m (some (.coin n))) | y => m y
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem terms_lean (B : Finset p.Party) (W : Y.firm.Held) (m : Mine F) (o k v chals j) :
    terms (X := Y.firm) B (deskOf W m) o k v chals j = terms (X := Y.firm) B (deskOf W (lean m)) o k v chals j := by
  refine congrArg (gathered j v) (funext fun l => ?_)
  cases l <;> rfl
variable {Z : Setup E J} {ε : ℝ} {a : Under E J} {t : PairKeys Y.firm} {s : Inside E J.toJoint} {L : Book' C C' J} {j : p.Party} {c : Y.firm.Fore ⊕ Y.firm.Aft}
variable (Z a t s L j c) in
/-- The world in which j alone is named, on the sources of a claim. -/
abbrev there (side : Y.firm.Side) (o : Values F.R) : Y.firm.World := let src := L.sources j (.inl c); let W := worldOf Z a t s L src side
  alone C'.1 W.rest.1 (holdings Z.X src W j) j o (fun n => wiresOf a.low (.coinKeys n)) fun n => wiresOf a.low (.kitKeys n)
theorem there_none (k : Own Z a s L) (h : L.dealt ≠ none) (side o) : (there Z a t s L j c side o).named none = s.1.1.home.mine j none := by
  obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 h
  rw [(k.dealt m e).2 j]
  simp only [there, alone, keyAt, worldOf, named, e, Option.getD_some]
  rfl
theorem there_marked (G : Good Z ε) (k : Own Z a s L) {y} (hy : y ∈ (Ledger.sourcesOf c).items) (m : s.1.1.home.held.desk.book.mark j y ≠ none) (side o) :
    (there Z a t s L j c side o).named (some y) = lean (s.1.1.home.mine j) (some y) := by
  obtain ⟨b, e⟩ := marked_eq G k (.inl c) hy rfl m t side
  cases y with
  | attempt n => exact e n rfl
  | kit n => exact (bare_other _ _ _ fun _ z => by cases z).symm.trans b
  | coin n => exact (bare_other _ _ _ fun _ z => by cases z).symm.trans b
theorem there_points {n} (hn : .attempt n ∈ (Ledger.sourcesOf c).items) (side o) : (there Z a t s L j c side o).points n = fun _ => keysAt a L n j := by
  have m := (mem_attempts (L := L) (j := j) (.inl c) n).2 ⟨hn, .inl rfl⟩
  simp only [there, alone, worldOf, named, if_pos m, keysAt]
theorem there_residues (G : Good Z ε) (k : Own Z a s L) (h : L.dealt ≠ none) (side o y) : Residues ((there Z a t s L j c side o).named y) := by
  cases y with
  | some y => exact residues_holdings G.ok.ledger.residues _ _ j y
  | none =>
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 h
    rw [there_none k h, (k.dealt m e).2 j]
    exact ⟨fun i _ => Sworn.WideRow.fill_mem G.ok.ledger.residues ⟨_, rfl⟩ ((k.dealt m e).1 i) _ _, fun _ _ => zero_mem _, fun _ => zero_mem _⟩
/-- The slot of a held kit follows from its name. -/
theorem slot_eq (G : Good Z ε) (k : Own Z a s L) {n} (m : s.1.1.home.held.desk.book.mark j (.kit n) ≠ none) :
    ((L.slots j).at' (some (.kit n))).slot = (s.1.1.home.mine j (some (.kit n))).slot := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (k.marks j _ m).1
  have e := congrArg Named.slot ((k.kept j _ d hd).2.2.2.2.2 _ rfl)
  have h := (at_iff G k hd _).2 rfl
  have name {i} (z : Y.At d.rid d.order.crew i (.kit n)) : n = Y.name d.rid d.order.crew i := by
    rcases z with z | z | z <;> cases z
    rfl
  have h' : ∃ i, n = Y.name d.rid d.order.crew i := ⟨h.choose, name h.choose_spec⟩
  refine Eq.trans ?_ e.symm
  simp only [heldOf, learn, dif_pos h, owned, Log.slots, Front.at', hd, Option.map_some, Option.getD_some, dif_pos h']
  rw [(G.tied.joined.names.names _ _ _ _ _ _ (h'.choose_spec.symm.trans (name h.choose_spec))).2.2]
/-- The terms of a party, read from its own points or from the wires of the sources. -/
theorem terms_eq (G : Good Z ε) (k : Own Z a s L) (dealt : L.dealt ≠ none) {d : Y.firm.Dispute} (h : After.Stands (X := Y.firm) s.1.1.home.held.desk j d.view) (mine ψ side o A) :
    Sworn.termsIn {j} (there Z a t s L j (.inr (.row d mine ψ)) side o) A d j =
      terms {j} (deskOf s.1.1.home.held (s.1.1.home.mine j)) o (After.secs (wiresOf a.low) d.view) d.view d.chals j := by
  have named {y} (e : Names d.view.list y) : (there Z a t s L j (.inr (.row d mine ψ)) side o).named (some y) = lean (s.1.1.home.mine j) (some y) :=
    there_marked G k (Sworn.Bridge.mem_sources.2 e) (h.marked y e) side o
  have first := there_none (t := t) (j := j) (c := .inr (.row d mine ψ)) k dealt side o
  have c₀ : Names d.view.list (.coin d.view.list.coin) := .inl rfl
  rw [terms_lean]
  refine After.gathered_congr j d.view fun l hl => ?_
  rcases After.mem_trail.1 hl with rfl | ⟨n, -, -, rfl⟩
  · simp only [Label.gather, term, named c₀]
    rfl
  · have le := After.upTo_total d.view n
    have at_ {i} (hi : i < (upTo d.view n).total) := Ends.Real.names_at (v := d.view) (i := i) (hi.trans_le (le.trans h.total))
    refine Sworn.Bridge.gather_step (le.trans (h.total.trans h.short)) (named c₀) rfl rfl (fun i hi => named (at_ hi).2) (fun i hi => ?_) (fun _ _ => rfl) fun _ _ => rfl
    have pos : position (upTo d.view n) i = position d.view i := rfl
    simp only [Wire.Setting.masked, Wire.Setting.attempt, Wire.Setting.kit, pos, first, named (at_ hi).1, named (at_ hi).2]
    rfl
end Claiming
open Claiming

theorem trueClaims : TrueClaims := fun p F Y C C' E J _ _ Z ε G c a t s L j S k hj stands e side h hh => by
  simp only [statedOf] at e
  split_ifs at e with told
  obtain rfl := Option.some.inj e
  have rings : F.R.Ok ε := G.tied.joined.fine.ok.rings
  have ok := G.ok.ledger
  refine sound_lone (sound_wider (Sworn.Bridge.inner_nil _ c) ?_)
  have same (o) : (fun r => ((fun y => (h r).1 (.inl (J.old r y)), 0) : (J.Y.accounting C).Held r)) =
      fun r => ((there Z a t s L j c side o).hand {j} J.Y.away J.Y.toWords j r, 0) :=
    funext fun r => congrArg (·, 0) (funext fun y => by rw [hh r]; exact hand_alone rings ..)
  rcases c with (⟨n, K, z, y⟩ | ⟨n, y⟩) | ⟨v, i, c, z, y⟩ | ⟨d, mine, ψ⟩
  · obtain ⟨d, hd, e⟩ := k.own.said j _ told.2
    have m : Item.attempt n ∈ (Ledger.sourcesOf (X := Y.firm) (.inl (.sums n K z y))).items := List.mem_singleton_self _
    rw [same {}]
    refine (on_sums _ j ok n _ y).2 (e.trans ?_)
    rw [there_points m, ← bare_held_eq G k.own (.inl (.inl (.sums n K z y))) m hd t side j]
    rfl
  · obtain ⟨-, e⟩ := k.own.said j _ told.2
    have m : Item.attempt n ∈ (Ledger.sourcesOf (X := Y.firm) (.inl (.keys n y))).items := List.mem_singleton_self _
    rw [same {}]
    refine (on_keys _ j n y).2 (e.trans ?_)
    rw [there_points m]
    exact (keys_own _ j rings ..).symm
  · obtain ⟨b, e⟩ := k.rear.told j _ told.2
    have m : Item.attempt (position v i).attempt ∈ (Ledger.sourcesOf (X := Y.firm) (.inr (.lanes v i c z y))).items := List.mem_singleton_self _
    rw [same (values (Z.key.1, 0) {})]
    refine (on_lanes _ j _ c _ y).2 (Eq.trans e ?_)
    rw [there_none k.own stands.1, there_marked G k.own m b]
    rfl
  · obtain ⟨b, e⟩ := k.rear.told j _ told.2
    rw [same (values (Z.key.1, 0) {})]
    have z := (AnySet.on_row {j} (there Z a t s L j (.inr (.row d mine ψ)) side (values (Z.key.1, 0) {})) j d (latesOf a.low (.inl (.weights d))) mine ψ 0 rings ok
      (there_residues G k.own stands.1 side _) (k.rear.rows j d mine ψ told.2).1).2 (by
      refine Eq.trans ?_ e
      congr 1
      · exact terms_eq G k.own stands.1 b mine ψ side _ 0
      · exact if_pos (List.mem_singleton_self _))
    rw [Sworn.statementOf, Sworn.Bridge.onRow_slot (slot' := fun κ => ((there Z a t s L j (.inr (.row d mine ψ)) side (values (Z.key.1, 0) {})).named (some (.kit κ))).slot)
      fun i hi => ?_]
    · exact z
    · have n := (Ends.Real.names_at (hi.trans_le ((Ends.done_le _).trans b.total))).2
      rw [there_marked G k.own (Sworn.Bridge.mem_sources.2 n) (b.marked _ n), slot_eq G k.own (b.marked _ n)]
      rfl

end RobustTables.Whole.Knit.Hop
