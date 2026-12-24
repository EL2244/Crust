import Refine.MoulinMajorityFull.Proof.OpenLand
import Refine.MoulinMajorityFull.Proof.ReshareLate
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
open Common MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full
open Moulin.Engine (nth)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {S L : Type}

omit X in
theorem landsLate_after {Self : Type} {X : Tables} {I : prep.Running Self} {line : Self → Line}
    {Rel : Self → S → Prop} {ridOf : S → Bytes} {taskOf : S → MoulinMajority.Task G} {member : Bool}
    {Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec Aeneas.Std.U8) → S → Message G →
      Finset (Party G) → Bool → Bool → Step → Prop}
    {Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop}
    {p : Role G S} {keep : OutputShares}
    (hI : RunningCore X I line p Rel ridOf taskOf member Flight Out) {x : Self} {σ : S}
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec Aeneas.Std.U8)} (s : Outgoing G OutputShares)
    (hR : Rel x σ) (hF : Flight fs dt σ (s.body keep) s.echo s.lists s.spread s.step)
    (hq : ∀ l' s' y, exec X ((p.head (s.body keep) s.echo s.lists s.spread s.step).run σ).run (line x) =
      (.ok (.ok (.done y, s')), l') → p.Quiet Rel y s')
    (ha : ∀ s', ∃ s'', (p.after s.echo s.lists s.spread).run s' = pure ((), s'') ∧ ∀ x', Rel x' s' → Rel x' s'') :
    LandsLate p keep line X (I.carry x fs dt) s σ (line x)
      (fun ld x' r l σ' => Rel x' σ' ∧ ∃ y s'', Out fs ld s'' y ∧ r = y.r ∧ l = y.lst) := by
  have hc := pts_carry_send_core hI hR hF hq
  unfold LandsLate lateRound
  rw [StateT.run_bind]
  have e : I.carry x fs dt = I.carry x fs dt >>= fun z => ok (z.1, z.2) := (bind_pure _).symm
  rw [e]
  refine meets_bind (k := fun r L' => ok (r, L')) hc ?_ fun r L' h he => ⟨r, rfl, he⟩
  rintro _ x' ⟨_, σ'⟩ ⟨hR', ld, y, s'', rfl, rfl, hO⟩
  obtain ⟨σ'', hσ, hkeep⟩ := ha σ'
  simp only [StateT.run_bind, hσ, pure_bind, StateT.run_pure]
  exact meets_pure rfl rfl ⟨ld, _, rfl, rfl, hkeep x' hR', y, s'', hO, rfl, rfl⟩

variable {F Self : Type} {m : ℕ} [Fact m.Prime]
variable (OpI : open.Opens F) (L : Laws OpI.fieldScalarInst m) (I : open.Opener Self) (line : Self → Line)
  (p : Role G S) (Rel : Self → S → Prop) (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
  (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool → Step → Prop)
  (Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop)

theorem open_list_named_meets (hI : RunningCore X.toTables I.prepRunningInst line p Rel ridOf taskOf member Flight Out)
    (h : Half m) {t : MoulinMajority.Task G} {i : Party G} {cr : quorum.Quorum} (hO : PartyIs I cr t (fun q => ∃ σ, Rel q σ))
    (hmis : ∀ q (rows : Slice F) (first : Usize) s', Rel q s' → I.misfits OpI q rows first ⦃ q' => Rel q' s' ∧ line q' = line q ⦄)
    (hafter : ∀ e li sp (s' : S), ∃ s'', (p.after e li sp).run s' = pure ((), s'') ∧ ∀ x', Rel x' s' → Rel x' s'')
    {x : Self} {s : S} (hx : Rel x s) {keep : OutputShares} {serve : (y : Ask) → StateT S Prg y.Ans}
    {xv : OutputShares → Vals} {step : Step} (nm : wire.Name) (more : alloc.vec.Vec U8) (points : secret.Secret (alloc.vec.Vec F)) (count : Usize)
    (hF : ∀ fs dt, FormedAfter OpI nm more count points fs dt →
      Flight fs dt s { entry := fun _ => if i ∈ t.parties then xv keep else 0 } t.parties (i ∈ t.parties) false step)
    (hq : ∀ fs dt l' s' y, FormedAfter OpI nm more count points fs dt →
      exec X.toTables ((p.head { entry := fun _ => if i ∈ t.parties then xv keep else 0 } t.parties (i ∈ t.parties) false step).run s).run
        (line x) = (.ok (.ok (.done y, s')), l') → p.Quiet Rel y s')
    (hv : ∀ fs dt ld s' y, FormedAfter OpI nm more count points fs dt → Out fs ld s' y →
      (∀ j n, h.other (y.lst j n)) ∧ (∀ j n, count.val ≤ n → y.lst j n = 0) ∧
      ∀ q : Usize, q.val < t.partyList.length → ∀ out : alloc.vec.Vec F, Goods L out.val → out.val.length + count.val ≤ Usize.max →
        open.append_entry OpI.fieldScalarInst out ld cr 0#usize 0#usize q ⦃ r => ∃ l, r.val = out.val ++ l ∧ Goods L l ∧
          l.map L.val = rowAt h t y q.val count.val ⦄)
    {b : U32} (hB : OpI.fieldScalarInst.BITS = ok b) (hb : b.val ≤ 64) (hpts : Goods L points.val)
    (hfp : points.val.length * b.val ≤ Usize.max)
    (hc : count.val * t.partyList.length < 2 ^ 32) (hm : count.val * t.partyList.length * t.partyList.length ≤ Usize.max) :
    Meets X.toTables line endKind (open.list_named OpI I x nm more points count) ((lateP p keep serve (openChecked t i xv step)).run s) (line x)
      fun r x' v => Rel x' v.2 ∧ ∃ vals y, r = .Ok vals ∧ v.1 = .done y ∧ Goods L vals.val ∧
        vals.val.map L.val = halfRow h y count.val  := by
  obtain ⟨e, he, -⟩ := spec_imp_exists (Bits.write_values_spec L hB hb (alloc.vec.Vec.deref points)
    (by simpa [open_deref_val, Goods] using hpts) (by simpa [open_deref_val] using hfp))
  obtain ⟨v, hv0⟩ : ∃ v, wire.Vector.of OpI.fieldScalarInst count = ok v := by
    unfold wire.Vector.of; rw [hB, bind_tc_ok]
    obtain ⟨mm, hmm, -⟩ := spec_imp_exists L.modulus; rw [hmm, bind_tc_ok]; exact ⟨_, rfl⟩
  unfold open.list_named
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, he, hv0, core.mem.drop, Std.lift]
  obtain ⟨f, hf0, hk2, -⟩ := spec_imp_exists (field_of_spec (wire.Route.Echo nm) (alloc.slice.Slice.into_vec (Array.make 1#usize [v] (by simp)).to_slice))
  obtain ⟨_, hf1, rfl⟩ := spec_imp_exists (field_named_after_spec f more hk2)
  rw [hf0, bind_tc_ok, hf1, bind_tc_ok]
  have hformed : FormedAfter OpI nm more count points
      (alloc.slice.Slice.into_vec (Array.make 1#usize [{ f with named := more }] (by simp)).to_slice)
      (alloc.slice.Slice.into_vec (Array.make 1#usize [e] (by simp)).to_slice) := by
    refine ⟨v, f, e, hv0, ?_, he, rfl, rfl⟩
    rw [← hf0]; congr 1
  have hland := landsLate_after (keep := keep) hI
    (Outgoing.mk (fun o => { entry := fun _ => if i ∈ t.parties then xv o else 0 }) t.parties (decide (i ∈ t.parties)) false step) hx (hF _ _ hformed) (fun l' s' y => hq _ _ l' s' y hformed)
    (fun s' => hafter _ _ _ s')
  have hO' := hO
  have hf1 := f_lt_olds hO.task
  refine meets_round_late hland ?_ ?_
  · rintro d L' r l σ' ⟨hR', y, s'', hOut, rfl, rfl⟩
    obtain ⟨hz, hcz, hE⟩ := hv _ _ d s'' y hformed hOut
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, PartySteps.bind, Function.comp]
    have hlist := open_listed_spec OpI I L (fun q => Rel q σ' ∧ line q = line L') (hO.mono fun q hq => ⟨σ', hq.1⟩)
      (fun q rows first hq' => spec_mono (hmis q rows first σ' hq'.1) fun q' hq'' => ⟨hq''.1, hq''.2.trans hq'.2⟩)
      L' ⟨hR', rfl⟩ d 0#usize 0#usize (fun k => rowAt h t y k count.val)
      (fun q hq out hout hroom => by
        have := hE q hq out hout (by simpa [rowAt, List.getElem?_eq_getElem hq, halfRow_length] using hroom)
        exact this)
      ⟨count.val, fun k hk => by simp [rowAt, List.getElem?_eq_getElem hk, halfRow_length]⟩
      (by rw [range_flatMap_rowAt, rowsOf_length]; omega)
      (by rw [range_flatMap_rowAt, rowsOf_length]; exact hm)
    rw [range_flatMap_rowAt] at hlist
    obtain ⟨⟨res, L''⟩, heq, hpost, hinv⟩ := spec_imp_exists hlist
    rw [heq]
    have hnone := land_none h hO.ok hO.task hz hcz
    cases hfit : fit G.point t.parties t.f y.lst with
    | none =>
      have hp : (lateP p keep serve (do let c ← fitted t.parties t.f y.lst; pure (c 0))).run σ' =
          (lateP p keep serve (PartySteps.fail : PostCommit G Vals)).run σ' := by
        simp only [fitted, hfit, Option.elim]; rfl
      rw [hp, show (lateP p keep serve (PartySteps.fail : PostCommit G Vals)).run σ' = (halt .fail : Prg _) from rfl]
      cases res with
      | Ok v =>
        exact absurd (hnone.1 hpost.1) (by simp [hfit])
      | Err e =>
        obtain ⟨-, rfl⟩ := hpost
        exact meets_halt rfl hinv.2 (by simp [endKind])
    | some c =>
      have hp : (lateP p keep serve (do let c ← fitted t.parties t.f y.lst; pure (c 0))).run σ' =
          (lateP p keep serve (PartySteps.done (c 0) : PostCommit G Vals)).run σ' := by
        simp only [fitted, hfit, Option.elim]; rfl
      rw [hp, show (lateP p keep serve (PartySteps.done (c 0) : PostCommit G Vals)).run σ' = (pure (Last.done (c 0), σ') : Prg _) from rfl]
      cases res with
      | Ok v =>
        obtain ⟨-, hgv, hval⟩ := hpost
        exact meets_pure rfl hinv.2 ⟨hinv.1, v, c 0, rfl, rfl, hgv, by rw [hval, land_values h hO.ok hO.task hz hfit]⟩
      | Err e =>
        exact absurd (hnone.2 (by simp [hfit])) hpost.1
  · intro e L'
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.MoulinMajorityFull
