import Refine.MoulinMajorityFull.Proof.BatchEarlyOutIs
import Refine.MoulinMajorityFull.Proof.BatchEarlyRules
import Refine.MoulinMajorityFull.Proof.BatchEarlyThreeMeets
import Refine.MoulinMajorityFull.Proof.CheckProgram
import Refine.MoulinMajorityFull.Proof.OpenFit
open Common _root_.Rust MoulinMajority
open moulin_majority_full.batch moulin_majority_full.link.received moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

def EarlyPost (p : Role G S) (At : ℕ → Self → S → Prop) (t : MoulinMajority.Task G) (i : Party G) (member : Bool)
    (DyAt : S → (ℕ → Fq) → Prop) (rOf : S → Broadcast G) (wordOf : S → Vals) :
    core.result.Result (program.Program × dealt.Points × batch.Outputs) End → Self →
      Last (MoulinMajority.Outputs Affine × List OpenedRelation × ℕ × Broadcast G) × S → Prop :=
  fun r x' v => At 11 x' v.2 ∧ match v.1 with
    | .done (out, seen, n, r3) => n = 11 ∧ rOf v.2 = r3 ∧ ∃ prog pts outs, r = .Ok (prog, pts, outs) ∧
        (∃ m : Prog, Prog.Is prog m ∧ m.Closed ∧ m.products = t.plan.products) ∧
        (member = true → Check.Left t.plan t i (p.own v.2) pts ∧ Check.Ready t.plan t i seen (p.own v.2) prog) ∧
        ∃ dyv, DyAt v.2 dyv ∧ OutputsIs t i outs out r3 (wordOf v.2) (fun τ k => dyv (2816 * candidateOf t r3 τ + k))
          (if member then some (p.own v.2) else none)
    | .last _ => False

structure ThreeFacts (I : batch.Preparing Self) (p : Role G S) (At : ℕ → Self → S → Prop) (t : MoulinMajority.Task G) (i : Party G)
    (member : Bool) (ridOf nuOf : S → Bytes) (DyAt : S → (ℕ → Fq) → Prop) (rOf : S → Broadcast G) (o : PartyState G)
    (sz : dealt.Sizes) (pts0 pts : dealt.Points) (prog : program.Program) (count : Usize)
    (x : Self) (s : S) (r3 : Broadcast G) (ld3 : Received) (c4 : program.Program) (a2 nu : Std.Array U8 64#usize)
    (cx mw : program.Wires) : Prop where
  hat4 : At 4 x s
  hown : p.own s = o
  hr : rOf s = r3
  hcut : ∀ n, t.plan.signs ≤ n → (r3.sum n).1 = 0
  hrid : I.openOpenerInst.prepRunningInst.rid x = ok a2 ∧ bytes a2.val = ridOf s
  hnu : bytes nu.val = nuOf s
  hmade : SizesMade sz pts0 prog pts
  hdealt : member = true → Key.DealtAt t i o pts0
  hhub : member = false → (pts0.plain : alloc.vec.Vec field.Fp).val = [] ∧ (pts0.kept : alloc.vec.Vec field.Fp).val = [] ∧
    (pts0.kept_q : alloc.vec.Vec field.Fq).val = [] ∧ ∀ n, (t.plan.points t i o false n).1 = 0
  hcount : count.val = 5632 * t.attempts
  hprog : let M := startOf sz pts0 (Key.ptsG t i o)
    Prog.Is c4 ((afterTakes M count.val).land (landedSums t.plan.signs r3)) ∧
    IsW c4 cx (M.take true count.val).1 ∧
    IsW c4 mw ((M.take true count.val).2.take true 2816).1
  hdr : ∃ dr : Slice U8, Received.common ld3 3#usize = ok dr ∧
    Audit.Served (X.gOf "audit" [ridOf s, bytes dr.val]) t.audits t.candidates 0 ∧
    r3.audited = (MoulinMajority.audited (X.gOf "audit" [ridOf s, bytes dr.val]) t.audits (List.range t.candidates) 0).1 ∧
    r3.rows = rowsOf (X.gOf "audit" [ridOf s, bytes dr.val]) t
  hdy : ∃ hd dyv, Received.impl.held ld3 2#usize = ok hd ∧ DyAt s dyv ∧
    batch.early_loop0 { start := 0#usize, «end» := Slice.len hd } hd (alloc.vec.Vec.new field.Fq)
      ⦃ dy => Audit.Tab Audit.IsQ dy.val (if member then 0 else 5632 * t.attempts) dyv ⦄
structure EarlyCtx (I : batch.Preparing Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (At : ℕ → Self → S → Prop) (Mid : Received → Self → S → Prop) (t : MoulinMajority.Task G) (i : Party G) (o2 : PartyState G)
    (c : Params) (tries : Usize) (hub : Option CoordinatorPart) (key : Option fips.PublicKey)
    (nuOf : S → Bytes) (DyAt : S → (ℕ → Fq) → Prop) (rOf : S → Broadcast G) (wordOf : S → Vals) : Prop where
  hI : RunningIs X.toTables I.openOpenerInst.prepRunningInst line p Rel ridOf taskOf member Flight Out Shown
  hE : EarlyLaws I line p Rel At Mid t i o2 c hub key member ridOf nuOf DyAt rOf wordOf
  hbatch : ∃ S₀ kr, t = .batch S₀ kr t.attempts
  htries : t.attempts % 4 = 0 ∧ 0 < t.attempts ∧ t.attempts ≤ 32 ∧ tries.val = t.attempts
  hsmall : Small t
  hcls : ClassReads c (G.params t.committee)
  hkey : ∀ k ∈ key, ∃ rho A T, PublicKeyIs k rho A T
  hmem : member = true ↔ key = none

theorem earlyAfterThree_err (I : batch.Preparing Self) (c : Params) (f0 : Usize) (tries : Usize) (hub : Option CoordinatorPart)
    (key : Option fips.PublicKey) (a2 nu : Std.Array U8 64#usize) (cx mw : program.Wires) (pts : dealt.Points) (e : End)
    (x : Self) (c4 : program.Program) :
    earlyAfterThree I c f0 tries hub key a2 nu cx mw pts (.Err e) x c4 = ok (.Err e, x) := by
  simp [earlyAfterThree, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem early_round3 {I : batch.Preparing Self} {line : Self → Line} {p : Role G S} {Rel : Self → S → Prop}
    {ridOf : S → Bytes} {taskOf : S → MoulinMajority.Task G} {member : Bool}
    {Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop}
    {Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop} {Shown : program.Program → S → Bytes → Prop}
    {At : ℕ → Self → S → Prop} {Mid : Received → Self → S → Prop} {t : MoulinMajority.Task G} {i : Party G} {o2 : PartyState G}
    {c : Params} {tries : Usize} {hub : Option CoordinatorPart} {key : Option fips.PublicKey}
    {nuOf : S → Bytes} {DyAt : S → (ℕ → Fq) → Prop} {rOf : S → Broadcast G} {wordOf : S → Vals}
    (hC : EarlyCtx I line p Rel ridOf taskOf member Flight Out Shown At Mid t i o2 c tries hub key nuOf DyAt rOf wordOf)
    {count : Usize} (hcount : count.val = 5632 * t.attempts) {word : wire.Field} (hword : ∀ n kept, FieldIs t n kept word (.word 64))
    (hwthin : word.other_entry.val.length ≤ 4) {sz : dealt.Sizes} (hsz : SizesIs sz t.plan) {pts pts0 : dealt.Points}
    {prog : program.Program} (hmade : SizesMade sz pts0 prog pts) {ld : Received} {x : Self} {s : S}
    (hx : At 3 x s) (hdealt : member = true → Key.DealtAt t i (p.own s) pts0)
    (hhub : member = false → (pts0.plain : alloc.vec.Vec field.Fp).val = [] ∧ (pts0.kept : alloc.vec.Vec field.Fp).val = [] ∧
      (pts0.kept_q : alloc.vec.Vec field.Fq).val = []) {nu : Std.Array U8 64#usize}
    (hnu : Received.common ld 3#usize = ok (Std.Array.to_slice nu)) (hnuOf : bytes nu.val = nuOf s)
    (hok : ∀ x' s' r3 ld3 c4 a2 nu' cx mw, ThreeFacts I p At t i member ridOf nuOf DyAt rOf (p.own s) sz pts0 pts prog count
      x' s' r3 ld3 c4 a2 nu' cx mw →
      Meets X.toTables line endKind (earlyAfterThree I c (fOf t) tries hub key a2 nu' cx mw pts (.Ok ld3) x' c4)
        ((earlyP p (Key.rest3 t i r3)).run s') (line x') (EarlyPost p At t i member DyAt rOf wordOf)) :
    Meets X.toTables line endKind (earlyAfterDeal I c tries hub key count word (.Ok (pts, prog, ld)) x)
      ((earlyP p (Key.makeShows t i)).run s) (line x) (EarlyPost p At t i member DyAt rOf wordOf) := by
  obtain ⟨hI, hE, ⟨S₀, kr, htb⟩, ⟨h4, h0, h32, htr⟩, hsmall, hcls, hkey, hmem⟩ := hC
  have hrel := hE.rel 3 x s hx
  obtain ⟨a2, hrid, hvb⟩ := hI.sid x s hrel
  obtain ⟨cr, hcr, hcrIs⟩ := hE.quorum3 x s hx
  set o := p.own s with ho
  set M := startOf sz pts0 (Key.ptsG t i o) with hMdef
  have hM : Prog.Is prog M := start_is hmade _
  have hsz' := hsz
  rw [htb] at hsz'
  obtain ⟨ht0, hroom, hland, hwait⟩ := three_ready hsz' pts0 (Key.ptsG t i o)
  rw [← htb] at hwait
  obtain ⟨o1, v6, hl, hf6⟩ := hE.fieldOf x s a2 nu sz pts0 prog pts count hx hsz hmade hdealt hrid hnuOf hcount
  obtain ⟨cx, mw, c3, more, data, v7, heq, hv7, hdata, hmore, hthin, hc3, hcx, hmw, hext⟩ :=
    round3_spec (t := t) I c tries hub key hcr hcrIs (k_two htb) hrid hnu hl hf6 hcount (hword 2 true) hwthin hM
      (by rw [hcount]; exact hroom)
  rw [heq, Key.makeShows_send]
  have hpts : Key.DealtAt t i o pts0 ∨ (pts0.plain : alloc.vec.Vec field.Fp).val = [] := by
    cases hm : member
    · exact .inr (hhub hm).1
    · exact .inl (hdealt hm)
  have hbody := three_body htb hsz hpts
  have hfol : member = true → i ∈ t.dealers → (afterTakes M count.val).follows = false := by
    intro hm hd
    have hp := (hdealt hm).2.2
    rw [if_pos hd] at hp
    have hne : (pts0.plain : alloc.vec.Vec field.Fp).val ≠ [] := by
      intro e; rw [e] at hp; have := hp.1.1; rw [htb] at this; simp only [Plan.count, List.length_nil, Bool.false_eq_true, if_false] at this; omega
    simp only [afterTakes, hMdef, startOf, if_neg hne]
    simp [Prog.take, Prog.start]
  have hw' : (afterTakes M count.val).waiting = t.plan.signs := by rw [hcount, hwait]
  have hb := hE.beside3 x s c3 (afterTakes M count.val) more data a2 nu pts count o1 v6 v7 sz pts0 prog hx hsz hmade hdealt hc3 hfol
    (by rw [hcount]; exact hland) hw' hmore hthin hdata hrid hnuOf hcount hl hf6 hv7
  have e : (Key.sent3 t i).body (p.own s) =
      { sum := (showBody t i (p.own s) 3 (afterTakes M count.val)).sum, toCoordinator := t.plan.roundingMessage t i (p.own s) } := by
    simp only [Key.sent3]; rw [hcount, ← ho, hbody]
  refine meets_sendAfter (line₁ := fun z : Self × program.Program => line z.1) (s := Key.sent3 t i)
    (κ := fun r _ => Key.rest3 t i r) (F := fun z => earlyAfterThree I c (fOf t) tries hub key a2 nu cx mw pts z.1 z.2.1 z.2.2)
    (Q := fun d L' y σ' => ThreeFacts I p At t i member ridOf nuOf DyAt rOf o sz pts0 pts prog count L'.1 σ' y.1 d L'.2
      a2 nu cx mw) ?_ ?_ ?_
  · rw [e]
    refine meets_weaken hb (fun _ _ h => h) ?_
    rintro r z v ⟨h4', ld3, y, rfl, hy, hland', hext', hown', hnu', hrid', hr', hcut', hdr, hdy⟩
    refine ⟨ld3, y, rfl, hy, ?_⟩
    obtain ⟨r', hr'', hvb'⟩ := hI.sid z.1 v.2 (hE.rel 4 _ _ h4')
    have ha : r' = a2 := Aeneas.Std.Array.ext _ _ (bytes_injective (hvb'.trans (hrid'.trans hvb.symm)))
    subst ha
    exact ⟨h4', hown', hr'.symm, hcut', ⟨hr'', hvb'⟩, hnu'.symm ▸ hnuOf, hmade, hdealt,
      fun hm => ⟨(hhub hm).1, (hhub hm).2.1, (hhub hm).2.2, fun n => hE.ownPlain hm x s n hx⟩, hcount,
      ⟨by rw [← hw']; exact hland', hcx.ext hext', hmw.ext hext'⟩, hdr, hdy⟩
  · intro d L' y σ' hF
    exact hok L'.1 σ' y.1 d L'.2 a2 nu cx mw hF
  · intro e L'
    exact ⟨L'.1, earlyAfterThree_err I c _ tries hub key a2 nu cx mw pts e L'.1 L'.2, rfl⟩

end Refine.MoulinMajorityFull.Batch
