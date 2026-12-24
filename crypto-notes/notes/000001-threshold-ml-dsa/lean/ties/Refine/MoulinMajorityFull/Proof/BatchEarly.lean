import Refine.MoulinMajorityFull.Proof.BatchEarlyRest
import Refine.MoulinMajorityFull.Proof.BatchEarlyTwo
open Common _root_.Rust MoulinMajority
open moulin_majority_full.batch moulin_majority_full.link.received moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

theorem earlyAfterDeal_err (I : batch.Preparing Self) (c : Params) (tries : Usize) (hub : Option CoordinatorPart)
    (key : Option fips.PublicKey) (count : Usize) (word : wire.Field) (e : End) (x : Self) :
    earlyAfterDeal I c tries hub key count word (.Err e) x = ok (.Err e, x) := by
  simp [earlyAfterDeal, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem early_three {I : batch.Preparing Self} {line : Self → Line} {p : Role G S} {Rel : Self → S → Prop}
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
    (hnu : Received.common ld 3#usize = ok (Std.Array.to_slice nu)) (hnuOf : bytes nu.val = nuOf s) :
    Meets X.toTables line endKind (earlyAfterDeal I c tries hub key count word (.Ok (pts, prog, ld)) x)
      ((earlyP p (Key.makeShows t i)).run s) (line x) (EarlyPost p At t i member DyAt rOf wordOf) :=
  early_round3 hC hcount hword hwthin hsz hmade hx hdealt hhub hnu hnuOf
    fun _ _ _ _ _ _ _ _ _ hF => early_rest3 hC hsz hF

theorem early_meets (I : batch.Preparing Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningIs X.toTables I.openOpenerInst.prepRunningInst line p Rel ridOf taskOf member Flight Out Shown)
    {At : ℕ → Self → S → Prop} {Mid : Received → Self → S → Prop} {t : MoulinMajority.Task G} {i : Party G} {o2 : PartyState G}
    {c : Params} {tries : Usize} {hub : Option CoordinatorPart} {key : Option fips.PublicKey}
    {nuOf : S → Bytes} {DyAt : S → (ℕ → Fq) → Prop} {rOf : S → Broadcast G} {wordOf : S → Vals}
    (hE : EarlyLaws I line p Rel At Mid t i o2 c hub key member ridOf nuOf DyAt rOf wordOf) {x : Self} {s : S}
    (hx : At 2 x s) (ht : taskOf s = t) (htries : tries.val = t.attempts) (hc : ClassReads c (G.params t.committee))
    {S₀ : Finset (Party G)} {kr : KeyInfo} (htb : t = .batch S₀ kr t.attempts) (hK : t.attempts % 4 = 0 ∧ 0 < t.attempts ∧ t.attempts ≤ 32)
    (hs : Small t) (hold : 1 ≤ t.partyList.length) (hbig : 192 * t.partyList.length ≤ Usize.max)
    (hkey : ∀ k ∈ key, ∃ rho A T, PublicKeyIs k rho A T) (hmem : member = true ↔ key = none) :
    Meets X.toTables line endKind (batch.early I x tries c hub key) ((earlyP p (batchShows t i)).run s) (line x)
      (EarlyPost p At t i member DyAt rOf wordOf) := by
  have hrel := hE.rel 2 x s hx
  obtain ⟨cr, hcr, hcrIs⟩ := hI.group x s hrel
  rw [ht] at hcrIs
  obtain ⟨o1, v3, hl, hk⟩ := hE.hashes x s hx
  obtain ⟨⟨count, word, more, data⟩, ef2, hcount, hword, hwthin, hmore, hthin, v4, hdata, hv4⟩ :=
    spec_imp_exists (round2_send_spec I.openOpenerInst.prepRunningInst x hcr hcrIs hs (k_two htb) htries hK.2.2 hold hbig hub hl hk)
  have big := Code.usize_big
  obtain ⟨sz, esz, hsz, hmade⟩ := spec_imp_exists (dealt_batch_spec S₀ kr tries (by have := hK.2.2; omega))
  rw [early_split, ef2, bind_tc_ok]
  simp only [esz, bind_tc_ok]
  rw [Key.makeShows_split]
  rw [htries, ← htb] at hsz
  rw [htries] at hmade
  show Meets X.toTables line endKind (prep.deal I.openOpenerInst.prepRunningInst x sz more data >>= fun z =>
      earlyAfterDeal I c tries hub key count word z.1 z.2)
    ((earlyP p (.send { body := fun o => { deal := fun b => t.plan.entry t i o b } } fun _ _ => Key.makeShows t i)).run s)
    (line x) (EarlyPost p At t i member DyAt rOf wordOf)
  have hown := hE.own x s hx
  refine meets_sendAfter (line₁ := line) (s := { body := fun o => { deal := fun b => t.plan.entry t i o b } })
    (κ := fun _ _ => Key.makeShows t i) (F := fun z => earlyAfterDeal I c tries hub key count word z.1 z.2)
    (Q := fun d L' _ σ' => At 3 L' σ' ∧ ∃ pts0, SizesMade sz pts0 d.2.1 d.1 ∧ (member = true → Key.DealtAt t i (p.own σ') pts0) ∧
      (member = false → (pts0.plain : alloc.vec.Vec field.Fp).val = [] ∧ (pts0.kept : alloc.vec.Vec field.Fp).val = [] ∧
        (pts0.kept_q : alloc.vec.Vec field.Fq).val = []) ∧ ∃ nu : Std.Array U8 64#usize, Received.common d.2.2 3#usize = ok (Std.Array.to_slice nu) ∧ bytes nu.val = nuOf σ')
    ?_ ?_ ?_
  · rw [hown]
    refine meets_weaken (hE.deal x s more data sz o1 v3 v4 hx hsz hmade hmore hthin hdata hl hk hv4) (fun _ _ h => h) ?_
    rintro _ x' ⟨_, σ'⟩ ⟨h3, pts, prog, ld, y, pts0, rfl, hy, hm, hd, hh, nu, hnu, hnuOf⟩
    exact ⟨(pts, prog, ld), y, rfl, hy, h3, pts0, hm, hd, hh, nu, hnu, hnuOf⟩
  · rintro ⟨pts, prog, ld⟩ x' y σ' ⟨h3, pts0, hm, hd, hh, nu, hnu, hnuOf⟩
    exact early_three ⟨hI, hE, ⟨S₀, kr, htb⟩, ⟨hK.1, hK.2.1, hK.2.2, htries⟩, hs, hc, hkey, hmem⟩ hcount hword hwthin hsz hm
      h3 hd hh hnu hnuOf
  · intro e L'
    exact ⟨L', earlyAfterDeal_err I c tries hub key count word e L', rfl⟩
end Refine.MoulinMajorityFull.Batch
