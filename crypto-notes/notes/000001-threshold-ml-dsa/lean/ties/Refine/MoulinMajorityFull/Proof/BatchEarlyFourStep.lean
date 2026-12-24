import Refine.MoulinMajorityFull.Proof.BatchEarlyFourAudit
import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.KeyRunOnRoundsGen
open Common
open moulin_majority_full.field.Fq.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
open Refine.MoulinMajorityFull.Audit (Tab IsQ DrawnIs)
variable {G : Setup} {Self S β : Type}

theorem earlyP_send_after (p : Role G S) (s : Outgoing G (PartyState G)) (κ : Broadcast G → (Party G → Vals) → PreCommit G β) (σ : S) :
    (earlyP p (.send s κ)).run σ = (p.oneRound (s.body (p.own σ)) s.echo s.lists s.spread s.step).run σ >>= fun v =>
      match v.1 with
      | .last m => pure (.last m, v.2)
      | .done (r, l) => (p.after s.echo s.lists s.spread).run v.2 >>= fun w => (earlyP p (κ r l)).run w.2 := by
  simp only [earlyP, StateT.run_bind, StateT.run_get, pure_bind]
  congr 1
  funext v
  rcases v with ⟨_ | ⟨r, l⟩, σ'⟩ <;> simp [StateT.run_bind, StateT.run_pure]
variable [X : MoulinMajority.Rust.Ext]

theorem round4_meets {I : batch.Preparing Self} {line : Self → Line} {p : Role G S} {At : ℕ → Self → S → Prop}
    {Mid : link.received.Received → Self → S → Prop} {t : MoulinMajority.Task G} {i : Party G} {cls : params.Params}
    {key : Option fips.PublicKey} {hub : Option batch.CoordinatorPart} {ridOf nuOf : S → Bytes} {DyAt : S → (ℕ → Fq) → Prop}
    {dyLen : ℕ} {rOf : S → Broadcast G} {wordOf : S → Vals} {tries : Usize} {member : Bool}
    (hB : Beside4Law I.openOpenerInst.prepRunningInst line p At Mid t i member cls key ridOf nuOf DyAt dyLen rOf wordOf)
    (hAu : Audit4Law I line p At Mid t cls hub nuOf DyAt dyLen rOf wordOf)
    {x : Self} {s : S} (hx : At 4 x s) {r3 : Broadcast G} (hr3 : r3 = rOf s) {c7 : program.Program} {m : Prog}
    {more : alloc.vec.Vec wire.Field} {data : alloc.vec.Vec (alloc.vec.Vec U8)} {drawn : audit.Drawn}
    {dy : alloc.vec.Vec field.Fq} {dyv : ℕ → Fq} {pts : dealt.Points} {o2 : Option link.Link}
    {d7 : alloc.vec.Vec (alloc.vec.Vec U8)} {images : alloc.vec.Vec field.Fq} {v9 : alloc.vec.Vec U8}
    (hd : DrawnIs drawn t r3.audited r3.rows) (hdyv : DyAt s dyv) (hdy : Audit.Tab IsQ dy.val dyLen dyv)
    (hc7 : Prog.Is c7 m) (hfol : member = true → i ∈ t.dealers → m.follows = false) (hland : m.landed = m.values.length)
    (hwait : m.waiting = 3136 * t.attempts)
    (hmore : List.Forall₂ (FieldIs t 3 false) more.val
      [.octets (t.rounders.sort (· ≤ ·)), .toCoordinator t.partyList [(false, 40), (true, 40)], .image (1536 * t.attempts)])
    (hthin : ThinFields more) (hl : I.openOpenerInst.prepRunningInst.link x = ok o2)
    (he : batch.entries_of o2 drawn cls pts = ok d7) (hd7 : d7.val.length = 2) (hi : imagesCode key dy drawn = ok images)
    (hv9 : wire.write_values Moulin_majority_fullFieldScalar (alloc.vec.Vec.deref images) = ok v9)
    (hdata : data.val = d7.val ++ [v9]) {a2 a3 : Std.Array U8 64#usize} (hnu : Rust.bytes a3.val = nuOf s)
    (hridMid : ∀ ld x' s', Mid ld x' s' → ridOf s' = ridOf s → I.openOpenerInst.prepRunningInst.rid x' = ok a2)
    (hcls : ClassReads cls (G.params t.committee)) {lw mw : program.Wires} {circ : batch.Circuit}
    {sz : dealt.Sizes} {pts0 : dealt.Points} {c0 : program.Program} (hszI : SizesIs sz t.plan) (hmd : SizesMade sz pts0 c0 pts)
    (hdl : member = true → Key.DealtAt t i (p.own s) pts0)
    {s4 : Outgoing G (PartyState G)} (hs4 : s4.echo = ∅ ∧ s4.lists = false ∧ s4.spread = false ∧ s4.step = .other)
    (hb4 : member = true → s4.body (p.own s) = body4 t i (p.own s) r3 m)
    {κ4 : Broadcast G → (Party G → Vals) → PreCommit G β}
    {Rf : core.result.Result (program.Program × dealt.Points × batch.Outputs) End → Self → Last β × S → Prop}
    (hok : ∀ x' s' (c8 : program.Program) (r4 : Broadcast G) (l4 : Party G → Vals) val2, At 5 x' s' → p.own s' = p.own s →
      Prog.Is c8 (m.land (landedSums m.waiting r4)) → Ext c7 c8 → wordOf s' = r4.word → DyAt s' dyv → rOf s' = rOf s →
      link.received.Received.values Moulin_majority_fullFieldScalar val2 3#usize
        ⦃ w => Audit.Tab IsQ w.val (1536 * t.attempts) (fun j => (r4.word j).2) ⦄ →
      Meets X.toTables line endKind (earlyAfterAudit I cls tries drawn dy lw circ mw pts val2 x' c8)
        ((earlyP p (κ4 r4 l4)).run s') (line x') Rf) :
    Meets X.toTables line endKind
      (prep.reveal_beside I.openOpenerInst.prepRunningInst x c7 more data >>= fun z =>
        earlyAfterFour I cls (fOf t) tries hub drawn a2 a3 dy lw circ mw pts z.1 z.2.1 z.2.2)
      ((earlyP p (.send s4 κ4)).run s) (line x) Rf := by
  rw [earlyP_send_after]
  obtain ⟨e1, e2, e3, e4⟩ := hs4
  rw [e1, e2, e3, e4]
  have hm := hB x s r3 c7 m more data drawn dy dyv pts o2 d7 images v9 sz pts0 c0 (s4.body (p.own s)) hx hszI hmd hdl hb4 hr3
    hd hdyv hdy hc7 hfol hland hwait hmore hthin hl he hd7 hi hv9 hdata
  refine meets_bind_gen hm ?_ ?_
  · rintro r ⟨x3, c8⟩ ⟨v1, σ'⟩ ⟨ld4, y, rfl, hv, hMid, his, hext, hown, hw, hrid, hnu', hdy', hr', hvals⟩
    simp only at hv hMid his hext hown hw hrid hnu' hdy' hr' hvals
    subst hv
    simp only
    rw [earlyAfterFour_ok]
    have hAm := hAu x3 σ' a2 a3 drawn (alloc.vec.Vec.deref dy) dyv ld4 hMid (hridMid ld4 x3 σ' hMid hrid)
      (hnu.trans hnu'.symm) (by rw [hr', ← hr3]; exact hd) hdy' (by simpa using hdy) hcls
    refine meets_bind_gen hAm ?_ ?_
    · rintro r5 x4 ⟨u, σ''⟩ ⟨h5, rfl, hown', hw', hdy'', hr''⟩
      simp only at h5 hown' hw' hdy'' hr''
      exact hok x4 σ'' c8 y.1 y.2 ld4 h5 (hown'.trans hown) his hext (hw'.trans hw) hdy'' (hr''.trans hr') hvals
    · intro r5 x4 h hkind
      obtain ⟨err, rfl⟩ := endKind_err hkind
      refine ⟨_, x4, rfl, rfl, ?_⟩
      cases err with
      | Failed z => cases z <;> exact hkind
      | _ => exact hkind
  · intro r L h hkind
    obtain ⟨err, rfl⟩ := endKind_err hkind
    refine ⟨_, L.1, earlyAfterFour_err I cls _ tries hub drawn a2 a3 dy lw circ mw pts err L.1 L.2, rfl, ?_⟩
    cases err with
    | Failed z => cases z <;> exact hkind
    | _ => exact hkind
end Refine.MoulinMajorityFull.Batch
