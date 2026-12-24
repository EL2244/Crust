import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.BatchRules
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyShareCommittee
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkK1Setup
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.PackedShapeCommitted
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.QuorumOf
import Refine.MoulinMajorityFull.Proof.WireReaders
import MoulinMajority.Proof.PostPlan
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Classical Shared.Games Moulin.Proof
variable {G : Setup} {S L T γ β : Type} {X : Tables} {line : L → Line}

theorem meets_send_head_tail {p : Role G S} {c : Aeneas.Std.Result (core.result.Result T End × L)}
    {s : Outgoing G (PartyState G)} {κ : Broadcast G → (Party G → Vals) → PreCommit G β} {σ : S} {l : Line} {Q : T → L → Landing G → S → Prop}
    {R : core.result.Result γ End → L → Last β × S → Prop}
    {Kc : core.result.Result T End × L → Aeneas.Std.Result (core.result.Result γ End × L)}
    (h : Meets X line endKind c ((p.head (s.body (p.own σ)) s.echo s.lists s.spread s.step).run σ) l
      fun r L' v => ∃ d y, r = .Ok d ∧ v.1 = .done y ∧ Q d L' y v.2)
    (hok : ∀ d L' y σ', Q d L' y σ' → Meets X line endKind (Kc (.Ok d, L'))
      ((p.tail y).run σ' >>= fun w => (p.after s.echo s.lists s.spread).run w.2 >>= fun u =>
        (earlyP p (κ w.1.1 w.1.2)).run u.2) (line L') R)
    (herr : ∀ e L', Kc (.Err e, L') = Aeneas.Std.Result.ok (.Err e, L')) :
    Meets X line endKind (c >>= Kc) ((earlyP p (.send s κ)).run σ) l R := by
  simp only [earlyP, Role.oneRound, StateT.run_bind, StateT.run_get, pure_bind, LawfulMonad.bind_assoc]
  refine meets_bind_fun (K := Kc) h ?_ ?_
  · rintro _ L' ⟨_, σ'⟩ ⟨d, y, rfl, rfl, hQ⟩
    have hm := hok d L' y σ' hQ
    simpa [StateT.run_map, LawfulMonad.bind_assoc] using hm
  · intro r L' h he
    obtain ⟨e, rfl⟩ := endKind_err he
    refine ⟨_, herr e L', ?_⟩
    cases e with
    | Failed x => cases x <;> exact he
    | _ => exact he

theorem draws_fresh_reads {s : hash.Stream} {g : MoulinMajority.Stream} (h : ReadsAt s g 0) :
    engine.DrawKey.fresh s ⦃ key => Rust.bytes (show alloc.vec.Vec U8 from key).val = g.read 0 64 ⦄ := by
  unfold engine.DrawKey.fresh
  step as ⟨v, hv, hl⟩
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, Std.lift,
    alloc.vec.Vec.deref_mut]
  have hsl : (v.slice : Slice U8).val.length = 64 := by rw [← hl]; rfl
  refine spec_bind (h.fill _ (by rw [hsl]; norm_num)) fun r hr => ?_
  obtain ⟨s', o⟩ := r
  rw [hsl] at hr
  exact (spec_ok _).2 hr.1
def tail22State (X : Tables) (y : Landing G) (H : Here G) (z : Bytes) : Here G :=
  { H with
    l := { H.l with taken := (fit G.point H.l.task.parties H.l.task.f y.r.list).elim 0 fun v =>
      (List.range H.l.live).countP fun n => (v 0 n).1 = 1 }
    wide := wideOf fun j : Fin 4 => X.call (.g (label "draw") (encode [(X.source z).read 0 64, text "wide", le 2 j]))
    past := y.r :: H.past }

def keyEmpty (X : Tables) (z : Bytes) : Bool :=
  decide (((X.source z).read 0 64).take 32 = List.replicate 32 0 ∨ ((X.source z).read 0 64).drop 32 = List.replicate 32 0)

theorem tail22_ends (K : Kem) {ρ : ℕ} (y : Landing G) (H : Here G) (hn : y.n = 22) (hk : H.l.task = .keygen ρ)
    {l l1 l2 : Line} {z : Bytes} (h1 : l.fresh 3 = (some (.fresh (some z)), l1))
    (h2 : l1.filled (keyEmpty X z) = (some (.sound true), l2)) :
    EndsR X (Here.takeTail K y) H l (.ok ((y.r, y.lst), tail22State X y H z)) l2 := by
  unfold Here.takeTail
  simp only [hn, show (22 : ℕ) ≠ 0 by decide, show (22 : ℕ) ≠ 1 by decide, false_and, if_false, true_and]
  refine endsR_bind_ok (endsR_get _ _) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (a := wideOf fun j : Fin 4 => X.call (.g (label "draw") (encode [(X.source z).read 0 64, text "wide", le 2 j])))
    (l₁ := l2) (endsR_lift ?_) ?_
  · rw [if_pos (by rw [hk])]
    refine endsP_bind_ok (endsP_query (ends_fresh h1)) ?_
    simp only [Option.map_some]
    refine endsP_bind_ok (endsP_query (ends_filled h2)) ?_
    simp only [if_true]
    exact endsP_map (endsP_each 4 (fun j : Fin 4 => gAt "draw" [(X.source z).read 0 64, text "wide", le 2 j])
      (fun j : Fin 4 => X.call (.g (label "draw") (encode [(X.source z).read 0 64, text "wide", le 2 j]))) l2
      fun i l => endsP_query (ends_fn _ l)) _
  · rw [show H.l.task.receives 22 H.received (H.l.received y.x) = H.received by rw [hk]; rfl]
    refine endsR_bind_ok (endsR_set _ _ _) ?_
    exact endsR_pure _ _ _

theorem tail22_none (K : Kem) {ρ : ℕ} (y : Landing G) (H : Here G) (hn : y.n = 22) (hk : H.l.task = .keygen ρ)
    {l l1 : Line} (h1 : l.fresh 3 = (some (.fresh none), l1)) :
    EndsR X (Here.takeTail K y) H l (.error .source) l1 := by
  unfold Here.takeTail
  simp only [hn, show (22 : ℕ) ≠ 0 by decide, show (22 : ℕ) ≠ 1 by decide, false_and, if_false, true_and]
  refine endsR_bind_ok (endsR_get _ _) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_err (endsR_lift_err ?_)
  rw [if_pos (by rw [hk])]
  refine endsP_bind_ok (endsP_query (ends_fresh h1)) ?_
  exact endsP_halt _ _

theorem tail22_unsound (K : Kem) {ρ : ℕ} (y : Landing G) (H : Here G) (hn : y.n = 22) (hk : H.l.task = .keygen ρ)
    {l l1 l2 : Line} {z : Bytes} (h1 : l.fresh 3 = (some (.fresh (some z)), l1))
    (h2 : l1.filled (keyEmpty X z) = (some (.sound false), l2)) :
    EndsR X (Here.takeTail K y) H l (.error .source) l2 := by
  unfold Here.takeTail
  simp only [hn, show (22 : ℕ) ≠ 0 by decide, show (22 : ℕ) ≠ 1 by decide, false_and, if_false, true_and]
  refine endsR_bind_ok (endsR_get _ _) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_err (endsR_lift_err ?_)
  rw [if_pos (by rw [hk])]
  refine endsP_bind_ok (endsP_query (ends_fresh h1)) ?_
  simp only [Option.map_some]
  refine endsP_bind_ok (endsP_query (ends_filled h2)) ?_
  simp only [Bool.false_eq_true, if_false]
  exact endsP_halt _ _

theorem tail22_stop_fresh (K : Kem) {ρ : ℕ} (y : Landing G) (H : Here G) (hn : y.n = 22) (hk : H.l.task = .keygen ρ)
    {l l1 : Line} {a : Option Answer} (h1 : l.fresh 3 = (a, l1)) (ha : ∀ y, a ≠ some (.fresh y)) :
    exec X (Run.prog (Here.takeTail K y) H) l = (.stop, l1) := by
  unfold Here.takeTail
  simp only [hn, show (22 : ℕ) ≠ 0 by decide, show (22 : ℕ) ≠ 1 by decide, false_and, if_false, true_and]
  rw [exec_run_bind, (endsR_get (X := X) H l).1]
  simp only
  rw [exec_run_bind, (endsR_lift (X := X) (H := H) (endsP_pure H l)).1]
  simp only
  rw [exec_run_bind, (endsR_lift (X := X) (H := H) (endsP_pure ([] : List (Party G × PairStreams × PairStreams)) l)).1]
  simp only
  rw [exec_run_bind, (endsR_lift (X := X) (H := H) (endsP_pure ([] : List Pair) l)).1]
  simp only
  rw [exec_run_bind, run_lift, if_pos (by rw [hk])]
  rw [exec_map_stop X _ _ l l1 ?_]
  rw [exec_prg_bind, exec_query_fresh_stop X l l1 a h1 ha]

theorem exec_query_filled_stop (e : Bool) (L0 L1 : Line) (a : Option Answer) (h1 : L0.filled e = (a, L1))
    (ha : ∀ b, a ≠ some (.sound b)) : exec X (query (Query.filled e) : Prg _).run L0 = (.stop, L1) := by
  show exec X (Except.ok <$> call (Query.filled e)) L0 = _
  rw [exec_map]
  rcases a with _ | ⟨_⟩ <;> simp_all [call, exec]

theorem tail22_stop_filled (K : Kem) {ρ : ℕ} (y : Landing G) (H : Here G) (hn : y.n = 22) (hk : H.l.task = .keygen ρ)
    {l l1 l2 : Line} {z : Bytes} {a : Option Answer} (h1 : l.fresh 3 = (some (.fresh (some z)), l1))
    (h2 : l1.filled (keyEmpty X z) = (a, l2)) (ha : ∀ b, a ≠ some (.sound b)) :
    exec X (Run.prog (Here.takeTail K y) H) l = (.stop, l2) := by
  unfold Here.takeTail
  simp only [hn, show (22 : ℕ) ≠ 0 by decide, show (22 : ℕ) ≠ 1 by decide, false_and, if_false, true_and]
  rw [exec_run_bind, (endsR_get (X := X) H l).1]
  simp only
  rw [exec_run_bind, (endsR_lift (X := X) (H := H) (endsP_pure H l)).1]
  simp only
  rw [exec_run_bind, (endsR_lift (X := X) (H := H) (endsP_pure ([] : List (Party G × PairStreams × PairStreams)) l)).1]
  simp only
  rw [exec_run_bind, (endsR_lift (X := X) (H := H) (endsP_pure ([] : List Pair) l)).1]
  simp only
  rw [exec_run_bind, run_lift, if_pos (by rw [hk])]
  rw [exec_map_stop X _ _ l l2 ?_]
  rw [exec_prg_bind, (endsP_query (X := X) (ends_fresh h1)).1]
  simp only [Option.map_some]
  have e := exec_query_filled_stop (X := X) (keyEmpty X z) l1 l2 a h2 ha
  unfold keyEmpty at e
  rw [exec_prg_bind, e]

end Refine.MoulinMajorityFull
