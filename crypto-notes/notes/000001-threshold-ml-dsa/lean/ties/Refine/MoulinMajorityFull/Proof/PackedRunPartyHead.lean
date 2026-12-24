import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.LinkSendDefs
import Refine.MoulinMajorityFull.Proof.LocalArcsGood
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedRunLaws
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.SteerBase
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun.Party
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Common
open Classical
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem served_packed {t : MoulinMajority.Task G} (ht : Packed.Ok t) {y : Bytes} (h : ¬ Bad X.toTables (.inr (.g (label "audit") y))) :
    Audit.Served (X.toTables.call (.g (label "audit") y)) t.audits t.candidates 0 := by
  have hne : label "audit" ≠ label "tie" := by decide
  have hc : X.toTables.call (.g (label "audit") y) = X.toTables.fn (.g (label "audit") y) := by simp [Tables.call, hne]
  have b := Packed.attempts_bounds ht
  rw [hc]
  by_contra hs
  exact h ⟨hne, .inr (.inr (.inr ⟨rfl, t.attempts, t.audits, by omega, b.2, by rw [Packed.audits_packed ht]; omega, hs⟩))⟩
structure Sets (S H : Here G) (y : Landing G) : Prop where
  nu : H.l.ditherSalt = if S.l.n = 1 then y.x.word else S.l.ditherSalt
  audited : H.l.audited = if S.l.n = 2 then y.r.audited else S.l.audited
  audit : S.l.n = 2 → S.l.task.attempts ≠ 0 → let a := X.gOf "audit" [H.l.sid, y.x.word]
    ¬ Bad X.toTables (.inr (.g (label "audit") (encode [H.l.sid, y.x.word]))) ∧
      y.r.audited = (MoulinMajority.audited a S.l.task.audits (List.range S.l.task.candidates) 0).1 ∧ y.r.rows = rowsAt S.l.task a
omit X in
theorem learns_halt' {Y : Tables} {α : Type} {P : α → Prop} (e : Halt) (l : Line) : Learns Y P (halt e) l := by
  intro _ v l' he
  simp [halt] at he
  rw [exec_pure] at he
  simp at he
omit X in
theorem learns_audit {Y : Tables} (c : Prop) [Decidable c] (parts : List Bytes) (s : Here G) (l : Line) :
    Learns Y (fun w : MoulinMajority.Stream × Here G => c → w.1 = Y.call (.g (label "audit") (encode parts)) ∧
      ¬ Bad Y (.inr (.g (label "audit") (encode parts)))) ((if c then gAt "audit" parts else pure 0) >>= fun a => pure (a, s)) l := by
  refine Learns.bind (Q := fun a => c → a = Y.call (.g (label "audit") (encode parts)) ∧ ¬ Bad Y (.inr (.g (label "audit") (encode parts))))
    ?_ fun _ _ h => learns_pure h
  split_ifs with hc
  · intro hg v l' he _
    have e : exec Y (gAt "audit" parts).run l = (.ok (.ok (Y.call (.g (label "audit") (encode parts)))), l) := rfl
    rw [e] at he
    exact ⟨(Except.ok.inj (Exit.ok.inj (Prod.mk.inj he).1)).symm, hg _ List.mem_cons_self (by dsimp only [Risky]; decide)⟩
  · exact learns_pure fun h => (hc h).elim
omit X in
theorem learns_end {Y : Tables} {α : Type} {P : α × Here G → Prop} (lock : Bool) (S : Here G) (l : Line) :
    Learns Y P ((Here.ended lock : Run G α).run S) l := by
  unfold Here.ended
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift, StateT.run_lift]
  split_ifs
  · exact (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => by
      simp only [StateT.run_lift]; exact (learns_halt' (P := fun _ => False) _ _).bind fun _ _ h => h.elim
  · exact (learns_halt' (P := fun _ => False) _ _).bind fun _ _ h => h.elim
set_option maxHeartbeats 800000 in
theorem learns_take (common private' : Bytes) (S : Here G) (l : Line) :
    Learns X.toTables (fun v => Sets S v.2 v.1) ((Here.takeHead common private').run S) l := by
  unfold Here.takeHead
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift]
  repeat' first
    | exact learns_halt' _ _
    | (refine (learns_audit _ _ _ _).bind fun a _ ha => ?_)
    | (exact learns_pure ⟨rfl, rfl, fun hn ht => by
        obtain ⟨e, hb⟩ := ha ⟨hn, ht⟩
        rw [e]
        exact ⟨hb, rfl, rfl⟩⟩)
    | refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
    | split
theorem learns_head (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H : Here G) (l : Line) :
    Learns X.toTables (fun v => ∀ y, v.1 = .done y → Sets H v.2 y) ((Here.sendHead b echo lists spread step).run H) l := by
  unfold Here.sendHead
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift, StateT.run_lift, StateT.run_set]
  refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
  split
  · exact learns_pure fun y h => nomatch h
  · simp only [StateT.run_bind, StateT.run_lift]
    refine Learns.bind (Q := fun a => a.2 = sentRun H b echo lists spread step)
      ((learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => learns_pure rfl) fun got _ hg => ?_
    split
    · exact learns_end _ _ _
    · rw [StateT.run_map, map_eq_pure_bind]
      refine (learns_take _ _ _ _).bind fun w _ hw => learns_pure fun y hy => ?_
      simp only at hy
      cases hy
      rw [hg] at hw
      exact ⟨hw.nu, hw.audited, hw.audit⟩

def tailed (H : Here G) (y : Landing G) : Here G :=
  { H with
    l := { H.l with taken := (fit G.point H.l.task.parties H.l.task.f y.r.list).elim 0 fun z => (List.range H.l.live).countP fun n => (z 0 n).1 = 1 }
    received := H.l.task.receives y.n H.received (H.l.received y.x)
    dither := if y.n = 1 then fun c => (H.seeds.zipIdx.map fun p => ditherOf H.l.task.roundingRow (nth fun j : Fin 8 =>
      X.toTables.call (.g (label "dither") (encode (p.1 :: H.l.dither p.2 ++ [le 2 j]))))).getD c 0 else H.dither
    past := y.r :: H.past }
theorem tail_ends (K : Kem) (y : Landing G) (H : Here G) (l : Line) (h1 : 1 ≤ y.n) (h22 : y.n ≠ 22) :
    EndsR X.toTables (Here.takeTail K y) H l (.ok ((y.r, y.lst), tailed H y)) l := by
  unfold Here.takeTail tailed
  refine endsR_bind_ok (endsR_get H l) ?_
  simp only [show y.n ≠ 0 by omega, h22, false_and, if_false]
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
  by_cases e : y.n = 1
  · simp only [e, if_true]
    refine endsR_bind_ok (endsR_lift (endsP_mapM_quiet (X := X.toTables)
      (fun (p : Bytes × ℕ) => match p with
        | (y', c) => (fun v => ditherOf H.l.task.roundingRow (nth v)) <$> each 8 fun j => gAt "dither" (y' :: H.l.dither c ++ [le 2 j]))
      (fun p => ditherOf H.l.task.roundingRow (nth fun j : Fin 8 =>
        X.toTables.call (.g (label "dither") (encode (p.1 :: H.l.dither p.2 ++ [le 2 j])))))
      H.seeds.zipIdx l fun p _ l' => by
        rcases p with ⟨y', c⟩
        simp only [gAt]
        exact endsP_map (endsP_each 8 (fun j => query (.fn (.g (label "dither") (encode (y' :: H.l.dither c ++ [le 2 j])))))
          (fun j => X.toTables.call (.g (label "dither") (encode (y' :: H.l.dither c ++ [le 2 j])))) l'
          fun i l => endsP_query (ends_fn _ _)) (fun v => ditherOf H.l.task.roundingRow (nth v)))) ?_
    refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
    refine endsR_bind_ok (endsR_set _ _ _) ?_
    exact endsR_pure _ _ _
  · simp only [e, if_false]
    refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
    refine endsR_bind_ok (endsR_lift (endsP_pure _ _)) ?_
    refine endsR_bind_ok (endsR_set _ _ _) ?_
    exact endsR_pure _ _ _
theorem meets_send {T L : Type} {line : L → Line} {c : Result (core.result.Result T End × L)} {b : Message G} {e : Finset (Party G)}
    {li sp : Bool} {st : Step} {H : Here G} {l : Line} {Q : T → L → Landing G → Here G → Prop}
    (h : Meets X.toTables line endKind c ((Here.sendHead b e li sp st).run H) l
      fun r L' v => ∃ d y, r = .Ok d ∧ v.1 = .done y ∧ (1 ≤ y.n ∧ y.n ≠ 22) ∧ Q d L' y v.2) :
    Meets X.toTables line endKind c (((partyRole X.K).oneRound b e li sp st).run H) l fun r L' v => ∃ d y H',
      r = .Ok d ∧ v.1 = .done (y.r, y.lst) ∧ Q d L' y H' ∧ Sets H H' y ∧ v.2 = tailed H' y := by
  have h := meets_learns h (learns_head b e li sp st H l)
  unfold Meets at h ⊢
  intro hg
  rw [send_prog] at hg ⊢
  rw [pointsAsked_bind] at hg
  have hh := h fun z hz => hg z (List.mem_append_left _ hz)
  rw [exec_bind]
  rcases he : exec X.toTables ((Here.sendHead b e li sp st).run H).run l with ⟨(hr | ⟨v, s1⟩) | _ | _, l1⟩ <;>
    simp only [partyRole] at he ⊢ <;> rw [he] at hh ⊢
  · exact hh
  · obtain ⟨t, L', hc, hl, ⟨d, y, rfl, rfl, hn, hQ⟩, hs⟩ := hh
    have ht := (tail_ends X.K y s1 l1 hn.1 hn.2).1
    simp only [Run.prog] at ht
    dsimp only
    rw [exec_map, ht]
    exact ⟨_, L', hc, hl, d, y, s1, rfl, rfl, hQ, hs y rfl, rfl⟩
  · exact hh
  · trivial
theorem sendOn_party (w : Bool) (m : Outgoing G (PartyState G)) (H : Here G) :
    (sendOn (partyRole X.K) w m).run H = ((partyRole X.K).oneRound (m.body H.own) m.echo m.lists m.spread m.step).run H := by
  simp only [sendOn, StateT.run_bind, StateT.run_get, pure_bind]
  conv_rhs => rw [← bind_pure (StateT.run _ H)]
  refine bind_congr fun ⟨y, s⟩ => ?_
  cases y <;> cases w <;> rfl
end Refine.MoulinMajorityFull.PackedRun.Party
