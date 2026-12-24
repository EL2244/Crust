import Selection.Proof.Threshold.Mean
import Selection.Proof.Threshold.Votes
/-! Behind callers that follow the rules, single use holds on every run. -/
namespace Selection.Thr
open Faest Protocol
open Faest.Prog hiding pure bind
variable {G : Protocol} {α : Type} {F : G.S.Functions} {f : Prf G} {K : Keys G} {rule : Sid G → Duty G} {pk : G.S.PK} {w : G.S.Key}

theorem sim_locally {σ : Type} {h : Handler G.Api G.PrfSig σ} (hh : ∀ q s, h (.fn q) s = .query (.fn q) fun a => .pure (a, s))
    (p : Prog G.S.All α) (s) :
    (p.lift (S := G.S.All) fun q => ask (S := G.Api) (.fn q)).simulate h s = (G.call p).bind fun a => .pure (a, s) :=
  simulate_forward' (O := G.S.All) (g' := fun q => ask (S := G.PrfSig) (.fn q)) (fun q => by rw [simulate_ask (S := G.Api), hh]; rfl) p

/-- The request meets the condition of its rule on quorums. -/
def Allowed (rule : Rule G) (sid : Sid G) (Q : G.Quorum) : Prop :=
  match rule with
  | .log => True
  | .fixed Q₀ => Q = Q₀
  | .large => sid.signers.length + G.t ≤ 2 * (G.members Q).length

theorem approves_iff {r : Rule G} {records sid i Q Y} : G.approves r records sid i Q Y = true ↔
    Allowed r sid Q ∧ ∀ e ∈ records, e.1 = sid → (r = .log ∨ e.2.1 = i) → e.2.2 = Y := by
  cases r <;> simp [approves, Allowed, and_comm] <;> grind

structure Kept (F : G.S.Functions) (rule : Sid G → Duty G) (pk : G.S.PK) (records : G.Records) (votes : List (Vote G)) : Prop where
  votes : ∀ v ∈ votes, G.isQuorum v.sid v.Q = true ∧ v.digest = digestOf F pk v.msg ∧ (v.sid, v.party, v.digest) ∈ records ∧
    Allowed (rule v.sid).rule v.sid v.Q
  records : ∀ e ∈ records, ∀ e' ∈ records, e.1 = e'.1 → ((rule e'.1).rule = .log ∨ e.2.1 = e'.2.1) → e.2.2 = e'.2.2

theorem Kept.singleUse (hc : G.corrupt.length < G.t) {records votes} (h : Kept F rule pk records votes) :
    G.singleUse votes = true := by
  refine singleUse_iff.2 fun u hu v hv cu cv e => ?_
  obtain ⟨qu, du, ru, au⟩ := h.votes u hu
  obtain ⟨qv, dv, rv, av⟩ := h.votes v hv
  by_cases hl : (rule v.sid).rule = .log
  · exact h.records _ ru _ rv e (.inl hl)
  rw [quorum_iff] at qu qv
  obtain ⟨i, iu, iv, hi⟩ : ∃ i ∈ G.members u.Q, i ∈ G.members v.Q ∧ i ∉ G.corrupt := by
    rw [e] at au qu
    cases hr : (rule v.sid).rule with
    | log => exact absurd hr hl
    | fixed Q =>
      simp only [hr, Allowed] at au av
      rw [au, ← av]
      exact meet (members_nodup _) (members_nodup _) (fun _ => id) (fun _ => id) (by omega)
    | large =>
      simp only [hr, Allowed] at au av
      exact meet (members_nodup _) (members_nodup _) qu.2 qv.2 (by omega)
  obtain ⟨a, ha, sa, -, ma, pa⟩ := complete_iff.1 cu i iu hi
  obtain ⟨b, hb, sb, -, mb, pb⟩ := complete_iff.1 cv i iv hi
  obtain ⟨-, da, ra, -⟩ := h.votes a ha
  obtain ⟨-, db, rb, -⟩ := h.votes b hb
  have := h.records _ ra _ rb (sa.trans (e.trans sb.symm)) (.inr (pa.trans pb.symm))
  rw [du, dv, ← ma, ← mb, ← da, ← db]; exact this

/-- The signers behind their callers. -/
def guarded (rule : Sid G → Duty G) (pk : G.S.PK) (w : G.S.Key) : Handler G.Api G.PrfSig (G.Records × State G) :=
  comp (S := G.Api) (S' := G.Api) (G.callers rule pk) (G.oracles pk w)

theorem comp_round1 (hG : G.Valid) (sid i Q msg known records s) {P} :
    Sure F f K P (guarded rule pk w (.round1 sid i Q msg known) (records, s)) ↔
      if G.approves (rule sid).rule records sid i Q (digestOf F pk msg) then
        Sure F f K (fun r => P (r.1, (if (rule sid).early || r.1.isSome then (sid, i, digestOf F pk msg) :: records else records), r.2)) (G.oracles pk w (.round1 sid i Q msg known) s)
      else P (none, records, s) := by
  simp only [guarded, comp, callers, bind_eq, pure_eq, simulate_bind, sim_locally (h := G.oracles pk w) fun _ _ => rfl, sure_bind,
    sure_digest hG, sure_pure]
  split
  · simp only [simulate_query, simulate_pure, sure_bind, sure_pure]
  · exact Iff.rfl

theorem guarded_other {q : Call G} (hq : q.isRound1 = false) (records s) :
    guarded rule pk w q (records, s) = (G.oracles pk w q s).bind fun x => .pure (x.1, records, x.2) := by
  cases q with
  | round1 => cases hq
  | _ => exact bind_assoc' ..

theorem kept_step (hG : G.Valid) (q : Call G) (s : G.Records × State G) (h : Kept F rule pk s.1 s.2.votes) :
    Sure F f K (fun r => Kept F rule pk r.2.1 r.2.2.votes) (guarded rule pk w q s) := by
  obtain ⟨records, s⟩ := s
  cases q with
  | round1 sid i Q msg known =>
    rw [comp_round1 hG]
    split
    · next ok =>
      obtain ⟨ha, hr⟩ := approves_iff.1 ok
      have h' : Kept F rule pk ((sid, i, digestOf F pk msg) :: records) s.votes := by
        refine ⟨fun v hv => let ⟨a, b, c, d⟩ := h.votes v hv; ⟨a, b, List.mem_cons_of_mem _ c, d⟩, fun e he e' he' => ?_⟩
        rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
        · exact fun _ _ => rfl
        · exact fun a b => (hr e' he' a.symm (b.imp (fun x => (congrArg (fun s => (rule s).rule) a).trans x) Eq.symm)).symm
        · exact hr e he
        · exact h.records e he e' he'
      simp only [oracles, bind_eq, pure_eq]
      have refused : Kept F rule pk (if (rule sid).early || (none : Option G.Word).isSome then (sid, i, digestOf F pk msg) :: records
          else records) s.votes := by split <;> assumption
      split; · exact refused
      split; · exact refused
      next hq =>
      simp only [sure_bind, sure_digest hG]
      refine sure_all fun _ => sure_pure.2 ?_
      simp only [Option.isSome_some, Bool.or_true, ite_true]
      refine ⟨List.forall_mem_cons.2 ⟨⟨?_, rfl, List.mem_cons_self, ha⟩, h'.votes⟩, h'.records⟩
      exact Classical.byContradiction fun e => hq (.inr (.inr e))
    · exact h
  | fn q => exact h
  | _ =>
    rw [guarded_other rfl]
    refine sure_bind.2 ?_
    simp only [oracles, bind_eq, pure_eq]
    repeat' first
      | with_reducible exact sure_pure.2 (sure_pure.2 h)
      | (with_reducible refine sure_bind.2 (sure_all fun _ => ?_))
      | split

theorem sure_singleUse (hG : G.Valid) (hc : G.corrupt.length < G.t) (A : G.Forger) :
    Sure F f K (fun o => G.singleUse o.2.2.votes = true) (G.play (G.behind rule A)) := by
  simp only [play, behind, bind_eq, pure_eq, simulate_bind, simulate_simulate, simulate_pure, sure_bind, sure_pure]
  refine sure_all fun kp => ?_
  exact (sure_simulate (I := fun s : G.Records × State G => Kept F rule kp.1 s.1 s.2.votes) (kept_step hG) _
    (s := ([], {})) ⟨nofun, nofun⟩).mono fun r h => h.singleUse hc

theorem ex_game (A : G.Forger) (U) : ex F (G.game f A) U = ex F (G.withPrf f (G.play A)) fun o => ex F (G.wins o) U := by
  simp only [game, experiment, ex_withPrf, bind_eq, X_bind, X_call F (passes_real f)]

end Selection.Thr

namespace Selection.Protocol
open Faest Selection.Thr
open Faest.Prog hiding pure bind

theorem rulesGiveSingleUse : RulesGiveSingleUse := fun G hG hc rule F f A => by
  have h := fun K => sure_singleUse (F := F) (f := f) (K := K) (rule := rule) hG hc A
  refine ⟨?_, ?_⟩
  · simp only [probWith_eq, bind_eq, pure_eq, ex_bind, ex_pure]
    rw [ex_congr_sure h (V := fun _ => 0) fun o e => by simp [e, ind], ex_const]
  · simp only [probWith_eq, bind_eq, ex_bind, ex_game]
    exact ex_congr_sure h fun o e => by simp only [wins, bind_eq, pure_eq, ex_bind, ex_pure, e, Bool.and_true]

end Selection.Protocol
