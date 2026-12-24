-- Counterpart under static corruption: `MoulinHelped.Proof.PostReplyB`.
import MoulinHelped.Adaptive.Static.Proof.PostReplyBStep
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {k : ℕ} {f₁ f₂ : First U} {w : World G} {s : U.σ}

def World.LeadsAt (w : World G) (k : ℕ) (I : SessionId G) (a : PrepRun G) (r : Broadcast G) : Prop :=
  (w.drawnAt I 0).index ⟨a.transcript.task, r :: a.transcript.past⟩ = some k
theorem pre_map {β : Type} (ν : PMF (ℕ → Pair)) (g : Table G × (ℕ → Pair) → β) :
    ((unif (Table G)).bind fun T => ν.map fun δ => (T, δ)).map g =
      (unif (Table G)).bind fun T => ν.bind fun δ => PMF.pure (g (T, δ)) := by
  simp only [PMF.map_bind, PMF.map_comp]; rfl
theorem step_law (ν : PMF (ℕ → Pair)) (x : Move G) (F : Table G → (ℕ → Pair) → x.Reply × World G) :
    (((unif (Table G)).bind fun T => ν.bind fun δ => PMF.pure (F T δ, s)).map fun r => (r.1.1, r.1.2, r.2)) =
      (unif (Table G)).bind fun T => ν.bind fun δ => PMF.pure ((F T δ).1, (F T δ).2, s) := by
  simp only [PMF.map_bind, PMF.pure_map]
section
variable (hG : G.Ok) (hw : w.Tidy ρ) {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G} (hc : w.runs[c]? = some a)
  {I : SessionId G} (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I)
include hw hc hI
omit hc in
theorem putRun_dith (T : Table G) (δ : ℕ → Pair) (ω ω' : Draw G) (F : (ℕ → Pair) → PrepRun G)
    (hF : ∀ v, F v = { heard a r p v with wait := (F 0).wait, log := (F 0).log }) (hc : w.runs[c]? = some a) :
    (w.drawnAt I T).putRun k ω' (F (w.dithFor k a (w.LeadsAt k I a r) ω δ)) =
      (w.drawnAt I T).putRun k ω' (F (w.dithFor k a (w.LeadsAt k I a r) ω' δ)) := by
  rw [hF, hF (w.dithFor k a (w.LeadsAt k I a r) ω' δ)]
  unfold World.putRun
  by_cases hd : (w.drawnAt I T).Drew k { heard a r p (w.dithFor k a (w.LeadsAt k I a r) ω δ) with wait := (F 0).wait, log := (F 0).log }
  · have hd' : (w.drawnAt I T).Drew k { heard a r p (w.dithFor k a (w.LeadsAt k I a r) ω' δ) with
        wait := (F 0).wait, log := (F 0).log } := hd
    rw [if_pos hd, if_pos hd']; rfl
  · have hd' : ¬ (w.drawnAt I T).Drew k { heard a r p (w.dithFor k a (w.LeadsAt k I a r) ω' δ) with
        wait := (F 0).wait, log := (F 0).log } := hd
    rw [if_neg hd, if_neg hd', dith_off (L := w.LeadsAt k I a r)
      (X := { heard a r p (w.dithFor k a (w.LeadsAt k I a r) ω δ) with wait := (F 0).wait, log := (F 0).log })
      hw hc hI Iff.rfl rfl rfl T δ ω ω' hd]
theorem fail_law (f : First U) (ω : Draw G) (h : w.hears c r p = some (.inr .fail)) :
    step ρ ((withFirst ρ f).given k ω) (.reply c r p) (w.put k ω, s) = (unif (Table G)).bind fun T => (nuOf a.transcript.task).bind fun δ =>
      PMF.pure (.quiet, { (w.drawnAt I T).put k ω with
        runs := ((w.drawnAt I T).put k ω).runs.set c (heard a r p (w.dithFor k a (w.LeadsAt k I a r) ω δ)) }, s) := by
  simp only [step, run_eq, reply_law (L := w.LeadsAt k I a r) hw f ω hc h hI Iff.rfl s, settle_fail, post_run_pure]
  exact step_law _ _ _
include hG
theorem form_reply_fail (h : w.hears c r p = some (.inr .fail)) : Nonempty (MoveForm ρ U k f₁ f₂ (.reply c r p) w s) := by
  refine ⟨⟨Table G × (ℕ → Pair), (unif (Table G)).bind fun T => (nuOf a.transcript.task).map fun δ => (T, δ), fun _ _ => .quiet,
    fun ω ζ => { w.drawnAt I ζ.1 with
      runs := (w.drawnAt I ζ.1).runs.set c (heard a r p (w.dithFor k a (w.LeadsAt k I a r) ω ζ.2)) },
    fun _ => s, fun ω _ => ?_, fun ζ _ ω ω' _ _ _ _ => ⟨rfl, ?_⟩⟩⟩
  · refine ⟨(fail_law hw hc hI f₁ ω h).trans ?_, (fail_law hw hc hI f₂ ω h).trans ?_⟩ <;> rw [pre_map] <;>
      refine congrArg _ (funext fun T => congrArg _ (funext fun δ => ?_)) <;>
      dsimp only <;>
      rw [put_set (c := c) ω (putRun_fix (L := w.LeadsAt k I a r) (X := heard a r p (w.dithFor k a (w.LeadsAt k I a r) ω δ)) hG hw hc hI Iff.rfl rfl rfl T δ ω rfl)]
  · obtain ⟨T, δ⟩ := ζ
    dsimp only
    rw [put_set' _ (w.drawnAt I T).tags ω', put_set' _ (w.drawnAt I T).tags ω']
    rw [← putRun_dith hw hI T δ ω ω' (heard a r p) (fun v => rfl) hc]
variable {s' : Outgoing G (PartyState G)} {k' : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
omit hG in
theorem fly_law (f : First U) (ω : Draw G) (h : w.hears c r p = some (.inr (.send s' k'))) :
    step ρ ((withFirst ρ f).given k ω) (.reply c r p) (w.put k ω, s) = (unif (Table G)).bind fun T => (nuOf a.transcript.task).bind fun δ =>
      PMF.pure (.sent (s'.body (((w.drawnAt I T).put k ω).own (heard a r p (w.dithFor k a (w.LeadsAt k I a r) ω δ)))),
        ((w.drawnAt I T).put k ω).flown c (heard a r p (w.dithFor k a (w.LeadsAt k I a r) ω δ)) s' k', s) := by
  simp only [step, run_eq, reply_law (L := w.LeadsAt k I a r) hw f ω hc h hI Iff.rfl s, settle_fly, post_run_pure]
  exact step_law _ _ _
end
variable (w k) in
def World.bodyAt (I : SessionId G) (a : PrepRun G) (r : Broadcast G) (p : Private G) (s' : Outgoing G (PartyState G)) (ω : Draw G)
    (ζ : Table G × (ℕ → Pair)) : Message G :=
  s'.body (((w.drawnAt I ζ.1).put k ω).own (heard a r p (w.dithFor k a (w.LeadsAt k I a r) ω ζ.2)))
def sentRun (a : PrepRun G) (r : Broadcast G) (p : Private G) (v : ℕ → Pair) (s' : Outgoing G (PartyState G))
    (k' : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (B : Message G) : PrepRun G :=
  { heard a r p v with wait := some k', log := (s', B) :: a.log }
theorem form_reply_fly (hG : G.Ok) (hw : w.Tidy ρ) {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G}
    (hc : w.runs[c]? = some a) {I : SessionId G} (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I)
    {s' : Outgoing G (PartyState G)} {k' : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (h : w.hears c r p = some (.inr (.send s' k'))) : Nonempty (MoveForm ρ U k f₁ f₂ (.reply c r p) w s) := by
  have hlt : c < w.runs.length := (List.getElem?_eq_some_iff.1 hc).1
  refine ⟨⟨Table G × (ℕ → Pair), (unif (Table G)).bind fun T => (nuOf a.transcript.task).map fun δ => (T, δ),
    fun ω ζ => .sent (w.bodyAt k I a r p s' ω ζ),
    fun ω ζ => { w.drawnAt I ζ.1 with
      runs := (w.drawnAt I ζ.1).runs.set c
        (sentRun a r p (w.dithFor k a (w.LeadsAt k I a r) ω ζ.2) s' k' (w.bodyAt k I a r p s' ω ζ)),
      tags := if a.party ∈ s'.echo then (a.party, ⟨a.transcript.task, r :: a.transcript.past⟩, (w.bodyAt k I a r p s' ω ζ).entry) ::
        (w.drawnAt I ζ.1).tags else (w.drawnAt I ζ.1).tags },
    fun _ => s, fun ω _ => ?_, fun ζ _ ω ω' _ _ _ hS => ?_⟩⟩
  · refine ⟨(fly_law hw hc hI f₁ ω h).trans ?_, (fly_law hw hc hI f₂ ω h).trans ?_⟩ <;> rw [pre_map] <;>
      refine congrArg _ (funext fun T => congrArg _ (funext fun δ => ?_)) <;> dsimp only <;>
      rw [put_set' _ _ ω, putRun_fix (L := w.LeadsAt k I a r)
        (X := sentRun a r p (w.dithFor k a (w.LeadsAt k I a r) ω δ) s' k' (w.bodyAt k I a r p s' ω (T, δ)))
        hG hw hc hI Iff.rfl rfl rfl T δ ω rfl] <;> rfl
  · obtain ⟨T, δ⟩ := ζ
    dsimp only at hS ⊢
    rw [put_set' _ _ ω'] at hS
    have hlt' : c < ((w.drawnAt I T).put k ω').runs.length := by rw [put_length, drawnAt_runs]; exact hlt
    have hb : w.bodyAt k I a r p s' ω' (T, δ) = w.bodyAt k I a r p s' ω (T, δ) := by
      have mem := List.mem_of_getElem? (List.getElem?_set_self hlt' (a := (w.drawnAt I T).putRun k ω'
        (sentRun a r p (w.dithFor k a (w.LeadsAt k I a r) ω δ) s' k' (w.bodyAt k I a r p s' ω (T, δ)))))
      have e := hS _ mem (s', w.bodyAt k I a r p s' ω (T, δ)) (by rw [putRun_log]; exact List.mem_cons_self)
      simp only at e
      rw [e]
      unfold World.bodyAt
      congr 1
      refine (own_tables rfl _).trans (own_parts (by simp [sentRun, heard]) (by simp [sentRun, heard])
        (by simp [sentRun, heard]) (by simp [sentRun, heard]) ?_)
      rw [putRun_own2]
      split_ifs with hd
      · exact (dith_drew (L := w.LeadsAt k I a r) (X := sentRun a r p (w.dithFor k a (w.LeadsAt k I a r) ω δ) s' k' _)
          hG hw hc hI Iff.rfl rfl rfl T δ ω' hd)
      · exact (dith_off (L := w.LeadsAt k I a r) (X := sentRun a r p (w.dithFor k a (w.LeadsAt k I a r) ω δ) s' k' _)
          hw hc hI Iff.rfl rfl rfl T δ ω ω' hd).symm
    refine ⟨congrArg Response.sent hb, ?_⟩
    rw [put_set' _ _ ω', put_set' _ _ ω', hb]
    rw [← putRun_dith hw hI T δ ω ω' (fun v => sentRun a r p v s' k' (w.bodyAt k I a r p s' ω (T, δ))) (fun v => rfl) hc]
theorem form_reply_go (hG : G.Ok) (hw : w.Tidy ρ) {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G}
    {fl : PreCommit G (PrepResult G)} (hc : w.runs[c]? = some a) (h : w.hears c r p = some (.inr fl)) (hf : ∀ κ, fl ≠ .done κ) :
    Nonempty (MoveForm ρ U k f₁ f₂ (.reply c r p) w s) := by
  obtain ⟨I, hI⟩ : ∃ I, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I :=
    Option.isSome_iff_exists.1 (by simp [Transcript.sid])
  cases fl with
  | done κ => exact absurd rfl (hf κ)
  | ask q _ => exact q.elim
  | fail => exact form_reply_fail hG hw hc hI h
  | send s' k' => exact form_reply_fly hG hw hc hI h
end MoulinHelped.Adaptive
