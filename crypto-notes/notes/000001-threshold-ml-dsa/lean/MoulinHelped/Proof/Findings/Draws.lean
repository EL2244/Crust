import MoulinHelped.Proof.Findings.GamePlan
import MoulinHelped.Proof.Soundness.DrawShape
open Common Moulin.Base MoulinMajority
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Moulin.Proof
open Common (mean)
open Moulin.Base (mean_mono mean_add mean_mul mean_sum mean_congr)
open scoped ENNReal
variable {G : Setup}

def afterDraw (w : World G) (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G) (I : SessionId G)
    (K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (T : Table G) : World G :=
  ({ w with tables := (I, T) :: w.tables } : World G).flown c (heard a r p a.own.2) (dealSent a.transcript.task a.party) K
def saidDraw (w : World G) (a : PrepRun G) (r : Broadcast G) (p : Private G) (I : SessionId G) (T : Table G) : Response G :=
  .sent ((dealSent a.transcript.task a.party).body (({ w with tables := (I, T) :: w.tables } : World G).own (heard a r p a.own.2)))

theorem first_reply {w : World G} (hw : w.Sane Task.plan) {c : ℕ} {a : PrepRun G} (hc : w.runs[c]? = some a) (h0 : a.transcript.past = [])
    {r : Broadcast G} {p : Private G} {kk : PreCommit G (PrepResult G)} (hh : w.hears c r p = some (.inr kk)) :
    ∃ K', kk = .send (dealSent a.transcript.task a.party) K' := by
  rcases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
  · simp [World.hears, hc, hy] at hh
  have h' : (if a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
      then (.inl .quiet : Response G ⊕ PreCommit G (PrepResult G)) else y) = .inr kk := by simpa [World.hears, hc, hy] using hh
  have hyk : y = .inr kk := by
    split_ifs at h'
    exact h'
  subst hyk
  obtain ⟨k0, l, hw0, rfl⟩ := Stop.take_inr hy
  obtain ⟨s, hs⟩ := (hw.runs c a hc).wait k0 hw0
  have hg : a.transcript.gots = [] := by simp [Transcript.gots, h0]
  rw [hg, PartySteps.after_nil] at hs
  obtain ⟨K, hK, hK'⟩ := member_first a.transcript.task a.party
  rw [steps, hK] at hs
  cases hs
  exact hK' r l

theorem law_draw_real {g : Oracles} {z : St (later G g)} {c : ℕ} {a : PrepRun G} {r : Broadcast G}
    {p : Private G} {I : SessionId G} {K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hc : z.1.runs[c]? = some a)
    (h0 : a.transcript.past = []) (hh : z.1.hears c r p = some (.inr (.send (dealSent a.transcript.task a.party) K)))
    (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) (hl : z.1.tables.lookup I = none) :
    step Task.plan (realMode G g) (.reply c r p) z = (unif (Table G)).map (fun T =>
      (saidDraw z.1 a r p I T, afterDraw z.1 c a r p I K T, z.2)) := by
  refine Moulin.Base.ext_mean fun f => ?_
  have hD : ¬ Draws a := by simp [Draws, h0]
  simp only [realMode, step, answer_reply Task.plan _ z.1 hc hh, World.drawn, hI, hl, Option.isSome_none, Bool.false_eq_true,
    if_false, if_neg hD, settle_fly, StateT.run_bind, StateT.run_map, StateT.run_pure, mode',
    Moulin.Base.mean_map, Moulin.Base.mean_bind', Moulin.Base.mean_pure', Moulin.Base.mean_map']
  rw [show StateT.run ((later G g).pick (unif (Table G))) z.2 = (unif (Table G)).map (·, z.2) from rfl,
    Moulin.Base.mean_map]
  rfl

def alone (A : PrepRun G) : SessionView G := ⟨A.transcript.task, A.transcript.task.plan, fun j => if j = A.party then A.own else (⟨fun _ => none, 0, ∅⟩, 0)⟩
theorem alone_keyed {A : PrepRun G} {s : Finset (Party G)} (hkey : ∀ j ∈ s \ G.corrupt, j ≠ A.party → A.own.1.named j = none) :
    (alone A).Keyed s s := by
  intro i hi j hj hij
  simp only [alone]
  by_cases hia : i = A.party <;> by_cases hja : j = A.party
  · exact absurd (hia.trans hja.symm) hij
  · subst hia
    simp only [if_neg hja]
    exact ⟨hkey j hj hja, by simp⟩
  · subst hja
    simp only [if_neg hia]
    exact ⟨by simp, hkey i hi hia⟩
  · simp only [if_neg hia, if_neg hja]
    exact ⟨by simp, by simp⟩
theorem own_alone {w : World G} {A : PrepRun G} {I : SessionId G} {T : Table G} (hr : A.transcript.sid = some I)
    (hT : w.tables.lookup I = some T) : w.own A = (alone A).holds T A.party := by
  simp only [World.own, SessionView.holds, alone, hr, Option.bind_some, hT, Option.getD_some, if_true]

theorem shift_draw {w : World G} {c : ℕ} {a : PrepRun G} {r : Broadcast G} {p : Private G} {I : SessionId G}
    {K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (hC : a.party ∈ a.transcript.task.parties \ G.corrupt)
    (hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) (hl : w.tables.lookup I = none)
    (hkey : ∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (heard a r p a.own.2).own.1.named j = none)
    {D : Table G} (hD : Blind a.transcript.task D) (T : Table G) :
    afterDraw w c a r p I K (T + D) = (afterDraw w c a r p I K T).bump I D ∧ saidDraw w a r p I (T + D) = saidDraw w a r p I T := by
  have hown : ∀ T' : Table G, ({ w with tables := (I, T') :: w.tables } : World G).own (heard a r p a.own.2) =
      (alone (heard a r p a.own.2)).holds T' a.party := fun T' =>
    own_alone (A := heard a r p a.own.2) hrid (by simp [List.lookup])
  have hbody := hD _ (alone_keyed (A := heard a r p a.own.2) hkey) T a.party hC
  have htab : w.tables.map (fun y => if y.1 = I then (y.1, y.2 + D) else y) = w.tables := by
    refine (List.map_congr_left fun y hy => if_neg fun e => ?_).trans (List.map_id _)
    exact Stop.lookup_ne_none' (List.mem_map.2 ⟨y, hy, e⟩) hl
  have he : (dealSent a.transcript.task a.party).echo = ∅ := by unfold dealSent; split_ifs <;> rfl
  constructor
  · simp only [afterDraw, World.flown, World.bump, hown, hbody, List.map_cons, htab, if_true]
  · simp only [saidDraw, hown, hbody]

theorem signs_le {t : Task G} (ht : t.Ok) : (Task.plan t).signs ≤ 62716 * 32 := by
  cases t with
  | batch S key K =>
    obtain ⟨-, -, -, -, hK, -⟩ := ht
    show 62716 * K.attempts ≤ _
    omega
  | keygen _ => show 30984 ≤ _; norm_num
  | reshare _ _ _ => show 30984 ≤ _; norm_num

end MoulinHelped.Find
