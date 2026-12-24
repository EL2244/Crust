-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.DrawShape`.
import MoulinMajority.Adaptive.Static.Proof.Packed.StopPlan
import MoulinMajority.Adaptive.Static.Proof.Soundness.RarePlan
import MoulinMajority.Adaptive.Static.Proof.Soundness.SameBase
import MoulinMajority.Adaptive.Static.Proof.Soundness.StayFix
import MoulinMajority.Adaptive.Static.Proof.Soundness.StayGrow
import MoulinMajority.Adaptive.Static.Proof.Soundness.StayMate
open Common Moulin.Base MoulinMajority.Adaptive.Packed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Moulin.Proof
open Common (mean)
open scoped ENNReal
variable {G : Setup}

variable (ρ : Task G → Plan)
def Stop.DrawShape (U : Above G) (aim : Aim G) (k : ℕ) (x : Move G) (z : World G × U.σ) : Prop :=
  (∀ r ∈ (Stop.host ρ U aim x z).support, ¬ ∃ I, r.2.1.ridAt k = some I) ∨
  ∃ (I : SessionId G) (said : Table G → x.Reply) (W : Table G → World G),
    Stop.host ρ U aim x z = (unif (Table G)).map (fun T => (said T, W T, z.2)) ∧ I.1.Ok ∧
    (∀ T, (W T).ridAt k = some I ∧ ((W T).tables.lookup I).isSome ∧ ∀ v a, ¬ (W T).Lister ρ I v a) ∧
    (I.1.receivers ≠ ∅ ∨ (∀ T, (W T).DeadAt I) ∨ (I.1.slots = 0 ∧ ∀ shift, Stop.ShiftOk I.1 false shift → ∀ (δ : Vals) T,
      W (T + shift δ) = (W T).bump I (shift δ) ∧ said (T + shift δ) = said T) ∨
      I.1.slots ≠ 0 ∧ ∀ shift, Halt.KeptShift I.1 shift → ∀ v e, Halt.Hidden I.1 v e → ∀ T,
        W (T + shift e) = (W T).bump I (shift e) ∧ said (T + shift e) = said T)
variable {ρ}
theorem Stop.settle_tables (μ : Mode G Id) (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) :
    (w.settle μ c a p).2.tables = w.tables := by
  cases p with
  | done κ =>
    rw [settle_done]
    rcases h : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none _ _ h]; rfl
    · rw [pass_eq _ _ h]
      simp only [World.firstAt]
      split_ifs <;> rfl
  | send s k => rw [settle_fly]; rfl
  | fail => rw [settle_fail]; rfl
  | ask x k => exact x.elim
theorem Stop.moves_tables {w : World G} {x : Move G} {y : x.Reply × World G} (h : Moves ρ w x y) :
    y.2.tables = w.tables ∨ ∃ c r p a kk I T, x = .reply c r p ∧ w.runs[c]? = some a ∧ w.hears c r p = some (.inr kk) ∧
      (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I ∧ w.tables.lookup I = none ∧ y.2.tables = (I, T) :: w.tables := by
  obtain ⟨μ, rfl⟩ := h
  cases x with
  | start j t =>
    left
    rw [answer_start]
    show (if w.Starts j t (μ.takes t j) then (Response.sent {}, w.begun ρ j t) else (.quiet, w)).2.tables = w.tables
    split_ifs <;> rfl
  | abort c =>
    left
    rw [answer_stop]
    show (match w.runs[c]? with | none => ((Response.quiet : Response G), w) | some a => (_, _)).2.tables = w.tables
    rcases w.runs[c]? with _ | a <;> rfl
  | look => exact .inl rfl
  | online z => exact .inl rfl
  | reply c r p =>
    rcases hh : w.hears c r p with _ | (s | kk)
    · exact .inl (by rw [answer_reply_none ρ μ w hh]; rfl)
    · obtain ⟨a, ha⟩ : ∃ a, w.runs[c]? = some a := by
        rcases e : w.runs[c]? with _ | a
        · simp [World.hears, e] at hh
        · exact ⟨a, rfl⟩
      exact .inl (by rw [answer_reply_word ρ μ w ha hh]; rfl)
    · obtain ⟨a, ha⟩ : ∃ a, w.runs[c]? = some a := by
        rcases e : w.runs[c]? with _ | a
        · simp [World.hears, e] at hh
        · exact ⟨a, rfl⟩
      rw [answer_reply ρ μ w ha hh]
      rcases hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · left
        simp only [World.drawn, hI]
        exact Stop.settle_tables μ w c _ kk
      · by_cases hl : (w.tables.lookup I).isSome
        · left
          simp only [World.drawn, hI, if_pos hl]
          exact Stop.settle_tables μ w c _ kk
        · right
          refine ⟨c, r, p, a, kk, I, μ.table w, rfl, ha, hh, hI, Option.not_isSome_iff_eq_none.1 hl, ?_⟩
          simp only [World.drawn, hI, if_neg hl]
          exact Stop.settle_tables μ { w with tables := (I, μ.table w) :: w.tables } c _ kk

variable {ρ : Task G → Plan} {w : World G}
theorem Stop.member_first (P : Plan) (t : Task G) (i : Party G) (hk : t.slots = 0) : ∃ K, P.party t i = .send {} K ∧ ∀ r l, ∃ K',
    K r l = .send { body := fun o => { deal := fun b => P.entry t i o b } } K' :=
  ⟨_, rfl, fun _ _ => by simp only [PartySteps.bind, if_neg (not_not.2 hk)]; exact ⟨_, rfl⟩⟩
theorem Stop.member_packed (P : Plan) (t : Task G) (i : Party G) (hk : t.slots ≠ 0) : ∃ K, P.party t i = .send {} K ∧ ∀ r l, ∃ K',
    K r l = .send { body := fun o => { deal := fun b => entry t i o b, toCoordinator := toldCovers t i o } } K' :=
  ⟨_, rfl, fun _ _ => by simp only [PartySteps.bind, if_pos hk]; exact ⟨_, rfl⟩⟩
theorem Stop.first_step (hw : w.Sane ρ) {c : ℕ} {a : PrepRun G} (hc : w.runs[c]? = some a) (h0 : a.transcript.past = [])
    {r : Broadcast G} {p : Private G} {kk : PreCommit G (PrepResult G)} (hh : w.hears c r p = some (.inr kk)) {s' : Outgoing G (PartyState G)}
    (h : ∃ K, (ρ a.transcript.task).party a.transcript.task a.party = .send {} K ∧ ∀ r l, ∃ K', K r l = .send s' K') : ∃ K', kk = .send s' K' := by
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
  obtain ⟨K, hK, hK'⟩ := h
  rw [steps, hK] at hs
  cases hs
  exact hK' r l
theorem Stop.first_reply (hw : w.Sane ρ) {c : ℕ} {a : PrepRun G} (hc : w.runs[c]? = some a) (h0 : a.transcript.past = [])
    {r : Broadcast G} {p : Private G} {kk : PreCommit G (PrepResult G)} (hh : w.hears c r p = some (.inr kk)) (hk : a.transcript.task.slots = 0) :
    ∃ K', kk = .send { body := fun o => { deal := fun b => (ρ a.transcript.task).entry a.transcript.task a.party o b } } K' :=
  Stop.first_step hw hc h0 hh (Stop.member_first _ _ _ hk)

def Stop.afterDraw (w : World G) (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G) (I : SessionId G) (K : Broadcast G →
    (Party G → Vals) → PreCommit G (PrepResult G)) (T : Table G) : World G :=
  ({ w with tables := (I, T) :: w.tables } : World G).flown c (MoulinMajority.Adaptive.heard a r p a.own.2)
    { body := fun o => { deal := fun b => (ρ a.transcript.task).entry a.transcript.task a.party o b } } K
def Stop.saidDraw (w : World G) (a : PrepRun G) (r : Broadcast G) (p : Private G) (I : SessionId G) (T : Table G) : Response G :=
  .sent { deal := fun b => (ρ a.transcript.task).entry a.transcript.task a.party (({ w with tables := (I, T) :: w.tables } : World G).own
    (MoulinMajority.Adaptive.heard a r p a.own.2)) b }
theorem Stop.law_first {U : Above G} {aim : Aim G} {z : World G × U.σ} {c : ℕ} {a : PrepRun G} {r : Broadcast G}
    {p : Private G} {I : SessionId G} {s : Outgoing G (PartyState G)} {K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (hc : z.1.runs[c]? = some a) (h0 : a.transcript.past = []) (hh : z.1.hears c r p = some (.inr (.send s K)))
    (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) (hl : z.1.tables.lookup I = none) :
    Stop.host ρ U aim (.reply c r p) z = (unif (Table G)).map (fun T =>
      let W : World G := { z.1 with tables := (I, T) :: z.1.tables }; let a' := MoulinMajority.Adaptive.heard a r p a.own.2
      (Response.sent (s.body (W.own a')), W.flown c a' s K, z.2)) := by
  refine ext_mean fun g => ?_
  have hD : ¬ MoulinMajority.Adaptive.Draws a := by simp [MoulinMajority.Adaptive.Draws, h0]
  simp only [Stop.host, step, answer_reply ρ _ z.1 hc hh, World.drawn, hI, hl, Option.isSome_none, Bool.false_eq_true,
    if_false, if_neg hD, settle_fly, StateT.run_bind, StateT.run_map, StateT.run_pure, mode',
    mean_map, mean_bind', mean_pure', mean_map']
  rw [show StateT.run (U.pick (unif (Table G))) z.2 = (unif (Table G)).map (·, z.2) from rfl,
    mean_map]

theorem Stop.ridAt_top {w : World G} {J : SessionId G × Table G} {l : List (SessionId G × Table G)} (h : w.tables = J :: l) :
    w.ridAt l.length = some J.1 := by
  simp [World.ridAt, h, List.reverse_cons]
theorem Stop.ridAt_none_le {w : World G} {k : ℕ} (h : w.ridAt k = none) : w.tables.length ≤ k := by
  simp only [World.ridAt, Option.map_eq_none_iff, List.getElem?_eq_none_iff, List.length_reverse] at h
  exact h
theorem Stop.ridAt_some_lt {w : World G} {k : ℕ} {I : SessionId G} (h : w.ridAt k = some I) : k < w.tables.length := by
  by_contra hk
  have : w.ridAt k = none := by
    simp only [World.ridAt, Option.map_eq_none_iff, List.getElem?_eq_none_iff, List.length_reverse]
    omega
  rw [this] at h
  cases h
theorem Stop.lookup_ne_none' {V : Type} {l : List (SessionId G × V)} {I : SessionId G} (h : I ∈ l.map (·.1)) : l.lookup I ≠ none := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    obtain ⟨J, v⟩ := y
    by_cases e : I = J
    · subst e; simp [List.lookup]
    · simp only [List.map_cons, List.mem_cons, e, false_or] at h
      have hb : (I == J) = false := by simpa using e
      simp only [List.lookup, hb]
      exact ih h
theorem Stop.no_lister_draw (hz : w.Sane ρ) {c : ℕ} {a : PrepRun G} {r : Broadcast G} {p : Private G} {I : SessionId G}
    {s : Outgoing G (PartyState G)} {K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (h0 : a.transcript.past = [])
    (hl : w.tables.lookup I = none) (T : Table G) (v : ℕ) (b : PrepRun G) :
    ¬ (({ w with tables := (I, T) :: w.tables } : World G).flown c (MoulinMajority.Adaptive.heard a r p a.own.2) s K).Lister ρ I v b := by
  rintro ⟨-, hb, hbr, -, -, y, hy, -⟩
  have h3 := Stop.three_of_heard hy
  rcases List.mem_or_eq_of_mem_set hb with hb' | rfl
  · have hne : b.transcript.past ≠ [] := by intro e; rw [e] at h3; simp at h3
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hb'
    exact Stop.lookup_ne_none' (Stop.mem_tables hz.toTidy hi hne hbr) hl
  · simp [MoulinMajority.Adaptive.heard, h0] at h3
theorem Stop.shift_draw (hρ : Fitting ρ) {c : ℕ} {a : PrepRun G} {r : Broadcast G} {p : Private G} {I : SessionId G}
    {K : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (ht : a.transcript.task.Ok) (hk0 : a.transcript.task.slots = 0) (hn : a.transcript.task.receivers = ∅)
    (hC : a.party ∉ G.corrupt) (hI : I.1 = a.transcript.task)
    (hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) (hl : w.tables.lookup I = none)
    (hkey : ∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (MoulinMajority.Adaptive.heard a r p a.own.2).own.1.named j = none)
    (shift : Vals →ₗ[Twin] Table G) (hsh : Stop.ShiftOk I.1 false shift) (δ : Vals) (T : Table G) :
    Stop.afterDraw (ρ := ρ) w c a r p I K (T + shift δ) = (Stop.afterDraw (ρ := ρ) w c a r p I K T).bump I (shift δ) ∧
      Stop.saidDraw (ρ := ρ) w a r p I (T + shift δ) = Stop.saidDraw (ρ := ρ) w a r p I T := by
  rw [hI] at hsh
  let S : SessionView G := ⟨a.transcript.task, ρ a.transcript.task, fun j => if j = a.party then (MoulinMajority.Adaptive.heard a r p a.own.2).own else
    (⟨fun _ => none, 0, ∅⟩, 0)⟩
  have hown : ∀ T' : Table G, ({ w with tables := (I, T') :: w.tables } : World G).own (MoulinMajority.Adaptive.heard a r p a.own.2) =
      S.holds T' a.party := by
    intro T'
    have hr' : (MoulinMajority.Adaptive.heard a r p a.own.2).transcript.sid = some I := hrid
    simp only [World.own, SessionView.holds, S, hr', Option.bind_some, List.lookup, beq_self_eq_true,
      Option.getD_some]
    rfl
  have hkeyed : S.Keyed a.transcript.task.dealers.toFinset (a.transcript.task.holders false).toFinset := by
    intro i hi j hj hij
    simp only [Finset.mem_sdiff, List.mem_toFinset] at hi hj
    have hio : i ∈ a.transcript.task.parties := Stop.mem_old_of_seats (b := false) hn hi.1
    have hjo : j ∈ a.transcript.task.parties := Stop.mem_old_of_seats (b := false) hn hj.1
    simp only [S]
    by_cases hia : i = a.party <;> by_cases hja : j = a.party
    · exact absurd (hia.trans hja.symm) hij
    · subst hia
      simp only [if_neg hja]
      exact ⟨hkey j (Finset.mem_sdiff.2 ⟨hjo, hj.2⟩) hja, by simp⟩
    · subst hja
      simp only [if_neg hia]
      exact ⟨by simp, hkey i (Finset.mem_sdiff.2 ⟨hio, hi.2⟩) hia⟩
    · simp only [if_neg hia, if_neg hja]
      exact ⟨by simp, by simp⟩
  have key := hsh.2 S rfl (hρ a.transcript.task ht hk0) hkeyed T δ
  have hoff : ∀ (i j : Party G) (u : Use), u ≠ .point false → u ≠ .deal false →
      ((S.holds (T + shift δ) i).streams j).1 u = ((S.holds T i).streams j).1 u := by
    intro i j u h1 h2
    simp only [SessionView.holds]
    rcases (S.own i).1.named j with _ | arc
    · simp only [Option.getD_none]
      split_ifs
      · rfl
      · simp [hsh.1 δ i j u h1 h2]
    · rfl
  have hbody : ∀ b, (ρ a.transcript.task).entry a.transcript.task a.party (S.holds (T + shift δ) a.party) b =
      (ρ a.transcript.task).entry a.transcript.task a.party (S.holds T a.party) b := by
    intro b
    cases b
    · exact (key.1 a.party hC).1
    · funext j
      simp only [Plan.entry, PartyState.curve, hoff _ _ (.point true) (by decide) (by decide),
        hoff _ _ (.deal true) (by decide) (by decide)]
  have htab : w.tables.map (fun y => if y.1 = I then (y.1, y.2 + shift δ) else y) = w.tables := by
    refine (List.map_congr_left fun y hy => if_neg fun e => ?_).trans (List.map_id _)
    exact Stop.lookup_ne_none' (List.mem_map.2 ⟨y, hy, e⟩) hl
  constructor
  · simp only [Stop.afterDraw, World.flown, World.bump, hown, hbody, List.map_cons, htab, if_true]
  · simp only [Stop.saidDraw, hown, hbody]
end MoulinMajority.Adaptive
