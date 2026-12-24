import MoulinMajority.Proof.Findings.Draws
import MoulinMajority.Proof.Findings.Fixed
import MoulinMajority.Proof.Soundness.HelpReply
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {stop : Bool} {aim : Aim G} {I : SessionId G} {Dt : Table G}

theorem fam_first_bump {w : World G} {a : PrepRun G} (h : a.transcript.sid ≠ some I) (κ : PrepResult G) :
    (mode' ρ U stop aim 0).firstCommit (w.bump I Dt) a κ = (mode' ρ U stop aim 0).firstCommit w a κ := by
  simp only [mode', Stop.sound_bump h, not_lt_zero, and_false, exists_false, if_false]

theorem fam_firstAt_bump {w : World G} {J : SessionId G} {a : PrepRun G} (h : a.transcript.sid ≠ some I) (κ : PrepResult G) :
    (w.bump I Dt).firstAt (mode' ρ U stop aim 0) J a κ =
      (fun w' : World G => w'.bump I Dt) <$> w.firstAt (mode' ρ U stop aim 0) J a κ := by
  have hp : (w.bump I Dt).committed = w.committed := rfl
  simp only [World.firstAt, hp, fam_first_bump h]
  split_ifs
  · rw [map_pure]
  · rw [Functor.map_map]; rfl

theorem fam_pass_bump {w : World G} {a : PrepRun G} (h : a.transcript.sid ≠ some I) (κ : PrepResult G) :
    (w.bump I Dt).commit (mode' ρ U stop aim 0) a κ =
      (fun y : Response G × World G => (y.1, y.2.bump I Dt)) <$> w.commit (mode' ρ U stop aim 0) a κ := by
  rcases e : a.transcript.sid with _ | J
  · rw [pass_none _ _ e, pass_none _ _ e, map_pure]
  · rw [pass_eq _ _ e, pass_eq _ _ e, fam_firstAt_bump h, map_bind, bind_map_left]
    congr 1
    funext w'
    rw [Stop.entryAt_bump h, Functor.map_map]

theorem fam_settle_bump {w : World G} {c : ℕ} {a : PrepRun G} (h : a.transcript.sid ≠ some I) (p : PreCommit G (PrepResult G)) :
    (w.bump I Dt).settle (mode' ρ U stop aim 0) c a p =
      (fun y : Response G × World G => (y.1, y.2.bump I Dt)) <$> w.settle (mode' ρ U stop aim 0) c a p := by
  cases p with
  | send s k => rw [settle_fly, settle_fly, Stop.own_bump_ne w Dt h, Stop.flown_bump h, map_pure]
  | fail => rw [settle_fail, settle_fail, map_pure]; rfl
  | done κ =>
    rw [settle_done, settle_done]
    have e : ({ w.bump I Dt with runs := (w.bump I Dt).runs.set c { a with result := some κ } } : World G) =
        ({ w with runs := w.runs.set c { a with result := some κ } } : World G).bump I Dt := rfl
    rw [e]
    exact fam_pass_bump (a := { a with result := some κ }) h κ
  | ask x k => exact x.elim

theorem fam_drawn_bump {w : World G} {d : Transcript G} (hd : d.sid ≠ some I) :
    World.drawn (mode' ρ U stop aim 0) (w.bump I Dt) d =
      (fun w' : World G => w'.bump I Dt) <$> World.drawn (mode' ρ U stop aim 0) w d := by
  unfold World.drawn
  rcases e : d.sid with _ | J
  · rw [map_pure]
  · have hJ : J ≠ I := fun h' => hd (e.trans (congrArg some h'))
    have hl : (w.bump I Dt).tables.lookup J = w.tables.lookup J := Stop.lookup_map_ne Dt hJ w.tables
    simp only [hl]
    split_ifs
    · rw [map_pure]
    · rw [Functor.map_map]
      congr 1
      funext T
      simp only [World.bump, List.map_cons, if_neg hJ]

theorem fam_answer_bump {w : World G} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G} (hc : w.runs[c]? = some a)
    (hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid ≠ some I) :
    answer ρ (mode' ρ U stop aim 0) (.reply c r p) (w.bump I Dt) =
      (fun y : Response G × World G => (y.1, y.2.bump I Dt)) <$> answer ρ (mode' ρ U stop aim 0) (.reply c r p) w := by
  have hc' : (w.bump I Dt).runs[c]? = some a := hc
  rcases hh : w.hears c r p with _ | (x | kk)
  · rw [answer_reply_none ρ _ (w.bump I Dt) ((Stop.hears_bump w c r p).trans hh), answer_reply_none ρ _ w hh, map_pure]
  · rw [answer_reply_word ρ _ (w.bump I Dt) hc' ((Stop.hears_bump w c r p).trans hh), answer_reply_word ρ _ w hc hh,
      map_pure]
    rfl
  · rw [answer_reply ρ _ (w.bump I Dt) hc' ((Stop.hears_bump w c r p).trans hh), answer_reply ρ _ w hc hh,
      fam_drawn_bump hd, bind_map_left, map_bind]
    congr 1
    funext w₁
    have hdith : (mode' ρ U stop aim 0).dither (w₁.bump I Dt) (took a r) = (mode' ρ U stop aim 0).dither w₁ (took a r) := rfl
    rw [hdith, map_bind]
    congr 1
    funext v
    exact fam_settle_bump (a := heard a r p v) hd kk

theorem fam_step_bump {w : World G} {s : U.σ} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G}
    (hc : w.runs[c]? = some a) (hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid ≠ some I) :
    step ρ (mode' ρ U stop aim 0) (.reply c r p) (w.bump I Dt, s) =
      (step ρ (mode' ρ U stop aim 0) (.reply c r p) (w, s)).map fun r => (r.1, r.2.1.bump I Dt, r.2.2) := by
  simp only [step]
  rw [fam_answer_bump hc hd, StateT.run_map]
  show PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ _)
  rw [PMF.map_comp, PMF.map_comp]
  rfl

theorem fam_step_after {w : World G} {s : U.σ} (x : OnlineMove G) :
    step ρ (mode' ρ U stop aim 0) (.online x) (w.bump I Dt, s) =
      (step ρ (mode' ρ U stop aim 0) (.online x) (w, s)).map fun r => (r.1, r.2.1.bump I Dt, r.2.2) := by
  simp only [step, answer, StateT.run_map]
  show PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ (PMF.map _ _))
  simp only [PMF.map_comp]
  rfl

theorem fam_step_look {w : World G} {s : U.σ} :
    step ρ (mode' ρ U stop aim 0) .look (w.bump I Dt, s) =
      (step ρ (mode' ρ U stop aim 0) .look (w, s)).map fun r => (r.1, r.2.1.bump I Dt, r.2.2) := by
  simp only [step, answer, StateT.run_pure]
  show PMF.map _ (PMF.pure _) = PMF.map _ (PMF.map _ (PMF.pure _))
  simp only [PMF.pure_map]
  try rfl

theorem fam_step_stop {w : World G} {s : U.σ} {c : ℕ} (hc : ∀ a ∈ w.runs[c]?, a.transcript.sid ≠ some I) :
    step ρ (mode' ρ U stop aim 0) (.abort c) (w.bump I Dt, s) =
      (step ρ (mode' ρ U stop aim 0) (.abort c) (w, s)).map fun r => (r.1, r.2.1.bump I Dt, r.2.2) := by
  rcases e : w.runs[c]? with _ | a
  · have e' : (w.bump I Dt).runs[c]? = none := e
    simp only [step, answer, e, e', StateT.run_pure]
    show PMF.map _ (PMF.pure _) = PMF.map _ (PMF.map _ (PMF.pure _))
    simp only [PMF.pure_map]
    try rfl
  · have e' : (w.bump I Dt).runs[c]? = some a := e
    have ha := hc a e
    simp only [step, answer, e, e', StateT.run_pure, Stop.own_bump_ne w Dt ha]
    show PMF.map _ (PMF.pure _) = PMF.map _ (PMF.map _ (PMF.pure _))
    simp only [PMF.pure_map]
    try rfl

theorem fam_answer_start {w : World G} (j : Party G) (t : Task G) :
    answer ρ (mode' ρ U stop aim 0) (.start j t) (w.bump I Dt) =
      (fun y : Response G × World G => (y.1, y.2.bump I Dt)) <$> answer ρ (mode' ρ U stop aim 0) (.start j t) w := by
  have hr : (w.bump I Dt).runs = w.runs := rfl
  simp only [answer, hr, map_bind]
  congr 1
  funext b
  split_ifs
  · have e : ({ w.bump I Dt with runs := w.runs ++ [⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩] } : World G) =
        ({ w with runs := w.runs ++ [⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [], none, none⟩] } : World G).bump I Dt := rfl
    rw [e]
    exact fam_settle_bump (by simp [Transcript.sid]) _
  · rw [map_pure]

theorem fam_step_start {w : World G} {s : U.σ} (j : Party G) (t : Task G) :
    step ρ (mode' ρ U stop aim 0) (.start j t) (w.bump I Dt, s) =
      (step ρ (mode' ρ U stop aim 0) (.start j t) (w, s)).map fun r => (r.1, r.2.1.bump I Dt, r.2.2) := by
  simp only [step]
  rw [fam_answer_start j t, StateT.run_map]
  show PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ _)
  rw [PMF.map_comp, PMF.map_comp]
  rfl

theorem fam_answer_first {w : World G} (hw : w.Sane Task.plan) {c : ℕ} {r : Broadcast G} {p : Private G}
    {a : PrepRun G} (hc : w.runs[c]? = some a) (h0 : a.transcript.past = []) (hC : a.party ∈ a.transcript.task.parties \ G.corrupt)
    (hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) {T : Table G} (hT : w.tables.lookup I = some T)
    (hkey : ∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (heard a r p a.own.2).own.1.named j = none) (hD' : Blind a.transcript.task Dt) :
    answer Task.plan (mode' Task.plan U stop aim 0) (.reply c r p) (w.bump I Dt) =
      (fun y : Response G × World G => (y.1, y.2.bump I Dt)) <$> answer Task.plan (mode' Task.plan U stop aim 0) (.reply c r p) w := by
  have hc' : (w.bump I Dt).runs[c]? = some a := hc
  rcases hh : w.hears c r p with _ | (x | kk)
  · rw [answer_reply_none _ _ (w.bump I Dt) ((Stop.hears_bump w c r p).trans hh), answer_reply_none _ _ w hh, map_pure]
  · rw [answer_reply_word _ _ (w.bump I Dt) hc' ((Stop.hears_bump w c r p).trans hh), answer_reply_word _ _ w hc hh,
      map_pure]
    rfl
  obtain ⟨K', rfl⟩ := first_reply hw hc h0 hh
  rw [answer_reply _ _ (w.bump I Dt) hc' ((Stop.hears_bump w c r p).trans hh), answer_reply _ _ w hc hh]
  have hD : ¬ Draws a := by simp [Draws, h0]
  have hl1 : (w.tables.lookup I).isSome := by rw [hT]; rfl
  have hl : (w.bump I Dt).tables.lookup I = some (T + Dt) := lookup_bump _ I _ T hT
  have hl2 : ((w.bump I Dt).tables.lookup I).isSome := by rw [hl]; rfl
  simp only [World.drawn, hrid, hl1, hl2, if_true, if_neg hD, pure_bind, settle_fly, map_pure]
  let A := heard a r p a.own.2
  have hown0 : w.own A = (alone A).holds T a.party := own_alone (A := A) hrid hT
  have hown1 : (w.bump I Dt).own A = (alone A).holds (T + Dt) a.party := own_alone (A := A) hrid hl
  have hbody := hD' _ (alone_keyed (A := A) hkey) T a.party hC
  have hA : heard a r p a.own.2 = A := rfl
  rw [hA, hown1, hown0]
  simp only [World.flown, hown0, hown1, hbody]
  rfl

theorem fam_step_first {w : World G} {s : U.σ} (hw : w.Sane Task.plan) {c : ℕ} {r : Broadcast G} {p : Private G}
    {a : PrepRun G} (hc : w.runs[c]? = some a) (h0 : a.transcript.past = []) (hC : a.party ∈ a.transcript.task.parties \ G.corrupt)
    (hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) {T : Table G} (hT : w.tables.lookup I = some T)
    (hkey : ∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (heard a r p a.own.2).own.1.named j = none) (hD' : Blind a.transcript.task Dt) :
    step Task.plan (mode' Task.plan U stop aim 0) (.reply c r p) (w.bump I Dt, s) =
      (step Task.plan (mode' Task.plan U stop aim 0) (.reply c r p) (w, s)).map fun r => (r.1, r.2.1.bump I Dt, r.2.2) := by
  simp only [step]
  rw [fam_answer_first hw hc h0 hC hrid hT hkey hD', StateT.run_map]
  show PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ _)
  rw [PMF.map_comp, PMF.map_comp]
  rfl

theorem fam_step_reply_none {w : World G} {s : U.σ} {c : ℕ} {r : Broadcast G} {p : Private G} (hc : w.runs[c]? = none) :
    step ρ (mode' ρ U stop aim 0) (.reply c r p) (w.bump I Dt, s) =
      (step ρ (mode' ρ U stop aim 0) (.reply c r p) (w, s)).map fun r => (r.1, r.2.1.bump I Dt, r.2.2) := by
  have h0 : w.hears c r p = none := by simp [World.hears, hc]
  have h1 : (w.bump I Dt).hears c r p = none := by simp [World.hears, World.bump, hc]
  simp only [step]
  rw [answer_reply_none ρ _ _ h1, answer_reply_none ρ _ _ h0]
  simp only [StateT.run_pure]
  show PMF.map _ (PMF.pure _) = PMF.map _ (PMF.map _ (PMF.pure _))
  simp only [PMF.pure_map]
  try rfl

theorem moveBump_batch (G : Setup) (g : Oracles) (I : SessionId G) {D : Table G} (w : World G)
    (s : (later G g).σ) (x : Move G) (hB : I.1.Batch) (hD : Blind I.1 D)
    (hw : w.Sane Task.plan) (hl : (w.tables.lookup I).isSome) (hx : SafeMove I w x) :
    step Task.plan (realMode G g) x (w.bump I D, s) =
      (step Task.plan (realMode G g) x (w, s)).map fun r => (r.1, r.2.1.bump I D, r.2.2) := by
  cases x with
  | start j t => exact fam_step_start j t
  | look => exact fam_step_look
  | online y => exact fam_step_after y
  | abort c => exact fam_step_stop hx
  | reply c r p =>
    rcases hc : w.runs[c]? with _ | a
    · exact fam_step_reply_none hc
    by_cases hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I
    · obtain ⟨h0, -⟩ := hx a hc hd
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hl
      obtain ⟨c', hc'⟩ : ∃ c', w.runs[c']? = some a := ⟨c, hc⟩
      have hf := hw.runs c a hc
      have hI : I.1 = a.transcript.task := by
        simp only [Transcript.sid, Option.map_eq_some_iff] at hd
        obtain ⟨_, _, rfl⟩ := hd
        rfl
      obtain ⟨hBok, S, key, K, hBt⟩ := hB
      have hn : a.transcript.task.receivers = ∅ := by rw [← hI, hBt]; rfl
      have hkey : ∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (heard a r p a.own.2).own.1.named j = none := by
        intro j hj _
        have hjC : j ∉ G.corrupt := (Finset.mem_sdiff.1 hj).2
        have hmk : ¬ (a.transcript.task matches .keygen _) := by rw [← hI, hBt]; simp
        simp [heard, h0, hjC, hn]
        exact fun h => absurd h hmk
      exact fam_step_first hw hc h0 (by simpa [hn] using hf.task.2) hd hT hkey (hI ▸ hD)
    · exact fam_step_bump hc hd

end MoulinMajority.Find
