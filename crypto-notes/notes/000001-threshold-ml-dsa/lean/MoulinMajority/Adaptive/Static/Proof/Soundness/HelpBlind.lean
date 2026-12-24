-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.HelpBlind`.
import MoulinMajority.Adaptive.Static.Proof.Soundness.FamBump
import MoulinMajority.Adaptive.Static.Proof.Soundness.FamCases
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpFirst
open Common MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {aim : Aim G}

def Stop.BlindFly : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (I : SessionId G) (v : ℕ) (shift : Vals →ₗ[Twin] Table G),
  G.Ok → Fitting ρ → I.1.Ok → I.1.slots = 0 → v < 3 → Stop.ShiftOk I.1 false shift → I.1.receivers = ∅ →
  ∀ (w : World G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (s : Outgoing G (PartyState G))
    (k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (u : ℕ → Pair) (δ : Kp),
    Stop.InFamily ρ I v (fun δ : Kp => shift (Stop.spike (ρ I.1) v (δ, 0))) w → w.runs[c]? = some a →
    (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I → ¬ w.DeadAt I → ¬ Stop.Comes ρ w I v a r p →
    a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr (.send s k)) →
    (∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (MoulinMajority.Adaptive.heard a r p a.own.2).own.1.named j = none) →
    s.body ((w.bump I (shift (Stop.spike (ρ I.1) v (δ, 0)))).own (MoulinMajority.Adaptive.heard a r p u)) = s.body (w.own (MoulinMajority.Adaptive.heard a r p u))
def Stop.BlindDone : Prop := ∀ (G : Setup) (ρ : Task G → Plan) (I : SessionId G) (v : ℕ) (D : Kp → Table G),
  G.Ok → Fitting ρ → I.1.slots = 0 → I.1.receivers = ∅ → ∀ (w : World G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (κ : PrepResult G),
    Stop.InFamily ρ I v D w → w.runs[c]? = some a → (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I →
    ¬ w.DeadAt I → ¬ Stop.Comes ρ w I v a r p →
    a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p ≠ some (.inr (.done κ))

theorem Stop.take_of_hears {w : World G} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G}
    (hc : w.runs[c]? = some a) {f : PreCommit G (PrepResult G)} (h : w.hears c r p = some (.inr f)) :
    a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr f) := by
  rcases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
  · simp [World.hears, hc, hy] at h
  · have h' : (if a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
        then (.inl .quiet : Response G ⊕ PreCommit G (PrepResult G)) else y) = .inr f := by simpa [World.hears, hc, hy] using h
    split_ifs at h'
    exact congrArg some h'
theorem Stop.moves_reply_runs2 {w : World G} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G}
    (hc : w.runs[c]? = some a) {y : Response G × World G} (h : Moves ρ w (.reply c r p) y) :
    y.2.runs = w.runs ∨ ∃ x : PrepRun G, y.2.runs = w.runs.set c x ∧ x.party = a.party ∧
      (x.transcript = a.transcript ∨ x.transcript = (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) ∧ ∃ f, w.hears c r p = some (.inr f)) := by
  obtain ⟨μ, rfl⟩ := h
  rcases hh : w.hears c r p with _ | (s | kk)
  · exact .inl (by rw [answer_reply_none ρ μ w hh]; rfl)
  · exact .inr ⟨{ a with wait := none }, by rw [answer_reply_word ρ μ w hc hh]; rfl, rfl, .inl rfl⟩
  · rw [answer_reply ρ μ w hc hh]
    right
    have hdr : ∀ d : Transcript G, (World.drawn μ w d).runs = w.runs := fun d => by
      unfold World.drawn
      split
      · split_ifs <;> rfl
      · rfl
    obtain ⟨x, hx, hxd, hxs, -⟩ := Stop.settle_run μ (World.drawn μ w ⟨a.transcript.task, r :: a.transcript.past⟩) c
      (MoulinMajority.Adaptive.heard a r p (if MoulinMajority.Adaptive.Draws a then μ.dither (World.drawn μ w ⟨a.transcript.task, r :: a.transcript.past⟩) (took a r) else a.own.2)) kk
    exact ⟨x, by rw [← hdr ⟨a.transcript.task, r :: a.transcript.past⟩]; exact hx, hxs, .inr ⟨hxd, kk, rfl⟩⟩
theorem Stop.host_of_answer {x : Move G} {w : World G} {s : U.σ} {I : SessionId G} {Dt : Table G}
    (h : answer ρ (mode' ρ U true aim 0) x (w.bump I Dt) =
      (fun y : x.Reply × World G => (y.1, y.2.bump I Dt)) <$> answer ρ (mode' ρ U true aim 0) x w) :
    Stop.host ρ U aim x (w.bump I Dt, s) = (Stop.host ρ U aim x (w, s)).map fun r => (r.1, r.2.1.bump I Dt, r.2.2) := by
  simp only [Stop.host, step]
  rw [h, StateT.run_map]
  show PMF.map _ (PMF.map _ _) = PMF.map _ (PMF.map _ _)
  rw [PMF.map_comp, PMF.map_comp]
  rfl

theorem Stop.reply_blind (keeps : Keeps) (hG : G.Ok) (hρ : Fitting ρ) {I : SessionId G} {v N : ℕ} {X : Type} [AddCommGroup X]
    {D : X → Table G} (hn : I.1.receivers = ∅) {w : World G} (s : U.σ) {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G}
    (hw : Stop.InFamily ρ I v D w) (hc : w.runs[c]? = some a) (hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I)
    (hcome : ¬ Stop.Comes ρ w I v a r p)
    (fly : ∀ s' k u δ, a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr (.send s' k)) →
      (∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (MoulinMajority.Adaptive.heard a r p a.own.2).own.1.named j = none) →
      s'.body ((w.bump I (D δ)).own (MoulinMajority.Adaptive.heard a r p u)) = s'.body (w.own (MoulinMajority.Adaptive.heard a r p u)))
    (done : ∀ κ, a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p ≠ some (.inr (.done κ))) :
    Stop.StepOk ρ aim I v D N w s (.reply c r p) := by
  have nolist : ∀ r' ∈ (Stop.host ρ U aim (.reply c r p) (w, s)).support, ∀ b, ¬ r'.2.1.Lister ρ I v b := by
    intro r' hr' b hb
    have hm := (keeps G ρ hG hρ).2.2 U _ _ (w, s) r' hr'
    obtain ⟨hbn, hbm, hbr, hbd, hbC, hby⟩ := hb
    rcases Stop.moves_reply_runs2 hc hm with e | ⟨x, e, hxs, hx⟩
    · rw [e] at hbm
      exact hw.2.2.2 b ⟨hbn, hbm, hbr, hbd, hbC, hby⟩
    · rw [e] at hbm
      rcases List.mem_or_eq_of_mem_set hbm with hb' | rfl
      · exact hw.2.2.2 b ⟨hbn, hb', hbr, hbd, hbC, hby⟩
      · rcases hx with hx | ⟨hx, f, hf⟩
        · refine hw.2.2.2 a ⟨hbn, List.mem_of_getElem? hc, hx ▸ hbr, hxs ▸ hbd, hxs ▸ hbC, ?_⟩
          simpa only [Stop.heard, hx] using hby
        · refine hcome ⟨⟨f, Stop.take_of_hears hc hf⟩, hxs ▸ hbd, ?_⟩
          simpa only [Stop.heard, hx] using hby
  have hc' : ∀ δ, (w.bump I (D δ)).runs[c]? = some a := fun _ => hc
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hw.2.2.1
  have hTb : ∀ δ, (w.bump I (D δ)).tables.lookup I = some (T + D δ) := fun δ => Stop.lookup_map_eq (D δ) w.tables hT
  have hdr : ∀ {m : Type → Type} [Monad m] (μ : Mode G m) (W : World G), (W.tables.lookup I).isSome →
      World.drawn μ W ⟨a.transcript.task, r :: a.transcript.past⟩ = pure W := fun μ W hW => by
    unfold World.drawn
    rw [hrid]
    simp only [if_pos hW]
  rcases hh : w.hears c r p with _ | (x | f)
  · refine .inl ⟨fun δ => Stop.host_of_answer ?_, nolist⟩
    rw [answer_reply_none ρ _ (w.bump I (D δ)) ((Stop.hears_bump w c r p).trans hh), answer_reply_none ρ _ w hh, map_pure]
  · refine .inl ⟨fun δ => Stop.host_of_answer ?_, nolist⟩
    rw [answer_reply_word ρ _ (w.bump I (D δ)) (hc' δ) ((Stop.hears_bump w c r p).trans hh), answer_reply_word ρ _ w hc hh,
      map_pure]
    rfl
  have htake := Stop.take_of_hears hc hh
  have hh' : ∀ δ, (w.bump I (D δ)).hears c r p = some (.inr f) := fun δ => (Stop.hears_bump w c r p).trans hh
  by_cases hK : ∀ j ∈ a.transcript.task.parties \ G.corrupt, j ≠ a.party → (MoulinMajority.Adaptive.heard a r p a.own.2).own.1.named j = none
  · refine .inl ⟨fun δ => Stop.host_of_answer ?_, nolist⟩
    rw [answer_reply ρ _ (w.bump I (D δ)) (hc' δ) (hh' δ), answer_reply ρ _ w hc hh, hdr _ _ (by rw [hTb δ]; rfl),
      hdr _ w (by rw [hT]; rfl), pure_bind, pure_bind, _root_.map_bind]
    have hdith : (mode' ρ U true aim 0).dither (w.bump I (D δ)) (took a r) = (mode' ρ U true aim 0).dither w (took a r) := rfl
    rw [hdith]
    congr 1
    funext u
    cases f with
    | send s' k =>
      have hbody := fly s' k u δ htake hK
      rw [settle_fly, settle_fly, map_pure, hbody, World.flown, World.flown, hbody]
      rfl
    | fail => rw [settle_fail, settle_fail, map_pure]; rfl
    | done κ => exact absurd htake (done κ)
    | ask x k => exact x.elim
  · push Not at hK
    obtain ⟨j, hj, hja, hnm⟩ := hK
    refine .inr (.inl fun δ r' hr' => .inl ?_)
    obtain ⟨μ, hμ⟩ := (keeps G ρ hG hρ).2.2 U _ _ (w.bump I (D δ), s) r' hr'
    rw [answer_reply ρ μ (w.bump I (D δ)) (hc' δ) (hh' δ), hdr μ _ (by rw [hTb δ]; rfl)] at hμ
    obtain ⟨x, hx, hxd, hxs, hxo⟩ := Stop.settle_run μ (w.bump I (D δ)) c (MoulinMajority.Adaptive.heard a r p
      (if MoulinMajority.Adaptive.Draws a then μ.dither (w.bump I (D δ)) (took a r) else a.own.2)) f
    have hruns : r'.2.1.runs = (w.bump I (D δ)).runs.set c x := by
      rw [← hx]
      exact (congrArg (fun y : Response G × World G => y.2.runs) hμ).symm
    have hcl : c < (w.bump I (D δ)).runs.length := (List.getElem?_eq_some_iff.1 (hc' δ)).1
    have htI : I.1 = a.transcript.task := Stop.task_of_rid (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hrid
    refine ⟨x, List.mem_of_getElem? (by rw [hruns, List.getElem?_set_self hcl]), by rw [hxd]; exact hrid,
      .inr ⟨by rw [hxd]; exact htI ▸ hn, j, by rw [hxd]; exact hj, by rw [hxs]; exact hja, ?_⟩⟩
    rw [hxo]
    exact hnm
theorem Stop.replyBlindP_help (keeps : Keeps) (fly : Stop.BlindFly) (done : Stop.BlindDone) : Stop.ReplyBlindP :=
  fun G ρ _ _ I v shift hG hρ hI hk0 hv hsh hn w s c r p a hw hc hrid hdead hcome => Stop.reply_blind keeps hG hρ hn s hw hc hrid hcome
    (fun s' k u δ => fly G ρ I v shift hG hρ hI hk0 hv hsh hn w c r p a s' k u δ hw hc hrid hdead hcome)
    fun κ => done G ρ I v _ hG hρ hk0 hn w c r p a κ hw hc hrid hdead hcome
end MoulinMajority.Adaptive
