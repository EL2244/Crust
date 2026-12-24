import MoulinHelped.Live.Proof.NoFinding.Plan
import MoulinHelped.Proof.Blame.EarlyEnd
import MoulinHelped.Proof.Blame.EarlyFly
open MoulinMajority
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped MoulinMajority
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {U : Above G} {μ : Mode G (Laws U)} {z : St U} {m m' : CoordRuns G} {w : World G} {t : Task G} {h : RoundLog G}
  {l : List ((Party G → Message G) × View G)} {y : (Party G → Message G) × View G} {c : Party G → ℕ} {j : Party G} {σ : Stage G}

theorem batch_of_packed (ok : t.Ok) (hk : t.slots ≠ 0) : t.Batch := by
  refine ⟨ok, ?_⟩
  cases t with
  | keygen => exact absurd rfl hk
  | batch S key K => exact ⟨S, key, K, rfl⟩
  | reshare => exact absurd rfl hk
def NamedOk (t : Task G) (h : RoundLog G) (c : Party G → ℕ) (m : CoordRuns G) (w : World G) : Prop := ∀ i ∈ t.parties \ G.corrupt, c i ∈ m.prep ∧
  ∃ b, w.runs[c i]? = some b ∧ b.party = i ∧ b.transcript.sid = (h.digest t).sid ∧ ∀ x ∉ G.corrupt, b.own.1.named x = none
theorem namedOk_of_tied (tied : Tied t h c m w) (two : 2 ≤ h.rounds.length) : NamedOk t h c m w := fun i hi => by
  obtain ⟨hc, b, hb, sb, db, -, -, nm, -⟩ := tied.runs i hi
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, h.rounds[0]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨act, -, f⟩ := ((tied.formed 0 y₀ hy₀)).parts
  refine ⟨hc, b, hb, sb, by rw [db], fun x hx => ?_⟩
  rw [nm y₀ hy₀ two, (f i).1]
  simp [formReply, hx]
theorem NamedOk.mono {w' : World G} (h₀ : NamedOk t h c m w) (hr : ∀ c' ∈ m.prep, ∀ a, w.runs[c']? = some a → w'.runs[c']? = some a)
    (le : m.prep ⊆ m'.prep) : NamedOk t h c m' w' := fun i hi => by
  obtain ⟨hc, b, hb, h'⟩ := h₀ i hi
  exact ⟨le hc, b, hr _ hc _ hb, h'⟩
theorem rid_cons' (d : Transcript G) (r : Broadcast G) (hp : d.past ≠ []) : (⟨d.task, r :: d.past⟩ : Transcript G).sid = d.sid := by
  obtain ⟨x, xs, e⟩ := List.exists_cons_of_ne_nil hp
  obtain ⟨t, past⟩ := d
  cases e
  simp only [Transcript.sid, List.getLast?_cons_cons]
theorem NamedOk.reply {ρ : Task G → Plan} {r : Broadcast G} {p : Private G} {y : Response G × World G} (h₀ : NamedOk t h c m w) {j} (hj : j ∈ t.parties \ G.corrupt)
    (past : ∀ a ∈ w.runs[c j]?, a.transcript.past ≠ []) (hm : Moves ρ w (.reply (c j) r p) y) : NamedOk t h c m y.2 := fun i hi => by
  obtain ⟨hc, b, hb, sb, db, nm⟩ := h₀ i hi
  refine ⟨hc, ?_⟩
  by_cases e : c i = c j
  swap
  · exact ⟨b, ((move_frame hm).2 _ (List.getElem?_eq_some_iff.1 hb).1 (fun r p e' => e (Move.reply.inj e').1.symm) nofun).trans hb, sb, db, nm⟩
  rw [e] at hb ⊢
  have ne := past b hb
  rcases hq : w.hears (c j) r p with _ | x | q
  · obtain ⟨μ, rfl⟩ := hm
    rw [answer_reply_none _ _ _ hq]
    exact ⟨b, hb, sb, db, nm⟩
  · obtain ⟨μ, rfl⟩ := hm
    rw [answer_reply_word _ _ _ hb hq]
    exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hb).1, sb, db, nm⟩
  · obtain ⟨μ, w₁, v, h1, -, -, -, -, hy⟩ := reply_goes hm hb hq
    have hd : (heard b r p v).transcript.sid = (h.digest t).sid := by
      simp only [heard]; rw [rid_cons' _ _ ne, db]
    have hn : ∀ x ∉ G.corrupt, (heard b r p v).own.1.named x = none := fun x hx => by
      simp only [heard, if_neg (show ¬ b.transcript.past.length = 0 from fun e' => ne (List.length_eq_zero_iff.1 e'))]
      exact nm x hx
    have lt : c j < w₁.runs.length := by rw [h1]; exact (List.getElem?_eq_some_iff.1 hb).1
    subst hy
    cases q with
    | send s k => exact ⟨_, List.getElem?_set_self lt, sb, hd, hn⟩
    | fail => exact ⟨_, List.getElem?_set_self lt, sb, hd, hn⟩
    | ask x k => exact x.elim
    | done κ =>
      refine ⟨{ heard b r p v with result := some κ }, ?_, sb, hd, hn⟩
      change (World.commit { w₁ with runs := w₁.runs.set (c j) _ } μ _ κ : Response G × World G).2.runs[c j]? = _
      rw [pass_runs]
      exact List.getElem?_set_self lt
theorem apart_none {a : PrepRun G} {i : Party G} (nok : 2 ≤ h.rounds.length → NamedOk t h c m w) (e : h.rounds = l ++ [y])
    (hw : w.Sane Task.plan) (hj : j ∈ t.parties \ G.corrupt) (ha : w.runs[c j]? = some a) (hd : a.transcript = h.digest t) (hi : i ∈ t.parties \ G.corrupt)
    (two : a.transcript.past.length = 2) : ¬ w.KeysDiffer a i := by
  have len : l.length = 2 := by rw [← (digest_gots (t := t) e).2.1, ← hd, two]
  have nk := nok (by simp [e, len])
  rintro (h' | ⟨b, hb', h'⟩)
  · obtain ⟨-, b, hb, -, -, nm⟩ := nk j hj
    cases ha.symm.trans hb
    exact h' (nm i (mem_sdiff.1 hi).2)
  · obtain ⟨hbm, hbs, hbr, hbe⟩ := mate_spec hb'
    obtain ⟨-, a', ha', sa', da', nm⟩ := nk i hi
    have := mate_unique hw.toTidy hbm (List.mem_of_getElem? ha') (hbs.trans sa'.symm) hbr (hbe.trans (by rw [hd, da']))
    subst this
    obtain ⟨-, a'', ha'', sa'', -⟩ := nk j hj
    cases ha.symm.trans ha''
    exact h' (by rw [sa'']; exact nm _ (mem_sdiff.1 hj).2)
theorem hears_tied_o (hk : t.slots = 0) (hw : w.Sane Task.plan) (hb : Opens t) (nok : 2 ≤ h.rounds.length → NamedOk t h c m w) (e : h.rounds = l ++ [y])
    (formed : Formed t { h with rounds := l } y)
    (nonces : l = [] → y.2.broadcast.nonces = fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0) (hj : j ∈ t.parties \ G.corrupt)
    (h₀ : Waits t h (c j) j m w) (hσ : t.plan.stage t h.gots.dropLast = some (.inl σ))
    (ready : TagsStand t h y c (t.plan.sentAt t j (l.length + 1) σ).echo w) :
    w.hears (c j) y.2.broadcast (y.2.priv j) = some (.inr ((t.plan.party t j).after h.gots)) ∨
      ∃ i ∈ t.parties.erase j ∩ G.corrupt, w.hears (c j) y.2.broadcast (y.2.priv j) = some (.inl (.complaint i)) := by
  obtain ⟨a, σ', k, ha, rfl, hd, h1, hk', hs, hl, len, hy⟩ := h₀.run hk hw e
  cases hσ.symm.trans h1
  obtain ⟨act, f1, f2', -⟩ := formed
  have f2 : y.2.priv = (formReply t false act y.1 y.2.broadcast).priv := by rw [f2']; funext i; simp only [hk, if_true]
  have list (i : Party G) (hi : i ∈ t.parties) : y.2.broadcast.list i = (y.1 i).entry i := by rw [f1]; simp [formReply, hi]
  have sub := sentAt_echo_old hb.1 hb.2 hσ a.party (l.length + 1)
  have first : ¬ (a.transcript.past.length = 0 ∧ ¬ (y.2.broadcast.nonces a.party = .inl (c a.party) ∧
      ∀ j i, y.2.broadcast.nonces j = .inl i → i < w.runs.length)) := fun ⟨h1, h2⟩ => h2 (by
    rw [hd, (digest_gots e).2.1, List.length_eq_zero_iff] at h1
    rw [nonces h1]
    refine ⟨if_pos hj, fun j i hi => ?_⟩
    dsimp only at hi
    split_ifs at hi with hj'
    cases hi
    exact (ready j hj').1)
  have apart (i : Party G) (hi : i ∈ t.parties \ G.corrupt) (two : a.transcript.past.length = 2) : ¬ w.KeysDiffer a i := apart_none nok e hw hj ha hd hi two
  have sp := sentAt_spread (P := t.plan) (t := t) (i := a.party) (l.length + 1) σ
  have := take_cases (tags := w.tags) (apart := fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) (r := y.2.broadcast) (p := y.2.priv a.party) hk' hl
    (by rw [f2]; exact filter_subset _ _) (by rw [sp]; exact list _ (mem_sdiff.1 hj).1) fun i hi hc => by
      have hi' := mem_sdiff.2 ⟨sub (mem_of_mem_erase hi), hc⟩
      refine ⟨fun h' => apart i hi' h'.1 h'.2, _, (ready i hi').2.2 (mem_of_mem_erase hi), rfl, hd.symm, ?_⟩
      rw [sp]; exact ((ready i hi').2.1 _).trans (list i (mem_sdiff.1 hi').1).symm
  simp only [World.hears, ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rcases this with h' | ⟨i, hi, h'⟩
  · left
    rw [h', Option.bind_some, if_neg first, sp, (digest_gots (t := t) e).2.2.1, (digest_gots e).1, PartySteps.after_append, hs]
    exact congrArg _ (congrArg _ (PartySteps.after_nil _).symm)
  · refine .inr ⟨i, inter_subset_inter (erase_subset_erase _ sub) (Subset.refl _) hi, ?_⟩
    rw [h', Option.bind_some, if_neg first]

theorem startStep_o (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hz : z.1.Sane Task.plan) :
    Gives μ (gather t {} true fun j => move (.start j t)) m z fun y m' z' =>
      m.Le m' ∧ (sortMessages t y.2.1 Sends).Holds t m' ∧ (¬ (sortMessages t y.2.1 Sends).Nonempty → ∀ (h : RoundLog G) v, h.rounds = [(bodies y.2.1, v)] →
        Formed t {} (bodies y.2.1, v) → v.broadcast.nonces = (fun j => if j ∈ t.parties \ G.corrupt then .inl (y.2.2 j).1 else .inr 0) →
        Tied t h (fun j => (y.2.2 j).1) m' z'.1) := by
  refine (Gives.gather (fun _ _ => True) (fun _ _ _ => True) (fun j y m z => y.1 = .quiet ∨ Flown t [] y.2.1 j y.1 m z.1)
    (fun j hj m z _ _ => Gives.visit fun z₁ n e => Gives.move fun r hr z₃ n' e' => ?_)
    (fun m m' z z' hf le _ => ⟨trivial, fun j _ y => Or.imp_right fun ⟨b, e, h⟩ =>
      ⟨b, e, fun h' B v h1 h2 => (h h' B v h1 h2).free hG hρ hf le⟩⟩) trivial fun _ _ => trivial).mono ?_
  · have mv := moves_of hG hρ hr
    rw [e] at mv
    refine ⟨le_grown .., trivial, ?_, fun j' _ _ => ⟨id, fun y => Or.imp_right fun ⟨b, e₁, h⟩ => ⟨b, e₁, fun h' B v h1 h2 => ?_⟩⟩⟩
    · rcases start_cases mv with ⟨-, hy⟩ | hy
      · obtain ⟨y1, y2⟩ := Prod.ext_iff.1 hy
        dsimp only at y1 y2
        refine .inr ⟨{}, y1, fun h' B v h1 h2 => ⟨?_, _, by rw [e', y2]; exact List.getElem?_concat_length, rfl, ?_, rfl, ?_, ?_, ?_⟩⟩
        · simp [y2, World.begun]
        all_goals simp [RoundLog.digest, h1, h2]
      · exact .inl (congrArg Prod.fst hy)
    · rw [e']; exact (h h' B v h1 h2).frame mv nofun nofun (List.subset_append_left _ _)
  · rintro y m' z' ⟨le, -, said, hd, hp⟩
    refine ⟨le, taken_holds hd fun j hj => ?_, fun hn h v e f nn => ⟨by simp [e], Tied.formed_concat (h := {}) (fun n x hx => by simp at hx) (by simp [e]) f, by simpa [e] using nn,
      fun j hj => ?_⟩⟩
    · rcases hp j hj with e | ⟨b, e, -⟩
      · exact .inl ⟨rfl, e⟩
      · exact .inr (.inr (by rw [show said j = _ from e]; exact sent_due))
    · obtain ⟨h1, h2, -⟩ := taken_none hd hn hj
      obtain ⟨b, e₁, h3⟩ := (hp j hj).resolve_left h2
      exact h3 h _ v e (by rw [bodies, h1, show said j = _ from e₁]; rfl)

theorem Waits.flown_o {l y a s k v} {w₁ : World G} (e : h.rounds = l ++ [y]) (formed : Formed t { h with rounds := l } y) (hb : Opens t) {c : ℕ}
    (h₀ : Waits t h c j m w) (ha : w.runs[c]? = some a) (e₁ : w₁.runs = w.runs) :
    Flown t h.rounds c j (.sent (s.body (w₁.own (heard a y.2.broadcast (y.2.priv j) v)))) m (w₁.flown c (heard a y.2.broadcast (y.2.priv j) v) s k) := by
  obtain ⟨hc, a', ha', rfl, hd, -, hl, h1, h2⟩ := h₀
  cases ha.symm.trans ha'
  have len : a.transcript.past.length = l.length := by rw [hd, (digest_gots e).2.1]
  refine ⟨_, rfl, fun h' B v' e' hB => ⟨hc, _, List.getElem?_set_self (e₁ ▸ (List.getElem?_eq_some_iff.1 ha).1), rfl, ?_, rfl, ?_,
    fun x hx _ => ?_, ?_⟩⟩
  · simp [heard, hd, RoundLog.digest, e', e]
  · simp [heard, hl, e', hB]
  · rw [e', List.getElem?_append_left (by simp [e])] at hx
    simp only [heard, len]
    split_ifs with h0
    · obtain ⟨act, -, f⟩ := formed.parts
      rw [List.length_eq_zero_iff.1 h0] at e
      cases (show some y = some x by simpa [e] using hx)
      funext i
      rw [(f a.party).1]
      have hn : t.receivers = ∅ := hb.2
      by_cases hi : i ∈ G.corrupt <;> cases t <;> simp_all [RoundLog.digest, formReply]
    · exact h1 x hx (by simp [e]; omega)
  · simp only [heard, hd, h2, e', e, List.dropLast_concat, List.zipIdx_append, List.foldl_append]
    simp [RoundLog.digest, e]

theorem replyStep_o (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hb : Opens t) (hz : z.1.Sane Task.plan) (h : RoundLog G) (c : Party G → ℕ)
    (i : Party G) (tied : Tied t h c m z.1) (fly : ∃ s k, (t.plan.party t i).after h.gots = .send s k) :
    Gives μ (gather t h.last false fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) m z fun y m' z' =>
      m.Le m' ∧ (sortMessages t y.2.1 Sends).Holds t m' ∧ (¬ (sortMessages t y.2.1 Sends).Nonempty → ∀ (h' : RoundLog G) v,
        h'.rounds = h.rounds ++ [(bodies y.2.1, v)] → Formed t h (bodies y.2.1, v) → Tied t h' c m' z'.1) := by
  obtain ⟨s, k, hs⟩ := fly
  by_cases hpk : t.slots = 0
  swap
  · have hB : t.Batch := batch_of_packed hb.1 hpk
    exact replyStep' G U μ t m z hG hρ hB hz h c i tied ⟨s, k, hs⟩
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG hb.1
  obtain ⟨-, σ, -, -, -, -, hσ, -⟩ := (tied.runs j₀ hj₀).run hpk hz e
  obtain ⟨σ', hσ', -⟩ := (member_fly hpk).1 ⟨k, hs⟩
  rw [(digest_gots (t := t) e).2.2.2]
  refine (Gives.gather (fun m z => z.1.Sane Task.plan ∧ TagsStand t h y c (t.plan.sentAt t i (l.length + 1) σ).echo z.1 ∧
      (2 ≤ h.rounds.length → NamedOk t h c m z.1))
    (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => Blames t j x.1 ∨ Flown t h.rounds (c j) j x.1 m z.1)
    (fun j hj m z hI hP => Gives.visit fun z₁ n e₁ => Gives.move fun r hr z₃ n' e₃ => ?_)
    (fun m m' z z' hf le hI => ⟨⟨(sane_steady hG hρ).free hf hI.1, hI.2.1.grows (free_grows hG hρ hf hI.1),
      fun two => NamedOk.mono (hI.2.2 two) (fun c' hc' a ha => free_frame hG hρ hf hc' ha) le.1⟩, fun j _ y =>
      Or.imp_right fun ⟨b, e, h⟩ => ⟨b, e, fun h' B v h1 h2 => (h h' B v h1 h2).free hG hρ hf le⟩⟩)
    ⟨hz, tied_ready hpk hz e tied hσ i, namedOk_of_tied tied⟩ tied.runs).mono ?_
  · have mv := moves_of hG hρ hr
    rw [← e₁] at hI hP
    have ne {j'} (hj' : j' ∈ t.parties \ G.corrupt) (n : j' ≠ j) (r p) : Move.reply (c j) y.2.broadcast (y.2.priv j) ≠ .reply (c j') r p :=
      fun e => n (tied_inj tied hj' hj (Move.reply.inj e).1.symm)
    rw [e₃, ← e₁]
    obtain ⟨-, a, ha, -, hda, -⟩ := id hP
    refine ⟨le_grown .., ⟨sane_steady hG hρ _ _ hI.1 r hr, hI.2.1.grows (grows_step hG hρ hI.1 hr), fun two =>
      NamedOk.mono (NamedOk.reply (hI.2.2 two) hj (fun a' ha' => by
        cases ha.symm.trans ha'
        rw [hda, RoundLog.digest]; simp [e] at two ⊢; cases l <;> simp_all) mv) (fun _ _ _ => id) (List.subset_append_left _ _)⟩, ?_,
      fun j' hj' n => ⟨fun h => h.frame mv (ne hj' n) nofun (List.subset_append_left _ _), fun y => Or.imp_right fun ⟨b, e₁, h⟩ =>
        ⟨b, e₁, fun h' B v h1 h2 => (h h' B v h1 h2).frame mv (ne hj' n) nofun (List.subset_append_left _ _)⟩⟩⟩
    have fy : Formed t { h with rounds := l } y := (tied.formed l.length y (by simp [e])).congr (by simp [e])
    rcases hears_tied_o hpk hI.1 hb hI.2.2 e fy (fun h0 => tied.nonces y (by simp [e, h0])) hj hP hσ
      (by rw [(sentAt_echo i _ σ).1]; exact hI.2.1) with h' | ⟨i, hi, h'⟩
    · obtain ⟨k', hk'⟩ := (member_fly (i := j) hpk).2 ⟨σ', hσ', rfl⟩
      obtain ⟨μ', w₁, v, h1, -, -, -, -, hy⟩ := reply_goes mv ha (hk' ▸ h')
      obtain ⟨y1, y2⟩ := Prod.ext_iff.1 hy
      dsimp only at y1 y2
      rw [y1, y2]
      exact .inr (Waits.flown_o e fy hb ⟨List.subset_append_left _ _ hP.1, hP.2⟩ ha h1)
    · obtain ⟨μ', hy⟩ := mv
      exact .inl ⟨i, hi, (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm⟩
  · rintro y m' z' ⟨le, -, said, hd, hp⟩
    refine ⟨le, taken_holds hd fun j hj => .inr ((hp j hj).imp_right fun ⟨b, e, _⟩ => by
      rw [show said j = _ from e]; exact sent_due), fun hn h' v e' f => ⟨by simp [e'],
      Tied.formed_concat tied.formed e' f, fun x hx => tied.nonces x ?_, fun j hj => ?_⟩⟩
    · rwa [e', List.getElem?_append_left (by simp [e])] at hx
    · obtain ⟨h1, -, h2, -⟩ := taken_none hd hn hj
      obtain ⟨b, e₁, h3⟩ := (hp j hj).resolve_left h2
      exact h3 h' _ v e' (by rw [bodies, h1, show said j = _ from e₁]; rfl)

theorem hand_rule_o (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hb : Opens t) (hz : z.1.Sane Task.plan) {c i}
    (tied : h.rounds = [] ∨ Tied t h c m z.1) (fly : ∃ s k, (t.plan.party t i).after h.gots = .send s k) :
    Gives μ (gather t h.last (h.rounds.length = 0) (h.hand t h.last c)) m z fun y m' z' =>
      let c' := if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c
      m.Le m' ∧ (sortMessages t y.2.1 Sends).Holds t m' ∧ (¬ (sortMessages t y.2.1 Sends).Nonempty → ∀ (h' : RoundLog G) v,
        h'.rounds = h.rounds ++ [(bodies y.2.1, v)] → Formed t h (bodies y.2.1, v) →
        (h.rounds.length = 0 → v.broadcast.nonces = fun j => if j ∈ t.parties \ G.corrupt then .inl (c' j) else .inr 0) → Tied t h' c' m' z'.1) := by
  unfold RoundLog.hand
  rcases tied with e | tied
  · simp only [e, RoundLog.last, List.length_nil, if_true, decide_true, List.getLast?_nil, Option.elim, List.nil_append, forall_const]
    obtain ⟨l, k, d⟩ := h
    cases e
    exact startStep_o hG hρ hz
  · simp only [List.length_eq_zero_iff, tied.some, if_false, decide_false, IsEmpty.forall_iff, forall_const]
    exact replyStep_o hG hρ hb hz h c i tied fly
theorem named_of {a : PrepRun G} {i x : Party G} (nok : NamedOk t h c m w) (hi : i ∈ t.parties \ G.corrupt) (ha : w.runs[c i]? = some a)
    (hx : x ∉ G.corrupt) : a.own.1.named x = none := by
  obtain ⟨-, b, hb, -, -, nm⟩ := nok i hi
  cases ha.symm.trans hb
  exact nm x hx
theorem shown_honest' (hk : t.slots = 0) (tied : Tied t h c m w) (three : 3 ≤ h.rounds.length) {j a x} (hj : j ∈ t.parties \ G.corrupt)
    (ha : w.runs[c j]? = some a) (hx : x j = .disclosed (w.own a).streams a.own.2) : h.shown t x j = w.own a := by
  obtain ⟨-, a', ha', -, -, -, -, -, h2⟩ := tied.runs j hj
  cases ha.symm.trans ha'
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  have len : l.length ≠ 1 := by rw [e] at three; simp at three; omega
  rw [e, List.dropLast_concat] at h2
  rw [RoundLog.shown, hx, e, List.zipIdx_append, List.foldl_append]
  simp only [List.zipIdx_singleton, List.foldl_cons, List.foldl_nil, zero_add]
  rw [Task.hands_plain hk l.length, if_neg len, ← h2]
  rfl

theorem shown_agrees_o (hG : G.Ok) (hb : Opens t) (hw : w.Sane Task.plan) (tied : Tied t h c m w) (three : 3 ≤ h.rounds.length)
    {j a x} (hj : j ∈ t.parties \ G.corrupt) (ha : w.runs[c j]? = some a) (hx : x j = .disclosed (w.own a).streams a.own.2) :
    (h.shown t x j).streams = (w.own a).streams ∧ ∀ z ∈ a.log, z.1.body (h.shown t x j) = z.1.body (w.own a) := by
  by_cases hk : t.slots = 0
  · rw [shown_honest' hk tied three hj ha hx]; exact ⟨rfl, fun _ _ => rfl⟩
  have ok : Ok t := ⟨hG, hb.1, hk⟩
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨a₁, k, ha₁, e₁, hd, lt, go, -, -, -, -, -⟩ := Name.waits_run ok hw e (tied.runs j hj)
  cases ha.symm.trans ha₁
  obtain ⟨-, a', ha', -, -, -, -, -, h2⟩ := tied.runs j hj
  cases ha.symm.trans ha'
  rw [e, List.dropLast_concat] at h2
  refine ⟨by simp [RoundLog.shown, hx], fun z hz => ?_⟩
  have sent := (hw.runs _ a ha).sent
  simp only [steps, hd, show (h.digest t).task = t from rfl, (digest_gots e).1, e₁] at sent
  have st := ((stages G t ok t.plan j (h.digest t) rfl).1 (by rw [(digest_gots e).2.1]; exact lt)
    (by rw [(digest_gots e).2.1]; exact go)).2
  rw [(digest_gots e).1, (digest_gots e).2.1] at st
  obtain ⟨n, hn, hz1⟩ := List.mem_map.1 (show z.1 ∈ (List.range' 1 (l.length + 1)).map (sentAt t (h.digest t).reply j) by
    rw [← st, ← sent]; exact List.mem_map.2 ⟨z, List.mem_reverse.2 hz, rfl⟩)
  rw [List.mem_range'_1] at hn
  rw [← hz1]
  refine causal G t ok (h.digest t).reply j n _ _ (go.mono (by omega)) (by simp [RoundLog.shown, hx])
    (fun _ => by simp [RoundLog.shown, hx, World.own]) fun b x' hx' => ?_
  simp only [RoundLog.shown, hx, World.own, e, List.zipIdx_append, List.foldl_append, List.zipIdx_singleton, List.foldl_cons,
    List.foldl_nil, zero_add]
  rw [hands_keep hk (Or.inl (lt_of_lt_of_le hx' (place_le_of (by omega)))), h2]
end MoulinHelped.Live
