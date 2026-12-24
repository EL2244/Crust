import MoulinMajority.Proof.Findings.AuditRunGame
import MoulinMajority.Proof.Findings.Rare
import MoulinMajority.Proof.Findings.UnionBase
open Common.Hop Shared.Gauss Moulin Moulin.Engine
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {g : Oracles} (B : Cheaters G)

theorem early_late_rule {U : Above G} {μ : Mode G (Laws U)} {t : Task G} (planned : Planned) (hG : G.Ok)
    (hρ : Fitting (G := G) Task.plan) (hb : t.Batch) (key : KeyInfo) (i : Party G) (hi : i ∈ t.signers) (n₀ : ℕ) (p : PreCommit G (PrepResult G)) :
    ∀ (h : RoundLog G) c m (z : St U), z.1.Sane Task.plan → n₀ ≤ z.1.runs.length → p = (t.plan.party t i).after h.gots →
      Tied t h c m z.1 → (∀ j ∈ t.parties \ G.corrupt, n₀ ≤ c j) → 4 ≤ h.rounds.length →
      Drawn' t h →
      Gives μ (coordBeforeCommit t key p h h.last c) m z fun y m' z' => ∀ f, y = .inl f → ¬ f.Nonempty → OwnHit n₀ m' z'.1 := by
  induction p with
  | ask x k => exact x.elim
  | done κ => intro h c m z _ _ _ _ _ _ _; exact Gives.pure fun f hf => by cases hf
  | fail =>
    intro h c m z hz hn e tied hc four haud
    exact ending_own planned hG hρ hb hz tied (by omega) hi (.inl e.symm) haud hc
  | send s k ih =>
    intro h c m z hz hn e tied hc four haud
    rw [early_fly_eq]
    refine Gives.bind ((hand_rule hG hρ hb hz (.inr tied) ⟨s, k, e.symm⟩).both
      (steady_grows hG hρ z) ⟨hz, .refl _⟩ fun y m₁ z₁ hz₁ hh => ?_)
    obtain ⟨le, h1, h2⟩ := hh
    obtain ⟨hz₁, hg₁⟩ := hz₁
    have hn₁ : n₀ ≤ z₁.1.runs.length := le_trans hn (grows_length hg₁)
    have h0 : h.rounds.length ≠ 0 := by omega
    dsimp only at h2 ⊢
    simp only [h0, if_false] at h2 ⊢
    by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
    · rw [if_pos hs]; exact Gives.pure fun f hf hne => by cases hf; exact absurd hs hne
    rw [if_neg hs]
    refine Gives.bind (bound_rule fun h₁ e₁ => Gives.bind (further_rule fun r z₂ e₂ nn ww => ?_))
    have ef : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).rounds =
        h.rounds ++ [(bodies y.2.1, h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)] := by rw [RoundLog.push, e₁]
    have tied' := h2 hs _ _ ef (reply_formed e₁ _ _ _ ww) (fun e0 => e0.elim)
    obtain ⟨g1, g2, g3, g4⟩ := digest_gots (t := t) ef
    have g5 : (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)).gots.dropLast = h.gots := by simp [RoundLog.gots, ef]
    rw [← e₂] at hz₁ tied'
    have hn₂ : n₀ ≤ z₂.1.runs.length := by rw [e₂]; exact hn₁
    have haud' : Drawn' t (h₁.push (bodies y.2.1) (h₁.reply t y.1 (bodies y.2.1) r h.rounds.length)) := by
      intro y' hy'
      rw [ef, List.getElem?_append_left (by omega)] at hy'
      exact haud y' hy'
    split_ifs with a1 a2
    · exact Gives.pure fun f hf hne => by cases hf; exact absurd (Or.inl a1.2) hne
    · exact absurd a2 (by omega)
    · have := ih _ _ _ c m₁ z₂ hz₁ hn₂ (by rw [g3, g1, g5, PartySteps.after_append, ← e]; exact (PartySteps.after_nil _).symm) tied'
        hc (by rw [ef, List.length_append]; omega) haud'
      rw [g4] at this
      exact this

variable {t : Task G} {key : KeyInfo} {i : Party G}

theorem rowDraw_aud (t : Task G) (hK : t.attempts ≤ 32) :
    ∀ r ∈ (rowDraw t).support, #r.audited = t.audits ∧ r.audited ⊆ range t.candidates := by
  intro r hr
  refine ⟨(rowDraw_facts t hK r hr).1, ?_⟩
  unfold rowDraw at hr
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨u, hu, g, -, rfl⟩ := hr
  have := mem_support_given (draw_some t hK) hu
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.mem_range.2 (this.2 v hv)

def drawnAt (t : Task G) (A : Finset (Party G)) (e : Party G → ℕ → Pair) (x : Party G → ℕ → Both Fp)
    (d : Party G → Fin 64 → Pair) : Party G → ℕ → Pair :=
  fun j => if j ∈ A then fun k => residue t.row (x j k) (nth (d j) k) else e j

theorem potential_draw_set (law : ResidueLaw) (t : Task G) (thin : Thin t.roundingRow) (x : Party G → ℕ → Both Fp) (e : Party G → ℕ → Pair) :
    ∀ (A D : Finset (Party G)), A ⊆ t.rounders → Disjoint A D →
      mean (each G.n fun _ => each 64 fun _ => dither t.roundingRow) (fun d => potential t (D ∪ A) (drawnAt t A e x d)) ≤
        potential t D e := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro D _ _
    simp only [Finset.union_empty]
    exact le_of_eq_of_le (by rfl) (mean_const _ _).le
  | insert j A hj ih =>
    intro D hA hd
    have hjR : j ∈ t.rounders := hA (Finset.mem_insert_self j A)
    have hjD : j ∉ D := Finset.disjoint_left.1 hd (Finset.mem_insert_self j A)
    have hjDA : j ∈ t.rounders \ (D ∪ A) := Finset.mem_sdiff.2 ⟨hjR, by simp [hjD, hj]⟩
    have hu : ∀ d b, potential t (D ∪ insert j A) (drawnAt t (insert j A) e x (Function.update d j b)) =
        potential t (insert j (D ∪ A)) (Function.update (drawnAt t A e x d) j fun k =>
          residue t.row (x j k) (nth b k)) := by
      intro d b
      rw [show D ∪ insert j A = insert j (D ∪ A) by ext; simp]
      congr 1
      funext i
      by_cases hi : i = j
      · subst hi; simp [drawnAt]
      · simp [drawnAt, hi]
    have key : mean (each G.n fun _ => each 64 fun _ => dither t.roundingRow)
        (fun d => potential t (D ∪ insert j A) (drawnAt t (insert j A) e x d)) =
        mean (each 64 fun _ => dither t.roundingRow) fun b => mean (each G.n fun _ => each 64 fun _ => dither t.roundingRow)
          fun d => potential t (D ∪ insert j A) (drawnAt t (insert j A) e x (Function.update d j b)) :=
      Base.Engine.Base.mean_each_update _ j _
    rw [key]
    simp only [hu]
    rw [mean_comm]
    calc _ ≤ mean (each G.n fun _ => each 64 fun _ => dither t.roundingRow) (fun d => potential t (D ∪ A) (drawnAt t A e x d)) :=
          mean_mono _ fun d _ => potential_draw law t thin (D ∪ A) (drawnAt t A e x d) hjDA (x j)
      _ ≤ potential t D e := ih D (fun i hi => hA (Finset.mem_insert_of_mem hi)) (Finset.disjoint_of_subset_left
          (Finset.subset_insert j A) hd)

theorem val_drawn {β σ : Type} (H : (x : Move G ⊕ CoordRuns G × View G) → σ → Prog (Move G) Move.Reply
    ((Two Move.Reply fun _ => CorruptReply G) x × σ)) (p : PMF β) (m : CoordRuns G) (s : σ) (fin : (β × CoordRuns G) × σ → St (later G g) → ℝ≥0∞)
    (z : St (later G g)) :
    Hop.val (step Task.plan (realMode G g)) fin (((drawn p).run m).serve H s) z = avg p fun x => fin ((x, m), s) z := by
  show Hop.val _ fin (Prog.draw p fun x => Prog.ret ((x, m), s)) z = _
  rw [Tool.Hyb.val_draw]
  simp only [Tool.Hyb.val_ret]

theorem potInv_of_tied {h : RoundLog G} {c : Party G → ℕ} {m : CoordRuns G} {w : World G} (hw : w.Sane Task.plan)
    (tied : Tied t h c m w) (hl : 2 ≤ h.rounds.length) : PotInv t c w := by
  refine ⟨hw, fun j hj => ?_⟩
  have hj' : j ∈ t.parties \ G.corrupt := Finset.mem_sdiff.2 ⟨mem_old_of_rounder (Finset.mem_sdiff.1 hj).1, (Finset.mem_sdiff.1 hj).2⟩
  obtain ⟨-, a, ha, hseat, hdg, -⟩ := tied.runs j hj'
  have hpast : a.transcript.past.length = h.rounds.length - 1 := by
    rw [hdg]; simp [RoundLog.digest]
  have hne : a.transcript.past ≠ [] := by intro e; rw [e] at hpast; simp at hpast; omega
  obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 (List.mem_of_getElem? ha)
  have hf := hw.runs _ a ha
  obtain ⟨-, hidx⟩ := hf.mate hne
  obtain ⟨r, hr⟩ : ∃ r, a.transcript.past.getLast? = some r := by
    rcases e : a.transcript.past.getLast? with _ | r
    · simp [List.getLast?_eq_none_iff] at e; exact absurd e hne
    · exact ⟨r, rfl⟩
  set I : SessionId G := (a.transcript.task, fun j => if j ∈ a.transcript.task.parties ∪ a.transcript.task.receivers then some (r.nonces j) else none, r.sid) with hI
  have hrid : a.transcript.sid = some I := by simp [Transcript.sid, hr, hI]
  refine ⟨a, ha, hseat, by rw [hdg]; rfl, by omega, I, hrid, ?_⟩
  rw [World.index, hrid, Option.bind_some] at hidx
  have hm : I ∈ w.tables.reverse.map (·.1) := by
    by_contra hn
    rw [List.idxOf?_eq_none_iff.2 hn] at hidx
    exact absurd hidx (by simp)
  obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hm
  rw [List.mem_reverse] at hy
  rw [← hy1]
  exact lookup_some_of_mem hy

def WalkThree : Prop := ∀ (G : Setup) (g : Oracles) (B : Cheaters G) (t : Task G) (key : KeyInfo) (i : Party G), Planned → G.Ok →
  Fitting (G := G) Task.plan → t.Batch → i ∈ t.signers → ∀ (n₀ : ℕ) (h : RoundLog G) (c : Party G → ℕ) (m : CoordRuns G) (b : B.σ)
  (z : St (later G g)), z.1.Sane Task.plan → n₀ ≤ z.1.runs.length → Tied t h c m z.1 → (∀ j ∈ t.parties \ G.corrupt, n₀ ≤ c j) →
  h.rounds.length = 3 → Drawn' t h →
  ∀ (p : PreCommit G (PrepResult G)), p = (t.plan.party t i).after h.gots →
  Hop.val (step Task.plan (realMode G g)) (auditFin B n₀) (runsBeside B (coordBeforeCommit t key p h h.last c) m b) z ≤
    if RowEvent t h.last.broadcast (residues t (mixOwn t h c z.1)) then 1 else 0

theorem walk_two (three : WalkThree) (law : ResidueLaw) (keeps : Keeps) (planned : Planned) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
    (hb : t.Batch) (hi : i ∈ t.signers) (n₀ : ℕ) (h : RoundLog G) (c : Party G → ℕ) (m : CoordRuns G) (b : B.σ) (z : St (later G g))
    (hz : z.1.Sane Task.plan) (hn : n₀ ≤ z.1.runs.length) (tied : Tied t h c m z.1) (hc : ∀ j ∈ t.parties \ G.corrupt, n₀ ≤ c j)
    (h2 : h.rounds.length = 2) (p : PreCommit G (PrepResult G)) (hp : p = (t.plan.party t i).after h.gots) :
    Hop.val (step Task.plan (realMode G g)) (auditFin B n₀) (runsBeside B (coordBeforeCommit t key p h h.last c) m b) z ≤
      auditPot t h c z.1 := by
  obtain ⟨s, k, hsk⟩ : ∃ s k, p = .send s k := by
    obtain ⟨s, k, e, -⟩ := member_short (P := t.plan) (t := t) (i := i) (γ := h.gots) (by simp [RoundLog.gots, h2])
    exact ⟨s, k, hp.trans e⟩
  rw [hsk, early_fly_eq]
  have hinv := potInv_of_tied hz tied (by omega)
  unfold runsBeside
  rw [StateT.run_bind, serve_bind', Tool.Hyb.val_bind]
  refine le_trans (val_le_support _ _ (fun _ z' => auditPot t h c z'.1) _ _ ?_) ?_
  · intro q hq
    have hW := Wp.sound B ((hand_rule (μ := realMode G g) hG hρ hb hz (.inr tied) ⟨s, k, (hsk ▸ hp).symm⟩).both
      (steady_grows hG hρ z) ⟨hz, .refl _⟩ fun y m₁ z₁ hz₁ hh => And.intro hh hz₁) b q hq
    obtain ⟨⟨le, -, h2'⟩, hz₁, hg₁⟩ := hW
    obtain ⟨⟨⟨y, m₁⟩, b'⟩, z₁⟩ := q
    dsimp only at le h2' hz₁ hg₁ ⊢
    simp only [h2, show ¬ ((2 : ℕ) = 0) from by decide, show ¬ ((2 : ℕ) = 3) from by decide, false_and, if_false,
      false_or, true_and] at h2' ⊢
    by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
    · rw [if_pos hs, StateT.run_pure]
      show Hop.val _ _ (Prog.ret ((_, m₁), b')) z₁ ≤ _
      rw [Tool.Hyb.val_ret]
      unfold auditFin
      rw [if_neg (by rintro ⟨⟨f, hf, hn⟩, -⟩; cases hf; exact hn hs)]
      exact zero_le
    rw [if_neg hs]
    unfold RoundLog.bound
    rw [if_neg (by rw [h2]; decide), pure_bind]
    have hK : t.attempts ≤ 32 := by obtain ⟨ht, S, key', K, rfl⟩ := hb; exact ht.2.2.2.2.1
    rw [StateT.run_bind, serve_bind', Tool.Hyb.val_bind]
    simp only [RoundLog.further, show ¬ ((2 : ℕ) = 6) from by decide, show ¬ (3 ≤ (2 : ℕ)) from by decide, and_false, if_false]
    show Hop.val _ _ (((drawn (rowDraw t)).run m₁).serve _ b') z₁ ≤ _
    rw [val_drawn]
    have tied0 := h2' hs (h.push (bodies y.2.1) (h.reply t y.1 (bodies y.2.1) {} 2)) (h.reply t y.1 (bodies y.2.1) {} 2) rfl
      (h2 ▸ reply_formed rfl _ _ _ (by omega)) (fun e => e.elim)
    have hD : t.rounders ⊆ drawnSet t c z₁.1 := by
      intro j hj
      refine Finset.mem_filter.2 ⟨hj, ?_⟩
      by_cases hC : j ∈ G.corrupt
      · exact .inl hC
      · obtain ⟨-, a, ha, -, hdg, -⟩ := tied0.runs j (Finset.mem_sdiff.2 ⟨mem_old_of_rounder hj, hC⟩)
        refine .inr ⟨a, ha, ?_⟩
        rw [hdg]; simp [RoundLog.digest, RoundLog.push, h2]
    calc _ ≤ avg (rowDraw t) (fun r => if RowEvent t r (residues t (mixOwn t h c z₁.1)) then 1 else 0) :=
          avg_le_avg fun r hr => ?_
      _ = auditPot t h c z₁.1 := (potential_full t _ hD _).symm
    set v' := h.reply t y.1 (bodies y.2.1) r 2 with hv'
    have ef : (h.push (bodies y.2.1) v').rounds = h.rounds ++ [(bodies y.2.1, v')] := rfl
    have tied' := h2' hs (h.push (bodies y.2.1) v') v' ef (by rw [hv', ← h2]; exact reply_formed rfl _ _ _ (by omega))
      (fun e => e.elim)
    obtain ⟨g1, g2, g3, g4⟩ := digest_gots (t := t) ef
    have g5 : (h.push (bodies y.2.1) v').gots.dropLast = h.gots := by simp [RoundLog.gots, ef]
    have hp' : k v'.broadcast v'.broadcast.list = (t.plan.party t i).after (h.push (bodies y.2.1) v').gots := by
      rw [g3, g1, g5, PartySteps.after_append, ← hp, hsk]; exact (PartySteps.after_nil _).symm
    have h3 : (h.push (bodies y.2.1) v').rounds.length = 3 := by rw [ef, List.length_append, h2]; rfl
    have haud' : Drawn' t (h.push (bodies y.2.1) v') := by
      intro y' hy'
      rw [ef, List.getElem?_append_right (by omega), h2] at hy'
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.mem_some_iff] at hy'
      subst hy'
      rw [hv', reply_r]
      exact rowDraw_aud t hK r hr
    have hmix : mixOwn t (h.push (bodies y.2.1) v') c z₁.1 = mixOwn t h c z₁.1 := by
      funext j
      simp only [mixOwn, corruptOwn, RoundLog.push, List.getElem?_append_left (show 1 < h.rounds.length by omega)]
    have key := three G g B t key i planned hG hρ hb hi n₀ (h.push (bodies y.2.1) v') c m₁ b' z₁ hz₁
      (le_trans hn (grows_length hg₁)) tied' hc h3 haud' _ hp'
    have row : RowEvent t v'.broadcast = RowEvent t r := by rw [hv', reply_r]; rfl
    rw [g4, hmix, row] at key
    by_cases sq : RoundLog.SquaresOk t h (bodies y.2.1)
    · rw [if_neg (not_not.2 sq)]; exact key
    · rw [if_pos sq]
      refine le_trans (le_of_eq (avg_eq_of_support _ _ 0 fun q hq => ?_)) zero_le
      have := Wp.sound B (ending_own (μ := realMode G g) (β := PrepResult G × RoundLog G × (Party G → ℕ)) planned hG hρ hb hz₁ tied' h3.ge hi
        (.inr ⟨h.rounds, _, ef, h2, sq⟩) haud' hc) b' q hq
      exact if_neg fun ⟨⟨f, hf, hne⟩, no⟩ => no (this f hf hne)
  · exact val_le_pot (fun z => auditPot t h c z.1) (fun z => PotInv t c z.1)
      (fun x z hz => pot_inv_step keeps planned hG t c x z hz) (fun x z hz => pot_step law keeps planned hG t hb h c x z hz) _ z hinv

theorem walk_one (three : WalkThree) (law : ResidueLaw) (keeps : Keeps) (planned : Planned) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
    (hb : t.Batch) (hi : i ∈ t.signers) (n₀ : ℕ) (h : RoundLog G) (c : Party G → ℕ) (m : CoordRuns G) (b : B.σ) (z : St (later G g))
    (hz : z.1.Sane Task.plan) (hn : n₀ ≤ z.1.runs.length) (tied : Tied t h c m z.1) (hc : ∀ j ∈ t.parties \ G.corrupt, n₀ ≤ c j)
    (h1 : h.rounds.length = 1) (p : PreCommit G (PrepResult G)) (hp : p = (t.plan.party t i).after h.gots) :
    Hop.val (step Task.plan (realMode G g)) (auditFin B n₀) (runsBeside B (coordBeforeCommit t key p h h.last c) m b) z ≤
      .ofReal Chain.dithered ^ (64 * #t.rounders) * .ofReal (80 * Real.exp (-(2 * 8027 / 500))) := by
  obtain ⟨s, k, hsk⟩ : ∃ s k, p = .send s k := by
    obtain ⟨s, k, e, -⟩ := member_short (P := t.plan) (t := t) (i := i) (γ := h.gots) (by simp [RoundLog.gots, h1])
    exact ⟨s, k, hp.trans e⟩
  have hK : t.attempts ≤ 32 := by obtain ⟨ht, S, key', K, rfl⟩ := hb; exact ht.2.2.2.2.1
  rw [hsk, early_fly_eq]
  unfold runsBeside
  rw [StateT.run_bind, serve_bind', Tool.Hyb.val_bind]
  refine le_trans (val_le_support _ _ (fun _ _ => .ofReal Chain.dithered ^ (64 * #t.rounders) *
    .ofReal (80 * Real.exp (-(2 * 8027 / 500)))) _ _ ?_) (le_of_eq (val_const' g _ _ _))
  intro q hq
  have hW := Wp.sound B ((hand_rule (μ := realMode G g) hG hρ hb hz (.inr tied) ⟨s, k, (hsk ▸ hp).symm⟩).both
    (steady_grows hG hρ z) ⟨hz, .refl _⟩ fun y m₁ z₁ hz₁ hh => And.intro hh hz₁) b q hq
  obtain ⟨⟨le, -, h2'⟩, hz₁, hg₁⟩ := hW
  obtain ⟨⟨⟨y, m₁⟩, b'⟩, z₁⟩ := q
  dsimp only at le h2' hz₁ hg₁ ⊢
  simp only [h1, show ¬ ((1 : ℕ) = 0) from by decide, show ¬ ((1 : ℕ) = 3) from by decide,
    show ¬ ((1 : ℕ) = 2) from by decide, false_and, or_self, if_false] at h2' ⊢
  by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
  · rw [if_pos hs, StateT.run_pure]
    show Hop.val _ _ (Prog.ret ((_, m₁), b')) z₁ ≤ _
    rw [Tool.Hyb.val_ret]
    unfold auditFin
    rw [if_neg (by rintro ⟨⟨f, hf, hn⟩, -⟩; cases hf; exact hn hs)]
    exact zero_le
  rw [if_neg hs]
  unfold RoundLog.bound
  rw [if_pos h1, StateT.run_bind, serve_bind', Tool.Hyb.val_bind, val_drawn]
  change avg (PMF.map _ _) _ ≤ _
  rw [Tool.Hyb.avg_map]
  set v₀ := h.reply t y.1 (bodies y.2.1) {} 1 with hv₀
  let X : Party G → ℕ → Both Fp := fun j k => both (after (2816 * k) (t.plan.additiveShare t j
    (dealOnly t ⟨y.1.streams j, (v₀.priv j).received, 0⟩)))
  let CR := t.rounders.filter (· ∈ G.corrupt)
  refine le_trans (avg_le_avg (F' := fun d => potential t (∅ ∪ CR) (drawnAt t CR (residues t (mixOwn t h c z₁.1)) X d))
    fun d _ => ?_) ?_
  · set hdd : RoundLog G := { rounds := h.rounds, streams := y.1.streams, dither := fun i => nth (d i) } with hhdd
    simp only [RoundLog.further, show ¬ ((1 : ℕ) = 6) from by decide, show ¬ (3 ≤ (1 : ℕ)) from by decide, and_false, if_false]
    show Hop.val _ _ (Prog.serve _ (StateT.run (pure {} >>= fun r => coordBeforeCommit t key
      (k (hdd.reply t y.1 (bodies y.2.1) r 1).broadcast (hdd.reply t y.1 (bodies y.2.1) r 1).broadcast.list)
      (hdd.push (bodies y.2.1) (hdd.reply t y.1 (bodies y.2.1) r 1)) (hdd.reply t y.1 (bodies y.2.1) r 1) c) m₁) b') z₁ ≤ _
    rw [pure_bind]
    set v' := hdd.reply t y.1 (bodies y.2.1) {} 1 with hv'
    have ef : (hdd.push (bodies y.2.1) v').rounds = h.rounds ++ [(bodies y.2.1, v')] := rfl
    have tied' := h2' hs (hdd.push (bodies y.2.1) v') v' ef
      (by rw [hv', ← h1]; exact reply_formed (h := hdd) (h₀ := h) rfl _ _ _ (by omega)) (fun e => e.elim)
    obtain ⟨g1, g2, g3, g4⟩ := digest_gots (t := t) ef
    have g5 : (hdd.push (bodies y.2.1) v').gots.dropLast = h.gots := by simp [RoundLog.gots, ef]
    have hp' : k v'.broadcast v'.broadcast.list = (t.plan.party t i).after (hdd.push (bodies y.2.1) v').gots := by
      rw [g3, g1, g5, PartySteps.after_append, ← hp, hsk]; exact (PartySteps.after_nil _).symm
    have h2 : (hdd.push (bodies y.2.1) v').rounds.length = 2 := by rw [ef, List.length_append, h1]; rfl
    have key := walk_two (key := key) B three law keeps planned hG hρ hb hi n₀ (hdd.push (bodies y.2.1) v') c m₁ b' z₁ hz₁
      (le_trans hn (grows_length hg₁)) tied' hc h2 _ hp'
    rw [g4] at key
    refine le_trans key (le_of_eq ?_)
    unfold auditPot
    have hDs : drawnSet t c z₁.1 = ∅ ∪ CR := by
      rw [Finset.empty_union]
      ext j
      simp only [drawnSet, CR, Finset.mem_filter]
      constructor
      · rintro ⟨hjR, hC | ⟨a, ha, h2a⟩⟩
        · exact ⟨hjR, hC⟩
        · by_contra hn
          have hC : j ∉ G.corrupt := fun hC => hn ⟨hjR, hC⟩
          obtain ⟨-, a', ha', -, hdg, -⟩ := tied'.runs j (Finset.mem_sdiff.2 ⟨mem_old_of_rounder hjR, hC⟩)
          rw [ha', Option.mem_some_iff] at ha
          subst ha
          rw [hdg] at h2a
          simp [RoundLog.digest, ef, h1] at h2a
      · rintro ⟨hjR, hC⟩; exact ⟨hjR, .inl hC⟩
    rw [hDs]
    refine potential_congr t _ fun j hj => ?_
    have hj' : j ∈ CR := by simpa using hj
    have hC : j ∈ G.corrupt := (Finset.mem_filter.1 hj').2
    have hf1 : (hdd.push (bodies y.2.1) v').rounds[1]? = some (bodies y.2.1, v') := by
      rw [ef, List.getElem?_append_right (by omega), h1]; rfl
    funext k'
    have same : (v'.priv j).received = (v₀.priv j).received := by rw [hv', hv₀]; unfold RoundLog.reply; split_ifs <;> rfl
    simp only [drawnAt, if_pos hj', residues, mixOwn, if_pos hC, corruptOwn, hf1, Option.elim, same]
    rfl
  · refine le_trans (potential_draw_set law t (Task.thin hG hb.1) X (residues t (mixOwn t h c z₁.1)) CR ∅ (Finset.filter_subset _ _)
      (Finset.disjoint_empty_right _)) ?_
    unfold potential
    simp only [Finset.sdiff_empty]
    exact mul_le_mul_of_nonneg_left (completion_empty t hK _) zero_le

theorem walk_zero (three : WalkThree) (law : ResidueLaw) (keeps : Keeps) (planned : Planned) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan)
    (hb : t.Batch) (hi : i ∈ t.signers) (m : CoordRuns G) (b : B.σ) (z : St (later G g)) (hz : z.1.Sane Task.plan) :
    Hop.val (step Task.plan (realMode G g)) (auditFin B z.1.runs.length)
      (runsBeside B (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m b) z ≤
      .ofReal Chain.dithered ^ (64 * #t.rounders) * .ofReal (80 * Real.exp (-(2 * 8027 / 500))) := by
  obtain ⟨s, k, hsk⟩ : ∃ s k, t.plan.party t i = .send s k := by
    obtain ⟨-, S, key', K, rfl⟩ := hb
    exact ⟨_, _, rfl⟩
  rw [hsk, early_fly_eq]
  unfold runsBeside
  rw [StateT.run_bind, serve_bind', Tool.Hyb.val_bind]
  refine le_trans (val_le_support _ _ (fun _ _ => .ofReal Chain.dithered ^ (64 * #t.rounders) *
    .ofReal (80 * Real.exp (-(2 * 8027 / 500)))) _ _ ?_) (le_of_eq (val_const' g _ _ _))
  intro q hq
  have hW := Wp.sound B ((((hand_rule (μ := realMode G g) (h := {}) hG hρ hb hz (.inl rfl)
      ⟨s, k, by rw [← hsk]; exact PartySteps.after_nil _⟩).and (first_numbers hG hρ hz {} {} 0 _)).both
    (steady_grows hG hρ z) ⟨hz, .refl _⟩ fun y m₁ z₁ hz₁ hh => And.intro hh hz₁)) b q hq
  obtain ⟨⟨⟨le, -, h2'⟩, hnum⟩, hz₁, hg₁⟩ := hW
  obtain ⟨⟨⟨y, m₁⟩, b'⟩, z₁⟩ := q
  dsimp only at le h2' hnum hz₁ hg₁ ⊢
  simp only [List.length_nil, if_true, show ¬ ((0 : ℕ) = 3) from by decide,
    show ¬ ((0 : ℕ) = 2) from by decide, false_and, or_self, if_false] at h2' ⊢
  by_cases hs : (sortMessages t y.2.1 Sends).Nonempty
  · rw [if_pos hs, StateT.run_pure]
    show Hop.val _ _ (Prog.ret ((_, m₁), b')) z₁ ≤ _
    rw [Tool.Hyb.val_ret]
    unfold auditFin
    rw [if_neg (by rintro ⟨⟨f, hf, hn⟩, -⟩; cases hf; exact hn hs)]
    exact zero_le
  rw [if_neg hs]
  unfold RoundLog.bound
  rw [if_neg (by simp), pure_bind]
  simp only [RoundLog.further, show ¬ ((0 : ℕ) = 6) from by decide, show ¬ (3 ≤ (0 : ℕ)) from by decide, and_false, if_false]
  set c' : Party G → ℕ := fun j => (y.2.2 j).1 with hc'
  set r₀ : Broadcast G := { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (c' j) else .inr 0 } with hr₀
  show Hop.val _ _ (Prog.serve _ (StateT.run (pure r₀ >>= fun r => coordBeforeCommit t key
    (k (RoundLog.reply t {} y.1 (bodies y.2.1) r 0).broadcast (RoundLog.reply t {} y.1 (bodies y.2.1) r 0).broadcast.list)
    (RoundLog.push {} (bodies y.2.1) (RoundLog.reply t {} y.1 (bodies y.2.1) r 0)) (RoundLog.reply t {} y.1 (bodies y.2.1) r 0) c') m₁) b') z₁ ≤ _
  rw [pure_bind]
  set v' := RoundLog.reply t {} y.1 (bodies y.2.1) r₀ 0 with hv'
  have ef : (RoundLog.push {} (bodies y.2.1) v').rounds = [] ++ [(bodies y.2.1, v')] := rfl
  have tied' := h2' hs (RoundLog.push {} (bodies y.2.1) v') v' ef (reply_formed (h₀ := {}) rfl _ _ _ nofun)
    (fun _ => by rw [hv', reply_r]; rfl)
  obtain ⟨g1, g2, g3, g4⟩ := digest_gots (t := t) ef
  have g5 : (RoundLog.push {} (bodies y.2.1) v').gots.dropLast = ([] : List (Got G)) := by simp [RoundLog.gots, ef]
  have hp' : k v'.broadcast v'.broadcast.list = (t.plan.party t i).after (RoundLog.push {} (bodies y.2.1) v').gots := by
    rw [g3, g1, g5, hsk, List.nil_append]; exact (PartySteps.after_nil _).symm
  have key := walk_one (key := key) B three law keeps planned hG hρ hb hi z.1.runs.length (RoundLog.push {} (bodies y.2.1) v') c' m₁ b'
    z₁ hz₁ (grows_length hg₁) tied' hnum (by rw [ef]; rfl) _ hp'
  rw [g4] at key
  exact key

end MoulinMajority.Find
