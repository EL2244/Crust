import ExactSeeds.SlotBatch.Proof.Prep.RealPage
/-! # The calls on a page: name, show, spoil and enter -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Sim
open Classical Finset Function ExactSeeds.SlotBatch.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {N : ℕ} {B : Batch.Program N} {Δ : Dealing B} {K : Link G Δ} {X : G.Profile} {L : Reading G N} {A : Mat}
  {M : G.Program → G.Matching} {t : St K} {rid : G.Dg} {y : Page K} {R : G.Record} {book : G.Dg → Option (Page K)} {b : G.Func}
variable (X L A M) in
/-- The call gives equal means on the functionality and on the simulator's program `p`. -/
def Fits (t : St K) (c : G.Adv) (p : Acts (G := G) Δ (Adv.Ans G c × (G.Dg → Option (Page K)))) : Prop :=
  ∀ F F', Agree X L A F F' → ∀ T,
    t.mean L A (fun s => mean (lawWith G.oracle.answer (adversary M c s) T) fun r => F (r.1.1, r.1.2, r.2)) =
      mean (lawWith (below' M L A Δ) p ((t.s, t.v), T)) fun r => F' (r.1.1, r.1.2, r.2)
variable (X L A) in
/-- The state in the course of a call on a page. -/
structure At (t : St K) (book : G.Dg → Option (Page K)) (b : G.Func) (rid : G.Dg) (y : Page K) (R : G.Record) : Prop where
  (inv : Inv X L A t) (rest : Rests L A t fun n => False ∨ n = rid) (book : t.book = update book rid (some y))
  (record : t.s.records rid = some R) (known : b.known = t.s.known)
namespace At
variable (h : At X L A t book b rid y R)
include h
theorem page : t.book rid = some y := by rw [h.book, update_self]
theorem ok : PageOk L A t rid y R := (h.inv.record rid R h.record).page y h.page
theorem mixed : (mix b (update book rid (some y))).records rid = some y.R ∧
    ∀ P, (mix b (update book rid (some y))).streams P rid = pick y.a (t.s.streams P rid) := by
  refine ⟨by simp only [mix, update_self]; rfl, fun P => ?_⟩
  rw [streams_eq (s' := mix b _) (h.inv.record rid R h.record).known h.known]
  simp only [mix, update_self]; rfl
theorem dressed (hid) : (t.dress hid).records rid = some (truly y.R R (pick (hid rid) (t.s.streams y.R.req.prog rid))) ∧
    ∀ P, (t.dress hid).streams P rid = pick (hid rid) (t.s.streams P rid) :=
  ⟨dress_some h.page h.record hid, fun _ => streams_eq (s' := t.dress hid) (h.inv.record rid R h.record).known rfl rid⟩
theorem joined : y.R.Joined ∧ ∀ τ, (truly y.R R τ).Joined :=
  ⟨fun j a c => h.ok.priv j ▸ h.ok.joined j (h.ok.req ▸ a) c, fun _ j a c => h.ok.joined j (h.ok.req ▸ a) c⟩
theorem drawn : (y.drawn || y.R.first.isSome) = y.drawn := by
  cases d : y.drawn
  · rw [h.ok.first, (h.ok.fresh d).2.1]; rfl
  · rfl
theorem noted {a c d e f g'}
    (kept : Kept { y.R with named := a, stage := c, given := d, terms := e, own := f, spoiled := g' }
      (pick y.a (t.s.streams y.R.req.prog rid)))
    (still : y.drawn = true → y.mended = false → a = y.R.named ∧ c = y.R.stage) :
    let y' : Page K := { y with R := { y.R with named := a, stage := c, given := d, terms := e, own := f, spoiled := g' } }
    At X L A (t.set rid y') book b rid y' R ∧ (t.set rid y').coord L A = t.coord L A :=
  have := h.inv.noted h.page h.record kept still
  ⟨⟨this.1, fun n z c => rests_set h.rest (t' := t.set rid _) rfl (note_self h.record).symm n z (by simpa using c),
    by rw [St.set, h.book, update_idem], h.record, h.known⟩, this.2⟩
end At
theorem mean_congr' {F F' : G.Func → ℝ≥0∞} {t' : St K} (c : t'.coord L A = t.coord L A)
    (e : ∀ hid ∈ (Subgaussian.pi (t.coord L A)).support, F (t.dress hid) = F' (t'.dress hid)) : t.mean L A F = t'.mean L A F' := by
  rw [St.mean, St.mean, c]; exact mean_congr _ e
theorem Settled.cases {s} (h : Settled L A s rid y) : (y.mended = true → y.R.spoiled ∨ ¬ Ties (y.note K L A s rid)) ∧
    (y.mended = false → Ties (y.note K L A s rid) ∧ (y.drawn = true → y.R.first ≠ none)) := by
  unfold Settled at h
  exact ⟨fun e => by rwa [if_pos e] at h, fun e => by rwa [if_neg (by simp [e])] at h⟩
theorem Settled.alike {s} (h : Settled L A s rid y) : y.mended = true ∨ Ties (y.note K L A s rid) := by
  cases e : y.mended
  exacts [.inr (h.cases.2 e).1, .inl rfl]

variable (g : Given X M K L A) (h : At X L A t book b rid y R)
include g h
theorem fits_show (s : Settled L A t.s rid y) (places) : Fits X L A M t (.show rid places) (played K L A M b (.show rid places) book rid y) :=
  fun F F' hF T => by
  rw [played, play_pure (a := (_, mix b _)) rfl, pure_bind]
  simp only [verdict, pure_bind, h.mixed.1, Option.getD_some, h.drawn]
  refine Eq.trans ?_ (tail_step g hF T _ h.inv h.rest h.book h.record h.known s.cases.1 fun u v => ⟨(s.cases.2 u).1, (s.cases.2 u).2 v⟩)
  refine mean_congr' rfl fun hid hh => ?_
  simp only [adversary, mean_lawWith_pure, (h.dressed hid).1, (h.dressed hid).2, h.mixed.2]
  congr 2
  funext p
  have al := page_alike g h.inv h.page h.record s.alike hh
  have some' : (∃ j x, R.priv j = some x) ↔ ∃ j x, y.R.priv j = some x :=
    exists_congr fun j => by rw [← Option.isSome_iff_exists, ← Option.isSome_iff_exists, h.ok.priv]
  split_ifs with c₁ c₂ c₂
  · obtain ⟨S, φ, w, l⟩ | ⟨how, o⟩ := c₂.2.2.2.1
    · have := (((h.inv.record rid R h.record).plain g).1.plain.roles p)
      rw [← h.ok.req, l] at this; exact this.elim
    · exact al.truth _ _ p how o c₂.2.2.1
  · exact (c₂ ⟨h.joined.1, c₁.2.1, c₁.2.2.1, c₁.2.2.2.1, some'.1 c₁.2.2.2.2⟩).elim
  · exact (c₁ ⟨h.joined.2 _, c₂.2.1, c₂.2.2.1, c₂.2.2.2.1, some'.2 c₂.2.2.2.2⟩).elim
  · rfl
theorem fits_name (s : Settled L A t.s rid y) (e) : Fits X L A M t (.name rid e) (played K L A M b (.name rid e) book rid y) :=
  fun F F' hF T => by
  rw [played, play_pure (a := ((), _)) rfl, pure_bind]
  simp only [verdict, pure_bind, h.mixed.1, h.joined.1, true_and]
  by_cases c : y.R.stage < y.R.req.prog.span
  · have hp := h.ok.req ▸ ((h.inv.record rid R h.record).plain g).1
    have late (u v) : False := (h.ok.passed u v).1.not_gt c
    obtain ⟨h', co⟩ := h.noted (d := y.R.given) (e := y.R.terms) (f := y.R.own) (g' := y.R.spoiled) (c := y.R.stage + 1)
      (a := fun p => if y.R.req.prog.round p = y.R.stage + 1 ∧ y.R.req.prog.target p = none then e p else y.R.named p)
      ⟨h.ok.kept.terms, h.ok.kept.own⟩ fun u v => (late u v).elim
    simp only [if_pos c, Setting.Func.note, update_self, Option.getD_some, h.drawn]
    refine Eq.trans ?_ (tail_step (t := t.set rid _) g hF T _ h'.inv h'.rest h'.book h'.record h'.known
      (fun u => (s.cases.1 u).imp_right fun n m => n ?_) fun u v => (late v u).elim)
    · refine mean_congr' co fun hid _ => ?_
      simp only [adversary, mean_lawWith_pure, (h.dressed hid).1, h.joined.2, true_and]
      rw [if_pos (show (truly _ _ _).stage < (truly _ _ _).req.prog.span from c), dress_set h.record]; rfl
    · have := ties_early hp m (Nat.le_succ _)
      rwa [note_named hp _ _ _ (e' := y.R.named) fun p a => if_neg fun z => by omega] at this
  · simp only [if_neg c, h.mixed.1, Option.getD_some, h.drawn]
    refine Eq.trans ?_ (tail_step g hF T _ h.inv h.rest h.book h.record h.known s.cases.1 fun u v => ⟨(s.cases.2 u).1, (s.cases.2 u).2 v⟩)
    refine mean_congr' rfl fun hid _ => ?_
    simp only [adversary, mean_lawWith_pure, (h.dressed hid).1, h.joined.2, true_and]
    rw [if_neg (show ¬ (truly _ _ _).stage < (truly _ _ _).req.prog.span from c)]
theorem played_spoil (m : y.mended = true ∨ y.R.first ≠ none ∧ Settled L A t.s rid y) :
    Fits X L A M t (.spoil rid) (played K L A M b (.spoil rid) book rid y) := fun F F' hF T => by
  have bare := (h.ok.req ▸ ((h.inv.record rid R h.record).plain g).1).plain.bare
  rw [played, play_pure rfl, pure_bind]
  simp only [verdict, pure_bind, h.mixed.1, h.mixed.2, h.joined.1, bare, not_false_eq_true, true_and]
  by_cases c : y.R.first = none
  · have u : y.mended = true := m.resolve_right fun a => a.1 c
    obtain ⟨e₁, e₂, e₃, -⟩ := h.ok.mended u
    obtain ⟨h', co⟩ := h.noted (a := y.R.named) (c := y.R.stage) (d := y.R.given) (e := y.R.terms) (f := y.R.own) (g' := True)
      ⟨h.ok.kept.terms, h.ok.kept.own⟩ fun _ _ => ⟨rfl, rfl⟩
    simp only [if_pos c, Setting.Func.note, update_self, Option.getD_some, h.drawn]
    refine Eq.trans ?_ (tail_step (t := t.set rid _) g hF T _ h'.inv h'.rest h'.book h'.record h'.known (fun _ => .inl trivial)
      fun v => by simp [u] at v)
    refine mean_congr' co fun hid hh => ?_
    have d : y.drawn = true := by by_contra n; have := (h.ok.fresh (by simpa using n)).2.2; simp [u] at this
    simp only [adversary, mean_lawWith_pure, (h.dressed hid).1, (h.dressed hid).2]
    rw [if_pos ⟨bare, h.joined.2 _, c⟩, dress_set h.record, (page_from g h.inv h.page h.record hh).1 d, e₃, e₁, e₂]; rfl
  · have s := (m.resolve_left fun u => c (h.ok.first ▸ (h.ok.mended u).2.2.2)).2
    simp only [if_neg c, h.mixed.1, Option.getD_some, h.drawn]
    refine Eq.trans ?_ (tail_step g hF T _ h.inv h.rest h.book h.record h.known s.cases.1 fun u v => ⟨(s.cases.2 u).1, (s.cases.2 u).2 v⟩)
    refine mean_congr' rfl fun hid _ => ?_
    simp only [adversary, mean_lawWith_pure, (h.dressed hid).1]
    rw [if_neg fun a => c a.2.2]
theorem fits_spoil (s : Settled L A t.s rid y) : Fits X L A M t (.spoil rid) (paged K L A M b (.spoil rid) book rid y) := by
  unfold paged
  split_ifs with c
  · have e : y.mended = false := by simpa using c.2.2
    refine fun F F' hF T => step_mend g h.inv h.page h.record (by by_contra n; exact (s.cases.2 e).2 (by simpa using n) c.2.1) h.known _ T _ _
      fun t' y' i s' bk u _ _ => played_spoil g (R := { R with spoiled := True }) ⟨i, fun n z c => rests_set h.rest bk s' n z
        (by simpa using c), by rw [bk, h.book, update_idem], by rw [s']; exact update_self rid _ t.s.records, s' ▸ h.known⟩ (.inl u) F F' hF T
  · refine played_spoil g h ?_
    cases u : y.mended
    exacts [.inr ⟨fun a => c ⟨rfl, a, by simp [u]⟩, s⟩, .inl rfl]
theorem fits_enter (s : Settled L A t.s rid y) {i n r} (e off) (hs : t.s.stand i n = .going rid r) (bs : b.stand i n = .going rid r)
    (be : b.entry i n = blank (t.s.entry i n)) : Fits X L A M t (.enter i n e off) (played K L A M b (.enter i n e off) book rid y) :=
  fun F F' hF T => by
  have hi := (h.inv.going i n rid r hs).1
  have same (a : G.Replies) (real : ∀ hid, adversary M (.enter i n e off) (t.dress hid) = pure (a, t.dress hid))
      (sim : adversary M (.enter i n e off) (mix b (update book rid (some y))) = pure (a, mix b (update book rid (some y)))) :
      (t.mean L A fun s => mean (lawWith G.oracle.answer (adversary M (.enter i n e off) s) T) fun r => F (r.1.1, r.1.2, r.2)) =
      mean (lawWith (below' M L A Δ) (played K L A M b (.enter i n e off) book rid y) ((t.s, t.v), T)) fun r => F' (r.1.1, r.1.2, r.2) := by
    rw [played, play_pure sim, pure_bind]
    simp only [verdict, h.mixed.1, Option.getD_some, h.drawn]
    rw [if_pos (show (mix b _).stand i n = b.stand i n from rfl), pure_bind]
    refine Eq.trans ?_ (tail_step g hF T _ h.inv h.rest h.book h.record h.known s.cases.1 fun u v => ⟨(s.cases.2 u).1, (s.cases.2 u).2 v⟩)
    exact mean_congr' rfl fun hid _ => by rw [real, mean_lawWith_pure]
  have r₁ (hid) : (t.dress hid).stand i n = .going rid r := hs
  have r₂ : (mix b (update book rid (some y))).stand i n = .going rid r := bs
  cases ee : t.s.entry i n with
  | none =>
    refine same 0 (fun hid => ?_) ?_
    · simp only [adversary, r₁, show (t.dress hid).entry i n = none from ee]
    · simp only [adversary, r₂, show (mix b _).entry i n = none from be.trans (by rw [ee]; rfl)]
  | some en =>
    obtain ⟨en', be⟩ : ∃ z, (mix b (update book rid (some y))).entry i n = some z := ⟨_, be.trans (by rw [ee]; rfl)⟩
    have r₃ (hid) : (t.dress hid).entry i n = some en := ee
    have pr := h.ok.priv i
    cases px : R.priv i with
    | none =>
      have : y.R.priv i = none := by simpa [px] using pr
      refine same 0 (fun hid => ?_) (by simp only [adversary, r₂, be, h.mixed.1, this])
      simp only [adversary, r₁, r₃, (h.dressed hid).1, show (truly y.R R _).priv i = none from px]
    | some x =>
      obtain ⟨x', px'⟩ := Option.isSome_iff_exists.1 (pr.symm.trans (by rw [px]; rfl))
      have r₄ (τ) : (truly y.R R τ).priv i = some x := px
      by_cases c : i ∈ y.R.req.prog.preparers ∧ r ≤ y.R.req.prog.depth + 1 ∧ r ≤ y.R.stage + 1
      swap
      · refine same 0 (fun hid => ?_) (by simp only [adversary, r₂, be, h.mixed.1, px', if_neg c])
        simp only [adversary, r₁, r₃, (h.dressed hid).1, r₄]
        exact if_neg c
      have hp := (h.ok.req ▸ ((h.inv.record rid R h.record).plain g).1).plain
      let o (u) := y.R.enter (pick y.a (t.s.streams y.R.req.prog rid)) x' i r (y.R.extend i r e)
        (en' (y.R.req.prog.early i (Setting.Program.held i (pick y.a (t.s.streams y.R.req.prog rid))))) off u
      let s' : G.Func := { t.s with stand := Setting.put t.s.stand i n (.going rid (r + 1)), entry := Setting.put t.s.entry i n none }
      have real (hid) (hh : hid ∈ (Subgaussian.pi (t.coord L A)).support) (u z) := enter_eq hp h.ok.kept h.ok.priv
        (page_alike g h.inv h.page h.record s.alike hh) hi (x := x) px' r (y.R.extend i r e) z
        (en' (y.R.req.prog.early i (Setting.Program.held i (pick y.a (t.s.streams y.R.req.prog rid))))) off u
      obtain ⟨hid₀, h₀⟩ := (Subgaussian.pi (t.coord L A)).support_nonempty
      trans mean (unif G.Replies) fun u => mean (Subgaussian.pi (t.coord L A)) fun hid =>
        F ((o u).1, { (t.set rid { y with R := (o u).2 }).dress hid with stand := s'.stand, entry := s'.entry }, T)
      · refine Eq.trans (mean_congr _ fun hid hh => ?_) (mean_comm ..)
        have st (σ) : (t.dress hid).streams (truly y.R R σ).req.prog rid = pick (hid rid) (t.s.streams y.R.req.prog rid) :=
          (h.dressed hid).2 _
        simp only [adversary, r₁, r₃, (h.dressed hid).1, st, r₄]
        rw [if_pos (by exact c), mean_lawWith_map, mean_lawWith_sample]
        refine congrArg _ (funext fun u => ?_)
        rw [show (truly y.R R _).extend i r e = y.R.extend i r e from rfl, (real hid hh u _).1, dress_set h.record]; rfl
      · rw [played, play]
        simp only [adversary, r₂, be, h.mixed.1, h.mixed.2, px', if_pos c, via_map, via_sample, bind_map_left, mean_lawWith_sample_seq,
          verdict, Setting.put, update_self, bs, Setting.Stand.going.injEq, Nat.add_eq_left, one_ne_zero, and_false, if_false,
          Setting.Func.note, Option.getD_some]
        refine congrArg _ (funext fun u => ?_)
        obtain ⟨h', co⟩ := h.noted (real hid₀ h₀ u (en (y.R.req.prog.early i fun _ => none))).2 fun _ _ => ⟨rfl, rfl⟩
        have mv := h'.inv.keep (s := s') rfl rfl (fun _ _ => rfl) (fun _ _ a => .inl a) h.inv.salt h.inv.made h.inv.store
          (fun j m q a => (put_cases a).elim (fun a => nomatch a.2.2) (h.inv.joining _ _ _))
          (fun j m q w a => (put_cases a).elim (fun a => by cases a.2.2; exact a.1 ▸ h.inv.going i n rid r hs) (h.inv.going _ _ _ _))
          h.inv.went
        rw [mean_call_pure (a := ((), s', t.v)) _ _ _ (by simp only [preparing, hs]; rfl),
          show (y.drawn || (o u).2.first.isSome) = y.drawn from h.drawn]
        refine Eq.trans ?_ (tail_step (t := (t.set rid _).side s') g hF T _ mv.1 (mv.2.2.1 _ h'.rest) h'.book h.record h.known
          s.cases.1 fun u v => ⟨(s.cases.2 u).1, (s.cases.2 u).2 v⟩)
        rw [St.mean, mv.2.1, co]; rfl
end ExactSeeds.SlotBatch.Prep.Proof.Sim
