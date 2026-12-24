import Refine.Rime.Proof.KeygenTake
/-! # keygen.rs: Start, the replies and the coordinator's calls meet their claims -/
noncomputable section
namespace Rime.Tie.Keygen
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime
open Rime.Encoding hiding bytes_length bytes_inj
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p : Description (G φ κ)}
attribute [-simp] above_length
set_option linter.unusedSectionVars false

/-- The code's run holds the model's run of party i with the seed s. -/
def IsRun (O : Oracles φ κ) (p : Description (G φ κ)) (i : Party (G φ κ)) (s : Key) (a : keygen.KeyGen) : Run (G φ κ) → Prop
  | .one draw rs mine => Core O p i s a draw rs ∧ IsBoard O p a.run .one ∧ bytes a.mine.val = eb (φ := φ) (κ := κ) (.one mine)
  | .two draw rs vw₁ e₁ mine => Core O p i s a draw rs ∧ IsBoard O p a.run (.two vw₁ e₁) ∧ dig a.dz = hk O (.draw draw vw₁ .kem) ∧
      bytes a.mine.val = signedBytes mine
  | .three draw rs vw₁ vw₂ e₁ rho sid ps mine => Core O p i s a draw rs ∧ IsBoard O p a.run (.three vw₂ rho sid) ∧
      dig a.dz = hk O (.draw draw vw₁ .kem) ∧ (Holds a.run 1 fun j => .one (e₁ j)) ∧
      bytes a.upper.val = flat ((above i).map fun j => hk O (.pairKey (ps j))) ∧ bytes a.mine.val = eb (.three mine) ∧ Shaped i (.three mine)
  | .four draw rs vw₂ vw₃ rho sid e₃ ps got mine => Core O p i s a draw rs ∧ IsBoard O p a.run (.four vw₂ vw₃ rho sid e₃) ∧
      bytes a.lower.val = flat ((below i).map fun j => hk O (.pairKey (ps j))) ∧
      bytes a.upper.val = flat ((above i).map fun j => hk O (.pairKey (ps j))) ∧ owned a.deals.val = (below i).map (fun j => flat (got j)) ∧
      (∀ j ∈ below i, (got j).length = (sent j i).length) ∧ bytes a.mine.val = eb (φ := φ) (κ := κ) (.four mine) ∧ Shaped i (.four mine)
/-- What a reply gives, against the model's message and next run. -/
def Goes (O : Oracles φ κ) (p : Description (G φ κ)) (i : Party (G φ κ)) (s : Key) :
    keygen.Next → Model.Message ρ (φ.world κ) × Option (Run (G φ κ)) → Prop
  | .Round next m, (e, some next') => bytes m.val = messageBytes e ∧ IsRun O p i s next next'
  | .Certified m, (e, none) => bytes m.val = messageBytes e
  | _, _ => False
theorem Core.move {i : Party (G φ κ)} {s a draw rs} (h : Core O p i s a draw rs) {a' : keygen.KeyGen} (hd : IsDesc O a'.run.d p)
    (e : a'.i = a.i ∧ a'.seed = a.seed ∧ a'.root = a.root ∧ a'.role = a.role) : Core O p i s a' draw rs :=
  ⟨hd, e.1 ▸ h.party, e.2.1 ▸ h.seed, e.2.2.1 ▸ h.root, e.2.2.2 ▸ h.role⟩
/-- A reply is the outcome of take, then the certification or the next message. -/
theorem reply_of (a : keygen.KeyGen) (b : Slice U8) {post : Res keygen.Next → Prop}
    (h : keygen.KeyGen.take a b ⦃ r a' => (∀ e, r = .Err e → post (.Err e)) ∧ (r = .Ok () → if 4 < a'.run.round.val then
      keygen.KeyGen.certify a' ⦃ r => (∀ e, r = .Err e → post (.Err e)) ∧ ∀ m, r = .Ok m → post (.Ok (.Certified m)) ⦄ else
      keygen.KeyGen.message a' ⦃ r a2 => (∀ e, r = .Err e → post (.Err e)) ∧ ∀ m, r = .Ok m → post (.Ok (.Round a2 m)) ⦄) ⦄) :
    keygen.KeyGen.reply a b ⦃ post ⦄ := by
  unfold keygen.KeyGen.reply
  refine spec_bind h ?_
  rintro ⟨_ | e, a'⟩ ⟨h1, h2⟩
  swap
  · simp only [uncurry, branch_err, bind_tc_ok, residual_err, spec_ok]; exact h1 e rfl
  simp only [uncurry, branch_ok, bind_tc_ok]
  have h3 := h2 rfl
  split_ifs at h3 ⊢ with c1 c2 c2
  · refine spec_bind h3 ?_
    rintro (m | e) ⟨h4, h5⟩
    · simp only [branch_ok, bind_tc_ok, spec_ok]; exact h5 m rfl
    · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; exact h4 e rfl
  · exact absurd c1 c2
  · exact absurd c2 c1
  · refine spec_bind h3 ?_
    rintro ⟨m | e, a2⟩ ⟨h4, h5⟩
    · simp only [uncurry, branch_ok, bind_tc_ok, spec_ok]; exact h5 m rfl
    · simp only [uncurry, branch_err, bind_tc_ok, residual_err, spec_ok]; exact h4 e rfl
theorem matches_split {α β γ δ : Type} {r : Res α} {o : Option β} {w w' : Why} {P : α → β → Prop} {f : α → γ} {g : β → δ} {Q : γ → δ → Prop}
    (h : Matches r o w P) (hw : o = none → w = w') (hQ : ∀ x y, o = some y → P x y → Q (f x) (g y)) :
    (∀ e, r = .Err e → Matches (.Err e) (o.map g) w' Q) ∧ ∀ m, r = .Ok m → Matches (.Ok (f m)) (o.map g) w' Q := by
  rcases o with _ | y
  · obtain ⟨e, rfl, he⟩ := h
    exact ⟨fun _ c => by cases c; exact ⟨e, rfl, hw rfl ▸ he⟩, fun _ c => by cases c⟩
  · obtain ⟨x, rfl, hx⟩ := h
    exact ⟨fun _ c => (by cases c), fun _ c => by cases c; exact ⟨_, rfl, hQ x y rfl hx⟩⟩
theorem matches_imp {α β : Type} {r : Res α} {o : Option β} {w : Why} {P Q : α → β → Prop} (h : Matches r o w P) (f : ∀ x y, P x y → Q x y) :
    Matches r o w Q := by
  cases o
  · exact h
  · obtain ⟨x, e, u⟩ := h
    exact ⟨x, e, f _ _ u⟩
theorem bare [Free] (k : ℕ) : Bare k := .inr (.inr (.inr Free.out))
theorem bind_map {α β γ : Type} (o : Option α) (x : Option β) (g : β → γ) : (o.bind fun _ => x.map g) = (o.bind fun _ => x).map g := by
  cases o <;> rfl
theorem refused_post {α β : Type} {w : Why} {Q : α → β → Prop} {r : Res Unit} {A : Prop} (h : Refuses r w) :
    (∀ e, r = .Err e → Matches (.Err e : Res α) none w Q) ∧ (r = .Ok () → A) := by
  obtain ⟨e, rfl, he⟩ := h
  exact ⟨fun _ c => by cases c; exact ⟨e, rfl, he⟩, fun c => by cases c⟩

theorem loads_nobody {P : Public (G φ κ)} {i : Party (G φ κ)} {l z} (h : run O () (load P i l) = some z) : loadBlame O P i l = .nobody := by
  rw [run_load] at h
  split_ifs at h with c
  obtain ⟨h1, h2, h3, h4, h5⟩ := c
  have none : ∀ Q : Party (G φ κ) → Prop, (∀ j, ¬ Q j) → unnamed (parties _) Q = none := fun Q hQ => by simp [unnamed, hQ]
  rw [loadBlame_eq, if_neg (not_not.2 h1), none _ fun j c => c.2 (h2 j ((mem_others ..).2 c.1)),
    none _ fun j ⟨C, a, _, c⟩ => by simpa [c] using h3 C a,
    none _ fun j ⟨C, a, _, x, b, c⟩ => c (by rw [← h4 C a, pieceOr, show drawnAt O P i l C = some x from b]; rfl), if_pos h5]
  rfl

variable (hX : Computes φ O) {i : Party (G φ κ)} {s : Key} {a : keygen.KeyGen} {draw rs : Dig} (b : Slice U8)
include hX
theorem reply_one {mine e} (h : IsRun O p i s a (.one draw rs mine)) (hy : IsReply i (.one draw rs mine) (bytes b.val) (.one e)) :
    keygen.KeyGen.reply a b ⦃ r => Matches r (run O () (Model.round tests p s i (.one draw rs mine) (.one e)))
      (roundBlame O p i (.one draw rs mine) (.one e)) (Goes O p i s) ⦄ := by
  obtain ⟨hc, hb, hm⟩ := h
  rw [run_one O p s i draw rs mine e hy.1.2]
  refine reply_of a b (take_front hX hc b (.inl hb.round) (hb.round ▸ hy.1) hy.2 (fun c => ?_) (fun c => by rw [hb.round] at c; cases c) fun _ l c hl => ?_)
  · have : e i ≠ mine := fun d => c (by rw [hm, ← d]; rfl)
    rw [if_neg fun d => this d.1]
    exact refused_post ⟨_, rfl, by simp [roundBlame, this, why]⟩
  have h1 : e i = mine := one_inj (c.trans hm)
  refine spec_mono (close_spec hX hb l rfl (.inl rfl) hl) ?_
  rintro ⟨r, t⟩ hr
  simp only [heardOf, Board.close] at hr
  rcases ho : firstBlame O p e with _ | w <;> rw [ho] at hr
  swap
  · rw [if_neg fun d => by cases d.2]
    exact refused_post (by simpa [roundBlame, h1, ho] using hr.1)
  obtain ⟨rfl, h2, h3⟩ := hr
  rw [if_pos ⟨h1, rfl⟩]
  refine ⟨fun _ c => (by cases c), fun _ => ?_⟩
  have h4 : t.round.val = 2 := h2.round
  rw [if_neg (by simp [h4])]
  unfold keygen.KeyGen.message
  rw [show t.round = 2#u16 from UScalar.eq_of_val_eq h4]
  have hc' : Core O p i s { a with run := t } draw rs := hc.move h2.desc ⟨rfl, rfl, rfl, rfl⟩
  refine spec_mono (second_spec hX hc' h2.last.1 h4) ?_
  rintro ⟨r, a2⟩ hr
  refine matches_split hr (fun _ => by simp [roundBlame, h1, ho]) ?_
  rintro m x - ⟨h5, dz, rfl, h6⟩
  exact ⟨h5, hc.move h2.desc ⟨rfl, rfl, rfl, rfl⟩, h2, h6, h5⟩
theorem reply_two {vw₁ e₁ mine e} (h : IsRun O p i s a (.two draw rs vw₁ e₁ mine))
    (hy : IsReply i (.two draw rs vw₁ e₁ mine) (bytes b.val) (.two e)) :
    keygen.KeyGen.reply a b ⦃ r => Matches r (run O () (Model.round tests p s i (.two draw rs vw₁ e₁ mine) (.two e)))
      (roundBlame O p i (.two draw rs vw₁ e₁ mine) (.two e)) fun n y => Goes O p i s n y ∧ ∀ a' m, n = .Round a' m →
        bytes a'.upper_links.val = digs ((above i).map (upAt O i draw (viewOf O vw₁ 2 fun j => .two (e j).1) fun j => (e j).1)) ⦄ := by
  obtain ⟨hc, hb, hz, hm⟩ := h
  rw [run_two O p s i draw rs vw₁ e₁ mine e]
  refine reply_of a b (take_front hX hc b (.inr (.inl hb.round)) (hb.round ▸ hy.1) hy.2 (fun c => ?_) (fun c => by rw [hb.round] at c; cases c) fun _ l c hl => ?_)
  · have : e i ≠ mine := fun d => c (by rw [hm, ← d]; rfl)
    rw [if_neg fun d => this d.1]
    exact refused_post ⟨_, rfl, by simp [roundBlame, this, why]⟩
  have h1 : e i = mine := signed_inj (c.trans hm)
  refine spec_mono (close_spec hX hb l rfl (.inr (.inl rfl)) hl) ?_
  rintro ⟨r, t⟩ hr
  simp only [heardOf, Board.close] at hr
  rcases ho : secondBlame O p vw₁ e₁ e with _ | w <;> erw [ho] at hr
  swap
  · rw [if_neg fun d => by cases d.2]
    exact refused_post (by simpa [roundBlame, h1, ho] using hr.1)
  obtain ⟨rfl, h2, h3⟩ := hr
  rw [if_pos ⟨h1, rfl⟩]
  refine ⟨fun _ c => (by cases c), fun _ => ?_⟩
  have h4 : t.round.val = 3 := h2.round
  rw [if_neg (by simp [h4])]
  unfold keygen.KeyGen.message
  rw [show t.round = 3#u16 from UScalar.eq_of_val_eq h4]
  have hc' : Core O p i s { a with run := t } draw rs := hc.move h2.desc ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h5, h6, h7⟩ := h2.shows
  have hval : ∀ j, φ.valid (e j).1.ek := fun j => by
    rw [secondBlame, orElse_none, orElse_none, unnamed_none, naming_none] at ho
    exact not_not.1 (ho.2.1 j (mem_parties j))
  refine spec_mono (third_spec hX hc' h5 (e := fun j => (e j).1) (Holds.last hl.1 h3 hb.closed) hval) ?_
  rintro ⟨r, a2⟩ hr
  dsimp only [uncurry'] at hr
  rw [h6, h7] at hr
  refine matches_split hr (fun _ => by simp [roundBlame, h1, ho]) ?_
  rintro m E hE ⟨h8, u, g, y, rfl, h9, h10, h11⟩
  refine ⟨⟨h8, hc.move h2.desc ⟨rfl, rfl, rfl, rfl⟩, h2, hz, hb.shows.2.push h3, h10.trans (congrArg flat ?_), h9, third_shaped i _ _ _ _ _ _ hE⟩,
    fun _ _ c => by cases c; exact h11⟩
  exact List.map_congr_left fun j hj => by beta_reduce; rw [if_pos ((mem_above ..).1 hj)]
theorem reply_three [Free] {vw₁ vw₂ e₁ rho sid ps mine e x} (h : IsRun O p i s a (.three draw rs vw₁ vw₂ e₁ rho sid ps mine))
    (hy : IsReply i (.three draw rs vw₁ vw₂ e₁ rho sid ps mine) (bytes b.val) (.three e x)) :
    keygen.KeyGen.reply a b ⦃ r => Matches r (run O () (Model.round tests p s i (.three draw rs vw₁ vw₂ e₁ rho sid ps mine) (.three e x)))
      (roundBlame O p i (.three draw rs vw₁ vw₂ e₁ rho sid ps mine) (.three e x)) (Goes O p i s) ⦄ := by
  obtain ⟨hc, hb, hz, h0, hu, hm, hs⟩ := h
  rw [run_three O p s i draw rs vw₁ vw₂ x e₁ rho sid ps mine e hy.1]
  refine reply_of a b (take_front hX hc b (.inr (.inr (.inl hb.round))) (hb.round ▸ hy.1) hy.2 (fun c => ?_) (fun _ l q c hl hq => ?_) fun c => absurd hb.round c)
  · have : e i ≠ mine := fun d => c (by rw [hm, ← d]; rfl)
    rw [if_neg fun d => this d.1]
    exact refused_post ⟨_, rfl, by simp [roundBlame, this, why]⟩
  have h1 : e i = mine := three_inj (hy.1.2.1 i) hs (c.trans hm)
  obtain ⟨⟨v0, v1, hv⟩, -⟩ := hb.shows
  have hw : roundBlame O p i (.three draw rs vw₁ vw₂ e₁ rho sid ps mine) (.three e x) = (unnamed (below i)
      (fun j => ¬ Tagged O i draw vw₁ vw₂ x e j) <|> unnamed (below i) fun j => ¬ Dealt O p i draw vw₁ vw₂ x e₁ j).getD .nobody := by
    rw [roundBlame, if_neg (not_not.2 h1)]; rfl
  rw [hw]
  refine spec_mono (take_deals_spec hX hc (by rw [hv]; rfl) hz _ q (by rw [deref_val]; exact hl.1) hy.1.2.2 hq h0) ?_
  rintro ⟨r, a1⟩ hr
  dsimp only [uncurry'] at hr ⊢
  rcases ho : (unnamed (below i) (fun j => ¬ Tagged O i draw vw₁ vw₂ x e j) <|>
    unnamed (below i) fun j => ¬ Dealt O p i draw vw₁ vw₂ x e₁ j) with _ | w <;> rw [ho] at hr
  swap
  · obtain ⟨y, rfl, hy'⟩ := hr
    refine ⟨fun _ c => ?_, fun c => by cases c⟩
    cases c
    rw [if_neg fun d => by
      rw [orElse_none.2 ⟨unnamed_none.2 fun j hj => not_not.2 (d.2.1 j hj), unnamed_none.2 fun j hj => not_not.2 (d.2.2 j hj)⟩] at ho; cases ho]
    exact refused_post ⟨y, rfl, hy'⟩
  obtain ⟨rfl, k, g, d, rfl, h2, h3, -⟩ := hr
  rw [orElse_none, unnamed_none, unnamed_none] at ho
  rw [if_pos ⟨h1, fun j hj => not_not.1 (ho.1 j hj), fun j hj => not_not.1 (ho.2 j hj)⟩]
  refine ⟨fun _ c => (by cases c), fun _ => spec_mono (close_spec hX hb l rfl (.inr (.inr (.inl rfl))) hl) ?_⟩
  rintro ⟨r, t⟩ ⟨rfl, h4, h5⟩
  refine ⟨fun _ c => (by cases c), fun _ => ?_⟩
  have h6 : t.round.val = 4 := h4.round
  rw [if_neg (by simp [h6])]
  unfold keygen.KeyGen.message
  rw [show t.round = 4#u16 from UScalar.eq_of_val_eq h6]
  have hc' : Core O p i s { a with lower := k, lower_links := g, deals := d, run := t } draw rs := hc.move h4.desc ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨u0, u1, hv'⟩, -⟩ := h4.shows
  refine spec_bind (fourth_spec hX hc' (by rw [hv']; rfl)) ?_
  rintro ⟨m, a2⟩ ⟨h7, rfl⟩
  refine (spec_ok _).2 ⟨fun _ c => (by cases c), fun _ c => ?_⟩
  cases c
  refine ⟨_, rfl, h7, hc.move h4.desc ⟨rfl, rfl, rfl, rfl⟩, h4, h3.trans (congrArg flat ?_), hu.trans (congrArg flat ?_),
    h2.trans ?_, fun j hj => ?_, h7, opening_shaped vw₂⟩
  · exact List.map_congr_left fun j hj => by beta_reduce; rw [if_pos ((mem_below ..).1 hj)]
  · exact List.map_congr_left fun j hj => by beta_reduce; rw [if_neg (not_lt.2 ((mem_above ..).1 hj).le)]
  · exact List.map_congr_left fun j hj => by beta_reduce; rw [if_pos ((mem_below ..).1 hj)]
  · beta_reduce
    rw [if_pos ((mem_below ..).1 hj), gotAt, hide_length _ _ (hy.1.2.2 j hj ▸ sent_width j i), hy.1.2.2 j hj]
theorem reply_four [Free] {vw₂ vw₃ rho sid e₃ ps got mine e} (h : IsRun O p i s a (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine))
    (hy : IsReply i (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) (bytes b.val) (.four e)) :
    keygen.KeyGen.reply a b ⦃ r => Matches r (run O () (Model.round tests p s i (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) (.four e)))
      (roundBlame O p i (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) (.four e)) (Goes O p i s) ⦄ := by
  obtain ⟨hc, hb, g1, g2, g3, g4, hm, hs⟩ := h
  rw [run_four O p s i draw rs vw₂ vw₃ rho sid e₃ ps got hc.desc.row.mem mine e hy.1.2]
  refine reply_of a b (take_front hX hc b (bare _) (hb.round ▸ hy.1) hy.2 (fun c => ?_) (fun c => by rw [hb.round] at c; cases c) fun _ l c hl => ?_)
  · have : e i ≠ mine := fun d => c (by rw [hm, ← d]; rfl)
    rw [if_neg fun d => this d.1]
    exact refused_post ⟨_, rfl, by simp [roundBlame, this, why]⟩
  have h1 : e i = mine := four_inj (hy.1.2 i) hs (c.trans hm)
  refine spec_mono (close_spec hX hb l rfl (bare _) hl) ?_
  rintro ⟨r, t⟩ hr
  simp only [heardOf, Board.close] at hr
  rcases ho : fourthBlame O vw₂ e₃ e with _ | w <;> rw [ho] at hr
  swap
  · rw [if_neg fun d => by cases d.2]
    exact refused_post (by simpa [roundBlame, h1, ho] using hr.1)
  obtain ⟨rfl, h2, h3⟩ := hr
  rw [if_pos ⟨h1, rfl⟩]
  refine ⟨fun _ c => (by cases c), fun _ => ?_⟩
  have h4 : t.round.val = 5 := h2.round
  rw [if_pos (by simp [h4])]
  have hc' : Core O p i s { a with run := t } draw rs := hc.move h2.desc ⟨rfl, rfl, rfl, rfl⟩
  refine spec_mono (certify_spec hX hc' g1 g2 g3 g4 h2) fun r hr => ?_
  rw [bind_map]
  refine matches_split hr (fun _ => ?_) fun m x _ h5 => h5
  have hw : roundBlame O p i (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) (.four e) =
      loadBlame O (published O vw₂ e₃ e rho sid) i (secretAt O i rs ps got) := by
    rw [roundBlame, if_neg (not_not.2 h1), ho]; rfl
  rw [hw]
  rcases hL : run O () (load (published O vw₂ e₃ e rho sid) i (secretAt O i rs ps got)) with _ | z
  · rfl
  · exact (loads_nobody hL).symm
theorem reply_spec [Free] {a' : Run (G φ κ)} (h : IsRun O p i s a a') : keygen.KeyGen.reply a b ⦃ r =>
    ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y →
      Matches r (run O () (Model.round tests p s i a' y)) (roundBlame O p i a' y) (Goes O p i s) ⦄ := by
  obtain ⟨draw, rs, hc, hk⟩ : ∃ draw rs, Core O p i s a draw rs ∧ a.run.round.val = roundOf a' := by
    cases a' <;> exact ⟨_, _, h.1, h.2.1.round⟩
  by_cases c : ∃ y, IsReply i a' (bytes b.val) y
  · refine spec_mono (spec_all c (Q := fun y r => Matches r (run O () (Model.round tests p s i a' y)) (roundBlame O p i a' y) (Goes O p i s)) ?_)
      fun r hr => ⟨fun n => let ⟨y, hy⟩ := c; absurd hy (n y), hr⟩
    intro y hy
    cases a' <;> cases y <;> first
      | exact reply_one hX b h hy | exact spec_mono (reply_two hX b h hy) fun _ u => matches_imp u fun _ _ w => w.1 | exact reply_three hX b h hy | exact reply_four hX b h hy
      | (have := hy.1; simp [Fits, roundOf] at this)
  · refine reply_of a b (spec_mono (take_none hc b fun d => c (exists_reply i a' _ (by rw [← hk, ← replyWire_eq i (bare _), d, Rust.bytes_length]))) ?_)
    rintro ⟨r, a1⟩ rfl
    exact ⟨fun _ e => by cases e; exact ⟨fun _ => ⟨_, rfl, rfl⟩, fun y hy => absurd ⟨y, hy⟩ c⟩, fun e => by cases e⟩
omit b
theorem start_spec (hρ : ρ ∈ served) (hp : Names p) (d : Slice U8) (hd : bytes d.val = paramsBytes (wire φ κ) p) (s fresh : Array U8 32#usize) :
    keygen.KeyGen.start s d fresh ⦃ r => ((∀ i, ¬ Lists O p i (key s)) → Refuses r .nobody) ∧ ∀ i, Lists O p i (key s) →
      Matches r (run O (key fresh) (Model.round1 p (key s) i)) .nobody fun x y => bytes x.2.val = messageBytes y.1 ∧ IsRun O p i (key s) x.1 y.2 ⦄ := by
  unfold keygen.KeyGen.start
  refine spec_bind (read_desc hX hρ hp d hd) ?_
  rintro _ ⟨x, rfl, hx⟩
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (party_of_desc hX hx s) fun r ⟨h1, h2⟩ => ?_
  by_cases c : ∃ i, Lists O p i (key s)
  swap
  · obtain ⟨e, rfl, he⟩ := h1 (not_exists.1 c)
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨fun _ => ⟨e, rfl, he⟩, fun i hi => absurd ⟨i, hi⟩ c⟩
  obtain ⟨i, hi⟩ := c
  obtain ⟨j, rfl, hj⟩ := h2 i hi
  simp only [branch_ok, bind_tc_ok, lift, wiped_eq, vec_clone]
  refine spec_bind (hk_short "run" "rime/keygen/run" _ (by decide) (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (part_short hf _ (key_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ (key_slice _) (by simp) (by simp)) fun f hf => ?_
  rw [hx.pid] at hf
  refine spec_bind (secret_frame hX hf.1 _) fun w hw => spec_bind (new_board hx) fun t ht => ?_
  have hw' : dig w = hk O (.run (key s) (pid O p) (key fresh)) := dig_of hw
  step as ⟨s1, hs1⟩
  have hs' : key s1 = key s := key_of (by rw [hs1, key_bytes]; simp)
  refine spec_bind (draw_spec hw' ht.last.1 "role" _ (by decide) (by decide)) fun f hf => spec_bind (secret_frame hX hf.1 _) fun z hz => ?_
  have hz' : dig z = hk O (.draw (hk O (.run (key s) (pid O p) (key fresh))) (pid O p) .role) := dig_of hz
  refine spec_bind (first_entry_spec hX (i := i) ⟨ht.desc, hj, hs', hw', hz'⟩ ht.last.1) fun m hm => (spec_ok _).2 ⟨fun n => absurd hi (n i), ?_⟩
  intro i' hi'
  obtain rfl : i' = i := hp.2 (hi'.2.trans hi.2.symm)
  rw [run_round1]
  exact ⟨_, rfl, hm, ⟨ht.desc, hj, hs', hw', hz'⟩, ht, hm⟩

/-! ## The claims -/
variable (hρ : ρ ∈ served) (hp : Names p) (d : Slice U8) (hd : bytes d.val = paramsBytes (wire φ κ) p) (R : Links φ κ)
include hρ hp hd
theorem keys_start (hR : R.run = IsRun O p) : ∀ i s fresh, Lists O p i (key s) → keygen.KeyGen.start s d fresh ⦃ r =>
    Matches r (run O (key fresh) (Model.round1 p (key s) i)) .nobody fun x y => bytes x.2.val = messageBytes y.1 ∧ R.run i (key s) x.1 y.2 ⦄ :=
  fun i s fresh hi => hR ▸ spec_mono (start_spec hX hρ hp d hd s fresh) fun _ h => h.2 i hi
theorem keys_unlisted : ∀ s fresh, (∀ i, ¬ Lists O p i (key s)) → keygen.KeyGen.start s d fresh ⦃ r => Refuses r .nobody ⦄ :=
  fun s fresh hi => spec_mono (start_spec hX hρ hp d hd s fresh) fun _ h => h.1 hi
omit hρ hp hd in
theorem keys_reply [Free] (hR : R.run = IsRun O p) : ∀ i s a a' b, R.run i s a a' → keygen.KeyGen.reply a b ⦃ r =>
    ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y →
      Matches r (run O () (Model.round tests p s i a' y)) (roundBlame O p i a' y) fun
        | .Round next m, (e, some next') => bytes m.val = messageBytes e ∧ R.run i s next next'
        | .Certified m, (e, none) => bytes m.val = messageBytes e
        | _, _ => False ⦄ := by
  rw [hR]
  exact fun i s a a' b h => reply_spec hX b h
theorem ends (hR : R.relay = fun x t => IsBoard O p x.run t) : Ends O p d R where
  new := hR ▸ relay_new hX hρ hp d hd
  finish x t v h := by
    rw [hR] at h
    cases t <;> exact relay_finish hX x _ v h
theorem relays [Free] (hR : R.relay = fun x t => IsBoard O p x.run t) : Relays O p d R where
  toEnds := ends hX hρ hp d hd R hR
  round x t v h := by
    rw [hR] at h ⊢
    refine spec_mono (relay_round hX x t v h fun _ => bare _) fun r hr => ?_
    cases t <;> simp [Board.round, uncurry'] at hr ⊢ <;> exact hr
omit hX hρ hp hd R in
/-- Bytes that are no description start neither a run nor a coordinator. -/
theorem refused_start (h : describe.Description.read d ⦃ r => r = .Err .Malformed ⦄) :
    keygen.Relay.new d ⦃ r => Refuses r .malformed ⦄ ∧ ∀ s fresh, keygen.KeyGen.start s d fresh ⦃ r => Refuses r .malformed ⦄ := by
  unfold keygen.Relay.new keygen.KeyGen.start
  refine ⟨spec_bind h ?_, fun _ _ => spec_bind h ?_⟩ <;> rintro _ rfl <;>
    simp only [branch_err, bind_tc_ok, residual_err, spec_ok] <;> exact ⟨_, rfl, rfl⟩
end Rime.Tie.Keygen
