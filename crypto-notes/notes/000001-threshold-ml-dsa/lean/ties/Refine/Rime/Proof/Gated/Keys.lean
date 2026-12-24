import Refine.Rime.Proof.Gated.Locks
import Refine.Rime.Statement.Gated.Calls
import Rime.BoundSessions.Proof.Encoding.OneParts
/-! # Bound sessions: Start, the replies and the coordinator of key generation -/
noncomputable section
namespace Rime.Tie.Gated
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Keygen
open Rime.Encoding hiding bytes_length bytes_inj
open Common hiding fixed
open BoundSessions (unlock dealers fourLength openingOf)
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {p : Description (G φ κ)}
attribute [-simp] above_length

/-! ## Round 4 closes -/
/-- The list holds the entries e of round 4. -/
def AreLocked (l : List transcript.Listed) (e : Party (G φ κ) → List Seed) : Prop :=
  l.map (bytes ·.entry.val) = (parties _).map fun j => strings (e j)
theorem all_locked {t : transcript.Transcript} (hr : IsRow t.d.row ρ) (h4 : t.round.val = 4) (l : Slice (alloc.vec.Vec U8))
    {e : Party (G φ κ) → List Seed} (h : owned l.val = (parties _).map fun j => strings (e j)) :
    transcript.Transcript.all_listed t l ⦃ r => AreLocked r.val e ⦄ := by
  unfold transcript.Transcript.all_listed transcript.Transcript.all_listed_loop
  have := hr.sizes; have := usize_big
  have h0 : l.val.length = (parties (G φ κ)).length := by simpa [owned] using congrArg List.length h
  refine spec_mono (push_loop stepsSize (fun x : alloc.vec.Vec transcript.Listed => x.val.map (bytes ·.entry.val))
    (parties (G φ κ)) (fun j => strings (e j)) _ _ _ _ (by simp [h0]) ?_ ?_) fun r h => by simpa [AreLocked] using h
  · intro a it it' x k hk e1 e' hx
    obtain rfl : k = a.val := by simpa using e1.symm
    unfold transcript.Transcript.all_listed_loop.body
    simp only [e', bind_tc_ok]
    refine spec_bind (slice_index l a (by omega)) fun v hv => ?_
    refine spec_bind (listed_spec t _ (a := strings (e (parties _)[a.val])) (b := [])
      (by rw [deref_val, hv, Keygen.owned_get h hk, List.append_nil]) (by rw [h4]; rfl)) fun z ⟨z1, _⟩ => ?_
    simp at hx
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [ho, z1]⟩
  · intro it it' x e'
    unfold transcript.Transcript.all_listed_loop.body
    simp [e']
variable [Gates] (hX : Computes φ O)
include hX
theorem locked_digests {row : params.Row} (hr : IsRow row ρ) (l : Slice transcript.Listed) {e : Party (G φ κ) → List Seed}
    (hl : AreLocked l.val e) (he : ∀ j, (e j).length = fourLength j) :
    transcript.entry_digests l ⦃ r => bytes r.val = digs ((parties _).map fun j => hk O (.entry (.ofFour (e j)))) ⦄ := by
  unfold transcript.entry_digests transcript.entry_digests_loop
  have := hr.sizes; have := usize_big
  have h0 : l.val.length = (parties (G φ κ)).length := by simpa using congrArg List.length hl
  refine spec_mono (grow_loop stepsSize (fun x : alloc.vec.Vec U8 => bytes x.val) (parties (G φ κ))
    (fun j => B.bytes (n := 64) (hk O (.entry (.ofFour (e j))))) _ _ _ _ (by simp [h0]) ?_ ?_) fun r h => by simpa [digs, List.flatMap_map] using h
  · intro a it it' x k hk' e1 e' hx
    obtain rfl : k = a.val := by simpa using e1.symm
    unfold transcript.entry_digests_loop.body transcript.entry_digest
    simp only [e', bind_tc_ok, lift, LawfulMonad.bind_assoc]
    step as ⟨y, hy⟩
    have ey : bytes (alloc.vec.Vec.deref y.entry).val = BoundSessions.Encoding.entryBytes (wire φ κ) (.ofFour (e (parties _)[a.val])) := by
      rw [deref_val, hy, BoundSessions.Encoding.entryBytes_ofFour]; exact map_get hl _ hk'
    refine spec_bind (hk_short "entry" "rime/keygen/entry" _ (by decide) (by decide) (by decide)) fun f hf => ?_
    refine spec_bind (part_short hf _ ey (by simp) (by
      have := four_le hr (parties (G φ κ))[a.val]
      rw [BoundSessions.Encoding.entryBytes_ofFour, flatMap_bytes_length, he]; omega)) fun f hf => ?_
    refine spec_bind (public_frame hX hf.1 _) fun z hz => ?_
    rw [← List.flatMap_map, flatMap_bytes_length] at hx
    simp at hx hk'
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [ho, bytes_append, to_slice_val, hz]; rfl⟩
  · intro it it' x e'
    unfold transcript.entry_digests_loop.body
    simp [e']
theorem close_four {t : transcript.Transcript} {vw₂ vw₃ rho sid e₃} (h : IsBoard O p t (.four vw₂ vw₃ rho sid e₃))
    (l : alloc.vec.Vec transcript.Listed) {e : Party (G φ κ) → List Seed} (hl : AreLocked l.val e) (he : ∀ j, (e j).length = fourLength j) :
    transcript.Transcript.close t l ⦃ r t' => match closeFour O vw₂ vw₃ rho sid e₃ e with
      | .error w => Refuses r w ∧ t' = t
      | .ok b' => r = .Ok () ∧ IsBoard O p t' b' ⦄ := by
  obtain ⟨l1, l2⟩ := h.last
  obtain ⟨hd, hr, hc, ⟨v0, v1, hv⟩, rfl, rfl, h3⟩ := h
  have hl' : AreLocked (alloc.vec.Vec.deref l).val e := by rwa [deref_val]
  have hv2 : (t.views.val.map dig)[2]? = some vw₂ := by rw [hv]; rfl
  have r4 : t.round = 4#u16 := UScalar.eq_of_val_eq hr
  unfold transcript.Transcript.close transcript.Transcript.test closeFour
  rw [r4]
  refine spec_bind (test_fourth_spec hX hd hv2 h3 (e := openingOf e) (fun j => by simp only [openingOf, Shaped]; split <;> simp [*]) _ ?_) fun r h => ?_
  · unfold transcript.Transcript.strings
    rw [hd.row.bound, Gates.on, if_pos rfl]
    exact spec_bind (openings_spec hd.row _ hl' he) fun u hu => all_opened_spec hX hd hv2 h3 _ (by rwa [deref_val])
  rcases ho : fourthBlame O vw₂ e₃ (openingOf e) with _ | w <;> rw [ho] at h
  swap
  · obtain ⟨x, rfl, hx⟩ := h
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨⟨x, rfl, hx⟩, rfl⟩
  obtain ⟨v, rfl, hp⟩ := h
  have := l2 (le_refl 4); have := usize_big; have := hd.row.sizes
  simp only [Board.round] at hc this
  simp only [branch_ok, bind_tc_ok, lift]
  refine spec_bind (hk_short "view" "rime/keygen/view" _ (by decide) (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (view_spec (v := vw₃) (by exact l1)) fun w hw => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (word_short hf _ (n := 4) rfl (by simp)) fun f hf => ?_
  refine spec_bind (locked_digests hX hd.row _ hl' he) fun ds hds => ?_
  refine spec_bind (part_short hf _ (deref_bytes hds) (by simp) (by rw [digs_length]; simp; omega)) fun f hf => ?_
  refine spec_bind (part_short hf _ (y := []) (by simp [Std.Array.empty]) (by simp) (by simp)) fun f hf => ?_
  rw [hw] at hf
  refine spec_bind (public_frame hX hf.1 _) fun vw hvw => ?_
  have hvw' : dig vw = lastView O vw₃ e := Keygen.dig_of hvw
  step as ⟨u1, h1⟩
  step as ⟨u2, h2⟩
  rw [if_neg (by decide)]
  step as ⟨n, hn⟩
  obtain ⟨_, -, -, h3⟩ := h3
  exact ⟨hd, by rw [hn]; rfl, by rw [h2, List.length_append]; exact congrArg (· + 1) hc, by rw [h1, List.map_append, List.map_singleton, hvw', List.getLast?_concat]; rfl,
    hp, fun j => (h3 j).2.1⟩

/-! ## A party's replies -/
omit X hX in
/-- The run without the values of pairs. -/
def bare' : Run φ κ → Rime.Run (G φ κ)
  | .one a b c => .one a b c | .two a b c d e => .two a b c d e
  | .three a b c d e f g up m => .three a b c d e f g (fun j => (up j).1) m | .four a b c d e f g h k _ => .four a b c d e f g h k none
/-- The code's run holds the model's run of party i with the seed s. -/
def IsLocked (O : Oracles φ κ) (p : Description (G φ κ)) (i : Party (G φ κ)) (s : Key) (a : keygen.KeyGen) : Run φ κ → Prop
  | .four draw rs vw₂ vw₃ rho sid e₃ ps got mine => Core O p i s a draw rs ∧ IsBoard O p a.run (.four vw₂ vw₃ rho sid e₃) ∧
      bytes a.lower.val = flat ((below i).map fun j => Tie.hk O (.pairKey (ps j))) ∧
      bytes a.upper.val = flat ((above i).map fun j => Tie.hk O (.pairKey (ps j))) ∧ owned a.deals.val = (below i).map (fun j => flat (got j)) ∧
      (∀ j ∈ below i, (got j).length = (sent j i).length) ∧ bytes a.mine.val = strings mine
  | y@(.three _ _ _ _ _ _ _ up _) => IsRun O p i s a (bare' y) ∧ bytes a.upper_links.val = digs ((above i).map fun j => (up j).2)
  | y => IsRun O p i s a (bare' y)
def Goes (O : Oracles φ κ) (p : Description (G φ κ)) (i : Party (G φ κ)) (s : Key) :
    keygen.Next → _root_.Rime.BoundSessions.Model.Message ρ (φ.world κ) × Option (Run φ κ) → Prop
  | .Round next m, (e, some next') => bytes m.val = messageBytes e ∧ IsLocked O p i s next next'
  | .Certified m, (e, none) => bytes m.val = messageBytes e
  | _, _ => False
variable {i : Party (G φ κ)} {s : Key} {a : keygen.KeyGen} {draw rs : Dig} (b : Slice U8)
theorem reply_one {mine e} (h : IsLocked O p i s a (.one draw rs mine)) (hy : IsReply i (.one draw rs mine) (bytes b.val) (.one e)) :
    keygen.KeyGen.reply a b ⦃ r => Matches r (run O () (BoundSessions.Model.round tests p s i (.one draw rs mine) (.one e)))
      (roundBlame O p i (.one draw rs mine) (.one e)) (Goes O p i s) ⦄ := by
  refine spec_mono (Keygen.reply_one hX b h hy) fun r hr => ?_
  rw [Tie.run_one O p s i draw rs mine e hy.1.2] at hr
  rw [run_one O p s i draw rs mine e hy.1.2]
  split_ifs at hr ⊢
  · generalize secondSig O s i draw rs _ = o at hr ⊢
    cases o
    · exact hr
    · obtain ⟨_ | _, e, u⟩ := hr
      exacts [⟨_, e, u⟩, u.elim]
  · exact hr
theorem reply_two {vw₁ e₁ mine e} (h : IsLocked O p i s a (.two draw rs vw₁ e₁ mine))
    (hy : IsReply i (.two draw rs vw₁ e₁ mine) (bytes b.val) (.two e)) :
    keygen.KeyGen.reply a b ⦃ r => Matches r (run O () (BoundSessions.Model.round tests p s i (.two draw rs vw₁ e₁ mine) (.two e)))
      (roundBlame O p i (.two draw rs vw₁ e₁ mine) (.two e)) (Goes O p i s) ⦄ := by
  refine spec_mono (Keygen.reply_two hX b h hy) fun r hr => ?_
  rw [Tie.run_two O p s i draw rs vw₁ e₁ mine e] at hr
  rw [run_two O p s i draw rs vw₁ e₁ mine e]
  split_ifs at hr ⊢
  · generalize piecesAt O i rs _ = o at hr ⊢
    cases o
    · exact hr
    · obtain ⟨_ | _, e, u, w⟩ := hr
      swap; · exact u.elim
      refine ⟨_, e, u.1, ?_, (w _ _ rfl).trans (congrArg digs (List.map_congr_left fun j hj => ?_))⟩
      · refine cast (congrArg (fun f => IsRun O p i s _ (.three _ _ _ _ _ _ _ f _)) (funext fun j => ?_)) u.2
        beta_reduce; split <;> rfl
      · beta_reduce; rw [if_pos ((mem_above ..).1 hj)]
  · exact hr
theorem reply_three {vw₁ vw₂ e₁ rho sid ps mine e x} (h : IsLocked O p i s a (.three draw rs vw₁ vw₂ e₁ rho sid ps mine))
    (hy : IsReply i (.three draw rs vw₁ vw₂ e₁ rho sid ps mine) (bytes b.val) (.three e x)) :
    keygen.KeyGen.reply a b ⦃ r => Matches r (run O () (BoundSessions.Model.round tests p s i (.three draw rs vw₁ vw₂ e₁ rho sid ps mine) (.three e x)))
      (roundBlame O p i (.three draw rs vw₁ vw₂ e₁ rho sid ps mine) (.three e x)) (Goes O p i s) ⦄ := by
  obtain ⟨⟨hc, hb, hz, h0, hu, hm, hs⟩, hg⟩ := h
  rw [run_three O p s i draw rs vw₁ vw₂ x e₁ rho sid ps mine e hy.1]
  refine reply_of a b (take_front hX hc b (y := .three e x) (.inr (.inr (.inl hb.round))) (hb.round ▸ hy.1) hy.2 (fun c => ?_) (fun _ l q c hl hq => ?_) fun c => absurd hb.round c)
  · have : e i ≠ mine := fun d => c (by rw [hm, ← d]; rfl)
    rw [if_neg fun d => this d.1]
    exact refused_post ⟨_, rfl, by simp [roundBlame, plain, Tie.roundBlame, this, why]⟩
  have h1 : e i = mine := three_inj (hy.1.2.1 i) hs (c.trans hm)
  obtain ⟨⟨v0, v1, hv⟩, -⟩ := hb.shows
  have hw : roundBlame O p i (.three draw rs vw₁ vw₂ e₁ rho sid ps mine) (.three e x) = (unnamed (below i)
      (fun j => ¬ Tagged O i draw vw₁ vw₂ x e j) <|> unnamed (below i) fun j => ¬ Dealt O p i draw vw₁ vw₂ x e₁ j).getD .nobody := by
    rw [roundBlame, plain, Tie.roundBlame, if_neg (not_not.2 h1)]; rfl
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
  obtain ⟨rfl, k, g, d, rfl, h2, h3, hg'⟩ := hr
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
  refine spec_bind (fourth_spec hX hc' h4.shows.1 (ps := fun j => if j < i then downAt O i draw vw₁ vw₂ x j else (ps j).2)
    (hg.trans (congrArg digs (List.map_congr_left fun j hj => by rw [if_neg (not_lt.2 ((mem_above ..).1 hj).le)])))
    (hg'.trans (congrArg digs (List.map_congr_left fun j hj => by rw [if_pos ((mem_below ..).1 hj)])))) ?_
  rintro ⟨m, a2⟩ ⟨h7, rfl⟩
  refine (spec_ok _).2 ⟨fun _ c => (by cases c), fun _ c => ?_⟩
  cases c
  refine ⟨_, rfl, h7, hc.move h4.desc ⟨rfl, rfl, rfl, rfl⟩, h4, h3.trans (congrArg flat ?_), hu.trans (congrArg flat ?_),
    h2.trans ?_, fun j hj => ?_, h7⟩
  · exact List.map_congr_left fun j hj => by beta_reduce; rw [if_pos ((mem_below ..).1 hj)]
  · exact List.map_congr_left fun j hj => by beta_reduce; rw [if_neg (not_lt.2 ((mem_above ..).1 hj).le)]
  · exact List.map_congr_left fun j hj => by beta_reduce; rw [if_pos ((mem_below ..).1 hj)]
  · beta_reduce
    rw [if_pos ((mem_below ..).1 hj), gotAt, hide_length _ _ (hy.1.2.2 j hj ▸ sent_width j i), hy.1.2.2 j hj]
omit hX in
theorem reply_wire {row : params.Row} (hr : IsRow row ρ) : replyWire i 4 = (parties (G φ κ)).map fun j => 48 * fourLength j := by
  rw [replyWire, if_neg (by decide), List.map_nil, List.append_nil]; exact List.map_congr_left fun j _ => wire_four hr j
omit hX in
/-- The steps of take in round 4, up to the list of entries. -/
theorem take_four (h : Core O p i s a draw rs) (b : Slice U8) (h4 : a.run.round.val = 4) {e : Party (G φ κ) → List Seed}
    (he : ∀ j, (e j).length = fourLength j) (hb : replyBytes i (.four e) = bytes b.val) {post : Res Unit × keygen.KeyGen → Prop}
    (own : strings (e i) ≠ bytes a.mine.val → post (.Err .Coordinator, a))
    (rest : ∀ l, strings (e i) = bytes a.mine.val → AreLocked l.val e →
      transcript.Transcript.close a.run l ⦃ r t => post (r, { a with run := t }) ⦄) : keygen.KeyGen.take a b ⦃ post ⦄ := by
  unfold keygen.KeyGen.take
  have h1 : ((parties (G φ κ)).map fun j => strings (e j)).map List.length = replyWire i a.run.round.val := by
    rw [h4, reply_wire h.desc.row, List.map_map]; exact List.map_congr_left fun j _ => by rw [Function.comp, strings_length, he]
  have h2 : bytes b.val = ((parties (G φ κ)).map fun j => strings (e j)).flatten := by rw [← hb, replyBytes, List.flatMap_def]
  refine spec_bind (read_reply_spec h b) fun r hr => ?_
  rw [if_pos (by rw [← h1, ← List.length_flatten, ← h2, Rust.bytes_length]), h2, ← h1, cuts_flatten] at hr
  obtain ⟨v, rfl, hv⟩ := hr
  have := h.desc.row.sizes; have hn := h.desc.row.n; have hi : a.i.val = i.val + 1 := h.party
  have : i.val < ρ.n := i.2
  have hl := congrArg List.length hv
  rw [owned_length, List.length_map, parties_len] at hl
  simp only [branch_ok, bind_tc_ok, row_eq]
  step as ⟨x1, e1⟩
  step as ⟨x2, e2⟩
  step as ⟨w, hw⟩
  have e3 : bytes w.val = strings (e i) := by
    have := congrArg (·[i.val]?) hv
    simp only [owned, List.getElem?_map] at this
    rw [← List.getElem?_map, ← List.getElem?_map, parties_map, List.getElem?_map, List.getElem?_eq_getElem (by omega)] at this
    simpa [hw, show x2.val = i.val by omega] using this
  refine spec_bind (same_spec _ _) fun c hc => ?_
  rw [deref_val, deref_val] at hc
  split_ifs with c1 c2
  · exact absurd (congrArg UScalar.val c2) (by rw [h4]; decide)
  · have e4 : strings (e i) = bytes a.mine.val := by rw [← e3, Rust.bytes_inj]; simpa [hc] using c1
    step as ⟨n, hn'⟩
    step as ⟨u, hu, _⟩
    refine spec_bind (all_locked h.desc.row h4 u (by rw [hu, List.slice, List.drop_zero, List.take_of_length_le (by omega), hv])) fun l hl' => ?_
    exact spec_bind (rest l e4 hl') fun ⟨r3, t⟩ h3 => (spec_ok _).2 h3
  · exact (spec_ok _).2 (own fun d => c1 (by rw [hc, decide_eq_true_eq, ← Rust.bytes_inj, e3, d]))
theorem reply_four {vw₂ vw₃ rho sid e₃ ps got mine e} (h : IsLocked O p i s a (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine))
    (hy : IsReply i (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) (bytes b.val) (.four e)) :
    keygen.KeyGen.reply a b ⦃ r => Matches r (run O () (BoundSessions.Model.round tests p s i (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) (.four e)))
      (roundBlame O p i (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) (.four e)) (Goes O p i s) ⦄ := by
  obtain ⟨hc, hb, g1, g2, g3, g4, hm⟩ := h
  rw [run_four O p s i draw rs vw₂ vw₃ rho sid e₃ ps got hc.desc.row.mem mine e hy.1.2]
  refine reply_of a b (take_four hc b hb.round hy.1.2 hy.2 (fun c => ?_) fun l c hl => ?_)
  · have : e i ≠ mine := fun d => c (by rw [hm, ← d])
    rw [if_neg fun d => this d.1]
    exact refused_post ⟨_, rfl, by simp [roundBlame, this, why]⟩
  have h1 : e i = mine := strings_inj (c.trans hm)
  refine spec_mono (close_four hX hb l hl hy.1.2) ?_
  rintro ⟨r, t⟩ hr
  simp only [closeFour] at hr
  rcases ho : fourthBlame O vw₂ e₃ (openingOf e) with _ | w <;> rw [ho] at hr
  swap
  · rw [if_neg fun d => by cases d.2]
    exact refused_post (by simpa [roundBlame, plain, Tie.roundBlame, h1, ho] using hr.1)
  obtain ⟨rfl, h2⟩ := hr
  rw [if_pos ⟨h1, rfl⟩]
  refine ⟨fun _ c => (by cases c), fun _ => ?_⟩
  have h4 : t.round.val = 5 := h2.round
  rw [if_pos (by simp [h4])]
  have hc' : Core O p i s { a with run := t } draw rs := hc.move h2.desc ⟨rfl, rfl, rfl, rfl⟩
  refine spec_mono (certify_spec hX hc' g1 g2 g3 g4 h2) fun r hr => ?_
  rw [bind_map]
  refine matches_split hr (fun _ => ?_) fun m x _ h5 => h5
  have hw : roundBlame O p i (.four draw rs vw₂ vw₃ rho sid e₃ ps got mine) (.four e) =
      loadBlame O (published O vw₂ e₃ (openingOf e) rho sid) i (secretAt O i rs ps got) := by
    rw [roundBlame, if_neg (not_not.2 h1), plain, Tie.roundBlame, if_neg (not_not.2 rfl), ho]; rfl
  rw [hw]
  rcases hL : Tie.run O () (load (published O vw₂ e₃ (openingOf e) rho sid) i (secretAt O i rs ps got)) with _ | z
  · rfl
  · exact (loads_nobody hL).symm
omit hX in
theorem exists_locked (l : List (Party (G φ κ))) (hl : l.Nodup) (b : Bytes) (h : (l.map fun j => 48 * fourLength j).sum = b.length) :
    ∃ e : Party (G φ κ) → List Seed, (∀ j ∈ l, (e j).length = fourLength j) ∧ l.flatMap (fun j => strings (e j)) = b := by
  obtain ⟨e, h1, h2⟩ := exists_parts (fun (j : Party (G φ κ)) (e : List Seed) => e.length = fourLength j) (48 * fourLength ·)
    (fun _ e => strings e) (fun j b hb => ⟨chunks 48 b, by rw [chunks_length, hb]; simp, flatMap_chunks b hb⟩) l hl b h.le
  exact ⟨e, h1, by rw [h2, h, List.take_length]⟩
theorem reply_spec {a' : Run φ κ} (h : IsLocked O p i s a a') : keygen.KeyGen.reply a b ⦃ r =>
    ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y →
      Matches r (run O () (BoundSessions.Model.round tests p s i a' y)) (roundBlame O p i a' y) (Goes O p i s) ⦄ := by
  obtain ⟨draw, rs, hc, hk⟩ : ∃ draw rs, Core O p i s a draw rs ∧ a.run.round.val = roundOf a' := by
    cases a'
    exacts [⟨_, _, h.1, h.2.1.round⟩, ⟨_, _, h.1, h.2.1.round⟩, ⟨_, _, h.1.1, h.1.2.1.round⟩, ⟨_, _, h.1, h.2.1.round⟩]
  by_cases c : ∃ y, IsReply i a' (bytes b.val) y
  · refine spec_mono (spec_all c (Q := fun y r => Matches r (run O () (BoundSessions.Model.round tests p s i a' y))
      (roundBlame O p i a' y) (Goes O p i s)) ?_) fun r hr => ⟨fun n => let ⟨y, hy⟩ := c; absurd hy (n y), hr⟩
    intro y hy
    cases a' <;> cases y <;> first
      | exact reply_one hX b h hy | exact reply_two hX b h hy | exact reply_three hX b h hy | exact reply_four hX b h hy
      | (have := hy.1; simp [Fits, Tie.Fits, plain, roundOf] at this)
  · refine reply_of a b (spec_mono (take_none hc b fun d => c ?_) ?_)
    · rw [hk, ← Rust.bytes_length] at d
      have early (k : Bare (roundOf a')) (e : Tie.roundOf (bare' a') = roundOf a') (n : roundOf a' ≠ 4) : ∃ y, IsReply i a' (bytes b.val) y := by
        obtain ⟨y, h1, h2⟩ := exists_reply i (bare' a') _ (by rw [e, ← replyWire_eq i k, d])
        rw [e] at h1
        cases y with
        | one e => exact ⟨.one e, h1, h2⟩
        | two e => exact ⟨.two e, h1, h2⟩
        | three e x => exact ⟨.three e x, h1, h2⟩
        | four e => exact absurd h1.1 n
      cases a' with
      | one => exact early (.inl rfl) rfl nofun
      | two => exact early (.inr (.inl rfl)) rfl nofun
      | three => exact early (.inr (.inr (.inl rfl))) rfl nofun
      | four =>
        obtain ⟨e, h1, h2⟩ := exists_locked _ parties_nodup _ ((congrArg List.sum (reply_wire hc.desc.row)).symm.trans d)
        exact ⟨.four e, ⟨rfl, fun j => h1 j (mem_parties j)⟩, h2⟩
    rintro ⟨r, a1⟩ rfl
    exact ⟨fun _ e => by cases e; exact ⟨fun _ => ⟨_, rfl, rfl⟩, fun y hy => absurd ⟨y, hy⟩ c⟩, fun e => by cases e⟩

/-! ## The claims -/
variable (hρ : ρ ∈ served) (hp : Names p) (d : Slice U8) (hd : bytes d.val = paramsBytes (wire φ κ) p) (R : Links φ κ)
omit b in
include hρ hp hd in
theorem keys_start (hR : R.locked = IsLocked O p) : ∀ i s fresh, Lists O p i (key s) → keygen.KeyGen.start s d fresh ⦃ r =>
    Matches r (run O (key fresh) (BoundSessions.Model.round1 p (key s) i)) .nobody fun x y =>
      bytes x.2.val = messageBytes y.1 ∧ R.locked i (key s) x.1 y.2 ⦄ := fun i s fresh hi =>
  hR ▸ spec_mono (Keygen.start_spec hX hρ hp d hd s fresh) fun _ h => by
    have := h.2 i hi
    rw [Tie.run_round1] at this
    rw [run_round1]; exact this
omit b in
theorem keys_reply (hR : R.locked = IsLocked O p) : ∀ i s a a' b, R.locked i s a a' → keygen.KeyGen.reply a b ⦃ r =>
    ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y →
      Matches r (run O () (BoundSessions.Model.round tests p s i a' y)) (roundBlame O p i a' y) fun
        | .Round next m, (e, some next') => bytes m.val = messageBytes e ∧ R.locked i s next next'
        | .Certified m, (e, none) => bytes m.val = messageBytes e
        | _, _ => False ⦄ := by
  rw [hR]
  exact fun i s a a' b h => reply_spec hX b h

/-! ## The coordinator -/
section
omit b hX
variable (hn : ρ.n ≤ 5) (parts : Slice (alloc.vec.Vec (alloc.vec.Vec U8))) {L : Party (G φ κ) → Bytes}
  (h : parts.val.map (owned ·.val) = (parties (G φ κ)).map fun j => [L j])
include hn h
theorem heads_raw : keygen.heads parts ⦃ r => owned r.val = (parties _).map L ⦄ := by
  unfold keygen.heads keygen.heads_loop
  have := usize_big
  have hl : parts.val.length = (parties (G φ κ)).length := by simpa using congrArg List.length h
  refine spec_mono (push_loop stepsSize (fun x : alloc.vec.Vec (alloc.vec.Vec U8) => owned x.val) (parties (G φ κ)) L
    _ _ _ _ (by simp [hl]) ?_ ?_) fun r h => by simpa [owned] using h
  · intro a it it' x k hk e1 e' hx
    obtain rfl : k = a.val := by simpa using e1.symm
    unfold keygen.heads_loop.body
    simp only [e', bind_tc_ok, vec_clone]
    have h2 : owned (parts.val[a.val]!).val = [L (parties _)[a.val]] := by rw [getElem!_pos _ _ (hl ▸ hk)]; exact map_get h _ hk
    refine spec_bind (slice_index parts a (hl ▸ hk)) fun v hv => ?_
    have h3 := congrArg List.length h2
    rw [owned_length, ← hv, List.length_cons] at h3
    step as ⟨w, hw⟩
    simp [owned] at hx
    step as ⟨o, ho⟩
    have := congrArg (·[0]?) h2
    simp only [← hv, owned, List.getElem?_map, List.getElem?_eq_getElem (show 0 < v.val.length by omega), Option.map_some,
      List.getElem?_cons_zero, Option.some.injEq] at this
    exact ⟨_, rfl, by simp [ho, owned, hw, this]⟩
  · intro it it' x e'
    unfold keygen.heads_loop.body
    simp [e']
theorem replies_raw (all : Slice U8) (c : Usize) (hc : c.val = 0) :
    keygen.replies all parts c ⦃ r => owned r.val = (parties (G φ κ)).map fun _ => bytes all.val ⦄ := by
  unfold keygen.replies keygen.replies_loop
  have := usize_big
  have hl' : parts.val.length = (parties (G φ κ)).length := by simpa using congrArg List.length h
  refine spec_mono (push_loop stepsSize (fun x : alloc.vec.Vec (alloc.vec.Vec U8) => owned x.val) (parties (G φ κ))
    (fun _ => bytes all.val) _ _ _ _ (by simp [hl']) ?_ ?_) fun r h => by simpa [owned] using h
  · intro a it it' x k hk e1 e' hx
    unfold keygen.replies_loop.body keygen.reply_to keygen.reply_to_loop
    simp only [e', bind_tc_ok, LawfulMonad.bind_assoc]
    have : a.val * c.val = 0 := by rw [hc]; rfl
    step as ⟨n, hn'⟩
    step as ⟨o, ho⟩
    refine spec_bind (list_loop stepsSize 0 _ (fun _ y => y = o) (· = o) _ _ _ (by simp; omega) rfl nofun ?_) fun v hv => ?_
    · rintro it it' _ e' rfl
      unfold keygen.reply_to_loop.body
      simp [e']
    simp [owned] at hx
    step as ⟨u, hu⟩
    exact ⟨_, rfl, by simp [hu, owned, hv, ho]⟩
  · intro it it' x e'
    unfold keygen.replies_loop.body
    simp [e']
end
omit b in
theorem relay_four (x : keygen.Relay) {vw₂ vw₃ rho sid e₃} (v : Slice (alloc.vec.Vec U8)) (h : IsBoard O p x.run (.four vw₂ vw₃ rho sid e₃))
    (c1 : v.length = ρ.n) : keygen.Relay.round x v ⦃ r x' =>
      (∀ w ∈ unnamed (parties (G φ κ)) fun j => (entry v.val (parties _) j).length ≠ 48 * fourLength j,
        Refuses r w ∧ IsBoard O p x'.run (.four vw₂ vw₃ rho sid e₃)) ∧
      ∀ e, (∀ j, (e j).length = fourLength j ∧ strings (e j) = entry v.val (parties _) j) → match closeFour O vw₂ vw₃ rho sid e₃ e with
        | .error w => Refuses r w ∧ IsBoard O p x'.run (.four vw₂ vw₃ rho sid e₃)
        | .ok t' => Gives r (fun out => Each out.val (parties (G φ κ)) fun i => replyBytes i (.four e)) ∧ IsBoard O p x'.run t' ⦄ := by
  have hr := h.desc.row; have hn := hr.n; have hk : x.run.round.val = 4 := h.round; have := hr.sizes; have := usize_big
  have ra := read_all_spec (φ := φ) (κ := κ) hr v c1
  have mw (j : Party (G φ κ)) : messageWire 4 j = [48 * fourLength j] := by rw [messageWire, wire_four hr]; rfl
  simp only [hk, mw, List.sum_singleton, ne_comm (a := 48 * fourLength _)] at ra
  cases hw : unnamed (parties (G φ κ)) fun j => (entry v.val (parties _) j).length ≠ 48 * fourLength j with
  | some w =>
    unfold keygen.Relay.round
    step as ⟨n, hn'⟩
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    refine spec_bind ra ?_
    rintro ⟨f, parts⟩ ⟨h1, -⟩
    refine spec_bind (require_spec f _ _ h1) fun r hr' => ?_
    rw [hw] at hr'
    obtain ⟨e, rfl, he⟩ := hr'
    simp only [branch_err, bind_tc_ok, residual_err]
    refine (spec_ok _).2 ⟨fun w' hw' => ⟨⟨e, rfl, he.trans (Option.some.inj hw')⟩, h⟩, fun y hy => ?_⟩
    rw [unnamed_none.2 fun j _ => not_not.2 (by rw [← (hy j).2, strings_length, (hy j).1])] at hw; cases hw
  | none =>
    have len (j) := not_not.1 (unnamed_none.1 hw j (mem_parties j))
    refine spec_mono (spec_all (P := fun e : Party (G φ κ) → List Seed => ∀ j, (e j).length = fourLength j ∧ strings (e j) = entry v.val (parties _) j)
      ⟨fun j => chunks 48 (entry v.val (parties _) j), fun j => ⟨by rw [chunks_length, len]; simp, flatMap_chunks _ (len j)⟩⟩
      (Q := fun e r => match closeFour O vw₂ vw₃ rho sid e₃ e with
        | .error w => Refuses r.1 w ∧ IsBoard O p r.2.run (.four vw₂ vw₃ rho sid e₃)
        | .ok t' => Gives r.1 (fun out => Each out.val (parties (G φ κ)) fun i => replyBytes i (.four e)) ∧ IsBoard O p r.2.run t') ?_)
      fun r hr => ⟨by simp, hr⟩
    intro e he
    unfold keygen.Relay.round
    step as ⟨n, hn'⟩
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    refine spec_bind ra ?_
    rintro ⟨f, parts⟩ ⟨h1, h2⟩
    refine spec_bind (require_spec f _ _ h1) fun r hr' => ?_
    rw [hw] at hr'
    obtain rfl : r = .Ok () := hr'
    have h0 : f.val = 0 := by rw [h1, leastIn, List.find?_eq_none.2 fun j hj => by simpa using len j]; rfl
    have h3 : (alloc.vec.Vec.deref parts).val.map (owned ·.val) = (parties (G φ κ)).map fun j => [strings (e j)] := by
      rw [deref_val, h2 h0]
      exact List.map_congr_left fun j _ => by rw [cuts, cuts, (he j).2, List.take_of_length_le (len j).le]
    simp only [branch_ok, bind_tc_ok, lift]
    refine spec_bind (heads_raw (by omega) _ h3) fun pub hpub => ?_
    have hpub' : owned (alloc.vec.Vec.deref pub).val = _ := (congrArg owned (deref_val pub)).trans hpub
    have hA : ((parties (G φ κ)).map fun j => strings (e j)).flatten.length ≤ 5 * 240 := by
      rw [List.length_flatten, List.map_map]
      exact (sum_le _ _ 240 fun j => by have := four_le hr j; rw [Function.comp, strings_length, (he j).1]; omega).trans (by simp; omega)
    refine spec_bind (concat_spec _ (by rw [hpub']; omega)) fun all hall => ?_
    rw [hpub'] at hall
    refine spec_bind (replies_raw (by omega) _ h3 _ _ (by rw [decide_eq_false (by scalar_tac)]; rfl)) fun out hout => ?_
    refine spec_bind (all_locked hr hk _ hpub') fun l hl => spec_bind (close_four hX h l hl fun j => (he j).1) ?_
    rintro ⟨r, t'⟩ hc
    cases hb : closeFour O vw₂ vw₃ rho sid e₃ e with
    | error w =>
      rw [hb] at hc
      obtain ⟨⟨e, rfl, he⟩, rfl⟩ := hc
      simp only [uncurry, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨⟨e, rfl, he⟩, h⟩
    | ok b' =>
      rw [hb] at hc
      obtain ⟨rfl, h4⟩ := hc
      simp only [uncurry, branch_ok, bind_tc_ok, spec_ok]
      exact ⟨⟨_, rfl, hout.trans (List.map_congr_left fun i _ => by rw [deref_val, hall, replyBytes, List.flatMap_def])⟩, h4⟩
omit b in
include hρ hp hd in
theorem relays (hR : R.relay = fun x t => IsBoard O p x.run t) : Relays O p d R where
  toEnds := ends hX hρ hp d hd _ hR
  round x t v h := by
    rw [hR] at h ⊢
    cases t with
    | four =>
      by_cases c : v.length = ρ.n
      · exact spec_mono (relay_four hX x v h c) fun r hr => (if_neg (by simp [c])).mpr hr
      · unfold keygen.Relay.round
        have := h.desc.row.n
        step as ⟨n, hn⟩
        rw [if_pos (by scalar_tac)]
        exact (spec_ok _).2 ((if_pos (.inl c)).mpr ⟨⟨_, rfl, rfl⟩, h⟩)
    | _ =>
      refine spec_mono (relay_round hX x _ v h (by simp [Board.round, Bare])) fun r hr => ?_
      simp [Board.round, uncurry'] at hr ⊢; exact hr
end Rime.Tie.Gated
