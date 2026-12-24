import Refine.Rime.Proof.TranscriptImages
/-! # transcript.rs: a round closes as the coordinator's board does -/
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

/-- What the transcript holds of a board. -/
def Shows (O : Oracles φ κ) (p : Description (G φ κ)) (t : transcript.Transcript) : Board φ κ → Prop
  | .one => t.views.val.map dig = [pid O p]
  | .two vw₁ e₁ => t.views.val.map dig = [pid O p, vw₁] ∧ Holds t 1 fun j => .one (e₁ j)
  | .three vw₂ rho sid => (∃ a b, t.views.val.map dig = [a, b, vw₂]) ∧ key t.rho = rho ∧ dig t.sid = sid
  | .four vw₂ vw₃ rho sid e₃ => (∃ a b, t.views.val.map dig = [a, b, vw₂, vw₃]) ∧ key t.rho = rho ∧ dig t.sid = sid ∧
      Holds t 3 fun j => .three (e₃ j)
  | .five vw₄ pub => (t.views.val.map dig).getLast? = some vw₄ ∧ bytes t.public.val = publicBytes (wire φ κ) pub ∧
      ∀ j, Listed j (pub.ids j).2.1 (pub.ids j).2.2
structure IsBoard (O : Oracles φ κ) (p : Description (G φ κ)) (t : transcript.Transcript) (b : Board φ κ) : Prop where
  (desc : IsDesc O t.d p) (round : t.round.val = b.round) (closed : t.entries.val.length + 1 = b.round) (shows : Shows O p t b)
def _root_.Rime.Tie.Heard.round : Heard φ κ → ℕ | .one _ => 1 | .two _ => 2 | .three .. => 3 | .four _ => 4
def _root_.Rime.Tie.Heard.entry : Heard φ κ → Party (G φ κ) → Entry (G φ κ)
  | .one e, j => .one (e j) | .two e, j => .two (e j).1 | .three e _, j => .three (e j) | .four e, j => .four (e j)
def AreHeard (l : List transcript.Listed) (y : Heard φ κ) : Prop :=
  AreListed l y.entry ∧ ∀ e, y = .two e → AreSigned l fun j => (e j).2
theorem Holds.push {t t' : transcript.Transcript} {k} {es : Party (G φ κ) → Entry (G φ κ)} {l} (h : Holds t k es)
    (e : t'.entries.val = t.entries.val ++ [l]) : Holds t' k es := by
  obtain ⟨x, h1, h2⟩ := h
  exact ⟨x, by rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1, h1], h2⟩
theorem Holds.last {t t' : transcript.Transcript} {k} {es : Party (G φ κ) → Entry (G φ κ)} {l} (h : AreListed l.val es)
    (e : t'.entries.val = t.entries.val ++ [l]) (hk : t.entries.val.length + 1 = k) : Holds t' k es :=
  ⟨l, by rw [e, ← hk, Nat.add_sub_cancel, List.getElem?_concat_length], h⟩

theorem new_board {d : describe.Description} (hd : IsDesc O d p) : transcript.Transcript.new d ⦃ t => IsBoard O p t .one ⦄ := by
  unfold transcript.Transcript.new
  have := usize_big
  step as ⟨v, hv⟩
  exact ⟨hd, rfl, rfl, by simp [Shows, hv, hd.pid]⟩
theorem listed_spec (t : transcript.Transcript) (x : Slice U8) {a b : Bytes} (h : bytes x.val = a ++ b) (hb : b.length = sigLen t.round.val) :
    transcript.Transcript.listed t x ⦃ l => bytes l.entry.val = a ∧ bytes l.sig.val = b ⦄ := by
  unfold transcript.Transcript.listed
  have hl := length_of h
  rw [List.length_append] at hl
  refine spec_bind (sig_len_spec t) fun n hn => ?_
  step as ⟨m, hm⟩
  have hm' : m.val = a.length := by simp at hm; omega
  step as ⟨s, hs, _⟩
  step as ⟨v, hv⟩
  step as ⟨s1, hs1, _⟩
  step as ⟨v1, hv1⟩
  constructor
  · rw [hv, hs, List.slice, List.drop_zero, Nat.sub_zero, bytes_take, h, hm', List.take_left]
  · rw [hv1, hs1, bytes_drop, h, hm', List.drop_left]
def _root_.Rime.Tie.Heard.sig : Heard φ κ → Party (G φ κ) → Bytes | .two e, j => (e j).2.bytes | _, _ => []
theorem _root_.Rime.Tie.Heard.listed_eq (y : Heard φ κ) (j : Party (G φ κ)) : y.listed j = eb (y.entry j) ++ y.sig j := by
  cases y <;> simp only [Heard.listed, Heard.reply, Reply.listed, Heard.entry, Heard.sig, List.append_nil, signedBytes]
theorem all_listed_spec {t : transcript.Transcript} (hr : IsRow t.d.row ρ) (l : Slice (alloc.vec.Vec U8)) {y : Heard φ κ}
    (hy : t.round.val = y.round) (h : owned l.val = (parties _).map y.listed) (hs : ∀ j, Shaped j (y.entry j)) :
    transcript.Transcript.all_listed t l ⦃ r => AreHeard r.val y ⦄ := by
  unfold transcript.Transcript.all_listed transcript.Transcript.all_listed_loop
  have := hr.sizes; have := usize_big
  have h0 : l.val.length = (parties (G φ κ)).length := by simpa [owned] using congrArg List.length h
  refine spec_mono (push_loop stepsSize (fun x : alloc.vec.Vec transcript.Listed => x.val.map fun z => (bytes z.entry.val, bytes z.sig.val))
    (parties (G φ κ)) (fun j => (eb (y.entry j), y.sig j)) _ _ _ _ (by simp [h0]) ?_ ?_) fun r h => ?_
  · intro a it it' x k hk e1 e' hx
    obtain rfl : k = a.val := by simpa using e1.symm
    unfold transcript.Transcript.all_listed_loop.body
    simp only [e', bind_tc_ok]
    refine spec_bind (slice_index l a (by omega)) fun v hv => ?_
    refine spec_bind (listed_spec t _ (a := eb (y.entry (parties _)[a.val])) (b := y.sig (parties _)[a.val]) (by rw [deref_val, hv, owned_get h hk]; exact y.listed_eq _)
      (by rw [hy]; cases y <;> simp [Heard.sig, Heard.round, sigLen])) fun z ⟨z1, z2⟩ => ?_
    simp at hx
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by simp [ho, z1, z2]⟩
  · intro it it' x e'
    unfold transcript.Transcript.all_listed_loop.body
    simp [e']
  · refine ⟨⟨?_, hs⟩, ?_⟩
    · simpa [Function.comp_def] using congrArg (List.map Prod.fst) h
    · rintro e rfl
      simpa [Function.comp_def, AreSigned, Heard.sig] using congrArg (List.map Prod.snd) h

variable (hX : Computes φ O)
include hX
theorem entry_digests_spec {row : params.Row} (hr : IsRow row ρ) (l : Slice transcript.Listed) {es : Party (G φ κ) → Entry (G φ κ)}
    (hl : AreListed l.val es) : transcript.entry_digests l ⦃ r => bytes r.val = digs ((parties _).map fun j => hk O (.entry (es j))) ⦄ := by
  unfold transcript.entry_digests transcript.entry_digests_loop
  have := hr.sizes; have h0 := hl.length; have := usize_big
  refine spec_mono (grow_loop stepsSize (fun x : alloc.vec.Vec U8 => bytes x.val) (parties (G φ κ))
    (fun j => B.bytes (n := 64) (hk O (.entry (es j)))) _ _ _ _ (by simp [h0]) ?_ ?_) fun r h => by simpa [digs, List.flatMap_map] using h
  · intro a it it' x k hk e1 e' hx
    obtain rfl : k = a.val := by simpa using e1.symm
    unfold transcript.entry_digests_loop.body
    simp only [e', bind_tc_ok, lift]
    have hk' : a.val < ρ.n := hk.trans_eq parties_len
    step as ⟨y, hy⟩
    have := entry_small hr (hl.2 (parties _)[a.val])
    refine spec_bind (entry_digest_spec hX _ (by rw [deref_val, hy]; exact hl.get _ hk) (by omega)) fun z hz => ?_
    rw [← List.flatMap_map, flatMap_bytes_length] at hx
    simp at hx
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [ho, bytes_append, dig_slice, hz]⟩
  · intro it it' x e'
    unfold transcript.entry_digests_loop.body
    simp [e']
theorem toss_spec {t : transcript.Transcript} (hd : IsDesc O t.d p) {vw₁ : Dig} (hv : (t.views.val.map dig)[1]? = some vw₁)
    {e : Party (G φ κ) → SecondEntry (G φ κ)} (h2 : Holds t 2 fun j => .two (e j)) : transcript.Transcript.toss t ⦃ t' => ∃ rho sid,
      t' = { t with rho := rho, sid := sid } ∧ (key rho, dig sid) = hk O (.rho vw₁ fun j => (e j).coin) ⦄ := by
  unfold transcript.Transcript.toss transcript.Transcript.coins transcript.Transcript.coins_loop
  have := hd.row.sizes; have := usize_big; have hn := hd.row.n
  step as ⟨n, hn'⟩
  refine spec_bind (grow_loop steps16 (fun x : alloc.vec.Vec U8 => bytes x.val) (parties (G φ κ)) (fun j => (e j).coin.bytes)
    _ _ _ _ (by simp; omega) ?_ ?_) fun c hc => ?_
  · intro a it it' x k hk e1 e' hx
    unfold transcript.Transcript.coins_loop.body
    simp only [e', bind_tc_ok]
    refine spec_bind (entry_spec (k := 2#usize) h2 (by simp) (j := (parties _)[k])
      (by rw [IsParty, rising_parties k hk, e1]; simp; omega)) fun s hs => spec_bind (coin_part hX hd s hs) fun s1 hs1 => ?_
    have := slice_length hs1
    rw [← List.flatMap_map, flatMap_bytes_length] at hx
    simp at hx
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [ho, bytes_append, hs1]⟩
  · intro it it' x e'
    unfold transcript.Transcript.coins_loop.body
    simp [e']
  have hc' : bytes (alloc.vec.Vec.deref c).val = flat (List.ofFn fun j => (e j).coin) := by
    rw [deref_val, hc, List.ofFn_eq_map, flat, List.flatMap_map]; rfl
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  refine spec_bind (h_short "dkg/rho" hd.row _ (by decide) (by decide)) fun f hf => ?_
  refine spec_bind (views_spec 1#usize hv) fun w hw => ?_
  refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
  refine spec_bind (part_short hf _ hc' (by simp) (by rw [flat_length]; simp; omega)) fun f hf => ?_
  rw [hw] at hf
  refine spec_bind (public_frame hX hf.1 _) fun b hb => ?_
  step as ⟨s, hs, hs'⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2, hs2'⟩
  step as ⟨s3, hs3⟩
  refine ⟨_, _, rfl, Prod.ext (key_of ?_) (dig_of ?_)⟩
  · rw [Array.from_slice_val _ _ (by scalar_tac), hs1, hs, List.slice, List.drop_zero, Nat.sub_zero, bytes_take, Array.val_to_slice, hb]
    exact cut_take _ (by decide)
  · rw [Array.from_slice_val _ _ (by scalar_tac), hs3, hs2, bytes_drop, Array.val_to_slice, hb]
    exact cut_drop _ 0 32 64
theorem test_fourth_spec {t : transcript.Transcript} (hd : IsDesc O t.d p) {vw₂ e₃ e} (hv2 : (t.views.val.map dig)[2]? = some vw₂)
    (h3 : Holds t 3 fun j => .three (e₃ j)) (h4 : ∀ j, Shaped j (.four (e j))) (l : Slice transcript.Listed)
    (hl : transcript.Transcript.strings t l ⦃ r => owned r.val = (parties _).map (openedOf O vw₂ e₃ e) ⦄) :
    transcript.Transcript.test_fourth t l ⦃ r => (fourthBlame O vw₂ e₃ e).elim
      (Gives r fun v => bytes v.val = publicBytes (wire φ κ) (published O vw₂ e₃ e (key t.rho) (dig t.sid))) (Refuses r) ⦄ := by
  unfold transcript.Transcript.test_fourth
  refine spec_bind hl fun s hs => ?_
  have hs' : owned (alloc.vec.Vec.deref s).val = _ := (congrArg owned (deref_val s)).trans hs
  have key := fourthBlame_none O vw₂ e₃ e
  unfold fourthBlame at key ⊢
  refine spec_bind (unopened_spec hX hd hv2 h3 h4 _ hs') fun a ha => spec_bind (require_spec a _ _ ha) fun r h => ?_
  generalize unnamed (parties _) (fun j => ∃ op ∈ e j, _) = o at h key ⊢
  rcases o with _ | w
  swap
  · obtain ⟨x, rfl, hx⟩ := h
    simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨x, rfl, hx⟩
  obtain rfl : r = .Ok () := h
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (too_wide_spec hX hd hv2 h3 h4 _ hs') fun a ha => spec_bind (require_spec a _ _ ha) fun r h => ?_
  generalize unnamed (parties _) (fun j => ∃ C ∈ dealtBy j, _) = o at h key ⊢
  rcases o with _ | w
  swap
  · obtain ⟨x, rfl, hx⟩ := h
    simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨x, rfl, hx⟩
  obtain rfl : r = .Ok () := h
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (publish_spec hX hd hv2 h3 h4 _ hs' fun j => (key.1 rfl).2 j (mem_parties j)) fun v hv => ?_
  exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem test_spec {t : transcript.Transcript} {b : Board φ κ} (h : IsBoard O p t b) (l : Slice transcript.Listed) {y : Heard φ κ}
    (hy : b.round = y.round) (hk : Bare y.round) (hl : AreHeard l.val y) : transcript.Transcript.test t l ⦃ r => match b.close O p y with
      | .error w => Refuses r w
      | .ok b' => Gives r fun v => ∀ vw pub, b' = .five vw pub → bytes v.val = publicBytes (wire φ κ) pub ⦄ := by
  unfold transcript.Transcript.test
  obtain ⟨hd, hr, -, hs⟩ := h
  have := hd.row.sizes; have hn := hd.row.n
  cases b <;> cases y <;> cases hy <;> simp only [Board.round] at hr <;> simp only [Board.close]
  · rw [show t.round = 1#u16 from UScalar.eq_of_val_eq hr]
    refine spec_bind (succ_n hd.row) fun n hn' => ?_
    refine spec_bind (false_empty_spec hX hd l hl.1 n hn') fun a ha => spec_bind (require_spec a _ _ ha) fun r h => ?_
    unfold firstBlame
    generalize unnamed (parties _) _ = o at h ⊢
    rcases o with _ | w
    · obtain rfl : r = .Ok () := h
      simp only [branch_ok, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun _ _ c => by cases c⟩
    · obtain ⟨x, rfl, hx⟩ := h
      simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨x, rfl, hx⟩
  · rw [show t.round = 2#u16 from UScalar.eq_of_val_eq hr]
    refine spec_bind (test_second_spec hX hd (by rw [hs.1]; rfl) hr l hl.1 (hl.2 _ rfl) hs.2) fun r h => ?_
    rename_i vw₁ e₁ e
    rcases ho : secondBlame O p vw₁ e₁ e with _ | w <;> erw [ho] at h
    · obtain rfl : r = .Ok () := h
      simp only [branch_ok, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, fun _ _ c => by cases c⟩
    · obtain ⟨x, rfl, hx⟩ := h
      simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨x, rfl, hx⟩
  · rw [show t.round = 3#u16 from UScalar.eq_of_val_eq hr]
    exact (spec_ok _).2 ⟨_, rfl, fun _ _ c => by cases c⟩
  · rw [show t.round = 4#u16 from UScalar.eq_of_val_eq hr]
    obtain ⟨⟨v0, v1, hv⟩, rfl, rfl, h3⟩ := hs
    rename_i vw₂ vw₃ e₃ e
    have hv2 : (t.views.val.map dig)[2]? = some vw₂ := by rw [hv]; rfl
    have hf : Form.bound = false := by rcases hk with c | c | c | c <;> first | exact c | cases c
    refine spec_mono (test_fourth_spec hX hd hv2 h3 hl.1.2 l ?_) fun r hr => ?_
    · unfold transcript.Transcript.strings
      rw [hd.row.bound, hf, if_neg Bool.false_ne_true]
      exact all_opened_spec hX hd hv2 h3 l hl.1
    · rcases ho : fourthBlame O vw₂ e₃ e with _ | w <;> rw [ho] at hr
      · obtain ⟨v, rfl, hv⟩ := hr
        exact ⟨_, rfl, fun _ _ c => by cases c; exact hv⟩
      · exact hr
/-- The latest view of a board that takes messages. -/
def _root_.Rime.Tie.Board.last (O : Oracles φ κ) (p : Description (G φ κ)) : Board φ κ → Dig
  | .one => pid O p | .two v _ => v | .three v .. => v | .four _ v .. => v | .five v _ => v
omit hX in
theorem IsBoard.last {t : transcript.Transcript} {b : Board φ κ} (h : IsBoard O p t b) :
    (t.views.val.map dig).getLast? = some (b.last O p) ∧ (b.round ≤ 4 → t.views.val.length = b.round) := by
  have hs := h.shows
  have hl : ∀ {l : List Dig}, t.views.val.map dig = l → t.views.val.length = l.length := fun e => by rw [← e, List.length_map]
  cases b with
  | one => exact ⟨by rw [show _ = _ from hs]; rfl, fun _ => hl hs⟩
  | two => exact ⟨by rw [hs.1]; rfl, fun _ => hl hs.1⟩
  | three => obtain ⟨⟨a, b, e⟩, -⟩ := hs; exact ⟨by rw [e]; rfl, fun _ => hl e⟩
  | four => obtain ⟨⟨a, b, e⟩, -⟩ := hs; exact ⟨by rw [e]; rfl, fun _ => hl e⟩
  | five => exact ⟨hs.1, fun c => absurd c (by simp [Board.round])⟩
theorem close_spec {t : transcript.Transcript} {b : Board φ κ} (h : IsBoard O p t b) (l : alloc.vec.Vec transcript.Listed) {y : Heard φ κ}
    (hy : b.round = y.round) (hk : Bare y.round) (hl : AreHeard l.val y) : transcript.Transcript.close t l ⦃ r t' => match b.close O p y with
      | .error w => Refuses r w ∧ t' = t
      | .ok b' => r = .Ok () ∧ IsBoard O p t' b' ∧ t'.entries.val = t.entries.val ++ [l] ⦄ := by
  unfold transcript.Transcript.close
  have hl' : AreHeard (alloc.vec.Vec.deref l).val y := by rwa [deref_val]
  refine spec_bind (test_spec hX h _ hy hk hl') fun r hr => ?_
  cases hb : b.close O p y with
  | error w =>
    rw [hb] at hr
    obtain ⟨x, rfl, hx⟩ := hr
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨⟨x, rfl, hx⟩, rfl⟩
  | ok b' =>
    rw [hb] at hr
    obtain ⟨v, rfl, hv⟩ := hr
    have h4 : b.round ≤ 4 := by rw [hy]; cases y <;> simp [Heard.round]
    obtain ⟨l1, l2⟩ := h.last
    obtain ⟨hd, hr, hc, hs⟩ := h
    have := l2 h4; have := usize_big; have := hd.row.sizes
    simp only [branch_ok, bind_tc_ok, lift]
    refine spec_bind (hk_short "view" "rime/keygen/view" _ (by decide) (by decide) (by decide)) fun f hf => ?_
    refine spec_bind (view_spec (t := { t with «public» := v }) l1) fun w hw => ?_
    refine spec_bind (part_short hf _ (dig_slice _) (by simp) (by simp)) fun f hf => ?_
    refine spec_bind (word_short hf _ (hr.trans hy) (by simp)) fun f hf => ?_
    refine spec_bind (entry_digests_spec hX hd.row _ hl'.1) fun ds hds => ?_
    refine spec_bind (part_short hf _ ((congrArg bytes (deref_val ds)).trans hds) (by simp) (by rw [digs_length]; simp; omega)) fun f hf => ?_
    refine spec_bind (part_short hf _ (y := []) (by simp [Std.Array.empty]) (by simp) (by simp)) fun f hf => ?_
    rw [hw] at hf
    refine spec_bind (public_frame hX hf.1 _) fun vw hvw => ?_
    have hvw' : dig vw = viewOf O (b.last O p) y.round y.entry := dig_of hvw
    step as ⟨v1, h1⟩
    step as ⟨v2, h2⟩
    have e1 : v1.val.map dig = t.views.val.map dig ++ [viewOf O (b.last O p) y.round y.entry] := by rw [h1, List.map_append, ← hvw']; rfl
    have e2 : v2.val.length + 1 = b.round + 1 := by rw [h2, List.length_append, ← hc]; rfl
    cases b <;> cases y <;> cases hy <;> simp only [Board.round] at hr hc e2 <;> simp only [Board.close] at hb
    · rw [if_neg (by scalar_tac)]
      step as ⟨n, hn⟩
      rcases ho : firstBlame O p _ with _ | _ <;> rw [ho] at hb <;> cases hb
      exact ⟨⟨hd, by rw [hn, hr]; rfl, e2, by rw [e1, show _ = _ from hs]; rfl, Holds.last (t := t) hl.1 h2 hc⟩, h2⟩
    · rw [if_pos (by scalar_tac)]
      rcases ho : secondBlame O p _ _ _ with _ | _ <;> rw [ho] at hb <;> cases hb
      refine spec_bind (toss_spec hX (t := { t with views := v1, entries := v2, «public» := v }) hd (by rw [e1, hs.1]; rfl)
        (Holds.last (t := t) hl.1 h2 hc)) ?_
      rintro _ ⟨rho, sid, rfl, e3⟩
      step as ⟨n, hn⟩
      exact ⟨⟨hd, by rw [hn, hr]; rfl, e2, ⟨_, _, by rw [e1, hs.1]; rfl⟩, congrArg Prod.fst e3, congrArg Prod.snd e3⟩, h2⟩
    · rw [if_neg (by scalar_tac)]
      step as ⟨n, hn⟩
      cases hb
      obtain ⟨⟨a, c, e3⟩, e4, e5⟩ := hs
      exact ⟨⟨hd, by rw [hn, hr]; rfl, e2, ⟨a, c, by rw [e1, e3]; rfl⟩, e4, e5, Holds.last (t := t) hl.1 h2 hc⟩, h2⟩
    · rw [if_neg (by scalar_tac)]
      step as ⟨n, hn⟩
      rcases ho : fourthBlame O _ _ _ with _ | _ <;> rw [ho] at hb <;> cases hb
      obtain ⟨-, -, -, _, -, -, h3⟩ := hs
      exact ⟨⟨hd, by rw [hn, hr]; rfl, e2, by rw [e1, List.getLast?_concat]; rfl, hv _ _ rfl, fun j => (h3 j).2.1⟩, h2⟩
end Rime.Tie.Keygen
