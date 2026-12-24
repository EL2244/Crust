import Refine.MoulinHelped.Proof.Channel.Base
import Refine.MoulinHelped.Proof.Sign.Points
open Common Refine.Moulin MoulinHelped
/-! # The points of all live attempts, and the attempts that stay -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
variable [X : moulin_majority.Ext] {G : Setup}

/-- The entries of l whose mark is set. -/
def marked {α : Type} (m : List Bool) (l : List α) : List α := ((l.zip m).filter (·.2)).map (·.1)
omit X in
theorem marked_succ {α : Type} {m : List Bool} {l : List α} {i : ℕ} (h : i < l.length) (h' : i < m.length) :
    marked (m.take (i + 1)) l = marked (m.take i) l ++ if m[i] then [l[i]] else [] := by
  induction i generalizing m l with
  | zero => obtain _ | ⟨a, l⟩ := l; · cases h
            obtain _ | ⟨b, m⟩ := m; · cases h'
            cases b <;> simp [marked]
  | succ i ih =>
    obtain _ | ⟨a, l⟩ := l; · cases h
    obtain _ | ⟨b, m⟩ := m; · cases h'
    have := ih (m := m) (l := l) (by simpa using h) (by simpa using h')
    simp only [marked, List.take_succ_cons, List.zip_cons_cons, List.filter_cons, List.getElem_cons_succ] at this ⊢
    cases b <;> simp [this]
omit X in
theorem marked_length {α : Type} (m : List Bool) (l : List α) : (marked m l).length ≤ m.length := by
  simp only [marked, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
omit X in
theorem marked_rel {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') (m : List Bool) :
    List.Forall₂ R (marked m l) (marked m l') := by
  induction h generalizing m with
  | nil => simp [marked]
  | cons e _ ih =>
    obtain _ | ⟨b, m⟩ := m; · simp [marked]
    have := ih m
    cases b <;> simp_all [marked]
omit X in
theorem marked_map {α : Type} (P : α → Bool) (l : List α) : marked (l.map P) l = l.filter P := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [marked, List.map_cons, List.zip_cons_cons, List.filter_cons] at ih ⊢; cases P a <;> simp [ih]

omit X in
/-- keep holds on to the marked attempts with their challenges. -/
theorem keep_spec (s : sign.Signing) (marks : Slice Bool) (h1 : marks.val.length ≤ s.live.val.length)
    (h2 : marks.val.length ≤ s.picks.val.length) : sign.Signing.keep s marks ⦃ r => r.ch = s.ch ∧ r.mu = s.mu ∧ r.own = s.own ∧
      r.live.val = marked marks.val s.live.val ∧ r.picks.val = marked marks.val s.picks.val ⦄ := by
  unfold sign.Signing.keep sign.Signing.keep_loop
  refine spec_bind (Rust.range_loop _ marks.val.length
    (fun i (x : sign.Signing × alloc.vec.Vec (Option sign.Attempt) × alloc.vec.Vec (Option pick.Pick)) =>
      (x.1.ch = s.ch ∧ x.1.mu = s.mu ∧ x.1.own = s.own) ∧ (∀ j, i ≤ j → x.1.live.val[j]? = s.live.val[j]? ∧ x.1.picks.val[j]? = s.picks.val[j]?) ∧
      x.2.1.val = marked (marks.val.take i) s.live.val ∧ x.2.2.val = marked (marks.val.take i) s.picks.val)
    (fun x => (x.1.ch = s.ch ∧ x.1.mu = s.mu ∧ x.1.own = s.own) ∧ x.2.1.val = marked marks.val s.live.val ∧
      x.2.2.val = marked marks.val s.picks.val) _ _ (by simp) (by simp) ⟨⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, by simp [marked], by simp [marked]⟩
    ?_ ?_) ?_
  · rintro i it it' ⟨x, live, picks⟩ hi e ⟨h0, same, el, ep⟩
    dsimp only at h0 same el ep
    obtain ⟨a1, a2⟩ := same i le_rfl
    rw [List.getElem?_eq_getElem (h := show i.val < s.live.val.length by omega), List.getElem?_eq_some_iff] at a1
    rw [List.getElem?_eq_getElem (h := show i.val < s.picks.val.length by omega), List.getElem?_eq_some_iff] at a2
    obtain ⟨b1, a1⟩ := a1; obtain ⟨b2, a2⟩ := a2
    have l1 := marked_length (marks.val.take i) s.live.val
    have l2 := marked_length (marks.val.take i) s.picks.val
    rw [← el, List.length_take] at l1; rw [← ep, List.length_take] at l2
    simp only [sign.Signing.keep_loop.body, e, bind_tc_ok]
    step as ⟨b, eb⟩
    rw [marked_succ (by omega) hi, marked_succ (by omega) hi]
    have eb' : marks.val[i.val] = b := by rw [eb]
    rw [eb']
    cases b
    · exact (spec_ok _).2 ⟨_, rfl, h0.1, h0.2.1, h0.2.2, fun j hj => same j (by omega), by simpa using el, by simpa using ep⟩
    · simp only [if_true]
      step as ⟨o, back, eo, eb1⟩
      step as ⟨live', e1⟩
      step as ⟨o', back', eo', eb2⟩
      step as ⟨picks', e2⟩
      refine ⟨_, rfl, h0.1, h0.2.1, h0.2.2, fun j hj => ?_, ?_, ?_⟩
      · dsimp only
        rw [eb1, eb2, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact same j (by omega)
      · dsimp only; rw [e1, el, eo, ← a1]
      · dsimp only; rw [e2, ep, eo', ← a2]
  · rintro it ⟨x, live, picks⟩ e ⟨h0, -, el, ep⟩
    simp only [sign.Signing.keep_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h0, by simpa using el, by simpa using ep⟩
  · rintro ⟨x, live, picks⟩ ⟨h0, el, ep⟩
    exact (spec_ok _).2 ⟨h0.1, h0.2.1, h0.2.2, el, ep⟩

omit X in
theorem byAttempt_at {β : Type} [Zero β] {l : List ℕ} {w : ℕ} {x : ℕ → ℕ → β} {i k : ℕ} (hi : i < l.length) (hk : k < w) :
    byAttempt l w x (w * i + k) = x l[i] k := by
  rw [byAttempt, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero, List.getElem?_eq_getElem hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]; rfl
omit X in
theorem rel_get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {i : ℕ} (hi : i < l'.length) :
    ∃ h' : i < l.length, R l[i] l'[i] := ⟨h.length_eq ▸ hi, h.get (h.length_eq ▸ hi) hi⟩

variable {role : Role} {keep : OutputShares} {pub : ℕ → ℕ → Fq} {img : ℕ → Vec 6 Fq} {b : sign.Batch} {H : Here G} {p : ReadyBatch}
  {s : sign.Signing} {l : List ℕ} {wt pick} {early skew} {H' : Here G}
/-- The loop of points, where each turn adds w values mod P and w' values mod q. -/
theorem points_of (hc : ChannelIs role early skew s.ch H') (hl : s.live.val.length = l.length) (h32 : l.length ≤ 32) (opened : Slice U64)
    (w w' : ℕ) (hw : w ≤ 1) (hw' : w' ≤ 1536) (f : ℕ → ℕ → Moulin.Fp) (g : ℕ → ℕ → Fq)
    (turn : role ≠ .follower → ∀ (i : Usize) (hi : i.val < l.length) it it' (u : alloc.vec.Vec U64) (v : alloc.vec.Vec U32),
      u.val.length ≤ 32 → v.val.length ≤ 1536 * 32 → nextOf it = ok (some i, it') →
      sign.Signing.points_loop.body s.ch s.live s.picks b opened it u v ⦃ r => ∃ (u' : alloc.vec.Vec U64) (v' : alloc.vec.Vec U32),
        r = .cont (it', u', v') ∧ ∃ x y, u'.val = u.val ++ x ∧ v'.val = v.val ++ y ∧ Tab x w (f l[i.val]) ∧ Tab y w' (g l[i.val]) ⦄) :
    sign.Signing.points s b opened ⦃ r => if role = .follower then r.1.val = [] ∧ r.2.val = [] else
      Tab (show alloc.vec.Vec U64 from r.1).val (w * l.length) (byAttempt l w f) ∧
      Tab (show alloc.vec.Vec U32 from r.2).val (w' * l.length) (byAttempt l w' g) ⦄ := by
  unfold sign.Signing.points sign.Signing.points_loop
  simp only [secret_new, bind_tc_ok]
  refine spec_bind hc.is_party fun c ec => ?_
  replace ec : c = true ↔ role ≠ .follower := by rw [ec]; exact decide_eq_true_iff
  have fin : ∀ it (x : alloc.vec.Vec U64 × alloc.vec.Vec U32), nextOf it = ok (none, it) →
      sign.Signing.points_loop.body s.ch s.live s.picks b opened it x.1 x.2 = ok (.done x) := fun it x e => by
    simp only [sign.Signing.points_loop.body, e, bind_tc_ok]; rfl
  by_cases hr : role = .follower
  · rw [if_neg (fun u => ec.1 u hr), bind_tc_ok]
    simp only [if_pos hr]
    refine Rust.range_loop _ 0 (fun _ (x : alloc.vec.Vec U64 × alloc.vec.Vec U32) => x.1.val = [] ∧ x.2.val = []) _ _ _ rfl le_rfl ⟨rfl, rfl⟩
      (fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)) fun it x e h => ?_
    rw [fin it x e]; exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rw [if_pos (ec.2 hr), bind_tc_ok]
    simp only [if_neg hr]
    refine Rust.range_loop _ l.length (fun i (x : alloc.vec.Vec U64 × alloc.vec.Vec U32) =>
      Tab x.1.val (w * i) (byAttempt l w f) ∧ Tab x.2.val (w' * i) (byAttempt l w' g)) _ _ _ (by simpa using hl) (by simp)
      ⟨tab_nil _, tab_nil _⟩ ?_ fun it x e h => ?_
    · rintro i it it' ⟨u, v⟩ hi e ⟨hu, hv⟩
      refine spec_mono (turn hr i hi it it' u v (by rw [hu.1]; nlinarith) (by rw [hv.1]; nlinarith) e) ?_
      rintro _ ⟨u', v', rfl, x, y, eu, ev, hx, hy⟩
      refine ⟨(u', v'), rfl, ?_, ?_⟩
      · rw [eu, Nat.mul_succ]; exact hu.append (hx.congr fun k hk => (byAttempt_at hi hk).symm)
      · rw [ev, Nat.mul_succ]; exact hv.append (hy.congr fun k hk => (byAttempt_at hi hk).symm)
    · rw [fin it x e]; exact (spec_ok _).2 ⟨_, rfl, h⟩
omit X in
theorem one_tab {x : U64} {v : Moulin.Fp} (e : x.val = v.val) : Tab [x] 1 fun _ => v := (tab_nil _).push e
omit X in
theorem push_secret {T : Type} (z : zeroize.DefaultIsZeroes T) (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) :
    secret.SecretVec.push z v x ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ [x] ⦄ := by
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]; step as ⟨r, e⟩; exact e

/-- Round 2: the images of the masks. -/
theorem points_w (hb : Loaded role b H keep p) (hc : ChannelIs role early skew s.ch H') (hr : s.ch.round.val = 2)
    (hl : LiveIs role keep pub img s.live.val l) (h32 : l.length ≤ 32) (opened : Slice U64) :
    sign.Signing.points s b opened ⦃ r => if role = .follower then r.2.val = [] else
      HoldsQ (show alloc.vec.Vec U32 from r.2).val (1536 * l.length) (wPoints p l keep) ⦄ := by
  refine spec_mono (points_of hc hl.length_eq h32 opened 0 1536 (by omega) le_rfl 0
    (fun τ => nth (imageOf p.A fun k => (keep (.nonce τ) k).2)) fun hf i hi it it' u v hu hv e => ?_) fun r h => ?_
  · obtain ⟨h', a, ea, ha⟩ := rel_get hl hi
    simp only [sign.Signing.points_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    rw [show o = some a by rw [eo, ← ea]]
    simp only [show s.ch.round = 2#usize from UScalar.eq_of_val_eq hr, if_true, secret_deref, bind_tc_ok]
    refine spec_bind (image_spec hb.key (by rw [Gate.deref_val]; exact holdsQ_tab.1 (ha.mask hf))) fun w hw => ?_
    refine spec_bind (extend_secret _ (fun _ => rfl) v _ (by rw [Gate.deref_val, hw.1]; scalar_tac)) fun v' ev => ?_
    exact (spec_ok _).2 ⟨u, v', rfl, [], _, by simp, ev, tab_nil _, Gate.deref_val _ ▸ hw⟩
  · split <;> rename_i c
    · rw [if_pos c] at h; exact h.2
    · rw [if_neg c] at h; exact holdsQ_tab.2 h.2
/-- Round 4: the masked statistics. -/
theorem points_gv (hb : Loaded role b H keep p) (hc : ChannelIs role early skew s.ch H') (hr : s.ch.round.val = 4)
    (hl : LiveIs role keep pub img s.live.val l) (hp : PicksAre p.A wt pick s.picks.val l) (h32 : l.length ≤ 32) (opened : Slice U64) :
    sign.Signing.points s b opened ⦃ r => if role = .follower then r.1.val = [] else
      HoldsP (show alloc.vec.Vec U64 from r.1).val l.length (gvPoints H.l.task p l (chosen pick) keep) ⦄ := by
  refine spec_mono (points_of hc hl.length_eq h32 opened 1 0 le_rfl (by omega)
    (fun τ _ => testShare H.l.task p.maskedKey ((chosen pick τ).getD 0) τ keep) 0 fun hf i hi it it' u v hu hv e => ?_) fun r h => ?_
  · obtain ⟨h', a, ea, ha⟩ := rel_get hl hi
    obtain ⟨h'', x, y, P, ex, -, ey, hx, h1⟩ := rel_get hp hi
    simp only [sign.Signing.points_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    rw [show o = some a by rw [eo, ← ea]]
    simp only [show s.ch.round = 4#usize from UScalar.eq_of_val_eq hr]
    rw [if_neg (by decide), if_neg (by decide)]
    step as ⟨o', eo'⟩
    rw [show o' = some x by rw [eo', ← ex]]
    simp only [if_true]
    refine spec_bind (statistic_spec hb hx h1 ha hf) fun z ez => ?_
    refine spec_bind (push_secret _ u z (by scalar_tac)) fun u' eu => ?_
    exact (spec_ok _).2 ⟨u', v, rfl, _, [], eu, by simp, one_tab (by rw [ez, chosen, ey]; rfl), tab_nil _⟩
  · split <;> rename_i c
    · rw [if_pos c] at h; exact h.1
    · rw [if_neg c, Nat.one_mul] at h; exact holdsP_tab.2 h.1
/-- Round 5: the accept bits, on the opened statistics v. -/
theorem points_acc (hb : Loaded role b H keep p) (hc : ChannelIs role early skew s.ch H') (hr : s.ch.round.val = 5)
    (hl : LiveIs role keep pub img s.live.val l) (nd : l.Nodup) (h32 : l.length ≤ 32) {opened : Slice U64} {v : MoulinMajority.Vals}
    (ho : HoldsP opened.val l.length v) :
    sign.Signing.points s b opened ⦃ r => if role = .follower then r.1.val = [] else
      HoldsP (show alloc.vec.Vec U64 from r.1).val l.length (accPoints H.l.task l v keep) ⦄ := by
  refine spec_mono (points_of hc hl.length_eq h32 opened 1 0 le_rfl (by omega)
    (fun τ _ => accPoint H.l.task.row ((gvOf l v τ).getD 0) τ keep) 0 fun hf i hi it it' u w hu hv e => ?_) fun r h => ?_
  · obtain ⟨h', a, ea, ha⟩ := rel_get hl hi
    simp only [sign.Signing.points_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    rw [show o = some a by rw [eo, ← ea]]
    simp only [show s.ch.round = 5#usize from UScalar.eq_of_val_eq hr]
    rw [if_neg (by decide), if_pos trivial]
    refine spec_bind ((holdsP_tab.1 ho).at i hi) fun x ex => spec_bind (accept_spec hb.params ex ha hf) fun z ez => ?_
    refine spec_bind (push_secret _ u z (by scalar_tac)) fun u' eu => ?_
    refine (spec_ok _).2 ⟨u', w, rfl, _, [], eu, by simp, one_tab ?_, tab_nil _⟩
    rw [ez, gvOf, List.idxOf?_eq_some_iff.2 ⟨hi, rfl, fun j hj u => absurd ((nd.getElem_inj_iff).1 u) (by omega)⟩]; rfl
  · split <;> rename_i c
    · rw [if_pos c] at h; exact h.1
    · rw [if_neg c, Nat.one_mul] at h; exact holdsP_tab.2 h.1
/-- Round 6: the responses. -/
theorem points_z (hb : Loaded role b H keep p) (hc : ChannelIs role early skew s.ch H') (hr : s.ch.round.val = 6)
    (hl : LiveIs role keep pub img s.live.val l) (hp : PicksAre p.A wt pick s.picks.val l) (h32 : l.length ≤ 32) (opened : Slice U64) :
    sign.Signing.points s b opened ⦃ r => if role = .follower then r.2.val = [] else
      HoldsQ (show alloc.vec.Vec U32 from r.2).val (1280 * l.length) (zPoints l (chosen pick) keep) ⦄ := by
  refine spec_mono (points_of hc hl.length_eq h32 opened 0 1280 (by omega) (by omega) 0
    (fun τ => nth (zPoint ((chosen pick τ).getD 0) τ keep)) fun hf i hi it it' u v hu hv e => ?_) fun r h => ?_
  · obtain ⟨h', a, ea, ha⟩ := rel_get hl hi
    obtain ⟨h'', x, y, P, ex, -, ey, hx, h1⟩ := rel_get hp hi
    simp only [sign.Signing.points_loop.body, e, bind_tc_ok]
    step as ⟨o, eo⟩
    rw [show o = some a by rw [eo, ← ea]]
    simp only [show s.ch.round = 6#usize from UScalar.eq_of_val_eq hr]
    rw [if_neg (by decide), if_neg (by decide)]
    step as ⟨o', eo'⟩
    rw [show o' = some x by rw [eo', ← ex]]
    simp only [secret_deref, bind_tc_ok]
    rw [if_neg (by decide)]
    refine spec_bind (response_spec hb hx ha hf) fun w hw => ?_
    refine spec_bind (extend_secret _ (fun _ => rfl) v _ (by rw [Gate.deref_val, hw.1]; scalar_tac)) fun v' ev => ?_
    refine (spec_ok _).2 ⟨u, v', rfl, [], _, by simp, ev, tab_nil _, ?_⟩
    rw [Gate.deref_val, chosen, ey]; exact hw
  · split <;> rename_i c
    · rw [if_pos c] at h; exact h.2
    · rw [if_neg c] at h; exact holdsQ_tab.2 h.2
end Refine.Helped.Sign
