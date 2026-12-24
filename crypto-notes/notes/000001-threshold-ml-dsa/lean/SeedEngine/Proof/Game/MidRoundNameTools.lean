import SeedEngine.Proof.Game.MidRoundVal
/-! Histories, closed places, the record and the log after a round. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {n : ℕ} {h : Past G} {B : G.Record} {T : G.Track} {y : G.Entry}
  {hit : Bool → Prop} {u' : G.Msg} {w : G.Replies} {z : ℕ → G.K.Λ} {pt : ℕ → G.K.Λ × G.K.Λ}

namespace RoundName

theorem whole_upto (v : G.View) : v.upto v.len = v := by simp [View.upto, View.len]

theorem lift (hh : Γ.hist i n = some h) {j : G.H} {k : ℕ} {g : Past G} (e : Γ.hist j k = some g) :
    ∃ g', (newGhost m Γ i n h B T y u' w pt).hist j k = some g' ∧ g'.L.req = g.L.req ∧ g'.v = g.v ∧ g.sent ≤ g'.sent := by
  rw [new_hist]
  split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c
    obtain rfl := Option.some.inj (hh.symm.trans e)
    exact ⟨_, rfl, rfl, rfl, Nat.le_succ _⟩
  · exact ⟨g, e, rfl, rfl, le_rfl⟩

theorem back (hh : Γ.hist i n = some h) {j : G.H} {k : ℕ} {g' : Past G} (e : (newGhost m Γ i n h B T y u' w pt).hist j k = some g') :
    ∃ g, Γ.hist j k = some g ∧ g.rid = g'.rid := by
  rw [new_hist] at e
  split_ifs at e with c
  · obtain ⟨rfl, rfl⟩ := c
    obtain rfl := Option.some.inj e
    exact ⟨h, hh, rfl⟩
  · exact ⟨g', e, rfl⟩

theorem started (hh : Γ.hist i n = some h) (j : G.H) (rid : G.Dg) :
    (∃ k g, Γ.hist j k = some g ∧ g.rid = rid) ↔ ∃ k g, (newGhost m Γ i n h B T y u' w pt).hist j k = some g ∧ g.rid = rid := by
  constructor
  · rintro ⟨k, g, e, r⟩
    obtain ⟨g', e', -, v, -⟩ := lift (m := m) (B := B) (T := T) (y := y) (u' := u') (w := w) (pt := pt) hh e
    exact ⟨k, g', e', (congrArg View.rid v).trans r⟩
  · rintro ⟨k, g', e, r⟩
    obtain ⟨g, e', r'⟩ := back hh e
    exact ⟨k, g, e', r'.trans r⟩

theorem sent_keep {r : ℕ} {g : G.Dg} {l : G.H} (e : (m.1.sent r g l).isSome) : ((newMid m i n h B T hit y u' w z pt m.2.2).1.sent r g l).isSome := by
  rw [new_sent]; split_ifs; exacts [rfl, e]

theorem closed_lift (hh : Γ.hist i n = some h) {rid : G.Dg} {x : G.Spot} (c : Closed m Γ rid x) : Closed (newMid m i n h B T hit y u' w z pt m.2.2) (newGhost m Γ i n h B T y u' w pt) rid x := by
  obtain ⟨j, k, g, e, r, p, a, b, d⟩ := c
  obtain ⟨g', e', q, v, s⟩ := lift (m := m) (B := B) (T := T) (y := y) (u' := u') (w := w) (pt := pt) hh e
  have hP : g'.P = g.P := congrArg Request.prog q
  refine ⟨j, k, g', e', (congrArg View.rid v).trans r, hP ▸ p, hP ▸ a, hP ▸ b.trans s, ?_⟩
  rw [hP]
  refine d.imp id fun d => ⟨d.1, ?_⟩
  unfold Done Past.label at d ⊢
  rw [hP, v]
  exact ⟨d.2.1, fun l hl => sent_keep (d.2.2.1 l hl), fun b => (d.2.2.2 b).trans_le (Nat.add_le_add_right
    (card_le_card fun l hl => Pack.mem_earlier.2 ⟨(Pack.mem_earlier.1 hl).1, sent_keep (Pack.mem_earlier.1 hl).2⟩) _)⟩

theorem owner_none {P : G.Program} {x : G.Spot} {j : G.H} (hj : j ∈ P.senders x) : P.owner x = none := by
  cases e : P.owner x with
  | none => rfl
  | some l => rw [senders_of_owner e] at hj; exact absurd hj (notMem_empty _)

theorem closed_new (c : At X M m Γ i n h B T y) {x : G.Spot}
    (hx : rEnds m i h x ∨ (h.P.when x = h.v.len + 1 ∧ h.P.owner x = some i)) : Closed (newMid m i n h B T hit y u' w z pt m.2.2) (newGhost m Γ i n h B T y u' w pt) h.rid x := by
  have hw : h.P.when x = h.v.len + 1 := hx.elim (·.1) (·.1)
  refine ⟨i, n, h.after (.round (newMsg m i h B T y u' w pt)), by rw [new_hist, if_pos ⟨rfl, rfl⟩], rfl, c.hp, ?_, ?_, ?_⟩
  · show h.P.when x ≠ 0; omega
  · show h.P.when x ≤ h.sent + 1; rw [c.sent]; omega
  · refine hx.symm.imp (·.2) fun e => ⟨e.2.imp (·.1) (·.1), owner_of_ends e.2, fun l hl => ?_, fun b => ?_⟩
    · show ((newMid m i n h B T hit y u' w z pt m.2.2).1.sent (h.P.when x) (h.v.upto (h.P.when x - 1)).now l).isSome
      rw [hw, Nat.add_sub_cancel, whole_upto, new_sent]
      split_ifs with d
      · rfl
      · exact (Pack.sender_of_ends (Pack.not_bundled_of_sender (mem_sdiff.1 hl).1) e.2).2 l
          (mem_erase.2 ⟨fun a => d ⟨rfl, rfl, a⟩, hl⟩)
    · show #(h.P.preparers \ G.corrupt) < #(h.P.earlier ((newMid m i n h B T hit y u' w z pt m.2.2).1.sent (h.P.when x)
        (h.v.upto (h.P.when x - 1)).now)) + _
      have := (Pack.ends_bundled (P := h.P) b).1 e.2
      rw [hw, Nat.add_sub_cancel, whole_upto, c.earlier_new]
      omega

theorem msg_own {x : G.Spot} (hr : h.P.Recorded x) (hw : h.P.when x = h.v.len + 1) (ho : h.P.owner x = some i)
    (np : ∀ j k, x ≠ .part j k) : newMsg m i h B T y u' w pt x = newTau m i h B T u' x := by
  have e : ∀ μ : G.Msg, rFill i h μ pt x = μ x := fun μ => by
    unfold rFill; split_ifs
    · cases x with
      | part j k => exact absurd rfl (np j k)
      | _ => rfl
    · rfl
  unfold newMsg; rw [e]; unfold rMsg
  rw [if_pos ⟨hw, .inl ho⟩, if_neg (not_or.2 ⟨hr.2.1, hr.2.2.1⟩), if_pos ho, if_neg (hr.2.2.2.1 i ho)]

/-- The record at a place of the program. -/
theorem record_prog (p : G.Place) : (newTrack m i h B T y u' w pt).record (.prog p) =
    if h.P.Recorded (.prog p) ∧ (rEnds m i h (.prog p) ∨ (h.P.when (.prog p) = h.v.len + 1 ∧ h.P.owner (.prog p) = some i)) then
      some (newTau m i h B T u' (.prog p)) else T.record (.prog p) := by
  show rRecord m i h T _ _ _ = _
  unfold rRecord
  by_cases a : h.P.Recorded (.prog p) ∧ rEnds m i h (.prog p)
  · rw [if_pos a, if_pos ⟨a.1, .inl a.2⟩]
  · rw [if_neg a]
    by_cases b : h.P.Recorded (.prog p) ∧ h.P.when (.prog p) = h.v.len + 1 ∧ h.P.owner (.prog p) = some i
    · rw [if_pos b, if_pos ⟨b.1, .inr b.2⟩, msg_own b.1 b.2.1 b.2.2 fun _ _ e => nomatch e]
    · rw [if_neg b, if_neg fun d => d.2.elim (fun e => a ⟨d.1, e⟩) fun e => b ⟨d.1, e⟩]

theorem record_cases {x : G.Spot} {b} (e : (newTrack m i h B T y u' w pt).record x = some b) :
    (h.P.Recorded x ∧ (rEnds m i h x ∨ (h.P.when x = h.v.len + 1 ∧ h.P.owner x = some i))) ∨ T.record x = some b := by
  change rRecord m i h T _ _ _ = _ at e
  unfold rRecord at e
  split_ifs at e with a d
  exacts [.inl ⟨a.1, .inl a.2⟩, .inl ⟨d.1, .inr d.2⟩, .inr e]

theorem record_new {x : G.Spot} (hr : h.P.Recorded x)
    (hx : rEnds m i h x ∨ (h.P.when x = h.v.len + 1 ∧ h.P.owner x = some i)) :
    ((newTrack m i h B T y u' w pt).record x).isSome := by
  show (rRecord m i h T _ _ _).isSome
  unfold rRecord
  split_ifs with a d
  exacts [rfl, rfl, hx.elim (fun e => absurd ⟨hr, e⟩ a) fun e => absurd ⟨hr, e⟩ d]

theorem record_keep {x : G.Spot} (e : (T.record x).isSome) : ((newTrack m i h B T y u' w pt).record x).isSome := by
  show (rRecord m i h T _ _ _).isSome
  unfold rRecord
  split_ifs
  exacts [rfl, rfl, e]

theorem tau_kept {p : G.Place} {b} (hs : T.spoil = none) (e : T.record (.prog p) = some b) :
    newTau m i h B T u' (.prog p) = b := by
  unfold newTau rTau; simp only [hs, e, Option.getD_some]

theorem tau_fresh {p : G.Place} (hs : T.spoil = none) (e : T.record (.prog p) = none) (hm : h.P.Matched p) :
    newTau m i h B T u' (.prog p) = rU m i h B T (.prog p) := by
  unfold newTau rTau; simp only [hs, e, Option.getD_none, if_pos hm]

theorem log_keep {x : G.Spot} {l} (e : m.2.1.log h.rid x = some l) : (newMid m i n h B T hit y u' w z pt m.2.2).2.1.log h.rid x = some l := by
  rw [new_log]
  split_ifs
  · rw [e]; rfl
  · cases x with
    | part j k => dsimp only; split_ifs; exacts [by rw [e]; rfl, e]
    | _ => exact e

theorem log_cases {x : G.Spot} {l} (e : (newMid m i n h B T hit y u' w z pt m.2.2).2.1.log h.rid x = some l) : m.2.1.log h.rid x = some l ∨ x ∈ rWant m i h T ∨
    ∃ k, x = .part i k ∧ k.val < rCount i h ∧ i ∉ G.plus.1 := by
  rw [new_log] at e
  split_ifs at e with a
  · exact .inr (.inl a)
  · cases x with
    | part j k =>
      dsimp only at e
      split_ifs at e with d
      exacts [.inr (.inr ⟨k, by rw [d.1], d.2⟩), .inl e]
    | _ => exact .inl e

theorem part_recorded {k : Fin (parts G.deep)} (hk : k.val < rCount i h) (hi : i ∉ G.plus.1) :
    h.P.Recorded (.part i k) ∧ h.P.when (.part i k) = h.v.len + 1 := by
  unfold rCount at hk
  split_ifs at hk with d
  · have hw : h.P.when (.part i k) = h.v.len + 1 := by
      simp only [Program.when]; rw [if_pos ⟨d.2, hk⟩]; exact d.1.symm
    refine ⟨⟨by omega, ?_, ?_, ?_, not_bundle_of_owner (P := h.P) rfl⟩, hw⟩
    · rintro ⟨p, _, _, _, _, _, e, -⟩; cases e
    · rintro ⟨p, e, -⟩; cases e
    · intro j e; cases e; exact hi
  · omega

theorem formed_of {P : G.Program} {p : G.Place} (hr : P.Recorded (.prog p)) (nl : ¬ P.Loose p) : P.Formed p := by
  obtain ⟨a, b, c, d, -⟩ := hr
  unfold Program.Formed
  cases e : P.role p with
  | idle => simp [Program.when, e] at a
  | input j v => exact d j (by simp only [Program.owner, e])
  | note j v => exact absurd ⟨p, rfl, .inl ⟨j, v, e⟩⟩ c
  | kept => trivial
  | opened => trivial
  | loose S φ t => exact absurd ⟨S, φ, t, e⟩ nl
  | sum S t ws cu fx => exact absurd ⟨p, S, t, ws, cu, fx, rfl, e⟩ b

theorem truth_privs (c : At X M m Γ i n h B T y) {p : G.Place} (hf : h.P.Formed p) (W : G.Hand) (x x' : G.Priv)
    (e : G.Replies) : h.P.truth W (B.privs x) e p = h.P.truth W (B.privs x') e p := by
  unfold Program.truth
  cases r : h.P.role p with
  | input j v =>
    have hj : j ∉ G.plus.1 := by simpa only [Program.Formed, r] using hf
    have hp : j ∈ h.P.preparers := by
      have := (c.good.shape.places p).1
      simp only [Program.Fitted, r] at this; exact this.2
    have := privs_eq (c.run.joined (.inr rfl)) (j := j) (by rw [c.req]; exact c.good.shape.preparers.1 hp)
      (fun a => hj (c.ok.within a)) x x'
    simp only [this]
  | _ => rfl

/-- Before the doom the view of the run agrees with the main view before the round that it sends. -/
theorem before_main (c : At X M m Γ i n h B T y) (hd : ¬ T.doomed) {r : ℕ} (hr : r ≤ h.v.len + 1) :
    h.P.before r (h.P.replies h.v.seen) = h.P.before r (h.P.replies T.main.seen) := by
  have := ((c.run.main c.hp).2 hd).1
  conv_lhs => rw [this]
  exact (Agree.upto T.main h.v.len).before hr

end RoundName

end SeedEngine.Proof.Game
