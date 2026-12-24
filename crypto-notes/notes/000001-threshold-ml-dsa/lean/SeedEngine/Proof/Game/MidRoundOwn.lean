import SeedEngine.Proof.Game.MidRoundDone
/-! The run that sends. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {n : ℕ} {h : Past G} {B : G.Record} {T : G.Track} {y : G.Entry}
  {hit : Bool → Prop} {u' : G.Msg} {w : G.Replies} {z : ℕ → G.K.Λ} {pt : ℕ → G.K.Λ × G.K.Λ}

theorem Past.label_next : h.label (h.v.len + 1) = h.v.now := by simp [Past.label, View.upto, View.len]
theorem Past.on_next : (h.on (h.v.len + 1)).view = h.v := by simp [Past.on, View.upto, View.len]

/-- Earlier messages of the run stay. -/
theorem own_msg {r : ℕ} (hr : r ≤ h.v.len) (g : G.Dg) (j : G.H) :
    msg (newMid m i n h B T hit y u' w z pt m.2.2).1 r g j = msg m.1 r g j := by
  rw [new_msg, if_neg fun a => by omega]

theorem own_msg_next : msg (newMid m i n h B T hit y u' w z pt m.2.2).1 (h.v.len + 1) (h.label (h.v.len + 1)) i =
    newMsg m i h B T y u' w pt := by
  rw [new_msg, if_pos ⟨rfl, Past.label_next, rfl⟩]

theorem termsAt_old (c : At X M m Γ i n h B T y) {r : ℕ} (hr : r ≤ h.v.len) :
    termsAt h.P (rEnter m i h B T y u' w).2 i r = termsAt h.P B i r := by
  funext p
  unfold termsAt
  split_ifs with a
  · rw [rEnter_terms_ne c p i fun b => by have := a.2.1; have := b.2.2.1; omega]
  · rfl

theorem record_old {x : G.Spot} (hx : h.P.when x ≠ h.v.len + 1) :
    (newTrack m i h B T y u' w pt).record x = T.record x := by
  show rRecord _ _ _ _ _ _ x = _
  unfold rRecord
  rw [if_neg fun a => hx a.2.1, if_neg fun a => hx a.2.1]

theorem owner_not_sender {P : G.Program} {x : G.Spot} {j l : G.H} (ho : P.owner x = some j) : l ∉ P.senders x := by
  cases x with
  | prog p => 
    simp only [Program.owner, Program.senders] at ho ⊢
    cases e : P.role p <;> simp_all
  | _ => simp_all [Program.owner, Program.senders]

theorem record_own {x : G.Spot} (hr : h.P.Recorded x) (hx : h.P.when x = h.v.len + 1) (ho : h.P.owner x = some i) :
    (newTrack m i h B T y u' w pt).record x = some (newMsg m i h B T y u' w pt x) := by
  show rRecord _ _ _ _ _ _ x = _
  unfold rRecord
  rw [if_neg fun a => (by rw [owner_of_ends a.2.2] at ho; cases ho), if_pos ⟨hr, hx, ho⟩]

theorem when_of_sum {P : G.Program} {p : G.Place} (hs : P.IsSum (.prog p)) : P.when (.prog p) = P.round p := by
  obtain ⟨p', S, a, w, c, b, e, e'⟩ := hs
  cases e
  simp [Program.when, e']

theorem when_of_owner {P : G.Program} {p : G.Place} {j : G.H} (ho : P.owner (.prog p) = some j) : P.when (.prog p) = P.round p := by
  simp only [Program.owner, Program.when] at ho ⊢
  cases e : P.role p <;> simp_all

theorem run_own (c : At X M m Γ i n h B T y) (t : Treed m i h B z pt) :
    RunOk X (newMid m i n h B T hit y u' w z pt m.2.2) none i n (h.after (.round (newMsg m i h B T y u' w pt)))
      (rEnter m i h B T y u' w).2 (newTrack m i h B T y u' w pt) := by
  have r := c.run
  have s := c.sent
  have lt := c.lt
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := rEnter_same (m := m) (i := i) (h := h) (B := B) (T := T) (y := y) (u' := u') (w := w)
  have live : ∃ k, m.1.runs i n = .live k := by
    have := r.count; rw [if_pos rfl] at this; exact this.2.2
  refine ⟨r.honest, r.name, ⟨r.salt.1, ?_⟩, r.leads, r.clear, r.tests, ⟨e1 ▸ r.record.1, e2 ▸ r.record.2.1, e5 ▸ r.record.2.2.1,
    r.record.2.2.2⟩, ?_, fun _ => ?_, fun k h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_, fun x ho h0 h1 => ?_, fun _ k h1 h2 h3 => ?_,
    fun _ p hs hi => ?_, fun _ k x h1 h2 h3 hx => ?_, fun _ k h1 h2 h3 => ?_, fun p b ho hb => ?_,
    fun hp x h0 h1 h2 hd => ?_, fun hp => r.main hp, fun hf => ?_⟩
  · rw [new_F, rFunc_count]; exact r.salt.2
  · rw [if_neg nofun]; exact .inr (congrArg (· + 1) s)
  · have := r.joined (.inr rfl)
    unfold Record.Joined at this ⊢
    rwa [e2, e5]
  · change k ≤ h.sent + 1 at h2
    change (h.entry k).isSome
    rcases h2.lt_or_eq with a | a
    · exact r.entries k h1 (by omega)
    · rw [a, c.hy]; rfl
  · rw [new_runs, if_pos ⟨rfl, rfl⟩]
    refine ⟨rfl, .inl (Nat.succ_ne_zero _), ?_⟩
    obtain ⟨k, hk⟩ := live
    have st := r.state
    rw [hk] at st
    have hp : i ∈ (h.after (.round (newMsg m i h B T y u' w pt))).P.preparers := c.hp
    rw [new_F, rFunc_stand, if_pos hp]
    rw [if_pos c.hp] at st
    change _ = Stand.going h.rid (min (h.sent + 1) (h.P.depth + 1) + 1)
    split_ifs with a
    · congr 1; have := a.2.2; omega
    · rw [st.2.2]; congr 1
      have : ¬ h.v.len ≤ h.P.depth := fun b => a ⟨rfl, rfl, b⟩
      omega
  · rw [new_F, rFunc_went]; exact r.went
  · rw [e3]; exact r.car
  · rw [new_F, rFunc_store, e4]; exact r.las
  · have hp : i ∈ (h.after (.round (newMsg m i h B T y u' w pt))).P.preparers ∧
        1 ≤ (h.after (.round (newMsg m i h B T y u' w pt))).sent := ⟨c.hp, Nat.succ_pos _⟩
    rw [if_pos hp]
    change _ = msg _ (min (h.sent + 1) h.P.last) (h.label (min (h.sent + 1) h.P.last)) i
    rw [min_eq_left (by omega), s, own_msg_next]; rfl
  · exact (r.stands x ho h0 h1).trans (congrFun (own_msg h1 _ _).symm x)
  · rw [rEnter_given]
    change k ≤ h.sent + 1 at h2
    change k ≤ h.P.depth + 1 at h3
    change _ = some (h.P.replies (h.on k).view.seen)
    split_ifs with a
    · rw [a.2.1, Past.on_next]
    · refine r.given c.hp k h1 ?_ h3
      by_contra b
      exact a ⟨rfl, by omega, by omega⟩
  · change if h.P.round p ≤ h.sent + 1 then ∃ y' d, h.entry (h.P.round p) = some y' ∧ _ = some (h.P.privately i
      (h.P.own i (Vault.world _ h.rid _).toHand h.L.priv) (h.P.replies (h.on (h.P.round p)).view.seen) y' p, d) ∧
      msg _ (h.P.round p) (h.label (h.P.round p)) i (.prog p) = h.P.cut (.prog p) d else _
    rw [new_world, rEnter_world]
    have o := r.terms c.hp p hs hi
    by_cases a : h.P.round p = h.v.len + 1
    · rw [if_pos (by omega)]
      obtain ⟨k1, k2⟩ := rEnter_terms (u' := u') (w := w) (pt := pt) c hs a hi
      refine ⟨y, rShown m i h B T y u' w p, by rw [a, ← s]; exact c.hy, ?_, ?_⟩
      · rw [k1, a, Past.on_next]
      · rw [a, own_msg_next, k2]
    · rw [rEnter_terms_ne c p i fun b => a b.2.2.1]
      by_cases b : h.P.round p ≤ h.sent
      · rw [if_pos b] at o
        rw [if_pos (by omega), own_msg (by omega)]; exact o
      · rw [if_neg b] at o
        rw [if_neg (by omega)]; exact o
  · change k ≤ h.sent + 1 at h2
    change msg _ k (h.label k) i x = 0
    rcases h2.lt_or_eq with a | a
    · rw [own_msg (by omega)]; exact r.zero c.hp k x h1 (by omega) h3 hx
    · rw [a, s] at hx ⊢
      rw [own_msg_next]; exact newMsg_zero c hx
  · change k ≤ h.sent + 1 at h2
    change ∃ z', Coined m.2.2.tab h.P i k (h.label k) (msg _ k (h.label k) i) z' ∧ ∀ x, h.P.when x = k → h.P.owner x = some i →
      msg _ k (h.label k) i x = h.P.listed (Vault.world _ h.rid _) h.L.priv (h.on k).view.seen (termsAt h.P _ i k) z' x ∧
      (h.P.Recorded x → _ = some (msg _ k (h.label k) i x))
    rw [new_world, rEnter_world]
    rcases h2.lt_or_eq with a | a
    · obtain ⟨z', k1, k2⟩ := r.lists c.hp k h1 (by omega) h3
      rw [own_msg (by omega), termsAt_old c (by omega)]
      refine ⟨z', k1, fun x hx ho => ⟨(k2 x hx ho).1, fun hr => ?_⟩⟩
      rw [record_old (by omega)]; exact (k2 x hx ho).2 hr
    · rw [a, s, own_msg_next, Past.on_next, Past.label_next]
      exact ⟨z, newMsg_coined c t, fun x hx ho => ⟨newMsg_list c t hx ho, fun hr => record_own hr hx ho⟩⟩
  · change h.P.round p ≤ h.sent + 1 ∧ b = msg _ (h.P.round p) (h.label (h.P.round p)) i (.prog p)
    rw [rEnter_own (pt := pt) c] at hb
    split_ifs at hb with a
    · cases hb
      rw [a.1, own_msg_next]; exact ⟨by omega, rfl⟩
    · obtain ⟨k1, k2⟩ := r.own p b ho hb
      rw [own_msg (by omega)]; exact ⟨by omega, k2⟩
  · exact done_new (k := h.after (.round (newMsg m i h B T y u' w pt))) (n' := n) c t
      (by rw [new_hist]; exact if_pos ⟨rfl, rfl⟩) rfl hp x h0 h1 h2 hd
  · rw [e9, c.hs.not_first c.hh c.hp (by omega) c.hB] at hf; cases hf

end SeedEngine.Proof.Game
