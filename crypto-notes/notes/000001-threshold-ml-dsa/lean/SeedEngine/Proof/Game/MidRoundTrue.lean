import SeedEngine.Proof.Game.MidRoundField
/-! The values of a round are the true ones. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {n : ℕ} {h : Past G} {B : G.Record} {T : G.Track} {y : G.Entry}
  {hit : Bool → Prop} {u' : G.Msg} {w : G.Replies} {z : ℕ → G.K.Λ} {pt : ℕ → G.K.Λ × G.K.Λ}

theorem formed_of_recorded {P : G.Program} {p : G.Place} (hr : P.Recorded (.prog p)) (hl : ¬ P.Loose p) : P.Formed p := by
  obtain ⟨h0, h1, h2, h3, -⟩ := hr
  cases e : P.role p with
  | idle => simp [Program.when, e] at h0
  | input j a => simpa [Program.Formed, e] using h3 j (by simp [Program.owner, e])
  | note j a => exact absurd ⟨p, rfl, .inl ⟨j, a, e⟩⟩ h2
  | kept => simp [Program.Formed, e]
  | opened => simp [Program.Formed, e]
  | loose S φ o => exact absurd ⟨S, φ, o, e⟩ hl
  | sum S a ws k b => exact absurd ⟨p, S, a, ws, k, b, rfl, e⟩ h1

theorem matched_of_loose {P : G.Program} {p : G.Place} (hl : P.Loose p) : P.Matched p := by
  obtain ⟨S, φ, o, e⟩ := hl; simp [Program.Matched, e]

theorem opens_of_formed {P : G.Program} {p : G.Place} (hf : P.Formed p) (hm : ¬ P.Matched p) :
    P.Opens p .fixed ∨ P.Opens p .bare := by
  cases e : P.role p with
  | opened S φ how =>
    cases how with
    | fixed => exact .inl ⟨S, φ, e⟩
    | bare => exact .inr ⟨S, φ, e⟩
    | covered => simp [Program.Matched, e] at hm
  | _ => simp_all [Program.Formed, Program.Matched]

theorem owner_of_given {P : G.Program} {x : G.Spot} (hg : P.Given x) : ∃ j, P.owner x = some j := by
  obtain ⟨p, rfl, ⟨j, a, e⟩ | ⟨j, a, e, -⟩⟩ := hg <;> exact ⟨j, by simp [Program.owner, e]⟩

theorem owner_of_sum {P : G.Program} {x : G.Spot} (hg : P.IsSum x) : P.owner x = none := by
  obtain ⟨p, S, a, ws, k, b, rfl, e⟩ := hg; simp [Program.owner, e]

theorem owner_of_sender {P : G.Program} {x : G.Spot} {j : G.H} (hj : j ∈ P.senders x) : P.owner x = none := by
  cases e : P.owner x with
  | none => rfl
  | some l => rw [senders_of_owner e] at hj; exact absurd hj (notMem_empty _)

theorem owner_of_ends {P : G.Program} {x : G.Spot} {j : G.H} {s : G.H → Option G.Msg} (he : P.Ends x j s) : P.owner x = none :=
  he.elim (fun a => owner_of_sender a.1) fun a => Pack.owner_bundled a.1

theorem not_bundle_of_owner {P : G.Program} {x : G.Spot} {j : G.H} (ho : P.owner x = some j) : ¬ x.IsBundle := by
  rintro ⟨b, rfl⟩; cases ho

theorem upto_self (v : G.View) : v.upto v.len = v := by simp [View.upto, View.len]

theorem rFill_ne {μ : G.Msg} {x : G.Spot} (np : ∀ l k, x ≠ .part l k) : rFill i h μ pt x = μ x := by
  unfold rFill; split_ifs
  · cases x with
    | part l k => exact absurd rfl (np l k)
    | _ => rfl
  · rfl

theorem grown_congr {Tb' : Tb G} {g j} {part part' : ℕ → G.K.Λ × G.K.Λ} {c d z'} (w : Grown Tb' g j part c d z')
    (e : ∀ k < c, part k = part' k) : Grown Tb' g j part' c d z' := by
  induction w with
  | zero => exact .zero
  | succ _ t ih => exact .succ (ih fun k hk => e k (by omega)) (by rw [← e _ (by omega)]; exact t)

theorem parts_le {a b : ℕ} (e : a ≤ b) : parts a ≤ parts b :=
  Nat.div_le_div_right (Nat.mul_le_mul e (by omega))

namespace At
theorem runs (c : At X M m Γ i n h B T y) : RunOk X m (some (i, n)) i n h B T := c.hs.runAt c.hh c.hB c.hT
theorem names (c : At X M m Γ i n h B T y) : NameOk X M m Γ h.rid B T := c.hs.nameAt c.hB c.hT
theorem prog (c : At X M m Γ i n h B T y) : B.req.prog = h.P := by rw [c.runs.record.2.1]
theorem rules (c : At X M m Γ i n h B T y) : h.P.Good (M h.P) X := c.prog ▸ c.hs.good c.hX c.hB
theorem values (c : At X M m Γ i n h B T y) : h.P.Values (m.2.1.world h.rid B).toHand := c.prog ▸ c.names.values
theorem privs_self (c : At X M m Γ i n h B T y) (x : G.Priv) : B.privs x i = h.L.priv := by
  simp [Record.privs, c.runs.record.2.2.1]

theorem calm (c : At X M m Γ i n h B T y) (hs : T.spoil = none) (hS : ¬ h.P.Sealed) : ¬ T.doomed := by
  have := c.names.spoil
  rw [hs, c.prog] at this
  exact fun d => hS (this.2.2 d)

/-- Before the doom the view of the run is a part of the main view. -/
theorem main_before (c : At X M m Γ i n h B T y) (hd : ¬ T.doomed) {r : ℕ} (hr : r ≤ h.v.len + 1) :
    h.P.before r (h.P.replies T.main.seen) = h.P.before r (h.P.replies h.v.seen) := by
  have e := ((c.runs.main c.hp).2 hd).1
  have := (Agree.upto T.main h.v.len).before (P := h.P) hr
  rw [← e] at this
  exact this.symm

theorem run_before (c : At X M m Γ i n h B T y) (hd : ¬ T.doomed) (hS : ¬ h.P.Sealed) (x : G.Priv) {r : ℕ}
    (hr : r ≤ h.v.len + 1) :
    h.P.before r (B.run (m.2.1.F.streams B.req.prog h.rid) x) = h.P.before r (h.P.replies h.v.seen) := by
  rw [← c.main_before hd hr]
  refine before_congr fun p hp => ?_
  have a := (c.runs.main c.hp).1
  have b := (c.rules.shape.places p).2
  exact (c.hs.run_main c.hX c.hB c.hT hd (c.prog ▸ hS) x p (by rw [c.prog, ← c.names.stage.1]; omega)).trans (by rw [c.prog])

/-- A place that the run completes or owns in this round is not closed. -/
theorem shut (c : At X M m Γ i n h B T y) {x : G.Spot}
    (hx : rEnds m i h x ∨ (h.P.when x = h.v.len + 1 ∧ h.P.owner x = some i)) : ¬ Closed m Γ h.rid x :=
  hx.elim (fun a => c.hs.open_ends c.ok c.hX c.hh c.hp a.1 a.2) fun a => c.hs.open_place c.hX c.hh c.hp a.1 (.inl a.2)

/-- The run of a party that has sent under the label of this round. -/
theorem peer (c : At X M m Γ i n h B T y) {l : G.H} (hl : (m.1.sent (h.v.len + 1) h.v.now l).isSome) :
    ∃ n' k, Γ.hist l n' = some k ∧ l ∈ k.P.preparers ∧ h.v.len + 1 ≤ k.sent ∧ k.P = h.P ∧ k.rid = h.rid ∧
      k.v.upto h.v.len = h.v ∧ RunOk X m (some (i, n)) l n' k B T := by
  obtain ⟨n', k, hk, hp, -, le, -, g⟩ := (c.hs.sent _ _ _).1 hl
  obtain ⟨B', T', -, -, r⟩ := c.hs.run l n' k hk
  have := r.sent_le
  obtain ⟨-, e, -, ev⟩ := c.hs.same_label c.hX c.hh hk (r := h.v.len) (r' := h.v.len) le_rfl (by omega)
    (by rw [upto_self]; exact g)
  have er : k.rid = h.rid := (congrArg View.rid ev).symm
  exact ⟨n', k, hk, hp, le, by unfold Past.P; rw [e], er, ev.symm.trans (upto_self _), c.hs.runAt hk (er ▸ c.hB) (er ▸ c.hT)⟩
end At

theorem alike_refl (N : G.Matching) (W : G.Hand) : N.Alike W W := ⟨rfl, rfl, rfl, rfl⟩

theorem newTau_true' (c : At X M m Γ i n h B T y) {x : G.Spot} (hr : h.P.Recorded x)
    (hx : rEnds m i h x ∨ (h.P.when x = h.v.len + 1 ∧ h.P.owner x = some i)) (np : ∀ j k, x ≠ .part j k) :
    newTau m i h B T u' x = actual h.P (m.2.1.world h.rid B) (B.privs h.L.priv) h.v.seen 0 x := by
  have want : Wanted h.P T x → rU m i h B T x = actual h.P (m.2.1.world h.rid B) (B.privs h.L.priv) h.v.seen 0 x :=
    fun hw => if_pos (mem_filter.2 ⟨mem_univ _, hr, hx, hw⟩)
  have hw : h.P.when x = h.v.len + 1 := hx.elim (·.1) (·.1)
  have shut : ¬ Closed m Γ h.rid x := c.shut hx
  cases x with
  | part j k => exact absurd rfl (np j k)
  | prog p =>
    have rd : h.P.round p = h.v.len + 1 := by rw [← when_prog hr.1, hw]
    unfold newTau rTau
    cases hs : T.spoil with
    | some W =>
      simp only []
      split_ifs with hl
      · exact want ⟨matched_of_loose hl, by simpa [hs] using hl⟩
      · have hf := formed_of_recorded hr hl
        have := (c.hs.spoil_values c.ok c.hX c.hB c.hT hs h.L.priv (h.P.replies h.v.seen)).1 p (c.prog ▸ hf)
        rw [c.prog] at this
        rw [this, actual_prog (.inr hf)]
    | none =>
      simp only []
      cases hb : T.record (.prog p) with
      | some b =>
        obtain ⟨p', e, hS, hf, -⟩ := (c.names.recorded _ b hb).2.resolve_left shut
        cases e
        have := (c.names.truths hs hS p b h.L.priv hb (not_loose_of_formed hf)).2
        rw [c.prog] at this hS hf
        rw [Option.getD_some, this, actual_prog (.inr hf)]
        exact truth_before (c.main_before (c.calm hs hS) rd.le) _ _
      | none =>
        rw [Option.getD_none]
        by_cases hm : h.P.Matched p
        · rw [if_pos hm]; exact want ⟨hm, by simpa [hs] using hb⟩
        · have hf := formed_of_recorded hr fun a => hm (matched_of_loose a)
          have ho := opens_of_formed hf hm
          have he : rEnds m i h (.prog p) := hx.resolve_right fun a => by
            rcases ho with ⟨S, φ, e⟩ | ⟨S, φ, e⟩ <;> simp [Program.owner, e] at a
          have hS : h.P.Opens p .bare → ¬ h.P.Sealed := fun ⟨S, φ, e⟩ s => by simpa [e] using s p
          have ha : h.P.Asks T.doomed p := ho.elim .inl fun b => .inr ⟨c.calm hs (hS b), .inr ⟨_, b⟩⟩
          rw [if_neg hm, if_pos ha, actual_prog (.inr hf), rA,
            if_pos (show p ∈ rShow m i h T from mem_filter.2 ⟨mem_univ _, ⟨he, hs, hb, ha⟩, hm⟩)]
          rcases ho with o | o
          · exact (c.rules.unread.1 _ _ c.values (alike_refl _ _)).1 _ _ _ _ p o
          · exact truth_before (c.run_before (c.calm hs (hS o)) (hS o) _ rd.le) _ _
  | _ => exact want trivial

theorem newMsg_ends' (c : At X M m Γ i n h B T y) {x : G.Spot} (he : rEnds m i h x) (hi : i ∈ h.P.senders x)
    (ns : ¬ h.P.IsSum x) (nb : ¬ x.IsBundle) :
    newMsg m i h B T y u' w pt x = h.P.term none (m.2.1.world h.rid B) h.v.seen x + rKappa m h T x -
      ∑ l ∈ (h.P.senders x \ G.corrupt).erase i, msg m.1 (h.v.len + 1) h.v.now l x := by
  have ho := owner_of_sender hi
  have np : ∀ l k, x ≠ .part l k := fun l k e => by subst e; cases ho
  have ng : ¬ h.P.Given x := fun g => by obtain ⟨j, e⟩ := owner_of_given g; rw [ho] at e; cases e
  have hr : h.P.Recorded x := ⟨by rw [he.1]; omega, ns, ng, fun j e => (by rw [ho] at e; cases e), nb⟩
  unfold newMsg
  rw [rFill_ne np]
  delta rMsg
  rw [if_pos ⟨he.1, .inr hi⟩, if_neg (not_or.2 ⟨ns, ng⟩), if_neg (by rw [ho]; nofun), if_neg nb, if_pos he,
    newTau_true' c hr (.inl he) np, actual_none ho]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  unfold msg
  cases m.1.sent (h.v.len + 1) h.v.now l <;> rfl

/-- Once more than `n_h - κ` have sent under the label, a packed place has completed for an earlier sender. -/
theorem At.packed_peer (c : At X M m Γ i n h B T y) {x : G.Spot} (hb : h.P.Bundled x) (hx : h.P.when x = h.v.len + 1)
    (more : #(h.P.preparers \ G.corrupt) < #(h.P.earlier (m.1.sent (h.v.len + 1) h.v.now)) + Fintype.card G.σ) :
    ∃ l n' k, Γ.hist l n' = some k ∧ l ∈ k.P.preparers ∧ h.v.len + 1 ≤ k.sent ∧ k.P = h.P ∧ k.rid = h.rid ∧
      k.v.upto h.v.len = h.v ∧ RunOk X m (some (i, n)) l n' k B T ∧ Done m.1 k x := by
  have sp := (Pack.spare_of_bundled c.rules.shape hb).1
  have c1 : #G.corrupt ≤ G.f := (card_le_card c.ok.within).trans G.plus.2.le
  have c2 := le_card_sdiff G.corrupt h.P.preparers
  obtain ⟨l, hl⟩ := card_pos.1 (show 0 < #(h.P.earlier (m.1.sent (h.v.len + 1) h.v.now)) by omega)
  obtain ⟨n', k, hk, hp, le, eP, er, ev, r⟩ := c.peer (Pack.mem_earlier.1 hl).2
  have lab : k.label (h.v.len + 1) = h.v.now := congrArg View.now ev
  refine ⟨l, n', k, hk, hp, le, eP, er, ev, r, ?_⟩
  unfold Done
  rw [eP, hx, lab, Pack.senders_bundled hb]
  exact ⟨Pack.owner_bundled hb, fun _ a => absurd (mem_sdiff.1 a).1 (notMem_empty _), fun _ => more⟩

/-- Then the record holds its true reply. -/
theorem At.value_packed (c : At X M m Γ i n h B T y) {x : G.Spot} (hb : h.P.Bundled x) (hx : h.P.when x = h.v.len + 1)
    (more : #(h.P.preparers \ G.corrupt) < #(h.P.earlier (m.1.sent (h.v.len + 1) h.v.now)) + Fintype.card G.σ) :
    T.value x = h.P.term none (m.2.1.world h.rid B) h.v.seen x := by
  obtain ⟨l, n', k, hk, hp, le, eP, er, ev, r, dn⟩ := c.packed_peer hb hx more
  have h0 : k.P.when x ≠ 0 := by rw [eP]; omega
  have h1 : k.P.when x ≤ k.sent := by rw [eP]; omega
  have := (r.done hp x h0 h1 (.inr (eP ▸ hb)) dn).1 (Pack.recorded_of_bundled (eP ▸ hb) h0)
  rw [Track.value, this, Option.getD_some, eP, hx, er]
  exact congrArg (fun v : G.View => h.P.term none (m.2.1.world h.rid B) v.seen x) ev

theorem newMsg_bundle' (c : At X M m Γ i n h B T y) {b : G.Bundle} (hx : h.P.when (.bundle b) = h.v.len + 1) :
    newMsg m i h B T y u' w pt (.bundle b) = h.P.packed T (m.1.table h.P) (rLas m) h.v (m.1.sent (h.v.len + 1) h.v.now)
      (fun p => h.P.term none (m.2.1.world h.rid B) h.v.seen (.prog p)) i u' (.bundle b) := by
  unfold newMsg
  rw [rFill_ne fun _ _ e => by cases e]
  delta rMsg
  rw [if_pos ⟨hx, .inr c.hp⟩, if_neg (not_or.2 ⟨fun ⟨_, _, _, _, _, _, e, _⟩ => (nomatch e), fun ⟨_, e, _⟩ => nomatch e⟩),
    if_neg nofun, if_pos ⟨b, rfl⟩]
  simp only [Program.packed]
  split_ifs with lt
  · rfl
  · congr 2
    funext s
    refine sum_congr rfl fun p hp => congrArg _ (congrArg _ ?_)
    obtain ⟨hb, hw, -⟩ := Pack.bundled_of c.rules.shape (mem_filter.1 hp).2.1
    rw [hx] at hw
    have hr := Pack.recorded_of_bundled hb (by omega)
    split_ifs with he
    · rw [newTau_true' c hr (.inl he.2) (fun _ _ e => by cases e), actual_none (Pack.owner_bundled hb)]
    · exact c.value_packed hb hw (lt_of_le_of_ne (not_lt.1 lt) fun e => he ⟨hr, hw, (Pack.ends_bundled hb).2 e.symm⟩)

theorem newMsg_coined' (c : At X M m Γ i n h B T y) (t : Treed m i h B z pt) :
    Coined m.2.2.tab h.P i (h.v.len + 1) h.v.now (newMsg m i h B T y u' w pt) z := by
  unfold Coined
  split_ifs with hd
  · obtain ⟨d, g⟩ := t.grown
    have hc : rCount i h = parts (h.P.layers i) := if_pos hd
    rw [hc] at g
    refine ⟨d, grown_congr g fun k hk => ?_⟩
    have lt : k < parts G.deep := hk.trans_le (parts_le (c.rules.shape.dealers i hd.2).2.2.1)
    have hd' : rDeals i h := hd
    simp only [Msg.part, dif_pos lt, newMsg, rFill, if_pos hd', Msg.fill, hk, and_self, if_true]
  · have hc : rCount i h = 0 := if_neg hd
    exact funext fun k => t.zero k (by omega)

theorem rOffset_ends' (c : At X M m Γ i n h B T y) {p : G.Place} (hs : h.P.IsSum (.prog p)) (he : rEnds m i h (.prog p)) :
    (∀ l ∈ (h.P.senders (.prog p) \ G.corrupt).erase i, (B.terms p l).isSome) ∧
    h.P.summed (m.2.1.world h.rid B).toHand (B.run (m.2.1.F.streams B.req.prog h.rid) h.L.priv) p + rOffset m i h T u' p =
      h.P.term none (m.2.1.world h.rid B) h.v.seen (.prog p) + rKappa m h T (.prog p) := by
  have rd : h.P.round p = h.v.len + 1 := by rw [← when_prog (by rw [he.1]; omega), he.1]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨n', k, hk, hp, le, eP, -, -, r⟩ := c.peer ((Pack.sender_of_ends (Pack.not_bundled_of_sum hs) he.2).2 l hl)
    have := r.terms hp p (eP ▸ hs) (eP ▸ (mem_sdiff.1 (mem_of_mem_erase hl)).1)
    rw [if_pos (by rw [eP, rd]; exact le)] at this
    obtain ⟨_, _, -, e', -⟩ := this
    rw [e']; rfl
  · rw [term_summed hs, rOffset, if_pos he]
    cases hW : T.spoil with
    | some W =>
      have a := c.hs.spoil_values c.ok c.hX c.hB c.hT hW h.L.priv (h.P.replies h.v.seen)
      have b := c.hs.spoil_values c.ok c.hX c.hB c.hT hW h.L.priv (B.run (m.2.1.F.streams B.req.prog h.rid) h.L.priv)
      simp only [Option.map_some, Option.getD_some]
      rw [← c.prog] at a ⊢
      rw [a.2.2.2, a.2.1, b.2.1]
      abel
    | none =>
      simp only [Option.map_none, Option.getD_none, add_zero]
      congr 1
      by_cases hS : h.P.Sealed
      · obtain ⟨p', S, a, ws, k, b, e, e'⟩ := hs
        cases e
        cases b with
        | false => exact absurd (hS p) (by simp [e'])
        | true => exact (c.rules.unread.1 _ _ c.values (alike_refl _ _)).2.1 _ _ p S a ws k e'
      · exact summed_before (c.run_before (c.calm hW hS) hS _ rd.le) _

/-- The shown terms after the party enters are those that its notes read. -/
theorem termsAt_enter (B : G.Record) (t : G.Sets → G.Stream) (x : G.Priv) (r : ℕ) (e : G.Replies) (o : G.Replies) :
    termsAt B.req.prog (B.enter t x i r e y o w).2 i r = fun p => match B.req.prog.role p with
      | .sum .. => B.shownTerms t x i r (B.req.prog.privately i (B.req.prog.own i (B.hand t) x) e y) o w p
      | _ => 0 := by
  funext p
  unfold termsAt
  cases hp : B.req.prog.role p with
  | sum S a ws k b =>
    have hs : B.req.prog.IsSum (.prog p) := ⟨p, S, a, ws, k, b, rfl, hp⟩
    have eS : B.req.prog.senders (.prog p) = S := by simp [Program.senders, hp]
    by_cases hc : B.req.prog.round p = r ∧ i ∈ S
    · simp only [Record.enter, hp, hs, eS, hc, and_self, if_true, update_self, Option.map_some, Option.getD_some]
    · simp only [hs, eS, true_and, if_neg hc, Record.shownTerms]
  | _ =>
    refine if_neg fun a => ?_
    obtain ⟨p', S, a, ws, k, b, e, e'⟩ := a.1
    cases e; rw [hp] at e'; cases e'

theorem newMsg_list' (c : At X M m Γ i n h B T y) (t : Treed m i h B z pt) {x : G.Spot} (hx : h.P.when x = h.v.len + 1)
    (ho : h.P.owner x = some i) : newMsg m i h B T y u' w pt x = h.P.listed (m.2.1.world h.rid B) h.L.priv h.v.seen
      (termsAt h.P (rEnter m i h B T y u' w).2 i (h.v.len + 1)) z x := by
  have h0 : h.P.when x ≠ 0 := by omega
  by_cases np : ∀ l k, x ≠ .part l k
  · have ns : ¬ h.P.IsSum x := fun a => by rw [owner_of_sum a] at ho; cases ho
    unfold newMsg
    rw [rFill_ne np]
    delta rMsg
    rw [if_pos ⟨hx, .inl ho⟩]
    by_cases hg : h.P.Given x
    · rw [if_pos (.inr hg)]
      obtain ⟨p, rfl, hp⟩ := hg
      have rd : h.P.round p = h.v.len + 1 := by rw [← when_prog h0, hx]
      have le : h.v.len ≤ h.P.depth := by
        have := c.rules.shape.round_depth (p := p) fun ⟨_, _, _, e⟩ => by simp [Program.owner, e] at ho
        omega
      have te := termsAt_enter (i := i) (y := y) (w := w) B (m.2.1.F.streams B.req.prog h.rid) h.L.priv (h.v.len + 1)
        (h.P.replies h.v.seen) (rOffset m i h T u')
      simp only [rEnter, if_pos le]
      rw [← c.prog] at hp rd ho ⊢
      rw [← c.prog] at te
      rw [te]
      rcases hp with ⟨j, a, e⟩ | ⟨j, a, e, hj⟩
      · obtain rfl : j = i := by simpa [Program.owner, e] using ho
        rw [listed_note e]
        simp only [Record.enter, e, rd, if_true, Option.getD_some]
        rfl
      · obtain rfl : j = i := by simpa [Program.owner, e] using ho
        rw [listed_input (x := fun _ => h.L.priv) e]
        simp only [Record.enter, e, rd, hj, and_self, if_true, Option.getD_some]
        rfl
    · rw [if_neg (not_or.2 ⟨ns, hg⟩), if_pos ho]
      have nn : ∀ p j a, x = .prog p → h.P.role p ≠ .note j a := fun p j a e e' => hg ⟨p, e, .inl ⟨j, a, e'⟩⟩
      split_ifs with hi
      · have nq : ∀ p, x ≠ .prog p := fun p e => by
          subst e
          cases e' : h.P.role p with
          | input j a => exact hg ⟨p, rfl, .inr ⟨j, a, e', by simpa [Program.owner, e'] using (by simpa [Program.owner, e'] using ho : j = i) ▸ hi⟩⟩
          | note j a => exact nn p j a rfl e'
          | _ => simp [Program.owner, e'] at ho
        have sp := c.hs.spread_plus c.ok c.hX c.hB c.hT
        rw [c.prog] at sp
        rw [rMine, dif_pos ⟨h.L.priv⟩, listed_eq c.rules.shape sp hi h0 ho, listed_no_coins np _ _ _ 0 z]
        exact listed_no_priv nq ..
      · have hr : h.P.Recorded x := ⟨h0, ns, hg, fun j e => (by rw [ho] at e; cases e; exact hi), not_bundle_of_owner ho⟩
        rw [newTau_true' c hr (.inr ⟨hx, ho⟩) np, actual_some ho, c.privs_self, listed_no_coins np _ _ _ 0 z]
        exact listed_no_terms nn ..
  · simp only [not_forall, not_not] at np
    obtain ⟨l, k, rfl⟩ := np
    obtain rfl : l = i := by simpa [Program.owner] using ho
    have hk : l ∈ h.P.dealers ∧ k.val < parts (h.P.layers l) := by
      by_contra a; simp only [Program.when, if_neg a] at h0; exact h0 rfl
    have hd : rDeals l h := ⟨by simp only [Program.when, if_pos hk] at hx; exact hx.symm, hk.1⟩
    have hc : rCount l h = parts (h.P.layers l) := if_pos hd
    simp only [newMsg, rFill, if_pos hd, Msg.fill, hk.2, and_self, if_true]
    rw [t.part k (hc ▸ hk.2), rPart, Msg.part, dif_pos k.2]
    exact (listed_coins (fun a ha => if_pos ha) _ _ _).trans (listed_no_priv (fun _ e => by cases e) ..)

end SeedEngine.Proof.Game
