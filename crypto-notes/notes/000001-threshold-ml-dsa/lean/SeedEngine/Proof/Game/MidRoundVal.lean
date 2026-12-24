import SeedEngine.Proof.Game.MidRoundField
import SeedEngine.Proof.Game.MidRoundTrue
/-! The values that a preparer sends and records in a round. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {n : ℕ} {h : Past G} {B : G.Record} {T : G.Track} {y : G.Entry}
  {hit : Bool → Prop} {u' : G.Msg} {w : G.Replies} {z : ℕ → G.K.Λ} {pt : ℕ → G.K.Λ × G.K.Λ}

theorem At.run (c : At X M m Γ i n h B T y) : RunOk X m (some (i, n)) i n h B T := by
  obtain ⟨B', T', a, b, r⟩ := c.hs.run i n h c.hh
  rw [c.hB, Option.some.injEq] at a; rw [c.hT, Option.some.injEq] at b; subst a b; exact r

theorem At.name (c : At X M m Γ i n h B T y) : NameOk X M m Γ h.rid B T := by
  obtain ⟨T', b, r⟩ := c.hs.name _ _ c.hB
  rw [c.hT, Option.some.injEq] at b; subst b; exact r

theorem At.req (c : At X M m Γ i n h B T y) : B.req = h.L.req := c.run.record.2.1
theorem At.good (c : At X M m Γ i n h B T y) : h.P.Good (M h.P) X := by
  have := c.hs.good c.hX c.hB; rwa [c.req] at this
theorem At.sent (c : At X M m Γ i n h B T y) : h.sent = h.v.len := by
  have := c.run.count; rw [if_pos rfl] at this; exact this.1

/-- What entering leaves of the record. -/
theorem rEnter_same : let B' := (rEnter m i h B T y u' w).2
    B'.x = B.x ∧ B'.req = B.req ∧ B'.car = B.car ∧ B'.las = B.las ∧ B'.priv = B.priv ∧ B'.named = B.named ∧ B'.stage = B.stage ∧
      B'.spoiled = B.spoiled ∧ B'.first = B.first := by
  unfold rEnter; split_ifs <;> simp [Record.enter]

theorem rEnter_world (rid : G.Dg) (V : Vault G) : V.world rid (rEnter m i h B T y u' w).2 = V.world rid B := by
  unfold rEnter; split_ifs <;> rfl

theorem isSum_role {P : G.Program} {p : G.Place} (hs : P.IsSum (.prog p)) : ∃ S a ws c b, P.role p = .sum S a ws c b := by
  obtain ⟨p', S, a, ws, c, b, e, hr⟩ := hs
  cases e; exact ⟨S, a, ws, c, b, hr⟩

theorem rFill_prog (μ : G.Msg) (p : G.Place) : rFill i h μ pt (.prog p) = μ (.prog p) := by
  unfold rFill; split_ifs <;> rfl

theorem rFill_of_not_part (μ : G.Msg) {x : G.Spot} (hx : ∀ l k, x ≠ .part l k) : rFill i h μ pt x = μ x := by
  unfold rFill; split_ifs
  · cases x with
    | part l k => exact absurd rfl (hx l k)
    | _ => rfl
  · rfl

theorem At.len_le_depth (c : At X M m Γ i n h B T y) {p : G.Place} (hr : h.P.round p = h.v.len + 1) (nl : ¬ h.P.Loose p) :
    h.v.len ≤ h.P.depth := by
  have := c.good.shape.round_depth nl; omega

theorem deals_of_count {k : ℕ} (hk : k < rCount i h) : rDeals i h ∧ k < parts (h.P.layers i) := by
  unfold rCount at hk; split_ifs at hk with d
  · exact ⟨d, hk⟩
  · omega

theorem when_part_of_deals (d : rDeals i h) {k : Fin (parts G.deep)} (hk : k.val < parts (h.P.layers i)) :
    h.P.when (.part i k) = h.v.len + 1 := by
  simp only [Program.when, d.2, hk, and_self, if_true]; exact d.1.symm

theorem sender_no_owner {P : G.Program} {x : G.Spot} {j : G.H} (hi : j ∈ P.senders x) : P.owner x = none :=
  owner_of_sender hi

theorem not_given_of_sender {P : G.Program} {x : G.Spot} {j : G.H} (hi : j ∈ P.senders x) : ¬ P.Given x := by
  rintro ⟨p, rfl, ⟨l, a, r⟩ | ⟨l, a, r, -⟩⟩ <;> simp [Program.senders, r] at hi

theorem not_part_of_sender {P : G.Program} {x : G.Spot} {j : G.H} (hi : j ∈ P.senders x) (l k) : x ≠ .part l k := by
  rintro rfl; simp [Program.senders] at hi

theorem rEnter_given (j : G.H) (r : ℕ) : (rEnter m i h B T y u' w).2.given j r =
    if j = i ∧ r = h.v.len + 1 ∧ h.v.len ≤ h.P.depth then some (h.P.replies h.v.seen) else B.given j r := by
  unfold rEnter
  by_cases a : h.v.len ≤ h.P.depth
  · simp only [a, if_true, and_true, Record.enter, put]
    by_cases e : j = i
    · subst e; by_cases e' : r = h.v.len + 1
      · subst e'; simp
      · simp [e']
    · simp [e]
  · simp [a]

/-- Terms change at the sum places of this round that `i` serves, and only there. -/
theorem rEnter_terms_ne (c : At X M m Γ i n h B T y) (p : G.Place) (l : G.H)
    (ne : ¬ (l = i ∧ h.P.IsSum (.prog p) ∧ h.P.round p = h.v.len + 1 ∧ i ∈ h.P.senders (.prog p))) :
    (rEnter m i h B T y u' w).2.terms p l = B.terms p l := by
  have e : B.req.prog = h.P := by rw [c.req]
  unfold rEnter
  split_ifs with a
  · simp only [Record.enter, e]
    cases hr : h.P.role p with
    | sum S t ws ct b =>
      simp only
      split_ifs with d
      · refine update_of_ne (fun el => ne ⟨el, ⟨p, S, t, ws, ct, b, rfl, hr⟩, d.1, ?_⟩) _ _
        simp only [Program.senders, hr]; exact d.2
      · rfl
    | _ => rfl
  · rfl

/-- The term that `i` shows at a sum place. -/
def rShown (m : Mid G) (i : G.H) (h : Past G) (B : G.Record) (T : G.Track) (y : G.Entry) (u' : G.Msg) (w : G.Replies)
    (p : G.Place) : (G.kind (G.sort p)).V :=
  if ∀ l ∈ (h.P.senders (.prog p) \ G.corrupt).erase i, (B.terms p l).isSome then
    h.P.privately i (h.P.own i (m.2.1.world h.rid B).toHand h.L.priv) (h.P.replies h.v.seen) y p +
      h.P.summed (m.2.1.world h.rid B).toHand (B.run (m.2.1.F.streams B.req.prog h.rid) h.L.priv) p + rOffset m i h T u' p +
      ∑ l ∈ (h.P.senders (.prog p) \ G.corrupt).erase i, ((B.terms p l).map fun a => a.1 - a.2).getD 0
  else w p

theorem rEnter_terms (c : At X M m Γ i n h B T y) {p : G.Place} (hs : h.P.IsSum (.prog p)) (hr : h.P.round p = h.v.len + 1)
    (hi : i ∈ h.P.senders (.prog p)) :
    (rEnter m i h B T y u' w).2.terms p i = some (h.P.privately i (h.P.own i (m.2.1.world h.rid B).toHand h.L.priv)
      (h.P.replies h.v.seen) y p, rShown m i h B T y u' w p) ∧
    newMsg m i h B T y u' w pt (.prog p) = h.P.cut (.prog p) (rShown m i h B T y u' w p) := by
  have e : B.req.prog = h.P := by rw [c.req]
  obtain ⟨S, t, ws, ct, b, role⟩ := isSum_role hs
  have hS : i ∈ S := by simpa only [Program.senders, role] using hi
  have hw : h.P.when (.prog p) = h.v.len + 1 := by simp only [Program.when, role, hr]
  have le := c.len_le_depth hr fun ⟨_, _, _, r⟩ => by rw [role] at r; cases r
  have sh : B.shownTerms (m.2.1.F.streams h.P h.rid) h.L.priv i (h.v.len + 1)
      (h.P.privately i (h.P.own i (B.hand (m.2.1.F.streams h.P h.rid)) h.L.priv) (h.P.replies h.v.seen) y) (rOffset m i h T u') w p =
      rShown m i h B T y u' w p := by
    simp only [Record.shownTerms, e, hr, hi, and_self, if_true, rShown, Vault.world]
  constructor
  · simp only [rEnter, le, if_true, Record.enter, e, role, hr, hS, and_self, update_self, sh, Vault.world]
  · unfold newMsg
    rw [rFill_prog]
    simp only [rMsg, hw, hi, or_true, and_self, if_true, hs, true_or, rEnter, le, Record.enter, e, role, hr, hS, sh, Program.cut]

/-- At a sum place that completes, the wire and the offset are those of the view. -/
theorem rOffset_ends (c : At X M m Γ i n h B T y) {p : G.Place} (hs : h.P.IsSum (.prog p)) (he : rEnds m i h (.prog p)) :
    (∀ l ∈ (h.P.senders (.prog p) \ G.corrupt).erase i, (B.terms p l).isSome) ∧
    h.P.summed (m.2.1.world h.rid B).toHand (B.run (m.2.1.F.streams B.req.prog h.rid) h.L.priv) p + rOffset m i h T u' p =
      h.P.term none (m.2.1.world h.rid B) h.v.seen (.prog p) + rKappa m h T (.prog p) := rOffset_ends' c hs he

theorem rEnter_own (c : At X M m Γ i n h B T y) (p : G.Place) : (rEnter m i h B T y u' w).2.own p =
    if h.P.round p = h.v.len + 1 ∧ h.P.owner (.prog p) = some i ∧ h.P.Given (.prog p) then
      some (newMsg m i h B T y u' w pt (.prog p)) else B.own p := by
  have e : B.req.prog = h.P := by rw [c.req]
  by_cases hr : h.P.round p = h.v.len + 1
  · unfold newMsg
    rw [rFill_prog]
    cases role : h.P.role p with
    | input j a =>
      have le := c.len_le_depth hr fun ⟨_, _, _, r⟩ => by rw [role] at r; cases r
      have hg : h.P.Given (.prog p) ↔ j ∈ G.plus.1 := by
        constructor
        · rintro ⟨p', e', ⟨j', a', r'⟩ | ⟨j', a', r', hj⟩⟩ <;> cases e' <;> rw [role] at r' <;> cases r'
          exact hj
        · exact fun hj => ⟨p, rfl, .inr ⟨j, a, role, hj⟩⟩
      by_cases d : j = i ∧ i ∈ G.plus.1
      · obtain ⟨rfl, d⟩ := d
        simp [rMsg, rEnter, le, Record.enter, e, role, hr, hg, d, Program.when, Program.owner]
      · have : ¬ (some j = some i ∧ j ∈ G.plus.1) := fun a => by cases a.1; exact d ⟨rfl, a.2⟩
        simp only [rEnter, le, if_true, Record.enter, e, role, hr, d, if_false, Program.owner, hg, true_and, this, Option.none_or]
    | note j a =>
      have le := c.len_le_depth hr fun ⟨_, _, _, r⟩ => by rw [role] at r; cases r
      have hg : h.P.Given (.prog p) := ⟨p, rfl, .inl ⟨j, a, role⟩⟩
      by_cases d : j = i
      · subst d
        simp [rMsg, rEnter, le, Record.enter, e, role, hr, hg, Program.when, Program.owner]
      · simp [rEnter, le, Record.enter, e, role, hr, d, Program.owner]
    | _ =>
      rw [if_neg (by simp only [Program.owner, role]; simp)]
      unfold rEnter
      split_ifs
      · simp only [Record.enter, e, role, hr, if_true, Option.none_or]
      · rfl
  · unfold rEnter
    split_ifs with a b b
    · exact absurd b.1 hr
    · simp [Record.enter, e, hr]
    · exact absurd b.1 hr
    · rfl

/-- A new value of the record is the true reply on the view. -/
theorem newTau_true (c : At X M m Γ i n h B T y) {x : G.Spot} (hr : h.P.Recorded x)
    (hx : rEnds m i h x ∨ (h.P.when x = h.v.len + 1 ∧ h.P.owner x = some i)) (np : ∀ j k, x ≠ .part j k) :
    newTau m i h B T u' x = actual h.P (m.2.1.world h.rid B) (B.privs h.L.priv) h.v.seen 0 x := newTau_true' c hr hx np

theorem newMsg_zero (c : At X M m Γ i n h B T y) {x : G.Spot}
    (hx : ¬ (h.P.when x = h.v.len + 1 ∧ (h.P.owner x = some i ∨ i ∈ h.P.senders x))) : newMsg m i h B T y u' w pt x = 0 := by
  have z0 : rMsg m i h T (rLas m) (rKappa m h T) (newTau m i h B T u') u' (rEnter m i h B T y u' w).1 x = 0 := by
    unfold rMsg; rw [if_neg hx]
  unfold newMsg rFill
  split_ifs with d
  · cases x with
    | part l k =>
      simp only [Msg.fill]
      split_ifs with a
      · obtain ⟨rfl, a⟩ := a
        exact absurd ⟨when_part_of_deals d a, .inl rfl⟩ hx
      · exact z0
    | _ => exact z0
  · exact z0

theorem newMsg_ends (c : At X M m Γ i n h B T y) {x : G.Spot} (he : rEnds m i h x) (hi : i ∈ h.P.senders x) (ns : ¬ h.P.IsSum x)
    (nb : ¬ x.IsBundle) :
    newMsg m i h B T y u' w pt x = h.P.term none (m.2.1.world h.rid B) h.v.seen x + rKappa m h T x -
      ∑ l ∈ (h.P.senders x \ G.corrupt).erase i, msg m.1 (h.v.len + 1) h.v.now l x := newMsg_ends' c he hi ns nb

/-- The message at a bundle reads the true replies of its places. -/
theorem newMsg_bundle (c : At X M m Γ i n h B T y) {b : G.Bundle} (hx : h.P.when (.bundle b) = h.v.len + 1) :
    newMsg m i h B T y u' w pt (.bundle b) = h.P.packed T (m.1.table h.P) (rLas m) h.v (m.1.sent (h.v.len + 1) h.v.now)
      (fun p => h.P.term none (m.2.1.world h.rid B) h.v.seen (.prog p)) i u' (.bundle b) := newMsg_bundle' c hx

theorem newMsg_open (_c : At X M m Γ i n h B T y) {x : G.Spot} (hx : h.P.when x = h.v.len + 1) (hi : i ∈ h.P.senders x)
    (he : ¬ rEnds m i h x) (ns : ¬ h.P.IsSum x) (nb : ¬ x.IsBundle) : newMsg m i h B T y u' w pt x = u' x := by
  unfold newMsg
  rw [rFill_of_not_part _ (not_part_of_sender hi)]
  unfold rMsg
  rw [if_pos ⟨hx, .inr hi⟩, if_neg (not_or.2 ⟨ns, not_given_of_sender hi⟩), if_neg (by simp [sender_no_owner hi]), if_neg nb,
    if_neg he]

theorem newMsg_list (c : At X M m Γ i n h B T y) (t : Treed m i h B z pt) {x : G.Spot} (hx : h.P.when x = h.v.len + 1)
    (ho : h.P.owner x = some i) : newMsg m i h B T y u' w pt x = h.P.listed (m.2.1.world h.rid B) h.L.priv h.v.seen
      (termsAt h.P (rEnter m i h B T y u' w).2 i (h.v.len + 1)) z x := newMsg_list' c t hx ho

theorem newMsg_coined (c : At X M m Γ i n h B T y) (t : Treed m i h B z pt) :
    Coined m.2.2.tab h.P i (h.v.len + 1) h.v.now (newMsg m i h B T y u' w pt) z := newMsg_coined' c t

/-- The run has not sent under this label. -/
theorem At.unsent (c : At X M m Γ i n h B T y) (g : G.Dg) (e : g = h.v.now) : m.1.sent (h.v.len + 1) g i = none := by
  subst e
  by_contra hs
  obtain ⟨n', h', hh', -, -, le, -, e⟩ := (c.hs.sent _ _ _).1 (Option.isSome_iff_ne_none.2 hs)
  obtain ⟨B', T', -, -, r'⟩ := c.hs.run i n' h' hh'
  have up : h.v.upto h.v.len = h.v := by simp [View.upto, View.len]
  have lt : h.v.len ≤ h'.v.len := by
    have := r'.count; split_ifs at this <;> omega
  have k := c.hs.same_label c.hX c.hh hh' le_rfl lt (by rw [up]; simpa [Past.label] using e)
  have := (c.hs.same_run c.hX c.hh hh' (by have := congrArg View.rid k.2.2.2; exact this)).2
  subst this
  have := c.sent; omega

/-- The run joins the senders under its label. -/
theorem At.earlier_new (c : At X M m Γ i n h B T y) {Tp : Tape G} :
    #(h.P.earlier ((newMid m i n h B T hit y u' w z pt Tp).1.sent (h.v.len + 1) h.v.now)) =
      #(h.P.earlier (m.1.sent (h.v.len + 1) h.v.now)) + 1 := by
  rw [← card_insert_of_notMem (a := i) fun a => by simpa [c.unsent _ rfl] using (Pack.mem_earlier.1 a).2]
  congr 1
  ext l
  rw [mem_insert, Pack.mem_earlier, Pack.mem_earlier, new_sent]
  by_cases e : l = i
  · subst e; simp [c.hp, c.run.honest.1]
  · simp [e]

/-- A wanted place has no entry in the log. -/
theorem At.unlogged (c : At X M m Γ i n h B T y) {x : G.Spot} (hx : x ∈ rWant m i h T ∨
    ∃ k, x = .part i k ∧ k.val < rCount i h) : m.2.1.log h.rid x = none := by
  have e : B.req.prog = h.P := by rw [c.req]
  by_contra hl
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (c.name.logged x l hl).2
  have at' : rEnds m i h x ∨ (h.P.when x = h.v.len + 1 ∧ h.P.owner x = some i) := by
    rcases hx with hx | ⟨k, rfl, hk⟩
    · exact (mem_filter.1 hx).2.2.1
    · exact .inr ⟨when_part_of_deals (deals_of_count hk).1 (deals_of_count hk).2, rfl⟩
  rcases (c.name.recorded x b hb).2 with cl | ⟨p, rfl, -, fm, -⟩
  · exact c.shut at' cl
  · rcases hx with hx | ⟨k, a, -⟩
    · have wt := (mem_filter.1 hx).2.2.2.2
      rw [e] at fm
      split_ifs at wt
      · obtain ⟨S, φ, o, role⟩ := wt
        simp [Program.Formed, role] at fm
      · rw [hb] at wt; cases wt
    · cases a

end SeedEngine.Proof.Game
