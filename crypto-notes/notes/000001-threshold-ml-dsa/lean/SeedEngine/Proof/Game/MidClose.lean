import SeedEngine.Proof.Game.MidPlain
import SeedEngine.Proof.Game.MidCloseLaw
/-! An outsider sends nothing, and a party sends Verdict. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Close
variable {o : G.Sent} {told : G.Dg → G.H → Option (G.H → G.Ver)} {g : G.H → ℕ → Option G.Replies}
  {en : G.H → ℕ → Option (G.Read → G.Entry)} {u : G.Table}

theorem real_closed (hs : Inv X M m Γ (some (i, n))) (u : G.Table) :
    realOf (closed m i n h o told B g en) (Γ.set i n (h.after o)) u =
      ({ (realOf m Γ u).1 with runs := put (realOf m Γ u).1.runs i n (.live (h.after o).L) }, m.2.2) := by
  have : realRun (closed m i n h o told B g en) (Γ.set i n (h.after o)) = put (realRun m Γ) i n (.live (h.after o).L) := by
    funext j k
    by_cases e : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := e
      simp only [realRun, closed, put_same, set_self]
    · simp only [realRun, closed, put_other _ _ e, set_ne _ _ e]
  simp only [realOf, this]
  rfl

theorem matches_closed (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hB : m.2.1.F.records h.rid = some B) (ho : Closing m i h o told) :
    Matches X (closed m i n h o told B g en) (Γ.set i n (h.after o)) u ↔ Matches X m Γ u ∧
      (i ∈ h.P.preparers → o = .verdict (said X m i h u)) := by
  obtain ⟨B', T, hB', hT, hr, c1, -⟩ := pending_of hs hh
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
  have sh : h.P.Shape X := by have := (hs.good hX hB).shape; rwa [hr.record.2.1] at this
  have hl := hr.leads.len_le
  have old (j k h₀) (a : Γ.hist j k = some h₀) (sl : h₀.sent = h₀.P.last + 1) : told h₀.v.now j = m.1.told h₀.v.now j := by
    rcases ho with ⟨-, -, rfl⟩ | ⟨y, -, -, rfl⟩
    · rfl
    · split_ifs
      · by_cases c : h₀.v.now = h.v.now
        · rw [c, update_self, update_of_ne (not_self hX hs hh a (congrArg View.rid (same_view hX hs hh a c).1) sl)]
        · rw [update_of_ne c]
      · rfl
  have recs {rid} (Q : G.Record → Prop) (hQ : ∀ B₀ g₀, Q { B₀ with given := g₀ } ↔ Q B₀) :
      (∀ B₁, (closed m i n h o told B' g en).2.1.F.records rid = some B₁ → Q B₁) ↔ ∀ B₀, m.2.1.F.records rid = some B₀ → Q B₀ :=
    ⟨fun k B₀ e => by
      obtain ⟨g₀, d, -⟩ := rec_after (i := i) (n := n) (o := o) (told := told) (g := g) (en := en) hB e
      exact (hQ _ _).1 (k _ d), fun k B₁ e => by
      obtain ⟨B₀, g₀, d, rfl, -⟩ := rec_before hB e
      exact (hQ _ _).2 (k _ d)⟩
  constructor
  · intro k
    have self := k i n _ (set_self _ _ _ _)
    refine ⟨fun j n' h' a => ?_, fun hp => ?_⟩
    · by_cases e : j = i ∧ n' = n
      · obtain ⟨rfl, rfl⟩ := e
        obtain rfl : h = h' := Option.some.inj (hh.symm.trans a)
        refine ⟨by cases o <;> exact self.1, fun hp => ?_, fun _ sl => by omega⟩
        rcases ho with ⟨-, hp', -⟩ | ⟨y, rfl, -, -⟩
        · exact absurd hp hp'
        · intro B₀ e y' e' a1 a2
          exact (recs _ fun _ _ => Iff.rfl).1 (self.2.1 hp) B₀ e y' e' a1 (a2.trans (Nat.le_succ _))
      · obtain ⟨a1, a2, a3⟩ := k j n' h' ((set_ne _ _ e).trans a)
        exact ⟨a1, fun hp => (recs _ fun _ _ => Iff.rfl).1 (a2 hp), fun hp sl => (old _ _ _ a sl).symm.trans (a3 hp sl)⟩
    · rcases ho with ⟨-, hp', -⟩ | ⟨y, rfl, hl', e⟩
      · exact absurd hp hp'
      · have := self.2.2 hp (by show h.sent + 1 = h.P.last + 1; omega)
        change told h.v.now i = _ at this
        rw [e, if_pos hp, update_self, update_self] at this
        exact congrArg _ (Option.some.inj this)
  · rintro ⟨k, ky⟩ j n' h' a
    rcases hist_bwd a with ⟨rfl, rfl, rfl⟩ | ⟨-, b⟩
    · obtain ⟨a1, a2, -⟩ := k _ _ _ hh
      rcases ho with ⟨rfl, hp', -⟩ | ⟨y, rfl, hl', e⟩
      · exact ⟨a1, fun hp => absurd hp hp', fun hp => absurd hp hp'⟩
      · refine ⟨a1, fun hp => (recs _ fun _ _ => Iff.rfl).2 fun B₀ e y' e' b1 _ =>
          a2 hp B₀ e y' e' b1 ((when_le_last sh y').trans (by omega)), fun hp _ => ?_⟩
        obtain rfl : y = said X m j h u := Sent.verdict.inj (ky hp)
        show told h.v.now j = _
        rw [e, if_pos (by exact hp), update_self, update_self]
        rfl
    · obtain ⟨a1, a2, a3⟩ := k j n' h' b
      exact ⟨a1, fun hp => (recs _ fun _ _ => Iff.rfl).2 (a2 hp), fun hp sl => (old _ _ _ b sl).trans (a3 hp sl)⟩

/-- An outsider sends at no place. -/
theorem message_zero {L : G.Live} (sh : L.req.prog.Shape X) (hp : i ∉ L.req.prog.preparers) (t : G.Table) (y : G.Entry)
    (z : ℕ → G.K.Λ) : L.message t i y z = 0 := by
  funext x
  have own : L.req.prog.when x ≠ 0 → L.req.prog.owner x ≠ some i := fun h0 e => by
    cases x with
    | prog p =>
      have := (sh.places p).1
      simp only [Program.owner, Program.Fitted] at e this
      split at e <;> simp_all
    | _ => exact hp (sh.dealers i (dealer_of_when h0 e fun _ => nofun)).1
  have snd : i ∉ L.req.prog.senders x := fun e => hp (senders_preparers sh x e)
  rw [Live.message, if_neg fun k => own (by omega) k.2, if_neg fun k => snd k.2]
  rfl

end Close
open Close

theorem inv_close (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hT : m.1.tracks h.rid = some T) (hc : ¬ (h.v.len < h.P.last ∧ i ∈ h.P.preparers)) :
    ∀ r ∈ (sendRight X M m i n h T).support, ¬ r.2.2.2.bad → Inv X M r.2 (Γ.set i n (h.after r.1)) none :=
  fun r hr _ => inv_close' hX hs hh hT hc r hr

theorem links_close (ok : G.Ok) (hX : X.Ok M) (hs : Backed X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hT : m.1.tracks h.rid = some T) (hc : ¬ (h.v.len < h.P.last ∧ i ∈ h.P.preparers)) {y : G.Entry}
    (hy : h.entry (h.sent + 1) = some y) : Linked X M m Γ (sendLeft X m Γ i n h y) (sendRight X M m i n h T) 0 := by
  obtain ⟨B, T', hB, hT', hr, -⟩ := pending_of hs.1 hh
  have sh : h.P.Shape X := by have := (hs.1.good hX hB).shape; rwa [hr.record.2.1] at this
  rcases hr.leads.len_le.lt_or_eq with lt | hl
  · have hp : i ∉ h.P.preparers := fun k => hc ⟨lt, k⟩
    have cl : Closing m i h (.round 0) m.1.told := .inl ⟨rfl, hp, rfl⟩
    rw [right_round hs.1 hh hB hT lt hp]
    refine Linked.pure hs.2 (inv_after hX hs.1 hh hB cl (fun _ _ => rfl) (fun _ => rfl) fun k => absurd k hp)
      (fun u => (matches_closed hX hs.1 hh hB cl).trans (and_iff_left fun k => absurd k hp)) fun u _ => ?_
    rw [real_closed hs.1, sendLeft, Live.send, if_pos lt, if_neg fun k => hp (sh.dealers i k.2).1, pure_bind, map_pure,
      message_zero sh hp, onTape_pure]
    rfl
  · obtain ⟨g, en, g1, g0, g2, e⟩ := right_verdict hX hs.1 hh hB hT hl
    have cl (z) : Closing m i h (.verdict z) (toldAfter m i h z) := .inr ⟨z, rfl, hl, rfl⟩
    have iv (z) := inv_after (en := en) hX hs.1 hh hB (cl z) g1 g0 g2
    have left (u) : sendLeft X m Γ i n h y u = .pure (.verdict fun w => if i ∈ h.P.preparers ∧ w ∈ h.P.targets ∧ w ≠ i then
        h.L.toward X (tbl m u h.P) w i else 0,
        { (realOf m Γ u).1 with runs := put (realOf m Γ u).1.runs i n (.live h.L) }, m.2.2) := by
      rw [sendLeft, Live.send, if_neg (not_lt.2 hl.ge), map_pure, onTape_pure]
    rw [e]
    by_cases hp : i ∈ h.P.preparers
    · refine Linked.congr_left hs.2 (Linked.shows hs.2 (said X m i h) (verdict_law ok hX hs hh hT hl hp)
        (l := fun z u => .pure (.verdict z, realOf (closed m i n h (.verdict z) (toldAfter m i h z) B g en)
          (Γ.set i n (h.after (.verdict z))) u)) fun z ⟨u, u1, u2⟩ => ?_) fun u _ => ?_
      · have iff (u) : Matches X (closed m i n h (.verdict z) (toldAfter m i h z) B g en) (Γ.set i n (h.after (.verdict z))) u ↔
            Matches X m Γ u ∧ said X m i h u = z := (matches_closed hX hs.1 hh hB (cl z)).trans
          (and_congr_right fun _ => ⟨fun k => (Sent.verdict.inj (k hp)).symm, fun k _ => by rw [k]⟩)
        exact ⟨_, _, iff, Linked.pure ⟨u, (iff u).2 ⟨u1, u2⟩⟩ (iv z) (fun _ => Iff.rfl) fun _ _ => rfl⟩
      · rw [left, real_closed hs.1]
        simp only [hp, true_and]
        rfl
    · have : sendsVerdict X (M h.P) m.1 i (copy h.L) T (pointsF m.2.1.F) = .pure 0 := by
        rw [sendsVerdict, ← PMF.map_const]
        refine congrArg (PMF.map · _) ?_
        funext u w c
        exact if_neg fun k => hp k.1
      rw [this, PMF.pure_map]
      refine Linked.pure hs.2 (iv 0) (fun u => (matches_closed hX hs.1 hh hB (cl 0)).trans (and_iff_left fun k => absurd k hp))
        fun u _ => ?_
      rw [left, real_closed hs.1]
      simp only [hp, false_and, if_false]
      rfl

end SeedEngine.Proof.Game
