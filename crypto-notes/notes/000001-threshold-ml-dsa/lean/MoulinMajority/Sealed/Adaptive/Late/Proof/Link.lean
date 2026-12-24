import MoulinMajority.Sealed.Adaptive.Late.Proof.SimBase
import MoulinMajority.Adaptive.Proof.LinkAll
/-! # The game with a buffer and shadows passes to the simulator with notes, with late names -/
open Common Common.Hop Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Late
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Adaptive.Link hiding leftMode Void void_stays FirstOn FirstMake FirstBatch FirstHand
open scoped ENNReal
variable {G : Setup} {g : Oracles}

/-- One move keeps the relation. -/
theorem link_move (answers : Link.Answers) (releases : Link.Releases) (stays : Link.Stays) (shadows : Link.Shadows) (make : Link.FirstMake) (batch : Link.FirstBatch)
    (hand : Link.FirstHand) (hG : G.Ok) : ∀ (x : Move G) (z : World G × Held G) (z' : World G × Held G × Notes G × List KeyState) F F',
      Link.Linked g z z' → ¬ Link.Void z → (∀ r z, Link.Void z → F (r, z) = 0) → (∀ r z z', Link.Linked g z z' → F (r, z) ≤ F' (r, z')) →
      avg (step Task.plan (Link.leftMode g) x z) F ≤ avg (step Task.plan (freeMode g 0) x z') F' := by
  rintro x ⟨w, h⟩ ⟨w', h', n, l⟩ F F' ⟨ds, q, e0, T⟩ live dead rel
  obtain ⟨p, γ, W, J, N, e, B⟩ := id T
  dsimp only at T W J N B e e0
  subst e0
  obtain ⟨k1, k2, -⟩ := (kept_holds G g hG).2 w h.s ds W
  have enter {w₁ : World G} {ds' p q' γ n l a κ I} (f : Response G → x.Reply) (R : Ready w₁ g h.s (ds ++ ds') a κ I)
      (J : Joined g w₁ h.s (ds ++ ds') p γ l) (N : Noted w₁ h.s (ds ++ ds') p q' γ n) (e : h'.s = h.s.less γ l)
      (B' : Buffered g w₁ (ds ++ ds') q' h h') (fresh : ¬ w.Entered a.transcript a.party) :
      avg (((heldOn G g midWide).enter (w₁.entryAt I a κ) h).map fun r => (f r.1, w₁, r.2)) F ≤
      avg (((freeOn G g).enter (World.entryAt { w₁ with committed := q' } I a κ) (h', n, l)).map
        fun r => (f r.1, { w₁ with committed := q' }, r.2)) F' := by
    rw [Up.mean_map, Up.mean_map]
    refine (Up.mean_pure ..).trans_le (le_of_le_of_eq ?_ (Up.mean_pure ..).symm)
    refine rel _ _ _ ⟨_, q', rfl, p, γ, R.well, J, N, e, B'.add (waits_entry hG R.well N.rids R.run) fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    rcases forall₂_get B.waits i with ⟨c, -⟩ | ⟨_, y', c, -, wt⟩ <;> cases hi.symm.trans c
    exact waits_new hG R.well wt R.run fresh
  refine (congrArg (avg · F) ((parts G).1 _ (Link.leftMode g) x w h left_plain)).trans_le (le_of_le_of_eq ?_
    (congrArg (avg · F') ((parts G).1 _ (freeMode g 0) x { w with committed := q } (h', n, l) free_plain)).symm)
  rw [show (fun t j => (freeOn G g).takes t j (h', n, l)) = h.s.takes from (congrArg State.takes e).trans less_takes, (parts G).2 w _ x q]
  refine (Up.mean_bind ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun y hy => ?_) ((Up.mean_bind ..).trans (Up.mean_map ..)).symm)
  have fr := (fronts_holds G w h.s.takes x hG W.sane).2 y hy
  cases y with
  | said r w₁ =>
    exact (Up.mean_pure' ..).trans_le ((rel _ _ _ ⟨ds, q, rfl, p, γ, k1 w₁ fr.1 fr.2.1, J.goes fr.2.1, N.goes fr.2.1, e, B.goes fr.2.1⟩).trans_eq
      (Up.mean_pure' ..).symm)
  | late y f =>
    refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (Up.mean_map ..).symm)
    exact (carries_answer hG T answers releases stays shadows y _ _ fun r h h' n l T => rel _ _ _ ⟨ds, q, rfl, T⟩).trans_eq (Up.mean_map ..).symm
  | pass w₁ a κ f =>
    obtain ⟨I, ps⟩ := fr
    have R := k2 w₁ a κ I ps
    have look : (q.lookup I).isSome = (w.committed.lookup I).isSome := lookup_isSome_fst I N.rids
    simp only [MoveOutcome.put, MoveOutcome.rest, ps.run.2.2, Option.elim, look, ps.grows.passed]
    refine (Up.mean_bind ..).trans_le (le_of_le_of_eq ?_ (Up.mean_bind ..).symm)
    split_ifs at R ⊢ with c
    · refine (Up.mean_pure' ..).trans_le (le_of_le_of_eq ?_ (Up.mean_pure' ..).symm)
      exact enter (ds' := []) f (by rwa [List.append_nil]) (by rw [List.append_nil]; exact J.goes ps.grows)
        (by rw [List.append_nil]; exact N.goes ps.grows) e (by rw [List.append_nil]; exact B.goes ps.grows) ps.fresh.1
    · refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (Up.mean_map ..).symm)
      by_cases sd : w₁.Sound Task.plan a.transcript
      · have first : Link.FirstOn g fun t => t = a.transcript.task := fun w₀ w s ds p q γ n l a' κ I W J h1 h2 h3 h4 h5 => by
          rcases ht : a'.transcript.task with _ | _ | _
          exacts [make G g hG w₀ w s ds p q γ n l a' κ I W J h1 h2 h3 h4 (by rw [ht]),
            batch G g hG w₀ w s ds p q γ n l a' κ I W J h1 h2 h3 h4 (by rw [ht]),
            hand G g hG w₀ w s ds p q γ n l a' κ I W J h1 h2 h3 h4 (by rw [ht])]
        have none := Option.not_isSome_iff_eq_none.1 c
        obtain ⟨-, -, ix, -⟩ := Up.first_facts firsts_holds hG W ps none
        refine (Up.mean_congr _ fun r hr => ?_).trans_le (((left_first sd ix h _).trans_le (first w w₁ h.s ds p q γ n l a κ I W J (fun s => live (.inr s)) ps
          none sd rfl (by simpa [ps.grows.passed] using congrArg List.length N.rids) (R sd)
          (fun v => avg (((heldOn G g midWide).enter ((w₁.with I v).entryAt I a κ) h).map fun r => (f r.1, w₁.with I v, r.2)) F) _
          fun v v' y ω l' hk dr => ?_)).trans_eq (free_first (w := { w₁ with committed := q }) sd _).symm)
        · obtain ⟨v, z⟩ := r
          obtain rfl : z = h := (left_first_state w₁ a κ _ _ hr).trans (if_pos sd)
          rfl
        · obtain ⟨p', γ', J', N', e'⟩ := tied_first hG W J N ps.grows ps.run.2.2 hk dr
          obtain ⟨⟨⟨aim, π, u, rfl⟩, -⟩, -⟩ := dr
          exact enter f (R sd aim π u) J' N' (e.trans e'.symm) ((B.goes ps.grows).first (ps.grows.passed ▸ W.owes.length)) ps.fresh.1
      · refine le_of_eq_of_le (le_zero_iff.1 (Up.mean_le _ fun r hr => ?_)) zero_le
        obtain ⟨v, z⟩ := r
        obtain rfl : z = _ := (left_first_state w₁ a κ _ _ hr).trans (if_neg sd)
        exact (Up.mean_map ..).trans_le ((Up.mean_pure ..).trans_le (dead _ _ (.inl rfl)).le)
theorem linked_late (hG : G.Ok) (x : Move G) {z : World G × Held G} {z' : World G × Held G × Notes G × List KeyState} (h : Link.Linked g z z') :
    Link.Linked g (z.1.late Task.plan x, z.2) (z'.1.late Task.plan x, z'.2) := by
  obtain ⟨ds, q, e0, p, γ, W, J, N, e, B⟩ := h
  have go := late_goes (x := x) W.sane.toTidy fun _ _ => true
  exact ⟨ds, q, (congrArg (World.late Task.plan · x) e0).trans (late_put_committed q), p, γ, late_well hG W, J.goes go, N.goes go, e, B.goes go⟩
theorem linksLate : LinksLate := by
  intro G g A hG
  refine val_le_live (h := stepLate Task.plan (Link.leftMode g)) (h' := stepLate Task.plan (freeMode g 0)) (fin := fun o z => heldPay g o z.2)
    (fin' := fun o z => freePay g o z.2) (Link.Linked g) Link.Void (fun _ _ d => if_pos d)
    (fun x z d => Link.void_stays x (z.1.late Task.plan x, z.2) d) ?_
    (fun x z z' F F' h => link_move (Link.answers Link.aheads) (Link.releases Link.aheads) Link.stays (Link.shadows Link.aheads)
      Link.firstMake Link.firstBatch Link.firstHand hG x _ _ F F' (linked_late hG x h))
    A (.empty, Held.init) (.empty, Held.init, ⟨[], []⟩, [])
    ⟨[], [], rfl, [], 0, (kept_holds G g hG).1, ⟨rfl, nofun, nofun, rfl, nofun⟩, ⟨rfl, rfl, nofun⟩, rfl,
      .nil, rfl, .nil, nofun, ⟨rfl, nofun⟩, rfl⟩
  · rintro o ⟨w, h⟩ ⟨w', h', n, l⟩ ⟨ds, q, -, p, γ, W, J, -, e, B⟩
    refine le_trans (b := lined g o (h.s, false)) ?_ (le_of_le_of_eq (wins G g (w, h.s, false) (_, _, l) o hG ⟨ds, p, γ, rfl, W, J, rfl, e⟩) ?_)
    · show lined g o (h.s, h.lost) ≤ _
      cases h.lost
      exacts [le_rfl, (if_pos (.inl rfl)).trans_le zero_le]
    · exact (if_neg (B.lost ▸ Bool.false_ne_true)).symm
end MoulinMajority.Adaptive.Late
