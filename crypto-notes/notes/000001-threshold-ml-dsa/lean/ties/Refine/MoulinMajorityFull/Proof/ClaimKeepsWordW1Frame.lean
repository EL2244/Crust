import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordBridge
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordKey
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

abbrev wordIn (q : SignerQ B W) (box : Box) : SignerQ B W :=
  { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }

theorem call_word (pq : QParts B W) (X : Tables) {x : Public} (hx : x.IsWord) (box : Box) {q : SignerQ B W}
    (hc : q.calls < 2 ^ 39) : SignerQ.call pq X x box q = Words.word X (wordIn q box) x := by
  unfold SignerQ.call
  rw [if_neg (not_not.2 hc)]
  cases x <;> first | rfl | exact hx.elim

theorem lastCount_word {x : Public} (hx : x.IsWord) (c : ℕ) : x.lastCount c = c := by
  cases x <;> first | rfl | exact hx.elim

variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)

theorem tied_qcalls {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}
    (ht : Tied k N fin out last X pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G} (hq : w.proc h = some q)
    (hp : t.st.procs h = some p) : q.calls = p.calls := ((ht.procs h).2 q p hq hp).1.qcalls

theorem keeps_word_frame (d : Drawn) (h : Party G) (x : Public) (hx : x.IsWord) (f : Fault) (c : ℕ)
    (hpassing : ∀ n (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last) hist u (q : SignerQ B W) p,
      Tied k N fin out last (Tables.of k r d) pq n hist w t → n < M → w.proc h = some q → t.st.procs h = some p →
      t.st.Passes k N h p x ∧ c < 2 ^ 64 → ∀ (z : Shown) s' d' b' asked, ¬ Stop (Tables.of k r d) (.ask h x f c) u hist asked →
      Approvals.Path (GateRun k last (Tables.of k r d)) (St.ask k N t.st h x f c) (t.held, feedBelow t u, []) (z, s') (d', b', asked) →
      Approvals.Path (GateAct k (Tables.of k r d)) (St.ask k N t.st h x f c) t.held (z, s') d' →
      (w.take h x (Words.word (Tables.of k r d) (wordIn q ⟨u, f, w.disk h, c⟩) x)).1 = z ∧
        Tied k N fin out last (Tables.of k r d) pq (n + 1) (hist ++ asked)
          (w.take h x (Words.word (Tables.of k r d) (wordIn q ⟨u, f, w.disk h, c⟩) x)).2
          ((s', d', t.2.2) : Beside k N fin out last)) :
    StepKeeps k N fin out last pq r M d (.ask h x f c) := by
  intro n w t hist u ht hn res hres hst
  have hkeep : ∀ z ∈ hist, z ∈ (Move.ask h x f c).keep hist res.2.2 := fun z hz => List.mem_append_left _ hz
  obtain ⟨s', d', b', hrun, hres2⟩ := fed_path k N fin out last (Tables.of k r d) (.ask h x f c) u t res hres
  obtain ⟨hact, hb⟩ := relay_path k last _ (relayOnly_ask k N t.st h x hx f c) hrun
  have hb' : b' = feedBelow t u := hb
  have hres3 : res.2.1 = (s', d', t.2.2) := by rw [hres2, hb']; rfl
  rw [hres3]
  have quiet : St.ask k N t.st h x f c = pure (.word false, t.st) →
      World.move k N (partyQ pq) (Tables.of k r d) u (.ask h x f c) w = (.word false, w) →
      (World.move k N (partyQ pq) (Tables.of k r d) u (.ask h x f c) w).1 = res.1 ∧
        Tied k N fin out last (Tables.of k r d) pq (n + 1) ((Move.ask h x f c).keep hist res.2.2)
          (World.move k N (partyQ pq) (Tables.of k r d) u (.ask h x f c) w).2 ((s', d', t.2.2) : Beside k N fin out last) := by
    intro e1 e2
    have hact' : Approvals.Path (GateAct k (Tables.of k r d)) (St.ask k N t.st h x f c) t.held (res.1, s') d' := hact
    rw [e1] at hact'
    obtain ⟨e3, e4⟩ := hact'
    obtain ⟨e5, e6⟩ := Prod.mk.inj e3
    rw [e2, e5, e6, e4]
    exact ⟨rfl, ht.succ hkeep (good_keep ht.good _ _ _ hst)⟩
  cases hwq : w.proc h with
  | none =>
    have hsp : t.st.procs h = none := (ht.procs h).1.1 hwq
    exact quiet (by simp [St.ask, hsp]) (by simp only [World.move, hwq])
  | some q =>
    obtain ⟨p, hp⟩ : ∃ p, t.st.procs h = some p := by
      cases hsp : t.st.procs h with
      | none => exact absurd ((ht.procs h).1.2 hsp) (by simp [hwq])
      | some p => exact ⟨p, rfl⟩
    have hcalls : w.calls h = p.calls := ((ht.procs h).2 q p hwq hp).2.1
    have hPass : w.Passes k N h x ↔ t.st.Passes k N h p x := by
      cases x <;> first
        | exact hx.elim
        | simp [World.Passes, St.Passes, World.Admits, St.Admits, World.Caps, St.Caps, hcalls]
    have hns : f.fails = true → ∀ d', x ≠ .start d' ∧ x ≠ .join d' := fun _ d' =>
      ⟨fun e => by subst e; exact hx, fun e => by subst e; exact hx⟩
    by_cases hpass : t.st.Passes k N h p x ∧ c < 2 ^ 64
    · have hcall := call_word pq (Tables.of k r d) hx ⟨u, f, w.disk h, c⟩ (q := q)
        ((tied_qcalls k N fin out last pq ht hwq hp).trans_lt hpass.1.2.2.2.2.1)
      rw [move_ask hwq, if_pos ⟨hPass.2 hpass.1, (lastCount_word hx c).symm ▸ hpass.2, hns⟩]
      erw [hcall]
      exact hpassing n w t hist u q p ht (hn rfl) hwq hp hpass res.1 s' d' b' res.2.2 hst hrun hact
    · refine quiet ?_ ?_
      · simp only [St.ask, hp]; rw [if_neg fun u => hpass ⟨u.1, (lastCount_word hx c) ▸ u.2.1⟩]
      · rw [move_ask hwq, if_neg fun u => hpass ⟨hPass.1 u.1, (lastCount_word hx c) ▸ u.2.1⟩]
end Refine.MoulinMajorityFull
