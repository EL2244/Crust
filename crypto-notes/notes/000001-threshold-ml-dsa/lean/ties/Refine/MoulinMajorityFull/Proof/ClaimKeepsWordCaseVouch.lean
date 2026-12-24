import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordA1Tie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem keeps_vouch (hR : Reach k M) (d : Drawn) (h : Party G) (rb : Bytes) (f : Fault) (c₀ : ℕ) :
    StepKeeps k N fin out last pq r M d (.ask h (.vouch rb) f c₀) := by
  refine keeps_word_frame k N fin out last pq r M d h (.vouch rb) trivial f c₀ ?_
  intro n w t hist u q p ht _ hq hp hpass z s' d' b' asked hst hrun _
  have hh : ∀ y ∈ hist, y ∈ hist ++ asked := fun y hy => List.mem_append_left _ hy
  have hgood : ∀ y ∈ hist ++ asked, ¬ Bad (Tables.of k r d) y := good_keep ht.good _ u asked hst
  have hc : ¬ Collides (Tables.of k r d) hist asked := fun e => hst ⟨rfl, Or.inr (Or.inr e)⟩
  have ho := ownAgree_of ht hq hp (box := ⟨u, f, w.disk h, c₀⟩) rfl
  have hfit := ht.fit h
  rcases (run_vouch N t.st h p hp f rb c₀ t.held (feedBelow t u) _ _ hrun).2.2 hpass with
    ⟨x, e, sn, ⟨mk, a⟩, e1, e2, ask⟩ | ⟨a, e1, sn, e2⟩
  · have ee := own_eq hc a.2 ask
    have hw : Words.word _ (wordIn q ⟨u, f, w.disk h, c₀⟩) (.vouch rb) = _ := q_vouch_true ho a ee mk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    obtain ⟨rfl, o⟩ := a
    have e3 : d' = { t.held with
        approved := (h, x.name, (Tables.of k r d).holding x.write) :: t.held.approved
        vouched := (e.1, x) :: t.held.vouched
        seen := sn } := by
      rw [show d' = _ from e2, ee]
    have hn : x.name.length = 64 := o.2.1.2.1
    have hm : ((Tables.of k r d).holding x.write).length < 2 ^ 100 := by simp [Tables.holding]
    have he : k.host e.1 = h := by
      have := List.find?_some o.1
      simp only [decide_eq_true_eq] at this; exact this.1
    have hA := ht.approvals h q p hq hp
    subst e3
    erw [hw]
    refine ⟨take_shows w h _ _ _ (by rfl) hfit, ?_⟩
    refine tied_adds ht hh hgood hq hp (box := ⟨u, f, w.disk h, c₀⟩) rfl ?_
      (fun h' ne _ _ hA' => approvedTied_beside hA' hh ne rfl) ?_
    · exact approvedTied_add (p := p) (q := wordIn q ⟨u, f, w.disk h, c₀⟩)
        (by refine hA.congr ?_ ?_ ?_ ?_ ?_ ?_ (Nat.le_refl _) <;> rfl) hh hn hm (Or.inr ⟨rfl, rfl⟩)
        (List.mem_append_right _ ask.2.2) (approval_apart hc hA hn hm ask.2.2) rfl rfl rfl rfl
    · refine ledgerTied_adds ht.ledger hq hp rfl hfit (fun L e he hz => step_vouch L e he hz o.2.1) (fun j rep hj => ?_)
        (fun y hy => (List.mem_cons.1 hy).elim (fun e => Or.inr (by simp [e])) Or.inl) rfl rfl
      rcases List.mem_cons.1 hj with e' | hj
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        exact Or.inr ⟨he, List.mem_singleton_self _⟩
      · exact Or.inl hj
  · have hw : Words.word _ (wordIn q ⟨u, f, w.disk h, c₀⟩) (.vouch rb) = _ := q_vouch_false ho a
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    have e3 : d' = { t.held with seen := sn } := e2
    subst e3
    erw [hw]
    exact ⟨take_shows w h _ _ _ (by rfl) hfit,
      tied_unmoved ht hh hgood hq hp (box := ⟨u, f, w.disk h, c₀⟩) rfl (Or.inr ⟨_, rfl⟩) sn⟩
end Refine.MoulinMajorityFull
