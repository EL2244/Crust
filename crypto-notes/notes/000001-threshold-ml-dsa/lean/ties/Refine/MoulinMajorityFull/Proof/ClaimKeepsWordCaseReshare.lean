import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Cert
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Tie
import Refine.MoulinMajorityFull.Proof.OrderNo
import Refine.MoulinMajorityFull.Proof.PartyTakesAll
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem keeps_resharing (_hR : Reach k M) (d : Drawn) (h : Party G) (df new : Bytes) (n : ℕ) (f : Fault) (c₀ : ℕ) :
    StepKeeps k N fin out last pq r M d (.ask h (.approveResharing df new n) f c₀) := by
  refine keeps_word_frame k N fin out last pq r M d h (.approveResharing df new n) trivial f c₀ ?_
  intro m w t hist u q p ht _ hq hp hpass z s' d' b' asked hst hrun _
  have hK := takes_iff_keysOk k r d
  have hc : ¬ Collides (Tables.of k r d) hist asked := fun e => hst ⟨rfl, .inr (.inr e)⟩
  have hgood := good_keep ht.good _ _ _ hst
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  have own := fun x hx => own_agree (q := wordIn q ⟨u, f, w.disk h, c₀⟩) (x := x) (ht.disks h) ht.ledger.dutyRec rfl hpt.mem.own hx
  obtain ⟨y, e, rel⟩ := (relay_resharing N t.st h p hp f df new n c₀ _ _ hrun).2.2 hpass
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have serves := certServes_of (resharing_certAsked N t.st h p hp f df new n c₀ hpass _ _ _ hrun)
    fun z hz => hgood z (List.mem_append_right _ hz)
  rw [show Words.word _ (wordIn q ⟨u, f, w.disk h, c₀⟩) (.approveResharing df new n) = Words.resharing _ _ df new n from if_pos serves]
  rcases rel with ⟨rfl, ⟨s, ed⟩, no⟩ | ⟨old, y₀, x, σ, rr, s, hv, hm, ok, rfl, ed, pts, i1, i2, i3, -⟩
  ·
    obtain rfl : d' = t.held.saw s := ed
    rw [resharing_no hK fun old y₀ x σ hv cert hm held => ?_]
    · exact tied_reshare_no ht (fun _ v => List.mem_append_left _ v) hgood hq hp _ rfl false df new n s
    obtain ⟨-, -, -, -, ey, ro, reads⟩ := fileVal_eq_some.1 hv
    obtain ⟨e', he', rfl⟩ := (own x reads).1 held
    exact no ⟨old, y₀, e'.2, σ, e'.2, hv, hm, ⟨cert, ro.trans ey, hm.2.2.2.1⟩, nofun, fun _ => ⟨e', he', rfl, reads, rfl, rfl, rfl⟩⟩
  ·
    obtain rfl : d' = _ := ed
    obtain ⟨e', he', rfl, reads, en, eo, ek⟩ := ok.2.2 rfl
    have hp' := List.find?_some he'
    simp only [decide_eq_true_eq] at hp'
    obtain ⟨e1, e2⟩ := key_apart hc (fun z hz => pts z (i3 rfl z (List.mem_append_left _ hz)))
      (fun z hz => pts z (i3 rfl z (List.mem_append_right _ hz))) ek
    have same : e'.2 = x := by
      have e0 := hp'.2
      generalize e'.2 = v at *
      cases v; cases x
      simp only [Report.mk.injEq]
      exact ⟨e0, en, e1, e2, eo⟩
    have le : n ≤ Words.top := by
      have := hpass.1.2.2.1 n (by simp [Public.nums])
      unfold Words.top; omega
    obtain ⟨yes, hand⟩ := resharing_yes hK hv ok.1.1 hm le ((own x reads).2 ⟨e', he', same⟩)
    rw [yes, same]
    refine tied_reshare_yes ht hgood hc hq hp _ rfl false n hv ok.1.2.2 hm.2.2.1 s (pts _ i1) (pts _ i2)
      (fun _ => ⟨e', List.mem_of_find?_eq_some he', hp'.1, same⟩) _ _ p.joining ?_ (fun c H _ => ?_)
      (takes_resharing _ (wordIn q _) (ht.takes h q hq) df new n _ yes) hm.1.1
      (fun u => approvalBytes_reshare (q := wordIn q _) u x n hm.1.1 (List.mem_append_right _ (pts _ i2))) ?_ (Or.inl rfl)
    · exact partyTie_reshare (partyTie_boxed hpt.mem _ hfiles.symm _) reads y₀ new n
        (committeeBy_of (asked_committee hc ht.committees (pts _ i2)))
    · exact H.reshare hand (Rust.ofFn_fix 64 _ reads.2.1).symm (label_ne_of_order hm.2.2.1)
    · intro nm y e h64 hl g hg hh hj hn hy
      rcases List.mem_append.1 hg with hg | hg
      · rw [List.eq_of_mem_replicate hg] at hj; cases hj
      · exact hpt.joinRep nm y e h64 hl g hg hh hj hn hy
end Refine.MoulinMajorityFull
