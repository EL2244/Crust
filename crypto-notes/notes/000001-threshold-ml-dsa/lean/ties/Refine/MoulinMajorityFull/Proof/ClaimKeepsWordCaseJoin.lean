import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Cert
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordH1Tie
import Refine.MoulinMajorityFull.Proof.OrderNo
import Refine.MoulinMajorityFull.Proof.PartyTakesAll
open Rust MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : MoulinMajority.Setup} {α β B W : Type}
variable (k : MoulinMajority.Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × MoulinMajority.Win))
  (last : LayerOutput G β → MoulinMajority.State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem keyEnc_inj {rho rho' : Shared.Gauss.Key} {T T' : Vec 6 Fq} {a a' : Bytes} (ha : a.length = a'.length)
    (e : MoulinMajority.encode [MoulinMajority.label "key", List.ofFn rho, packT T, a] = MoulinMajority.encode [MoulinMajority.label "key", List.ofFn rho', packT T', a']) :
    rho = rho' ∧ T = T' := by
  have h := Code.encode_inj_of_lengths (by simp [packT_length, ha]) e
  simp only [List.cons.injEq] at h
  exact ⟨List.ofFn_injective h.2.1, packT_inj h.2.2.1⟩
theorem keeps_joining (_hR : Reach k M) (d : Drawn) (h : MoulinMajority.Party G) (df new : Bytes) (n : ℕ) (f : Fault) (c₀ : ℕ) :
    StepKeeps k N fin out last pq r M d (.ask h (.approveJoining df new n) f c₀) := by
  refine keeps_word_frame k N fin out last pq r M d h (.approveJoining df new n) trivial f c₀ ?_
  intro m w t hist u q p ht _ hq hp hpass z s' d' b' asked hst hrun _
  have hK := takes_iff_keysOk k r d
  have hc : ¬ Collides (Tables.of k r d) hist asked := fun e => hst ⟨rfl, .inr (.inr e)⟩
  have hgood := good_keep ht.good _ _ _ hst
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  obtain ⟨c, hcle, hg⟩ := hpt.grants
  have small : ∀ c, c ≤ p.calls → c < Words.top := fun c u => by
    have := hpass.1.2.2.2.2.1
    unfold Words.top; omega
  obtain ⟨read, has⟩ := lacks_iff_read (ht.disks h) (hashed_length (Tables.of k r d) "cohort" [new])
  have lacks : (wordIn q ⟨u, f, w.disk h, c₀⟩).party.host.lacks (fix 64 ((Tables.of k r d).hashed "cohort" [new])) = true ↔
      w.disk h (fix 64 ((Tables.of k r d).hashed "cohort" [new])) = none ∧ f.taken = false := by
    show (q.party.host.enter _).lacks _ = true ↔ _
    rw [lacks_enter]; simp
  have serves := certServes_of (joining_certAsked N t.st h p hp f df new n c₀ hpass _ _ _ hrun)
    fun z hz => hgood z (List.mem_append_right _ hz)
  rw [show Words.word _ (wordIn q ⟨u, f, w.disk h, c₀⟩) (.approveJoining df new n) = Words.joining _ _ df new n from if_pos serves]
  rcases (relay_joining N t.st h p hp f df new n c₀ _ _ hrun).2.2 hpass with ⟨blocked, e, ed⟩ | ⟨free, y, e, rel⟩
  ·
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain rfl : d' = t.held := ed
    rw [joining_no hK fun old y₀ x σ _ _ _ l _ => ?_]
    · exact tied_reshare_no ht (fun _ v => List.mem_append_left _ v) hgood hq hp _ rfl true df new n []
    rcases blocked with ⟨v, hv, rfl, hh⟩ | tk
    · rw [ht.committees.hashes v hv] at hh; exact has hh (lacks.1 l).1
    · rw [(lacks.1 l).2] at tk; cases tk
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  rcases rel with ⟨rfl, ⟨s, ed⟩, no⟩ | ⟨old, y₀, x, σ, rr, s, hv, hm, ok, rfl, ed, pts, i1, i2, -, kpts⟩
  ·
    obtain rfl : d' = t.held.saw s := ed
    rw [joining_no hK fun old y₀ x σ hv cert hm l fr => ?_]
    · exact tied_reshare_no ht (fun _ v => List.mem_append_left _ v) hgood hq hp _ rfl true df new n s
    obtain ⟨-, -, -, -, ey, ro, reads⟩ := fileVal_eq_some.1 hv
    exact no ⟨old, y₀, x, σ, x, hv, hm, ⟨cert, ro.trans ey, hm.2.2.2.1⟩, fun _ => ⟨rfl, read.1 (lacks.1 l).1,
      (joinFree_iff (q := wordIn q _) hg (small c hcle) reads (ro.trans ey)).1 fr⟩, nofun⟩
  · obtain rfl : d' = _ := ed
    obtain ⟨rfl, none, test⟩ := ok.2.1 rfl
    obtain ⟨-, -, -, oko, rfl, ro, reads⟩ := fileVal_eq_some.1 hv
    have le : n ≤ Words.top := by
      have := hpass.1.2.2.1 n (by simp [Public.nums])
      unfold Words.top; omega
    have tk : f.taken = false := by simpa using fun u => free (.inr u)
    obtain ⟨yes, hon, join⟩ := joining_yes hK hv ok.1.1 hm le (lacks.2 ⟨read.2 none, tk⟩)
      ((joinFree_iff (q := wordIn q _) hg (small c hcle) reads ro).2 test)
    rw [yes]
    refine tied_reshare_yes ht hgood hc hq hp _ rfl true n hv ok.1.2.2 hm.2.2.1 s (pts _ i1) (pts _ i2) nofun _ p.resharing _ ?_
      (fun c H u => ?_) (takes_joining _ (wordIn q _) (ht.takes h q hq) df new n _ yes) hm.1.1
      (fun u => approvalBytes_join (q := wordIn q _) u _ n oko.1 hm.1.1 (List.mem_append_right _ (pts _ i1))
        (List.mem_append_right _ (pts _ i2)))
      (by
        intro nm yy e hl hJ g hgm hh hj hn hy
        simp only [lookup_assoc'] at hJ
        split_ifs at hJ with hk
        · obtain rfl := (Option.some.inj hJ).symm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
          rcases List.mem_append.1 hgm with hgm | hgm
          · rw [List.eq_of_mem_replicate hgm]; exact ⟨rfl, rfl, rfl, rfl⟩
          ·
            have hl64 : rr.name.length = 64 := reads.2.1
            have hn64 := hashed_length (Tables.of k r d) "cohort" [new]
            have mk : Marks h true (fix 64 rr.name, fix 64 ((Tables.of k r d).hashed "cohort" [new])) g :=
              ⟨hh, hj, by rw [hn, ofFn_fix 64 _ hl64], by rw [hy, ofFn_fix 64 _ hn64]⟩
            have pos : grantsLeft t.held.grants h true (fix 64 rr.name, fix 64 ((Tables.of k r d).hashed "cohort" [new])) ≠ 0 :=
              fun z => (grantsLeft_zero.1 z) g hgm mk
            have hrun := mt ((hg.new _).zero_iff (small c hcle)).1 pos
            obtain ⟨⟨jq, cnt'⟩, hq0⟩ : ∃ v, q.party.approvals.new
                (fix 64 rr.name, fix 64 ((Tables.of k r d).hashed "cohort" [new])) = some v := by
              unfold runsAt at hrun
              cases e0 : q.party.approvals.new (fix 64 rr.name, fix 64 ((Tables.of k r d).hashed "cohort" [new])) with
              | none => rw [e0] at hrun; exact absurd rfl hrun
              | some v => exact ⟨v, rfl⟩
            have cnt0 : cnt' ≠ 0 := by unfold runsAt at hrun; rw [hq0] at hrun; exact hrun
            have jf := (joinFree_iff (q := q) hg (small c hcle) reads ro).2 test
            obtain ⟨same1, z, hzk, hzh⟩ := (jf (jq, cnt') hq0).resolve_left cnt0
            obtain ⟨rho, T, hk', hmem⟩ := ht.joinSeen h q hq _ (jq, cnt') hq0
            obtain ⟨hzr, hzT⟩ := keyBytes_inj (hzk.trans hk')
            rw [hzr, hzT] at hzh
            have hxpt := kpts rfl _ List.mem_cons_self
            have hkey := hash_apart hc hxpt (List.mem_append_left _ hmem) (by
              have u := List.ofFn_injective hzh
              exact u.symm)
            obtain ⟨hxr, hxT⟩ := keyEnc_inj (by simp [Tables.imageOf, Tables.hashed]) hkey
            have hl' := hashed_length (Tables.of k r d) "cohort" [new]
            obtain ⟨-, hjn⟩ := hpt.mem.joining rr.name ((Tables.of k r d).hashed "cohort" [new]) hl64 hn64
            have hdig : (digOf rr.name, digOf ((Tables.of k r d).hashed "cohort" [new])) =
                (fix 64 rr.name, fix 64 ((Tables.of k r d).hashed "cohort" [new])) := (digPair_iff hl64 hn64 hl64 hn64).2 rfl
            obtain ⟨-, e0, he0, -, -, hko⟩ := hjn jq cnt' (by rw [hdig]; exact hq0)
            rw [hk', keyOf_eq] at hko
            obtain ⟨hr0, hT0⟩ := Prod.mk.inj (Option.some.inj hko)
            obtain ⟨-, -, gr, gT⟩ := hpt.joinRep rr.name _ e0 hl64 he0 g hgm hh hj hn hy
            exact ⟨((hg.file _ g hgm mk (jq, cnt') hq0).1.symm.trans (same1.trans ro.symm)), hn,
              gr.trans (hr0.symm.trans hxr.symm), gT.trans (hT0.symm.trans hxT.symm)⟩
        · rcases List.mem_append.1 hgm with hgm | hgm
          · rw [List.eq_of_mem_replicate hgm] at hn hy
            exact absurd (Prod.ext hn.symm hy.symm) hk
          · exact hpt.joinRep nm yy e hl hJ g hgm hh hj hn hy)
      (Or.inr (by
        intro a' e he
        simp only [added, Function.update_apply] at he
        split_ifs at he with hpa
        · obtain rfl := (Option.some.inj he).symm
          exact ⟨_, _, rfl, List.mem_append_right _ (kpts rfl _ List.mem_cons_self)⟩
        · obtain ⟨rho, T, hk, hmem⟩ := ht.joinSeen h q hq a' e he
          exact ⟨rho, T, hk, List.mem_append_left _ hmem⟩))
    · exact partyTie_join (partyTie_boxed hpt.mem _ hfiles.symm _) reads old new n
        (committeeBy_of (asked_committee hc ht.committees (pts _ i2))) (committeeBy_of (asked_committee hc ht.committees (pts _ i1)))
    · exact H.join (small c u) join hon (label_ne_of_order hm.2.2.1)
end Refine.MoulinMajorityFull
