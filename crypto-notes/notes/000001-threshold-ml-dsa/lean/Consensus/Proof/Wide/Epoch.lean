import Consensus.Proof.Wide.Votes
/-! One epoch of the wider game: a finalized view is never covered by a nullification, and a certified proposal stands
on a certified parent by a valid link. -/
namespace Consensus.Wide
open Common Finset Classical _root_.Consensus.Frame

variable {M : Mode} {G : Setting} {W : WLog} {s : Log} {T : Term} {e e' : WLog} {i j : ℕ} {g : Grounds} {p : Proposal}

theorem Mode.start_mono {k : U64} {v w : ℕ} (h : v ≤ w) : M.start T k v ≤ M.start T k w :=
  Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega)))

namespace Snap
variable (R : Snap M G W s T)
include R

theorem free {t t' : WLog} (ht : At W s t) (ht' : At W s t') {a b : Subject} (h : Carried W.calls s T t.calls a)
    (h' : Carried W.calls s T t'.calls b) (k : U64) : ¬ Conflict k a b :=
  no_conflict R.few R.term.1.2.2.1 R.hs ht.2 ht'.2 h h'

/-- No nullification stands in the span of a finalized view at or below it. -/
theorem gate {w : U64} : ∀ (v : ℕ) (p : Proposal), (p.view : ℕ) = v → Carried W.calls s T s (.finalize p) →
    M.start T p.epoch p.view ≤ w → w ≤ p.view → ¬ Carried W.calls s T s (.nullify p.epoch w) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro p hv hf h1 h2 hn
  obtain ⟨es, hes, rfl⟩ := lift₀ R.hs
  have he : At W es.calls es := ⟨hes, List.suffix_rfl⟩
  obtain ⟨j, i, g, g', hg, hd1, hd2⟩ := two_good R.few R.term.1.2.2.1 p.epoch hf hn R.hs
  rcases h2.eq_or_lt with rfl | h2
  · exact hg.2.2 ⟨.finalize p, .nullify p.epoch p.view, g, g', ⟨rfl, rfl, rfl⟩, hd1, hd2⟩
  obtain ⟨e1, v1⟩ := R.vote_at he hd1
  obtain ⟨e2, v2⟩ := R.vote_at he hd2
  obtain ⟨r1, c1⟩ := v1.call
  obtain ⟨r2, c2⟩ := v2.call
  have order : Did e2.calls (.vote i T j (.finalize p) g) ∨ Did e1.calls (.vote i T j (.nullify p.epoch w) g') := by
    rcases List.suffix_or_suffix_of_suffix c1 c2 with h | h <;> rcases List.suffix_cons_iff.1 h with h | h
    · cases h
    · exact .inl (did_base (h.subset List.mem_cons_self))
    · cases h
    · exact .inr (did_base (h.subset List.mem_cons_self))
  rcases order with h | h
  · exact absurd (v2.rule p ⟨g, h⟩ rfl h1) (not_le.2 h2)
  · obtain ⟨r, hr, re, a, b⟩ := v1.rule.2 w h1 h2 ⟨g', h⟩
    exact ih r.view (hv ▸ b) r rfl ((v1.backed _ hr).mono (calls_suffix v1.early))
      (re ▸ (Mode.start_mono (le_of_lt b)).trans h1) a (re ▸ hn)

omit R in
/-- The first block of an epoch is no repeat. -/
theorem no_first_repeat (hL : 2 ≤ G.length) {t : Log} {k : ℕ} {y : Header} (ho : Origin G t T k y)
    (hk : epochOf G.length y.height = k) (hl : IsLast G.length y.height) : False := by
  have := epoch_succ hL hl
  have := ho.2.1
  omega

/-- Under deferred tests a block with a notarize vote embeds a view no later than that of the vote. -/
theorem context_le (he : At W s e) : ∀ (v : ℕ) (p : Proposal) (e' : WLog), (p.view : ℕ) = v →
    M.deferred T p.epoch → e' <:+ e → ∀ i j g, Did e'.calls (.vote i T j (.notarize p) g) →
      ∃ c, Embeds W g.block c ∧ c.view ≤ p.view := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro p e' hv hD hee i j g hd
  obtain ⟨e1, v1⟩ := R.vote_at (he.early hee) hd
  have h1 := (he.early hee).early v1.early
  obtain ⟨-, hep, hlt, -, -, hpar, hb | ⟨hb, hl⟩⟩ := v1.rule
  · rw [if_pos hD] at hb
    exact ⟨_, hb.mono h1.1, le_rfl⟩
  · split_ifs at hpar with h0
    · exact (no_first_repeat R.len hpar (hb ▸ hep) (hb ▸ hl)).elim
    · obtain ⟨u, hk⟩ := hpar
      obtain ⟨i', j', g', hd'⟩ := R.voted_of_known h1 v1.backed (hk.imp_right And.left)
      obtain ⟨c, hc, hle⟩ := ih p.parent (hv ▸ hlt) ⟨p.epoch, p.parent, u, _⟩ e1 rfl hD (v1.early.trans hee) i' j' g' hd'
      obtain ⟨e2, v2⟩ := R.vote_at h1 hd'
      rw [hb, eq_of_digest R.apart₀ v1.parent v2.block v2.rule.1]
      exact ⟨c, hc, le_trans hle (le_of_lt hlt)⟩

/-- The block of a certified proposal passed its full test on the parent that its voters name, or repeats it. -/
theorem link (he : At W s e) (hp : Sure s T e p) (hv : VoteAt M G W s T e e' i j (.notarize p) g) :
    Link G g.parent g.block ∨ g.block = g.parent ∧ IsLast G.length g.block.height := by
  obtain ⟨hpay, -, -, -, -, -, hb | hb⟩ := hv.rule
  swap
  · exact .inr hb
  left
  split_ifs at hb with hD
  swap
  · exact hb
  replace hb := hb.mono (he.early hv.early).1
  obtain ⟨i', j', -, hc⟩ := hp
  obtain ⟨g1, e1, h1, -, b1, ⟨-, -, hc⟩, x1, y1⟩ := R.cert_at he hc
  have a1 := he.early h1
  obtain ⟨hpay1, hc⟩ := hc hD
  rw [R.header_eq x1 (mem_inputs hv.block) (hpay1.symm.trans hpay)] at hc
  rcases hc with ⟨c, hc, hy, hl⟩ | ⟨-, ⟨c, hc, hlt⟩ | ⟨r, hk, re, hlt, hr⟩⟩
  · obtain rfl := R.embeds_eq hb (hc.mono a1.1)
    rwa [R.header_eq (mem_inputs hv.parent) y1 hy]
  · obtain rfl := R.embeds_eq hb (hc.mono a1.1)
    exact absurd hlt (lt_irrefl _)
  · obtain ⟨i2, j2, g2, hd⟩ := R.voted_of_known a1 b1 hk
    obtain ⟨c, hc, hle⟩ := R.context_le he _ r e1 rfl (re ▸ hD) h1 i2 j2 g2 hd
    obtain ⟨e2, v2⟩ := R.vote_at a1 hd
    rw [eq_of_digest R.apart₀ v2.block hv.block (v2.rule.1.symm.trans (hr.trans hpay))] at hc
    obtain rfl := R.embeds_eq hb hc
    exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)

/-- A certified proposal has a voter whose parent is the origin or is certified too. -/
theorem parent (he : At W s e) (hp : Sure s T e p) : ∃ i j g e', VoteAt M G W s T e e' i j (.notarize p) g ∧
    (p.parent ≠ 0 → ∃ u, Sure s T e ⟨p.epoch, p.parent, u, (digest (S G) g.parent).1⟩) := by
  obtain ⟨i, j, hi, hc⟩ := hp
  obtain ⟨g1, e1, h1, hh, b1, ⟨hn, hgate, -⟩, -⟩ := R.cert_at he hc
  have a1 := he.early h1
  have hN := b1 _ hn
  have n1 := R.term.1.2.2.1
  have up : ∀ {k j' g e2}, VoteAt M G W s T e1 e2 k j' (.notarize p) g → VoteAt M G W s T e e2 k j' (.notarize p) g :=
    fun v => { v with call := let ⟨r, c⟩ := v.call; ⟨r, c.trans h1⟩ }
  by_cases h0 : p.parent = 0
  · obtain ⟨j', k, g, -, hd⟩ := one_good R.few n1 p.epoch hN R.hs
    obtain ⟨e2, v⟩ := R.vote_at a1 hd
    exact ⟨k, j', g, e2, up v, fun h => absurd h0 h⟩
  -- the certifier's firm proposal of the view before is the parent that the voters name
  have meet : (M.start T p.epoch p.view ≠ p.view ∨ M.leader T p.epoch p.view = j ∧ (p.parent : ℕ) + 1 = p.view ∧
      ∃ r, Cast e1 T i j (.notarize r) ∧ r.epoch = p.epoch ∧ r.view = p.view) →
      ∃ i j g e', VoteAt M G W s T e e' i j (.notarize p) g ∧
        (p.parent ≠ 0 → ∃ u, Sure s T e ⟨p.epoch, p.parent, u, (digest (S G) g.parent).1⟩) := by
    intro hreq
    obtain ⟨r, hr, re, rv⟩ := (hgate hreq).resolve_left h0
    have hR := R.notarized_of_firm a1 b1 hr
    obtain ⟨j', k, g, g', hg, hd, hd'⟩ := two_good R.few n1 p.epoch hN hR R.hs
    obtain ⟨e2, v⟩ := R.vote_at a1 hd
    have a2 := a1.early v.early
    obtain ⟨-, -, -, -, hadj, hpar, -⟩ := v.rule
    rw [if_neg h0] at hpar
    obtain ⟨u, hk⟩ := hpar
    have adj : (p.parent : ℕ) + 1 = p.view := hreq.elim hadj fun h => h.2.1
    refine ⟨k, j', g, e2, up v, fun _ => ⟨u, ?_⟩⟩
    have : (⟨p.epoch, p.parent, u, (digest (S G) g.parent).1⟩ : Proposal) = r := by
      by_contra ne
      have cf : Conflict p.epoch (.notarize ⟨p.epoch, p.parent, u, (digest (S G) g.parent).1⟩) (.notarize r) :=
        ⟨rfl, re, Fin.ext (by simp only; omega), ne⟩
      rcases hk with hk | ⟨⟨g2, hk⟩ | hk, -⟩
      · exact R.free a2 a1 (R.notarized_of_firm a2 v.backed hk) hR _ cf
      · exact hg.2.2 ⟨_, _, g2, g', cf, hk.mono a2.2, hd'.mono a1.2⟩
      · exact R.free a2 a1 (v.backed _ hk) hR _ cf
    exact this ▸ (R.sure_of_firm a1 b1 hi hr).mono h1
  by_cases hst : M.start T p.epoch p.view = p.view
  swap
  · exact meet (.inl hst)
  -- at the start of a span only the leader may vote on a parent that is not firm
  have firm : ∀ {j' k}, Good s T p.epoch j' k → (∃ g, Did (WLog.calls e1) (.vote k T j' (.notarize p) g)) →
      (∃ i j g e', VoteAt M G W s T e e' i j (.notarize p) g ∧
        (p.parent ≠ 0 → ∃ u, Sure s T e ⟨p.epoch, p.parent, u, (digest (S G) g.parent).1⟩)) ∨
      M.leader T p.epoch p.view = j' ∧ (p.parent : ℕ) + 1 = p.view := by
    rintro j' k hg ⟨g, hd⟩
    obtain ⟨e2, v⟩ := R.vote_at a1 hd
    obtain ⟨-, -, -, -, -, hpar, -⟩ := v.rule
    rw [if_neg h0] at hpar
    obtain ⟨u, hk | ⟨-, adj, hk | hk⟩⟩ := hpar
    · exact .inl ⟨k, j', g, e2, up v, fun _ =>
        ⟨u, (R.sure_of_firm (a1.early v.early) v.backed hg.2.1 hk).mono (v.early.trans h1)⟩⟩
    · exact absurd hst hk
    · exact .inr ⟨hk, adj⟩
  obtain ⟨A, hq, hA, hv⟩ := hN
  by_cases hbig : faults T.size < #(A.erase (M.leader T p.epoch p.view))
  · obtain ⟨j', hj', k, hg⟩ := exists_good R.few p.epoch _ (fun j h => hA j (mem_of_mem_erase h)) hbig
    exact (firm hg (hv j' (mem_of_mem_erase hj') k (hg.1.mono R.hs) hg.2.1)).resolve_right
      fun h => (mem_erase.1 hj').1 h.1.symm
  · have := pred_card_le_card_erase (s := A) (a := M.leader T p.epoch p.view)
    have one : T.size = 1 := by unfold quorum faults at *; omega
    obtain ⟨j', hj', k, hg⟩ := exists_good R.few p.epoch A hA ((faults_lt _ n1).1.trans_le hq)
    refine (firm hg (hv j' hj' k (hg.1.mono R.hs) hg.2.1)).elim id fun h => meet (.inr ?_)
    obtain ⟨m, hm, hk⟩ := hh
    obtain rfl : j = j' := by
      have := (List.getElem?_eq_some_iff.1 hm).1
      have := hA j' hj'
      unfold Term.size at *
      omega
    exact ⟨h.1, h.2, p, hv j hj' i ⟨m, hm, hk⟩ hi, rfl, rfl⟩

end Snap
end Consensus.Wide
