import Refine.MoulinMajorityFull.Proof.ClassDist
import Refine.MoulinMajorityFull.Proof.PackedDealBlocks
import Refine.MoulinMajorityFull.Proof.PackedRunBlockCovers
import Refine.MoulinMajorityFull.Proof.PackedRunBlockNamed
import MoulinMajority.Proof.PostPut
open Common Refine.MoulinMajorityFull.Packed Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp} {γ : ℕ → Broadcast G} {mw ms : Prog}
  {p : packed.program.Packed} {n : ℕ}

theorem unserved_spec (h : Packed.Is p t seat keeps V vq cov γ n mw ms) (l : alloc.vec.Vec U32) (hl : ∀ x ∈ l.val, x.val ∉ namedCovers p) :
    block_rounds_loop3 ⟨0#usize, alloc.vec.Vec.len l⟩ p.wide p.summed p.layout p.covers p.kept_q p.kept p.zeros p.ties
      p.served p.named p.next p.in_transit p.places p.reveals p.given p.given_kept p.delta p.clear p.outs p.reads p.outputs p.closed l
      ⦃ _ => True ⦄ := by
  unfold block_rounds_loop3
  refine loop.spec_decr_nat (fun x => l.val.length - x.start.val) (fun x => x.end.val = l.val.length) _ _ _ ?_ (by simp)
  intro it h1
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  simp only [block_rounds_loop3.body, e, bind_tc_ok]
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    have lt : it.start.val < l.val.length := by omega
    step as ⟨x, hx⟩
    refine spec_bind (served_spec h x) fun b hb => ?_
    rw [hb, decide_eq_false fun c => hl x (hx ▸ List.getElem_mem lt) c.2, massert, if_pos (by simp), bind_tc_ok]
    exact (spec_ok _).2 ⟨by rw [e2, h1], by omega⟩
  · obtain ⟨rfl, -⟩ := e1
    exact (spec_ok _).2 trivial
theorem Leads.unserved {κ o} (ht : Ok t) (h3 : Packed.Test t γ 3) (h : Leads t (γ 3) 6 κ o (t.attempts / 4) p) {l : List ℕ}
    (hl : ∀ a ∈ l, a ∈ (γ 3).audited) {x : ℕ} (hx : x ∈ coversOf (Packed.width t * mixing t) (11 * polysPerUnit t) l) : x ∉ namedCovers p := by
  have F := ht.facts
  have c0 : 0 < 11 * polysPerUnit t := by have := F.c_pos; omega
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  have lt : j / (11 * polysPerUnit t) < l.length := Nat.div_lt_of_lt_mul (List.mem_range.1 hj)
  have ha := hl _ (List.getElem_mem lt)
  rw [List.getD_eq_getElem _ _ lt]
  generalize l[j / (11 * polysPerUnit t)] = a at ha
  have v := Nat.mod_lt j c0
  generalize j % (11 * polysPerUnit t) = y at v
  have top : 11 * polysPerUnit t * a + y < Packed.width t * tied t := by
    have := split_lt v (Finset.mem_range.1 (h3.2 ha))
    have := Check.le_per_mul (11 * polysPerUnit t * t.candidates + 242 * attemptGroups t) (Packed.width t) F.width_le.1
    unfold tied; omega
  have no (m j : ℕ) (m3 : 3 ≤ m) (m6 : m ≤ 6) (hj : j < openedIn t m) :
      Packed.width t * mixing t + 11 * polysPerUnit t * a + y ≠ coverOf t (γ 3) m j := fun e => by
    rcases cover_cases (γ 3) (Finset.mem_Icc.2 ⟨m3, by omega⟩) hj with ⟨-, b, e'⟩ | ⟨b, e'⟩ | ⟨-, -, e'⟩ <;> rw [e'] at e
    · have : mixAt t j < Packed.width t * mixing t := F.mixAt_lt b
      omega
    · obtain ⟨rfl, b⟩ | ⟨rfl, -⟩ := b
      · rw [Nat.add_assoc, Nat.add_left_cancel_iff, tiedOf, if_pos rfl] at e
        have := (split_eq v (Nat.mod_lt _ c0) e).1
        refine ((live_facts h3).1 _ ((Nat.div_lt_iff_lt_mul c0).2 ?_)).2 (this ▸ ha)
        unfold polysPerVector at b; linarith
      · omega
    · rw [Nat.mul_add] at e; omega
  intro hc
  rcases h.covered hc with ⟨m, j, m1, m2, hj, e⟩ | ⟨j, hj, e⟩
  · exact no m j m1 (by omega) hj e
  · exact no 6 j (by omega) le_rfl (by rw [← F.B_blocks] at hj; simp; omega) e

theorem coef_split (ht : Ok t) (b : ℕ) {g : ℕ} (hg : g < 11264) :
    let y := t.slots * (polysPerUnit t * (g / 256) + g % 256 % polysPerUnit t) + g % 256 / polysPerUnit t
    y < t.slots * (44 * polysPerUnit t) ∧ 44 * polysPerUnit t * b + y / t.slots =
      polysPerUnit t * (11 * (4 * b + g / 2816) + g % 2816 / 256) + g % 2816 % 256 % polysPerUnit t ∧ y % t.slots = g % 2816 % 256 / polysPerUnit t := by
  have F := ht.facts
  have c0 : 0 < polysPerUnit t := by have := F.c_pos; omega
  have s : g % 256 / polysPerUnit t < t.slots := Nat.div_lt_of_lt_mul (by have := F.c_k.1; omega)
  have P : polysPerUnit t * (g / 256) + g % 256 % polysPerUnit t < polysPerUnit t * 44 := split_lt (Nat.mod_lt _ c0) (by omega)
  refine ⟨split_lt s (by omega), ?_, ?_⟩
  · rw [(pair_at s).2, show g % 2816 % 256 = g % 256 by omega, show 11 * (4 * b + g / 2816) + g % 2816 / 256 = 44 * b + g / 256 by omega]
    ring
  · rw [(pair_at s).1, show g % 2816 % 256 = g % 256 by omega]

def Landed6 (member : Bool) (t : MoulinMajority.Task G) (ρ : ℕ → ℕ → Fp) (p : packed.program.Packed) (b : ℕ) (z : Usize × Usize) : Prop :=
  (∃ e ∈ p.named.val, e.1.val = placesTo t 6 + 44 * polysPerUnit t * b ∧ e.2.1.kind = .Nx ∧ e.2.1.covers.val.length = 44 * polysPerUnit t ∧
    outNumber e.2.2 = some z.1.val) ∧ p.read_at z.2 ⦃ x => if member then x.val = [] else
    Audit.Tab IsP x.val (t.slots * (44 * polysPerUnit t)) fun j => ρ (44 * polysPerUnit t * b + j / t.slots) (j % t.slots) ⦄

theorem made_spec (ht : Ok t) (h : Packed.Is p t seat keeps V vq cov γ 7 mw ms) (hw : ∀ w, ms.wait w = false) (fit : ms.Fits (2 ^ 20))
    (kk cc K : Usize) (hk : kk.val = t.slots) (hc : cc.val = polysPerUnit t) (hK : K.val = t.attempts / 4) {member : Bool} {ρ : ℕ → ℕ → Fp}
    {made : alloc.vec.Vec (Usize × Usize)} (hl : made.val.length = t.attempts / 4)
    (hm : ∀ b (hb : b < made.val.length), Landed6 member t ρ p b made.val[b]) {out : alloc.vec.Vec packed.prepare.Made} (ho : out.val = []) :
    block_rounds_loop4 ⟨0#usize, K⟩ p kk cc made out ⦃ z => z.1 = { p with summed := z.1.summed } ∧ ∃ ms',
      Circ.Added (ptsS t V) p.summed ms z.1.summed ms' (2 ^ 20) ∧ ms'.kept = ms.kept ∧ (∀ w, ms'.wait w = false) ∧
      MadeAt t V member (γ 3) ρ z.1.summed ms' z.2.val ⦄ := by
  have F := ht.facts
  have := F.c_le; have := F.c_pos; have := F.K32; have := F.k2; have := F.k63; have ck := F.c_k
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have kc : t.slots * (44 * polysPerUnit t) ≤ 44 * 320 := by rw [Nat.mul_left_comm, Nat.mul_comm t.slots]; omega
  have kc0 : 0 < t.slots * (44 * polysPerUnit t) := Nat.mul_pos (by omega) (by omega)
  unfold block_rounds_loop4
  refine span_loop _ (fun k (z : packed.program.Packed × alloc.vec.Vec packed.prepare.Made) => z.1 = { p with summed := z.1.summed } ∧ ∃ ms',
      Circ.Added (ptsS t V) p.summed ms z.1.summed ms' (11264 * k) ∧ ms'.kept = ms.kept ∧ (∀ w, ms'.wait w = false) ∧ z.2.val.length = k ∧
      ∀ b (hb : b < z.2.val.length), IsW z.1.summed z.2.val[b].nx (wv z.2.val[b].nx) ∧
        ms'.Has (wv z.2.val[b].nx) 11264 (fun _ g => MoulinMajority.read V (nonceCoeffs t (γ 3) (4 * b + g / 2816) (g % 2816))) ∧
        Audit.Tab IsP z.2.val[b].revealed.val 11264 fun g => if member then 0 else shownOf t ρ (4 * b + g / 2816) (g % 2816))
    _ _ _ _ (by simp) ⟨rfl, ms, .refl h.summed.1 h.summed.2.1 _, rfl, hw, by simp [ho], by simp [ho]⟩ ?_ ?_
  · rintro b it it' ⟨q, u⟩ _ hb e ⟨eq, m1, a1, k1, w1, l1, I⟩
    obtain ⟨sm, rfl⟩ : ∃ sm, q = { p with summed := sm } := ⟨_, eq⟩
    dsimp only at a1 l1 I
    rw [hK] at hb
    have hb' : b.val < made.val.length := hl ▸ hb
    obtain ⟨⟨en, e1, e2, e3, e4, e5⟩, rd⟩ := hm _ hb'
    have lt := block_lt ht hb (x := 0) (by omega)
    have O := h.outs en e1 _ e5
    rw [if_pos (by rw [h.places.1, places_succ (by omega), e2]; simp; omega), e2, Packed.roundAt_eq (by omega) (by omega) (by simp; omega),
      e3, e4] at O
    replace O := And.intro O.1 (O.2.2 (.inr nofun))
    simp only [block_rounds_loop4.body, e, bind_tc_ok]
    step as ⟨nu, pl, hz⟩
    rw [← hz] at O rd
    refine spec_bind (on_w_spec (c := { p with summed := sm }) nu O.1 (fun z => kc0.ne' (O.2.len.symm.trans z))) fun nx hnx => ?_
    have N : m1.Has (wv nx) (44 * t.slots * polysPerUnit t) fun _ y =>
        (outsOf t V γ .Nx 6 (44 * polysPerUnit t * b.val) (44 * polysPerUnit t)).getD y 0 := by
      rw [hnx, show 44 * t.slots * polysPerUnit t = t.slots * (44 * polysPerUnit t) by ring]; exact O.2.grows a1.adds.grows
    refine spec_bind (by_coefficient_spec a1.is a1.adds.fine (isW_plain sm rfl (hnx ▸ h.plain.2 _)) N kk cc hk hc ck.1 (by omega)
      ((fit.mono (by omega : 11264 * b.val + 11264 ≤ _)).after a1.adds.grows)) ?_
    rintro ⟨nx1, s2⟩ ⟨l, i2, w2, e2', ll, lg⟩
    have a2 : Circ.Added (ptsS t V) sm m1 s2 (m1.list l).2 11264 := ⟨i2, e2', (list_adds a1.adds.fine l).mono ll.le⟩
    have H2 : (m1.list l).2.Has (wv nx1) 11264 fun _ g => MoulinMajority.read V (nonceCoeffs t (γ 3) (4 * b.val + g / 2816) (g % 2816)) := by
      refine w2.1 ▸ list_has ll fun g hg => ?_
      obtain ⟨c1, c2, c3⟩ := coef_split ht b.val hg
      rw [lg g hg]
      refine (N.val _ (by rwa [show 44 * t.slots * polysPerUnit t = t.slots * (44 * polysPerUnit t) by ring])).congr fun _ => ?_
      rw [outsOf, List.getD_eq_getElem _ _ (by simpa using c1), List.getElem_map, List.getElem_range, c2, c3, nonceCoeffs, below,
        if_pos (Nat.mod_lt _ (by omega))]
    refine spec_bind (show packed.program.Packed.read_at { p with summed := s2 } pl ⦃ _ ⦄ from rd) fun r hr => ?_
    have fin (sh : alloc.vec.Vec field.Fp) (hs : Audit.Tab IsP sh.val 11264 fun g => if member then 0 else shownOf t ρ (4 * b.val + g / 2816) (g % 2816))
        (u2 : alloc.vec.Vec packed.prepare.Made) (hu : u2.val = u.val ++ [⟨nx1, sh⟩]) : u2.val.length = b.val + 1 ∧
        ∀ j (hj : j < u2.val.length), IsW s2 u2.val[j].nx (wv u2.val[j].nx) ∧
        (m1.list l).2.Has (wv u2.val[j].nx) 11264 (fun _ g => MoulinMajority.read V (nonceCoeffs t (γ 3) (4 * j + g / 2816) (g % 2816))) ∧
        Audit.Tab IsP u2.val[j].revealed.val 11264 fun g => if member then 0 else shownOf t ρ (4 * j + g / 2816) (g % 2816) := by
      refine ⟨by simp [hu, l1], fun j hj => ?_⟩
      simp only [hu] at hj ⊢
      by_cases hl : j < u.val.length
      · simp only [List.getElem_append_left hl]
        exact ⟨(I j hl).1.ext e2', (I j hl).2.1.grows a2.adds.grows, (I j hl).2.2⟩
      · obtain rfl : j = b.val := by simp at hj; omega
        simp only [List.getElem_append_right (show u.val.length ≤ b.val by omega), l1, Nat.sub_self, List.getElem_cons_zero]
        exact ⟨w2.1 ▸ w2, H2, hs⟩
    cases member
    · simp only [Bool.false_eq_true, if_false] at hr
      have ne : r.val.isEmpty = false := by rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, hr.1]; exact kc0
      simp only [alloc.vec.Vec.is_empty, ne, bind_tc_ok, Bool.false_eq_true, if_false]
      have dv : (alloc.vec.Vec.deref r).val = r.val := by simp [alloc.vec.Vec.deref]
      refine spec_bind (layout_by_coefficient_spec IsP _ kk _ 44 (by omega) (by omega) (by
        rw [dv, hr.1, hk, Nat.mul_left_comm, Nat.mul_comm t.slots]; rfl) (by rw [dv, hr.1]; omega) (by simpa only [dv] using hr.2)) fun sh hs => ?_
      step as ⟨u2, hu2⟩
      refine ⟨_, rfl, rfl, _, (a1.trans a2).mono (by omega), k1, w1, fin sh ⟨hs.1, fun g hg => ?_⟩ u2 hu2⟩
      obtain ⟨-, c2, c3⟩ := coef_split ht b.val (hs.1 ▸ hg)
      have := hs.2 g hg
      rw [hk] at this
      simp only [Bool.false_eq_true, if_false, shownOf, ← c2, ← c3]
      exact this
    · simp only [if_true] at hr
      simp only [alloc.vec.Vec.is_empty, hr, List.isEmpty_nil, bind_tc_ok, if_true]
      step with Wires.len_spec w2 as ⟨i, hi⟩
      have hi : i.val = 11264 := hi.trans ll
      step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO i rfl as ⟨sh, hs, _⟩
      step as ⟨u2, hu2⟩
      exact ⟨_, rfl, rfl, _, (a1.trans a2).mono (by omega), k1, w1, fin sh (by
        rw [hs, hi]; exact .replicate fun _ _ => ⟨zero_fp.1, zero_fp.2⟩) u2 hu2⟩
  · rintro it it' ⟨q, u⟩ e ⟨eq, m1, a1, k1, w1, l1, I⟩
    simp only [block_rounds_loop4.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, eq, m1, a1.mono (by omega), k1, w1, l1.trans hK, I⟩
end Refine.MoulinMajorityFull.PackedRun
