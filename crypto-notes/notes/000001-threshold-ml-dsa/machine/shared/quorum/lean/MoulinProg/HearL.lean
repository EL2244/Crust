import MoulinProg.HearK
import MoulinProg.HearB
/-! The kinds accuse and show. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {cm : Cmt} {dd : Nat} {pm : Place} {fx : File} {ks msg out : Vec}

theorem hear_and {a b : Prop} {_ : Decidable a} {_ : Decidable b} : bit a &&& bit b = bit (a ∧ b) := by
  by_cases a <;> by_cases b <;> simp [bit, *]
theorem hear_not {a : Prop} {_ : Decidable a} : bit a ^^^ 1 = bit (¬ a) := by by_cases a <;> simp [bit, *]
theorem out_msg (z : List Bytes) : outOf (.msg {} [] z) = z.flatten := by
  show encM ({}, []) ++ _ = _
  rw [show encM ({}, []) = [] by simp [encM, body, encP, encQ, E2E.Vec.nil], List.nil_append]
theorem heard_msg {z : List Bytes} {b : Vec} {n : Nat} (ho : out.size = 12192) (hb : b.toList = z.flatten) (hn : b.size = n ∧ n ≤ 12192) {y : Nat} (hy : y = 1) :
    Heard (.msg {} [] z) (splice out 0 b) n ([.reveal [y]] ++ [.reveal b.toList]) := by
  subst hy
  exact ⟨⟨[[1], b.toList], rfl, by rw [hb, ← out_msg]; exact List.prefix_refl _⟩, hn.2, by rw [slice_splice_same hn.1 (by omega), out_msg, hb]⟩
/-- The answer on the claim in b, if it is one. -/
noncomputable def onClaim (b : Bytes) (f : Claim → RAns K) : RAns K := match claimRead b with | some st => f st | none => .quiet
theorem claim_cases {s : Vec} {nm : Y} {m : Nat} (f : Claim → RAns K) (h : (m ≠ 0 → ∃ st, Reads s st) ∧
    ∀ st, Reads s st → m = if st.name = nm ∧ st.Form then st.tau.length else 0) (q : ∀ st, ¬ (st.name = nm ∧ st.Form) → f st = .quiet) :
    (m = 0 → onClaim s.toList f = .quiet) ∧ (m ≠ 0 → ∃ st, Reads s st ∧ st.name = nm ∧ st.Form ∧ m = st.tau.length ∧ onClaim s.toList f = f st) := by
  unfold onClaim
  cases e : claimRead s.toList with
  | none => exact ⟨fun _ => rfl, fun z => (h.1 z).elim fun st r => absurd r (reads_none e st)⟩
  | some st =>
    have r := reads_some e
    have k := h.2 st r
    have l := r.facts.2.2.2.1.1
    by_cases c : st.name = nm ∧ st.Form
    · rw [if_pos c] at k; exact ⟨fun z => by omega, fun _ => ⟨st, r, c.1, c.2, k, rfl⟩⟩
    · rw [if_neg c] at k; exact ⟨fun _ => q st c, fun z => absurd k z⟩
theorem accuse_spec (T : Tied O o) (g : FileView cm dd pm fx ks msg) (ho : out.size = 12192) {s tk : Vec} (bs : Bnd s 256)
    (ht : tk.size = 32 * bit (rd s 131 = 3) ∧ Bnd tk 256) : j_accuse.Shows O [cm.N, pm.val] [out, ks, msg, s, tk] fun l r ms =>
      Heard (onClaim s.toList fun st => disputeCall o cm dd pm fx (.accuse st tk.toList)) (r 0) l ms := by
  obtain ⟨n1, n2, -⟩ := g.n
  have sk := g.k.1
  have bk := g.k.2
  have sm := g.m.1
  vc_start
  vc_step 1
  vc_call (claim_spec O bs g.at'.1)
  obtain ⟨c0, c1⟩ := claim_cases (fun st => disputeCall o cm dd pm fx (.accuse st tk.toList)) h_j_claim fun st z => if_neg fun w => z ⟨w.1.1, w.1.2.2.2⟩
  vc_split
  rotate_left
  · vc
    rw [c0 (by omega)]; subst_vars
    exact heard_quiet _
  obtain ⟨st, rs, en, fm, em, E⟩ := c1 hc
  obtain ⟨f1, f2, ⟨f3, f4⟩, ⟨f5, f6⟩, f7⟩ := rs.facts
  rw [E]
  subst em
  have mem : (st.name = fx.name ∧ st.i = pm ∧ st.j ∈ fellows cm pm ∧ st.Form) ↔ (rd s 65 = pm.val ∧ st.j.val < cm.N) ∧ st.j.val ≠ pm.val := by
    rw [mem_fellows n1, f1, ne_eq, ne_eq, Fin.ext_iff, Fin.ext_iff]
    exact ⟨fun z => ⟨⟨z.2.1, z.2.2.1.1⟩, z.2.2.1.2⟩, fun z => ⟨en, z.1.1, ⟨z.1.2, z.2⟩, fm⟩⟩
  vc_step 1
  obtain rfl : j = st.j.val := hj.trans f2
  vc_split
  rotate_left
  · vc
    rw [show disputeCall o cm dd pm fx (.accuse st tk.toList) = .quiet from if_neg fun z => hc (mem.1 z.1)]; subst_vars
    exact heard_quiet _
  have hl := hc
  have kk : (slice ks (64 * st.j.val) 64).size = 64 ∧ Bnd (slice ks (64 * st.j.val) 64) 256 := ⟨size_slice (by omega), bk.slice⟩
  have ek := g.pk st.j hl.1.2 fun z => hl.2 (congrArg Fin.val z)
  have z0 : (zeros 192).size = 192 ∧ Bnd (zeros 192) 256 := ⟨size_zeros, Bnd.zeros (by decide)⟩
  vc_call (ticketed_spec O T kk bs rs fm ht)
  vc_call (value_spec O T z0 kk bs rs fm)
  obtain ⟨-, bv, v1, v2⟩ := h_j_value
  vc_call (value_spec O T z0 kk bs rs fm)
  obtain ⟨-, bu, u1, -⟩ := h_j_value
  obtain rfl : u = v := Array.toList_inj.1 (u1.trans v1.symm)
  vc_call (printed_spec O T kk bs rs)
  rw [ek] at v2 h_j_ticketed h_j_printed
  have S := same.spec O (slice u 0 st.tau.length) (slice s (s.size - st.tau.length) st.tau.length)
    (by rw [size_slice (by omega), size_slice (by omega)]) bv.slice bs.slice
  vc_call S
  vc_call (same.spec O u u rfl bv bv)
  vc_step 1
  vc_split
  · have w := hc
    simp only [h_same, h_same_0, h_j_ticketed, h_j_printed, hear_and, hear_not, bit_eq_one, v2, and_true, and_assoc] at w
    rw [show disputeCall o cm dd pm fx (.accuse st tk.toList) = .msg {} [] _ from if_pos ⟨mem.2 hl, w⟩]
    have y1 := hc
    vc_call (ticketed_spec O T kk bs rs fm ht)
    vc_call (printed_spec O T kk bs rs)
    rw [ek, bit_pos w.1] at h_j_ticketed
    rw [ek, bit_pos w.2.2] at h_j_printed
    vc_call (cxof_spec O T g st size_zeros rs.2.2.symm rs.1)
    vc_step 1
    have el := hl
    vc_call S
    rw [bit_neg fun z => w.2.1 (v2.1 z)] at h_same
    subst h_same h_j_ticketed h_j_printed
    vc_call (notes_spec O T g _ (by rw [size_slice (by omega)]; omega) h_j_cxof (by decide))
    obtain ⟨rfl, q⟩ := h_j_notes
    vc
    exact heard_msg ho q ⟨sz_out', by omega⟩ y1
  · vc
    have w := hc
    simp only [h_same, h_same_0, h_j_ticketed, h_j_printed, hear_and, hear_not, bit_eq_one, v2, and_true, and_assoc] at w
    rw [show disputeCall o cm dd pm fx (.accuse st tk.toList) = .quiet from if_neg fun z => w z.2]
    exact heard_no _ hc (by simp only [h_same, h_same_0, h_j_ticketed, h_j_printed, hear_and, hear_not]; exact bit_le)
theorem show_spec (T : Tied O o) (g : FileView cm dd pm fx ks msg) (ho : out.size = 12192) {s xs : Vec} (sl : Place → Bytes) (bs : Bnd s 256)
    (hx : xs.size = 32 * cm.N ∧ Bnd xs 256) (es : ∀ q : Place, q.val < cm.N → (slice xs (32 * q.val) 32).toList = sl q) :
    j_show.Shows O [cm.N, cm.f, pm.val] [out, ks, msg, s, xs] fun l r ms =>
      Heard (onClaim s.toList fun st => disputeCall o cm dd pm fx (.show st sl)) (r 0) l ms := by
  obtain ⟨n1, n2, -⟩ := g.n
  have sk := g.k.1
  have bk := g.k.2
  have sm := g.m.1
  vc_start
  vc_step 1
  vc_call (claim_spec O bs g.at'.1)
  obtain ⟨c0, c1⟩ := claim_cases (fun st => disputeCall o cm dd pm fx (.show st sl)) h_j_claim fun st z => if_neg fun w => z ⟨w.1.1, w.1.2.2.2⟩
  vc_split
  rotate_left
  · vc
    rw [c0 (by omega)]; subst_vars
    exact heard_quiet _
  obtain ⟨st, rs, en, fm, em, E⟩ := c1 hc
  obtain ⟨f1, f2, ⟨f3, f4⟩, ⟨f5, f6⟩, f7⟩ := rs.facts
  rw [E]
  subst em
  have mem : (st.name = fx.name ∧ st.j = pm ∧ st.i ∈ fellows cm pm ∧ st.Form) ↔ (rd s 66 = pm.val ∧ st.i.val < cm.N) ∧ st.i.val ≠ pm.val := by
    rw [mem_fellows n1, f2, ne_eq, ne_eq, Fin.ext_iff, Fin.ext_iff]
    exact ⟨fun z => ⟨⟨z.2.1, z.2.2.1.1⟩, z.2.2.1.2⟩, fun z => ⟨en, z.1.1, ⟨z.1.2, z.2⟩, fm⟩⟩
  vc_step 1
  obtain rfl : i = st.i.val := hi.trans f1
  vc_split
  rotate_left
  · vc
    rw [show disputeCall o cm dd pm fx (.show st sl) = .quiet from if_neg fun z => hc (mem.1 z.1)]; subst_vars
    exact heard_quiet _
  have hl := hc
  have kk : (slice ks (64 * st.i.val) 64).size = 64 ∧ Bnd (slice ks (64 * st.i.val) 64) 256 := ⟨size_slice (by omega), bk.slice⟩
  have ek := g.pk st.i hl.1.2 fun z => hl.2 (congrArg Fin.val z)
  vc_call (cxof_spec O T g st size_zeros rs.2.2.symm rs.1)
  have V := vouched_spec O T g _ st.i sl rfl h_j_cxof hx es
  vc_call V
  vc_call (printed_spec O T kk bs rs)
  vc_call (value_spec O T ⟨size_zeros, Bnd.zeros (by decide)⟩ kk bs rs fm)
  obtain ⟨-, bv, -, v2⟩ := h_j_value
  rw [ek] at v2 h_j_printed
  vc_call (same.spec O (slice v 0 st.tau.length) (slice s (s.size - st.tau.length) st.tau.length)
    (by rw [size_slice (by omega), size_slice (by omega)]) bv.slice bs.slice)
  vc_step 1
  vc_split
  · have w := hc
    simp only [h_same, h_j_vouched, h_j_printed, hear_and, bit_eq_one, v2, and_assoc] at w
    rw [show disputeCall o cm dd pm fx (.show st sl) = .msg {} [] [fx.pk st.i] from if_pos ⟨mem.2 hl, w⟩]
    have y1 := hc
    vc_call V
    vc_call (printed_spec O T kk bs rs)
    vc_call (value_spec O T ⟨sz_v, bv⟩ kk bs rs fm)
    obtain ⟨-, bv', -, v3⟩ := h_j_value
    vc_call (same.spec O (slice v 0 st.tau.length) (slice s (s.size - st.tau.length) st.tau.length)
      (by rw [size_slice (by omega), size_slice (by omega)]) bv'.slice bs.slice)
    rw [bit_pos (v3.2 (ek ▸ w.2.2))] at h_same
    rw [ek, bit_pos w.2.1] at h_j_printed
    rw [bit_pos w.1] at h_j_vouched
    vc_step 1
    obtain rfl : c = 1 := by rw [hc, h_same, h_j_vouched, h_j_printed]; first | done | decide
    have il := hl.1.2
    vc_for Fill v v₀ (fun z => rd ks (64 * st.i.val + z)) k
    · exact Fill.start
    · vc
      exact inv.wr (by omega) (by simp only [if_true])
    have e : (slice v 0 64).toList = [fx.pk st.i].flatten := by
      rw [List.flatten_cons, List.flatten_nil, List.append_nil, ← ek]
      exact congrArg _ (slice_eq (by omega) kk.1 fun z hz => by rw [Nat.zero_add, inv.on hz, rd_slice_lt hz])
    vc
    exact heard_msg ho e ⟨size_slice (by omega), by decide⟩ y1
  · vc
    have w := hc
    simp only [h_same, h_j_vouched, h_j_printed, hear_and, bit_eq_one, v2, and_assoc] at w
    rw [show disputeCall o cm dd pm fx (.show st sl) = .quiet from if_neg fun z => w z.2]
    exact heard_no _ hc (by simp only [h_same, h_j_vouched, h_j_printed, hear_and]; exact bit_le)
end Threshold.JPf
