import CoordinatorProg.LineTextB
/-! The entry l_form. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Lot} {B : Ledger} {i : Place}

theorem fc_one {a : Vec} (h : a.size = 1) : a.toList = [rd a 0] := by rw [toList_eq_map h]; rfl
theorem form_core (T : Tied O o) {x : Option (Lot × Ledger)} {pub sec inp msg priv coins : Vec} {k : Nat} {w : Bool} (hx : Rep o x pub.toList)
    (ss : sec.size = 33554432) (bs : Bnd sec 256) (bi : Bnd inp 256) (hk : k < 256) (em : msg.toList = [k, w.toNat]) (bp : Bnd priv 256) (bc : Bnd coins 256) :
    l_form.Gives O [pub, sec, inp, msg, priv, coins] fun tr => ∃ s : Vec, tr = [.commit (pub.toList, s.toList),
      .reply [bit (∃ y, x = some y ∧ Unformed o y.1 y.2 (y.1.at k) w inp.toList priv.toList coins.toList)] []] := by
  have sm : msg.size = 2 := size_of_toList em
  have m0 : rd msg 0 = k := rd_of_toList em
  have m1 : rd msg 1 = w.toNat := rd_of_toList em
  have z1 : (Lang.zeros 1).toList = [0] := rfl
  cases x with
  | none =>
    have sp : pub.size = 262144 := by rw [← length_toList']; exact hx.1
    have bp : Bnd pub 256 := Pf.bnd_of_bytes rfl hx.2.1
    have p0 : rd pub 0 = 0 := by
      refine Eq.trans ?_ hx.2.2
      rw [← getD_toList]; cases pub.toList <;> rfl
    vc_start
    vc
    vc_split
    · vc
      exact ⟨sec, by rw [bit_neg nofun, z1]⟩
    · omega
  | some y =>
  obtain ⟨c, B⟩ := y
  replace hx : BRep c B pub := hx
  have f := hx.fine
  obtain ⟨sp, bb⟩ := hx.size
  obtain ⟨r0, r1, r2, -⟩ := hx.round
  obtain ⟨e1, -, -, -, e5, e6, -, -, -, -, -, lt, -⟩ := Pk.task_eq f.ok.2.1 f.ok.1
  have l : c.R.places.length = c.R.S.length + c.R.N.length := List.length_append
  have p71 : rd pub 71 = c.R.S.length := by rw [← hx.hd.1.par.2.2.2.2.2.2.1, rd_slice_lt (by omega)]
  have p72 : rd pub 72 = c.R.N.length := by rw [← hx.hd.1.par.2.2.2.2.2.2.2.1, rd_slice_lt (by omega)]
  have s0 : c.at 0 = c.R.S.headD 0 := by
    have := f.nums.2.2.1
    unfold Lot.at Par.places
    cases e : c.R.S with
    | nil => rw [e] at this; cases this
    | cons => rfl
  obtain ⟨V, hV⟩ : ∃ V : Prop, V ↔ Unformed o c B (c.at k) w inp.toList priv.toList coins.toList := ⟨_, Iff.rfl⟩
  rw [show bit (∃ y, some (c, B) = some y ∧ Unformed o y.1 y.2 (y.1.at k) w inp.toList priv.toList coins.toList) = bit V from
    Fm.bc ⟨fun ⟨_, e, z⟩ => by cases e; exact hV.2 z, fun z => ⟨_, rfl, hV.1 z⟩⟩]
  vc_start
  vc_step 2
  vc_split
  · vc
    suffices ¬ V from ⟨sec, by rw [bit_neg this, z1]⟩
    intro z
    obtain ⟨a, b, -⟩ := hV.1 z
    have : inp.size ≠ 0 := fun e => b (List.eq_nil_of_length_eq_zero (by rw [length_toList', e]))
    rw [Lot.at, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at a
    exact absurd (lt _ a) (by decide)
  vc_step 1
  vc_call head_spec O hx (by omega) (by simp)
  vc_call head_spec O hx (by omega) (by simp)
  rw [s0] at h_l_head
  obtain ⟨g, p10⟩ := h_l_head_0
  have hp := g.par
  have sh := hp.size; have bh := hp.bnd
  have p7 := hp.par.2.2.2.2.2.2.1
  have mS : c.at k ∈ c.R.S ↔ k < c.R.S.length := by rw [(Pk.pos_iff f.ok.2.1 f.ok.1 hp.me).1, e5, (bk_at f (by omega)).2]
  have ne : inp.toList ≠ [] := fun e => by have := congrArg List.length e; rw [length_toList'] at this; exact absurd this (by show ¬ _ = 0; omega)
  have tx := fun (e : w = false) h1 h2 h3 => text_spec O T (sx := sec) (a := inp) f g h_l_head.1.par h_l_head.1.round.1 h1 h2 h3 ss bs bi bp bc
  have hU := hV
  unfold Unformed at hV
  simp only [hp.me, ne, ne_eq, not_false_eq_true, true_and, length_toList'] at hV
  generalize c.at k = j at *
  have en : B.round = n := by omega
  rw [en] at hV
  vc_step 1
  vc_cut r = bit V
  · vc_split
    · have e := fc_one hc
      vc_split
      · obtain rfl : w = true := by cases w <;> first | rfl | (simp [m1] at hc)
        vc_call j_listed.spec O c.U c.hd hd _ hp f.ok.1
        vc_call among_spec O hp h_j_listed.2.1
        have := Nat.le_trans (Nat.le_of_eq h_l_among) fc_bit
        vc
        rw [hr, h_l_among, bnot]
        refine Fm.bc ?_
        rw [hV, if_pos rfl, (fc_listed f _).2, h_j_listed.2.2, e]
        exact not_congr (exists_congr fun u => by simp [and_assoc, Lot.R])
      obtain rfl : w = false := by cases w <;> first | rfl | (simp [m1] at hc)
      rw [if_neg (by decide), if_pos (by omega), e] at hV
      vc_split
      · vc_call j_listed.spec O c.U c.hd hd _ hp f.ok.1
        vc_call among_spec O hp h_j_listed.2.1
        have := Nat.le_trans (Nat.le_of_eq h_l_among) fc_bit
        vc
        rw [hr, h_l_among, bnot]
        refine Fm.bc ?_
        have q := h_j_listed.2.2.symm.trans (fc_listed (i := j) f _).1
        rw [hV]
        refine not_congr (exists_congr fun u => ?_)
        rw [show span c.R 0 _ = _ from q, Lot.Tags, mS]
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true]
        split
        · exact ⟨fun z => ⟨⟨by omega, z.2.1, .inr ⟨by omega, z.1⟩⟩, z.2.2⟩, fun z => ⟨(z.1.2.2.resolve_left fun y => by omega).2, z.1.2.1, z.2⟩⟩
        · exact ⟨fun z => ⟨⟨by omega, z.2.1, .inl ⟨by omega, z.1⟩⟩, z.2.2⟩, fun z => ⟨(z.1.2.2.resolve_right fun y => by omega).2, z.1.2.1, z.2⟩⟩
      · vc
        refine (bit_pos (hV.2 fun ⟨u, z, _⟩ => ?_)).symm
        rw [Lot.Tags, mS] at z
        simp only [List.mem_cons, List.not_mem_nil, or_false] at z
        omega
    vc_split
    · obtain rfl : w = false := by cases w <;> first | rfl | (simp [m1] at hc)
      rw [if_neg (by decide), if_neg (by omega)] at hV
      vc_split
      · vc
        rw [if_pos (by omega)] at hV
        exact Fm.bc hV.symm
      vc_split
      · vc_call tx rfl (by omega) (fun _ => mS.2 (by omega)) (by omega)
        vc
        exact h_l_text.trans (Fm.bc hU.symm)
      · vc
        rw [if_neg (by omega), if_pos (by rw [mS]; omega)] at hV
        exact (bit_pos (hV.2 trivial)).symm
    · obtain rfl : w = true := by cases w <;> first | rfl | (simp [m1] at hc)
      vc
      refine (bit_pos (hV.2 ?_)).symm
      rw [if_pos rfl]
      rintro ⟨u, -, z⟩
      exact hc_1 (size_of_toList z)
  have : r ≤ 1 := hcut ▸ fc_bit
  vc
  exact ⟨sec, by rw [Fm.one_list (by simp), hcut]⟩
omit O in
theorem line_form : ∀ O o, Tied O o → ∀ x (z : Store) a k (h : Bool) t b, Rep o x z.1 → z.2.length = 2 ^ 25 → IsBytes z.2 → IsBytes a → k < 256 → IsBytes t → IsBytes b →
    Out.Did z (marks O l_form [z.1, z.2, a, [k, h.toNat], t, b]) [bit (∃ y, x = some y ∧ Unformed o y.1 y.2 (y.1.at k) h a t b)] (·.1 = z.1) := by
  intro O o T x z a k h t b hx l b1 b2 hk b3 b4
  obtain ⟨s, e⟩ := Proc.Gives.marks (ins := [z.1, z.2, a, [k, h.toNat], t, b]) rfl
    (form_core O T (pub := z.1.toArray) (sec := z.2.toArray) (inp := a.toArray) (msg := #[k, h.toNat]) (priv := t.toArray) (coins := b.toArray) hx l
      (Bnd.toArray (by decide) b1) (Bnd.toArray (by decide) b2) hk rfl (Bnd.toArray (by decide) b3) (Bnd.toArray (by decide) b4))
  rw [e]
  exact bk_did rfl
end Threshold.JPf.Ln
