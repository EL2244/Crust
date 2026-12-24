import Refine.Gyre.Proof.LeadBase
/-! # coordinator.rs: a request to sign that too few members echoed is struck -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre _root_.Gyre.Engine
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [gyre.Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead} {a : Slice (U32 × Str)}

/-- A batch that waits for a message. -/
theorem Open.waits (h : Open O d) (hm : d.mode ≠ .dealing) (h3 : 3 ≤ d.log.length) {S A L : Prop} (hS : ¬ S) (hA : ¬ A) : Tidy O d S A L :=
  ⟨h.toFirm, fun _ => ⟨h.noGifts, h.tagged, fun e => by omega, ⟨fun e => absurd e hm, fun _ => h.tested hm⟩, fun s => absurd s hS,
    fun s => absurd s hA, fun _ => h3, fun e => absurd h.side e⟩⟩
def strikeStep (d : Party.Lead) (i : ℕ) : Party.Lead := let k := d.place i
  if d.sent.getD k 0 = d.log.length then
    { d with sent := d.sent.set k (d.log.length - 1), behind := d.behind.set k (d.behind.getD k false || i ∉ d.lacking) } else d
def Stays (d : Party.Lead) (i : ℕ) : Bool := ¬ d.behind.getD (d.place i) false ∧ ¬ d.book.lied.getD (i - 1) false
theorem strike_eq (d : Party.Lead) : d.strike = let x := d.members.foldl strikeStep d
    if (x.members.filter (Stays x)).length < x.task.who.T then x.fail
    else (.declined, { x with log := x.log.dropLast, view := x.idle.1, plan := x.idle.2 }) := rfl
/-- Only the counts of messages sent and the marks of those behind have changed. -/
def Struck (d x : Party.Lead) : Prop := x = { d with sent := x.sent, behind := x.behind } ∧ x.sent.length = d.sent.length ∧
  x.behind.length = d.behind.length
theorem Struck.step {x : Party.Lead} (h : Struck d x) (i : ℕ) : Struck d (strikeStep x i) := by
  unfold strikeStep
  dsimp only
  split
  · exact ⟨by rw [h.1], List.length_set.trans h.2.1, List.length_set.trans h.2.2⟩
  · exact h
theorem stays_step {i j : ℕ} (hi : i ∈ d.batch.listed) (ne : j ≠ i) :
    Stays (strikeStep d i) j = Stays d j := by
  unfold strikeStep
  dsimp only
  split
  · have : d.place i ≠ d.place j := fun e => ne ((List.idxOf_inj hi).1 e).symm
    unfold Stays
    simp only [show ∀ s b k, Party.Lead.place { d with sent := s, behind := b } k = d.place k from fun _ _ _ => rfl, List.getD_eq_getElem?_getD,
      List.getElem?_set_ne this]
  · rfl
theorem Struck.opens {x : Party.Lead} (h : Struck d x) (ho : Open O d) : Open O x := by
  rw [h.1]
  exact { ho with toFirm := { ho.toFirm with sent := h.2.1.trans ho.sent, behind := h.2.2.trans ho.behind } }
/-- The counts, the marks and the number of members that stay, after the members l. -/
def Striking (d : Party.Lead) (l : List ℕ) (s : alloc.vec.Vec Usize × alloc.vec.Vec Bool × Usize) : Prop :=
  Struck d (l.foldl strikeStep d) ∧ nats s.1.val = (l.foldl strikeStep d).sent ∧ s.2.1.val = (l.foldl strikeStep d).behind ∧
  s.2.2.val = (l.filter (Stays (l.foldl strikeStep d))).length
theorem strike_done (h : Takes O c d a) (hs : c.stage = .EchoUse) (hk : c.task.kind = .Sign) (hp : (core c).Idle { node d with plan := d.idle.2 }) :
    Coordinator.strike c ⦃ e c' => Done O d.strike e c' ⦄ := by
  have hi := h.is; have hf := h.starts.toFirm
  obtain ⟨l3, l4⟩ := h.starts.asked ⟨hs, hk⟩
  have hm : d.mode ≠ .dealing := by rw [← hi.mode, hs]; nofun
  have big := @usize_big
  have few := hf.small
  have lm := hi.count
  unfold Coordinator.strike Coordinator.strike_loop
  refine spec_bind (index_loop _ (fun k s => Striking d (d.members.take k) s) (fun r : coordinator.Book × deal.Shape × alloc.vec.Vec Usize ×
    alloc.vec.Vec Bool × Usize => r.1 = c.book ∧ r.2.1 = c.shape ∧ Striking d d.members r.2.2) _ _ _ (by simp)
    ⟨⟨rfl, rfl, rfl⟩, hi.sent, hi.behind, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨sent, behind, left⟩ hk e ⟨s1, s2, s3, s4⟩
    have hk' : k.val < c.members.val.length := by simpa using hk
    have hk : k.val < d.members.length := lm ▸ hk'
    have ep : c.members.val[k.val].val = d.members[k.val] := by simp [← hi.members, nats]
    have lst := hf.members.2 _ (List.getElem_mem hk)
    have nd := hf.members.nodup.sublist (List.take_sublist (k.val + 1) _)
    have le : left.val ≤ k.val := s4 ▸ (List.length_filter_le ..).trans (List.length_take_le ..)
    unfold Striking
    rw [take_succ_getElem _ hk] at nd ⊢
    rw [List.foldl_concat, List.filter_append]
    generalize List.foldl strikeStep d _ = x at s1 s2 s3 s4
    rw [← ep] at lst nd ⊢
    generalize eq : c.members.val[k.val] = p at lst nd
    have xb : x.batch = d.batch := by rw [s1.1]
    rw [List.filter_congr fun j hj => stays_step (d := x) (xb ▸ lst) fun q => (List.nodup_append.1 nd).2.2 _ hj _ (List.mem_singleton.2 rfl) q]
    dsimp only at s2 s3 s4
    have pl := hf.place lst
    have ex : x.place p.val = d.place p.val := by unfold Party.Lead.place; rw [xb]
    have l1 : sent.val.length = d.batch.listed.length := by rw [← nats_length, s2, s1.2.1, hf.sent]
    have l2 : behind.val.length = d.batch.listed.length := by rw [s3, s1.2.2, hf.behind]
    simp only [Coordinator.strike_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_get _ _ hk') fun p1 e1 => spec_bind (vec_get _ _ hk') fun p2 e2 => ?_
    rw [eq] at e1 e2
    subst e1 e2
    refine spec_bind (place_listed hi.batch hf _) fun i ei => spec_bind (vec_get _ _ (by omega)) fun n en => ?_
    have en' : n.val = x.sent.getD (x.place p2.val) 0 := by rw [← s2, ex, ← ei, nats_at _ (by omega), en]
    have xl : x.log = d.log := by rw [s1.1]
    refine spec_bind (Pₘ := fun r => nats r.1.val = (strikeStep x p2.val).sent ∧ r.2.1.val = (strikeStep x p2.val).behind ∧ r.2.2 = it') ?_ ?_
    · unfold strikeStep
      dsimp only
      split
      · rename_i z
        have z : n.val = d.log.length := by rw [z, ← hi.length]; simp
        rw [if_pos (by rw [← en', xl, z])]
        refine spec_bind (vec_set _ i (by omega)) ?_
        rintro ⟨n1, back⟩ ⟨e3, hb⟩
        simp only [Std.uncurry_apply_pair]
        rw [← en] at e3
        subst e3
        refine spec_bind (Pₘ := fun n2 : Usize => n2.val = n1.val - 1) (by step*) fun n2 e4 => ?_
        refine spec_bind (vec_getD _ i false (by omega)) fun b eb => spec_bind (Pₘ := fun r => r.1 = back n2 ∧
          r.2 = (x.behind.getD (x.place p2.val) false || decide (p2.val ∉ x.lacking))) ?_ ?_
        · rw [ex, ← ei, ← s3, ← eb]
          split
          · rename_i q; exact (spec_ok _).2 ⟨rfl, by rw [q]; rfl⟩
          · rename_i q
            refine spec_bind (place_absent _ _) fun j ⟨hj, _⟩ => (spec_ok _).2 ⟨rfl, ?_⟩
            rw [deref_val, hi.lacking] at hj
            simp only [Bool.eq_false_iff.2 q, Bool.false_or, show x.lacking = d.lacking by rw [s1.1], ← hj]
            simp [UScalar.eq_equiv]
        rintro ⟨_, b2⟩ ⟨rfl, e5⟩
        refine spec_bind (vec_set _ i (by omega)) ?_
        rintro ⟨_, back1⟩ ⟨-, hb1⟩
        refine (spec_ok _).2 ⟨?_, by dsimp only at e5 ⊢; rw [hb1, s3, e5, ex, ei], rfl⟩
        dsimp only
        rw [hb, ← s2, ex, ← ei, xl, ← z, ← show n2.val = n1.val - 1 from e4]
        simp [nats]
      · rename_i z
        rw [if_neg fun q => z (UScalar.eq_of_val_eq (by rw [en', q, xl, ← hi.length]; simp))]
        exact (spec_ok _).2 ⟨s2, s3, rfl⟩
    rintro ⟨v5, v6, _⟩ ⟨q1, q2, rfl⟩
    have s5 := s1.step p2.val
    generalize strikeStep x p2.val = y at q1 q2 s5
    have ey : y.place p2.val = i.val := by rw [ei, s5.1]; rfl
    have yl : y.book.lied = c.book.lied.val := by rw [s5.1]; exact hi.lied.symm
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (vec_getD _ i false (by rw [q2, s5.2.2, hf.behind]; omega)) fun b eb => ?_
    rw [q2, ← ey] at eb
    have st : Stays y p2.val = (!b && !y.book.lied.getD (p2.val - 1) false) := by rw [eb]; simp [Stays]
    split
    · rename_i q
      exact (spec_ok _).2 ⟨_, rfl, s5, q1, q2, by rw [List.filter_singleton, st, q]; simpa using s4⟩
    rename_i q
    refine less_one _ (hf.entry lst).1 fun j ej => spec_bind (vec_getD _ j false (by rw [hi.lied, ej]; exact (hf.lied lst).1)) fun b2 eb2 => ?_
    rw [← yl, ej] at eb2
    rw [← eb2, Bool.eq_false_iff.2 q] at st
    split
    · rename_i q'
      exact (spec_ok _).2 ⟨_, rfl, s5, q1, q2, by rw [List.filter_singleton, st, q']; simpa using s4⟩
    rename_i q'
    refine spec_bind (Pₘ := fun l' : Usize => l'.val = left.val + 1) (by step*) fun l' el => (spec_ok _).2 ⟨_, rfl, s5, q1, q2, ?_⟩
    rw [List.filter_singleton, st, Bool.eq_false_iff.2 q']
    simpa [el] using s4
  · rintro it it' ⟨sent, behind, left⟩ e hs
    simp only [Coordinator.strike_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by rwa [List.take_of_length_le (by simp [lm])] at hs⟩
  rintro ⟨_, _, sent, behind, left⟩ ⟨rfl, rfl, s1, s2, s3, s4⟩
  rw [strike_eq]
  dsimp only at s2 s3 s4 ⊢
  generalize List.foldl strikeStep d _ = x at s1 s2 s3 s4
  have ho := s1.opens h.starts.toOpen
  obtain ⟨ex, -⟩ := s1
  generalize x.sent = u at ex s2
  generalize x.behind = w at ex s3
  subst ex
  have i1 : Mirrors { c with sent := sent, behind := behind } { d with sent := u, behind := w } := { hi with sent := s2, behind := s3 }
  simp only [Std.uncurry_apply_pair]
  rw [← s4, ← hi.T]
  split
  · rw [if_pos (by scalar_tac)]
    exact fail_done i1 ho.toFirm
  rw [if_neg (by scalar_tac)]
  refine spec_bind (alloc.vec.Vec.pop_spec _ _) ?_
  rintro ⟨_, v⟩ ⟨-, hv⟩
  have get {i : ℕ} (hi : i + 1 < d.log.length) : d.log.dropLast[i]? = d.log[i]? := by rw [List.getElem?_dropLast, if_pos (by omega)]
  have ht := ho.tested hm
  have o2 : Open O { d with sent := u, behind := w, log := d.log.dropLast, view := d.idle.1, plan := d.idle.2 } := { ho.toFirm with
    log := fun e he => ho.log e (List.dropLast_subset _ he), start := by rw [get (by omega)]; exact ho.start
    side := ho.side, noGifts := ho.noGifts, tagged := by unfold Tagged; rw [get l4]; exact ho.tagged
    stage := ⟨fun e => absurd e hm, fun _ => ⟨by simp; omega, ht.2⟩⟩ }
  exact (spec_ok _).2 ⟨trivial, { i1 with log := by rw [hv, List.map_dropLast, hi.log], view := hi.idle, mode := by rw [← hi.mode, hs]; rfl },
    o2.waits hm (by simp; omega) (by simp [Summing]) (by simp [Asking]), hp⟩
end Refine.Gyre
