import Nunatak.Engine.Proof.Wire.Pad
/-! # What the tables hold of the links between honest signers

Each body sent has its name, MAC and pad in the tables, and its bytes among those shown. Each MAC in the table is under a key
of the forger, or is that of a body sent, or was tested by a run that then failed. So bytes other than those sent meet a MAC
that nobody has called. -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
open scoped ENNReal
variable {F : Field₂} {M : EtaMac} {L : ℕ} (C : Code F M L) (c : Corruption) {Fpr : PairKey → Sid → Seed F M}
  {keys : Party → PairKey}

/-- The bytes of body `n` of a link. -/
def plainAt (v : View F) (n : ℕ) (hn : n < v.mine.length) : Bytes := C.enc v.plan v.me (placeAfter (v.mine.take n)) v.mine[n]
/-- Body `n` of the link was sent with the name, MAC and pad that the tables hold. -/
def SentAt (st : RandState F M) (S : Shown) (TP : PadTab L) (TH : HashTab) (v : View F) (n : ℕ) (hn : n < v.mine.length) : Prop :=
  ∃ nm t P, TH (.name v.sid (C.transcript (before v n))) = some nm ∧
    TH (.mac (xk st v) v.me (C.transcript (before v n) ++ plainAt C v n hn)) = some t ∧
    TP (v.plan.roles 0, nm, v.me, toIndex n) = some P ∧ S (v.sid, v.me, n) = some (addPad (plainAt C v n hn ++ List.ofFn t) P)
/-- Where a MAC in the table comes from. -/
def MacOk (z : RState F M) (st : RandState F M) (k : B32) (i : Signer) (x : Bytes) : Prop :=
  k ∈ z.forgerKeys ∨
  (∃ r v n hn, vw z r = some v ∧ ¬ Foe c v ∧ xk st v = k ∧ v.me = i ∧ x = C.transcript (before v n) ++ plainAt C v n hn) ∨
  (∃ r v, vw z r = some v ∧ ¬ Foe c v ∧ xk st v = k ∧ v.me = 1 - i ∧ v.live = false)
structure Link (z : RState F M) (st : RandState F M) (S : Shown) (TP : PadTab L) (TH : HashTab) : Prop where
  sent : ∀ r v n hn, vw z r = some v → ¬ Foe c v → SentAt C st S TP TH v n hn
  shown : ∀ sd i n, S (sd, i, n) ≠ none → ∃ r v, vw z r = some v ∧ ¬ Foe c v ∧ v.sid = sd ∧ v.me = i ∧ n < v.mine.length
  macs : ∀ k i x, TH (.mac k i x) ≠ none → MacOk C c z st k i x
variable {C c} {z z' : RState F M} {st st' : RandState F M} {S S' : Shown} {TP TP' : PadTab L} {TH TH' : HashTab}
theorem Later.plainAt {v v' : View F} (h : Later v v') {n : ℕ} (hn : n < v.mine.length) :
    plainAt C v' n (hn.trans_le h.mine.length_le) = plainAt C v n hn := by
  have a : v'.mine.take n = v.mine.take n := by rw [List.prefix_iff_eq_take.1 h.mine, List.take_take, Nat.min_eq_left hn.le]
  simp only [Wire.plainAt, h.plan, h.me, a, ← h.mine.getElem hn]
theorem Good.before (g : Good C c Fpr keys z st) {r v v'} (h : vw z r = some v) (lt : Later v v') {n : ℕ} (hn : n < v.mine.length) :
    before v' n = before v n := lt.before hn.le (by have := g.le h; omega)
theorem MacOk.next (g : Good C c Fpr keys z st) (l : z.slips = []) {i out} (stp : Stepped C c Fpr keys z st z' st' i out) {k j x}
    (h : MacOk C c z st k j x) : MacOk C c z' st' k j x := by
  rcases h with h | ⟨r, v, n, hn, h, nf, e1, e2, e3⟩ | ⟨r, v, h, nf, e1, e2, e3⟩
  · exact .inl (stp.forger h)
  · obtain ⟨v', h', lt⟩ := stp.moved.fwd r v h
    exact .inr (.inl ⟨r, v', n, hn.trans_le lt.mine.length_le, h', mt lt.foe.1 nf, (g.xk_later l h nf lt stp.grows).trans e1,
      lt.me.trans e2, by rw [lt.plainAt hn, g.before h lt hn, e3]⟩)
  · obtain ⟨v', h', lt⟩ := stp.moved.fwd r v h
    exact .inr (.inr ⟨r, v', h', mt lt.foe.1 nf, (g.xk_later l h nf lt stp.grows).trans e1, lt.me.trans e2,
      by simpa [e3] using lt.live⟩)
theorem Link.next (k : Link C c z st S TP TH) (g : Good C c Fpr keys z st) {i out} (stp : Stepped C c Fpr keys z st z' st' i out)
    (l : z'.slips = []) (hP : Holds TP TP') (hH : Holds TH TH')
    (hs : ∀ v n hn, vw z' i = some v → ¬ Foe c v → out → n + 1 = v.mine.length → SentAt C st' S' TP' TH' v n hn)
    (hS : ∀ key, S' key = S key ∨ ∃ v, vw z' i = some v ∧ ¬ Foe c v ∧ out ∧ key.1 = v.sid ∧ key.2.1 = v.me ∧ key.2.2 + 1 = v.mine.length)
    (hM : ∀ k j x, TH' (.mac k j x) ≠ none → TH (.mac k j x) ≠ none ∨ MacOk C c z' st' k j x) : Link C c z' st' S' TP' TH' := by
  have l0 := stp.live l
  refine ⟨fun r v' n hn h nf => ?_, fun sd j n e => ?_, fun k' j x e => (hM k' j x e).elim (fun e => (k.macs _ _ _ e).next g l0 stp) id⟩
  · rcases stp.moved.bwd r v' h n hn with ⟨v, h0, hn0⟩ | ⟨rfl, o, e⟩
    swap; · exact hs v' n hn h nf o e
    obtain ⟨v'', h'', lt⟩ := stp.moved.fwd r v h0
    rw [h] at h''; cases h''
    have nf0 : ¬ Foe c v := mt lt.foe.2 nf
    obtain ⟨nm, t, P, a1, a2, a3, a4⟩ := k.sent r v n hn0 h0 nf0
    refine ⟨nm, t, P, ?_⟩
    rw [lt.plainAt hn0, g.before h0 lt hn0, g.xk_later l0 h0 nf0 lt stp.grows, lt.sid, lt.me, lt.plan]
    refine ⟨hH _ _ a1, hH _ _ a2, hP _ _ a3, ?_⟩
    rcases hS (v.sid, v.me, n) with q | ⟨w, hw, -, o, q1, q2, q3⟩
    · rw [q, a4]
    · have := (stp.good.vw_one l h hw (lt.sid.trans q1)).2 (lt.me.trans q2)
      subst this
      obtain ⟨w', hw', -, -, q4, -⟩ := stp.moved.new o
      rw [hw] at hw'; cases hw'
      have := q4 v h0; dsimp only at q3; omega
  · rcases hS (sd, j, n) with q | ⟨w, hw, nf, -, q1, q2, q3⟩
    · obtain ⟨r, v, h, nf, a1, a2, a3⟩ := k.shown sd j n (q ▸ e)
      obtain ⟨v', h', lt⟩ := stp.moved.fwd r v h
      exact ⟨r, v', h', mt lt.foe.1 nf, lt.sid.trans a1, lt.me.trans a2, a3.trans_le lt.mine.length_le⟩
    · exact ⟨i, w, hw, nf, q1.symm, q2.symm, by dsimp only at q3; omega⟩
/-- A step in which no honest link sends. -/
theorem Link.quiet (k : Link C c z st S TP TH) (g : Good C c Fpr keys z st) {i} (stp : Stepped C c Fpr keys z st z' st' i False)
    (l : z'.slips = []) (hP : Holds TP TP') (hH : Holds TH TH')
    (hM : ∀ k j x, TH' (.mac k j x) ≠ none → TH (.mac k j x) ≠ none ∨ MacOk C c z' st' k j x) : Link C c z' st' S TP' TH' :=
  k.next g stp l hP hH (fun _ _ _ _ _ => False.elim) (fun _ => .inl rfl) hM
theorem me_add (i : Signer) : i.val + (1 - i).val = 1 := by revert i; decide

section Pair
variable (g : Good C c Fpr keys z st) (l : z.slips = []) {i r : ℕ} {v v' : View F} (h : vw z i = some v) (h' : vw z r = some v')
  (nf : ¬ Foe c v) (nf' : ¬ Foe c v') (sid : v'.sid = v.sid) (me : v'.me = 1 - v.me)
include g l h h' nf nf' sid me
theorem pair_mirror (gs : v'.gs = v.gs) (hj : v.theirs.length < v'.mine.length) :
    C.transcript (before v' v.theirs.length) = C.transcript v ∧ v'.mine.take v.theirs.length = v.theirs := by
  have p1 := g.vw_bodies l h nf h' sid me
  have p2 := g.vw_bodies l h' nf' h sid.symm (by rw [me, sub_sub_cancel])
  have a := g.le h; have b := g.le h'; have q := me_add v.me; have := p2.length_le
  rw [← me] at q
  have e := (List.prefix_iff_eq_take.1 p1).symm
  refine ⟨transcript_mirror C (g.vw_one l h' h sid).1 me gs e ?_, e⟩
  show v'.theirs.take _ = _
  rw [List.take_of_length_le (by omega)]
  exact p2.eq_of_length (by omega)
/-- A MAC of a body sent by the other signer, met at the receiver's transcript, is that of the body due there. -/
theorem pair_mac {n : ℕ} {hn : n < v'.mine.length} {x : Bytes} (hx : x ≠ [])
    (e : C.transcript v ++ x = C.transcript (before v' n) ++ plainAt C v' n hn) :
    v'.gs = v.gs ∧ n = v.theirs.length ∧ x = plainAt C v' n hn := by
  have gs : v'.gs = v.gs := (gs_of_append C e).symm
  have p1 := g.vw_bodies l h nf h' sid me
  have p2 := g.vw_bodies l h' nf' h sid.symm (by rw [me, sub_sub_cancel])
  have pl := (g.vw_one l h' h sid).1
  have a := g.le h; have b := g.le h'; have := me_add v.me; have := p2.length_le
  have hj : n = v.theirs.length := by
    by_contra ne
    have lt : n + 1 ≤ v.theirs.length := by rw [← me] at *; omega
    have e1 := congrArg List.length e
    have s1 := size_take_succ C v'.plan v'.me v'.mine hn
    have s2 : C.size v'.plan v'.me (v'.mine.take (n + 1)) ≤ C.size v'.plan v'.me v.theirs :=
      size_mono C _ _ (by rw [List.prefix_iff_eq_take.1 p1]; exact List.take_prefix_take_left lt)
    have s3 : C.size v'.plan (1 - v'.me) (v'.theirs.take (n + v'.me.val)) ≤ C.size v'.plan (1 - v'.me) v.mine :=
      size_mono C _ _ ((List.take_prefix _ _).trans p2)
    have := List.length_pos_of_ne_nil hx
    simp only [List.length_append, length_transcript, before, plainAt] at e1
    rw [← pl, ← me, show v.me = 1 - v'.me by rw [me, sub_sub_cancel]] at e1
    omega
  subst hj
  rw [(pair_mirror g l h h' nf nf' sid me gs hn).1] at e
  exact ⟨gs, rfl, List.append_cancel_left e⟩
end Pair
end Nunatak.Engine.Wire
