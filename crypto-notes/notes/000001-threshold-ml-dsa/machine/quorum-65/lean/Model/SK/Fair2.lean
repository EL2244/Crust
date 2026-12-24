import Model.SK.Fair1
namespace E2E.SK.F
open MM Classical Skel E2E.RO
variable {K : Kem1} {m : Prop}

theorem sorted_len {l : List (Fin 128)} (h : l.Pairwise (· < ·)) : l.length ≤ 128 := by
  have := List.Nodup.length_le_of_subset (show l.Nodup from h.imp fun x => Fin.ne_of_lt x) (l₂ := List.finRange 128)
    fun x _ => List.mem_finRange x
  simpa using this
theorem parties_len (c : Cmt) : c.parties.length ≤ 128 := by
  have := List.length_filter_le (fun i : Fin 128 => decide (i.val < c.N)) (List.finRange 128)
  simpa [Cmt.parties] using this
theorem filter_ne_lt {l : List Id} {i : Id} (h : i ∈ l) : (l.filter (· ≠ i)).length < l.length :=
  List.length_filter_lt_length_iff_exists.2 ⟨i, h, by simp⟩
theorem D_sub (R : Par) : R.D ⊆ R.S := by
  unfold Par.D; split
  · exact List.Subset.refl _
  · exact List.take_subset _ _
theorem D_len (R : Par) : R.D.length ≤ R.S.length := by
  unfold Par.D; split
  · exact Nat.le_refl _
  · simp; omega
theorem S_sub (R : Par) : R.S ⊆ R.places := List.subset_append_left _ _
theorem N_sub (R : Par) : R.N ⊆ R.places := List.subset_append_right _ _

theorem lst_cases {R : Par} {r : Nat} {nm snd rcv len} (h : R.lst r = some ⟨some nm, snd, rcv, len⟩) :
    (snd = R.places ∨ snd = R.S) ∧ (rcv = R.places ∨ rcv = R.S ∨ rcv = R.N) := by
  unfold Par.lst Par.lstP at h
  repeat' split at h
  all_goals first | (cases h; simp) | cases h
theorem newTags_spec (R : Par) (J : Join) (i : Id) (tr : List Reply) (x : Msg) :
    (R.newTags J i tr x).length ≤ R.places.length ∧ ∀ g ∈ R.newTags J i tr x, g.j ∈ R.places ∧ g.j ≠ i := by
  unfold Par.newTags
  split
  · next nm snd rcv len e =>
    have c := (lst_cases e).2
    have l1 : rcv.length ≤ R.places.length := by
      rcases c with c | c | c <;> rw [c] <;> simp [Par.places]
    have l2 : rcv ⊆ R.places := by
      rcases c with c | c | c <;> rw [c]
      · exact List.Subset.refl _
      · exact S_sub R
      · exact N_sub R
    split
    · refine ⟨by rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) l1, fun g hg => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
      have := List.mem_filter.1 hj
      exact ⟨l2 this.1, (of_decide_eq_true this.2).1⟩
    · exact ⟨Nat.zero_le _, fun _ x => nomatch x⟩
  · exact ⟨Nat.zero_le _, fun _ x => nomatch x⟩

attribute [local irreducible] Par.send Par.newTags Par.out Par.conv in
theorem emit_spec (R : Par) (ω : Om) (t : RunSt) (J : Join) (i : Id) (tr : List Reply) :
    (∀ y, (R.emit ω t J i tr).1 = .msg y → ∃ J' v key, y = R.send v key i tr ∧
      (R.emit ω t J i tr).2.tags = R.newTags J' i tr y ++ t.tags) ∧
    ∀ o cs f, (R.emit ω t J i tr).1 = .pass o cs f → R.keeps i ∧ vl f ≤ 5804 := by
  unfold Par.emit
  dsimp only
  split
  · next c => exact ⟨fun _ e => (nomatch e), fun _ _ _ e => by cases e; exact ⟨c.2, conv_le _ _ _ _⟩⟩
  · exact ⟨fun _ e => by cases e; exact ⟨_, _, _, rfl, rfl⟩, fun _ _ _ e => (nomatch e)⟩
attribute [local irreducible] Par.emit in
theorem step_cases (R : Par) (ω : Om) (t : RunSt) (i : Id) (x : Reply) :
    (∃ t', R.step ω t (.reply i x) = (.quiet, t')) ∨ (∃ j t', R.step ω t (.reply i x) = (.complaint j, t')) ∨
      ∃ J, R.step ω t (.reply i x) = R.emit ω t J i (t.tr i ++ [x]) := by
  simp only [Par.step]
  repeat' split
  all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, _, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩)
attribute [local irreducible] Par.send Par.newTags Par.emit Par.step in
theorem step_reply (R : Par) (ω : Om) (t : RunSt) (i : Id) (x : Reply) :
    (∀ y, (R.step ω t (.reply i x)).1 = .msg y → ∃ J v key tr, tr ≠ [] ∧ y = R.send v key i tr ∧
      (R.step ω t (.reply i x)).2.tags = R.newTags J i tr y ++ t.tags) ∧
    ∀ o cs f, (R.step ω t (.reply i x)).1 = .pass o cs f → R.keeps i ∧ vl f ≤ 5804 := by
  rcases step_cases R ω t i x with ⟨t', e⟩ | ⟨j, t', e⟩ | ⟨J, e⟩ <;> rw [e]
  · refine ⟨fun _ z => ?_, fun _ _ _ z => ?_⟩ <;> (dsimp only at z; cases z)
  · refine ⟨fun _ z => ?_, fun _ _ _ z => ?_⟩ <;> (dsimp only at z; cases z)
  · exact ⟨fun y z => let ⟨J', v, key, a, b⟩ := (emit_spec R ω t J i _).1 y z; ⟨J', v, key, _, by simp, a, b⟩, (emit_spec R ω t J i _).2⟩

structure Shape (U : Setup) (p : Party) (hd : Head) (i : Id) : Prop where
  len : hd.S.length ≤ 128
  T : (U.com hd.desc).T ≤ hd.W.length
  sorted : hd.S.Pairwise (· < ·)
  K : hd.K ≤ 32
  Kb : hd.kind = .batch → hd.K = 32
  mem : i ∈ (U.par hd).places
  kg : hd.kind = .keygen → p.1 = hd.desc ∧ hd.S = (U.com hd.desc).parties ∧ i = oldId p.2
  new : hd.kind = .reshare → i ∉ (U.par hd).S → p.1 = hd.newDesc ∧ i = newId p.2
theorem Shape.S_len {U p hd i} (h : Shape U p hd i) : (U.par hd).S.length ≤ 128 := by
  show (hd.W.map oldId).length ≤ _; rw [List.length_map]; exact Nat.le_trans (W_prefix hd).length_le h.len
theorem Shape.N_len {U p hd i} (h : Shape U p hd i) : (U.par hd).N.length ≤ 128 := by
  show (ite _ _ _ : List Id).length ≤ _
  split
  · rw [List.length_map]; exact parties_len _
  · have := h.len; rw [List.length_map, List.length_drop]; omega
theorem Shape.places_len {U p hd i} (h : Shape U p hd i) : (U.par hd).places.length ≤ 256 := by
  have := h.S_len; have := h.N_len
  unfold Par.places; rw [List.length_append]; omega
theorem Shape.others_len {U p hd i} (h : Shape U p hd i) : ((U.par hd).places.filter (· ≠ i)).length ≤ 255 := by
  have := filter_ne_lt h.mem; have := h.places_len; omega
theorem Shape.partners {U p hd i} (h : Shape U p hd i) :
    (partners (U.par hd) i).length ≤ 255 ∧ ∀ j ∈ partners (U.par hd) i, j ∈ (U.par hd).places ∧ j ≠ i := by
  unfold RO.partners
  refine ⟨?_, fun j hj => ?_⟩
  · split
    · exact h.others_len
    · have := List.length_filter_le (fun j => decide (j ≠ i)) (U.par hd).D
      have := D_len (U.par hd); have := h.S_len; omega
  · have := List.mem_filter.1 hj
    refine ⟨?_, of_decide_eq_true this.2⟩
    have a := this.1
    split at a
    · exact a
    · exact S_sub _ (D_sub _ a)
theorem Shape.keyPlaces {U p hd i} (h : Shape U p hd i) :
    (keyPlaces (U.par hd) i).length ≤ 255 ∧ ∀ j ∈ keyPlaces (U.par hd) i, j ≠ i := by
  unfold RO.keyPlaces
  split
  · exact ⟨Nat.zero_le _, fun _ x => nomatch x⟩
  · have := List.length_filter_le (fun j => decide (j ≠ i)) (U.par hd).S
    have := h.S_len
    exact ⟨by omega, fun j hj => of_decide_eq_true (List.mem_filter.1 hj).2⟩
  · next k =>
    split
    · next c =>
      have := h.N_len
      refine ⟨by omega, fun j hj e => ?_⟩
      obtain ⟨a, _, ea⟩ := List.mem_map.1 (S_old U hd c)
      rw [show (U.par hd).N = (U.com hd.newDesc).parties.map newId from if_pos k] at hj
      obtain ⟨b, _, eb⟩ := List.mem_map.1 hj
      have : (newId b).val = (oldId a).val := by rw [eb, ea, e]
      simp only [newId, oldId] at this; omega
    · exact ⟨h.others_len, fun j hj => of_decide_eq_true (List.mem_filter.1 hj).2⟩

theorem Shape.small {U p hd i} (h : Shape U p hd i) : Small (U.par hd) := by
  have a := (U.fit hd.desc).1; have t := h.T
  refine ⟨?_, ?_, h.S_len, h.N_len, h.Kb, fun b => ?_⟩
  · show 1 ≤ ((U.com hd.desc).T - 1) / 2; omega
  · show 2 * (((U.com hd.desc).T - 1) / 2) + 1 ≤ (hd.W.map oldId).length; rw [List.length_map]; omega
  · rw [places_old U (by rw [show hd.kind = .batch from b]; exact fun e => nomatch e), List.length_map]; exact h.len

theorem Shape.nodup {U p hd i} (h : Shape U p hd i) : (U.par hd).places.Nodup := by
  have a : (hd.S.map oldId).Pairwise (· < ·) := List.pairwise_map.2 (h.sorted.imp fun x => x)
  by_cases k : hd.kind = .reshare
  · have eN : (U.par hd).N = (U.com hd.newDesc).parties.map newId := if_pos k
    have b : (U.par hd).N.Pairwise (· < ·) ∧ ∀ j ∈ (U.par hd).N, 128 ≤ j.val := by
      rw [eN]
      refine ⟨List.pairwise_map.2 (((List.pairwise_lt_finRange 128).sublist List.filter_sublist).imp fun x => ?_), fun j hj => ?_⟩
      · exact Nat.add_lt_add_left x 128
      · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hj; exact Nat.le_add_right _ _
    unfold Par.places
    rw [S_eq U (by rw [k]; exact fun e => nomatch e)]
    refine List.nodup_append.2 ⟨a.imp fun x => Fin.ne_of_lt x, b.1.imp fun x => Fin.ne_of_lt x, fun u hu w hw e => ?_⟩
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hu
    have := b.2 w hw; have := y.isLt
    rw [← e] at *; simp only [oldId] at *; omega
  · rw [places_old U k]; exact a.imp fun x => Fin.ne_of_lt x
structure Ring (U : Setup) (hd : Head) (i : Id) (G : List Id) : Prop where
  len : G.length ≤ 255
  nd : G.Nodup
  mem : ∀ j ∈ G, j ∈ (U.par hd).places ∧ j ≠ i
theorem Shape.ring {U p hd i} (h : Shape U p hd i) : Ring U hd i ((U.par hd).places.filter (· ≠ i)) :=
  ⟨h.others_len, h.nodup.filter _, fun _ x => ⟨(List.mem_filter.1 x).1, of_decide_eq_true (List.mem_filter.1 x).2⟩⟩
theorem Shape.peers {U p hd i} (h : Shape U p hd i) (r : Nat) : Ring U hd i (peers U hd i r) := by
  unfold RO.peers
  split
  · have := h.N_len; have := List.length_filter_le (fun j => decide (j ≠ i)) (U.par hd).N
    exact ⟨by omega, (List.nodup_append.1 h.nodup).2.1.filter _,
      fun _ x => ⟨N_sub _ (List.mem_filter.1 x).1, of_decide_eq_true (List.mem_filter.1 x).2⟩⟩
  · unfold listed
    split
    · have := h.S_len; have := List.length_filter_le (fun j => decide (j ≠ i)) (U.par hd).S
      exact ⟨by omega, (List.nodup_append.1 h.nodup).1.filter _,
        fun _ x => ⟨S_sub _ (List.mem_filter.1 x).1, of_decide_eq_true (List.mem_filter.1 x).2⟩⟩
    · exact h.ring
theorem Shape.ringS {U p hd i} (h : Shape U p hd i) : Ring U hd i ((U.par hd).S.filter (· ≠ i)) := by
  have := h.S_len; have := List.length_filter_le (fun j => decide (j ≠ i)) (U.par hd).S
  exact ⟨by omega, (List.nodup_append.1 h.nodup).1.filter _,
    fun _ x => ⟨S_sub _ (List.mem_filter.1 x).1, of_decide_eq_true (List.mem_filter.1 x).2⟩⟩
theorem Shape.mates {U p hd i} (h : Shape U p hd i) : Ring U hd i (mates U hd i) := h.ringS
theorem Shape.bound {U p hd i} (h : Shape U p hd i) (ms) : Ring U hd i (bound U hd i ms) :=
  ⟨Nat.le_trans (List.length_filter_le _ _) h.mates.len, h.mates.nd.filter _, fun j x => h.mates.mem j (List.mem_filter.1 x).1⟩
theorem Ring.nil {U hd i} : Ring U hd i [] := ⟨Nat.zero_le _, .nil, fun _ x => nomatch x⟩

structure PInv (m : Prop) (U : Setup) (h : BH K) (P : RProc K) : Prop where
  shape : Shape U P.p P.hd P.i
  cts : P.cts.length ≤ 255 ∧ (∀ x ∈ P.cts, x.1 ≠ P.i) ∧ ∀ j ∈ keyPlaces (U.par P.hd) P.i, ∃ x ∈ P.cts, x.1 = j
  own : ∀ x ∈ P.cts, Kd m h x.2.2 .out ∧ ∃ q, (q, .ct x.2.1 x.2.2) ∈ h
  sv : Kd m h P.sv .sv
  pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → (P.rid.isSome ∨ j ∉ keyPlaces (U.par P.hd) P.i) → Kd m h (P.pk j) .pair
  cs : P.cs.isSome → P.rid.isSome
  sk : P.rid.isSome → P.round ≠ 2 → Kd m h P.sk .sk
  round : P.rid.isSome ∨ P.round = 1
  rk : P.rk.length ≤ 255 ∧ ∀ x ∈ P.rk, Kd m h x.2 .run
  seeds : P.seeds.length ≤ 64 ∧ (∀ x ∈ P.seeds, Kd m h x .seed) ∧
    (P.rid.isSome → P.hd.kind = .batch → P.i ∈ (U.par P.hd).D → P.seeds.length = nPairs (U.par P.hd))
  psk : P.psk.length = P.phases.length ∧ (∀ x ∈ P.psk, Kd m h x .sk) ∧ (P.phases.length ≠ 0 → P.rid.isSome)
  bat : ∀ φ ∈ P.phases, P.hd.kind = .batch ∧ φ.I.length ≤ 4
def DInv (m : Prop) (U : Setup) (h : BH K) (p : Party) (d : RDisk) : Prop :=
  ∀ j ∈ (U.com p.1).parties, j ≠ p.2 → Kd m h (d.pk (oldId j)) .pair
structure WInv (m : Prop) (U : Setup) (h : BH K) (s : RWorld K) : Prop where
  procs : ∀ P ∈ s.procs, PInv m U h P
  disk : ∀ p, ∀ d ∈ s.disk p, DInv m U h p d
  eks : ∀ p e, s.eks p = some e → K.ok e = true

variable {U : Setup} {h h' : BH K} {s : RWorld K} {P : RProc K}
theorem PInv.ext (a : PInv m U h P) (e : Ext h h') : PInv m U h' P :=
  ⟨a.shape, a.cts, fun x hx => ⟨(a.own x hx).1.ext e, let ⟨q, y⟩ := (a.own x hx).2; ⟨q, e.mem y⟩⟩, a.sv.ext e,
   fun j x y z => (a.pk j x y z).ext e, a.cs, fun x y => (a.sk x y).ext e, a.round, ⟨a.rk.1, fun x y => (a.rk.2 x y).ext e⟩,
   ⟨a.seeds.1, fun x y => (a.seeds.2.1 x y).ext e, a.seeds.2.2⟩, ⟨a.psk.1, fun x y => (a.psk.2.1 x y).ext e, a.psk.2.2⟩, a.bat⟩
theorem WInv.ext (a : WInv m U h s) (e : Ext h h') : WInv m U h' s :=
  ⟨fun P x => (a.procs P x).ext e, fun p d x j y z => (a.disk p d x j y z).ext e, a.eks⟩
def Same (P P' : RProc K) : Prop :=
  P'.p = P.p ∧ P'.hd = P.hd ∧ P'.i = P.i ∧ P'.cts = P.cts ∧ P'.sv = P.sv ∧ P'.pk = P.pk ∧ P'.rid = P.rid ∧ P'.sk = P.sk ∧
    P'.round = P.round ∧ P'.rk = P.rk ∧ P'.seeds = P.seeds ∧ P'.psk = P.psk ∧ P'.phases = P.phases
theorem PInv.same {P' : RProc K} (a : PInv m U h P) (e : Same P P') (c : P'.cs = P.cs ∨ P.rid.isSome) : PInv m U h P' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e
  exact ⟨e1 ▸ e2 ▸ e3 ▸ a.shape, by rw [e2, e3, e4]; exact a.cts, e4 ▸ a.own, e5 ▸ a.sv, e2 ▸ e3 ▸ e6 ▸ e7 ▸ a.pk,
    fun x => e7 ▸ c.elim (fun y => a.cs (y ▸ x)) id, by rw [e7, e8, e9]; exact a.sk, by rw [e7, e9]; exact a.round, e10 ▸ a.rk,
    by rw [e2, e3, e7, e11]; exact a.seeds, by rw [e7, e12, e13]; exact a.psk, by rw [e2, e13]; exact a.bat⟩
/-- New handles for the sums of phases. -/
theorem PInv.setPsk (a : PInv m U h P) (r : P.rid.isSome) {ph : List RPhase} {l : List Nat} (e : l.length = ph.length)
    (k : ∀ x ∈ l, Kd m h x .sk) (b : ∀ φ ∈ ph, P.hd.kind = .batch ∧ φ.I.length ≤ 4) : PInv m U h { P with phases := ph, psk := l } :=
  ⟨a.shape, a.cts, a.own, a.sv, a.pk, a.cs, a.sk, a.round, a.rk, a.seeds, ⟨e, k, fun _ => r⟩, b⟩
theorem WInv.put (a : WInv m U h s) {t : RWorld K} {n : Nat} {P' : RProc K} (hP : PInv m U h P')
    (e1 : t.procs = s.procs.set n P') (e2 : t.disk = s.disk) (e3 : t.eks = s.eks) : WInv m U h t :=
  ⟨fun X x => by
    rcases List.mem_or_eq_of_mem_set (e1 ▸ x) with y | y
    · exact a.procs X y
    · exact y ▸ hP, e2 ▸ a.disk, e3 ▸ a.eks⟩
theorem WInv.keep (a : WInv m U h s) {t : RWorld K} (e1 : t.procs = s.procs) (e2 : t.disk = s.disk) (e3 : t.eks = s.eks) :
    WInv m U h t := ⟨e1 ▸ a.procs, e2 ▸ a.disk, e3 ▸ a.eks⟩
theorem at_G (U : Setup) (P : RProc K) (a : Shape U P.p P.hd P.i) :
    (P.at U).G.length ≤ 128 ∧ (P.at U).G ⊆ (U.par P.hd).places := by
  show (ite _ _ _ : List Id).length ≤ _ ∧ (ite _ _ _ : List Id) ⊆ _
  split
  · exact ⟨a.N_len, N_sub _⟩
  · exact ⟨a.S_len, S_sub _⟩

end E2E.SK.F
