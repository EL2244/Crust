import CoordinatorProg.DisputeCoordOpen
/-! The calls of a dispute. -/
namespace Threshold.JPf
open E2E hiding Vec Head PartySlot
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Num Threshold.JCode Threshold.Code Classical
variable {c : Case} {D : DisputeCoord} {a b : Vec} {l : Nat}

theorem cc_word (h : CFix c a) : word a 8 ≤ 300388 ∧ c.tk.length ≤ 32 ∧ (rd a 6 = 0 ↔ c.st = none) := by
  cases e : c.st with
  | none => have := h.row e; rw [this.2.2]; exact ⟨by omega, by decide, iff_of_true this.1 rfl⟩
  | some st =>
    obtain ⟨⟨u, v, -⟩, p, q, -, r⟩ := h.st st e
    have := co_len u v; have := claim_lens u v
    exact ⟨by omega, r, iff_of_false (by omega) nofun⟩
theorem crep_out (h : CRep c D a) (hl : l < 128) (s : b.size = a.size) (bb : Bnd b 256) (z : rd b (772 + l) = 0)
    (k : ∀ u, u ≠ 772 + l → u < 16449 ∨ (16451 ≤ u ∧ (u < 16451 + word a 8 ∨ D.step ≤ 1)) → rd b u = rd a u) :
    CRep c { D with out := upd D.out l false } b := by
  have f := h.fix
  have lo : ∀ u, u < 772 → rd b u = rd a u := fun u hu => k u (by omega) (by omega)
  have w : word b 8 = word a 8 := le_same fun u hu => by rw [getD_toList, getD_toList, lo _ (by omega)]
  have n := f.ok.1
  refine ⟨⟨s.trans f.size, bb, f.ok, ?_, f.name.keep s fun u h1 h2 => k u (by omega) (by rw [List.length_cons, hear_y] at h2; omega),
    fun e => by rw [w, lo 6 (by omega)]; exact f.row e, fun st e => ?_⟩, ⟨fun u hu => h.ok.calls u (hu.imp_right fun y => ?_), h.ok.notes, h.ok.late, h.ok.lens⟩,
    ?_, fun u hu => ?_, h.dg.keep s fun u _ h2 => lo u (by rw [hear_y] at h2; omega), h.key.keep s fun u _ h2 => lo u (by rw [h.ok.lens.2.1] at h2; omega),
    fun x e => (h.notes x e).keep s fun u h1 h2 => k u (by omega) (by rw [h.ok.notes.2 x e] at h2; omega),
    fun v hv => (h.pass v hv).keep s fun u h1 h2 => k u (by omega) (by rw [h.ok.lens.2.2] at h2; omega),
    fun e => w ▸ (h.tk e).keep s fun u h1 _ => k u (by omega) (.inr ⟨by omega, .inr e⟩)⟩
  · rw [lo 0 (by omega), lo 2 (by omega), lo 3 (by omega), lo 4 (by omega), lo 5 (by omega), lo 7 (by omega), lo 513 (by omega), lo 515 (by omega)]
    exact f.par
  · obtain ⟨p, q, r, t, v⟩ := f.st st e
    exact ⟨p, (lo 6 (by omega)).trans q, w.trans r, t.keep s fun u h1 h2 => k u (by omega) (by omega), v⟩
  · dsimp only [upd] at y
    split at y
    · cases y
    · exact y
  · rw [lo 1 (by omega), lo 512 (by omega), lo 514 (by omega)]; exact h.top
  · obtain ⟨m1, m2, m3, m4, m5⟩ := h.marks u hu
    refine ⟨(lo _ (by omega)).trans m1, (lo _ (by omega)).trans m2, (lo _ (by omega)).trans m3, ?_, (k _ (by omega) (by omega)).trans m5⟩
    dsimp only [upd]
    split
    · next e => rw [e]; exact z
    · exact (k _ (by omega) (by omega)).trans m4
theorem cc_cut {x : Bytes} {o u n : Nat} (h : Has a o x) (hu : u + n ≤ x.length) : Has a (o + u) (cut x u n) := by
  rw [← List.take_append_drop u x, Has.append, ← List.take_append_drop n (x.drop u), Has.append, List.length_take, Nat.min_eq_left (by omega)] at h
  exact h.2.1
theorem cc_note (h : CRep c D a) (s : D.step = 2 ∨ D.step = 3) (hl : l < c.N ∧ l ≠ c.i) :
    Has a (2048 + 32 * (l - bit (c.i < l))) (D.note c l) ∧ (D.note c l).length = 32 := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 (h.ok.notes.1 s)
  have n := h.ok.notes.2 x e
  have i := h.fix.ok.2.2.1
  have u : 32 * (l - bit (c.i < l)) + 32 ≤ x.length := by unfold bit; split <;> omega
  rw [show D.note c l = cut x (32 * (l - bit (c.i < l))) 32 by rw [DisputeCoord.note, e]; rfl]
  exact ⟨cc_cut (h.notes x e) u, by rw [cut, List.length_take, List.length_drop]; omega⟩
theorem cc_aim (h : CFix c a) (e : c.st ≠ none) : DisputeCoord.aim c c.i ≠ c.i ∧ ∀ l, DisputeCoord.aim c l = DisputeCoord.aim c c.i := by
  obtain ⟨st, q⟩ := Option.ne_none_iff_exists'.1 e
  simp only [DisputeCoord.aim, q, Option.map_some, Option.getD_some]
  exact ⟨(h.st st q).1.2.2.2, fun _ => trivial⟩
theorem cc_rows {g : Nat → Bytes} : ∀ n, (∀ u, u < n → (g u).length = 32 ∧ Has a (32 * u) (g u)) →
    Has a 0 ((List.range n).flatMap g) ∧ ((List.range n).flatMap g).length = 32 * n
  | 0, _ => ⟨has_iff.2 ⟨Nat.zero_le _, nofun⟩, rfl⟩
  | n + 1, h => by
    have i := cc_rows n fun u hu => h u (by omega)
    have k := h n (by omega)
    rw [flatMap_range_succ, List.length_append, Has.append, i.2, k.1, Nat.zero_add]
    exact ⟨⟨i.1, k.2⟩, by omega⟩
theorem cc_one {o v : Nat} (h : o < a.size) (e : rd a o = v) : Has a o [v] := has_iff.2 ⟨h, fun k hk => by
  obtain rfl : k = 0 := by simpa using hk
  exact e⟩
theorem cc_put {o u v : Nat} {x : Bytes} (h : Has a o x) (e : u = o + x.length) (s : u < a.size) : Has (wr a u v) o (x ++ [v]) :=
  Has.append.2 ⟨h.keep size_wr fun _ _ _ => rd_wr_ne (by omega), e ▸ cc_one (by rwa [size_wr]) (rd_wr_same s)⟩
theorem cc_slice {o n : Nat} {x : Bytes} (h : Has a o x) (e : n = x.length) : (slice a o n).toList = x := e ▸ h.slice
theorem cc_end {s r r' : Bytes} {Q : Vec → Prop} (e : r = r') (q : Q a) :
    ∃ b : Vec, ([.commit (a.toList, s), .reply r []] : Events) = [.commit (b.toList, s), .reply r' []] ∧ Q b := ⟨a, e ▸ rfl, q⟩
theorem call_core (O : Oracle) {pub sec inp msg priv coins : Vec} {k : Nat} (H : CRep c D pub) (si : inp.size = 2) (bI : Bnd inp 256)
    (ek : rd inp 0 = k) (hk : k < 128) : h_call.Gives O [pub, sec, inp, msg, priv, coins] fun l => ∃ a : Vec,
      l = [.commit (a.toList, sec.toList), .reply (D.dial c k).2 []] ∧ CRep c (D.dial c k).1 a := by
  have sp : pub.size = 1048576 := H.fix.size
  have bp := H.fix.bnd
  have p0 := H.fix.par.1
  have mo := (H.marks k hk).2.2.2.1
  vc_start
  vc_step 1
  obtain rfl : l = k := by omega
  vc_step 1
  · vc
    have z : D.out l = false := by cases e : D.out l <;> rw [e] at mo <;> first | rfl | (exfalso; simp only [Bool.toNat_true] at mo; omega)
    exact ⟨pub, by rw [DisputeCoord.dial, if_pos (by rw [z]; decide)], crep_out H hk rfl bp (by omega) fun _ _ _ => rfl⟩
  have z : D.out l = true := by cases e : D.out l <;> rw [e] at mo <;> first | rfl | (exfalso; simp only [Bool.toNat_false] at mo; omega)
  have cs := H.ok.calls l (.inr z)
  vc_step 3
  generalize ha : wr (wr pub (772 + l) 0) 16449 l = a
  have sa : a.size = 1048576 := by rw [← ha, size_wr, size_wr, sp]
  have ba : Bnd a 256 := ha ▸ (bp.wr (by omega)).wr (by omega)
  have ka : ∀ u, u ≠ 772 + l → u ≠ 16449 → rd a u = rd pub u := fun u h1 h2 => by rw [← ha, rd_wr_ne h2, rd_wr_ne h1]
  have z0 : rd a (772 + l) = 0 := by rw [← ha, rd_wr_ne (by omega), rd_wr_same (by omega)]
  have G := crep_out H hk (sa.trans sp.symm) ba z0 fun u h1 h2 => ka u h1 (by omega)
  have hd : Has a 16384 (13 :: bytesOf c.name ++ [l]) := Has.append.2 ⟨G.fix.name, cc_one (by rw [List.length_cons, hear_y]; omega)
    (by rw [List.length_cons, hear_y, ← ha, rd_wr_same (by rw [size_wr]; omega)])⟩
  have lh : (13 :: bytesOf c.name ++ [l]).length = 66 := by rw [List.length_append, List.length_cons, hear_y]; rfl
  have wa : word a 8 = word pub 8 := le_same fun u hu => by rw [getD_toList, getD_toList, ka _ (by omega) (by omega)]
  clear ha p0 mo
  obtain ⟨n1, n2, n3, n4⟩ := G.fix.ok
  obtain ⟨p0, p2, p3, p4, p5, p7, -⟩ := G.fix.par
  obtain ⟨w1, w2, w3⟩ := cc_word G.fix
  have p1 : rd a 1 = D.step := G.top.1
  have dl : (D.dial c l).2 = _ := if_neg (not_not_intro z)
  vc_step 1
  obtain rfl : s = word a 8 := h_load64.1.trans (le_slice_zero (Nat.le_refl _))
  vc_step 1
  · vc
    have y : bit (rd a 6 ≠ 0) ≤ 1 := bit_le
    refine cc_end ?_ (crep_out H hk (size_wr.trans (sa.trans sp.symm)) (ba.wr (by omega)) ((rd_wr_ne (by omega)).trans z0)
      fun u h1 h2 => (rd_wr_ne (by omega)).trans (ka u h1 (by omega)))
    have t := cc_put (u := 16450) (v := bit (rd a 6 ≠ 0)) hd (by omega) (by omega)
    rw [dl, if_neg (by omega)]
    cases e : c.st with
    | none =>
      have r := G.fix.row e
      rw [r.2.2] at p7
      rw [cc_slice t (by rw [List.length_append, lh, r.2.1, p7]; rfl), bit_neg (not_not_intro r.1), List.append_assoc]; rfl
    | some st =>
      obtain ⟨-, -, r1, r2, -⟩ := G.fix.st st e
      have r3 := Has.append.2 ⟨r2, r1 ▸ G.tk (by dsimp only; omega)⟩
      have r4 := Has.append.2 ⟨t, by rw [List.length_append, lh]; exact r3.keep size_wr fun _ _ _ => rd_wr_ne (by omega)⟩
      rw [cc_slice r4 (by simp only [List.length_append, lh, List.length_singleton]; omega), bit_pos (p := rd a 6 ≠ 0) fun q => nomatch e.symm.trans (w3.1 q)]
      dsimp only
      rw [if_pos (by omega), List.append_assoc, List.append_assoc]; rfl
  have s1 := hc
  have nt : Has a _ (D.note c l) ∧ (D.note c l).length = 32 := cc_note (l := l) (D := { D with out := upd D.out l false }) G (by dsimp only; omega) (by
    rcases cs with y | y | y
    · omega
    · exact y.2
    · rw [y.2.2]; exact ⟨n4, (cc_aim G.fix y.2.1).1⟩)
  have bt : bit (c.i < l) ≤ l := by unfold bit; split <;> omega
  vc_step 2
  obtain rfl : i = c.i := hi.trans p4
  vc_step 1
  have no := cc_slice (ho ▸ nt.1) nt.2.symm
  vc_step 1
  · vc
    refine ⟨a, ?_, G⟩
    have am : (if rd a 6 = 0 then l else rd a 5) = DisputeCoord.aim c l := by
      split
      · next q => rw [DisputeCoord.aim, w3.1 q]; rfl
      · next q => rw [p5, (cc_aim G.fix fun y => q (w3.2 y)).2 l]
    have t0 := Has.splice (a := Lang.zeros 4096) (o := 0) (b := slice a 16384 66) (by rw [size_zeros]; omega)
    rw [cc_slice hd lh.symm] at t0
    have t1 := cc_put (u := 68) (v := DisputeCoord.aim c l) (cc_put (u := 67) (v := c.i) (cc_put (u := 66) (v := 2) t0 (by omega) (by simp)) (by simp [hear_y])
      (by simp)) (by simp [hear_y]) (by simp)
    have t2 := (t1.snoc (u := 69) (slice_y G.dg) (by simp [hear_y]) (by simp only [size_wr, size_splice, size_zeros]; omega)).snoc (u := 133) no
      (by simp [hear_y]) (by simp only [size_wr, size_splice, size_zeros]; omega)
    rw [am, cc_slice t2 (by simp [hear_y, nt.2]), dl, if_pos (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have s3 : D.step = 3 ∧ c.st ≠ none := by
    rcases cs with y | y | y
    · omega
    · omega
    · exact ⟨y.1, y.2.1⟩
  obtain ⟨st, e⟩ := Option.ne_none_iff_exists'.1 s3.2
  obtain ⟨-, -, r1, r2, -⟩ := G.fix.st st e
  have s4 : (slice a 8192 4096).size = 4096 := size_slice (by omega)
  have s5 : (slice a o 32).size = 32 := size_slice (by omega)
  have rows := cc_rows (a := splice (slice a 8192 4096) (32 * c.i) (slice a o 32)) (g := fun u => if u = c.i then D.note c l else D.pass u) c.N
    fun u hu => by
      split
      · next q => rw [q, ← no]; exact ⟨s5, Has.splice (by omega)⟩
      · have ln := G.ok.lens.2.2 u
        exact ⟨ln, ((Has.shift (by omega) (by omega)).2 (G.pass u (by omega))).keep size_splice fun _ _ _ => rd_splice_out (by omega)⟩
  have r4 := Has.append.2 ⟨cc_put (u := 16450) (v := 3) hd (by omega) (by omega),
    by rw [List.length_append, lh]; exact r2.keep size_wr fun _ _ _ => rd_wr_ne (by omega)⟩
  vc
  refine cc_end ?_ (crep_out H hk (size_splice.trans (size_wr.trans (sa.trans sp.symm))) ((ba.wr (by omega)).splice (ba.slice.splice ba.slice).slice)
    ((rd_splice_out (by omega)).trans ((rd_wr_ne (by omega)).trans z0))
    fun u h1 h2 => (rd_splice_out (by omega)).trans ((rd_wr_ne (by omega)).trans (ka u h1 (by omega))))
  rw [dl, if_neg (by omega), e]
  dsimp only
  rw [if_neg (by omega)]
  have r5 := r4.snoc (u := 16451 + word a 8) (cc_slice (n := c) rows.1 (by omega)) (by simp only [List.length_append, lh, List.length_singleton]; omega)
    (by rw [size_wr]; omega)
  rw [cc_slice r5 (by simp only [List.length_append, lh, List.length_singleton, rows.2]; omega)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
theorem disputeCoord_call (O : Oracle) (x : Option (Case × DisputeCoord)) (z : Store) (k b : Nat) (h : RepC x z) (hk : k < 128) (hb : b < 256) :
    Out.Did z (marks O h_call [z.1, z.2, [k, b], [], [], []]) (x.elim [] fun x => (x.2.dial x.1 k).2)
      (RepC (x.map fun x => (x.1, (x.2.dial x.1 k).1))) := by
  have bI : Bnd [k, b].toArray 256 := Bnd.toArray (by decide) (by simp only [List.forall_mem_cons]; exact ⟨by omega, hb, nofun⟩)
  cases x with
  | some x =>
    obtain ⟨a, e, r⟩ := Proc.Gives.marks (ins := [z.1, z.2, [k, b], [], [], []]) rfl
      (call_core O (sec := z.2.toArray) (msg := #[]) (priv := #[]) (coins := #[]) h rfl bI rfl hk)
    rw [e]; exact did_of [] r
  | none =>
    have g : ∀ pub sec inp msg priv coins : Vec, pub.size = 1048576 → rd pub 0 = 0 → inp.size = 2 → Bnd inp 256 →
        h_call.Gives O [pub, sec, inp, msg, priv, coins] (· = [.commit (pub.toList, sec.toList), .reply [] []]) := by
      intro pub sec inp msg priv coins sp p0 si bI
      vc_start
      vc_step 2
      · vc
        rfl
      · exact absurd (.inl rfl) hc
    have e := Proc.Gives.marks (ins := [z.1, z.2, [k, b], [], [], []]) rfl
      (g z.1.toArray z.2.toArray _ #[] #[] #[] h.1 ((rd_toArray _).trans (Eq.trans (by cases z.1 <;> rfl) h.2.2)) rfl bI)
    rw [e]; exact did_of [] h
theorem cc_bytes {o : Nat} {x : Bytes} (h : Has a o x) (b : Bnd a 256) : IsBytes x := fun _ m => b.slice.mem (h.slice.symm ▸ m)
theorem disputeCoord_bytes (x : Case × DisputeCoord) (z : Store) (h : RepC (some x) z) (k : Nat) (hk : k < 128) : IsBytes (x.2.dial x.1 k).2 := by
  obtain ⟨c, D⟩ := x
  replace h : CRep c D z.1.toArray := h
  have b := h.fix.bnd
  obtain ⟨n1, n2, n3, n4⟩ := h.fix.ok
  have nb : IsBytes (D.note c k) := fun y m => by
    cases e : D.notes with
    | none => rw [DisputeCoord.note, e] at m; simp [cut] at m
    | some v => rw [DisputeCoord.note, e] at m; exact cc_bytes (h.notes v e) b y (List.mem_of_mem_drop (List.mem_of_mem_take m))
  have cons : ∀ {v : Nat} {t : Bytes}, v < 256 → IsBytes t → IsBytes (v :: t) := fun p q => List.forall_mem_cons.2 ⟨p, q⟩
  have am : DisputeCoord.aim c k < 256 := by unfold DisputeCoord.aim; cases c.st with | none => exact Nat.lt_trans hk (by decide) | some st => exact st.j.isLt
  dsimp only [DisputeCoord.dial]
  split
  · nofun
  refine bytes_app (cc_bytes h.fix.name b) (cons (by omega) ?_)
  split
  · exact bytes_app (bytes_app (cons (by omega) (cons (by omega) (cons am nofun))) (cc_bytes h.dg b)) nb
  split
  · exact cons (by omega) nofun
  next st e =>
  have sb := cc_bytes (h.fix.st st e).2.2.2.1 b
  split
  · exact bytes_app (cons (by omega) sb) (cc_bytes (h.tk (by omega)) b)
  · refine bytes_app (cons (by omega) sb) fun y m => ?_
    obtain ⟨u, hu, m⟩ := List.mem_flatMap.1 m
    split at m
    · exact nb y m
    · exact cc_bytes (h.pass u (by have := List.mem_range.1 hu; omega)) b y m
end Threshold.JPf
