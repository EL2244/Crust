import CoordinatorProg.DisputeCoordRep
/-! Writes into the store of the coordinator in a dispute. -/
namespace Threshold.JPf
open E2E hiding Vec Head PartySlot
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Num Threshold.JCode Threshold.Code Classical
variable {c : Case} {D D' : DisputeCoord} {a b t : Vec} {l : Nat}

theorem CFix.kept (h : CFix c a) (hs : b.size = a.size) (bb : Bnd b 256)
    (e : ∀ n, n = 0 ∨ (2 ≤ n ∧ n < 128) ∨ n = 513 ∨ n = 515 ∨ 16384 ≤ n → rd b n = rd a n) : CFix c b ∧ word b 8 = word a 8 := by
  have w : word b 8 = word a 8 := le_same fun k hk => by rw [getD_toList, getD_toList]; exact e _ (by omega)
  refine ⟨⟨hs.trans h.size, bb, h.ok, ?_, h.name.keep hs fun k _ _ => e k (by omega), fun z => ?_, fun st z => ?_⟩, w⟩
  · rw [e 0 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 7 (by omega), e 513 (by omega), e 515 (by omega)]
    exact h.par
  · rw [w, e 6 (by omega)]; exact h.row z
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h.st st z
    exact ⟨a1, (e 6 (by omega)).trans a2, w.trans a3, a4.keep hs fun k _ _ => e k (by omega), a5⟩
/-- Only the step and the marks change. -/
theorem CRep.flags (h : CRep c D a) (hs : b.size = a.size) (bb : Bnd b 256)
    (e : ∀ n, n ≠ 1 → n < 256 ∨ n = 512 ∨ n = 513 ∨ n = 515 ∨ 1028 ≤ n → rd b n = rd a n)
    (same : D'.dg = D.dg ∧ D'.key = D.key ∧ D'.notes = D.notes ∧ D'.pass = D.pass) (ok : COk c D') (st : D'.step ≤ 1 → D.step ≤ 1)
    (top : rd b 1 = D'.step ∧ rd b 514 = (decide (D'.step = 4)).toNat)
    (mk : ∀ l, l < 128 → rd b (256 + l) = (D'.opn l).toNat ∧ rd b (516 + l) = (D'.named l).toNat ∧ rd b (644 + l) = (D'.late l).toNat ∧
      rd b (772 + l) = (D'.out l).toNat ∧ rd b (900 + l) = D'.said l) : CRep c D' b := by
  obtain ⟨s1, s2, s3, s4⟩ := same
  obtain ⟨f, w⟩ := h.fix.kept hs bb fun n z => e n (by omega) (by omega)
  have kl := h.ok.lens.2.1
  refine ⟨f, ok, ⟨top.1, by rw [e 512 (by omega) (by omega), s3]; exact h.top.2.1, top.2⟩, mk, ?_, ?_, fun x z => ?_, fun l z => ?_, fun z => ?_⟩
  · rw [s1]; exact h.dg.keep hs fun k _ z => e k (by omega) (by rw [hear_y] at z; omega)
  · rw [s2]; exact h.key.keep hs fun k _ z => e k (by omega) (by omega)
  · exact (h.notes x (s3 ▸ z)).keep hs fun k _ _ => e k (by omega) (by omega)
  · rw [s4]; exact (h.pass l z).keep hs fun k _ _ => e k (by omega) (by omega)
  · rw [w]; exact (h.tk (st z)).keep hs fun k _ _ => e k (by omega) (by omega)
theorem ce_upd {β : Type} (g : Nat → β) (f : β → Nat) (v : β) {o k : Nat} (hs : o + l < a.size) (h : rd a (o + k) = f (g k)) :
    rd (wr a (o + l) (f v)) (o + k) = f (upd g l v k) := by
  unfold upd
  by_cases z : k = l
  · rw [if_pos z, z, rd_wr_same hs]
  · rw [if_neg z, rd_wr_ne (by omega), h]
theorem CRep.shut (h : CRep c D a) (hl : l < 128) : CRep c { D with opn := upd D.opn l false } (wr a (256 + l) 0) := by
  have s := h.fix.size
  refine h.flags size_wr (h.fix.bnd.wr (by decide)) (fun n _ _ => rd_wr_ne (by omega)) ⟨rfl, rfl, rfl, rfl⟩
    ⟨fun k z => h.ok.calls k (z.imp_left fun y => ?_), h.ok.notes, h.ok.late, h.ok.lens⟩ id
    ⟨(rd_wr_ne (by omega)).trans h.top.1, (rd_wr_ne (by omega)).trans h.top.2.2⟩ fun k hk => ?_
  · dsimp only [upd] at y
    split at y
    · cases y
    · exact y
  · obtain ⟨m1, m2, m3, m4, m5⟩ := h.marks k hk
    exact ⟨ce_upd D.opn Bool.toNat false (by omega) m1, (rd_wr_ne (by omega)).trans m2, (rd_wr_ne (by omega)).trans m3,
      (rd_wr_ne (by omega)).trans m4, (rd_wr_ne (by omega)).trans m5⟩
theorem CRep.brand (h : CRep c D a) (hl : l < 128) : CRep c { D with named := upd D.named l true } (wr a (516 + l) 1) := by
  have s := h.fix.size
  refine h.flags size_wr (h.fix.bnd.wr (by decide)) (fun n _ _ => rd_wr_ne (by omega)) ⟨rfl, rfl, rfl, rfl⟩
    ⟨h.ok.calls, h.ok.notes, h.ok.late, h.ok.lens⟩ id
    ⟨(rd_wr_ne (by omega)).trans h.top.1, (rd_wr_ne (by omega)).trans h.top.2.2⟩ fun k hk => ?_
  obtain ⟨m1, m2, m3, m4, m5⟩ := h.marks k hk
  exact ⟨(rd_wr_ne (by omega)).trans m1, ce_upd D.named Bool.toNat true (by omega) m2, (rd_wr_ne (by omega)).trans m3,
    (rd_wr_ne (by omega)).trans m4, (rd_wr_ne (by omega)).trans m5⟩
theorem CRep.say (h : CRep c D a) (hl : l < 128) {v : Nat} (hv : v < 256) : CRep c { D with said := upd D.said l v } (wr a (900 + l) v) := by
  have s := h.fix.size
  refine h.flags size_wr (h.fix.bnd.wr hv) (fun n _ _ => rd_wr_ne (by omega)) ⟨rfl, rfl, rfl, rfl⟩
    ⟨h.ok.calls, h.ok.notes, h.ok.late, h.ok.lens⟩ id
    ⟨(rd_wr_ne (by omega)).trans h.top.1, (rd_wr_ne (by omega)).trans h.top.2.2⟩ fun k hk => ?_
  obtain ⟨m1, m2, m3, m4, m5⟩ := h.marks k hk
  exact ⟨(rd_wr_ne (by omega)).trans m1, (rd_wr_ne (by omega)).trans m2, (rd_wr_ne (by omega)).trans m3,
    (rd_wr_ne (by omega)).trans m4, ce_upd D.said id v (by omega) m5⟩
/-- Only digest, key, notes and passes change. -/
theorem CRep.data (h : CRep c D a) (hs : b.size = a.size) (bb : Bnd b 256)
    (e : ∀ n, n ≠ 512 → n < 128 ∨ (256 ≤ n ∧ n < 2048) ∨ 16384 ≤ n → rd b n = rd a n) {dg : Y} {key : Bytes} {nt : Option Bytes} {ps : Nat → Bytes}
    (k1 : (D.notes ≠ none → nt ≠ none) ∧ ∀ x, nt = some x → x.length = 32 * (c.N - 1) ∧ Has b 2048 x) (k2 : key.length = 64 ∧ Has b 192 key)
    (k3 : (∀ l, (ps l).length = 32) ∧ ∀ l, l < 128 → Has b (8192 + 32 * l) (ps l)) (k4 : Has b 128 (bytesOf dg)) (k5 : rd b 512 = nt.isSome.toNat) :
    CRep c { D with notes := nt, dg := dg, pass := ps, key := key } b := by
  obtain ⟨f, w⟩ := h.fix.kept hs bb fun n z => e n (by omega) (by omega)
  refine ⟨f, ⟨h.ok.calls, ⟨fun z => k1.1 (h.ok.notes.1 z), fun x z => (k1.2 x z).1⟩, h.ok.late, h.ok.lens.1, k2.1, k3.1⟩,
    ⟨(e 1 (by omega) (by omega)).trans h.top.1, k5, (e 514 (by omega) (by omega)).trans h.top.2.2⟩, fun k hk => ?_, k4, k2.2,
    fun x z => (k1.2 x z).2, k3.2, fun z => ?_⟩
  · rw [e _ (by omega) (by omega), e _ (by omega) (by omega), e _ (by omega) (by omega), e _ (by omega) (by omega), e _ (by omega) (by omega)]
    exact h.marks k hk
  · rw [w]; exact (h.tk z).keep hs fun k _ _ => e k (by omega) (by omega)
theorem CRep.shown (h : CRep c D a) (ht : t.size = 64) (bt : Bnd t 256) : CRep c { D with key := t.toList } (splice a 192 t) := by
  have s := h.fix.size
  exact h.data size_splice (h.fix.bnd.splice bt) (fun n _ _ => rd_splice_out (by omega))
    ⟨id, fun x z => ⟨h.ok.notes.2 x z, (h.notes x z).keep size_splice fun _ _ _ => rd_splice_out (by omega)⟩⟩
    ⟨length_toList'.trans ht, Has.splice (by omega)⟩
    ⟨h.ok.lens.2.2, fun l z => (h.pass l z).keep size_splice fun _ _ _ => rd_splice_out (by omega)⟩
    (h.dg.keep size_splice fun _ _ z => rd_splice_out (by rw [hear_y] at z; omega)) ((rd_splice_out (by omega)).trans h.top.2.1)
theorem CRep.passed (h : CRep c D a) (hl : l < 128) (ht : t.size = 32) (bt : Bnd t 256) :
    CRep c { D with pass := upd D.pass l t.toList } (splice a (8192 + 32 * l) t) := by
  have s := h.fix.size
  have n := h.fix.ok.1
  have kl := h.ok.lens.2.1
  refine h.data size_splice (h.fix.bnd.splice bt) (fun n _ _ => rd_splice_out (by omega))
    ⟨id, fun x z => ⟨h.ok.notes.2 x z, (h.notes x z).keep size_splice fun _ _ y => rd_splice_out (by rw [h.ok.notes.2 x z] at y; omega)⟩⟩
    ⟨kl, h.key.keep size_splice fun _ _ _ => rd_splice_out (by omega)⟩ ⟨fun k => ?_, fun k hk => ?_⟩
    (h.dg.keep size_splice fun _ _ z => rd_splice_out (by rw [hear_y] at z; omega)) ((rd_splice_out (by omega)).trans h.top.2.1)
  all_goals unfold upd; split
  · exact length_toList'.trans ht
  · exact h.ok.lens.2.2 k
  · next z => rw [z]; exact Has.splice (by omega)
  · exact (h.pass k hk).keep size_splice fun _ _ y => rd_splice_out (by rw [h.ok.lens.2.2] at y; omega)
theorem CRep.noted (h : CRep c D a) {u : Vec} {y : Y} (hu : u.toList = bytesOf y) (bu : Bnd u 256) (ht : t.size = 32 * (c.N - 1)) (bt : Bnd t 256) :
    CRep c { D with notes := some t.toList, dg := y } (wr (splice (splice a 128 u) 2048 t) 512 1) := by
  have s := h.fix.size
  have n := h.fix.ok.1
  have kl := h.ok.lens.2.1
  have su := y_size hu
  have z : (wr (splice (splice a 128 u) 2048 t) 512 1).size = a.size := by rw [size_wr, size_splice, size_splice]
  have e : ∀ n, n ≠ 512 → n < 128 ∨ (192 ≤ n ∧ n < 2048) ∨ 8192 ≤ n → rd (wr (splice (splice a 128 u) 2048 t) 512 1) n = rd a n := fun n x y => by
    rw [rd_wr_ne x, rd_splice_out (by omega), rd_splice_out (by omega)]
  refine h.data z (((h.fix.bnd.splice bu).splice bt).wr (by decide)) (fun n x _ => e n x (by omega)) ⟨fun _ => nofun, fun x q => ?_⟩
    ⟨kl, h.key.keep z fun _ _ _ => e _ (by omega) (by omega)⟩ ⟨h.ok.lens.2.2, fun l q => (h.pass l q).keep z fun _ _ _ => e _ (by omega) (by omega)⟩
    ?_ (rd_wr_same (by rw [size_splice, size_splice]; omega))
  · cases q
    exact ⟨length_toList'.trans ht, (Has.splice (by rw [size_splice]; omega)).keep size_wr fun _ _ _ => rd_wr_ne (by omega)⟩
  · rw [← hu]
    exact (Has.splice (a := a) (by omega)).keep (by rw [size_wr, size_splice]) fun _ _ q => by
      rw [length_toList'] at q; rw [rd_wr_ne (by omega), rd_splice_out (by omega)]
/-- Byte 6 tells a row from a claim. -/
theorem CFix.kind (h : CFix c a) : rd a 6 = 0 ↔ c.st = none := by
  refine ⟨fun z => ?_, fun z => (h.row z).1⟩
  cases e : c.st with
  | none => rfl
  | some st => have k := h.st st e; have := claim_lens k.1.1 k.1.2.1; omega
theorem ce_none {z : Store} (h : RepC none z) : z.1.toArray.size = 2 ^ 20 ∧ Bnd z.1.toArray 256 ∧ rd z.1.toArray 0 = 0 :=
  ⟨h.1, Bnd.toArray (by decide) h.2.1, by have k := h.2.2; rw [rd_toArray]; revert k; cases z.1 <;> exact id⟩
theorem ce_did {s : Store} {r : Bytes} {sec : Bytes} (h : CRep c D a) (rv : List (List Nat)) :
    Out.Did s (rv.map .reveal ++ [.commit (a.toList, sec), .reply r []]) r (RepC (some (c, D))) := did_of rv h
end Threshold.JPf
