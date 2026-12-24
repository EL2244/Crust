import LedgerRules.LiveNode
import LedgerRules.WireForms
/-! Bytes: what the node accepts prints to bytes that it accepts; accepted bytes are canonical. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open List
variable {o : Ops W4} {P : Par} {Hs : Hist} {L : Lim} {Ln : Lane W4} {Check : List W4 → Bytes → Bool} {vs as}
  {s s' : St W4 (Hs.S W4) × Ln.S} {l : List (Pack W4 × Bytes)} {ms : List Mint}
theorem Spec.lookup {s : St W4 (Hs.S W4)} (h : Spec o P Hs vs as s) {y} (m : y ∈ s.ancs) : s.ancs.lookup y.1 = some y.2 := by
  have u : ∀ z ∈ s.ancs, z.1 = y.1 → z.2 = y.2 := fun z q e => by
    obtain ⟨⟨a, e1, w1⟩, _⟩ := h.known.1 q; obtain ⟨⟨b, e2, w2⟩, _⟩ := h.known.1 m
    rw [e] at e1; cases e1.symm.trans e2; exact w1.symm.trans w2
  generalize s.ancs = t at m u
  induction t with
  | nil => cases m
  | cons z r ih =>
    by_cases c : y.1 = z.1
    · rw [lookup_cons, beq_iff_eq.2 c, u z (.head _) c.symm]
    · rw [lookup_cons, beq_eq_false_iff_ne.2 c]
      exact ih ((mem_cons.1 m).resolve_left fun e => c (e ▸ rfl)) fun z q => u z (.tail _ q)
theorem evs_print (k : (blkC P).ok (l.map fun y => wire y.1 y.2, ms)) : (l.map (·.1)).zip (evs P (printBlk P l ms)) = l := by
  rw [evs, printBlk, Codec.parse_enc _ k]
  simp [wire, zip_map', Function.comp_def]
theorem applyL_inv (hP : P.Ok) {b} (a : applyL o P Hs Ln s b ms = .ok s') :
    (∀ m ∈ ms, m.1 < 2 ^ 256) ∧ ∃ s1, apply o P Hs s.1 b (ms.map (mintCm o)) = .ok s1 := by
  simp only [applyL, bind_ok, need_ok hP, all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at a
  obtain ⟨_, mt, _, _, s1, a, _⟩ := a
  exact ⟨fun m q => (mt m q).2, s1, a⟩
/-- the widths of the wire -/
structure Par.Wide (P : Par) : Prop where
  branch : P.branch.toNat < 2 ^ 32
  idx : P.dH - P.lgE ≤ 24
  room : P.room < 2 ^ 32
/-- what the rules accept has a wire form -/
theorem wire_ok (hP : P.Ok) (wd : P.Wide) (law : Sound o P Hs) (h : Spec o P Hs vs as s.1)
    (ap : applyL o P Hs Ln s (l.map (·.1)) ms = .ok s') (cnt : l.length < 2 ^ 16)
    (ne : ∀ p ∈ l, p.1 ≠ [] ∧ p.2.length < 2 ^ 32 ∧ ∀ y ∈ p.1, y.1.till.toNat < 2 ^ 32) :
    (blkC P).ok (l.map fun y => wire y.1 y.2, ms) := by
  obtain ⟨mt, s1, a⟩ := applyL_inv hP ap
  obtain ⟨nat, _, fit⟩ := h.apply_inv hP law a
  have nat := fun p (m : p ∈ l) y (q : y ∈ p.1) => nat y (mem_flatten.2 ⟨_, mem_map_of_mem m, q⟩)
  have ll := leaves_length (o := o) (P := P) (ms := []) (l.map (·.1))
  have := wd.room; have := h.room; have := h.n
  rw [length_append, length_map] at fit
  refine (blkC_ok P).2 ⟨⟨by simpa using cnt, fun w m => ?_⟩, by omega, mt⟩
  obtain ⟨p, mp, rfl⟩ := mem_map.1 m
  have := (sublist_flatten_of_mem (mem_map_of_mem (f := (·.1)) mp)).length_le
  refine (packC_ok P).2 ⟨⟨by simp only [wire, length_map]; omega, fun b q => ?_⟩,
    ⟨by simpa [wire] using length_pos_iff.2 (ne p mp).1, by simp [wire], fun r q => ?_⟩, (ne p mp).2.1⟩
  · obtain ⟨y, my, rfl⟩ := mem_map.1 q
    have b := nat p mp y my
    obtain ⟨an, kn, _⟩ := b.known
    have sh := b.short
    simp only [Hd.short, Bool.and_eq_true, decide_eq_true_eq] at sh
    have := b.count; have := hP.sum.2; have := h.anc.le kn; have := b.idx; have := P.x_lo y.2.1
    have : P.x y.2.1 < 2 ^ (P.dH - P.lgE) := Nat.lt_of_mul_lt_mul_right (a := P.E) (by
      rw [Par.E, ← Nat.pow_add, Nat.sub_add_cancel hP.d.1, ← Par.E]; omega)
    have := Nat.pow_le_pow_right (n := 2) (by omega) wd.idx
    exact ⟨by omega, b.branch ▸ wd.branch, (ne p mp).2.2 y my, by omega, sh.1.2, b.count.2.2.2, b.count.2.2.1, sh.2⟩
  · obtain ⟨y, my, rfl⟩ := mem_map.1 q
    obtain ⟨an, kn, _⟩ := (nat p mp y my).known
    have := h.anc.le kn
    have : 2 ^ P.dH ≤ 256 ^ P.aw := Nat.le_trans
      (Nat.pow_le_pow_right (by omega) (show P.dH ≤ 8 * P.aw by unfold Par.aw; omega)) (Nat.le_of_eq (Nat.pow_mul 2 8 _))
    omega
/-- Round trip. A sorted block that the rules accept, with evidence that checks and fits, is accepted as header and bytes. -/
theorem bytes_live (hP : P.Ok) (wd : P.Wide) (law : Sound o P Hs) (h : Spec o P Hs vs as s.1)
    (ap : applyL o P Hs Ln s (l.map (·.1)) ms = .ok s') (cnt : l.length < 2 ^ 16)
    (ne : ∀ p ∈ l, p.1 ≠ [] ∧ p.2.length < 2 ^ 32 ∧ ∀ y ∈ p.1, y.1.till.toNat < 2 ^ 32)
    (c : ∀ y ∈ l, Check (y.1.stmt o P L) y.2 = true) (z : L.fits (printBlk P l ms).length l)
    (r : Blk.sorted o P (l.map (·.1))) :
    checkBlock P o Hs L Ln Check s (header P o s'.1 l ms) (printBlk P l ms) = .ok (s', l.map (·.1), ms) := by
  have k := wire_ok hP wd law h ap cnt ne
  obtain ⟨_, _, a⟩ := applyL_inv hP ap
  have nat := fun p (m : p ∈ l) y (q : y ∈ p.1) => (h.apply_inv hP law a).1 y (mem_flatten.2 ⟨_, mem_map_of_mem m, q⟩)
  refine (checkBlock_ok ..).2 ⟨checkBytes_print P o Hs L Ln k (fun p m y q => h.lookup (h.known.2 ⟨(nat p m y q).known, ?_⟩)) ap c z r, by rw [evs_print k]⟩
  exact Nat.le_trans (nat p m y q).age (law.mono (nat p m y q).idx)
/-- Canonical bytes. Accepted bytes are the print of the block, its evidence and its mints. -/
theorem bytes_canon {x b} (h : checkBytes P o Hs L Ln Check s x = .ok (s', b, ms)) : x = printBlk P (b.zip (evs P x)) ms := by
  unfold checkBytes at h; split at h
  · cases h
  · next ws m0 e =>
    split at h
    · cases h
    · next l q =>
      have : b = l.map (·.1) ∧ ms = m0 := by
        split at h
        · split at h
          · cases h
          · split at h <;> cases h; exact ⟨rfl, rfl⟩
        · cases h
      obtain ⟨rfl, rfl⟩ := this
      cases mapM_res q
      obtain ⟨k, rfl⟩ := Codec.enc_parse _ e
      exact congrArg (printBlk P · ms) (evs_print k).symm
/-- a lone bundle within the builder's caps fits a body limit of 2 MiB -/
theorem lone_fits {y : Body W4 × Nat × W4} {ev} (hC : 0 < P.C) (w1 : y.1.As.length = P.cells y.1.n.toNat)
    (w2 : y.1.pairs.length = y.1.n.toNat) (n : y.1.n.toNat < 4096) (m : y.1.memo.length ≤ 32768)
    (d : P.dH ≤ 62) (b : 2 ^ 21 ≤ L.body) (e : ev.length ≤ L.ev) : L.fits (printBlk P [([y], ev)] []).length [([y], ev)] = true := by
  have s := size_body P y.1
  have c : P.cells y.1.n.toNat ≤ y.1.n.toNat := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hC).2 (by
    have := Nat.le_mul_of_pos_right y.1.n.toNat hC; rw [Nat.succ_mul]; omega))
  have := Bool.toNat_le (y.1.till != 0); have := Bool.toNat_le (decide (y.1.coin ≠ 0)); have := Bool.toNat_le (y.1.lane != .z)
  have v : ((Codec.rep ev.length Codec.byte).enc ev).length = ev.length * 1 := Codec.size_rep ⟨rfl, fun _ _ => trivial⟩ fun _ _ => rfl
  have t : (printBlk P [([y], ev)] []).length = 2 + (4 + ((bodyC P).enc y.1).length + (1 + P.aw + (4 + ev.length * 1))) + 4 := by
    rw [← v]
    simp [printBlk, blkC, packC, offC, wire, same, Codec.list, Codec.prod, Codec.dep, Codec.map, Codec.guard, Codec.rep, Codec.size_le,
      Codec.bool, Codec.byte]
    omega
  simp only [Lim.fits, t, Par.aw, map_cons, map_nil, sum_cons, sum_nil, Bool.and_eq_true, decide_eq_true_eq]
  omega
end LedgerRules.ChainCircuits
