import WordProgramProof.WitnessLedger
/-! COMPLETE on words: members at rising places (a head needs max(1, t)), then any further rows, meet L; with the chain of their (al, ask) the cell has a true unit. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List TowerProofs.SlotPrograms
section
variable {W : Type} [DecidableEq W] {o : Ops W}
theorem riseE_full (hd : Bool) (t : UInt64) (kr : W) (s u : List (Row W UInt64 Bool)) (c : ∀ r ∈ s, ∀ g, (r.up (val o) g kr).2.ok) : ∀ (j : Nat) p, j + s.length + u.length < 2 ^ 64 →
    t.toNat ≤ j + s.length + u.length → (hd → t.toNat ≤ j + s.length) → (p :: s.map (·.place (val o))).Pairwise (· < ·) → allOk (riseE (val o) hd t kr j p (s ++ u)) := by
  induction s with
  | nil =>
    induction u with
    | nil => intro j p a b _ _; exact forall_mem_singleton.2 (by rw [Chk.ok, lt_val (j := j) a, decide_eq_false (Nat.not_lt.2 (show _ ≤ j from b))]; rfl)
    | cons k u ih =>
      intro j p a b e _
      simp only [nil_append, riseE, allOk, forall_mem_cons, length_cons, length_nil] at *
      have g : (val o).and hd ((val o).lt ((val o).cN (.ofNat j)) t) = false := by rw [lt_val (by omega)]; cases hd; rfl; simpa [val] using e rfl
      rw [g]; exact ⟨rfl, rfl, ih _ _ (by omega) (by omega) (fun h => by have := e h; omega) (by simp)⟩
  | cons k s ih =>
    intro j p a b e q
    simp only [cons_append, map_cons, riseE, allOk, forall_mem_cons, length_cons] at *
    have q := pairwise_cons.1 q
    exact ⟨c.1 _, Bool.or_eq_true_iff.2 (.inr (decide_eq_true (q.1 _ (.head _)))), ih c.2 _ _ (by omega) (by omega) (fun h => by have := e h; omega) q.2⟩
variable (o) in
/-- member i of p with the coin al i -/
def rowE (d : Nat) (p : Quo W) (al : Nat → W) (i : Nat) : Row W UInt64 Bool := let k := p.ks.getD i (zero o, zero o); ⟨[k.1, k.2, al i], [], [], pathOf o DomainTagNumber.kn d (p.lv o) i⟩
theorem e_full {d alg al} {p : Quo W} (hd : Bool) (s : List Nat) (u : List (Row W UInt64 Bool)) (rl : s.length + u.length < 2 ^ 64) (dl : d ≤ 64) (n : p.ks.length ≤ 2 ^ d)
    (a : ∀ i ∈ s, i < p.ks.length) (q : s.Pairwise (· < ·)) (r0 : 0 < s.length + u.length) (b : p.t.toNat ≤ s.length + u.length) (e : hd → s ≠ [] ∧ p.t.toNat ≤ s.length) :
    allOk (eMet (val o) alg d hd (p.au o d alg) (headW o d p :: (s.map (rowE o d p al) ++ u))) := by
  have c : ∀ r ∈ s.map (rowE o d p al), ∀ g, (r.up (val o) g (root o DomainTagNumber.kn d (p.lv o))).2.ok := by
    simp only [forall_mem_map]; intro k h g
    have := (path_tr (o := o) DomainTagNumber.kn d (p.lv o) k (by simpa [Quo.lv] using a k h) (by have := a k h; omega)).1
    exact Bool.or_eq_true_iff.2 (.inr (by simpa [rowE, Row.lf, Row.key, Row.snd, getD_eq_getElem?_getD, a k h, Quo.lv, val] using this))
  have v : ((s.map (rowE o d p al)).map (·.place (val o))).Pairwise (· < ·) := pairwise_map.2 (pairwise_map.2 (q.imp_of_mem fun {x y} hx hy z => by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) dl; have := a x hx; have := a y hy
    simp only [Row.place, rowE, val, ofBits]
    rw [path_idx _ _ _ _ _ (by omega), path_idx _ _ _ _ _ (by omega), UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega))
  have h : (Chk.eqW (N := UInt64) (val o).tt (p.au o d alg) (auOf (val o) alg d p.t (headW o d p).ws)).ok := by simp [Chk.ok, Quo.au, headW]
  cases s with
  | nil =>
    obtain rfl : hd = false := by cases hd; rfl; exact ((e rfl).1 rfl).elim
    cases u with
    | nil => cases r0
    | cons x u => exact forall_mem_cons.2 ⟨h, forall_mem_cons.2 ⟨rfl, riseE_full false p.t _ [] u nofun 1 _ (by simp at rl ⊢; omega) (by simp at b ⊢; omega) nofun (by simp)⟩⟩
  | cons x s =>
    have c := forall_mem_cons.1 c
    exact forall_mem_cons.2 ⟨h, forall_mem_cons.2 ⟨c.1 _, riseE_full hd p.t _ _ u c.2 1 _ (by simp at rl ⊢; omega) (by simp at b ⊢; omega) (fun g => by have := (e g).2; simp at this ⊢; omega) v⟩⟩
/-- an opened cell of the range, linked to the cell before it unless it is the first, with such rows, meets every check of L -/
theorem l_full {P d} {x : SPub W U} {w : Lw W} {rs} (a : x.A = openA (val o) P w.au w.z w.rest w.blinds w.lo w.hi) (k : x.k < w.hi ∧ w.hi < 65536)
    (h : if w.hd then x.k = w.lo else w.lo < x.k ∧ x.Ap = openA (val o) P w.au w.zP w.restP w.blindsP w.lo w.hi) (m : allOk (eMet (val o) 1 d w.hd w.au rs)) : P.ok (OIn.cksE (val o) P d (x, w, rs)) = true := by
  refine all_eq_true.2 fun c u => Bool.or_eq_true_iff.2 (.inr (forall_mem_append.2 ⟨?_, m⟩ c u))
  cases e : w.hd <;> simp only [e, Bool.false_eq_true, ite_true, ite_false] at h <;> simp [Lcore, Chk.ok, e, ← a, h, val, Alg.tt] <;> simp_all [val]
end
/-- EITHER ORDER: an input i of L with m = 0 whose rows hold (al, H_tk(ask)) serves EVERY txid: chain words and L's input do not read it -/
theorem eu_full {net chid o P r d} {i : OIn W4 U Bool} {a : Nat → (W4 × W4) × W4} (sh : Tr.oin.map unit i = OIn.blank P r d) (ck : P.ok (i.cksE (val o) P d) = true) (m : i.1.m = .z)
    (rw : (i.2.2.tail.map fun y => (y.al (val o), y.tk (val o))) = (range r).map fun n => ((a n).2, tkOf net chid (a n).1)) : ∃ c, ∀ tx, EU.Ok net chid o P r d ⟨{ i.1 with m := tx }, i, c, tx, a⟩ :=
  ⟨fun n => cvOf net chid (i.1.head (val o) .z ++ (range n).map fun n => ((a n).2, tkOf net chid (a n).1)), fun _ => ⟨sh, ck, by rw [OIn.blocks, m, rw], fun n _ => by
    simp only [range_succ, map_append, ← append_assoc, cvOf, CompiledCircuits.pairs, flatMap_append (ys := map _ [n])]; exact chn_app [(a n).2, tkOf net chid (a n).1] _ _, rfl⟩⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.e_full
#print axioms LedgerRules.Safe.l_full
#print axioms LedgerRules.Safe.eu_full
