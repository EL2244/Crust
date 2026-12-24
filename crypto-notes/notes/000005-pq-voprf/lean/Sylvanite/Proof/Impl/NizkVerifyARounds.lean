import Sylvanite.Proof.Impl.NizkEq
import Sylvanite.Proof.Impl.NizkDecsOpen
import Sylvanite.Proof.Impl.NizkChal
/-! The verifier's reading of the sumcheck rounds. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Impl.Merkle
variable {q : ℕ} [Fact q.Prime] {z : zq.Zq} {B : ℕ} {p : nizk_a.ParamsA} [NeZero p.e.val]

theorem unpackF_spec' (h : Zq.WF z q) (n : Usize) (pf : Slice U64) (off : Usize) {N : ℕ} (hN : n.val = N)
    (hn : N ≤ 2 ^ 24) (ho : off.val ≤ pf.length) :
    pack.unpack z.bits n z.q pf off ⦃ r => Option.Rel (fun (v : VecU) o => IsVec q N v.val (ext0 o.1))
      r (secF q z.bits.val N ((wordsV pf.val).drop off.val)) ⦄ := by
  subst hN
  refine WP.spec_mono (unpackF_spec h n pf off hn ho) fun r hr => ?_
  generalize secF q z.bits.val n.val _ = o at hr
  cases hr with
  | some h => exact .some h.1
  | none => exact .none

theorem wordsV_slice (l : List U64) (a b : ℕ) : wordsV (l.slice a b) = ((wordsV l).drop a).take (b - a) := by
  simp [wordsV, List.slice]

/-- The challenge read from a stream. -/
noncomputable def decR (p : nizk_a.ParamsA) [NeZero p.e.val] (bits : ℕ) (x : Raw B) :
    Option (Kx p.e.val (p.beta.val : ZMod q)) :=
  (Raw.unif q bits p.e.val x).map (Kx.basis p.e.val (p.beta.val : ZMod q)).equivFun.symm

/-- Round `j` parses to `S` and is followed by the admissible challenge `r`. -/
def RoundOk (p : nizk_a.ParamsA) [NeZero p.e.val] (B bits : ℕ) (ws : List Word) (off : ℕ) (H : ℕ → Digest) (j : ℕ)
    (S : Fin (p.e.val + p.e.val) → ZMod q) (r : Kx p.e.val (p.beta.val : ZMod q)) : Prop :=
  (secF q bits (p.e.val + p.e.val) (ws.drop (off + j * packedWords bits (2 * p.e.val)))).map (·.1) = some S ∧
    decR p bits (rawChal (Decs.dom p.decs) B (3 + j) (H (3 + j))) = some r ∧ r ≠ 0 ∧ r ≠ 1

def RoundsRep (p : nizk_a.ParamsA) [NeZero p.e.val] (B bits : ℕ) (ws : List Word) (off : ℕ) (H : ℕ → Digest) (n : ℕ)
    (ms rs : List VecU) (h : Dg) : Prop :=
  ∃ (S : ℕ → Fin (p.e.val + p.e.val) → ZMod q) (r : ℕ → Kx p.e.val (p.beta.val : ZMod q)),
    (∀ j < n, RoundOk p B bits ws off H j (S j) (r j)) ∧ IsMat q n (p.e.val + p.e.val) ms (fun j => ext0 (S j)) ∧
    IsMat q n p.e.val rs (fun j => kco (r j)) ∧ digestV h = H (2 + n)

theorem read_rounds_spec (h : Zq.WF z q) (hp : ParamsA.WF q p B) (pf : Slice U64) (off : Usize) (h0 : Dg)
    (H : ℕ → Digest) (hl : off.val + p.mu.val * packedWords z.bits.val (2 * p.e.val) ≤ pf.length)
    (hH0 : digestV h0 = H 2)
    (hH : ∀ j < p.mu.val, H (3 + j) = hAbs (Decs.dom p.decs) (2 + j) (H (2 + j))
      (((wordsV pf.val).drop (off.val + j * packedWords z.bits.val (2 * p.e.val))).take
        (packedWords z.bits.val (2 * p.e.val)))) :
    nizk_a.read_rounds z p pf off h0 ⦃ o => match o with
      | none => ∃ j < p.mu.val, ∀ S r, ¬ RoundOk (q := q) p B z.bits.val (wordsV pf.val) off.val H j S r
      | some x => RoundsRep (q := q) p B z.bits.val (wordsV pf.val) off.val H p.mu.val x.1.val x.2.1.val x.2.2 ⦄ := by
  have he := hp.ext.le
  have hmu := hp.mu
  have big := usize_big
  have hb : z.bits.val ≤ 48 := by
    have := h.bits_lo; have := h.lt48
    by_contra hh
    have : 2 ^ 48 ≤ 2 ^ (z.bits.val - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  unfold nizk_a.read_rounds
  step as ⟨i, hi⟩
  have : i.val * z.bits.val ≤ 16 * 48 := Nat.mul_le_mul (by omega) hb
  step as ⟨mw, hmw⟩
  rw [hi] at hmw
  step as ⟨i1, _⟩
  step as ⟨i2, _⟩
  have loop : nizk_a.read_rounds_loop z.q z.bits z.small z.c z.qi z.mu z.t24 z.t32 z.t58 z.t64 p.decs p.k p.m p.mu
      p.e p.beta p.ext p.nw p.ne p.p1 p.p2 p.shape pf mw h0 (alloc.vec.Vec.with_capacity _ i1)
      (alloc.vec.Vec.with_capacity _ i2) off true 0#u32 ⦃ h' ms rs ok =>
        if ok then RoundsRep (q := q) p B z.bits.val (wordsV pf.val) off.val H p.mu.val ms.val rs.val h'
        else ∃ j < p.mu.val, ∀ S r, ¬ RoundOk (q := q) p B z.bits.val (wordsV pf.val) off.val H j S r ⦄ := by
    unfold nizk_a.read_rounds_loop
    apply loop.spec_decr_nat (fun (s : Dg × alloc.vec.Vec VecU × alloc.vec.Vec VecU × Usize × Bool × U32) =>
        p.mu.val - s.2.2.2.2.2.val)
      (fun s => s.2.2.2.2.2.val ≤ p.mu.val ∧ s.2.2.2.1.val = off.val + s.2.2.2.2.2.val * mw.val ∧
        if s.2.2.2.2.1 then
          RoundsRep (q := q) p B z.bits.val (wordsV pf.val) off.val H s.2.2.2.2.2.val s.2.1.val s.2.2.1.val s.1
        else ∃ j < p.mu.val, ∀ S r, ¬ RoundOk (q := q) p B z.bits.val (wordsV pf.val) off.val H j S r)
    · rintro ⟨d, ms, rs, o, ok, j⟩ ⟨a1, a2, a3⟩
      dsimp only at a1 a2 a3 ⊢
      unfold nizk_a.read_rounds_loop.body
      split
      · have hj : j.val < p.mu.val := by scalar_tac
        have hle : o.val + mw.val ≤ pf.length := by
          have : (j.val + 1) * mw.val ≤ p.mu.val * mw.val := Nat.mul_le_mul_right _ hj
          rw [← hmw] at hl; rw [a2]; linarith
        have hpf : pf.length ≤ Usize.max := pf.property
        split
        · rename_i hok
          rw [if_pos hok] at a3
          obtain ⟨S, r, b1, b2, b3, b4⟩ := a3
          step as ⟨i12, h12⟩
          step with unpackF_spec' h (N := p.e.val + p.e.val) as ⟨o1, ho1⟩
          have fin : ∀ (h1 : Dg) (ms1 rs2 : alloc.vec.Vec VecU) (ok2 : Bool),
              (if ok2 then RoundsRep (q := q) p B z.bits.val (wordsV pf.val) off.val H (j.val + 1) ms1.val rs2.val h1
                else ∀ S r, ¬ RoundOk (q := q) p B z.bits.val (wordsV pf.val) off.val H j.val S r) →
              (do let o2 ← o + mw
                  let j1 ← j + 1#u32
                  Result.ok (ControlFlow.cont (β := Dg × alloc.vec.Vec VecU × alloc.vec.Vec VecU × Bool)
                    (h1, ms1, rs2, o2, ok2, j1))) ⦃ x => match x with
                | .done y => False
                | .cont s => s.2.2.2.2.2.val ≤ p.mu.val ∧ s.2.2.2.1.val = off.val + s.2.2.2.2.2.val * mw.val ∧
                  (if s.2.2.2.2.1 then
                    RoundsRep (q := q) p B z.bits.val (wordsV pf.val) off.val H s.2.2.2.2.2.val s.2.1.val s.2.2.1.val s.1
                  else ∃ j < p.mu.val, ∀ S r, ¬ RoundOk (q := q) p B z.bits.val (wordsV pf.val) off.val H j S r) ∧
                  p.mu.val - s.2.2.2.2.2.val < p.mu.val - j.val ⦄ := by
            intro h1 ms1 rs2 ok2 hh
            step as ⟨o2, ho2⟩
            step as ⟨j1, hj1⟩
            refine ⟨by omega, by rw [ho2, hj1, a2]; ring, ?_, by omega⟩
            rw [hj1]
            cases ok2
            exacts [⟨_, hj, hh⟩, hh]
          rw [a2, hmw] at ho1
          generalize hsec : secF q z.bits.val _ _ = sec at ho1
          cases ho1 with
          | none =>
            simp only [bind_tc_ok, uncurry_apply_pair]
            refine WP.spec_mono (fin _ _ _ false fun S r hh => ?_) ?_
            · have := hh.1; rw [hsec] at this; cases this
            · rintro (x | x) hx; exacts [hx, hx.elim]
          | @some m sec hm =>
            simp only [bind_assoc_eq]
            step as ⟨i13, h13⟩
            have e13 : i13.val = j.val := by rw [h13]; simp
            step as ⟨i14, h14⟩
            step as ⟨i15, h15⟩
            step with range_spec as ⟨s1, hs1⟩
            step with absorb_spec hp.decs as ⟨h2, hh2⟩
            have l2 := b2.len
            have l3 := b3.len
            step as ⟨ms2, hms2⟩
            step as ⟨i16, h16⟩
            have e16 : i16.val = j.val := by rw [h16]; simp
            step as ⟨i17, h17⟩
            have eH : digestV h2 = H (3 + j.val) := by
              rw [hh2, hH _ hj, h14, e13, b4, hs1, wordsV_slice, h15, a2, hmw, Nat.add_sub_cancel_left]
            step with challenge_spec h p hp as ⟨o2, ho2⟩
            rw [h17, e16, eH] at ho2
            cases o2 with
            | none =>
              simp only [bind_tc_ok, uncurry_apply_pair]
              refine WP.spec_mono (fin _ _ _ false fun S r hh => ?_) ?_
              · rcases ho2 r hh.2.1 with e | e
                exacts [hh.2.2.1 e, hh.2.2.2 e]
              · rintro (x | x) hx; exacts [hx, hx.elim]
            | some v =>
              obtain ⟨c, c1, c2, c3, c4⟩ := ho2
              simp only [bind_assoc_eq]
              step as ⟨rs3, hrs3⟩
              refine WP.spec_mono (fin _ _ _ true ⟨Function.update S j.val sec.1, Function.update r j.val c,
                fun k hk => ?_, ?_, ?_, eH.trans (by rw [add_comm 2, add_comm 3])⟩) ?_
              · by_cases e : k = j.val
                · subst e
                  simp only [Function.update_self]
                  exact ⟨by rw [hsec]; rfl, c1, c2, c3⟩
                · simp only [Function.update_of_ne e]; exact b1 k (by omega)
              · rw [hms2]
                refine IsMat.push (b2.congr fun k hk _ _ => ?_) (by simpa using hm)
                rw [Function.update_of_ne (by omega)]
              · rw [hrs3]
                refine IsMat.push (b3.congr fun k hk _ _ => ?_) (by rw [Function.update_self]; exact c4)
                rw [Function.update_of_ne (by omega)]
              · rintro (x | x) hx; exacts [hx, hx.elim]
        · rename_i hok
          rw [if_neg hok] at a3
          simpa using a3
      · obtain e : j.val = p.mu.val := by scalar_tac
        rw [e] at a3
        simpa using a3
    · refine ⟨by simp, by simp, ?_⟩
      simp only [if_true, val_with_capacity]
      exact ⟨fun _ => 0, fun _ => 0, by simp, .nil _ _, .nil _ _, hH0⟩
  step with loop as ⟨h', ms, rs, ok, hh⟩
  cases ok <;> simpa using hh

end Sylvanite.Impl
