import MoulinMajority.Counted.Proof.Programs.BackChain
import MoulinMajority.Counted.Proof.Programs.ByteGauss
open Cost Moulin.Sampler MoulinMajority.Counted.Programs.Simulator
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v : Val} {c c' : Code} {m m' : ℕ}
set_option exponentiation.threshold 1100
attribute [local irreducible] Byte.dig Byte.blk Byte.window Byte.bytesAt gaussAt
namespace Back
open MoulinMajority.Counted.Programs.Byte (lo hi lo_lt chainAt chainPair chainAt_made ev_nth hi_bits drawGa_eq)

def down : List ℕ := (weights 20 0).reverse
theorem chain_down : ∀ n < 126, chain n = (down.drop (21 - len n)).reverse ++ [tip n] := by decide +kernel
theorem chain_made : Made 1500 fun g => ∀ E (n : ℕ) s u, lens len s.fst ∧ tips tip s.snd → upto 126 n u → n < 126 →
    Ev E (pair s u) (chain n) Simulator.chain g 3000 := by
  have k := many_heavy (ws := down) (by decide +kernel)
  have l : down.length = 20 := by decide +kernel
  have : Sized (quote (code down)) 1121 := ⟨(size_quote _).trans_le (by omega)⟩
  apply Exists.intro; refine ⟨fun E n s u h h' e => ?_, ?_⟩
  · have L : Ev E (pair s u) len lens (.comp .fst .fst) 3 := ⟨_, _, rfl, h.1, le_rfl⟩
    have T : Ev E (pair s u) tip tips (.comp .snd .fst) 3 := ⟨_, _, rfl, h.2, le_rfl⟩
    have N : Ev E (pair s u) n (upto 126) .snd 1 := ev_snd h'
    have A := ev_cell L N; have B := ev_cell T N
    have D : Ev E (pair s u) down (many (upto heavy) 20) _ 1121 := ⟨_, _, run_quote .., l ▸ k.1, by omega⟩
    have C : Ev E (pair s u) (21 - len n) (sized _) _ _ := Ev.wantCode
    rw [chain_down n e]
    exact (Ev.revAppend (l := down.drop (21 - len n)) inferInstance (inferInstance : Ev E _ [tip n] (many (upto heavy) 1) _ _)).le
      (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem chains_made : Made 20000 fun g => ∀ E (r : Row) u, thin r u →
    Ev E u (weights r.d1.1 r.d1.2, weights r.d2.1 r.d2.2) (_root_.Cost.both Simulator.chain Simulator.chain) g 23000 := by
  obtain ⟨s, g, g'⟩ := exists_ends
  have : Sized (quote s) 16000 := ⟨(size_quote s).le.trans g'⟩
  apply Exists.intro; refine ⟨?_, ?_⟩
  · rintro E _ _ ⟨f, l, l', rfl, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, f = a + 1 := ⟨f - 1, by omega⟩
    have S : Ev E (num (a + 1)) () (fun _ w => w = s) (quote s) 16000 := ⟨_, _, run_quote .., rfl, g'⟩
    have : Has (sized 7) (a + 1) (num (a + 1)) := ⟨rfl, size_lt.2 (by omega)⟩
    have T : Ev E (pair (num (a + 1)) s) () (fun _ w => w = s) .snd 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have A : Ev E (pair (num (a + 1)) s) (2 * a) (upto 126) _ _ :=
      (Ev.wantCode (e := a + 1 + (a + 1) - 2)).as fun _ p => ⟨p.1.trans (congrArg num (by omega)), by omega⟩
    have B : Ev E (pair (num (a + 1)) s) (2 * a + 1) (upto 126) _ _ :=
      (Ev.wantCode (e := a + 1 + (a + 1) - 1)).as fun _ p => ⟨p.1.trans (congrArg num (by omega)), by omega⟩
    rw [(thin_parts a (by omega)).1, (thin_parts a (by omega)).2]
    have K := ((T.via A fun _ u e p => e ▸ chain_made.spec E _ s u g p (by omega)).two
      (T.via B fun _ u e p => e ▸ chain_made.spec E _ s u g p (by omega)))
    have K' := K.as (r' := _root_.Cost.both Simulator.chain Simulator.chain) (e' := (chain (2 * a), chain (2 * a + 1))) fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩
    exact (S.keep fun _ e => e ▸ K').le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Back
open MoulinMajority.Counted.Programs.Byte Byte MoulinMajority.Byte in
theorem thinOf_made : Made (2 ^ 16 + 2 ^ 12) fun g => ∀ E (r : Row) (s : Fin 8 → Stream) u w, thin r u → table stream s w →
    Ev E (pair u w) (ditherOf r (nth s)) (pairs 70) g (11 * 2 ^ 30) := by
  apply Exists.intro; refine ⟨fun E r s u w h h' => ?_, ?_⟩
  · have C := (⟨_, _, rfl, h, le_rfl⟩ : Ev E (pair u w) r thin .fst 1).comp fun _ p => Back.chains_made.spec E r _ p
    have S : Ev E (pair u w) s (table stream) _ _ := ev_snd h'
    have K : ∀ z : Held (_root_.Cost.both (_root_.Cost.both chain chain) (table stream)), Ev E z.w (chainPair z.a) (pairs 70) _ (11 * 2 ^ 30 - 24000) := fun z => by
      have A := ev_fin_fits (E := E) (v := z.w) (n := 5 * 256) (r := sized 70) (f := (chainPair z.a).1) evFixedUpto fun i =>
        have := ev_nth (E := E) (v := pair z.w i.w) (s := z.a.2) (k := lo i.a 2) inferInstance inferInstance ((lo_lt ..).trans (by decide))
        have := (inferInstance : Ev E (pair z.w i.w) (hi i.a 2) _ _ _).tight (hi_bits (i.a.isLt.trans (by decide)))
        (inferInstance : Ev E _ (nth z.a.2 (lo i.a 2), z.a.1.1, hi i.a 2) _ _ _).once (f := fun z => chainAt z.1 z.2.1 z.2.2) (chainAt_made.spec E)
      have B := ev_fin_fits (E := E) (v := z.w) (n := 6 * 256) (r := sized 70) (f := (chainPair z.a).2) evFixedUpto fun i =>
        have := ev_nth (E := E) (v := pair z.w i.w) (s := z.a.2) (k := 4 + lo i.a 2) inferInstance inferInstance (by have := lo_lt i.a 2; omega)
        have := (inferInstance : Ev E (pair z.w i.w) (hi i.a 2) _ _ _).tight (hi_bits (i.a.isLt.trans (by decide)))
        (inferInstance : Ev E _ (nth z.a.2 (4 + lo i.a 2), z.a.1.2, hi i.a 2) _ _ _).once (f := fun z => chainAt z.1 z.2.1 z.2.2) (chainAt_made.spec E)
      exact ((A.two B).as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨⟨p.1, p'.1⟩, by have := p.2; have := p'.2; simp only [Val.size]; omega⟩).le (by decide +kernel)
    have P := (inferInstance : Ev E (pair u w) ((weights r.d1.1 r.d1.2, weights r.d2.1 r.d2.2), s) _ _ _).once K
    refine (P.as fun _ p => ?_).le (by decide)
    simpa only [ditherOf, drawGa_eq, after, chainPair] using p
  · exact Sized.out.trans (by decide +kernel)
instance {r : Row} {s : Fin 8 → Stream} [h : Ev E v r thin c m] [h' : Ev E v s (table stream) c' m'] :
    Ev E v (ditherOf r (nth s)) (pairs 70) (.comp thinOf_made.code (.pair c c')) (m + m' + 1 + 11 * 2 ^ 30 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ thinOf_made.spec E r s u w g g'
end MoulinMajority.Counted.Programs
