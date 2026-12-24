import Rime.Counted.Proof.Outer.Mark
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Outer
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans)
open Cost.Data (code)
open Rime.Counted.Library.Programs (atop port tuple)
open scoped ENNReal
open Rime.Shake (Move marker)
set_option maxRecDepth 8000
variable {x : Caps}

def markLast (x : Caps) : Code := .comp (.pair .snd (.comp .snd (.comp .fst .fst))) (.pair .id (.ite (.comp .fst atPar)
  (.comp (recCode x) (.pair (.comp .snd atPar) (.comp .fst .fst)))
  (.comp (.pair .fst (.pair (.comp .fst .snd) (.comp (bads_made x).code (.comp .snd .snd)))) (.comp .fst .fst))))
def markReduction (x : Caps) : Reduction := ⟨.pair .id (.pair .id (.num 0)), .id, markHost x, markLast x⟩
def markMove (x : Caps) : Price :=
  { a := 136600000 + 5 * (x.b * (x.lam + 83)), β := 651, call := 17, bit := 437994, long := 1, op := 1, req := 1 }
def markOut (x : Caps) : Price := { a := 66200000 + 5 * (x.b * (x.lam + 83)), β := 650, call := 8, bit := 437994, long := 1 }
theorem last_ex {E δ φ κ a j s t} [Lends E x φ] [Scheme E x κ] [A : Fact (a + 2 ^ 14 ≤ φ.β)] {f : Shake.Output x.ρ x.W Bytes}
    (hb : (code f).size ≤ a) (hs : noted a j s t) : _root_.Cost.Ex E δ (atop E (midPort x φ)) (pair (code f) t) ((marker x.C x.S).last f s) (sized φ.β)
      (markLast x) (certWork x κ φ a + 450) := by
  have size : (code f).size = (code f.record).size + (code (f.ctx, f.msg, f.sig)).size + 1 := rfl
  have h := hs.2.1; have := A.out
  refine Ex.mono (ex_map (r := sized (α := RecoveryData x.G) ((code f.record).size + 4700)) (n := certWork x κ φ a + 430) (n' := 7) ?_
    fun y _ g => ?_) (fun _ _ => id) (by omega)
  · cases e : s.params with
    | none =>
      rw [e] at h
      have w : 114750 ≤ certWork x κ φ a := by rw [certWork, certsWork]; exact le_add_left (by decide)
      have r₁ : Ev E (code f.record) f.record.V exact .fst 1 := Ev.by rfl rfl
      have r₂ : Ev E (code f.record) f.record.pub exact (.comp .fst .snd) 3 := Ev.by rfl rfl
      have r₃ := evAfter (c' := .comp .snd .snd) (v := code f.record) (k := 3) ((bads_made x).spec E Box f.record.seals) rfl
      have r₄ : Ev E (code f.record) (⟨f.record.V, f.record.pub, fun j => ((f.record.seals j).1, Shake.bad)⟩ : RecoveryData x.G)
          (sized ((code f.record).size + 4700)) _ _ := (r₁.two (r₂.two r₃)).as (by
        rintro _ ⟨_, _, rfl, rfl, _, u, rfl, rfl, e, g⟩
        refine ⟨by rw [e]; rfl, ?_⟩
        change _ ≤ (code f.record.V).size + ((code f.record.pub).size + (code (α := Certs x Bytes) f.record.seals).size + 1) + 1 + _
        simp only [Val.size]; omega)
      exact Ex.mono (ex_else (m := 7) (ran rfl (congrArg Val.fst h)) (Ex.pure (h := evAfter (k := 3) r₄ rfl))) (fun _ _ => id) (by omega)
    | some p =>
      rw [e] at h
      exact Ex.mono (ex_then (k := 0) (m := 7) (ran rfl h.1) (ex_after 20 (k := 11) (rec_ex (a := a) h.2.2 (by omega)) (by rw [← h.2.1.1]; rfl)))
        (fun _ _ => id) (by omega)
  · obtain ⟨rfl, g⟩ := g
    refine Ev.by rfl ⟨rfl, ?_⟩
    change (code y).size + (code (f.ctx, f.msg, f.sig)).size + 1 ≤ _; omega
theorem marker_cert (x : Caps) : MarkerCert x 29600 (markMove x) (markOut x) { verify := 5, calls := 5 } 0 := by
  refine ⟨markReduction x, ?_, fun E φ L δ _ N u hN κ _ hB => ⟨fun j _ => noted (φ.β - 2 ^ 14) j, fun i w hw => ?_, ?_, ?_, ?_⟩⟩
  · have a := Sized.out (c := markHost x) (self := by
      unfold markHost markMoves deliverCode goCode nameTest settleCode replyCode recCode; infer_instance)
    have b := Sized.out (c := markLast x) (self := by unfold markLast recCode; infer_instance)
    refine (Nat.add_le_add (Nat.add_le_add_left a _) b).trans ?_
    simp only [markReduction, Code.size]; decide +kernel
  · exact .ret ⟨hw, 0, ⟨hw, rfl, ⟨rfl, le_rfl⟩, fun _ => get_zero _⟩, show 5 ≤ 16 by decide⟩
  · rintro j - (z | y) v s t k h hc
    · cases hc.2.1
    · cases h
  all_goals have A : Fact (φ.β - 2 ^ 14 + 2 ^ 14 ≤ φ.β) := ⟨by omega⟩
  all_goals have long : φ.bit * (φ.β - 2 ^ 14) ≤ φ.long := (Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans (Nat.mul_comm .. ▸ L.long.1)
  · rintro j hj (z | y) v s t k h ⟨e, -, hb⟩ hs
    · exact absurd rfl h
    obtain rfl := Sum.inl.inj e
    have hy : (code y).size ≤ φ.β - 2 ^ 14 := (le_pair hb).2.trans (by omega)
    have fin {n} (P : Plays E δ φ (φ.β - 2 ^ 14) y n)
        (hn : n ≤ (markMove x).at φ + Uses.at x { verify := 5, calls := 5 } κ φ + 0 * (φ.β / 8) ^ 2) :=
      (P j s t (hj.trans hN) hy hs).out.mono (P' := fun r (z : Val × ℕ) g => sized (2 ^ 24) r.1 z.1.fst ∧ ∃ k', noted (φ.β - 2 ^ 14) (j + 1) r.2 z.1.snd ∧
        z.2 + g + k' ≤ (markMove x).at φ + Uses.at x { verify := 5, calls := 5 } κ φ + 0 * (φ.β / 8) ^ 2 + k)
        fun _ _ _ ⟨h1, h2⟩ => ⟨h1.1, 0, h1.2, by omega⟩
    cases y with
    | name p => exact fin (plays_name p) (by simp only [markMove, Price.at]; omega)
    | start i => exact fin (plays_start i) (by simp only [markMove, Price.at]; omega)
    | deliver m r => exact fin (plays_deliver m r) (by simp only [markMove, Price.at, Uses.at, twoWork, light, verifying, Nat.add_mul]; omega)
    | recover i r => exact fin (plays_recover i r) (by simp only [markMove, Price.at, Uses.at, certWork, certsWork, light, verifying, Nat.add_mul]; omega)
    | ack i d => exact fin (plays_ack i d) (by simp only [markMove, Price.at]; omega)
    | request m y => exact fin (plays_request m y) (by simp only [markMove, Price.at]; omega)
  · rintro j - f _ s t k ⟨rfl, hb⟩ hs
    have key := last_ex (E := E) (δ := δ) (φ := φ) hb hs
    refine key.out.mono fun _ _ _ ⟨h1, h2⟩ => ⟨h1, ?_⟩
    simp only [markOut, Price.at, Uses.at, certWork, certsWork, light, verifying, Nat.add_mul] at *; omega
end Rime.Counted.Outer
