import Aggregate.Unregistered.Proof.Key.BlockWitRun
import Aggregate.Unregistered.Proof.Key.Loop

namespace Aggregate.Circuit.Unregistered.Wide

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Zerocheck Aggregate.Circuit.Unregistered.Sh Aggregate.Circuit.Unregistered.Wit

def rho0 : List Octet := List.replicate 32 0

def start (r s : ℕ) : ℕ := (s + 256 * r) * 2 ^ 256 + 31 * 2 ^ 272 + 2 ^ 1343

def topSet (st : List ℕ) (a : ℕ) : Bool :=
  sbitN st (24 * a + 22) && (sbitN st (24 * a + 21) && (sbitN st (24 * a + 20) && (sbitN st (24 * a + 19) &&
    sbitN st (24 * a + 18))))

def packC (a : Lw) : ℕ := packL ((List.range 5).map fun x => colW a (Fin.ofNat 5 x))
def viewC (c : ℕ) (x : Fin 5) : W := BitVec.ofNat 64 (c >>> (64 * x.val))

theorem viewC_packC (a : Lw) (x : Fin 5) : viewC (packC a) x = colW a x := by
  have hx := x.isLt
  rw [viewC, packC, packL_get, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx,
    Option.map_some, Option.getD_some]
  congr 1
  exact Fin.ext (by simp only [Fin.val_ofNat]; omega)

def roundsF : List W → ℕ → ℕ
  | [], s => s
  | rc :: l, s =>
    force (packC (view s)) fun c =>
      force (pack (piW (rhoW fun x y => view s x y ^^^ (viewC c (x - 1) ^^^ (viewC c (x + 1)).rotateLeft 1)))) fun b =>
        force (pack (iotaW rc (chiW (view b)))) (roundsF l)

theorem roundsF_eq : ∀ (l : List W) (s : ℕ), roundsF l s = roundsN l s
  | [], _ => rfl
  | rc :: l, s => by
    rw [roundsF, roundsN, force_eq, force_eq, force_eq, force_eq, roundsF_eq l, view_pack]
    simp only [viewC_packC]
    rfl

def states (f : ℕ → ℕ) (s : ℕ) : List ℕ := [s, f s, f (f s), f (f (f s)), f (f (f (f s))), f (f (f (f (f s))))]

def topCount (f : ℕ → ℕ) (s : ℕ) : ℕ :=
  force (f s) fun s1 => force (f s1) fun s2 => force (f s2) fun s3 =>
    force (f s3) fun s4 => force (f s4) fun s5 => refs (topSet [s, s1, s2, s3, s4, s5]) 280

theorem topCount_eq (f : ℕ → ℕ) (s : ℕ) : topCount f s = refs (topSet (states f s)) 280 := by
  simp only [topCount, force_eq, states]

theorem states_zero (f : ℕ → ℕ) (s : ℕ) : (states f s).getD 0 0 = s := rfl

theorem states_step (f : ℕ → ℕ) (s : ℕ) : ∀ u < 5, f ((states f s).getD u 0) = (states f s).getD (u + 1) 0 := by
  intro u hu
  interval_cases u <;> rfl

theorem top_of_refused (st : List ℕ) (a : ℕ) (h : 8380417 ≤ dnumN st a) : topSet st a = true := by
  have hb : ∀ e, (sbitN st (24 * a + e)).toNat ≤ 1 := fun e => Bool.toNat_le _
  have key : ∀ e, (sbitN st (24 * a + e)).toNat = 1 → sbitN st (24 * a + e) = true := fun e he => by
    cases hx : sbitN st (24 * a + e) <;> simp_all
  have one (x : ℕ) : [x].sum = x := List.sum_singleton
  simp only [dnumN, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, one] at h
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
  have h6 := hb 6; have h7 := hb 7; have h8 := hb 8; have h9 := hb 9; have h10 := hb 10; have h11 := hb 11
  have h12 := hb 12; have h13 := hb 13; have h14 := hb 14; have h15 := hb 15; have h16 := hb 16; have h17 := hb 17
  have h18 := hb 18; have h19 := hb 19; have h20 := hb 20; have h21 := hb 21; have h22 := hb 22
  rw [topSet, key 22 (by omega), key 21 (by omega), key 20 (by omega), key 19 (by omega), key 18 (by omega)]
  rfl

theorem refs_mono (f g : ℕ → Bool) (n : ℕ) (h : ∀ a < n, f a = true → g a = true) : refs f n ≤ refs g n := by
  unfold refs
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun a ha => h a (List.mem_range.1 ha)

def fitsB (r s : ℕ) : Bool :=
  (List.range 1600).all (fun i => padBit (seedOf rho0 r s) i == (start r s).testBit i) &&
    Nat.ble (topCount (roundsF RC) (start r s)) 24

theorem fits_of_test (r s : ℕ) (h : fitsB r s = true) : ∃ a, ∃ n ≤ 24, RejNTTPoly (seedOf rho0 r s) a n := by
  rw [fitsB, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, topCount_eq, funext (roundsF_eq RC)] at h
  have hd := draw_of_states (seedOf rho0 r s) (by simp [seedOf, rho0, integerToBytes]) (states (roundsN RC) (start r s))
    (fun i hi => by rw [states_zero]; exact eq_of_beq (h.1 i (List.mem_range.2 hi))) (states_step _ _)
  obtain ⟨n, hn, hr⟩ := loop_facts.2.1 (seedOf rho0 r s) (le_trans (refs_mono _ _ _ fun a ha hx => by
    rw [hd a ha, drawN] at hx
    refine top_of_refused _ _ ?_
    by_contra hlt
    rw [if_neg hlt] at hx
    exact absurd hx (by simp)) h.2)
  exact ⟨_, n, hn, hr⟩

end Aggregate.Circuit.Unregistered.Wide
