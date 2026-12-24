-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.SimBatch`.
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatRead
import MoulinMajority.Adaptive.Counted.Proof.Code.SimAim
import MoulinMajority.Adaptive.Counted.Proof.Code.SimTotal
import MoulinMajority.Counted.Proof.Programs.BoxBase
open Cost Moulin
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code.Simulator
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
variable {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

def liveOf (K : ℕ) (S : Finset ℕ) (k : ℕ) : ℕ := ((List.range K).filter (· ∉ S)).getD k 0
theorem liveOf_lt {K : ℕ} (h : K ≤ 64) (S : Finset ℕ) (k : ℕ) : liveOf K S k ≤ 63 := by
  unfold liveOf; rw [List.getD_eq_getElem?_getD]
  cases e : ((List.range K).filter (· ∉ S))[k]? with
  | none => simp
  | some y => have := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? e)).1; simp; omega
theorem liveOf_made : Made (2 ^ 11) fun g => ∀ E (z : Held (Cost.both (upto 64) audits)),
    Ev E z.w (liveOf z.a.1 z.a.2) (lower 32 (upto 63)) g (2 ^ 20) :=
  ⟨_, fun E z => by
    have L : Ev E z.w (List.range z.a.1) _ _ _ := inferInstance
    have S : Ev E z.w (z.a.2.sort (· ≤ ·)) _ _ _ := inferInstance
    have h1 := (ev_pair L S).once (f := fun y => y.1.filter fun x => decide (¬ x ∈ y.2)) fun _ => inferInstance
    simp only [mem_sort] at h1
    exact ((h1.once (f := fun l k => l.getD k 0) fun l => ev_lower (ev_upto (N := 32) (by decide)) fun i _ => Ev.wantCode).as
      fun _ p i e => ⟨(p i e).1, liveOf_lt z.ok.1.2 _ _⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

theorem ev_live {f : ℕ → ℕ} {i : ℕ} (h : Ev E v f (lower 32 (upto 63)) c m) (h' : Ev E v i (upto 31) c' m') :
    Ev E v (f i) (upto 63) (ap .get c c') (m + m' + 1 + 2 * wd 31 + 1) := ev_at h (h'.as fun _ => upto_sized) (Nat.lt_succ_of_le h'.most)

def offset (x : Vals) (sh : ℕ → Fp) (j : ℕ) : Both Fp := both fun k => (x k).1 - sh (2816 * j + k)
theorem offset_made : Made (2 ^ 11) fun g => ∀ E (z : Held (Cost.both vals (Cost.both vecP (upto 63)))),
    Ev E z.w (offset z.a.1 z.a.2.1 z.a.2.2) (fits (2 ^ 19) (Cost.both (table fp) (table fp))) g (2 ^ 26) :=
  ⟨_, fun E z => by
    have A : Ev E z.w (fun k : Fin (5 * 256) => (z.a.1 k).1 - z.a.2.1 (2816 * z.a.2.2 + k)) (fits (2 ^ 17) (table fp)) _ _ := Ev.want
    have B : Ev E z.w (fun k : Fin (6 * 256) => (z.a.1 (1280 + k)).1 - z.a.2.1 (2816 * z.a.2.2 + (1280 + k))) (fits (2 ^ 18) (table fp)) _ _ :=
      Ev.want
    exact ((A.two B).as fun _ ⟨x, y, e, p, p'⟩ => e ▸ ⟨⟨p.1, p'.1⟩, by have := p.2; have := p'.2; simp only [Val.size]; omega⟩).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev Stock := ℕ × ℕ × OutputShares × (ℕ → Fp) × (ℕ → ℕ)
abbrev stock : Cost.Rep Stock := Cost.both (sized (2 ^ 16)) (Cost.both cnt (Cost.both keep (Cost.both vecP (lower 32 (upto 63)))))
def blockAt (z : Stock) (b : ℕ) : OverIdeal Bool := (·.isSome) <$> under z.1 (.use (.block (8 * z.2.1 + b) fun i =>
  offset (z.2.2.1 (.nonce (4 * b + i))) z.2.2.2.1 (z.2.2.2.2 (4 * b + i))))
theorem ev_offset {x sh j} (h : Ev E v (x, sh, j) (Cost.both vals (Cost.both vecP (upto 63))) c m) :
    Ev E v (offset x sh j) (fits (2 ^ 19) (Cost.both (table fp) (table fp))) (.comp offset_made.code c) (m + 2 ^ 26 + 1) :=
  h.comp fun w p => offset_made.spec E ⟨_, w, p⟩
theorem blockAt_made : Made (2 ^ 12) fun g => ∀ E β φ δ (z : Held stock) (b : Held (upto 7)),
    Cost.Ex E δ (boxPort β φ) (pair z.w b.w) (blockAt z.a b.a) any g (2 ^ 29 + φ.move) := by
  apply Exists.intro; refine ⟨fun E β φ δ z b => ?_, ?_⟩
  · have one (i : Held (sized (wd 4) : Cost.Rep (Fin 4))) := (Ev.wantCode (E := E) (v := pair (pair z.w b.w) i.w) (e := 4 * b.a + i.a.val)).upto
      (show _ ≤ 31 by have := b.ok.2; omega)
    have cell (y : Held (upto 31)) (u) := ev_offset (E := E) (v := pair (pair (pair z.w b.w) u) y.w) (x := z.a.2.2.1 (.nonce y.a))
      (sh := z.a.2.2.2.1) (j := z.a.2.2.2.2 y.a) (ev_pair inferInstance (ev_pair Ev.want (ev_live inferInstance (ev_snd y.ok))))
    have A := (ev_fin_fits (f := fun i : Fin 4 => offset (z.a.2.2.1 (.nonce (4 * b.a + i))) z.a.2.2.2.1 (z.a.2.2.2.2 (4 * b.a + i)))
      (v := pair z.w b.w) (ev_upto (N := 4) (by decide)) fun i => (one i).keep fun u p => cell ⟨_, u, p⟩ i.w).as
      (r' := fits (2 ^ 22) (table (Cost.both (table fp) (table fp)))) fun _ p => ⟨fun i => (p.1 i).1, p.2.trans (by decide)⟩
    have N := (Ev.wantCode (E := E) (v := pair z.w b.w) (e := 8 * z.a.2.1 + b.a)).as (r' := sized 320) fun _ => sized_le (by decide +kernel)
    refine ((ex_under (of := z.a.1) inferInstance (ev_block N A)).mapThrough' (r' := any) (c' := .id) (n' := 1)
      fun _ => ⟨_, _, rfl, trivial, le_rfl⟩).mono (fun _ _ => id) ?_
    simp only [wd_eq, Code.sizes, show Nat.size 7 = 3 ∧ Nat.size 31 = 5 by decide +kernel]; omega
  · exact Sized.out.trans (by decide +kernel)

theorem flatQ_made : Made (2 ^ 11) fun g => ∀ E (z : Held (pairs 72)), Ev E z.w (ofQ fun k => ((flat z.a k : ℤ) : Fq)) vals g (2 ^ 25) :=
  ⟨_, fun E z => by
    have e (k : ℕ) : ((flat z.a k : ℤ) : Fq) = if h : k < 5 * 256 then (z.a.1 ⟨k, h⟩ : Fq) else
        if h : k - 1280 < 6 * 256 then (z.a.2 ⟨k - 1280, h⟩ : Fq) else 0 := by
      unfold flat nth; split_ifs <;> rfl
    have := Has.mk z.ok.1
    exact (ev_vals (ev_upto (N := 2816) (by decide)) (by decide) (fun i _ => by simp only [ofQ, e]; exact Code.ev_twin inferInstance)
      fun i l => by simp only [ofQ, e]; rw [dif_neg (by omega), dif_neg (by omega)]; rfl).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def lessY (x : Vals) (y : Pair) : Vals := ofQ fun k => (x k).2 - (flat y k : ℤ)
theorem lessY_made : Made (2 ^ 12) fun g => ∀ E (z : Held (Cost.both vals (pairs 72))), Ev E z.w (lessY z.a.1 z.a.2) vals g (2 ^ 36) :=
  ⟨_, fun E z => by
    have F := call1 (f := fun y => ofQ fun k => ((flat y k : ℤ) : Fq)) (flatQ_made.spec E) (inferInstance : Ev E z.w z.a.2 _ _ _)
    refine Ev.le (((ev_pair (inferInstance : Ev E z.w z.a.1 _ _ _) F).once (f := fun y => ofQ fun k => (y.1 k).2 - (y.2 k).2) fun y =>
      ev_vals (ev_upto long_le) le_rfl (fun i _ => Code.ev_twin inferInstance) fun i l => by
        simp only [ofQ, y.ok.1.2 i l, y.ok.2.2 i l]; simp).as fun _ => id) ?_
    decide +kernel, Sized.out.trans (by decide +kernel)⟩
theorem ev_lessY {x y} (h : Ev E v (x, y) (Cost.both vals (pairs 72)) c m) : Ev E v (lessY x y) vals (.comp lessY_made.code c) (m + 2 ^ 36 + 1) :=
  h.comp fun u p => lessY_made.spec E ⟨_, u, p⟩
abbrev Fresh := Vals × (ℕ → Option (ℕ → Fp))
abbrev fresh : Cost.Rep Fresh := Cost.both vals (table (maybe vecP))
def batchKeep (tot : OutputShares) (y : ℕ → Pair) (c : ℕ → ℕ) (u : Fresh) : OutputShares := fun
  | .keyMask => cut (2816, 0) u.1 | .nonce τ => if (u.2 τ).isSome then lessY (tot (.nonce τ)) (y (c τ)) else 0 | _ => 0
theorem batchKeep_made : Made (2 ^ 14) fun g => ∀ E (z : Held (Cost.both keep (Cost.both (lower 64 (pairs 72)) (Cost.both (lower 32 (upto 63)) fresh)))),
    Ev E z.w (batchKeep z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) keep g (2 ^ 42) :=
  ⟨_, fun E z => by
    let o := batchKeep z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2
    let f (i : ℕ) : OutputShares := fun x => if ∃ τ, i ≤ τ ∧ x = .nonce τ then 0 else o x
    have e₀ : f 0 = Pi.single .keyMask (cut (2816, 0) z.a.2.2.2.1) := by funext x; cases x <;> simp [f, o, batchKeep]
    have e (i : ℕ) : f (i + 1) = Function.update (f i) (.nonce i)
        (if (z.a.2.2.2.2 i).isSome then lessY (z.a.1 (.nonce i)) (z.a.2.1 (z.a.2.2.1 i)) else 0) := by
      funext x; by_cases h : x = .nonce i
      · subst h; simp [f, o, batchKeep]
      · rw [Function.update_of_ne h]; cases x <;> simp [f]
        exact if_congr (by simp at h; omega) rfl rfl
    have step (i : Held (upto 31)) (s : Held keep) :=
      have C := ev_live (E := E) (v := pair (pair z.w i.w) s.w) (f := z.a.2.2.1) inferInstance (evAt (.comp .snd .fst) i.ok rfl)
      have L := ev_lessY (ev_pair (x := z.a.1 (.nonce i.a)) inferInstance
        (ev_at (f := z.a.2.1) inferInstance (C.as fun _ => upto_sized) (Nat.lt_succ_of_le C.most)))
      call2 (f := fun o (y : Output × Vals) => Function.update o y.1 y.2) (updateK.spec E) (ev_snd (v := pair z.w i.w) s.ok)
        (ev_pair (x := Output.nonce i.a) inferInstance
          (Ev.want (e := if (z.a.2.2.2.2 i.a).isSome then lessY (z.a.1 (.nonce i.a)) (z.a.2.1 (z.a.2.2.1 i.a)) else 0) (r := vals)))
    have start : Ev E z.w (Pi.single .keyMask (cut (2816, 0) z.a.2.2.2.1) : OutputShares) keep _ _ := Ev.want
    refine ((ev_loop (f := f) keep (ev_upto (N := 32) (by decide)) (e₀ ▸ start) fun i l u p =>
      e i.a ▸ step ⟨i.a, i.w, i.ok.1, Nat.le_of_lt_succ l⟩ ⟨_, u, p⟩).as fun w p => ⟨p.1, fun x h => ?_⟩).le (by decide +kernel)
    have := p.2 x h
    rwa [show f 32 x = o x from if_neg fun ⟨τ, l, q⟩ => absurd (h.out τ (.inl q)) (by omega)] at this, Sized.out.trans (by decide +kernel)⟩
theorem ev_batchKeep {o y l u} (h : Ev E v (o, y, l, u) (Cost.both keep (Cost.both (lower 64 (pairs 72)) (Cost.both (lower 32 (upto 63)) fresh))) c m) :
    Ev E v (batchKeep o y l u) keep (.comp batchKeep_made.code c) (m + 2 ^ 42 + 1) := h.comp fun u p => batchKeep_made.spec E ⟨_, u, p⟩
def batchAim (z : Stock) (K : ℕ) (y : ℕ → Pair) (u : Fresh) : OverIdeal (OutputShares × Vals) := do
  let _ ← each (K / 4) fun b => blockAt z b
  pure (batchKeep z.2.2.1 y z.2.2.2.2 u, 0)
theorem batchAim_made : Made (2 ^ 15) fun g => ∀ E β φ δ (z : Held (Cost.both stock (Cost.both (upto 32) (Cost.both (lower 64 (pairs 72)) fresh)))),
    Cost.Ex E δ (boxPort β φ) z.w (batchAim z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) aims g (2 ^ 43 + 8 * φ.move) := by
  apply Exists.intro; refine ⟨fun E β φ δ z => ?_, ?_⟩
  · have l : z.a.2.1 / 4 ≤ 8 := by have := z.ok.2.1.2; omega
    have : Up E z.w (z.a.2.1 / 4) 8 _ _ := ⟨Ev.wantCode.upto l⟩
    refine (Ex.next (k := fun _ => pure (batchKeep z.a.1.2.2.1 z.a.2.2.1 z.a.1.2.2.2.2 z.a.2.2.2, 0)) (Ex.each (s := fun _ => any) (h := fun i => (blockAt_made.spec E β φ δ ⟨_, _, z.ok.1⟩
      ⟨i.a, i.w, i.ok.1, by have := i.a.isLt; omega⟩).after (c' := .pair (.comp .fst .fst) .snd) rfl)) fun _ => Ex.pure (h := ev_pair
        (ev_batchKeep (ev_pair (x := z.a.1.2.2.1) inferInstance (ev_pair (x := z.a.2.2.1) inferInstance (ev_pair (x := z.a.1.2.2.2.2) (y := z.a.2.2.2)
          inferInstance inferInstance)))) Ev.blank)).mono (fun _ _ => id) ?_
    simp only [wd_eq, Code.sizes]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Simulator
