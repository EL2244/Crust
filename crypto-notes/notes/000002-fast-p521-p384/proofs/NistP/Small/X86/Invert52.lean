import NistP.Small.X86.Invert52Pass
import NistP.Small.X86.InvertPass
import NistP.Small.Plan
import NistP.Spec.P384
import NistP.Spec.P521
/-! # INVERT with IFMA in machine_x86_64.S -/
namespace NistP.Small.X86.Inv52
variable [Routines]
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word NistP.Inversion NistP.Small.Inv
open Invert (at_ len_ then_eval)
set_option exponentiation.threshold 700
set_option maxRecDepth 8000

/-- The lanes 0 and 1 of the matrices in the places of 2 and 3 -/
def fold (k : ℕ) : ℕ := if 7 ≤ k ∧ k < 27 then k - (k - 7) % 4 / 2 * 2 else k

theorem At.fold {F : Calls} {short m c X i y} (h : At F m c X i y short) : At F m c X i ((List.range 71).map fun k => y.getD (fold k) 0) short := by
  obtain ⟨l, s, A, B, D, E, T, w, r⟩ := h
  have e : (((List.range 71).map fun k => y.getD (Inv52.fold k) 0).getD · 0) = fun k => y.getD (Inv52.fold k) 0 := funext fun k => by
    by_cases c : k < 71
    · exact getD_range c
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by unfold Inv52.fold; split <;> omega)]
  have n (l) : lanes (fun k => y.getD (Inv52.fold k) 0) l = lanes (y.getD · 0) l := funext fun j => congrArg (y.getD · 0) (if_neg (by omega))
  unfold At
  simp only [e, n]
  exact ⟨by simp, s, A, B, D, E, T, fun h c => by rcases c with rfl | rfl <;> exact w 0 (.inl rfl), r⟩

theorem passIn_spec {F : Calls} (I : Fixed F) {narrow m s N} (ok : numbersOk m s N) {X c : ℤ} (h0 : 0 ≤ X) (hX : X ≤ m) {i : ℕ} (hi : i < 28) {y : List W} (h : At F m c X i y) :
    At F m c X (i + 1) ((passIn narrow m).eval F y) := by
  cases narrow
  · exact pass_spec I ok h0 hX hi h
  have e : (passIn true m).eval F y = (List.range 71).map fun k => (F.fn 27 (thin.map (y.getD · 0) ++ (modulus m).flatMap fun w => [w, w])).getD (thick.getD k 0) 0 := by kernel_rfl
  have e' (w : ℕ → W) : (List.range 71).map (fun k => (narrowPass.eval F (thin.map (y.getD · 0) ++ ((List.range 12).map w).flatMap fun w => [w, w])).getD (thick.getD k 0) 0) = (List.range 71).map fun k =>
      ((List.range 71).map ((F.fn 19 ((List.range 71).map (((List.range 71).map fun k => y.getD (fold k) 0).getD · 0) ++ ((List.range 12).map w).flatMap fun w => [w, w])).getD · 0)).getD (fold k) 0 := by kernel_rfl
  have z (y : List W) : (passOf m).eval F y = (List.range 71).map ((F.fn 19 ((List.range 71).map (y.getD · 0) ++ (modulus m).flatMap fun w => [w, w])).getD · 0) := by kernel_rfl
  have mm : modulus m = (List.range 12).map ((modulus m).getD · 0) := by kernel_rfl
  rw [e, I 27 _ rfl, mm, e', ← mm, ← z]
  exact (pass_spec I ok h0 hX hi h.fold).fold

theorem ready {C : Curve} {R : C.S} {X : Format C.p} {env p narrow consts w N s k c} (hl : Loaded env p) (ok : tableOk (table narrow N C.p C.n s))
    (op : numbersOk C.p 1 N) (oq : numbersOk C.n s N) (hs : (s : C.S) = R / 2) (hk : passOk p narrow (table narrow N C.p C.n s) k)
    (h : invertOk p narrow (table narrow N C.p C.n s) C.toParams N k ((consts, w), c)) : (Inverts.ready ((consts, w), c)).Ok X (ideal C R) env p := by
  have T (i : ℕ) (f) (h : (parts ++ partsOf narrow N 28 C.p 1 ++ partsOf narrow N 35 C.n s)[i]? = some f) : (table narrow N C.p C.n s)[i]? = some (some f) := by
    rw [table, List.getElem?_map, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]; rfl
  generalize table narrow N C.p C.n s = t at *
  have I : Fixed (meaning t) := fun i f h => at_ ok (T i f (by
    rw [List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]))
  have hu : ∀ u ∈ [use narrow k], u.Valid env p (meaning t) := List.forall_mem_singleton.2 (by cases narrow; exacts [along_use hl ok (T 19 _ rfl) hk, along_use hl ok (T 27 _ rfl) hk])
  simp only [invertOk, agrees, base, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨em, -⟩, hc⟩ := h
  have one {m sc b} (o : numbersOk m sc N) [_root_.Fact m.Prime] (P : ∀ (i : ℕ) f, (partsOf narrow N b m sc)[i]? = some f → t[b + i]? = some (some f)) {j} (hj : j.nArg = 10)
      (q : (if (decode w).n / 16 = 0 then whole p t (b + 6) j c [use narrow k] else early p t (ids b) N j none c [use narrow k]) = true) :
      ∃ G : List W → List W, Valid env p c (fun x => G (words x (List.range 9))) (fun _ => True) ∧ (∀ a, (G a).length = 9) ∧
        ∀ a, a.length = 9 → number a < m → number (G a) = ((sc : ZMod m) / number a).val := by
    have t1 := P 1 _ rfl; have t2 := P 2 _ rfl; have t4 := P 4 _ rfl
    have l1 (y) : ((meaning t).fn (b + 1) y).length = 71 := (len_ ok t1 y).trans (by kernel_rfl)
    have l2 (y) : ((meaning t).fn (b + 2) y).length = 71 := (len_ ok t2 y).trans (by cases narrow <;> rfl)
    have l4 (y) : ((meaning t).fn (b + 4) y).length = 9 := (len_ ok t4 y).trans (by kernel_rfl)
    have pass {a : List W} (lt : number a < m) (i y) (hi : i < N) (r : At (meaning t) m (64 * sc % m : ℕ) (number a) i y) :
        At (meaning t) m (64 * sc % m : ℕ) (number a) (i + 1) ((meaning t).fn (b + 2) y) :=
      at_ ok t2 y ▸ passIn_spec I o (by omega) (by omega) (by have := o.1.2.2.2.1; omega) r
    have n1 := o.1.2.2.2.2.1
    have fin {a : List W} (lt : number a < m) {j y} (hj : j + 1 ≤ N) (r : At (meaning t) m (64 * sc % m : ℕ) (number a) (j + 1) y) f :
        number ((meaning t).fn (b + 4) y) = ((sc : ZMod m) / number a).val := (congrArg number (at_ ok t4 y)).trans (tail_spec I o (at_ ok (P 0 _ rfl)) lt hj r f)
    split at q
    · refine ⟨_, whole_sound hl ok q (by omega) (len_ ok (P 6 _ rfl)) hu, len_ ok (P 6 _ rfl), fun a l lt => ?_⟩
      have z := repeat_keeps (F := meaning t) (f := b + 2) (t := N) (At (meaning t) m (64 * sc % m : ℕ) (number a)) (fun _ _ h => h.1) (pass lt) (at_ ok t1 a ▸ start_spec I o l lt)
      rw [← at_ ok (P 3 _ rfl)] at z
      rw [at_ ok (P 6 _ rfl), then_eval (b := 9) l (l1 _) (len_ ok (P 5 _ rfl)), at_ ok (P 5 _ rfl), then_eval (l1 _) z.1 l4]
      exact fin lt (j := N - 1) (by omega) (by rwa [Nat.sub_add_cancel n1]) (.inl rfl)
    · obtain ⟨G, v, g⟩ := early_sound hl ok q l2 l1 (I 26 _ rfl · ▸ rfl) (fun e y => by cases e <;> exact l4 y) hu
      refine ⟨G, v, fun a => ?_, fun a l lt => ?_⟩ <;> obtain ⟨x, mem, go, e⟩ := g a <;> rw [e] <;> simp only [ids, ite_self]
      · exact l4 _
      have all : ∀ i ≤ N, At (meaning t) m (64 * sc % m : ℕ) (number a) i (((meaning t).fn (b + 2))^[i] ((meaning t).fn (b + 1) a)) := fun i => by
        induction i with
        | zero => exact fun _ => at_ ok t1 a ▸ start_spec I o l lt
        | succ i ih => exact fun hi => by rw [Function.iterate_succ_apply']; exact pass lt _ _ hi (ih (by omega))
      simp only [paths, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at mem
      rcases mem with ⟨i, hi, rfl⟩ | rfl
      · have A := all (i + 1) (by omega)
        refine fin lt (by omega) A (.inr ?_)
        obtain ⟨-, -, _, _, _, _, _, -, -, ⟨-, lb, -⟩, -, -, -, -, -, -, -, last⟩ := A
        have z := (go i (by simp)).2 (by simp)
        simp only [Ids.exits, Ids.cond, ids, I 26 _ rfl, I 20 _ rfl, Bool.false_eq_true, if_false, show ∀ x, Fn.eval (meaning t) ⟨9, [], []⟩ x = [] from fun _ => rfl, List.append_nil] at z
        exact (last i rfl).2 ▸ test_spec lb z
      · exact fin lt (j := N - 1) (by omega) (by rw [Nat.sub_add_cancel n1]; exact all _ le_rfl) (.inl rfl)
  have fin {m} (e : m = (if (decode w).b = 0 then C.p else C.n)) {G : List W → List W} (v : Valid env p c (fun x => G (words x (List.range 9))) fun _ => True) (l : ∀ a, (G a).length = 9)
      (g : ∀ a, a.length = 9 → number a < m → number (G a) = if m = C.n then (R / 2 / (number a : C.S)).val else ((number a : C.F)⁻¹).val) :
      (Inverts.ready ((consts, w), c)).Ok X (ideal C R) env p := by
    refine ⟨fun x => G (words x (List.range 9)), by simpa only [Inverts.ready, words_take (show 9 ≤ 10 by decide)] using v, fun x L hL => ?_⟩
    simp only [Inverts.ready, List.mem_singleton, em, ← e] at hL
    subst hL
    exact inverse_lane (f := fun x => G (words x (List.range 9))) (fun _ => l _) (fun x => congrArg G (words_range fun i hi => List.mem_range.1 hi).symm) (fun a la lt => by
      show number (G (words a (List.range 9))) = _
      rw [show words a (List.range 9) = a from Cert.Inv.range_map_getD la]; exact g a la lt) x
  by_cases b : (decode w).b = 0 <;> simp only [b, if_true, if_false] at hc
  · haveI : _root_.Fact C.p.Prime := ⟨C.p_prime⟩
    obtain ⟨G, v, l, g⟩ := one op (b := 28) (fun i f h => T _ f (by
      rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.1 h).1; simp [parts, partsOf] at *; omega), List.getElem?_append_right (by simp [parts]), ← h]; simp [parts])) rfl hc
    refine fin (if_pos b).symm v l fun a la lt => ?_
    rw [if_neg C.n_lt_p.ne', g a la lt]; simp
  · haveI : _root_.Fact C.n.Prime := ⟨C.n_prime⟩
    obtain ⟨G, v, l, g⟩ := one oq (b := 35) (fun i f h => T _ f (by rw [List.getElem?_append_right (by simp [parts, partsOf]), ← h]; simp [parts, partsOf])) rfl hc
    refine fin (if_neg b).symm v l fun a la lt => ?_
    rw [if_pos rfl, g a la lt, ← hs]

def table384 (narrow : Bool) : Table := table narrow 21 params384.p params384.n (2 ^ 383)
def table521 (narrow : Bool) : Table := table narrow 28 params521.p params521.n (2 ^ 575)

theorem two_ne {C : Curve} (h : 2 < C.n := by decide +kernel) : (2 : C.S) ≠ 0 := fun e => by
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 C.n).1 (by exact_mod_cast e)); omega

/-- STATUS: if the checks pass, INVERT with IFMA for P-384 is a unit that means its lanes, on secrets with all passes and on public data with the exit. -/
theorem ready384 {env p narrow k x} {X : Format P384.p} (hl : Loaded env p) (hk : passOk p narrow (table384 narrow) k) (h : invertOk p narrow (table384 narrow) params384 21 k x) :
    x.ready.Ok X (ideal P384 (2 ^ 384)) env p :=
  ready (C := P384) (s := 2 ^ 383) hl (by cases narrow <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [eq_div_iff two_ne, Nat.cast_pow, Nat.cast_two, ← pow_succ]) hk h

/-- STATUS: if the checks pass, INVERT with IFMA for P-521 is a unit that means its lanes, on secrets with all passes and on public data with the exit. -/
theorem ready521 {env p narrow k x} {X : Format P521.p} (hl : Loaded env p) (hk : passOk p narrow (table521 narrow) k) (h : invertOk p narrow (table521 narrow) params521 28 k x) :
    x.ready.Ok X (ideal P521 (2 ^ 576)) env p :=
  ready (C := P521) (s := 2 ^ 575) hl (by cases narrow <;> decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [eq_div_iff two_ne, Nat.cast_pow, Nat.cast_two, ← pow_succ]) hk h

end NistP.Small.X86.Inv52
