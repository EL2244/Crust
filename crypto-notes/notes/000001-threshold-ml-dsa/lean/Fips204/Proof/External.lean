import Fips204.Statement.External
import Common.Tools.Calls
import Common.Tools.Prog
import Common.Laws
import Fips204.Proof.Forms
/-! # From the external functions to the internal ones -/
noncomputable section
namespace Fips204
open Common MeasureTheory Classical
variable {Q : Type} {V : Q → Type}

theorem byte_one (n : ℕ) : integerToBytes n 1 = [Fin.ofNat 256 n] := by simp [integerToBytes]
theorem format_inj (x x' : Outer) (h : x.1.length ≤ 255) (h' : x'.1.length ≤ 255) (e : x.format = x'.format) : x = x' := by
  have len {c c' : Bytes} (h : c.length ≤ 255) (h' : c'.length ≤ 255)
      (e : Fin.ofNat 256 c.length = Fin.ofNat 256 c'.length) : c.length = c'.length := by
    have := congrArg Fin.val e; simp only [Fin.val_ofNat] at this; omega
  obtain ⟨c, m | ⟨n, d⟩⟩ := x <;> obtain ⟨c', m' | ⟨n', d'⟩⟩ := x' <;>
    simp only [Outer.format, byte_one, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at e
  · obtain ⟨rfl, rfl⟩ := List.append_inj e.2.2 (len h h' e.2.1); rfl
  · exact absurd e.1 (by decide)
  · exact absurd e.1 (by decide)
  · obtain ⟨rfl, k⟩ := List.append_inj e.2.2 (len h h' e.2.1)
    simp only [hashOid, List.cons_append, List.nil_append, List.cons.injEq, true_and] at k
    obtain ⟨rfl, rfl⟩ := k; rfl
theorem sign_short {X b sk rnd} {x : Outer} (h : ¬ 255 < x.1.length) :
    x.sign X b sk rnd = signInternal ml65 X b sk x.format rnd := by
  obtain ⟨c, m | ⟨n, d⟩⟩ := x <;> simp only [Outer.sign, Outer.format, sign, hashSign, if_neg h] <;>
    cases signInternal ml65 X b sk _ rnd <;> rfl
theorem verifies_short {X b pk s} {x : Outer} (h : ¬ 255 < x.1.length) :
    x.Verifies X b pk s ↔ verifyInternal ml65 X b pk x.format s = some true := by
  obtain ⟨c, m | ⟨n, d⟩⟩ := x <;> simp only [Outer.Verifies, Outer.format, verify, hashVerify, if_neg h] <;>
    cases verifyInternal ml65 X b pk _ s <;> simp
theorem verifies_long {X b pk s} {x : Outer} (h : 255 < x.1.length) : ¬ x.Verifies X b pk s := by
  obtain ⟨c, m | ⟨n, d⟩⟩ := x <;> simp [Outer.Verifies, verify, hashVerify, show 255 < c.length from h]
theorem empty_fails {X b pk M} : verifyInternal ml65 X b pk M [] ≠ some true := by
  have : ([] : Bytes).length ≠ ml65.sigLen := by decide +kernel
  simp only [verifyInternal, verifyMu, this, ne_eq, not_false_eq_true, or_true, if_true]
  simp
/-- The log of the internal game. -/
def innerLog (log : List (Outer × Option Bytes)) : List (Bytes × Option Bytes) :=
  (log.filter fun e => ¬ 255 < e.1.1.length).map fun e => (e.1.format, e.2)
theorem mem_innerLog {x : Outer} (h : ¬ 255 < x.1.length) (s log) : (x.format, s) ∈ innerLog log ↔ (x, s) ∈ log := by
  simp only [innerLog, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  refine ⟨fun ⟨e, ⟨m, k⟩, f, g⟩ => ?_, fun m => ⟨_, ⟨m, h⟩, rfl, rfl⟩⟩
  rw [← format_inj _ _ (not_lt.1 k) (not_lt.1 h) f, ← g]; exact m
/-- The signing oracle of the internal games. -/
def innerHost (X : Xof) (b : Bound) (sk : Bytes) : (c : Q ⊕ Bytes) → List (Bytes × Option Bytes) →
    Prog Q V (Two V (fun _ => Option Bytes) c × List (Bytes × Option Bytes))
  | .inl y, log => (·, log) <$> call y
  | .inr m, log => (fun s => (s, (m, s) :: log)) <$> do
      pure (signInternal ml65 X b sk m (List.ofFn (← sample (unif (Fin 32 → Fin 256)))))
theorem served (X b k) (B : OuterForger V) (pk) : (inward B pk).serve (innerHost X b k) (innerLog []) =
    (fun r => (if 255 < r.1.1.1.length then ([], []) else (r.1.1.format, r.1.2), innerLog r.2)) <$>
      (B pk).serve (outerHost X b k) [] := by
  rw [inward, serve_map, serve_via, ← serve_abs innerLog (h := outerHost X b k), Functor.map_map]
  rintro (y | x) log
  · rfl
  · by_cases l : 255 < x.1.length
    · have e : innerLog ((x, none) :: log) = innerLog log := by simp [innerLog, l]
      dsimp only [outerHost]; erw [if_pos l, if_pos l]
      exact congrArg (fun y => Prog.ret (none, y)) e
    · have e (s) : innerLog ((x, s) :: log) = (x.format, s) :: innerLog log := by simp [innerLog, not_lt.1 l]
      dsimp only [outerHost]; erw [if_neg l, if_neg l, serve_call]
      refine congrArg (Prog.draw _) (funext fun r => ?_)
      exact (congrArg (fun y => Prog.ret (_, y)) (e _)).trans (by erw [sign_short l]; rfl)
theorem game_eq (strong : Bool) (X b keygen) (B : OuterForger V) : outerGame strong X b keygen B = (do
    let k ← keygen
    let r ← (inward B k.1).serve (innerHost X b k.2) (innerLog [])
    pure (verifyInternal ml65 X b k.1.1 r.1.1 r.1.2 = some true ∧
      if strong then (r.1.1, some r.1.2) ∉ r.2 else r.1.1 ∉ r.2.map Prod.fst)) := by
  refine bind_congr fun k => ?_
  rw [served, bind_map_left]
  refine bind_congr fun ⟨⟨x, s⟩, log⟩ => congrArg pure ?_
  by_cases h : 255 < x.1.length
  · simp only [if_pos h, verifies_long h, empty_fails, false_and]
  · simp only [if_neg h, verifies_short h, mem_innerLog h, List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
theorem unformat_spec {m : Bytes} (h : Formed m) : ¬ 255 < (unformat m).1.length ∧ (unformat m).format = m := by
  obtain ⟨c, M, l, rfl⟩ := h
  have e : unformat (Outer.format (c, .inl M)) = (c, .inl M) := by
    have : c.length % 256 = c.length := Nat.mod_eq_of_lt (by omega)
    simp [unformat, Outer.format, byte_one, this]
  rw [e]; exact ⟨not_lt.2 l, rfl⟩
theorem there_and_back (p : Prog (Q ⊕ Bytes) (Two V fun _ => Option Bytes) (Bytes × Bytes)) (pk)
    (c : KeepsForm p) :
    Alike p (inward (outward fun _ => p) pk) := by
  induction p with
  | ret a =>
    have e : inward (outward fun _ => .ret a) pk = (.ret a : Prog (Q ⊕ Bytes) (Two V fun _ => Option Bytes) _) :=
      congrArg Prog.ret ((if_neg (unformat_spec c).1).trans (Prod.ext (unformat_spec c).2 rfl))
    rw [e]
  | draw d k ih => exact Alike.draw d fun b hb => ih b (c b hb)
  | ask x k ih =>
    have n (r) := ih r (by simpa [KeepsForm] using c.2 r)
    rcases x with y | m
    · exact Alike.ask _ n
    · have f : Formed m := by simpa using c.1
      have e : (if 255 < (unformat m).1.length then pure none else call (Sum.inr (unformat m).format) :
          Prog (Q ⊕ Bytes) (Two V fun _ => Option Bytes) (Option Bytes)) = call (Sum.inr m) := by
        rw [if_neg (unformat_spec f).1, (unformat_spec f).2]
      have e' : inward (outward fun _ => .ask (.inr m) k) pk = .ask (.inr m) fun r => inward (outward fun _ => k r) pk :=
        congrArg (fun u => _ <$> Prog.bind u _) e
      rw [e']; exact Alike.ask _ n
theorem games_alike (Γ : SigScheme Q V) (E : Env Q V) {B B' : Γ.Forger (Bytes × Γ.Sig)} (h : ∀ k, Alike (B k) (B' k)) :
    Γ.euf E B = Γ.euf E B' ∧ Γ.suf E B = Γ.suf E B' := by
  have pr {p p' : Prog Q V Prop} (a : Alike p p') : E.Pr p = E.Pr p' := by simp only [Env.Pr, Env.law, a.lawWith_eq]
  exact ⟨pr (Alike.bind_right _ fun k => Alike.bind_left ((h _).serve_left _ _) _),
    pr (Alike.bind_right _ fun k => Alike.bind_left ((h _).serve_left _ _) _)⟩
theorem external : External := by
  have random (strong full G b B) : outerChance strong full G b B = realChance strong full G b (inward B) := by
    refine congrArg ENNReal.toReal (lintegral_congr fun T => congrArg _ ?_)
    have e (k) : innerHost (xofOf T G) b k = (standard full G b T).oracle k := by funext c log; cases c <;> rfl
    refine (congrArg _ (game_eq ..)).trans ?_; simp only [funext e]; cases strong <;> rfl
  have fixed (X b strong full B) : outerFixed X b strong full B = Fixed.chance X b strong full (inward B) := by
    have e (k) : innerHost X b k = (Fixed.standardAt X b full).oracle k := by funext c log; cases c <;> rfl
    refine (congrArg _ (game_eq ..)).trans ?_; simp only [funext e]; cases strong <;> rfl
  refine ⟨format_inj, random, fixed, fun strong full G b B h => ?_, fun X b strong full B h => ?_, fun Q V o n =>
      ⟨fun B h k => Prog.Calls.map (one_mul n ▸ Prog.Calls.via (k := 1) ?_ (h k)),
        fun B h k => Prog.Calls.map (one_mul n ▸ Prog.Calls.via (k := 1) ?_ (h k))⟩⟩
  · rw [random]
    refine congrArg ENNReal.toReal (lintegral_congr fun T => congrArg _ ?_)
    have a := games_alike (standard full G b T) (Env.fixed T) (B := B) (B' := inward (outward B)) fun k => there_and_back _ k (h k)
    cases strong; exacts [a.1, a.2]
  · rw [fixed]
    have a := games_alike (Fixed.standardAt X b full) .closed (B := B) (B' := inward (outward B)) fun k => there_and_back _ k (h k)
    cases strong; exacts [a.1, a.2]
  · rintro (y | x)
    · exact ⟨(one_mul _).ge, fun _ => trivial⟩
    · dsimp only; split_ifs; exacts [trivial, ⟨(one_mul _).ge, fun _ => trivial⟩]
  · rintro (y | x) <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩
theorem limitIsNeeded : LimitIsNeeded := by
  refine ⟨?_, fun m ⟨c, M, _, e⟩ => ?_⟩
  · simp only [Outer.format, byte_one, List.length_replicate, List.length_nil, List.append_nil]; rfl
  · simp only [Outer.format, byte_one, List.append_assoc, List.cons_append, List.cons.injEq] at e
    exact absurd e.1 (by decide)
end Fips204
