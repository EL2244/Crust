import Quantum.Proof.IndependentClosed
import Quantum.Proof.Side
import Quantum.Proof.BaseTop
import Quantum.Proof.LoggedTop
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Keyed tables serve under each host that is still at calls of oracles -/
noncomputable section
namespace Quantum.Wise
open Classical Common Range
open scoped ENNReal
variable {G Z κ α σ : Type} {RG : G → Type} {V : Z → Type} {S : Regs}

/-- The host as a program on the tree's own oracles. It answers a marked call with no draw. -/
def inner {a : G → Bool} {host : (x : G) → σ → PMF (RG x × σ)} (h : Still a host) :
    (x : G ⊕ Z) → σ → Prog Z V (Two RG V x × σ)
  | .inl x, s => if m : a x then .ret ((h x s m).choose, s) else .draw (host x s) .ret
  | .inr z, s => .ask z fun v => .ret (v, s)
variable {a : G → Bool} {host : (x : G) → σ → PMF (RG x × σ)} (h : Still a host)
theorem inner_pointwise : Law.Pointwise (Sum.elim a fun _ => true) (fun _ => true) 1 (inner (V := V) h) := by
  rintro (x | z) s m
  · exact ⟨.ret (h x s m).choose, trivial, dif_pos (show a x = true from m)⟩
  · exact ⟨.ask z .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem lazy_inner (ν : (z : Z) → PMF (V z)) (p : Prog (G ⊕ Z) (Two RG V) α) (s : σ) (T) :
    lawWith host (low ν p T) s = lazy ν (p.serve (inner h) s) T := by
  induction p generalizing s T with
  | ret b => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s T)
  | ask x k ih =>
    rcases x with x | z
    · rw [low_left]
      by_cases m : a x
      · simp only [lawWith, Prog.serve, inner, dif_pos m, Prog.bind]
        exact (congrArg (PMF.bind · _) (h x s m).choose_spec).trans ((PMF.pure_bind _ _).trans (ih _ s T))
      · simp only [lawWith, Prog.serve, inner, dif_neg m, Prog.bind]
        exact congrArg (host x s).bind (funext fun r => ih r.1 r.2 T)
    · cases e : T z with
      | some v => rw [low_some ν k e]; exact (ih v s T).trans (lazy_ask_some (ν := ν) (fun v => (k v).serve (inner h) s) e).symm
      | none =>
        rw [low_none ν k e]
        exact (congrArg (ν z).bind (funext fun v => ih v s _)).trans (lazy_ask_none (ν := ν) (fun v => (k v).serve (inner h) s) e).symm
theorem fixed_inner (g : (z : Z) → V z) (p : Prog (G ⊕ Z) (Two RG V) α) (s : σ) :
    lawWith host (fixSide g p) s = fixed g (p.serve (inner h) s) := by
  induction p generalizing s with
  | ret b => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with x | z
    · by_cases m : a x
      · simp only [fixSide, lawWith, Prog.serve, inner, dif_pos m, Prog.bind]
        exact (congrArg (PMF.bind · _) (h x s m).choose_spec).trans ((PMF.pure_bind _ _).trans (ih _ s))
      · simp only [fixSide, lawWith, Prog.serve, inner, dif_neg m, Prog.bind]
        exact congrArg (host x s).bind (funext fun r => ih r.1 r.2)
    · exact ih (g z) s
omit h in
theorem calls_le {o : Z → Bool} {p : Prog Z V α} {n m : ℕ} (hp : Law.Calls o p n) (le : n ≤ m) : Law.Calls o p m := by
  induction p generalizing n m with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) le
  | ask x k ih => exact ⟨hp.1.trans le, fun r => ih r (hp.2 r) (Nat.sub_le_sub_right le _)⟩
/-- The calls that are left are the classical calls of the tree's own oracles. -/
theorem calls_inner {c : G ⊕ Z → Bool} (hc : ∀ z, c (.inr z)) {p : Prog (G ⊕ Z) (Two RG V) α} {n : ℕ} (hp : Law.Calls c p n)
    (s : σ) : Law.Calls (fun _ => true) (p.serve (inner h) s) n := by
  induction p generalizing s n with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    rcases x with x | z
    · by_cases m : a x
      · simp only [Prog.serve, inner, dif_pos m, Prog.bind]
        exact calls_le (ih _ (hp.2 _) s) (Nat.sub_le _ _)
      · simp only [Prog.serve, inner, dif_neg m, Prog.bind]
        exact fun r _ => calls_le (ih _ (hp.2 _) r.2) (Nat.sub_le _ _)
    · have e := hc z
      exact ⟨by simpa [e] using hp.1, fun v => calls_le (ih v (hp.2 v) s) (by simp [e])⟩
theorem serves : WiseServes := by
  intro G Z κ α σ RG V _ _ S t ψ a c j q d N ω tab host s hψ ht hc live hw h
  obtain ⟨y, -⟩ := (lawWith host (aside (fun z => unif (V z)) (t.shadow ψ)) s).support_nonempty
  obtain ⟨al, c1, c2⟩ := Log.all.2.2.2.2 _ _ _ S t c y.1 ψ N _ _ q d 0 live ht
  let u := (t.cut c y.1 N).serve (inner h) (fun b s => .ret (b, s)) s
  have hu : u.Caps (fun _ => true) (Law.Plain (fun _ => true) · (j * 1)) q d N :=
    caps_of_skel (caps_serve _ c1 (fun f s hf => plain_served (inner_pointwise h) hf s) s) (by
      rw [skel_served, bind_ret]; exact calls_inner h hc c2.skel s)
  have sh : Alike ((t.shadow ψ).serve (inner h) s) (u.shadow ψ) := (al.symm.serve_left _ s).trans (by
    have := shadow_serve (h := inner h) (fun b s => .ret (b, s)) c1 (fun f hf => stays_plain (inner_pointwise h) hf) ψ s
    rwa [bind_ret] at this)
  rw [aside_eq_low, lazy_inner h, sh.lazy_eq, closed (ω := ω) (tab := tab) hu hψ (by simpa using hw)]
  exact congrArg ω.bind (funext fun k => by rw [fixed_inner h, sh.fixed_eq])
end Quantum.Wise
