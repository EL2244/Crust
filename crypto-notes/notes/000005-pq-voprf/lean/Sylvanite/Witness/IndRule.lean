import Sylvanite.Proof.Math.Ind.Compose
import Sylvanite.Spec.Ind.Holder
/-!
A client that gives its secret away and is tied at no loss. The simulator's work is not bounded, so a leakage counts for all
that it determines. An exchange passes on only the inputs that its class, or a class apart from it, admits, so it says
nothing on other inputs. With a leakage that omits the secret, the client has neither the bound on simulation nor that on
exchange.
-/
open ENNReal
namespace Sylvanite.Ind.Loose
open Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M : Model Q R}

/-- Steps that call nothing are the same over the clients and over the core. -/
theorem over_pure {G RG σ D} {k : ∀ q : G, σ → Env M Leak (RG q × σ)} {k' : ∀ q : G, σ → M.Adv (Core D) (Core.Ans Leak) (RG q × σ)}
    (h : ∀ q s, ∃ o, k q s = pure o ∧ k' q s = pure o) (A : M.Adv G RG α) (s e) :
    wrap eager (wrap k A s) e = (·, e) <$> wrap k' A s := by
  induction A generalizing s with
  | pure a => rfl
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)
  | query q f ih =>
    rcases q with q | q
    · exact congrArg (Comp.query _) (funext fun b => ih b s)
    · obtain ⟨o, a, b⟩ := h q s
      change wrap eager (k q s >>= fun o => wrap k (f o.1) o.2) e = (·, e) <$> (k' q s >>= fun o => wrap k' (f o.1) o.2)
      rw [a, b, pure_bind, pure_bind, ih]

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {S : Scheme Q R Leak} (X : S.ClientSim)

abbrev face : Face := ⟨Bool, ℕ, ℕ, Empty, Empty⟩

/-- Answers the input `false` with the user's secret. -/
abbrev teller (G RG) : Machine (rom Q R) G RG face where
  St := ℕ
  Sh := Unit
  blank := 0
  init := ()
  step i s h := pure (if i then 0 else s, s, h)
  tell u _ := u
  ask x := x.elim

/-- Class `m` admits the input `m`; `p` says whether clients hide in class `false` too. -/
abbrev classes (p : Prop) : Leakage face :=
  ⟨Bool, fun _ => ℕ, fun m i _ => m = i, fun i => ⟨i, fun _ => rfl⟩, fun _ => False, fun m => m ∨ p, fun _ _ => False⟩

/-- Class `true` shows nothing and class `false` shows `f` of the secret. -/
abbrev shown (f : ℕ → ℕ) (m : Bool) (s : ℕ) : ℕ := if m then 0 else f s

abbrev model (p : Prop) (f : ℕ → ℕ) : Abstract (classes p) where
  A := ℕ
  blank := 0
  tell u _ := u
  get := shown f
  Upd _ := Unit
  Rest _ := ℕ
  put _ _ a := a
  rest _ a := a
  ext _ _ _ _ _ e := e
  get_put _ _ _ _ _ e := e
  rest_put _ _ _ _ := rfl
  apart_get _ _ _ _ := False.elim
  apart_put _ _ _ _ _ := False.elim

/-- Inverts `f` by search. -/
noncomputable abbrev inverter (p f G RG) : Simulator (rom Q R) G RG (model p f) where
  σ := Unit
  init := ()
  step m _ l s := pure (⟨if m then 0 else Function.invFun f l, fun _ => id⟩, (), s)
  ask x := x.elim

/-- For every injective `f`, however hard to invert, the client that sends its secret is tied with leakage `f` of the secret. With
`p` false, clients hide in a class without leakage, and the input that reveals the secret is refused while they do. -/
theorem teller_tied {f} (hf : Function.Injective f) (p e w) :
    Tied (Λ := classes p) X e (teller _ _) (fun m _ => shown f m) (inverter p f _ _) w fun _ => 0 := fun H A _ _ => by
  have : overCore (((teller (Q := Q) (R := R) _ _).on (fixed H)).play (Λ := classes p) (fun m _ => shown f m) A) =
      ((inverter p f _ (Core.Ans Leak (D := X.Dev))).on _).play A := by
    unfold overCore Machine.play Simulator.play
    rw [wrap_map, over_pure (k' := ((inverter p f _ (Core.Ans Leak (D := X.Dev))).on _).ideal)]
    · simp only [Functor.map_map]
    rintro (⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) ⟨s, h⟩
    · by_cases e : m = i
      · subst e
        refine ⟨(some (if m then 0 else s n), Function.update s n (s n), h), by simp only [Machine.real, if_true]; rfl, ?_⟩
        simp only [Simulator.ideal, if_true]
        cases m
        · exact congrArg (fun x => Comp.pure (some x, Function.update s n (s n), h)) (Function.leftInverse_invFun hf _)
        · rfl
      · exact ⟨(none, s, h), if_neg e, if_neg e⟩
    exacts [⟨_, rfl, rfl⟩, x.elim, ⟨_, rfl, rfl⟩]
  rw [this]; simp [adv]

/-- Hides two clients with different secrets and asks the first alias. -/
def asker : M.Adv (Swap (classes True)) Swap.Ans Bool := do
  let _ ← call (RG := Swap.Ans) (.obs (.tell 1 (1 : ℕ)))
  let _ ← call (RG := Swap.Ans) (.hide false [0, 1] (Equiv.swap 0 1))
  (fun o : Option (Option ℕ × Option ℕ) => decide (o = some (some 1, none))) <$> call (RG := Swap.Ans) (.obs (.step 0 false false))

theorem asker_wins (b) : ((teller (Cli (List Bytes)) (Cli.Ans Leak)).on M).play (Λ := classes True) (fun m _ => shown (fun _ => 0) m)
    (swapped b asker) = pure b := by
  have fixes : ∀ n : ℕ, ¬ n = 0 → ¬ n = 1 → Equiv.swap 0 1 n = n := fun _ => Equiv.swap_apply_of_ne_of_ne
  cases b <;> simp [Machine.play, swapped, asker, hidden, route, level, Machine.real, eq_true fixes]

/-! ### The bounds of `ClientInd`, one by one -/
section
variable {F : Face} {Λ : Leakage F} {X} (K : Machine (rom Q R) (Cli (List Bytes)) (Cli.Ans Leak) F) (leak : ∀ m, K.Sh → K.St → Λ.L m)
  {B : Abstract Λ} (Y : Simulator (rom Q R) (Core X.Dev) (Core.Ans Leak) B) (w : F.In → ℕ) (δ : ℕ → ℝ≥0∞) {ι : Type}
  (real : Env M Leak Bool → ℝ≥0∞) (ideal : M.Adv (Core X.Dev) (Core.Ans Leak) Bool → ℝ≥0∞) (ok : Env M Leak Bool → ι → Prop)
  (ε : ι → ℝ≥0∞)

def Observed : Prop := ∀ A n m, ok ((K.on M).play leak A) n → Calls A (Obs.weight w) m →
  gap (real ((K.on M).play leak A)) (ideal ((Y.on M).play A)) ≤ ε n + δ m
def Exchanged : Prop := ∀ A n m, (∀ b, ok ((K.on M).play leak (swapped b A)) n ∧ Calls (swapped b A) (Obs.weight w) m) →
  gap (real ((K.on M).play leak (swapped false A))) (real ((K.on M).play leak (swapped true A))) ≤ 2 * (ε n + δ m)
def Parted : Prop := ∀ kin ready k A n m, ok ((K.on M).play leak (split kin ready k A)) n →
  Calls (split kin ready k A) (Obs.weight w) m →
  real ((K.on M).play leak (split kin ready k A)) ≤ ideal ((Y.on M).play (split kin ready k A)) + (ε n + δ m)

variable {K leak Y w δ real ideal ok ε} (h : ClientInd X K leak Y w δ real ideal ok ε)
include h
theorem observed_of : Observed K leak Y w δ real ideal ok ε := h.obs
theorem exchanged_of : Exchanged K leak w δ real ok ε := h.swap
theorem parted_of : Parted K leak Y w δ real ideal ok ε := h.split
end

section
variable {X} {B : Abstract (classes True)} {Y : Simulator (rom Q R) (Core X.Dev) (Core.Ans Leak) B} {δ : ℕ → ℝ≥0∞} {ι : Type}
  {real : Env M Leak Bool → ℝ≥0∞} {ideal} {ok : Env M Leak Bool → ι → Prop} {ε : ι → ℝ≥0∞} {n : ι}
  (hr : ∀ b, real (pure b) = if b then 1 else 0) (ho : ∀ b, ok (pure b) n)
include hr ho

/-- If the leakage omits the secret and clients hide in the class of the input that reveals it, the bound on exchange holds
only if it is at least 1. -/
theorem swap_fails (h : Exchanged (Λ := classes True) (teller _ _) (fun m _ => shown (fun _ => 0) m) (fun _ => 0) δ real ok ε) :
    1 ≤ 2 * (ε n + δ 0) := by
  have := h asker n 0 fun b => ⟨by rw [asker_wins]; exact ho b, (Calls.zero _).mono_weight fun q => by cases q <;> rfl⟩
  rw [asker_wins, asker_wins, hr, hr] at this
  simpa [gap] using this

/-- With any simulator, the bound on simulation holds only if it is at least 1/2. -/
theorem obs_fails (h : Observed (teller _ _) (fun m _ => shown (fun _ => 0) m) Y (fun _ => 0) δ real ideal ok ε) :
    1 ≤ 2 * (ε n + δ 0) := by
  have := swap_le_two (Y.on M) _ _ real ideal asker fun b =>
    h _ n 0 (by rw [asker_wins]; exact ho b) ((Calls.zero _).mono_weight fun q => by cases q <;> rfl)
  rw [asker_wins, asker_wins, hr, hr] at this
  simpa [gap] using this
end

/-! ### The inputs that reach hidden clients -/

/-- The class `w`, or a class apart from it, admits the input `i` at some value of its leakage. -/
def Reaches {F} (Λ : Leakage F) (w : Λ.Mode) (i : F.In) : Prop := ∃ m l, (m = w ∨ Λ.apart w m) ∧ Λ.admits m i l

/-- A client hidden in class `w` is sent an input only under a class that is `w` or apart from it. -/
theorem route_some {F} {Λ : Leakage F} {b s n w ns π m n'} (hs : s n = some (w, ns, π)) (h : route (Λ := Λ) b s n m = some n') :
    m = w ∨ Λ.apart w m := by
  simp only [route, hs] at h
  by_contra c
  rw [not_or] at c
  rw [if_neg c.1, if_neg c.2] at h
  cases h

/-- In the leakage to which `teller_tied` ties the client at `p = True`, every input is admitted in a class in which clients can
hide. Yet class `true` shows nothing, and the input that reveals the secret does not reach the clients hidden in it. -/
theorem teller_unreached : (∀ i, ∃ m, (classes True).anon m ∧ ∀ l, (classes True).admits m i l) ∧
    (classes True).anon true ∧ (∀ f s s', shown f true s = shown f true s') ∧ ¬ Reaches (classes True) true false :=
  ⟨fun i => ⟨i, .inr trivial, fun _ => rfl⟩, .inl rfl, fun _ _ _ => rfl, by rintro ⟨m, l, rfl | h, e⟩; exacts [(nomatch e), h]⟩

open Holder in
/-- In the bare client of Spec/Ind/Holder.lean, all inputs but the user's `collect` reach clients hidden in class `wire`. Restarts
and new periods do not reach clients hidden in a class `key` or `job`, nor do the responses to other jobs in a class `job`. -/
theorem holder_reached (L : Type) : (∀ i, Reaches (leakage L) .wire i ↔ ∀ c, i ≠ .collect c) ∧
    (∀ r, ¬ Reaches (leakage L) (.key r) .restart ∧ ¬ Reaches (leakage L) (.key r) .renew) ∧
    ∀ c r, ¬ Reaches (leakage L) (.job c r) .restart ∧ ¬ Reaches (leakage L) (.job c r) .renew ∧
      ∀ c' resp fault, Reaches (leakage L) (.job c r) (.finalize c' resp fault) ↔ c' = c := by
  refine ⟨fun i => ⟨?_, fun h => ⟨.wire, (fun _ => [], {}), .inl rfl, ?_⟩⟩, fun r => ⟨?_, ?_⟩, fun c r => ⟨?_, ?_, fun c' _ _ => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨m, l, rfl | a, e⟩ c rfl
    exacts [e, a]
  · cases i <;> first | trivial | exact (h _ rfl).elim
  iterate 4 rintro ⟨m, l, rfl | a, e⟩; exact e; cases m <;> first | exact e | exact a
  · rintro ⟨m, l, rfl | a, e⟩
    · exact Eq.symm e
    · cases m <;> first | exact e.elim | exact a.elim
  · rintro rfl
    exact ⟨.job .., ⟨[], false, .fresh, false⟩, .inl rfl, rfl⟩

end Sylvanite.Ind.Loose
