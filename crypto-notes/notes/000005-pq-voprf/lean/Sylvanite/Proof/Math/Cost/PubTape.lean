import Sylvanite.Spec.Math.Cost.PubTape
import Sylvanite.Proof.Math.Nizk.RomZk
import Sylvanite.Proof.Math.Oracle.Eager
import Sylvanite.Proof.Math.Oracle.Loops
import Sylvanite.Proof.Math.Sampler.Basic
/-! Challenge streams read from the oracle at fresh seeds are as good as a tape. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Privacy Sylvanite.Comp Suite

namespace Comp
variable {Q S : Type} {R : Q → Type} {α : Type}

theorem trace_congr {H H' : ∀ q, R q} {c : Comp Q R α} (h : ∀ e ∈ (c.trace H).2, H' e.1 = H e.1) :
    c.trace H' = c.trace H := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    have e : H' q = H q := h ⟨q, H q⟩ (by simp [trace])
    simp only [trace, e]
    rw [ih _ fun x hx => h x (by simp [trace, hx])]
  | sample p k ih => exact ih _ h

theorem Slots.mem_trace {slot : Q → S} {c : Comp Q R α} {A} (h : Slots slot c A) (H : ∀ q, R q) :
    ∀ e ∈ (c.trace H).2, slot e.1 ∈ A := by
  induction h with
  | pure a A => simp [trace]
  | query q k A hq _ ih =>
    intro e he
    simp only [trace, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    exacts [(ih _ e he).1, hq]

end Comp

theorem Log.Same.append {Q : Type} {R : Q → Type} [DecidableEq Q] {L L' : Log Q R} (h : L.Same L')
    (M : Log Q R) : Log.Same (M ++ L) (M ++ L') := fun q => by
  rw [Log.get_append, Log.get_append, h]

/-- Taking the entries that a stopping rule marks from one uniform table and the others from a
second one gives a uniform table. -/
theorem uniform_mix {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
    (m : (I → X) → I → Prop) [∀ y i, Decidable (m y i)]
    (hm : ∀ (y y' : I → X) i, m (fun j => if m y j then y j else y' j) i ↔ m y i) {β : Type}
    (f : (I → X) → PMF β) :
    ((PMF.uniformOfFintype (I → X)).bind fun y => (PMF.uniformOfFintype (I → X)).bind fun y' =>
      f fun j => if m y j then y j else y' j) = (PMF.uniformOfFintype (I → X)).bind f := by
  let g : (I → X) × (I → X) → (I → X) × (I → X) := fun x =>
    (fun j => if m x.1 j then x.1 j else x.2 j, fun j => if m x.1 j then x.2 j else x.1 j)
  have hg : Function.Involutive g := fun x => by
    ext j <;> simp only [g, hm] <;> split_ifs <;> rfl
  have h1 := Sylvanite.uniform_map_equiv hg.toPerm
  have h2 : (PMF.uniformOfFintype ((I → X) × (I → X))).bind (fun x => f x.1) =
      (PMF.uniformOfFintype (I → X)).bind f := by
    simp [Sylvanite.uniform_prod, PMF.bind_map, Function.comp_def]
  rw [← h2, ← h1, PMF.bind_map, Sylvanite.uniform_prod, PMF.bind_bind]
  simp only [PMF.bind_map]
  rfl

namespace Nizk
variable {St Wit Coins Msg Part Leaf X D β : Type} [DecidableEq (Q St Msg Leaf D)]

/-- The entries for the streams `f i`. -/
def strmLog {n : ℕ} (f : Fin n → XQ D) (y : Fin n → X) : TLog St Msg Leaf D X :=
  List.ofFn fun i => ⟨.inr (f i), y i⟩

theorem get_ent_ne {n : ℕ} (f : Fin n → XQ D) (y : Fin n → X) {q} (h : ∀ i, q ≠ .inr (f i))
    (L : TLog St Msg Leaf D X) : Log.get (strmLog f y ++ L) q = L.get q := by
  rw [Log.get_append, show Log.get (strmLog (St := St) (Msg := Msg) (Leaf := Leaf) f y) q = none from ?_]
  · rfl
  · by_contra e
    obtain ⟨x, hx, rfl⟩ := Log.get_ne_none.1 e
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact h i rfl

theorem get_ent {n : ℕ} {f : Fin n → XQ D} (hf : Function.Injective f) (y : Fin n → X) (i)
    (L : TLog St Msg Leaf D X) : Log.get (strmLog f y ++ L) (.inr (f i)) = some (y i) := by
  rw [Log.get_append, Log.get_of_mem (L := strmLog f y) (r := y i) ?_ (List.mem_ofFn.2 ⟨i, rfl⟩)]
  · rfl
  · rw [List.NodupKeys, List.keys, strmLog, List.map_ofFn]
    exact List.nodup_ofFn.2 fun a b e => hf (Sum.inr.inj e)

variable [Fintype X] [Nonempty X] [Fintype D] [Nonempty D]

/-- The values in the table, else `y`. -/
def fill {n : ℕ} (f : Fin n → XQ D) (L : TLog St Msg Leaf D X) (y : Fin n → X) (i : Fin n) : X :=
  (L.get (.inr (f i))).getD (y i)

theorem run_streams {n : ℕ} {f : Fin n → XQ D} (hf : Function.Injective f)
    (K : (Fin n → X) × TLog St Msg Leaf D X → PMF β)
    (hK : ∀ y L L', Log.Same L L' → K (y, L) = K (y, L')) (L : TLog St Msg Leaf D X) :
    ((forFin fun i => romOracle.xof (f i)).run (ro (unif _)) L).bind K =
      (U (Fin n → X)).bind fun y => K (fill f L y, strmLog f (fill f L y) ++ L) := by
  induction n generalizing L with
  | zero =>
    have : ∀ y : Fin 0 → X, K (fill f L y, strmLog f (fill f L y) ++ L) = K (Fin.elim0, L) := fun y => by
      rw [Subsingleton.elim (fill f L y) Fin.elim0]; rfl
    simp [this, forFin]
  | succ n ih =>
    have hf' : Function.Injective fun i : Fin n => f i.succ := hf.comp (Fin.succ_injective _)
    have ne : ∀ i : Fin n, (Sum.inr (f i.succ) : Q St Msg Leaf D) ≠ .inr (f 0) := fun i e =>
      Fin.succ_ne_zero i (hf (Sum.inr.inj e))
    have key : ∀ (a : X) (M : TLog St Msg Leaf D X) (y : Fin n → X) (y' : Fin (n + 1) → X),
        M.get (.inr (f 0)) = some a → (∀ q, q ≠ .inr (f 0) → M.get q = L.get q) →
        fill f L y' 0 = a → (∀ i, y' i.succ = y i) →
        K (Fin.cons a (fill (fun i => f i.succ) M y),
          strmLog (fun i => f i.succ) (fill (fun i => f i.succ) M y) ++ M) =
        K (fill f L y', strmLog f (fill f L y') ++ L) := by
      intro a M y y' h0 h1 h2 h3
      have e : fill f L y' = Fin.cons a (fill (fun i => f i.succ) M y) := by
        funext i
        refine Fin.cases h2 (fun i => ?_) i
        simp only [fill, Fin.cons_succ, h3, h1 _ (ne i)]
      rw [e]
      refine hK _ _ _ fun q => ?_
      by_cases hq : ∃ i, q = .inr (f i)
      · obtain ⟨i, rfl⟩ := hq
        rw [get_ent hf]
        refine Fin.cases ?_ (fun i => get_ent hf' _ i _) i
        rw [get_ent_ne _ _ fun i => (ne i).symm, h0]; rfl
      · push Not at hq
        rw [get_ent_ne _ _ hq, get_ent_ne _ _ fun i => hq _, h1 _ (hq 0)]
    rw [forFin_succ, run_bind, PMF.bind_bind, U, Sylvanite.uniform_fin_succ, PMF.bind_bind]
    simp only [run_bind, PMF.bind_bind, run_pure, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    have ih' := fun (a : X) M => ih hf' (fun o => K (Fin.cons a o.1, o.2))
      (fun y L L' h => hK _ _ _ h) M
    simp only [ih']
    erw [run_ask]
    cases h : L.get (.inr (f 0)) with
    | none =>
      rw [ro_of_none _ h, PMF.bind_map]
      congr 1; funext a; refine congrArg (PMF.bind _) (funext fun y => ?_)
      exact key a _ y _ (Log.get_cons_self ..) (fun q hq => Log.get_cons_ne hq _ _)
        (by simp [fill, h]) fun _ => rfl
    | some a =>
      rw [ro_of_some _ h, PMF.pure_bind, ← PMF.bind_const (PMF.uniformOfFintype X) (PMF.bind _ _)]
      congr 1; funext b; congr 1; funext y
      exact key a _ y _ h (fun _ _ => rfl) (by simp [fill, h]) fun _ => rfl

namespace Iop
variable (P : Iop St Wit Coins Msg Part Leaf X) [Inhabited D] [Inhabited X]

/-- No nonce below `s` passes the grinding test. -/
def Reached (y : Fin P.maxNonce → X) (s : ℕ) : Prop := ∀ s' < s, P.grind (at' y s') = false

theorem keys_findNonce (t : P.Tape D) (h : D) (r s : ℕ) (hs : P.Reached t.2.2.2 s) (q) :
    (∃ e ∈ ((P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h r s).trace
      (P.ans t)).2, e.1 = q) ↔
    ∃ s', q = .inr (.query h s') ∧ s ≤ s' ∧ s' < s + r ∧ P.Reached t.2.2.2 s' := by
  induction r generalizing s with
  | zero => simp [findNonce]; omega
  | succ r ih =>
    rw [trace_findNonce_succ]
    dsimp only
    split_ifs with hg
    · simp only [List.mem_singleton, exists_eq_left]
      refine ⟨fun e => ⟨s, e.symm, le_rfl, by omega, hs⟩, fun ⟨s', e, h1, _, h3⟩ => ?_⟩
      obtain rfl | h4 := h1.eq_or_lt
      exacts [e.symm, by simp [h3 s h4] at hg]
    · have hs' : P.Reached t.2.2.2 (s + 1) := fun s' h' =>
        (Nat.lt_succ_iff_lt_or_eq.1 h').elim (hs s') fun e => by simpa [e] using hg
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
        ih _ hs']
      refine ⟨?_, fun ⟨s', e, h1, h2, h3⟩ => ?_⟩
      · rintro (⟨s', e, h1, h2, h3⟩ | e)
        exacts [⟨s', e, by omega, by omega, h3⟩, ⟨s, e.symm, le_rfl, by omega, hs⟩]
      · obtain rfl | h4 := h1.eq_or_lt
        exacts [.inr e.symm, .inl ⟨s', e, h4, by omega, h3⟩]

theorem reached_zero (y) : P.Reached y 0 := fun _ h => absurd h (by omega)

theorem chal_rounds (t : P.Tape D) (st w c) (r : ℕ) (ms : List Msg) (xs : List X) :
    let o := (P.rounds romOracle st w c r (at' t.2.1 xs.length) ms xs).trace (P.ans t)
    o.1 ≠ none → ∀ i, xs.length ≤ i → i < xs.length + r →
      ∃ e ∈ o.2, e.1 = .inr (.chal i (at' t.2.1 i)) := by
  induction r generalizing ms xs with
  | zero => intro _ _ i _ _; omega
  | succ r ih =>
    rw [trace_rounds_succ]
    dsimp only
    split_ifs
    · intro h i h1 h2
      obtain rfl | h4 := h1.eq_or_lt
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · have := ih (ms ++ [P.msg st w c (xs ++ [at' t.2.2.1 xs.length])])
          (xs ++ [at' t.2.2.1 xs.length])
        simp only [List.length_append, List.length_singleton] at this
        obtain ⟨e, he, h5⟩ := this h i h4 (by omega)
        exact ⟨e, by simp [he], h5⟩
    · exact fun h => absurd rfl h

theorem trace_lastSteps_log (t : P.Tape D) (tr : ℕ → D) (parts h ms xs) :
    ((P.lastSteps (St := St) (Leaf := Leaf) tr parts (some (h, ms, xs))).trace (P.ans t)).2 =
      ((P.findNonce romOracle h P.maxNonce 0).trace (P.ans t)).2 := by
  simp only [lastSteps, Comp.trace_seq]
  rcases (Comp.trace (P.ans t) (P.findNonce romOracle h P.maxNonce 0)).1 with _ | ⟨s, x⟩
  · rfl
  · dsimp only
    cases P.pos x <;> rfl

/-- The streams that the last part of the prover reads. -/
theorem streams_afterLeaves (t : P.Tape D) (st w c) (h₀ : D) (ds parts) :
    let o := (P.afterLeaves romOracle st w c h₀ ds parts).trace (P.ans t)
    (∀ e ∈ o.2, ∀ s, slotOf e.1 = .nonce s → P.Reached t.2.2.2 s) ∧
    (o.1 ≠ none → (∀ i < P.n, ∃ e ∈ o.2, e.1 = .inr (.chal i (at' t.2.1 i))) ∧
      ∀ s < P.maxNonce, P.Reached t.2.2.2 s → ∃ e ∈ o.2, e.1 = .inr (.query (at' t.2.1 P.n) s)) := by
  rw [trace_afterLeaves]
  have hb := (P.slots_build (St := St) (Msg := Msg) (Leaf := Leaf) ds).mem_trace (P.ans t)
  have hr := (P.slots_rounds st w c P.n (at' t.2.1 0) [] []).mem_trace (P.ans t)
  have hc := P.chal_rounds t st w c P.n [] []
  have hk := (P.trace_rounds_key t st w c P.n [] [] (by simp)).1
  simp only [List.length_nil] at hc hk
  dsimp only
  generalize (P.rounds romOracle st w c P.n (at' t.2.1 0) [] []).trace (P.ans t) = r at *
  generalize Comp.trace (P.ans t) (Merkle.build _ P.logN ds) = b at *
  obtain ⟨r1, r2⟩ := r
  have other : ∀ e ∈ r2 ++ [⟨.inl (.root h₀ (b.1 1)), at' t.2.1 0⟩] ++ b.2, ∀ s,
      slotOf e.1 ≠ .nonce s := by
    intro e he s hs
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | rfl) | he
    · obtain ⟨i, -, -, h | h⟩ := hr e he <;> simp [hs] at h
    · cases hs
    · obtain ⟨i, h, -⟩ := hb e he; simp [hs] at h
  rcases r1 with _ | ⟨h, ms, xs⟩
  · exact ⟨fun e he s hs => absurd hs (other e (by simpa [lastSteps, trace_pure] using he) s),
      fun h => absurd rfl h⟩
  obtain rfl : h = at' t.2.1 P.n := hk _ rfl
  have kf := P.keys_findNonce (St := St) (Msg := Msg) (Leaf := Leaf) t (at' t.2.1 P.n) P.maxNonce 0
    (P.reached_zero _)
  dsimp only
  rw [trace_lastSteps_log]
  refine ⟨fun e he s hs => ?_, fun _ => ⟨fun i hi => ?_, fun s h1 h2 => ?_⟩⟩
  · rw [List.append_assoc, List.append_assoc, List.mem_append, ← List.append_assoc] at he
    rcases he with he | he
    · obtain ⟨s', e', -, -, h3⟩ := (kf _).1 ⟨e, he, rfl⟩
      rw [e'] at hs; cases hs; exact h3
    · exact absurd hs (other e he s)
  · obtain ⟨e, he, h5⟩ := hc (by simp) i (by omega) (by omega)
    exact ⟨e, by simp [show e ∈ r2 from he], h5⟩
  · obtain ⟨e, he, h5⟩ := (kf _).2 ⟨s, rfl, by omega, by omega, h2⟩
    exact ⟨e, by simp [he], h5⟩

end Iop
end Nizk
end Sylvanite
