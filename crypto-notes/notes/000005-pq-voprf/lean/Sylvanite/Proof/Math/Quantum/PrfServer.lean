import Sylvanite.Proof.Math.Quantum.PrfDefs
import Sylvanite.Proof.Math.Oracle.Loops
/-! The reveals of the server in the games R1', R2. -/
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {α β : Type}

def IQ.wRev : IQ S u → ℕ | .reveal .. => 1 | _ => 0
def PQ.wE : PQ S u → ℕ | .eval .. => 1 | _ => 0

theorem cost_call (q : IQ S u) : (call q).Cost IQ.wRev q.wRev := Cost.ask q

theorem cost_chunks (s : St S u) (x : Sess S u) : (chunks s x).Cost IQ.wRev 0 := by
  unfold chunks
  split_ifs
  · refine ((cost_forFin (m := 0) fun j => ?_).map _).mono (by simp)
    unfold symM
    split_ifs
    · exact .pure _ _
    · exact (cost_call _).map _
  · exact .pure _ _

theorem cost_unveils (s : St S u) (l : List (Sess S u)) :
    (l.forM fun x => do call (.unveil x (← chunks s x)) : IM S u PUnit).Cost IQ.wRev 0 := by
  induction l with
  | nil => exact .pure _ _
  | cons x l ih => exact ((cost_chunks s x).bind (m := 0) fun c => cost_call (.unveil x c)).bind fun _ => ih

theorem cost_settle (s : St S u) : (settle s).Cost IQ.wRev 0 :=
  (cost_unveils s _).bind fun _ => .pure _ 0

theorem cost_reveals (g : Grp S u) (h μ γ) (l : List (Fin S.P.nMain)) (s : St S u) :
    (reveals g h μ γ l s).Cost IQ.wRev l.length := by
  induction l generalizing s with
  | nil => exact .pure _ _
  | cons j l ih =>
    unfold reveals
    split
    · exact (ih s).mono (by simp)
    refine (cost_call _).bind' (m := l.length + 1) (fun v => ?_) (by simp [IQ.wRev])
    dsimp only
    split
    · exact (cost_call _).bind' (fun _ => ih _) (by simp [IQ.wRev]; omega)
    · exact (ih _).mono (by omega)

/-- The list of revealed points after a call. -/
def IQ.upd : IQ S u → List (Grp S u × S.P.F) → List (Grp S u × S.P.F)
  | .reveal g a, r => (g, a) :: r
  | _, r => r

/-- Every run from the list `r` ends in `P`. -/
def Wp : IM S u α → List (Grp S u × S.P.F) → (α → List (Grp S u × S.P.F) → Prop) → Prop
  | .pure a, r, P => P a r
  | .query q k, r, P => ∀ x, Wp (k x) (q.upd r) P
  | .sample _ k, r, P => ∀ b, Wp (k b) r P

theorem Wp.bind {c : IM S u α} {f : α → IM S u β} {r P}
    (h : Wp c r fun a r' => Wp (f a) r' P) : Wp (c >>= f) r P := by
  induction c generalizing r with
  | pure a => exact h
  | query q k ih => exact fun x => ih x (h x)
  | sample p k ih => exact fun b => ih b (h b)

theorem Wp.mono {c : IM S u α} {r} {P P' : α → List (Grp S u × S.P.F) → Prop} (h : Wp c r P)
    (hP : ∀ a r, P a r → P' a r) : Wp c r P' := by
  induction c generalizing r with
  | pure a => exact hP _ _ h
  | query q k ih => exact fun x => ih x (h x)
  | sample p k ih => exact fun b => ih b (h b)

theorem Wp.of_cost {c : IM S u α} (h : c.Cost IQ.wRev 0) (r) : Wp c r fun _ r' => r' = r := by
  induction c generalizing r with
  | pure a => rfl
  | sample p k ih => exact fun b => ih b (h.of_sample b) r
  | query q k ih =>
    obtain ⟨h0, hk⟩ := h.of_query
    have : q.upd r = r := by cases q <;> first | rfl | simp [IQ.wRev] at h0
    intro x; rw [this]; exact ih x (by simpa using hk x) r

theorem Wp.sound {σ : Type} {h : ∀ q, σ → PMF (IR S u q × σ)} (π : σ → List (Grp S u × S.P.F))
    (hh : ∀ q s, ∀ o ∈ (h q s).support, π o.2 = q.upd (π s)) {c : IM S u α} {s P}
    (hc : Wp c (π s) P) : ∀ o ∈ (c.run h s).support, P o.1 (π o.2) := by
  induction c generalizing s with
  | pure a => intro o ho; rw [run_pure, PMF.mem_support_pure_iff] at ho; subst ho; exact hc
  | query q k ih =>
    intro o ho
    obtain ⟨x, hx, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih x.1 (hh q s x hx ▸ hc x.1) o ho
  | sample p k ih =>
    intro o ho
    obtain ⟨x, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih x (hc x) o ho

/-- The points of keys that are not corrupt have been revealed. -/
def RevInv (s : St S u) (r : List (Grp S u × S.P.F)) : Prop :=
  ∀ g a, g.1 ∉ s.cor → (s.rev.lookup (g, a)).isSome → (g, a) ∈ r

theorem wp_settle {s : St S u} {r} (h : RevInv s r) : Wp (settle s) r RevInv :=
  .bind ((Wp.of_cost (cost_unveils s _) r).mono fun _ _ e => e ▸ h)

theorem wp_reveals (g : Grp S u) (h μ γ) (l : List (Fin S.P.nMain)) {s : St S u} {r}
    (hs : RevInv s r) : Wp (reveals g h μ γ l s) r RevInv := by
  induction l generalizing s r with
  | nil => exact hs
  | cons j l ih =>
    unfold reveals
    split
    · exact ih hs
    intro v
    have key : ∀ r', r ⊆ r' → (g.1 ∉ s.cor → (g, γ (S.P.main j) / μ (S.P.main j)) ∈ r') →
        RevInv { s with rev := ((g, γ (S.P.main j) / μ (S.P.main j)), v) :: s.rev } r' :=
      fun r' h1 h2 g' a hc hl => by
        by_cases e : (g', a) = (g, γ (S.P.main j) / μ (S.P.main j))
        · cases e; exact h2 hc
        · rw [List.lookup_cons, beq_false_of_ne e] at hl; exact h1 (hs _ _ hc hl)
    by_cases hc : g.1 ∈ s.cor
    · simp only [hc, not_true, if_false]
      exact ih (key _ (List.Subset.refl _) fun h => absurd hc h)
    · simp only [hc, not_false_iff, if_true]
      exact fun _ => ih (key _ (List.subset_cons_self _ _) fun _ => List.mem_cons_self)

variable (K : Keys S u)

theorem cost_server (q : PQ S u) (s : St S u) :
    (server K q s).Cost IQ.wRev (q.wE * S.P.nMain) := by
  rcases q with ⟨i, t, ct, w⟩ | ⟨i, t, x⟩ | i
  · refine (cost_call _).bind' (m := S.P.nMain) (fun r => ?_) (by simp [IQ.wRev, PQ.wE])
    split
    · split
      · exact .pure _ _
      split
      · exact .pure _ _
      refine (cost_reveals _ _ _ _ _ _).bind' (m := 0) (fun s => ?_) (by simp)
      refine (cost_settle _).bind (m := 0) fun s => ?_
      dsimp only
      split
      · exact .pure _ _
      split
      · exact ((cost_call _).map _).bind (m := 0) fun _ => .pure _ _
      · exact (cost_chunks _ _).bind (m := 0) fun c =>
          ((cost_call (.hc _ _ c)).map _).bind (m := 0) fun _ => .pure _ _
    · exact .pure _ _
  · refine (cost_call _).bind' (m := 0) (fun r => ?_) (by simp [IQ.wRev])
    split
    · exact (cost_call _).map _
    · exact .pure _ _
  · exact ((cost_settle _).map _).mono (Nat.zero_le _)

theorem wp_server (q : PQ S u) {s : St S u} {r} (hs : RevInv s r) :
    Wp (server K q s) r fun o => RevInv o.2 := by
  rcases q with ⟨i, t, ct, w⟩ | ⟨i, t, x⟩ | i
  · intro x
    simp only [IQ.upd, Comp.bind]
    split
    · split
      · exact hs
      split
      · exact hs
      refine .bind ((wp_reveals _ _ _ _ _ hs).mono fun s r hs => ?_)
      refine .bind ((wp_settle hs).mono fun s r hs => ?_)
      split
      · exact hs
      split
      · exact fun _ => hs
      · refine Wp.bind ((Wp.of_cost (cost_chunks _ _) r).mono fun _ _ e => ?_)
        subst e; exact fun _ => hs
    · exact hs
  · intro x
    simp only [IQ.upd, Comp.bind]
    split
    · exact fun _ => hs
    · exact hs
  · exact .bind ((wp_settle (s := { s with cor := i :: s.cor }) fun g a hc =>
      hs g a fun h => hc (List.mem_cons_of_mem _ h)).mono fun _ _ h => h)

end Sylvanite.Suite.QPrf
