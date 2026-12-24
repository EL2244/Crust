import Gyre.Engine.Witness.Armed
import Gyre.Engine.Proof.ProgressSets
import Gyre.Engine.Proof.Padded
import Gyre.Engine.Statement.Progress
import Gyre.Engine.Proof.StrongEnd
/-! # Witnesses: a released signature counts as given, and the premises of progress can hold -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset Polynomial Strong
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)

attribute [local irreducible] List.ofFn finish accepted publicPart fed pieces Circ.run value in
/-- Witness. For every hash, ExpandA, key and message, the honest parties alone can store that key, prepare and check an attempt,
open its view on the message, and send shares of the mask. The attempt is the one that the batch holds, its three opened vectors
give a signature that the stock verifier accepts, and the signature counts as given in the strong game. The engine's own oracles
answer freely at each move. -/
theorem signs (hp : Roomy p) (κ : KeyDraw) (m : Bytes) : ∃ (ω : Coins p) (s : State p) (name : Name p) (M : Members p) (V : View p)
    (r : Ready Fq) (o₁ o₂ : List Fq) (P : List Fq[X]) (σ : Sig), Reached gyre H E ω s ∧
    name.rho = κ.2.2 ∧ name.t = image (E κ.2.2) κ.key ∧
    (sharing gyre H E ω (.sign name 0 1, M) V).1.map (eval 0) =
      spend gyre H (.of (name.rho, E name.rho) name.t) name.t (modq κ.key.1) 0 2 none [r] ∧
    (finish H (E name.rho) name.t (modq κ.key.1) r (muOf H (.of (name.rho, E name.rho) name.t) m)).run =
      ([o₁, o₂, P.map (eval 0)], some σ) ∧
    Valid H (name.rho, E name.rho) name.t m σ ∧ Given H E ω s name m σ ∧ (∀ x ∈ P, x.natDegree ≤ p.f) ∧
    ∀ j ∉ p.C, (s.stored j name).isSome ∧ (j, (Task.sign name 0 1, M),
      Statement.shares (V ++ [.message m, .echoed, .shown o₁, .shown o₂]) (P.map (eval (point j)))) ∈ s.said := by
  obtain ⟨ω, h⟩ := armedAt H E hp κ ∅ m
  obtain ⟨s, name, U, r, s1, os, σ, l, A, e₁, e₂, e₃⟩ := h _ (fun _ _ x => x) (.inl (listing_le hp _))
  obtain ⟨o₁, o₂, o₃, rfl⟩ := List.length_eq_three.1 A.three
  obtain ⟨P, rfl, hP, -, s', l', m', -, a, q⟩ := A.full hp
  set b := whole ω (.sign name 0 1) (listing #(honest p) ∅)
  have hq := hp.ok.2.1.trans hp.quorum
  obtain ⟨j, hj⟩ : (honest p).Nonempty := card_pos.1 (by omega)
  have k := A.keyed.mono m'
  have h0 : ((sharing gyre H E ω b.sid (.dealt b.D b.h :: (U ++ [.message m, .echoed]))).1.map (eval 0)) =
      spend gyre H (.of (name.rho, E name.rho) name.t) name.t s1 0 (0 + 1) (some m) [r] := by
    rw [(clear_append b U _).1, show (sharing gyre H E ω b.sid (.dealt b.D b.h :: U)).1.map (eval 0) = _ from A.node,
      spend_none _ _ _ _ _ _ 1 (by simp)]
    simp only [Plan.run_cons, Plan.run_nil]
    exact congrArg Prod.fst (spend_settle (Γ := gyre) H _ name.t s1 0 1 (some m) [r])
  have f0 := spend_front gyreGood H (.of (name.rho, E name.rho) name.t) name.t s1 0 0 m (rs := [r]) (by simp)
  rw [← h0, Plan.front_map] at f0
  have nd := (node_at b gyreGood k hj (U ++ [.message m, .echoed])).1
  generalize (sharing gyre H E ω b.sid (.dealt b.D b.h :: (U ++ [.message m, .echoed]))).1 = c at f0 nd
  obtain ⟨v, note, c, rfl⟩ : ∃ v n c', c = .show v n c' := by cases c <;> first | exact ⟨_, _, _, rfl⟩ | simp [Plan.front] at f0
  obtain rfl : note = [(List.ofFn r.d, m)] := f0.2
  obtain ⟨n, hn⟩ := (q j hj).2
  have val : value H E ω s' b.sid (.dealt b.D b.h :: (U ++ [.message m, .echoed, .shown o₁, .shown o₂])) =
      (List.range 640).map fun i => (P.map (eval 0)).getD i 0 := by
    have eG : ({x | x ∉ p.C ∧ ∃ n ∈ b.M x, ∃ y ∈ s'.procs[n]?, y.members = some b.M ∧ y.view.head? = some (.dealt b.D b.h)} :
        Finset (Party p)) = honest p := by
      ext x
      refine ⟨fun hx => mem_compl.2 (mem_filter.1 hx).2.1, fun hx => mem_filter.2 ⟨mem_univ _, mem_compl.1 hx, ?_⟩⟩
      obtain ⟨n, e, hn, -⟩ := a x hx
      exact ⟨n, e, _, hn, rfl, rfl⟩
    have sh (x) (hx : x ∈ honest p) : sharesAt gyre H E ω s' b.sid
        (.dealt b.D b.h :: (U ++ [.message m, .echoed, .shown o₁, .shown o₂])) x = P.map (eval (point x)) := by
      obtain ⟨z, -, -, h1, h2⟩ := ((reaches p gyre gyreGood H E ω hp.ok).2 s' (l.trans l')).said _ _ _ (q x hx).1
      rw [(skel_of_natural natural gyreGood).kind ω s' _ x] at h1
      rw [h2, sharesAt]
      revert h1
      cases (node gyre H E ω s' b.sid x (.dealt b.D b.h :: (U ++ [.message m, .echoed, .shown o₁, .shown o₂]))).1 <;>
        simp [Plan.front]
    rw [value]
    refine List.map_congr_left fun i _ => ?_
    erw [eG]
    have ev (z : Fq) : (P.map (eval z)).getD i 0 = (P.getD i 0).eval z := by rw [← List.getD_map (f := eval z), eval_zero]
    rw [ev, ← sum_weight_eval hp.ok.1 (honest p) (P := P.getD i 0) (lt_of_le_of_lt (b := p.f) (by
      by_cases hi : i < P.length
      · rw [List.getD_eq_getElem _ _ hi]; exact hP _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; simp) (by omega))]
    exact sum_congr rfl fun x hx => by rw [sh x hx, ev]
  refine ⟨ω, s', name, b.M, .dealt b.D b.h :: U, r, o₁, o₂, P, σ, l.trans l', e₁, e₂, e₃ ▸ A.node, e₃ ▸ A.opens, A.valid, ?_, hP,
    fun x hx => ⟨by rw [(k _ _ _ rfl).2 x (mem_compl.2 hx)]; rfl, (q x (mem_compl.2 hx)).1⟩⟩
  have op := A.opens
  rcases Progress.set_sig (H := H) (E := E) name s1 [r] m with ⟨x1, -⟩ | ⟨i, r', o, σ', x1, x2, x3, x4, x5, x6⟩
  · simp [op] at x1
  obtain rfl : i = 0 := by rcases i with _ | i; rfl; simp at x1
  obtain rfl : r = r' := by simpa using x1
  simp only [op, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at x2 x4 x5 x6
  obtain rfl : σ = σ' := by simpa using x2
  obtain rfl : P.map (eval 0) = o := by simpa using x4
  rw [range_getD _ _ x3] at val
  refine ⟨0, 1, b.M, j, .dealt b.D b.h :: (U ++ [Event.message m, Event.echoed]), v.map (eval (point j)), [(List.ofFn r.d, m)],
    fun o => (c o).map (eval (point j)), o₁, o₂, 0, congrArg Prod.fst nd, x5, ⟨n, ?_⟩, rfl, ?_⟩
  · rw [List.cons_append, List.append_assoc]; exact hn
  · rw [List.cons_append, List.append_assoc]
    erw [val]
    exact x6
/-- Witness. Under each key, the honest parties alone reach a state in which a valid signature counts as given in the strong game. -/
theorem given (hp : Roomy p) (κ : KeyDraw) (m : Bytes) : ∃ (ω : Coins p) (s : State p) (name : Name p) (σ : Sig),
    Reached gyre H E ω s ∧ name.rho = κ.2.2 ∧ name.t = image (E κ.2.2) κ.key ∧ (∀ j ∉ p.C, (s.stored j name).isSome) ∧
    Valid H (name.rho, E name.rho) name.t m σ ∧ Given H E ω s name m σ :=
  let ⟨ω, s, name, _, _, _, _, _, _, σ, l, a, b, _, _, v, g, _, all⟩ := signs H E hp κ m
  ⟨ω, s, name, σ, l, a, b, fun j hj => (all j hj).1, v, g⟩
/-- Witness. The premises of Finishes hold at 17 of 25 with eight silent corrupt parties, 16 attempts and 2^18 rows. -/
theorem enough : Progress.Enough (p := ⟨25, 17, 8, 2 ^ 18, 34, {j | 17 ≤ j.val}, fun _ _ => 2 ^ 18⟩) {j | j.val < 17} 16 := by
  have h1 : #({j | j.val < 17} : Finset (Fin 25)) = 17 := by decide
  have h2 : #({j | 17 ≤ j.val} : Finset (Fin 25)) = 8 := by decide
  refine ⟨⟨by decide, by decide, by decide, h2.le⟩, disjoint_left.2 fun j a b => ?_, ?_, ?_, ?_⟩
  · have := (mem_filter.1 a).2; have := (mem_filter.1 b).2; omega
  all_goals (dsimp only; erw [h1]; norm_num)
end Gyre.Engine.Witness
