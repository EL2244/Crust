import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvEval
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainBase
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellText
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.One
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.Pl
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' F : Kept T} {t t' : Right T}
structure Moved (S S' : Kept T) (m : ℕ) (i : Party G) (q : Past G) (a : Option (Repair.Run G)) (new : List (Repair.Run G × Reply G × Message G × Dig)) : Prop where
  old : S.1.2.past[m]? = some q
  lt : m < S.1.1.runs.length
  state : S'.1.1 = { S.1.1 with runs := S.1.1.runs.set m (i, a) }
  past : S'.1.2.past = S.1.2.past.modify m fun q => { q with steps := q.steps ++ new }
  fresh : S'.1.2.forged = none
variable {m : ℕ} {i : Party G} {q : Past G} {a : Option (Repair.Run G)} {new : List (Repair.Run G × Reply G × Message G × Dig)}
theorem Moved.here (h : Moved S S' m i q a new) : S'.1.2.past[m]? = some { q with steps := q.steps ++ new } := by
  rw [h.past, List.getElem?_modify_eq, h.old]; rfl
theorem Moved.other (h : Moved S S' m i q a new) {n : ℕ} (k : n ≠ m) : S'.1.2.past[n]? = S.1.2.past[n]? := by
  rw [h.past, List.getElem?_modify_ne _ _ k.symm]
theorem Moved.back (h : Moved S S' m i q a new) {n : ℕ} {q' : Past G} (k : S'.1.2.past[n]? = some q') :
    ∃ q₀ : Past G, S.1.2.past[n]? = some q₀ ∧ q₀.i = q'.i ∧ q₀.sigma = q'.sigma ∧ q₀.one = q'.one := by
  by_cases e : n = m
  · subst e; rw [h.here] at k; cases k; exact ⟨q, h.old, rfl, rfl, rfl⟩
  · exact ⟨q', h.other e ▸ k, rfl, rfl, rfl⟩
theorem Moved.map {β : Type} (h : Moved S S' m i q a new) (f : Past G → β) (k : ∀ q l, f { q with steps := l } = f q) :
    S'.1.2.past.map f = S.1.2.past.map f := by
  refine List.ext_getElem? fun n => ?_
  rw [List.getElem?_map, List.getElem?_map]
  by_cases e : n = m
  · subst e; rw [h.here, h.old]; exact congrArg some (k ..)
  · rw [h.other e]
theorem Moved.length (h : Moved S S' m i q a new) : S'.1.2.past.length = S.1.2.past.length := by rw [h.past, List.length_modify]
theorem Moved.alive (h : Moved S S' m i q a new) : Shell.alive S'.1 m = a := by
  rw [Shell.alive, h.state]; simp [h.lt]
theorem Moved.alive' (h : Moved S S' m i q a new) {n : ℕ} (k : n ≠ m) : Shell.alive S'.1 n = Shell.alive S.1 n := by
  rw [Shell.alive, h.state]; simp only; rw [List.getElem?_set_ne k.symm]; rfl
theorem Moved.rs (h : Moved S S' m i q a new) (n : ℕ) : rsOf S'.1 n = rsOf S.1 n := by
  have := congrArg (·[n]?) (h.map (·.rs) fun _ _ => rfl); simp only [List.getElem?_map] at this; rw [rsOf, this]; rfl
theorem Moved.sigma (h : Moved S S' m i q a new) (n : ℕ) : sigmaOf S'.1 n = sigmaOf S.1 n := by
  have := congrArg (·[n]?) (h.map (·.sigma) fun _ _ => rfl); simp only [List.getElem?_map] at this; rw [sigmaOf, this]; rfl
theorem Moved.nth (h : Moved S S' m i q a new) {n : ℕ} (k : n ≠ m) (j : ℕ) : Shell.nth S'.1 n j = Shell.nth S.1 n j := by
  simp only [Shell.nth, steps, h.other k]
theorem Moved.nth' (h : Moved S S' m i q a new) (j : ℕ) : Shell.nth S'.1 m j = (q.steps ++ new)[j]? := by
  simp [Shell.nth, steps, h.here]
theorem Moved.mine (h : Moved S S' m i q a new) : mineOf r S'.1 = mineOf r S.1 := by
  unfold mineOf; rw [h.length]; congr 2; funext n
  have := congrArg (·[n]?) (h.map (·.i) fun _ _ => rfl); simp only [List.getElem?_map] at this; rw [this]
def still (b : Box' T) := (b.lost, b.won, b.mine, b.pid, b.made, b.past, b.roots, b.macs, b.pads, b.group, b.log, b.links, b.shares, b.sent,
  b.seeds)
theorem corr_move (h : Corr g C' ld r S t) (e : Ext S S') (v : Moved S S' m i q a new) {a' run}
    (up : t'.1 = { t.1 with insts := t.1.insts.set m (i, a'), run := run }) (c : still t'.2 = still t.2)
    (here : a' = a.map (blank (fun j => ¬ (OnRun t'.1 m ∧ Honest j)) fun j => (run.map (·.rest j i)).getD []))
    (other : ∀ n j x, n ≠ m → S.1.1.runs[n]? = some (j, some x) →
      blank (fun k => ¬ (OnRun t'.1 n ∧ Honest k)) (fun k => (run.map (·.rest k j)).getD []) x =
      blank (fun k => ¬ (OnRun t.1 n ∧ Honest k)) (fun k => (t.1.run.map (·.rest k j)).getD []) x)
    (kem : ∀ n, n ≠ m → t'.2.kem n = t.2.kem n) (kem' : ∀ x ∈ a, ∃ σ rs V e y, x = .two σ rs V e y ∧ t'.2.kem m = some V)
    (past : m ∉ t.2.past ∨ OnRun t'.1 m) (watched : t.2.watched ⊆ t'.2.watched)
    (named : ∀ R ∈ t.1.run, R.named → ∃ R' ∈ run, R'.named ∧ R'.ms = R.ms ∧ R'.kept = R.kept)
    (onrun : ∀ n, OnRun t.1 n → OnRun t'.1 n)
    (star : ∀ R ∈ run, ∃ pid V₁, t.2.pid = some pid ∧ Star g C' ld r S' R t'.1 t'.2 pid V₁)
    (plain : run = none → Plain t'.2 ∧ ∀ m ∈ t.1.mine, (nth S'.1 m 0 = none → t'.2.toss = none ∧ (alive S'.1 m).isSome) ∧
      ∀ y e z, nth S'.1 m 0 = some (y, .one e, z) → ∃ j, Honest j ∧ (j, e j) ∉ t.1.firsts ∧ (e j).nonce ∈ t'.2.watched)
    (toss : t.1.mine = none → t'.2.toss = none ∧ run = none) : Corr g C' ld r S' t' := by
  simp only [still, Prod.mk.injEq] at c
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := c
  have rn : t'.1.run = run := by rw [up]
  have s := v.state
  refine ⟨c1 ▸ h.lost, c2 ▸ h.won, by rw [up, s]; exact h.vk, by rw [up, s]; exact h.params, by rw [up, s]; exact h.away,
    by rw [up, s]; exact h.log, v.fresh, ?_, by rw [up, s]; simpa using h.length, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun V x => (h.roots V (c7 ▸ x)).imp fun z y => ⟨foreign_mono y.1 e, y.2⟩, ?_, ?_, fun x y => later_mono (h.macs x (c8 ▸ y)) e,
    fun x y => later_mono (h.pads x (c9 ▸ y)) e, ?_, by rw [up, s, c12]; exact h.links, by rw [s]; exact h.logs,
    by rw [rn, c4]; exact star, by rw [rn]; rw [up] at *; exact plain, by rw [rn]; rw [up] at *; exact toss⟩
  · unfold Twice; rw [v.map (·.one.nonce) fun _ _ => rfl]; exact h.once
  · intro n j x k
    rw [rn]; rw [s] at k
    by_cases o : n = m
    · subst o; simp only [List.getElem?_set_self v.lt] at k; cases k
      rw [← here, up]; exact List.getElem?_set_self (h.length ▸ v.lt)
    · simp only [List.getElem?_set_ne (Ne.symm o)] at k
      have := h.insts n j x k
      rw [show t'.1.insts[n]? = t.1.insts[n]? by rw [up]; exact List.getElem?_set_ne (Ne.symm o), this]
      cases x with
      | none => rfl
      | some x => simp only [Option.map_some, other n j x o k]
  · rw [v.map (fun q => (q.i, q.one)) fun _ _ => rfl, up]; exact h.firsts
  · rw [v.mine, c3, up]; exact h.mine
  · rw [c4, s, h.pid]; simp only [← List.length_eq_zero_iff, v.length]
  · intro n q' k; obtain ⟨q₀, k, x, y, -⟩ := v.back k; rw [c4, c5, ← x, ← y]; exact h.made n q₀ k
  · intro n k; rw [v.length] at k
    have : n ≠ m := by have := (List.getElem?_eq_some_iff.1 v.old).1; omega
    rw [c5, c6, kem n this]; exact h.unmade n k
  · intro q' k; obtain ⟨n, k⟩ := List.getElem?_of_mem k; obtain ⟨q₀, k, -, -, y⟩ := v.back k
    exact y ▸ watched (h.watched q₀ (List.mem_of_getElem? k))
  · intro n x k
    by_cases o : n = m
    · subst o; rw [v.alive] at k; obtain ⟨σ, rs, V, e, y, rfl, z⟩ := kem' x k; exact z
    · rw [v.alive' o] at k; rw [kem n o]; exact h.kem n x k
  · intro n k
    rw [c6] at k
    rcases h.past n k with o | o
    · exact .inl (onrun n o)
    · by_cases nm : n = m
      · subst nm; rcases past with p | p
        · exact absurd k p
        · exact .inl p
      · exact .inr fun x y => by rw [v.alive' nm] at y; exact o x y
  · rw [s]
    refine ⟨by rw [up]; exact h.signers.1, fun n x y k k' => ?_⟩
    have := h.signers.2 n x y k (by rw [up] at k'; exact k')
    rcases y with y | ⟨gid, j⟩
    · exact ⟨this.1, by rw [up, s]; exact this.2.1, later_mono this.2.2 e⟩
    · obtain ⟨a1, a2, a3, a4, ⟨R, x1, x2, x3, x4⟩, a5⟩ := this
      obtain ⟨R', y1, y2, y3, y4⟩ := named R x1 x2
      refine ⟨c10 ▸ a1, a2, a3, a4, ⟨R', rn ▸ y1, y2, ?_, by rw [y4]; exact x4⟩, by rw [c12, s]; exact a5⟩
      have rs : rsOf S'.1 = rsOf S.1 := funext v.rs
      unfold Shared seedOf seedAt at *; rw [c13, c15, y3, rs]; exact x3
end Rime.Estimates.Repair.Still.Keygen.Shell.One
