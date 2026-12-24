import Gyre.Engine.Witness.Drive
/-! # Starting a batch: processes, dealings and tests -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

/-- The honest parties. -/
def honest (p : Setup) : Finset (Party p) := p.Cᶜ
/-- The list that names a new process, from number `base` on, for each honest party, and also names the parties of `X`. -/
def listing (base : ℕ) (X : Finset (Party p)) : Members p := fun j =>
  if j ∈ honest p then some (base + (honest p).toList.idxOf j) else if j ∈ X then some 0 else none
def fresh (task : Task p) (j : Party p) : Proc p := ⟨j, task, none, [], false, none⟩
theorem starts (task : Task p) (L : List (Party p)) (hL : ∀ i ∈ L, i ∉ p.C) (s : State p) (hl : s.procs.length + L.length ≤ p.procs)
    (hs : ∀ name w B, task = .sign name w B → ∀ i ∈ L, (s.stored i name).isSome) :
    Later Γ H E ω s { s with procs := s.procs ++ L.map (fresh task) } := by
  induction L generalizing s with
  | nil => simpa using Relation.ReflTransGen.refl
  | cons i L ih =>
    simp only [List.length_cons] at hl
    refine .head (next_start i task (hL i (by simp)) (by omega) fun _ _ _ e => hs _ _ _ e i (by simp)) ?_
    simpa [fresh] using ih (fun j hj => hL j (by simp [hj])) { s with procs := s.procs ++ [fresh task i] } (by simp; omega)
      fun _ _ _ e j hj => hs _ _ _ e j (by simp [hj])
theorem at_fresh (task : Task p) (X) (s : State p) : At (listing s.procs.length X)
    { s with procs := s.procs ++ (honest p).toList.map (fresh task) } (honest p) (fresh task) := fun j hj => by
  refine ⟨_, if_pos hj, ?_, rfl⟩
  have h : j ∈ (honest p).toList := mem_toList.2 hj
  simp [List.getElem?_append_right, List.getElem?_idxOf h]
/-- The batch in which all honest parties deal, each with the challenge 0. -/
def whole (ω : Coins p) (task : Task p) (M : Members p) : Bat p where
  task := task
  M := M
  D := honest p
  h i := if i ∈ honest p then some (header (rowsOf (task, M)) (ω.of ((M i).getD 0)) 0) else none
  own i := some (header (rowsOf (task, M)) (ω.of ((M i).getD 0)) 0)
  plain _ hi := ⟨_, if_pos hi, .inl rfl⟩
theorem total_at (γ : Ext Fq) (c : Rows p (Poly p)) (j : Party p) :
    ∑ e, point j ^ e.val • total γ (fun t => c t e) = total γ fun t => (c t).at j := by
  have h (t : ℕ) : nth (fun t => (c t).at j) t = ∑ e : Fin (p.f + 1), point j ^ e.val * nth (fun t => c t e) t := by
    unfold nth; split <;> simp [Poly.at, mul_comm]
  funext k
  simp only [total, Ext.read, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h, mul_add, sum_add_distrib, mul_sum,
    sum_mul, mul_assoc]
  rw [sum_comm]
/-- A step of dealing with no upper bound on the list. -/
def Deals (ω : Coins p) (s s' : State p) : Prop := ∃ n x M γ, s.procs[n]? = some x ∧ x.members = none ∧ M x.party = some n ∧
  p.T ≤ #{i | (M i).isSome} ∧ (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs[m]?, y.party = i ∧ y.task = x.task) ∧
  s' = { s with procs := s.procs.set n { x with members := some M, own := some (header (rowsOf (x.task, M)) (ω.of n) γ) } }
/-- All honest parties start, deal and test. `Nx` holds the moves of the game, and it lets this list deal. -/
theorem begin {Nx : State p → State p → Prop} (hN : ∀ s s', Next Γ H E ω s s' → Nx s s') (task : Task p) (X : Finset (Party p))
    (hT : p.T ≤ #(honest p)) (hl : s.procs.length + #(honest p) ≤ p.procs)
    (hs : ∀ name w B, task = .sign name w B → ∀ i ∈ honest p, (s.stored i name).isSome)
    (hX : #{i | (listing s.procs.length X i).isSome} ≤ p.T + p.f ∨ ∀ s s', Deals ω s s' → Nx s s') :
    ∃ s', Relation.ReflTransGen Nx s s' ∧ Mono Γ H E ω s s' ∧ s'.procs.length = s.procs.length + #(honest p) ∧
      At (listing s.procs.length X) s' (honest p) ((whole ω task (listing s.procs.length X)).proc []) := by
  set M := listing s.procs.length X
  have hh {i} (hi : i ∈ honest p) : i ∉ p.C := mem_compl.1 hi
  have l₀ := Relation.ReflTransGen.mono hN _ _ (starts (Γ := Γ) (H := H) (E := E) (ω := ω) task (honest p).toList (fun i hi => hh (mem_toList.1 hi)) s
    (by simpa using hl) fun _ _ _ e i hi => hs _ _ _ e i (mem_toList.1 hi))
  have hM : p.T ≤ #{i | (M i).isSome} := hT.trans (card_le_card fun i hi => by simp [M, listing, hi])
  obtain ⟨s₁, l₁, m₁, f₁, t₁, -⟩ := each_member (M := M) (Nx := Nx) (Γ := Γ) (H := H) (E := E) (ω := ω) (Q := fun _ _ => True)
    (b := fun j => ⟨j, task, some M, [], false, (whole ω task M).own j⟩) (fun _ => rfl) (fun _ _ _ _ _ => trivial)
    (fun s' j hj n _ mid e hn => by
      have h5 : ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s'.procs[m]?, y.party = i ∧ y.task = task := fun i hi m hm => by
        obtain ⟨m', e', y, hy, h⟩ := mid i (mem_compl.2 hi)
        obtain rfl : m' = m := Option.some.inj ((Option.mem_def.1 e').symm.trans hm)
        exact ⟨y, hy, by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩
      refine ⟨_, .single (hX.elim (fun x => hN _ _ (next_deal 0 hn rfl e hM x h5)) fun x => x _ _ ⟨n, _, M, 0, hn, rfl, e, hM, h5, rfl⟩),
        mono_of (fun _ h => h) rfl (fun _ h => h) rfl, trivial, ?_⟩
      simp only [whole, e, fresh, Option.getD_some]) (show At M _ _ _ from at_fresh task X s)
  obtain ⟨s₂, l₂, m₂, f₂, t₂, -⟩ := each_member (M := M) (Nx := Nx) (Γ := Γ) (H := H) (E := E) (ω := ω) (Q := fun _ _ => True)
    (b := (whole ω task M).proc []) (fun _ => rfl) (fun _ _ _ _ _ => trivial) (fun s' j hj n _ mid e hn => by
      refine ⟨_, .single (hN _ _ (next_test ⟨hn, rfl⟩ rfl (honest p) (whole ω task M).h rfl hj hT (fun _ => hh) fun i => ?_)),
        mono_of (fun _ h => h) rfl (fun _ h => h) rfl, trivial, rfl⟩
      split
      · rename_i hi
        obtain ⟨m, e', y, hy, h⟩ := mid i hi
        refine ⟨by rw [Option.mem_def.1 e']; rfl, _, if_pos hi, ?_, ?_⟩
        · rw [if_neg (hh hi)]
          exact ⟨m, e', y, hy, by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩
        · simp only [pointsOf, whole, if_pos hi, header, Option.bind_some, Option.elim_some]
          exact total_at ..
      · rename_i hi; exact if_neg hi) t₁
  exact ⟨s₂, l₀.trans (l₁.trans l₂), .trans (b := { s with procs := s.procs ++ (honest p).toList.map (fresh task) })
    (mono_of (fun _ h => h) rfl (fun _ h => h) rfl) (m₁.trans m₂),
    by rw [f₂.1, f₁.1]; simp, t₂⟩
end Gyre.Engine.Witness
