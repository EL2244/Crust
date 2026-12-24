import RobustTables.Proof.Blame.ApartPair

/-! # A dispute from the signatures to the pads runs alike in both runs -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open MoulinCores (coupled_seq coupled_binds coupled_right)
namespace Parting
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {Z : Y.Cheats C} {b : Keys Y} {ε : ℝ} {d : X.Dispute} {l : Option (Listing p)} {k : ℕ}

/-- The signature of `j` on its sketch `y` toward `i` passes. An honest end has signed in the ideal run too, and its sketch is that of the pair. -/
def Ends (d : X.Dispute) (j i : p.Party) (y : X.Both) (σ : Left' Z) (τ : Right' C' g Z b) : Prop :=
  (∃ s, σ.1.signed j = some s ∧ Passes σ.2.book j (sketchText g d j i y) s) ∧
    (j ∉ C → (j, i, d, y) ∈ τ.2.2.2.1.signed ∧ y = After.sketchOf C (wiresOf (low g)) (latesOf (low g)) d s(j, i))
/-- The pair has opened in both runs. -/
def Shown (e : Sym2 p.Party) (σ : Left' Z) (τ : Right' C' g Z b) : Prop := Meets C e ∧ σ.1.opened e = keysIn g e ∧ e ∈ τ.2.2.2.1.opened
theorem safe_gather {β : Type} {S : Finset p.Party} {f : (j : p.Party) → Y.Player C (Option β)} {N : Y.Net Z.σ} {s told}
    {w : (p.Party → Option β) → Y.Player C ((p.Party → Option β) × Y.Net Z.σ)} (a : ∀ j ∈ S \ C, Safely (Fitting N.fixed s N.front told) (fun _ => True) (f j))
    (c : ∀ x, Safely (Fitting N.fixed s N.front told) (fun _ => True) (w x)) : Safely (Fitting N.fixed s N.front told) (fun _ => True) (gather Z S f w) :=
  (Safely.each fun j => .ite (a j) fun _ => .pure trivial).bind fun x _ => (c x).bind fun _ _ => trivial
theorem safe_tell (tells : Tells) (w) (N : Y.Net Z.σ) (s told) : Safely (Fitting N.fixed s N.front told) (fun _ => True) (Ledger.tell Z w N) :=
  (tells p X Y C Z w N s told).mono (fun _ => id) fun _ _ => trivial
theorem safe_does {ok : Bytes ⊕ Y.Deed C → Prop} {x : Y.Deed C} (h : ok (.inr x)) : Safely ok (fun _ => True) (Ledger.does x) := .call h
theorem safe_sign (tells : Tells) {S : Finset p.Party} {ψ other} {N : Y.Net Z.σ} {s told} (h : ∀ j ∈ S \ C, told j ↔ Signer d ψ other s j) :
    Safely (Fitting N.fixed s N.front told) (fun _ => True) (Ledger.network Z (.inr (.round S (.sign d ψ other))) N) := by
  refine Safely.bind (safe_gather (fun j hj => safe_does fun _ => h j hj) fun x => safe_tell tells (.sign d other x) N s told) fun r _ => ?_
  refine Safely.bind (safe_does (x := .keys) trivial) fun _ _ => ?_
  exact Safely.bind (Safely.each fun j => safe_does (x := .ask (.sketch s(j, other j) d)) trivial) fun _ _ => .pure trivial
theorem safe_pair (tells : Tells) {i j ψ ψ'} {N : Y.Net Z.σ} {s told} :
    Safely (Fitting N.fixed s N.front told) (fun _ => True) (Ledger.network Z (.inr (.pair i j d ψ ψ')) N) :=
  Safely.bind (safe_gather (fun x _ => safe_does (x := .point x i j d ψ ψ' _ _) trivial) fun x => safe_tell tells (.point i j d _ _ x) N s told) fun _ _ => .pure trivial
theorem alike_order (owns : ∀ x τ, Own C' g Z b τ.1 → ∀ r ∈ (idealOrder C' Q key Z g b x τ).support, Own C' g Z b r.2.1) {x : X.Order} {I : Left' Z → Right' C' g Z b → Prop}
    {J : x.Reply → Left' Z → Right' C' g Z b → Prop} (own : ∀ σ τ, I σ τ → Own C' g Z b τ.1)
    (h : ∀ σ τ, I σ τ → Coupled (fun r r' => r.2.Bad ∨ r.1.1 = r'.1.1 ∧ (Own C' g Z b r'.1.2 → J r.1.1 (r.1.2, r.2) (r'.1.2, r'.2))) 1 0
      (lawWith (onDeed C' Q key g) (Ledger.network Z (.inr x) σ.1) σ.2) (lawWith (onMove C' Q key g) (Firm.network C (cheats C' Z (extras g) b) (.inr x) τ.1) τ.2)) :
    Alike C' Q key g Z b I (order x) J := fun σ τ i => order_twin owns (own σ τ i) (h σ τ i)

variable (inside : Inside) (record : Recorded) (keeps : Keeps) (small : OnSmall) (pair : OnPair) (along : Along) (tells : Tells) (owns : Owns) (quorum' : Quorum)
  (fine : X.Fine C C' ε) (ok : Y.Ok C)
include inside record keeps small pair along tells owns fine ok in
theorem sign_alike (S : Finset p.Party) (ψ : p.Party → p.Party → X.Both) (other : p.Party → p.Party) :
    Alike C' Q key g Z b (Tied C' key g Z b l k) (order (.round S (.sign d ψ other))) fun a σ τ => Tied C' key g Z b l k σ τ ∧
      ((∀ j ∈ S, a j ≠ none) → ∀ j ∈ S, Ends d j (other j) (ψ j (other j)) σ τ) := by
  refine alike_order (owns p X Y C C' Q ε key g fine ok Z b) (fun _ _ h => h.own) fun σ τ h => ?_
  show Coupled _ 1 0 _ (lawWith _ ((each p.N fun j => if j ∈ S \ C then (Round.sign d ψ other).honest j else pure none) >>= _) _)
  rw [lawWith_seq]
  refine coupled_right _ fun y hy => ?_
  obtain ⟨e₁, e₂, e₃, e₄⟩ := ideal_sign h.inv.kept h.near.state hy
  have near : Near (2 * σ.2.count.2.2 - k + 2 * #(S \ C)) σ.2 y.2 := ⟨h.near.state.trans e₁.symm, by rw [e₂]; exact h.near.hash, by rw [e₂]; exact h.near.tries, by
    have := h.near.others
    rw [e₂]; simp only [Prod.snd_add]; push_cast; omega⟩
  have fixed : τ.1.fixed = σ.1.fixed := h.own.fixed.trans (by rw [h.held])
  have t := tell_twin (Q := Q) inside fine ok (.round S (.sign d ψ other) y.1) h.held fixed h.front h.named h.inv near (by
    rw [← h.front]
    refine safe_sign tells fun j hj => ?_
    show y.1 j ≠ none ↔ _
    rw [e₄ j (mem_sdiff.1 hj).2]
    simp [(mem_sdiff.1 hj).1])
  rw [lawWith_seq, ← PMF.bind_pure (lawWith (onDeed C' Q key g) _ σ.2)]
  refine coupled_seq t fun r r' e => .pure ?_
  obtain ⟨⟨a, N₁⟩, u'⟩ := r
  obtain ⟨⟨c, N'⟩, v'⟩ := r'
  by_cases bad : u'.Bad
  · exact .inl bad
  obtain ⟨rfl, held, up, near', grows, front, acts, quiet⟩ := e.resolve_left bad
  obtain ⟨⟨o, T, s, rfl, pass⟩, count, same⟩ := sim_sign record keeps small pair along tells fine ok h.inv h.ready h.front h.named acts bad
  refine .inr ⟨funext fun j => ?_, fun own => ⟨tied_next h up grows front near' (by dsimp only at count ⊢; omega) own held rfl rfl h.off, fun all j hj => ⟨pass j hj (all j hj), fun n => ?_⟩⟩⟩
  · dsimp only
    split_ifs with m
    exacts [rfl, (same j m).trans (e₄ j m).symm]
  · have z : Signer d ψ other σ.2.state j := by_contra fun z => all j hj ((same j n).trans (if_neg fun w => z w.2))
    refine ⟨?_, (truth_of (rowsExact_of rowKey rowWide) p X Y C C' ε key _ (keysIn g) _ j fine ok h.inv.kept).2 d _ _ _ z.1 (z.2.imp fun _ w => ⟨w.1, w.2.2⟩)⟩
    show _ ∈ v'.2.2.1.signed
    rw [show v'.2.2.1 = y.2.2.2.1 from quiet]
    exact e₃ j (mem_sdiff.2 ⟨hj, n⟩) z

include inside record keeps pair along tells owns quorum' fine ok in
theorem pair_alike {i j : p.Party} {ψ ψ' : X.Both} (ne : i ≠ j) (differ : ψ ≠ ψ') :
    Alike C' Q key g Z b (fun σ τ => Tied C' key g Z b l k σ τ ∧ Ends d i j ψ σ τ ∧ Ends d j i ψ' σ τ) (order (.pair i j d ψ ψ')) fun _ σ τ =>
      Tied C' key g Z b l k σ τ ∧ Shown s(i, j) σ τ := by
  refine alike_order (owns p X Y C C' Q ε key g fine ok Z b) (fun _ _ h => h.1.own) fun σ τ ⟨h, ⟨⟨s, a₁, a₂⟩, a₃⟩, ⟨s', b₁, b₂⟩, b₃⟩ => ?_
  have meets : Meets C s(i, j) := by_contra fun n => differ (by
    rw [(a₃ fun m => n ⟨i, by simp, m⟩).2, (b₃ fun m => n ⟨j, by simp, m⟩).2, Sym2.eq_swap])
  show Coupled _ 1 0 _ (lawWith _ (Firm.play (.late (.pair i j d ψ ψ')) >>= _) _)
  rw [lawWith_seq]
  refine coupled_right _ fun y hy => ?_
  obtain ⟨r₀, n₀, F₀, W₀, V₀⟩ := y
  obtain ⟨m, e₂⟩ := mem_onMove (x := .inr (.late (.pair i j d ψ ψ'))) (v := τ.2) (path_call.1 (mem_path.1 hy))
  obtain ⟨e₃, m⟩ := (plays_late' (by simp) (by simp)).1 (path_call.2 m)
  have c : i ≠ j ∧ ψ ≠ ψ' ∧ (i ∈ C ∨ (i, j, d, ψ) ∈ τ.2.2.2.1.signed) ∧ (j ∈ C ∨ (j, i, d, ψ') ∈ τ.2.2.2.1.signed) :=
    ⟨ne, differ, or_iff_not_imp_left.2 fun n => (a₃ n).1, or_iff_not_imp_left.2 fun n => (b₃ n).1⟩
  simp only [step, if_pos c, mem_fixed_map, mem_masksOf, exists_eq_left, Prod.mk.injEq] at m
  obtain ⟨rfl, rfl, rfl⟩ := m
  obtain rfl : F₀ = τ.2.2.1 := e₃
  dsimp only at e₂
  have near : Near (2 * σ.2.count.2.2 - k + 1) σ.2 (n₀, τ.2.2.1, { τ.2.2.2.1 with opened := insert s(i, j) τ.2.2.2.1.opened }, τ.2.2.2.2) :=
    ⟨h.near.state, by rw [e₂]; exact h.near.hash, by rw [e₂]; exact h.near.tries, by
      have := h.near.others
      rw [e₂]; show ((τ.2.1.2.2 + 1 : ℕ) : ℤ) ≤ _; omega⟩
  have fixed : τ.1.fixed = σ.1.fixed := h.own.fixed.trans (by rw [h.held])
  have t := tell_twin (Q := Q) inside fine ok (.pair i j d ψ ψ') h.held fixed h.front h.named h.inv near (by
    rw [← h.front]
    exact Safely.map (safe_pair tells) fun _ _ => trivial)
  rw [clerk, lawWith_map, ← PMF.map_id (lawWith (onMove C' Q key g) _ _)] at t
  rw [lawWith_seq, ← PMF.bind_pure (lawWith (onDeed C' Q key g) _ σ.2)]
  refine coupled_seq (coupled_supp t.of_map) fun r r' e => .pure ?_
  obtain ⟨⟨a, N₁⟩, u'⟩ := r
  obtain ⟨⟨c, N'⟩, v'⟩ := r'
  by_cases bad : u'.Bad
  · exact .inl bad
  obtain ⟨-, held, up, near', grows, front, -, quiet⟩ := e.1.resolve_left bad
  obtain ⟨rfl, f₁, f₂, f₃, f₄, count⟩ := sim_pair record keeps pair along tells quorum' fine ok h.inv h.ready h.front h.named h.off ne differ meets a₁ b₁ a₂ b₂
    (mem_path.1 e.2.1) bad
  refine .inr ⟨rfl, fun own => ⟨tied_next h up grows front near' (by dsimp only at count ⊢; omega) own held f₂ f₃ f₄, meets, f₁, ?_⟩⟩
  show _ ∈ v'.2.2.1.opened
  rw [show v'.2.2.1 = _ from quiet]
  exact Set.mem_insert _ _

include record keeps small owns fine ok in
theorem pads_alike (y : Label p) (e : Sym2 p.Party) :
    Alike C' Q key g Z b (fun σ τ => Tied C' key g Z b l (k + 1) σ τ ∧ Shown e σ τ) (order (.pads y e)) fun _ σ τ => Tied C' key g Z b l k σ τ ∧ Shown e σ τ := by
  refine alike_order (owns p X Y C C' Q ε key g fine ok Z b) (fun _ _ h => h.1.own) fun σ τ ⟨h, meets, known, opened⟩ => coupled_both fun r hr r' hr' => ?_
  obtain ⟨⟨a, u'⟩, ha, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨⟨c, v'⟩, hc, rfl⟩ := mem_lawWith_map.1 hr'
  have ha : Step C' Q key g (.inr (.ask (.pad y e (σ.1.opened e)))) σ.2 a u' := path_call.1 (mem_path.1 ha)
  obtain ⟨m, e₂⟩ := mem_onMove (x := .inr (.late (.pads y e))) (v := τ.2) (path_call.1 (mem_path.1 hc))
  obtain ⟨e₃, e₄⟩ := plays_pads (path_call.2 m)
  obtain ⟨still, e₅⟩ := (small p X Y C C' Q ε key g fine ok σ.2 u').2.1 y e _ a ha
  obtain ⟨grows, up⟩ := keeps p X Y C C' Q ε key g fine ok (.inr (.ask (.pad y e (σ.1.opened e)))) σ.2 a u' trivial h.inv trivial ha
  refine up.imp_right fun up => ⟨?_, fun own => ⟨?_, meets, known, ?_⟩⟩
  · dsimp only at e₄ ⊢
    rw [e₄, if_pos opened, e₅ meets known]
  · have le := grows.count
    refine tied_next (D := 2 * σ.2.count.2.2 - k) h up grows (congrArg (·.1.1) still.1) ⟨?_, ?_, ?_, ?_⟩ (by have := le.2.2; dsimp only; omega) own ?_ rfl rfl h.off
    · rw [still.2.2.2, e₃]; exact h.near.state
    · rw [e₂]; exact h.near.hash.trans le.1
    · rw [e₂]; exact h.near.tries.trans (add_le_add le.2.1 le.2.2)
    · have := h.near.others
      have m : (Y.most : ℤ) * σ.2.count.2.2 ≤ Y.most * u'.count.2.2 := by gcongr; exact le.2.2
      rw [e₂]; show ((τ.2.1.2.2 + 1 : ℕ) : ℤ) ≤ _; push_cast at this ⊢; omega
    · exact h.held.trans (by rw [heldOf, heldOf, Sim.oath, Sim.oath, still.1, still.2.1, still.2.2.1])
  · show _ ∈ v'.2.2.1.opened
    rw [e₃]; exact opened
/-- A loop that spends one move at each step. -/
theorem twin_mapM {W σ τ α β : Type} {V : W → Type} {H : Pair' V σ τ} {I : ℕ → σ → τ → Prop} {f : β → Prog W V α} (h : ∀ x n, Twin H (I (n + 1)) (f x) fun _ => I n)
    (L : List β) (n : ℕ) : Twin H (I (n + L.length)) (L.mapM f) fun _ => I n := by
  induction L with
  | nil => exact .pure fun _ _ => id
  | cons x L ih => rw [List.mapM_cons]; exact (h x (n + L.length)).bind fun _ => ih.bind fun _ => .pure fun _ _ => id
end Parting
open Parting

theorem apart_of (inside : Inside) (record : Recorded) (keeps : Keeps) (small : OnSmall) (pair : OnPair) (along : Along) (tells : Tells) (owns : Owns)
    (quorum' : Quorum) : Apart := fun p X Y C C' Q ε key g fine ok Z b d ψ i j l k ne differ => by
  have stays (x u r u') (h : Step C' Q key g x u r u') := (record p X Y C C' Q ε key g fine ok x u r u' h).2.1
  have less {σ τ} (h : Tied C' key g Z b l (k + (trail d.view).length) σ τ) : Tied C' key g Z b l k σ τ := h.weaken (Nat.le_add_right _ _) fun _ => id
  refine (alike_iff stays).2 (Twins.run (.bind (twins_round ((alike_iff stays).1 (sign_alike inside record keeps small pair along tells owns fine ok _ ψ _))
    (K := fun σ τ => Tied C' key g Z b l (k + (trail d.view).length) σ τ ∧ Ends d i j (ψ i j) σ τ ∧ Ends d j i (ψ j i) σ τ) (fun _ _ _ h => less h.1)
    fun a σ τ all h => ⟨h.1, ?_, ?_⟩) fun _ => .bind (twins_orders ((alike_iff stays).1 (pair_alike inside record keeps pair along tells owns quorum' fine ok ne differ)))
      fun r => .bind (J := fun _ σ τ => Tied C' key g Z b l k σ τ ∧ Shown s(i, j) σ τ) (twins_does (.map (twin_mapM
        (I := fun n σ τ => Tied C' key g Z b l n σ τ ∧ Shown s(i, j) σ τ)
        (fun y n => .map ((alike_iff stays).1 (pads_alike record keeps small owns fine ok y _))) _ k))) fun _ => .pure fun _ _ h => h.1))
  · simpa using h.2 all i (by simp)
  · simpa [ne.symm] using h.2 all j (by simp)

end RobustTables.Blame
