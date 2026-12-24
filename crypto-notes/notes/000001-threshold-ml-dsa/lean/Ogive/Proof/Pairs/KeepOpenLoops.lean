import Ogive.Proof.Pairs.KeepOpenSum
/-! # Open: the three loops of a completion -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open Ogive.Front (Shadow Inner)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' ℓ'' : Trace slots Γ}
  {t t₀ : Shadow (.pairs slots) Γ} {pid : Hash} {S : Seats slots Γ} {b K : ℕ} {cm : Fin 4 → Hash} {sum : Fin 64 → Γ.ρ.Wrap} {x : Op slots Γ} {e : Fin 2}
/-- The trace grew by calls that need no witness. -/
def Hushed (ℓ ℓ' : Trace slots Γ) : Prop := ℓ ⊆ ℓ' ∧ ∀ x ∈ ℓ', x ∈ ℓ ∨ Silent x
theorem Hushed.refl : Hushed ℓ ℓ := ⟨List.Subset.refl _, fun _ => .inl⟩
theorem Hushed.cons (h : Hushed ℓ ℓ') (m : Silent x) : Hushed ℓ (x :: ℓ') :=
  ⟨List.subset_cons_of_subset _ h.1, fun y i => (List.mem_cons.1 i).elim (fun e => .inr (e ▸ m)) (h.2 y)⟩
theorem Hushed.old (h : Hushed ℓ ℓ') (m : x ∈ ℓ') (n : ¬ Silent x) : x ∈ ℓ := (h.2 x m).resolve_right n
theorem strings_B (h : Sent a s v ℓ t pid S (inB Γ e) b K) : ((Look.sent pid S (inB Γ e) b K).view a.2 s v).2 = some (strings pid S t b K cm (inB Γ e)) := by
  obtain ⟨parts, h₁, h₂⟩ := h.2.1
  rw [strings, if_pos (inner_iff.2 (group_inB e)), h₂, h₁]; rfl

theorem loop_sent (c : Clean ℓ g v) (seat : Has ℓ (.seat pid S)) (sent : ∀ e, Sent a s v ℓ t₀ pid S (inB Γ e) b K)
    (own : ∀ e, cm (inB Γ e) = (v (.com pid S (inB Γ e) b K)).1) (proper : ∀ e, Proper ℓ g (.com pid S (inB Γ e) b K)) :
    Tri (answers a.2 s g v) (Lawful · g) (Clean · g v) (each (M := Code slots Γ) 2 (fun e => do
      check ((← op (.look (.sent pid S (inB Γ e) b K))) = (cm (inB Γ e), some (strings pid S t₀ b K cm (inB Γ e))))) t) ℓ
      fun r ℓ' => r.2 = t ∧ Clean ℓ' g v ∧ Hushed ℓ ℓ' := by
  refine (tri_each (fun _ t' ℓ' => t' = t ∧ Clean ℓ' g v ∧ Hushed ℓ ℓ') (fun _ _ => True) (fun e t' ℓ' ⟨e₁, _, k⟩ => ?_) ⟨rfl, c, .refl⟩).mono fun _ _ h => h.2
  refine tri_codeBind.2 (tri_op.2 ⟨⟨trivial, fun h m => ?_, k.1 (sent e).1⟩, fun _ => tri_check.2 ⟨lawful_of_check ?_, fun c' =>
    ⟨trivial, e₁, c', Hushed.cons (Hushed.cons k (by trivial)) trivial⟩⟩⟩)
  · simp only [Look.reads, List.mem_cons, List.mem_map] at m
    rcases m with rfl | ⟨j, -, rfl⟩
    exacts [(proper e).mono k.1, k.1 seat]
  · exact Prod.ext (own e).symm (strings_B (sent e))

/-- The sum that a completion notes for the entry j of the block. -/
def noted (a : Rho × Mat) (s : Pair) (v : Vals slots Γ) (t : Shadow (.pairs slots) Γ) (pid : Hash) (S : Seats slots Γ) (b K : ℕ) (cm : Fin 4 → Hash)
    (sum : Fin 64 → Γ.ρ.Wrap) (j : Fin 64) : Vec 6 Fq :=
  (model slots Γ).sum a.2 () () (sum j - (Form.pairs slots).add fun l => strings pid S t b K cm l j) (update 0 0 ((Look.value pid S (b + j)).view a.2 s v))
/-- The state of the second loop after n passes. -/
structure Summing (a : Rho × Mat) (s : Pair) (g : Table slots Γ) (v : Vals slots Γ) (ℓ : Trace slots Γ) (t t₀ : Shadow (.pairs slots) Γ) (pid : Hash)
    (S : Seats slots Γ) (b K : ℕ) (cm : Fin 4 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) (n : ℕ) (t' : Shadow (.pairs slots) Γ) (ℓ' : Trace slots Γ) : Prop where
  (clean : Clean ℓ' g v) (sub : ℓ ⊆ ℓ') (table : t'.table = t.table) (sent : t'.sent = t.sent) (opens : t'.opens = t.opens) (ready : t'.ready = t.ready)
  (tosses : t'.tosses = t.tosses + min n K) (kinds : ∀ x ∈ ℓ', x ∈ ℓ ∨ Silent x ∨ ∃ j < n, j < K ∧ ∃ w, x = .mark (.summed pid (b + j) w))
  (summed : ∀ j : Fin 64, j.val < n → j.val < K → Has ℓ' (.summed pid (b + j) (noted a s v t₀ pid S b K cm sum j)))
theorem loop_sums (c : Clean ℓ g v) (seat : Has ℓ (.seat pid S)) (fails : ∀ j < K, (Look.fails pid S (b + j)).view a.2 s v = false)
    (new : ∀ j < K, ∀ w, ¬ Has ℓ (.summed pid (b + j) w)) :
    Tri (answers a.2 s g v) (Lawful · g) (Clean · g v) (each (M := Code slots Γ) 64 (fun j => if j.val < K then do
      check ((← op (.look (.fails pid S (b + j)))) = false)
      modify fun s => { s with tosses := s.tosses + 1, number := update s.number (pid, b + j) (some s.tosses) }
      let y ← op (.look (.value pid S (b + j)))
      mark (.summed pid (b + j) ((model slots Γ).sum a.2 () () (sum j - (Form.pairs slots).add fun l => strings pid S t₀ b K cm l j) (update 0 0 y)))
    else pure ()) t) ℓ fun r ℓ' => Summing a s g v ℓ t t₀ pid S b K cm sum 64 r.2 ℓ' := by
  refine (tri_each (Summing a s g v ℓ t t₀ pid S b K cm sum) (fun _ _ => True) (fun j t' ℓ' h => ?_)
    ⟨c, List.Subset.refl _, rfl, rfl, rfl, rfl, by simp, fun _ => .inl, fun _ n => (Nat.not_lt_zero _ n).elim⟩).mono fun _ _ h => h.2
  have look {ℓ₁ : Trace slots Γ} (i : ℓ ⊆ ℓ₁) {n} : ∀ h ∈ [Hd.str pid S (.nonce pid n)], Proper ℓ₁ g h := fun h m => by
    rw [List.mem_singleton.1 m]; exact i seat
  refine tri_ite.2 ⟨fun lt => ?_, fun ge => ⟨trivial, h.clean, h.sub, h.table, h.sent, h.opens, h.ready, by rw [h.tosses]; omega,
    fun x m => (h.kinds x m).imp_right (·.imp_right fun ⟨i, i₁, i₂⟩ => ⟨i, by omega, i₂⟩), fun i i₁ i₂ => h.summed i (by omega) i₂⟩⟩
  refine tri_codeBind.2 (tri_op.2 ⟨⟨trivial, look h.sub, trivial⟩, fun _ => tri_codeBind.2 (tri_check.2 ⟨lawful_of_check (fails j lt), fun _ =>
    tri_codeBind.2 (tri_modify.2 (tri_codeBind.2 (tri_op.2 ⟨⟨trivial, look (List.subset_cons_of_subset _ (List.subset_cons_of_subset _ h.sub)), trivial⟩,
      fun _ => tri_mark.2 ⟨⟨fun w m => ?_, trivial⟩, fun c' => ⟨trivial, c', ?_, h.table, h.sent, h.opens, h.ready, ?_, fun x m => ?_, fun i i₁ i₂ => ?_⟩⟩⟩)))⟩)⟩)
  · simp only [List.mem_cons, reduceCtorEq, false_or] at m
    rcases h.kinds _ m with m | m | ⟨i, i₁, -, w', e⟩
    · exact new j lt w m
    · exact m
    · injection e with e; injection e with _ e; omega
  · exact fun x m => .tail _ (.tail _ (.tail _ (.tail _ (h.sub m))))
  · show t'.tosses + 1 = _
    rw [h.tosses]; omega
  · simp only [List.mem_cons] at m
    rcases m with rfl | rfl | rfl | rfl | m
    exacts [.inr (.inr ⟨j, by omega, lt, _, rfl⟩), .inr (.inl trivial), .inr (.inl trivial), .inr (.inl trivial),
      (h.kinds x m).imp_right (·.imp_right fun ⟨i, i₁, i₂⟩ => ⟨i, by omega, i₂⟩)]
  · by_cases e : i = j
    · subst e; exact .head _
    · exact .tail _ (.tail _ (.tail _ (.tail _ (h.summed i (by have := Fin.val_ne_of_ne e; omega) i₂))))

theorem loop_notes (c : Clean ℓ g v) (table : ∀ i sd, Heard ℓ (.commit pid b K i sd) → t₀.table (.inl (.commit pid b K i sd)) = some (g (onH (.commit pid b K i sd)))) :
    Tri (answers a.2 s g v) (Lawful · g) (Clean · g v) (each (M := Code slots Γ) 2 (fun e => do
      op (.note (cm (inA Γ e)))
      if ¬ InB (S (inA Γ e)) ∧ ∀ sd x, t₀.table (.inl (.commit pid b K (S (inA Γ e)) sd)) ≠ some (cm (inA Γ e), x) then
        mark (.void pid b K (S (inA Γ e)) (cm (inA Γ e)))) t) ℓ
      fun r ℓ' => r.2 = t ∧ Clean ℓ' g v ∧ Hushed ℓ ℓ' ∧ ∀ e : Fin 2, ¬ InB (S (inA Γ e)) →
        (∀ sd x, t₀.table (.inl (.commit pid b K (S (inA Γ e)) sd)) ≠ some (cm (inA Γ e), x)) → Has ℓ' (.void pid b K (S (inA Γ e)) (cm (inA Γ e))) := by
  refine (tri_each (fun n t' ℓ' => t' = t ∧ Clean ℓ' g v ∧ Hushed ℓ ℓ' ∧ ∀ e : Fin 2, e.val < n → ¬ InB (S (inA Γ e)) →
    (∀ sd x, t₀.table (.inl (.commit pid b K (S (inA Γ e)) sd)) ≠ some (cm (inA Γ e), x)) → Has ℓ' (.void pid b K (S (inA Γ e)) (cm (inA Γ e))))
    (fun _ _ => True) (fun e t' ℓ' ⟨e₁, _, k, o⟩ => ?_) ⟨rfl, c, .refl, fun _ n => (Nat.not_lt_zero _ n).elim⟩).mono
    fun _ _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun e => h.2.2.2.2 e e.isLt⟩
  refine tri_codeBind.2 (tri_op.2 ⟨⟨trivial, trivial⟩, fun c₁ => tri_ite.2 ⟨fun y => tri_mark.2 ⟨⟨trivial, .head _, y.1, fun sd m e' => ?_⟩,
    fun c₂ => ⟨trivial, e₁, c₂, Hushed.cons (Hushed.cons k (by trivial)) trivial, fun i i₁ i₂ i₃ => ?_⟩⟩, fun n => ⟨trivial, e₁, c₁, k.cons trivial, fun i i₁ i₂ i₃ => ?_⟩⟩⟩)
  · exact y.2 sd _ ((table _ sd ((k.cons (x := .note _) trivial).old m id)).trans (congrArg some (Prod.ext e' rfl)))
  · by_cases u : i = e
    · subst u; exact .head _
    · exact .tail _ (.tail _ (o i (by have := Fin.val_ne_of_ne u; omega) i₂ i₃))
  · by_cases u : i = e
    · subst u; exact (n ⟨i₂, i₃⟩).elim
    · exact .tail _ (o i (by have := Fin.val_ne_of_ne u; omega) i₂ i₃)
end Ogive.Pairs.Sym
