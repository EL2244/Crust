import Common.Tools.Mean
import Common.Tools.Prog
import Rime.Proof.OpenSessions.Plan
noncomputable section
namespace Rime.Sess.Renew
open Classical Function Shared.Games Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {Z ι β : Type} {V : Z → Type}

abbrev Rest (ℓ : Line) := Index ℓ → (Key × Dig) × B 8
def fill (o : Off ℓ) (z : Rest ℓ) : Off ℓ := { o with cell := fun j => (((o.cell j).1.1, (z j).1), (o.cell j).2.1, (z j).2) }
def offerLaw : Option (Off ℓ) → PMF (Option (Off ℓ))
  | none => .pure none
  | some o => (unif (Rest ℓ)).map fun z => some (fill o z)
abbrev dvLaw : PMF Pair := sampLaw (2 ^ 32 - 16, 1) (2 ^ 28, 1)
abbrev Late (ℓ : Line) := (Index ℓ → B 8) × (Fin 160 → B 8) × Pair
def lateLaw (ℓ : Line) : PMF (Late ℓ) := (unif _).bind fun u => (unif _).bind fun c => dvLaw.map fun d => (u, c, d)
def late (k : Tok ℓ W) (z : Late ℓ) : Tok ℓ W :=
  { k with o := fill k.o fun j => ((k.o.cell j).1.2, z.1 j), coins := z.2.1, dv := z.2.2 }
def paired (A : Mat) (P : Place) (k : Tok ℓ W) (pair : Index ℓ → Key × Dig) : Tok ℓ W := { k with
  o := fill k.o fun j => (xorPair (pair j) (k.mask j), (k.o.cell j).2.2), pair := pair
  x := fun j => (nonceOf (W := W) P (pair j)).getD 0, hv := fun j => encodeHigh (image A ((nonceOf (W := W) P (pair j)).getD 0)) }
abbrev pairsLaw (W : World ℓ.n) (P : Place) : PMF (Index ℓ → Key × Dig) := each _ fun _ => pairLaw W P
variable (C' : PieceSet (setting ℓ W)) (A : Mat) (i : Parties ℓ)
def tokLaw : Option (Tok ℓ W × Option (Cont ℓ)) → PMF (Option (Tok ℓ W × Option (Cont ℓ)))
  | none => .pure none
  | some (k, none) => if Hidden C' i k.S then (pairsLaw W (placeOf ℓ i k.S.1)).bind fun p =>
      (lateLaw ℓ).map fun z => some (late (paired A (placeOf ℓ i k.S.1) k p) z, none) else .pure (some (k, none))
  | some (k, some c) => if Hidden C' i k.S then (lateLaw ℓ).map fun z => some (late k z, some c) else .pure (some (k, some c))
def linkLaw (b : Bool) (s : Link ℓ W) : PMF (Link ℓ W) :=
  (offerLaw s.offer).bind fun o => (if b then tokLaw C' A i s.other else .pure s.other).map fun t => ⟨o, t⟩
def Like (s s' : Link ℓ W) : Prop := s.offer = s'.offer ∧ (s.other = s'.other ∨ ∃ k c p z, Hidden C' i k.S ∧
  s'.other = some (k, some c) ∧ s.other = some ({ k with pair := p, o := fill k.o z }, some c))
abbrev Gave (x : Req ℓ W) := Option x.Rep × List (Note (setting ℓ W)) × Bool × Kept ℓ W
def after (g : (z : Z) → V z) (m : Sim ℓ W V) (grp : Group (setting ℓ W)) (a : Share (setting ℓ W)) (room : Room) (x : Req ℓ W)
    (K : Kept ℓ W) (Φ : Gave x → Link ℓ W → ℝ≥0∞) (s : Link ℓ W) : ℝ≥0∞ :=
  mean (fixed g (step m C' grp a room x s K)) fun r => Φ (r.1.1.1, r.1.1.2.2, r.1.2, r.2) r.1.1.2.1
def Keeps (x : Req ℓ W) : Prop := ∀ (Z : Type) (V : Z → Type) (g : (z : Z) → V z) (b : (x : Pt ℓ W) → Prog Z V x.Ans)
  (f : Bytes → Prog Z V Out) grp a room K s s' (Φ Φ' : Gave x → Link ℓ W → ℝ≥0∞), Like C' a.i s s' →
  (∀ y t t', Like C' a.i t t' → mean (linkLaw C' grp.A a.i true t) (Φ y) ≤ mean (linkLaw C' grp.A a.i false t') (Φ' y)) →
  mean (linkLaw C' grp.A a.i true s) (after C' g (written b f) grp a room x K Φ) ≤
    mean (linkLaw C' grp.A a.i false s') (after C' g (renewed b f) grp a room x K Φ')
theorem like_refl (s : Link ℓ W) : Like C' i s s := ⟨rfl, .inl rfl⟩
theorem linkLaw_empty (b : Bool) : linkLaw C' A i b (⟨none, none⟩ : Link ℓ W) = .pure ⟨none, none⟩ := by
  cases b <;> simp [linkLaw, offerLaw, tokLaw, PMF.pure_map]
theorem mean_linkLaw (b : Bool) (s : Link ℓ W) (Φ : Link ℓ W → ℝ≥0∞) : mean (linkLaw C' A i b s) Φ =
    mean (offerLaw s.offer) fun o => mean (if b then tokLaw C' A i s.other else .pure s.other) fun t => Φ ⟨o, t⟩ := by
  simp only [linkLaw, mean_bind, mean_map]

variable [DecidableEq ι]
def spread (ρ : ι → β → PMF β) : List ι → (ι → β) → PMF (ι → β)
  | [], f => .pure f
  | l :: L, f => (ρ l (f l)).bind fun s => (spread ρ L f).map (update · l s)
variable (ρ : ι → β → PMF β)
theorem spread_cons (l : ι) (L : List ι) (f : ι → β) (Φ : (ι → β) → ℝ≥0∞) : mean (spread ρ (l :: L) f) Φ =
    mean (ρ l (f l)) fun s => mean (spread ρ L f) fun f' => Φ (update f' l s) := by simp only [spread, mean_bind, mean_map]
theorem spread_update {l : ι} {L : List ι} (h : l ∉ L) (f : ι → β) (s : β) (Φ : (ι → β) → ℝ≥0∞) :
    mean (spread ρ L (update f l s)) Φ = mean (spread ρ L f) fun f' => Φ (update f' l s) := by
  induction L generalizing Φ with
  | nil => simp only [spread, mean_pure]
  | cons m L ih =>
    have n : m ≠ l := fun e => h (e ▸ List.mem_cons_self)
    simp only [spread_cons, update_of_ne n, ih (fun e => h (List.mem_cons_of_mem _ e)), update_comm n]
theorem spread_pull (l : ι) {L : List ι} (hL : L.Nodup) (f : ι → β) (h : l ∉ L → ρ l (f l) = .pure (f l)) (Φ : (ι → β) → ℝ≥0∞) :
    mean (spread ρ L f) Φ = mean (ρ l (f l)) fun s => mean (spread ρ (L.erase l) f) fun f' => Φ (update f' l s) := by
  by_cases m : l ∈ L
  · clear h
    induction L generalizing Φ with
    | nil => cases m
    | cons n L ih =>
      by_cases e : n = l
      · subst e; rw [List.erase_cons_head, spread_cons]
      · rw [List.erase_cons_tail (by simpa using e), spread_cons]
        simp only [spread_cons, ih (List.nodup_cons.1 hL).2 _ ((List.mem_cons.1 m).resolve_left (Ne.symm e)), update_comm e]
        exact mean_comm ..
  · rw [h m, mean_pure, List.erase_of_not_mem m, ← spread_update ρ m, update_eq_self]
theorem rest_of (l : ι) {L : List ι} (hL : L.Nodup) : ∃ L' : List ι, l ∉ L' ∧ L'.Nodup ∧ (∀ m ∉ L', m ≠ l → m ∉ L) ∧
    ∀ (ρ : ι → β → PMF β) (f : ι → β), (l ∉ L → ρ l (f l) = .pure (f l)) → ∀ Φ, mean (spread ρ L f) Φ =
      mean (ρ l (f l)) fun s => mean (spread ρ L' f) fun f' => Φ (update f' l s) :=
  ⟨L.erase l, hL.not_mem_erase, hL.erase l, fun _ hm n e => hm ((List.mem_erase_of_ne n).2 e), fun ρ f h => spread_pull ρ l hL f h⟩
end Rime.Sess.Renew
