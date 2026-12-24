import Refine.Nilas.Proof.Seeded.BoxEnd
import Refine.Nilas.Proof.Game.Laws
/-! # Which cells stand for which, between the second late world and the ideal box -/
noncomputable section
namespace Refine.Nilas.Seeded.End
open Common Common.Hop Rust Classical Function Refine.Nilas.Code
variable (weak : Bool) (K : ℕ)

/-! ## Lists of names -/
def lookup (l : List (ℕ × Dig)) (k : ℕ) : Option Dig := (l.find? (·.1 = k)).map (·.2)
def flat {K : ℕ} (l : List (Fin K × Dig)) : List (ℕ × Dig) := l.map fun e => (e.1.val, e.2)
theorem lookup_none {l : List (ℕ × Dig)} {k : ℕ} : lookup l k = none ↔ k ∉ l.map (·.1) := by
  simp only [lookup, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, List.mem_map, not_exists, not_and]
theorem lookup_new {l : List (ℕ × Dig)} {k : ℕ} (h : lookup l k = none) (n : Dig) (j : ℕ) :
    lookup (l ++ [(k, n)]) j = if j = k then some n else lookup l j := by
  unfold lookup at h ⊢
  rw [List.find?_append]
  split_ifs with e
  · subst e; rw [Option.map_eq_none_iff.1 h]; simp
  · simp [Ne.symm e]
theorem mem_flat {K : ℕ} (l : List (Fin K × Dig)) (h : Fin K) : h.val ∈ (flat l).map (·.1) ↔ h ∈ l.map (·.1) := by
  simp [flat, Fin.val_inj]
theorem flat_old {K : ℕ} {l : List (Fin K × Dig)} {h : Fin K} {v : Dig} (e : lookup (flat l) h.val = some v) (n : Dig) :
    flat (mark l h n) = flat l := by
  rw [mark, if_pos ((mem_flat l h).1 (not_not.1 fun c => by rw [lookup_none.2 c] at e; cases e))]
theorem flat_new {K : ℕ} {l : List (Fin K × Dig)} {h : Fin K} (e : lookup (flat l) h.val = none) (n : Dig) :
    flat (mark l h n) = flat l ++ [(h.val, n)] := by
  rw [mark, if_neg fun c => lookup_none.1 e ((mem_flat l h).2 c)]; exact List.map_append
theorem nameOf_eq {a l : List (ℕ × Dig)} (h : ∀ e ∈ a, lookup l e.1 = some e.2) {k : ℕ} (hk : k ∈ a.map (·.1)) :
    nameOf a k = nameOf l k := by
  rcases e : a.find? (·.1 = k) with _ | x
  · exact absurd hk (lookup_none.1 (by rw [lookup, e]; rfl))
  · have := h x (List.mem_of_find?_eq_some e)
    rw [show x.1 = k by simpa using List.find?_some e] at this
    rw [nameOf, e, nameOf, show (l.find? (·.1 = k)).map (·.2) = _ from this]; rfl
theorem find_flat {K o : ℕ} {z : Bytes} (l : List (Fin K × Dig)) :
    ((flat l).find? fun e => o + 64 ≤ z.length ∧ e.2 = fix 64 (z.drop o)) =
      if Long o z then (holder l (split o z).1).map fun e => (e.1.val, e.2) else none := by
  unfold Long
  split_ifs with h
  · rw [flat, List.find?_map, holder]; congr 2; funext e; simp only [comp, h, split, true_and]; congr
  · simp [h]
section
variable {Z₁ Z₂ α β : Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type} {ν₁ : (z : Z₁) → PMF (V₁ z)} {ν₂ : (z : Z₂) → PMF (V₂ z)}
  {T : Tab V₁} {U : Tab V₂} {R : α × Tab V₁ → β × Tab V₂ → Prop}
/-- A name that a cell holds on the left is drawn at its first use on the right. -/
theorem cp_named {c : Z₁} (e : V₁ c = Dig) (hν : (ν₁ c).map (cast e) = unif Dig) {l : List (ℕ × Dig)} {k : ℕ}
    (hT : (T c).map (cast e) = lookup l k) {k₁ : V₁ c → Prog Z₁ V₁ α} {k₂ : Dig × List (ℕ × Dig) → Prog Z₂ V₂ β}
    (old : ∀ v, lookup l k = some (cast e v) → Cp R (lazyT ν₁ (k₁ v) T) (lazyT ν₂ (k₂ (cast e v, l)) U))
    (new : ∀ v, lookup l k = none → Cp R (lazyT ν₁ (k₁ v) (update T c (some v)))
      (lazyT ν₂ (k₂ (cast e v, l ++ [(k, cast e v)])) U)) :
    Cp R (lazyT ν₁ (.ask c k₁) T) (lazyT ν₂ (named k l >>= k₂) U) := by
  unfold named
  cases h : T c with
  | some v =>
    rw [h] at hT
    obtain ⟨x, hx, ex⟩ := Option.map_eq_some_iff.1 hT.symm
    rw [lazyT_ask_some _ h, hx]
    show Cp R _ (lazyT ν₂ (k₂ (x.2, l)) U)
    rw [ex]; exact old v hT.symm
  | none =>
    rw [h] at hT
    rw [lazyT_ask_none _ h, Option.map_eq_none_iff.1 hT.symm, ← hν]
    show Cp R _ (PMF.bind (PMF.map _ _) _)
    rw [PMF.bind_map]
    exact cp_same _ fun v => new v hT.symm
end

/-! ## The hedge in a draw -/
theorem patch_patch (D : Fresh) (n : Dig) : patch (patch D n) = patch D := by
  funext m j; unfold patch; split <;> rfl
theorem patch_law : ((unif Fresh).bind fun b => (unif Dig).map (patch b)) = unif Fresh := by
  let f : Fresh × Dig → Fresh × Dig := fun x => (patch x.1 x.2, hedgeOf x.1)
  have inv : Involutive f := fun x => Prod.ext (funext fun j => by
      show patch (patch x.1 x.2) (hedgeOf x.1) j = x.1 j
      rw [patch_patch, patch]; split
      · exact congrArg x.1 (Fin.ext (by show 48 + (j.val - 48) = j.val; omega))
      · rfl) (funext fun j => by
      show patch x.1 x.2 _ = x.2 j
      rw [patch, dif_pos (by have := j.isLt; dsimp only; omega)]
      exact congrArg x.2 (Fin.ext (by show 48 + j.val - 48 = j.val; omega)))
  have e := congrArg (PMF.map Prod.fst) (unif_map_equiv inv.toPerm)
  rw [PMF.map_comp, unif_prod, PMF.map_bind, PMF.map_bind] at e
  simp only [PMF.map_comp] at e
  exact e.trans ((congrArg (PMF.bind _) (funext fun b => PMF.map_const _ b)).trans (PMF.bind_pure _))

/-! ## The tables -/
local instance (priority := high) : DecidableEq (ZL K) := fun a b => propDecidable (a = b)
local instance (priority := high) : DecidableEq Own := fun a b => propDecidable (a = b)
/-- The left's cell for a call of a stream that meets no shown name. -/
def cellOf : Spot → ZL K
  | (false, z) => let c := split (place weak false) z
    if Long (place weak false) z then .inl (.base1 c.1 c.2) else .inl (.spot (false, z))
  | (true, z) => let c := split 64 z; if Long 64 z then .inr (.base c.1 (some c.2)) else .inl (.spot (true, z))
def view (T : Tab (VL K)) : Spot → Option Fresh
  | (false, z) => let c := split (place weak false) z
    if Long (place weak false) z then T (.inl (.base1 c.1 c.2)) else T (.inl (.spot (false, z)))
  | (true, z) => let c := split 64 z; if Long 64 z then T (.inr (.base c.1 (some c.2))) else T (.inl (.spot (true, z)))
variable {weak K}
theorem cellOf_inj {z z' : Spot} (e : cellOf weak K z = cellOf weak K z') : z = z' := by
  rcases z with ⟨_ | _, z⟩ <;> rcases z' with ⟨_ | _, z'⟩ <;> simp only [cellOf] at e <;> split_ifs at e with h h' <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Cell2.base1.injEq, Cell2.spot.injEq, Keyed.Cell.base.injEq, Option.some.injEq,
      Prod.mk.injEq, reduceCtorEq, true_and, false_and] at e
  · rw [← put_split h, ← put_split h', e.1, e.2]
  · rw [e]
  · rw [← put_split h, ← put_split h', e.1, e.2]
  · rw [e]
theorem view_ne {T : Tab (VL K)} {z : Spot} {c : ZL K} (h : cellOf weak K z ≠ c) (w) :
    view weak K (update T c w) z = view weak K T z := by
  rcases z with ⟨_ | _, z⟩ <;> simp only [cellOf, view] at h ⊢ <;> split_ifs at h ⊢ <;> exact update_of_ne h _ _
theorem cellOf_cases (z : Spot) : (∃ n r, cellOf weak K z = .inl (.base1 n r)) ∨ (∃ y, cellOf weak K z = .inl (.spot y)) ∨
    ∃ n x, cellOf weak K z = .inr (.base n x) := by
  rcases z with ⟨_ | _, z⟩ <;> simp only [cellOf] <;> split_ifs
  exacts [.inl ⟨_, _, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inr (.inr ⟨_, _, rfl⟩), .inr (.inl ⟨_, rfl⟩)]
theorem view_off {T : Tab (VL K)} {c : ZL K} (h1 : ∀ n r, .inl (.base1 n r) ≠ c) (h2 : ∀ y, .inl (.spot y) ≠ c)
    (h3 : ∀ n x, .inr (.base n x) ≠ c) (w) (z : Spot) : view weak K (update T c w) z = view weak K T z :=
  view_ne (by rcases cellOf_cases (weak := weak) (K := K) z with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> rw [e]
              exacts [h1 _ _, h2 _, h3 _ _]) w

abbrev TR := Tab fun _ : Own => Fresh
def noted (no : List (ℕ × Bytes × Fresh)) (ℓ : ℕ) (x : Bytes) : Option Fresh := (no.find? fun e => e.1 = ℓ ∧ e.2.1 = x).map (·.2.2)
variable (weak) in
structure Tb (T : Tab (VL K)) (U : TR) (sh no : List (ℕ × Bytes × Fresh)) (n1 n2 : List (ℕ × Dig)) : Prop where
  spot : ∀ z, view weak K T z = U (.inl z)
  own1 : ∀ h r, T (.inl (.own1 h r)) = U (.inr (false, h, r))
  name1 : ∀ h, T (.inl (.name1 h)) = lookup n1 h
  body : ∀ h r, (∀ e ∈ sh, (e.1, e.2.1) ≠ (h, r)) → T (.inl (.body h r)) = none
  own2 : ∀ (ℓ : Fin K) x, T (.inr (.own ℓ (some x))) = (noted no ℓ.val x).or (U (.inr (true, ℓ.val, x)))
  name2 : ∀ ℓ : Fin K, T (.inr (.name ℓ)) = lookup n2 ℓ.val
  fresh : ∀ ℓ x, lookup n2 ℓ = none → U (.inr (true, ℓ, x)) = none
variable {T : Tab (VL K)} {U : TR} {sh no : List (ℕ × Bytes × Fresh)} {n1 n2 : List (ℕ × Dig)} (t : Tb weak T U sh no n1 n2)
include t
theorem Tb.atSpot {z : Spot} {c : ZL K} (hc : cellOf weak K z = c) {w v} (hv : view weak K (update T c w) z = some v) :
    Tb weak (update T c w) (update U (.inl z) (some v)) sh no n1 n2 := by
  have off : ∀ c', (∀ n r, c' ≠ .inl (.base1 n r)) → (∀ y, c' ≠ .inl (.spot y)) → (∀ n x, c' ≠ .inr (.base n x)) →
      update T c w c' = T c' := fun c' h1 h2 h3 => update_of_ne (by
    rcases cellOf_cases (weak := weak) (K := K) z with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩ <;> rw [← hc, e]
    exacts [h1 _ _, h2 _, h3 _ _]) _ _
  refine ⟨fun y => ?_, fun h r => ?_, fun h => ?_, fun h r n => ?_, fun ℓ x => ?_, fun ℓ => ?_, fun ℓ x n => ?_⟩
  · by_cases e : y = z
    · rw [e, hv, update_self]
    · rw [view_ne fun k => e (cellOf_inj (k.trans hc.symm)), update_of_ne (by simpa using e)]; exact t.spot y
  · rw [off _ (by simp) (by simp) (by simp), update_of_ne (by simp)]; exact t.own1 h r
  · rw [off _ (by simp) (by simp) (by simp)]; exact t.name1 h
  · rw [off _ (by simp) (by simp) (by simp)]; exact t.body h r n
  · rw [off _ (by simp) (by simp) (by simp), update_of_ne (by simp)]; exact t.own2 ℓ x
  · rw [off _ (by simp) (by simp) (by simp)]; exact t.name2 ℓ
  · rw [update_of_ne (by simp)]; exact t.fresh ℓ x n
theorem Tb.atOwn1 (h : ℕ) (r : Bytes) (v : Fresh) :
    Tb weak (update T (.inl (.own1 h r)) (some v)) (update U (.inr (false, h, r)) (some v)) sh no n1 n2 := by
  refine ⟨fun y => ?_, fun h' r' => ?_, fun h => ?_, fun h r n => ?_, fun ℓ x => ?_, fun ℓ => ?_, fun ℓ x n => ?_⟩
  · rw [view_off (by simp) (by simp) (by simp), update_of_ne (by simp)]; exact t.spot y
  · by_cases e : h' = h ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := e; rw [update_self, update_self]
    · rw [update_of_ne (by simpa using e), update_of_ne (by simpa using e)]; exact t.own1 h' r'
  · rw [update_of_ne (by simp)]; exact t.name1 h
  · rw [update_of_ne (by simp)]; exact t.body h r n
  · rw [update_of_ne (by simp), update_of_ne (by simp)]; exact t.own2 ℓ x
  · rw [update_of_ne (by simp)]; exact t.name2 ℓ
  · rw [update_of_ne (by simp)]; exact t.fresh ℓ x n
theorem Tb.atOwn2 {ℓ : Fin K} {x : Bytes} (hn : noted no ℓ.val x = none) (hs : lookup n2 ℓ.val ≠ none) (v : Fresh) :
    Tb weak (update T (.inr (.own ℓ (some x))) (some v)) (update U (.inr (true, ℓ.val, x)) (some v)) sh no n1 n2 := by
  refine ⟨fun y => ?_, fun h r => ?_, fun h => ?_, fun h r n => ?_, fun ℓ' x' => ?_, fun ℓ => ?_, fun ℓ' x' n => ?_⟩
  · rw [view_off (by simp) (by simp) (by simp), update_of_ne (by simp)]; exact t.spot y
  · rw [update_of_ne (by simp), update_of_ne (by simp)]; exact t.own1 h r
  · rw [update_of_ne (by simp)]; exact t.name1 h
  · rw [update_of_ne (by simp)]; exact t.body h r n
  · by_cases e : ℓ' = ℓ ∧ x' = x
    · obtain ⟨rfl, rfl⟩ := e; rw [update_self, update_self, hn]; rfl
    · rw [update_of_ne (by simpa using e), update_of_ne (by simpa [Fin.val_inj] using e)]; exact t.own2 ℓ' x'
  · rw [update_of_ne (by simp)]; exact t.name2 ℓ
  · rw [update_of_ne (by rintro ⟨⟩; exact hs n)]; exact t.fresh ℓ' x' n
theorem Tb.atNonce (ℓ : Fin K) (x : Bytes) (v : Fresh) :
    Tb weak (update T (.inr (.own ℓ (some x))) (some v)) U sh ((ℓ.val, x, v) :: no) n1 n2 := by
  refine ⟨fun y => ?_, fun h r => ?_, fun h => ?_, fun h r n => ?_, fun ℓ' x' => ?_, fun ℓ => ?_, t.fresh⟩
  · rw [view_off (by simp) (by simp) (by simp)]; exact t.spot y
  · rw [update_of_ne (by simp)]; exact t.own1 h r
  · rw [update_of_ne (by simp)]; exact t.name1 h
  · rw [update_of_ne (by simp)]; exact t.body h r n
  · by_cases e : ℓ' = ℓ ∧ x' = x
    · obtain ⟨rfl, rfl⟩ := e; rw [update_self]; simp [noted]
    · rw [update_of_ne (by simpa using e), noted, List.find?_cons_of_neg (by
        simpa [Fin.val_inj] using fun a b => e ⟨a.symm, b.symm⟩)]
      exact t.own2 ℓ' x'
  · rw [update_of_ne (by simp)]; exact t.name2 ℓ
theorem Tb.atShare (h : ℕ) (r : Bytes) (v D : Fresh) (ℓ : Fin K) (w) :
    Tb weak (update (update T (.inl (.body h r)) (some v)) (.inr (.own ℓ none)) w) U (sh ++ [(h, r, D)]) no n1 n2 := by
  refine ⟨fun y => ?_, fun h r => ?_, fun h => ?_, fun h' r' n => ?_, fun ℓ x => ?_, fun ℓ => ?_, t.fresh⟩
  · rw [view_off (by simp) (by simp) (by simp), view_off (by simp) (by simp) (by simp)]; exact t.spot y
  · rw [update_of_ne (by simp), update_of_ne (by simp)]; exact t.own1 h r
  · rw [update_of_ne (by simp), update_of_ne (by simp)]; exact t.name1 h
  · rw [update_of_ne (by simp), update_of_ne (by rintro ⟨⟩; exact n (h, r, D) (by simp) rfl)]
    exact t.body h' r' fun e he => n e (List.mem_append_left _ he)
  · rw [update_of_ne (by simp), update_of_ne (by simp)]; exact t.own2 ℓ x
  · rw [update_of_ne (by simp), update_of_ne (by simp)]; exact t.name2 ℓ
theorem Tb.atName1 {h : ℕ} (hn : lookup n1 h = none) (v : Dig) :
    Tb weak (update T (.inl (.name1 h)) (some v)) U sh no (n1 ++ [(h, v)]) n2 := by
  refine ⟨fun y => ?_, fun h r => ?_, fun h' => ?_, fun h r n => ?_, fun ℓ x => ?_, fun ℓ => ?_, t.fresh⟩
  · rw [view_off (by simp) (by simp) (by simp)]; exact t.spot y
  · rw [update_of_ne (by simp)]; exact t.own1 h r
  · rw [lookup_new hn]; split_ifs with e
    · subst e; rw [update_self]
    · rw [update_of_ne (by simpa using e)]; exact t.name1 h'
  · rw [update_of_ne (by simp)]; exact t.body h r n
  · rw [update_of_ne (by simp)]; exact t.own2 ℓ x
  · rw [update_of_ne (by simp)]; exact t.name2 ℓ
theorem Tb.atName2 {ℓ : Fin K} (hn : lookup n2 ℓ.val = none) (v : Dig) :
    Tb weak (update T (.inr (.name ℓ)) (some v)) U sh no n1 (n2 ++ [(ℓ.val, v)]) := by
  refine ⟨fun y => ?_, fun h r => ?_, fun h => ?_, fun h r n => ?_, fun ℓ x => ?_, fun ℓ' => ?_, fun ℓ' x n => t.fresh ℓ' x ?_⟩
  · rw [view_off (by simp) (by simp) (by simp)]; exact t.spot y
  · rw [update_of_ne (by simp)]; exact t.own1 h r
  · rw [update_of_ne (by simp)]; exact t.name1 h
  · rw [update_of_ne (by simp)]; exact t.body h r n
  · rw [update_of_ne (by simp)]; exact t.own2 ℓ x
  · rw [lookup_new hn]; split_ifs with e
    · obtain rfl := Fin.ext e; rw [update_self]
    · rw [update_of_ne (by simpa [Fin.val_inj] using e)]; exact t.name2 ℓ'
  · rw [lookup_new hn] at n; split_ifs at n; exact n
end Refine.Nilas.Seeded.End
