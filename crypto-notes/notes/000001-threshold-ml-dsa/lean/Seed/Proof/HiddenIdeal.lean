import Seed.Proof.HiddenState
/-! # The ideal game, and the swap that ties the game to it

The ideal game draws a second key and a second pad for each address. Honest values read these. H(key; ·) answers with
the second key once the address's secret is known, and H(pad; ·) with the second pad once the secret is known or a vote
has shown the key. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Hide
open Classical Finset Common
variable {F S U V P K Y : Type} [Field F] {p : Setup F S U V P}

/-- The draws with a second key and a second pad for each address. -/
structure More (p : Setup F S U V P) (K Y : Type) where
  ω : p.Draws K Y
  key : S → V → F → F → K
  pad : S → (v : V) → F → F → p.Pair v

/-- H with each second key at the address's secret and each second pad at the second key. -/
def patch (z : More p K Y) : p.Draws K Y := { z.ω with
  key := fun s v j h κ => if κ = z.ω.secret (p.name s j h) then z.key s v j h else z.ω.key s v j h κ
  pad := fun s v j h k => if k = z.key s v j h then z.pad s v j h else z.ω.pad s v j h k }

theorem trueKey_patch (z : More p K Y) (s : S) (v : V) (j h : F) : trueKey (patch z) s v j h = z.key s v j h :=
  if_pos rfl
theorem truePad_patch (z : More p K Y) (s : S) (v : V) (j h : F) : truePad (patch z) s v j h = z.pad s v j h := by
  rw [truePad, trueKey_patch]; exact if_pos rfl

/-- The second key of the address may be read: its secret is known, or its party has voted on the view. -/
def Open (σ : p.State K) (s : S) (v : V) (j h : F) : Prop := Known σ (p.name s j h) ∨ (s, v, j) ∈ σ.votes

theorem Grows.open {σ σ' : p.State K} (g : Grows σ σ') {s : S} {v : V} {j h : F} (ho : Open σ s v j h) :
    Open σ' s v j h := ho.imp g.known (g.votes ·)

/-- H(key; ·) in the ideal game. -/
def keyAt (z : More p K Y) (σ : p.State K) (s : S) (v : V) (j h : F) (κ : K) : K :=
  if Known σ (p.name s j h) then (patch z).key s v j h κ else z.ω.key s v j h κ
/-- The key that a vote shows in the ideal game. -/
def shown (z : More p K Y) (σ : p.State K) (s : S) (X : p.Fix K) (v : V) (j h : F) : K :=
  match (if h ≠ 0 ∧ h ∈ X.forged then X.capsule j h else none) with
  | some κ => keyAt z σ s v j h κ
  | none => z.key s v j h

def answer (real : Bool) (z : More p K Y) (σ : p.State K) : (x : p.Call K) → x.Reply Y
  | .hashKey s v j h κ => keyAt z σ s v j h κ
  | .hashPad s v j h k => if Open σ s v j h then (patch z).pad s v j h k else z.ω.pad s v j h k
  | .vote s v j => fun h => (σ.deal s).bind fun D => (σ.fix s).bind fun X =>
      if (s, v, j) ∈ σ.votes ∧ h ∈ places D X j then some (shown z σ s X v j h) else none
  | x => reply σ real (patch z) x

/-- The answers of the game. -/
def rep (real : Bool) : Tree.Rep (p.Draws K Y) (p.Call K) (Call.Reply Y) :=
  fun ω xs x => reply (after (x :: xs)) real ω x
/-- The answers of the ideal game. -/
def ideal (real : Bool) : Tree.Rep (More p K Y) (p.Call K) (Call.Reply Y) :=
  fun z xs x => answer real z (after (x :: xs)) x

/-- The call holds a secret that is not yet known, or a second key that is not yet open, or it is a record of
files that names such a secret as a capsule's key. -/
def Early (z : More p K Y) (xs : List (p.Call K)) : p.Call K → Prop
  | .hashKey s v j h κ => ¬ Known (after (.hashKey s v j h κ :: xs)) (p.name s j h) ∧ κ = z.ω.secret (p.name s j h)
  | .hashPad s v j h k => ¬ Open (after (.hashPad s v j h k :: xs)) s v j h ∧ k = z.key s v j h
  | .fix s X => (after xs).fix s = none ∧ (after (.fix s X :: xs)).fix s = some X ∧
      ∃ y ∈ p.committee s ×ˢ p.committee s, ¬ Known (after (.fix s X :: xs)) (p.name s y.1 y.2) ∧
        X.capsule y.1 y.2 = some (z.ω.secret (p.name s y.1 y.2))
  | _ => False
def NoEarly (z : More p K Y) (xs : List (p.Call K)) : Prop := ∀ x ys, x :: ys <:+ xs → ¬ Early z ys x

/-- The draws with each second key and pad in its place in H, and the entries that they replace as second ones. -/
def swap (z : More p K Y) : More p K Y where
  ω := patch z
  key s v j h := z.ω.key s v j h (z.ω.secret (p.name s j h))
  pad s v j h := z.ω.pad s v j h (z.key s v j h)

theorem swap_injective : Function.Injective (swap (p := p) (K := K) (Y := Y)) := by
  rintro ⟨⟨a, a1, a2, b, c, d, e, f⟩, k, y⟩ ⟨⟨a', a1', a2', b', c', d', e', f'⟩, k', y'⟩ h
  simp only [swap, patch, More.mk.injEq, Draws.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, hb, hc, rfl, rfl, rfl⟩, hk, hy⟩ := h
  obtain rfl : k = k' := by
    funext s v j x
    simpa using congrFun (congrFun (congrFun (congrFun (congrFun hb s) v) j) x) (a (p.name s j x))
  obtain rfl : b = b' := by
    funext s v j x κ
    have h1 := congrFun (congrFun (congrFun (congrFun hk s) v) j) x
    have h2 := congrFun (congrFun (congrFun (congrFun (congrFun hb s) v) j) x) κ
    by_cases hκ : κ = a (p.name s j x)
    · subst hκ; exact h1
    · simpa [hκ] using h2
  obtain rfl : y = y' := by
    funext s v j x
    simpa using congrFun (congrFun (congrFun (congrFun (congrFun hc s) v) j) x) (k s v j x)
  obtain rfl : c = c' := by
    funext s v j x κ
    have h1 := congrFun (congrFun (congrFun (congrFun hy s) v) j) x
    have h2 := congrFun (congrFun (congrFun (congrFun (congrFun hc s) v) j) x) κ
    by_cases hκ : κ = k s v j x
    · subst hκ; exact h1
    · simpa [hκ] using h2
  rfl

theorem rep_swap (real : Bool) (z : More p K Y) {xs : List (p.Call K)} (hz : NoEarly z xs) {x : p.Call K}
    {ys : List (p.Call K)} (hs : x :: ys <:+ xs) : rep real (swap z).ω ys x = ideal real z ys x := by
  cases x with
  | hashKey s v j h κ =>
    show (patch z).key s v j h κ = if _ then (patch z).key s v j h κ else z.ω.key s v j h κ
    split_ifs with hk
    · rfl
    · exact if_neg fun e => hz _ _ hs ⟨hk, e⟩
  | hashPad s v j h k =>
    show (patch z).pad s v j h k = if _ then (patch z).pad s v j h k else z.ω.pad s v j h k
    split_ifs with hk
    · rfl
    · exact if_neg fun e => hz _ _ hs ⟨hk, e⟩
  | vote s v j =>
    funext h
    simp only [rep, ideal, reply, answer]
    refine Option.bind_congr fun D _ => Option.bind_congr fun X hX => ?_
    split_ifs with hv
    · congr 1
      unfold derived shown
      cases hc : (if h ≠ 0 ∧ h ∈ X.forged then X.capsule j h else none) with
      | none => exact trueKey_patch z s v j h
      | some κ =>
        show (patch z).key s v j h κ = if _ then (patch z).key s v j h κ else z.ω.key s v j h κ
        split_ifs at hc with hf
        split_ifs with hk
        · rfl
        · refine if_neg fun e => ?_
          obtain ⟨zs, h1, h2, h3⟩ := fix_origin hX
          have hh : h ∈ X.listed := by
            have := hv.2
            unfold places at this
            split_ifs at this
            · exact absurd (mem_singleton.1 this) hf.1
            · exact this
          exact hz _ _ (h1.trans hs) ⟨h2, h3, (j, h), mem_product.2 ⟨(inv _).votes s v j hv.1, (inv _).fix s X hX hh⟩,
            fun a => hk ((grows h1).known a), e ▸ hc⟩
    · rfl
  | _ => rfl

/-! ## What the answers read -/
section Read
variable {ω ω' : p.Draws K Y}
/-- The draws agree on all honest pads, parts and coefficients. -/
structure SameRows (ω ω' : p.Draws K Y) : Prop where
  pad : ∀ s v j h, truePad ω' s v j h = truePad ω s v j h
  part : ω'.part = ω.part
  coef : ω'.coef = ω.coef

variable (h : SameRows ω ω') (s : S) (D : p.Deal)
include h
theorem SameRows.honest : honest ω' s = honest ω s := by
  funext i x; simp only [Setup.honest, h.pad, h.part, h.coef]
theorem SameRows.dealt : dealt ω' s D = dealt ω s D := by
  funext i x; simp only [Setup.dealt, h.honest]
theorem SameRows.coin : coin ω' s D = coin ω s D := by
  funext x; simp only [Setup.coin, h.dealt]
theorem SameRows.check (v : V) : check ω' s D v = check ω s D v := by
  funext y; simp only [Setup.check, h.coin]
theorem SameRows.column (v : V) : column ω' s D v = column ω s D v := by
  funext j x; simp only [Setup.column, h.dealt]
theorem SameRows.point (v : V) : point ω' s D v = point ω s D v := by
  funext j; simp only [Setup.point, h.column]
theorem SameRows.trueFile (v : V) : trueFile ω' s D v = trueFile ω s D v := by
  funext j x; simp only [Setup.trueFile, h.column, h.pad]
end Read

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
/-- The draws of the ideal game are the draws of the game with the second keys and pads beside them. -/
def More.split (p : Setup F S U V P) (K Y : Type) :
    More p K Y ≃ p.Draws K Y × (S → V → F → F → K) × (S → (v : V) → F → F → p.Pair v) where
  toFun z := (z.ω, z.key, z.pad)
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
instance : Finite (More p K Y) := by
  have h3 : ∀ v : V, Finite (F → p.Pair v) := fun _ => inferInstance
  have h4 : ∀ v : V, Finite (F → F → p.Pair v) := fun v => @Pi.finite _ _ _ fun _ => h3 v
  have h5 : Finite ((v : V) → F → F → p.Pair v) := @Pi.finite _ _ _ h4
  have : Finite (S → (v : V) → F → F → p.Pair v) := @Pi.finite _ _ _ fun _ => h5
  have : Finite (S → V → F → F → K) := Pi.finite
  exact .of_equiv _ (More.split p K Y).symm
instance : Fintype (More p K Y) := .ofFinite _
instance : Nonempty (More p K Y) := ⟨⟨choice inferInstance, fun _ _ _ _ => choice ‹_›, fun _ _ _ _ => 0⟩⟩
end Seed.Setup.Hide
