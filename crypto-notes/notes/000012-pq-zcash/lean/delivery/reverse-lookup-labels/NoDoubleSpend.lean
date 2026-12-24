import DyadicCover
/-! Theorems 3(a) and 3(b) of the page, given witnesses and no collisions: no note is spent twice, and an unspent
note can be cleared. -/
namespace ReverseLookup
open DyadicCover

/-- An included version: note key, frontier of the anchor, expiry, epoch of inclusion, and a tag for each level. -/
structure Version (K Tag : Type) where
  k : K
  f : ℕ
  x : ℕ
  t : ℕ
  blob : ℕ → Tag

/-- The rules, and a chain of `n` included versions in the order in which validators processed them. -/
structure Ledger (K N S Tag PP Table : Type) where
  μ : ℕ
  h : ℕ
  pp : ℕ → PP
  birth : K → ℕ
  τ : K → ℕ → N
  nodeKey : K → PP → ℕ × ℕ → S
  Form : PP → S → ℕ → Tag → Prop
  /-- `Prep p keys D`: the table `D` is the output of Prep on this set of keys -/
  Prep : PP → Set S → Table → Prop
  Rec : PP → Table → ℕ → Tag → Option S
  /-- property (C) -/
  complete : ∀ p keys D s x tag, Prep p keys D → s ∈ keys → Form p s x tag → Rec p D x tag = some s
  n : ℕ
  v : ℕ → Version K Tag
  ordered : ∀ i j, i < j → j < n → (v i).t ≤ (v j).t
  window : ∀ i < n, (v i).f ≤ (v i).t ∧ (v i).t ≤ (v i).x ∧ (v i).x < (v i).f + μ
  born : ∀ i < n, birth (v i).k ≤ (v i).t
  form : ∀ i < n, ∀ l ≤ h, Form (pp (v i).x) (nodeKey (v i).k (pp (v i).x) (l, (v i).x / 2 ^ l)) (v i).x ((v i).blob l)
  /-- validators reject a version that shows, for an epoch `y` whose set they still keep, a nullifier inserted there -/
  recent : ∀ i j, i < j → j < n → ∀ y, (v j).f ≤ y → y ≤ (v j).t → (v j).t < y + μ → (v i).t = y →
    τ (v i).k y ≠ τ (v j).k y

variable {K N S Tag PP Table : Type} (Y : Ledger K N S Tag PP Table)

/-- The nullifiers in the tree of epoch `y`. -/
def Ledger.epochTree (y : ℕ) : Set N := {a | ∃ i < Y.n, (Y.v i).t = y ∧ a = Y.τ (Y.v i).k y}

/-- A fact for node `(l, a)` and parameters `p`, made when the frontier was `U`, says that the key `s` is not hit:
Rec returns it on no blob that was included below `U` and archived in the node under these parameters. -/
def Ledger.NotHit (s : S) (p : PP) (l a U : ℕ) : Prop :=
  ∃ keys D, Y.Prep p keys D ∧ s ∈ keys ∧ ∀ i < Y.n, (Y.v i).t < U → (Y.v i).x / 2 ^ l = a → Y.pp (Y.v i).x = p →
    Y.Rec p D (Y.v i).x ((Y.v i).blob l) ≠ some s

/-- How far a proof can move the pointer of note `k`. A fact step that covers the epochs up to `c` stops `back` short. -/
inductive Ledger.Pointer (back : ℕ) (k : K) : ℕ → Prop
  | start : Ledger.Pointer back k (Y.birth k)
  | read {z y} : Ledger.Pointer back k z → y ≤ z → Y.τ k y ∉ Y.epochTree y → Ledger.Pointer back k (y + 1)
  | fact {z c z'} : Ledger.Pointer back k z → z' + back ≤ c →
      (∀ e, z ≤ e → e < c → ∃ l ≤ Y.h, ∃ U, e < U ∧ Y.NotHit (Y.nodeKey k (Y.pp e) (l, e / 2 ^ l)) (Y.pp e) l (e / 2 ^ l) U) →
      Ledger.Pointer back k z'

/-- Every included version comes with a proof that moves its pointer to its frontier. -/
def Ledger.Proved (back : ℕ) : Prop := ∀ j < Y.n, ∃ z, Y.Pointer back (Y.v j).k z ∧ (Y.v j).f ≤ z

theorem pointer_sound {k : K} {z : ℕ} (h : Y.Pointer (Y.μ - 1) k z) :
    ∀ i < Y.n, (Y.v i).k = k → z ≤ (Y.v i).t := by
  intro i hi hk
  induction h with
  | start => exact hk ▸ Y.born i hi
  | @read z y _ hy hr ih =>
      have : (Y.v i).t ≠ y := fun e => hr ⟨i, hi, e, by rw [hk]⟩
      omega
  | @fact z c z' _ hz hB ih =>
      by_contra hlt
      obtain ⟨w1, w2, w3⟩ := Y.window i hi
      obtain ⟨l, hl, U, hU, keys, D, hp, hs, hno⟩ := hB (Y.v i).x (by omega) (by omega)
      have hf := Y.form i hi l hl
      rw [hk] at hf
      exact hno i hi (by omega) rfl rfl (Y.complete _ _ _ _ _ _ hp hs hf)

theorem no_double_spend (h : Y.Proved (Y.μ - 1)) : ∀ i j, i < j → j < Y.n → (Y.v i).k ≠ (Y.v j).k := by
  intro i j hij hj hk
  obtain ⟨z, hz, hf⟩ := h j hj
  have h1 := pointer_sound Y hz i (by omega) hk
  have h2 := Y.ordered i j hij hj
  obtain ⟨w1, w2, w3⟩ := Y.window j hj
  exact Y.recent i j hij hj _ (by omega) h2 (by omega) rfl (by rw [hk])

/-- If no version included below epoch `z` inserted a nullifier of the note, read steps move its pointer to `z`. -/
theorem read_complete {k : K} (back : ℕ) : ∀ z, Y.birth k ≤ z →
    (∀ i < Y.n, (Y.v i).t < z → Y.τ k (Y.v i).t ≠ Y.τ (Y.v i).k (Y.v i).t) → Y.Pointer back k z := by
  intro z hz
  induction z, hz using Nat.le_induction with
  | base => exact fun _ => .start
  | succ z _ ih =>
    exact fun hk => .read (ih fun i hi ht => hk i hi (by omega)) le_rfl
      fun ⟨i, hi, ht, e⟩ => hk i hi (by omega) (by rw [ht]; exact e)

/-- An honest helper has, for each node `B` of the cover of `[c₀, c)` and each parameter set in use, a table that holds the
note's key. Suppose that on the blobs archived in `B`, Rec names only the key for which the tag was made, which is
property (N), and that this is never the note's key. Then one fact step moves the pointer to `c - back`. -/
theorem fact_complete {k : K} {back z c₀ c U : ℕ} (hz : Y.Pointer back k z) (h0 : c₀ ≤ z) (hc : back ≤ c)
    (hT : c ≤ 2 ^ Y.h) (hU : c ≤ U) (keys : PP → ℕ × ℕ → Set S) (D : PP → ℕ × ℕ → Table)
    (hD : ∀ e < c, ∀ B ∈ cover c₀ c Y.h 0,
      Y.Prep (Y.pp e) (keys (Y.pp e) B) (D (Y.pp e) B) ∧ Y.nodeKey k (Y.pp e) B ∈ keys (Y.pp e) B)
    (hN : ∀ i < Y.n, ∀ B ∈ cover c₀ c Y.h 0, (Y.v i).x / 2 ^ B.1 = B.2 → ∀ s,
      Y.Rec (Y.pp (Y.v i).x) (D (Y.pp (Y.v i).x) B) (Y.v i).x ((Y.v i).blob B.1) = some s →
        s = Y.nodeKey (Y.v i).k (Y.pp (Y.v i).x) B)
    (hk : ∀ i < Y.n, ∀ B ∈ cover c₀ c Y.h 0, (Y.v i).x / 2 ^ B.1 = B.2 →
      Y.nodeKey k (Y.pp (Y.v i).x) B ≠ Y.nodeKey (Y.v i).k (Y.pp (Y.v i).x) B) :
    Y.Pointer back k (c - back) := by
  refine .fact (c := c) hz (by omega) fun e h1 h2 => ?_
  obtain ⟨⟨l, a⟩, hB, hl, ha⟩ := cover_covers c₀ c e (by omega) h2 Y.h 0 (Nat.div_eq_of_lt (by omega))
  dsimp only at hl ha
  subst ha
  refine ⟨l, hl, U, by omega, _, _, (hD e h2 _ hB).1, (hD e h2 _ hB).2, fun i hi _ hx hp hr => ?_⟩
  rw [← hp] at hr
  exact hk i hi _ hB hx (hN i hi _ hB hx _ hr)

/-! Two ledgers with `μ = 2` and `h = 12`, in which a tag shows its key and a table is a list. -/

abbrev Key := ℕ × ℕ × ℕ
def version (k f x t : ℕ) : Version ℕ Key := ⟨k, f, x, t, fun l => (k, l, x / 2 ^ l)⟩
def toy (v : ℕ → Version ℕ Key) (ord : (v 0).t ≤ (v 1).t)
    (win : ∀ i < 2, (v i).f ≤ (v i).t ∧ (v i).t ≤ (v i).x ∧ (v i).x < (v i).f + 2)
    (blob : ∀ i < 2, ∀ l, (v i).blob l = ((v i).k, l, (v i).x / 2 ^ l))
    (rc : (v 1).f ≤ (v 0).t → (v 0).k ≠ (v 1).k) : Ledger ℕ (ℕ × ℕ) Key Key Unit (List Key) where
  μ := 2
  h := 12
  pp _ := ()
  birth _ := 0
  τ k y := (k, y)
  nodeKey k _ B := (k, B)
  Form _ s _ tag := tag = s
  Prep _ keys D := keys = {s | s ∈ D}
  Rec _ D _ tag := if tag ∈ D then some tag else none
  complete := by rintro _ _ D s _ _ rfl hs rfl; exact if_pos hs
  n := 2
  v := v
  ordered i j hij hj := by obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
                           exact ord
  window := win
  born _ _ := Nat.zero_le _
  form i hi l _ := blob i hi l
  recent i j hij hj y h1 _ _ h4 := by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact fun e => rc (by omega) (Prod.mk.inj e).1

/-- Note 0 is spent in epoch 0. Note 1 is cleared up to epoch 2047 by a fact step and in epoch 2047 by a read step,
and is spent in epoch 2048. -/
def honest := toy (fun i => if i = 0 then version 0 0 1 0 else version 1 2048 2049 2048) (by decide) (by decide)
  (by intro i hi l; split_ifs <;> rfl) (by decide)

theorem honest_proved : honest.Proved (honest.μ - 1) := by
  have two : ∀ {P : ℕ → Prop}, P 0 → P 1 → ∀ i < honest.n, P i := fun h0 h1 i hi => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
    exacts [h0, h1]
  have fact : honest.Pointer 1 1 (2048 - 1) := by
    refine fact_complete honest (c₀ := 0) (U := 2048) .start le_rfl (by decide) (by decide) le_rfl
      (fun _ B => {s | s ∈ [(1, B)]}) (fun _ B => [(1, B)]) (fun _ _ B _ => ⟨rfl, by simp [honest, toy]⟩) ?_ ?_
    · refine two ?_ ?_ <;> rintro ⟨l, a⟩ _ hx s <;> simp [honest, toy, version] at hx ⊢ <;> simp [hx, eq_comm]
    · refine two (fun B _ _ => by simp [honest, toy, version]) fun B hB hx => ?_
      exact absurd (cover_inside 0 2048 2049 _ _ B hB hx).2 (by decide)
  refine two ⟨_, .start, le_rfl⟩ ⟨2047 + 1, .read fact le_rfl ?_, le_rfl⟩
  rintro ⟨i, hi, ht, -⟩
  exact two (P := fun i => (honest.v i).t ≠ 2047) (by decide) (by decide) i hi ht

/-- Note 1 is spent in epoch 2047, by a version that expires in epoch 2048, and again in epoch 2048. -/
def twice := toy (fun i => if i = 0 then version 1 2047 2048 2047 else version 1 2048 2048 2048) (by decide) (by decide)
  (by intro i hi l; split_ifs <;> rfl) (by decide)

/-- If the pointer is not set back, a note can be spent twice. -/
theorem set_back_needed : twice.Proved 0 ∧ (twice.v 0).k = (twice.v 1).k := by
  refine ⟨fun j hj => ⟨2048, .fact (c := 2048) .start le_rfl fun e _ he =>
    ⟨11, by decide, 2048, he, _, [((twice.v j).k, 11, e / 2 ^ 11)], rfl, by simp [twice, toy], ?_⟩, ?_⟩, rfl⟩
  · intro i hi _ hx _
    have he0 : e / 2 ^ 11 = 0 := Nat.div_eq_of_lt (by omega)
    have : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
    rcases this with rfl | rfl <;> (rw [he0] at hx; exact absurd hx (by decide))
  · have : j = 0 ∨ j = 1 := by change j < 2 at hj; omega
    rcases this with rfl | rfl <;> decide

end ReverseLookup
#print axioms ReverseLookup.no_double_spend
#print axioms ReverseLookup.read_complete
#print axioms ReverseLookup.fact_complete
#print axioms ReverseLookup.honest_proved
#print axioms ReverseLookup.set_back_needed
