import SeedEngine.Specified.Proof.HopsCore
import SeedEngine.Keyed.Proof.PartsBase
/-! A run with hidden streams, as a run that asks for the pages of a label and for all pages under a key. -/
noncomputable section
namespace SeedEngine.Specified.Proof.HopsHid
open Finset Function Classical Common Setting Streaming
open scoped ENNReal
set_option linter.unusedSectionVars false

/-! ## Weighted counts -/
namespace HiddenSpent
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ}

theorem mono {p : Prog Q R α} {a b : ℕ} (h : p.Spent w a) (l : a ≤ b) : p.Spent w b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw d k ih => exact fun y => ih y (h y) l
  | ask x k ih => exact ⟨h.1.trans l, fun y => ih y (h.2 y) (Nat.sub_le_sub_right l _)⟩

theorem bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (h : p.Spent w a) (hf : ∀ x, (f x).Spent w b) :
    (p >>= f).Spent w (a + b) := by
  induction p generalizing a with
  | ret x => exact mono (hf x) (Nat.le_add_left _ _)
  | draw d k ih => exact fun y => ih y (h y)
  | ask x k ih =>
    refine ⟨h.1.trans (Nat.le_add_right _ _), fun y => mono (ih y (h.2 y)) ?_⟩
    have := h.1
    omega

theorem map {p : Prog Q R α} {a : ℕ} (h : p.Spent w a) (f : α → β) : (f <$> p).Spent w a :=
  bind (b := 0) h fun _ => trivial

theorem call (x : Q) : (Common.call x : Prog Q R (R x)).Spent w (w x) := ⟨le_rfl, fun _ => trivial⟩

theorem every (n : ℕ) {γ : Fin n → Type} {f : (i : Fin n) → Prog Q R (γ i)} (hf : ∀ i, (f i).Spent w 1) :
    (Keyed.every n f).Spent w n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact mono (bind (hf 0) fun _ => bind (b := 0) (ih fun i => hf i.succ) fun _ => trivial) (by omega)

theorem free {w' : Q' → ℕ} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Spent w' 0) (p : Prog Q R α) :
    (p.via g).Spent w' 0 := by
  induction p with
  | ret x => trivial
  | draw d k ih => exact ih
  | ask x k ih => exact bind (b := 0) (hg x) ih

theorem via {w' : Q' → ℕ} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Spent w' (w x)) {p : Prog Q R α} {n : ℕ}
    (h : p.Spent w n) : (p.via g).Spent w' n := by
  induction p generalizing n with
  | ret x => trivial
  | draw d k ih => exact fun y => ih y (h y)
  | ask x k ih => exact mono (bind (hg x) fun y => ih y (h.2 y)) (Nat.add_sub_cancel' h.1).le

theorem serve {w' : Q' → ℕ} {o₁ o₂ : Q → Bool} {a b : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Spent w' (a * (o₁ x).toNat + b * (o₂ x).toNat)) {p : Prog Q R α} {m n : ℕ}
    (h₁ : p.Calls o₁ m) (h₂ : p.Calls o₂ n) (s : σ) : (p.serve h s).Spent w' (a * m + b * n) := by
  induction p generalizing s m n with
  | ret x => trivial
  | draw d k ih => exact fun y => ih y (h₁ y) (h₂ y) s
  | ask x k ih =>
    refine mono (bind (hh x s) fun r => ih r.1 (h₁.2 r.1) (h₂.2 r.1) r.2) (le_of_eq ?_)
    rw [add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_cancel' h₁.1, Nat.add_sub_cancel' h₂.1]
end HiddenSpent

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α β : Type}

/-! ## The parts of answers and streams -/

/-- The label without the name of its key. -/
@[reducible] def hiddenLabel : S.short.Label → G.Use ⊕ S.Other
  | .inl u => .inl u
  | .inr y => .inr y.2

variable (S) in
/-- The keys and pages under a label. -/
@[reducible] def hiddenReach (l : S.short.Label) : Reach Y.No := S.reach (hiddenLabel l)

variable (S) in
/-- Keys, pages and plain parts for each label. -/
abbrev HiddenKeys := (l : S.short.Label) → Fin (hiddenReach S l).keys → G.Dg
variable (S) in
@[inherit_doc HiddenKeys] abbrev HiddenPages := (l : S.short.Label) → (hiddenReach S l).Pages Y.Page
variable (S) in
@[inherit_doc HiddenKeys] abbrev HiddenPlain := (l : S.short.Label) → S.Plain (hiddenLabel l)

/-- An answer is its keys and its plain part. -/
def hiddenShort : (l : S.short.Label) → (Fin (hiddenReach S l).keys → G.Dg) × S.Plain (hiddenLabel l) ≃ S.short.Ans l
  | .inl _ => Equiv.refl _
  | .inr _ => Equiv.refl _

/-- A stream is its pages and its plain part. -/
def hiddenLong : (l : S.short.Label) → (hiddenReach S l).Pages Y.Page × S.Plain (hiddenLabel l) ≃ S.long.Ans l
  | .inl _ => Equiv.refl _
  | .inr _ => Equiv.refl _

theorem lengthened_eq (τ : Y.Book) (l : S.short.Label) (a : S.short.Ans l) : S.lengthened τ l a =
    hiddenLong l (fun k p => τ (((hiddenShort l).symm a).1 k, (hiddenReach S l).number k p), ((hiddenShort l).symm a).2) := by
  cases l <;> rfl

/-! ## The run -/

variable (S) in
/-- Calls of the hash, the pages of a label, and all pages under a key. -/
abbrev HiddenAsk := Y.Raw ⊕ S.short.Label ⊕ G.Dg
variable (S) in
/-- The answers. -/
abbrev HiddenAns : HiddenAsk S → Type := Two Y.Ans (Two (fun l => (hiddenReach S l).Pages Y.Page) fun _ => Y.No → Y.Page)
variable (S) in
/-- Programs that make these calls. -/
abbrev HiddenProg := Prog (HiddenAsk S) (HiddenAns S)

/-- Reads pages under known keys, one key at a time. -/
def hiddenColumns (e : Reach Y.No) (κ : Fin e.keys → G.Dg) : HiddenProg S (e.Pages Y.Page) :=
  Keyed.every e.keys fun k => (fun (c : Y.No → Y.Page) p => c (e.number k p)) <$> call (R := HiddenAns S) (.inr (.inr (κ k)))

variable (S) in
/-- A call of the hash in the form of the specification. -/
def hiddenRaw : (z : Y.Raw) → HiddenProg S (Y.Ans z)
  | .inr (.page κ p) => (fun c : Y.No → Y.Page => c p) <$> call (R := HiddenAns S) (.inr (.inr κ))
  | z => call (R := HiddenAns S) (.inl z)

variable (S) in
/-- A call of the plain hash. -/
def hiddenTyped : (z : G.Hash) → HiddenProg S (Hash.Ans G z)
  | .coin rid false o => do
    let κ : Fin Y.first.keys → G.Dg ← call (R := HiddenAns S) (.inl (.inr (.first rid o)))
    (fun w => (0, Y.join w)) <$> hiddenColumns Y.first κ
  | z => (Y.expand z).via fun y => call (R := HiddenAns S) (.inl y)

variable (C : Finset G.Sets) (F : S.short.Fn) (π : HiddenPlain S)

/-- The stream under a label. -/
def hiddenStream (n : S.short.Named) (l : S.short.Label) : HiddenProg S (S.long.Ans l) :=
  if S.short.keyOf l ∈ hiddenKeys C then
    (fun w : (hiddenReach S l).Pages Y.Page => hiddenLong l (w, π l)) <$> call (R := HiddenAns S) (.inr (.inl l))
  else (fun w => hiddenLong l (w, ((hiddenShort l).symm (n.at F l)).2)) <$>
    hiddenColumns (hiddenReach S l) ((hiddenShort l).symm (n.at F l)).1

/-- The basic calls. -/
def hiddenHost : (c : HopsCore S) → Option S.short.Named → HiddenProg S (c.Ans × Option S.short.Named)
  | .raw z, o => (·, o) <$> hiddenRaw S z
  | .typed z, o => (·, o) <$> hiddenTyped S z
  | .code (.inl z), o => (·, o) <$> hiddenTyped S z
  | .code (.inr u), none => pure (Classical.arbitrary (S.long.Raw u), none)
  | .code (.inr u), some n => (·, some n) <$> hiddenStream C F π n (.inl u)
  | .fix n, o => pure ((), some (o.getD n))
  | .read a x, o => (·, o) <$> hiddenStream C F π (o.getD (Classical.arbitrary _)) (.inr (a, x))

/-- The pages of labels stand in t, and those under keys in τ. -/
def hiddenFlat (t : HiddenPages S) (τ : Y.Book) : (c : HiddenAsk S) → Y.Code (HiddenAns S c)
  | .inl z => call (R := Y.Ans) z
  | .inr (.inl l) => pure (t l)
  | .inr (.inr κ) => pure fun no => τ (κ, no)

variable (t : HiddenPages S) (τ : Y.Book)

theorem flat_columns (e : Reach Y.No) (κ : Fin e.keys → G.Dg) :
    (hiddenColumns e κ).via (hiddenFlat t τ) = pure fun k p => τ (κ k, e.number k p) := by
  simp only [hiddenColumns, Keyed.Proof.via_every, via_map, via_call, hiddenFlat, map_pure, Keyed.Proof.every_pure]

theorem paged_pages (e : Reach Y.No) (κ : Fin e.keys → G.Dg) :
    (Y.pages e κ).via (hopsPaged τ) = pure fun k p => τ (κ k, e.number k p) := by
  simp only [Hashing.pages, Hashing.ask, Keyed.Proof.via_every, via_each, via_call, hopsPaged, each_pure, Keyed.Proof.every_pure]

theorem flat_raw (z : Y.Raw) : (hiddenRaw S z).via (hiddenFlat t τ) = hopsPaged τ z := by
  rcases z with x | z
  · rfl
  · cases z <;> rfl

theorem flat_typed (z : G.Hash) : (hiddenTyped S z).via (hiddenFlat t τ) = (Y.expand z).via (hopsPaged τ) := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> try rfl
  simp only [hiddenTyped, Hashing.expand, via_bind, via_map, flat_columns, paged_pages]
  rfl

theorem flat_stream (n : S.short.Named) (l : S.short.Label) : (hiddenStream C F π n l).via (hiddenFlat t τ) =
    pure (given C F τ (fun l => hiddenLong l (t l, π l)) n l) := by
  unfold hiddenStream given
  split_ifs
  · rfl
  · rw [via_map, flat_columns, map_pure, lengthened_eq]

theorem flat_host (c : HopsCore S) (o : Option S.short.Named) :
    (hiddenHost C F π c o).via (hiddenFlat t τ) = hopsAbove C F τ (fun l => hiddenLong l (t l, π l)) c o := by
  rcases c with z | z | (z | u) | n | ⟨a, x⟩
  · simp only [hiddenHost, hopsAbove, via_map, flat_raw]
  · simp only [hiddenHost, hopsAbove, via_map, flat_typed]
  · simp only [hiddenHost, hopsAbove, hopsUp, via_map, flat_typed]
  · cases o
    · rfl
    · next n => exact (via_map ..).trans (congrArg ((·, some n) <$> ·) (flat_stream C F π t τ n (.inl u)))
  · rfl
  · exact (via_map ..).trans (congrArg ((·, o) <$> ·) (flat_stream C F π t τ _ (.inr (a, x))))

theorem flat_run (D : HopsRun S α) (o : Option S.short.Named) :
    (D.serve (hiddenHost C F π) o).via (hiddenFlat t τ) = D.serve (hopsAbove C F τ fun l => hiddenLong l (t l, π l)) o := by
  rw [via_serve]
  simp only [flat_host]

/-! ## The keys that the run touches -/

variable (S) in
/-- The number of keys that a call touches. -/
def hiddenWeight : HiddenAsk S → ℕ
  | .inl _ => 0
  | .inr (.inl l) => (hiddenReach S l).keys
  | .inr (.inr _) => 1

theorem spent_columns (e : Reach Y.No) (κ : Fin e.keys → G.Dg) : (hiddenColumns e κ).Spent (hiddenWeight S) e.keys :=
  HiddenSpent.every _ fun _ => HiddenSpent.map (HiddenSpent.call _) _

theorem spent_raw (z : Y.Raw) : (hiddenRaw S z).Spent (hiddenWeight S) 1 := by
  rcases z with x | z
  · exact HiddenSpent.mono (HiddenSpent.call _) (Nat.zero_le _)
  · cases z <;> first | exact HiddenSpent.map (HiddenSpent.call _) _ | exact HiddenSpent.mono (HiddenSpent.call _) (Nat.zero_le _)

theorem spent_typed (z : G.Hash) : (hiddenTyped S z).Spent (hiddenWeight S) (if hopsTails (.inl z) then Y.first.keys else 0) := by
  have free (z : G.Hash) (n : ℕ) : ((Y.expand z).via fun y => call (R := HiddenAns S) (.inl y)).Spent (hiddenWeight S) n :=
    HiddenSpent.mono (HiddenSpent.free (w' := hiddenWeight S) (fun y => HiddenSpent.call (R := HiddenAns S) (.inl y)) _) (Nat.zero_le _)
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> try exact free _ _
  exact HiddenSpent.mono (HiddenSpent.bind (HiddenSpent.call _) fun κ => HiddenSpent.map (spent_columns _ κ) _) (Nat.zero_add _).le

theorem spent_stream (n : S.short.Named) (l : S.short.Label) :
    (hiddenStream C F π n l).Spent (hiddenWeight S) (hiddenReach S l).keys := by
  unfold hiddenStream
  split_ifs
  · exact HiddenSpent.map (HiddenSpent.call _) _
  · exact HiddenSpent.map (spent_columns ..) _

theorem spent_host {most : ℕ} (hm : ∀ l, (S.reach l).keys ≤ most) (c : HopsCore S) (o : Option S.short.Named) :
    (hiddenHost C F π c o).Spent (hiddenWeight S) ((1 + Y.first.keys) * c.hashes.toNat + most * c.reads.toNat) := by
  rcases c with z | z | (z | u) | n | ⟨a, x⟩
  · exact HiddenSpent.map (HiddenSpent.mono (spent_raw z) (by simp only [HopsCore.hashes, Bool.toNat_true]; omega)) _
  · refine HiddenSpent.map (HiddenSpent.mono (spent_typed z) ?_) _
    split_ifs <;> simp only [HopsCore.hashes, Bool.toNat_true] <;> omega
  · refine HiddenSpent.map (HiddenSpent.mono (spent_typed z) ?_) _
    split_ifs with h
    · simp only [HopsCore.hashes, h, Bool.toNat_true]; omega
    · exact Nat.zero_le _
  · cases o
    · trivial
    · refine HiddenSpent.map (HiddenSpent.mono (spent_stream ..) ?_) _
      by_cases e : (S.reach (.inl u)).keys = 0
      · exact e.le.trans (Nat.zero_le _)
      · obtain ⟨n, U, rfl⟩ := S.seeds u e
        exact (hm _).trans (by simp [HopsCore.reads, hopsSeeds])
  · trivial
  · exact HiddenSpent.map (HiddenSpent.mono (spent_stream ..) ((hm _).trans (by simp [HopsCore.reads]))) _

end SeedEngine.Specified.Proof.HopsHid
