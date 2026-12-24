import SeedEngine.Specified.Proof.HopsPagesRaw
import SeedEngine.Specified.Proof.HopsSpent
import SeedEngine.Keyed.Proof.PartsBase
/-! The run as a program that asks for pages of points, keys of points and pages under keys. -/
noncomputable section
namespace SeedEngine.Specified.Proof.HopsPage
open Finset Function Classical Common Setting Streaming
open SeedEngine.Proof.Pages (Pt Exp split answered)
open Keyed.Proof (via_every every_pure)
open scoped ENNReal
set_option linter.unusedSectionVars false
attribute [-instance] instDecidableEqSum instDecidableEqProd

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type}

variable (Y) in
/-- Each first coin has the same numbers of keys and pages. -/
abbrev reach : Pt G → Reach Y.No := fun _ => Y.first
variable (Y) in
/-- The answers. -/
abbrev Ans : G.Hash ⊕ BookAsk (Pt G) G.Dg → Type := Two (Hash.Ans G) (BookAsk.Ans Y.Page (reach Y))
variable (Y) in
/-- Programs that call the plain hash and ask for pages and keys. -/
abbrev Mid := Prog (G.Hash ⊕ BookAsk (Pt G) G.Dg) (Ans Y)

/-- A call of the plain hash, without the tuple. -/
def bare (z : G.Hash) : Mid Y (Hash.Ans G z) := hopsDrop (fun _ => False) z <$> call (R := Ans Y) (.inl z)

/-- The calls of the specification. -/
def midRaw : (z : Y.Raw) → Salts Y → Mid Y (Y.Ans z × Salts Y)
  | .inl x, s => (·, s) <$> call (R := Ans Y) (.inl (.name x))
  | .inr (.chain r g e), s => (fun a : G.Dg × G.Coins × G.Tail => ((a.1, a.2.2), s)) <$> call (R := Ans Y) (.inl (.chain r g e))
  | .inr (.first rid o), s => (fun a => (a.1, s)) <$> call (R := Ans Y) (.inr (.keys (rid, o)))
  | .inr (.second rid o), s => (fun a : G.Expansion × G.Tail => (a.2, s)) <$> call (R := Ans Y) (.inl (.coin rid true o))
  | .inr (.link g j i h b), s => (·, s) <$> call (R := Ans Y) (.inl (.link g j i h b))
  | .inr (.page κ p), s => (fun c => (c p, s)) <$> call (R := Ans Y) (.inr (.column κ))
  | .inr (.salt b z), s => Keyed.fetch (fun _ => unif G.Dg) (b, z) s

/-- A call of the environment in the typed form asks for the keys of a first coin. -/
def midTyped : (z : G.Hash) → Mid Y (Hash.Ans G z)
  | .coin rid false o => (fun a => (0, Y.join fun k p => a.2 k (Y.first.number k p))) <$> call (R := Ans Y) (.inr (.keys (rid, o)))
  | z => bare z

/-- A call of the code asks for the pages of a first coin only. -/
def midCode : (z : G.Hash) → Mid Y (Hash.Ans G z)
  | .coin rid false o => (fun w => (0, Y.join w)) <$> call (R := Ans Y) (.inr (.tail (rid, o)))
  | z => bare z

/-- The pages under the keys κ. -/
def columns (e : Reach Y.No) (κ : Fin e.keys → G.Dg) : Mid Y (e.Pages Y.Page) :=
  (fun c k p => c k (e.number k p)) <$> each e.keys fun k => call (R := Ans Y) (.inr (.column (κ k)))

/-- From the answer of the keyed function to the stream. -/
def midLong : (l : S.short.Label) → S.short.Ans l → Mid Y (S.long.Ans l)
  | .inl u, a => (·, a.2) <$> columns (S.reach (.inl u)) a.1
  | .inr y, a => (·, a.2) <$> columns (S.reach (.inr y.2)) a.1

variable (C : Finset G.Sets) (F : S.short.Fn) (g : S.long.Streams)

/-- The stream under a label. -/
def midGiven (n : S.short.Named) (l : S.short.Label) : Mid Y (S.long.Ans l) :=
  if S.short.keyOf l ∈ hiddenKeys C then pure (g l) else midLong l (n.at F l)

/-- The basic calls. -/
def mid : (c : HopsCore S) → Option S.short.Named × Salts Y → Mid Y (c.Ans × Option S.short.Named × Salts Y)
  | .raw z, s => (fun r => (r.1, s.1, r.2)) <$> midRaw z s.2
  | .typed z, s => (·, s) <$> midTyped z
  | .code (.inl z), s => (·, s) <$> midCode z
  | .code (.inr u), s => (·, s) <$> s.1.elim (pure (Classical.arbitrary (S.long.Raw u))) fun n => midGiven C F g n (.inl u)
  | .fix n, s => pure ((), some (s.1.getD n), s.2)
  | .read a x, s => (·, s) <$> midGiven C F g (s.1.getD (Classical.arbitrary _)) (.inr (a, x))

/-! ## The count of keys -/

theorem bare_spent (z : G.Hash) (m : ℕ) : (bare (Y := Y) z).Spent (bookWeight (reach Y)) m := HopsSpent.map (HopsSpent.call_le (Nat.zero_le _))

theorem columns_spent (e : Reach Y.No) (κ : Fin e.keys → G.Dg) : (columns e κ).Spent (bookWeight (reach Y)) e.keys :=
  HopsSpent.map (HopsSpent.mono (HopsSpent.each (a := 1) fun _ => HopsSpent.call _) (mul_one _).le)

theorem given_spent (n : S.short.Named) (l : S.short.Label) {m : ℕ} (h : (S.reach (l.map id Prod.snd)).keys ≤ m) :
    (midGiven C F g n l).Spent (bookWeight (reach Y)) m := by
  refine HopsSpent.ite trivial ?_
  rcases l with u | y <;> exact HopsSpent.map (HopsSpent.mono (columns_spent ..) h)

theorem mid_spent {most : ℕ} (hm : ∀ l, (S.reach l).keys ≤ most) (c : HopsCore S) (s : Option S.short.Named × Salts Y) :
    (mid C F g c s).Spent (bookWeight (reach Y)) ((1 + Y.first.keys) * c.hashes.toNat + most * c.reads.toNat) := by
  have a : Y.first.keys ≤ (1 + Y.first.keys) * true.toNat + most * false.toNat := by simp
  have b : 1 ≤ (1 + Y.first.keys) * true.toNat + most * false.toNat := by simp
  rcases c with z | z | (z | u) | n | ⟨a, x⟩
  · refine HopsSpent.map ?_
    rcases z with x | ⟨r, g, e⟩ | ⟨rid, o⟩ | ⟨rid, o⟩ | ⟨g, j, i, h, b⟩ | ⟨κ, n⟩ | ⟨b, y⟩
    case inr.first => exact HopsSpent.map (HopsSpent.call_le a)
    case inr.page => exact HopsSpent.map (HopsSpent.call_le b)
    case inr.salt =>
      simp only [midRaw, Keyed.fetch]
      split
      exacts [trivial, HopsSpent.map (HopsSpent.sample _ _)]
    all_goals exact HopsSpent.map (HopsSpent.call_le (Nat.zero_le _))
  · refine HopsSpent.map ?_
    rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩
    case coin.false => exact HopsSpent.map (HopsSpent.call_le a)
    all_goals exact bare_spent ..
  · refine HopsSpent.map ?_
    rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩
    case coin.false => exact HopsSpent.map (HopsSpent.call_le a)
    all_goals exact bare_spent ..
  · refine HopsSpent.map ?_
    cases s.1 with
    | none => trivial
    | some n =>
      refine given_spent C F g n _ ?_
      by_cases e : (S.reach (.inl u)).keys = 0
      · exact e.le.trans (Nat.zero_le _)
      · obtain ⟨n, U, rfl⟩ := S.seeds u e
        exact (hm _).trans (by simp [HopsCore.reads, hopsSeeds])
  · trivial
  · exact HopsSpent.map (given_spent C F g _ _ ((hm _).trans (by simp [HopsCore.reads])))

/-! ## Pages under the keys -/
section Chained
variable (d : Pt G → Keys Y) (τ : Y.Book)

theorem pages_paged (e : Reach Y.No) (κ : Fin e.keys → G.Dg) :
    (Y.pages e κ).via (hopsPaged τ) = pure fun k p => τ (κ k, e.number k p) := by
  simp only [Hashing.pages, Hashing.ask, via_every, via_each, via_call, hopsPaged, each_pure, every_pure]

theorem via_map_pure {Q Q' β γ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R β} {v : β}
    (e : p.via h = pure v) (f : β → γ) : (f <$> p).via h = pure (f v) := by rw [via_map, e, map_pure]

theorem columns_chained (e : Reach Y.No) (κ : Fin e.keys → G.Dg) :
    (columns e κ).via (bookChained (reach Y) d τ) = pure fun k p => τ (κ k, e.number k p) := by
  simp only [columns, via_map, via_each, via_call, bookChained, each_pure, map_pure]

theorem long_chained (l : S.short.Label) (a : S.short.Ans l) :
    (midLong l a).via (bookChained (reach Y) d τ) = pure (S.lengthened τ l a) := by
  rcases l with u | y <;> exact via_map_pure (columns_chained d τ _ _) _

theorem given_chained (n : S.short.Named) (l : S.short.Label) :
    (midGiven C F g n l).via (bookChained (reach Y) d τ) = pure (given C F τ g n l) := by
  simp only [midGiven, given]
  split_ifs
  exacts [rfl, long_chained ..]

theorem paged_paged (z : Y.Raw) : (hopsPaged τ z).via (hopsPaged τ) = hopsPaged τ z := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, o⟩ | ⟨rid, o⟩ | ⟨g, j, i, h, b⟩ | ⟨κ, n⟩ | ⟨b, y⟩ <;> rfl

theorem above_paged (c : HopsCore S) (o : Option S.short.Named) :
    (hopsAbove C F τ g c o).via (hopsPaged τ) = hopsAbove C F τ g c o := by
  rcases c with z | z | (z | u) | n | ⟨a, x⟩ <;> simp only [hopsAbove, hopsUp, via_map, via_via, paged_paged, via_pure]

theorem raw_chained (z : Y.Raw) (s : Salts Y) :
    (midRaw z s).via (bookChained (reach Y) d τ) = (hopsPaged τ z).serve (flat d τ) s := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, o⟩ | ⟨rid, o⟩ | ⟨g, j, i, h, b⟩ | ⟨κ, n⟩ | ⟨b, y⟩ <;> try rfl
  simp only [midRaw, hopsPaged, serve_call, flat, Keyed.fetch]
  split <;> rfl

theorem expand_flat (z : G.Hash) (s : Salts Y) : ((Y.expand z).via (hopsPaged τ)).serve (flat d τ) s =
    (·, s) <$> (midCode z).via (bookChained (reach Y) d τ) := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩
  case coin.false =>
    simp only [Hashing.expand, Hashing.ask, via_bind, via_call, via_map, pages_paged, map_pure, hopsPaged, serve_seq, serve_call,
      flat, pure_bind, serve_pure, midCode, bookChained]
  all_goals simp only [Hashing.expand, Hashing.ask, via_call, via_map, hopsPaged, serve_map, serve_call, flat, midCode, bare,
    bookChained, Functor.map_map, hopsDrop, if_false]

theorem typed_chained (z : G.Hash) : (midTyped z).via (bookChained (reach Y) d τ) = (midCode z).via (bookChained (reach Y) d τ) := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> rfl

theorem mid_chained (c : HopsCore S) (s : Option S.short.Named × Salts Y) : (mid C F g c s).via (bookChained (reach Y) d τ) =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (hopsAbove C F τ g c s.1).serve (flat d τ) s.2 := by
  obtain ⟨o, s⟩ := s
  rcases c with z | z | (z | u) | n | ⟨a, x⟩
  · simp only [mid, hopsAbove, via_map, serve_map, raw_chained, Functor.map_map]
  · simp only [mid, hopsAbove, via_map, serve_map, expand_flat, typed_chained, Functor.map_map]
  · simp only [mid, hopsAbove, hopsUp, via_map, serve_map, expand_flat, Functor.map_map]
  · cases o with
    | none => rfl
    | some n => exact via_map_pure (given_chained C F g d τ n (.inl u)) _
  · rfl
  · exact via_map_pure (given_chained C F g d τ _ (.inr (a, x))) _

/-- The upper world is the run with pages under the keys. -/
theorem above_eq (D : HopsRun S α) (φ : α → ℝ≥0∞) : mean (hopsAboveOn C F τ g D) φ = mean (unif (Pt G → Keys Y)) fun d =>
    mean (lawWith (ro (Hash.law G)) ((D.serve (mid C F g) (none, fun _ => none)).via (bookChained (reach Y) d τ)) fun _ => none)
      fun r => φ r.1.1 := by
  have e : Prod.fst <$> D.serve (hopsAbove C F τ g) none = (Prod.fst <$> D.serve (hopsAbove C F τ g) none).via (hopsPaged τ) := by
    simp only [via_map, via_serve, above_paged]
  rw [hopsAboveOn, e, mean_raw]
  refine mean_congr _ fun d _ => ?_
  simp only [serve_map, serve_serve_pair, via_serve, mid_chained, mean_lawWith_map]
end Chained

end SeedEngine.Specified.Proof.HopsPage
