import MoulinCores.Proof.Engine.KeyedFirst.TablesLinks

/-! # First kind on keys: reads that both games make side by side -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog Tabled
open MoulinCores.Wire (Rings Tested)
open MoulinCores.Wire.First (Label Lot Twin Tag Named Hidden Table With look cover joined tagOf tagKey testing)
open Frame.Supply (Port Post moves quiet)
open Run.Keyed (Below passed starPr)
open Run.Stack (keysOf)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts)

/-- The states below the two games. -/
abbrev Left := Tab (Table.Val (R := F.rings)) × Tab (fun _ : Bytes => Out) × Tab (Part F) × Tab (Row (Seated F.rings F.Dg)) × Below X
@[inherit_doc Left] abbrev Right := Tab (Table.Val (R := F.rings)) × Tab (fun _ : Bytes => Out) × Below X
/-- The hosts below the two games. -/
abbrev leftH := coded F (tall (passed X))
@[inherit_doc leftH] abbrev rightH := coded F (passed X)
/-- The tables that only the ideal game reads. -/
def Secret : Table F.rings → Bool | .hash _ | .tagKeys => false | _ => true
/-- The calls of such tables. -/
def secret {Q : Type} : Q ⊕ Table F.rings → Bool := Sum.elim (fun _ => false) Secret
variable {X}
/-- The two states agree on `H`, on `Hash`, on the tag keys and on the functionality. -/
structure Near (s : Left X) (t : Right X) : Prop where
  shared : ∀ z, Secret z = false → s.1 z = t.1 z
  outer : s.2.1 = t.2.1
  below : s.2.2.2.2 = t.2.2
/-- All other tables have stayed. -/
structure Still (s s' : Left X) (t t' : Right X) : Prop where
  parts : s'.2.2.1 = s.2.2.1
  rows : s'.2.2.2.1 = s.2.2.2.1
  cells : ∀ z, Secret z → t'.1 z = t.1 z
theorem Still.trans {s s' s'' : Left X} {t t' t'' : Right X} (a : Still s s' t t') (b : Still s' s'' t' t'') : Still s s'' t t'' :=
  ⟨b.parts.trans a.parts, b.rows.trans a.rows, fun z h => (b.cells z h).trans (a.cells z h)⟩
/-- **Code that reads no such table runs alike on both sides.** -/
theorem coupled_code {β : Type} {Φ : β → Below X → Prop} (y : Above X β) (hy : y.Calls secret 0) {s : Left X} {t : Right X}
    (n : Near s t) (k : Walk X Φ y t.2.2) : Coupled (fun a b => a.1 = b.1 ∧ Near a.2 b.2 ∧ Still s a.2 t b.2 ∧ Φ b.1 b.2.2.2) 1 0
      (lawWith (leftH X) (lifted tallCall y) s) (lawWith (rightH X) y t) := by
  induction y generalizing s t with
  | ret a => exact .pure ⟨rfl, n, ⟨rfl, rfl, fun _ _ => rfl⟩, k⟩
  | draw l f ih => exact coupled_binds l fun b hb => ih b (hy b) n (k b hb)
  | ask c f ih =>
    obtain ⟨T, TH, TD, TR, v⟩ := s
    obtain ⟨T', TH', v'⟩ := t
    obtain ⟨h₁, rfl : TH = TH', rfl : v = v'⟩ := n
    have next {s' : Left X} {t' : Right X} (r) (n : Near s' t') (e : Still (T, TH, TD, TR, v) s' (T', TH, v) t') (k : Walk X Φ (f r) t'.2.2) :=
      (ih r (by simpa using (hy.2 r).mono (Nat.sub_le _ _)) n k).mono (Rel' := fun a b => a.1 = b.1 ∧ Near a.2 b.2 ∧
        Still (T, TH, TD, TR, v) a.2 (T', TH, v) b.2 ∧ Φ b.1 b.2.2.2) (fun _ _ h => ⟨h.1, h.2.1, e.trans h.2.2.1, h.2.2.2⟩) le_rfl le_rfl
    rcases c with (c | z) | z
    · show Coupled _ 1 0 ((leftH X (.inl (.inl (.inl (.inl c)))) _).bind _) ((rightH X (.inl (.inl c)) _).bind _)
      rw [leftH, rightH, coded, coded, tall, wide, under_inl, under_inl, under_inl, under_inl, under_inl, under_inl]
      simp only [PMF.bind_map]
      exact coupled_binds _ fun r hr => next r.1 ⟨h₁, rfl, rfl⟩ ⟨rfl, rfl, fun _ _ => rfl⟩ (k r hr)
    · show Coupled _ 1 0 ((leftH X (.inl (.inr z)) _).bind _) ((rightH X (.inl (.inr z)) _).bind _)
      rw [leftH, rightH, coded, coded, under_inl, under_inl, under_inr, under_inr]
      simp only [PMF.bind_map]
      exact coupled_binds _ fun r _ => next r.1 ⟨h₁, rfl, rfl⟩ ⟨rfl, rfl, fun _ _ => rfl⟩ (k r.1)
    · have q : Secret z = false := by simpa [secret] using hy.1
      show Coupled _ 1 0 ((leftH X (.inr z) _).bind _) ((rightH X (.inr z) _).bind _)
      rw [leftH, rightH, coded, coded, under_inr, under_inr]
      simp only [PMF.bind_map]
      refine coupled_seq (coupled_cell _ _ (e := id) (.refl _) (by rw [Option.map_id, id]; exact (h₁ z q).symm)) fun a b ⟨e, g, g'⟩ => ?_
      obtain ⟨a, Ta⟩ := a
      obtain ⟨b, Tb⟩ := b
      obtain rfl : a = b := e
      refine next a ⟨fun y m => ?_, rfl, rfl⟩ ⟨rfl, rfl, fun y h => g'.other y (by rintro rfl; rw [q] at h; cases h)⟩ (k a)
      by_cases q : y = z
      · subst q; exact g.here.trans g'.here.symm
      · exact (g.other _ q).trans ((h₁ y m).trans (g'.other _ q).symm)
theorem walk_leaves {β : Type} {Φ : β → Prop} {y : Above X β} (o : y.Calls (Sum.elim Sum.isLeft fun _ => false) 0)
    (h : Leaves Φ y) (f : Below X) : Walk X (fun a f' => Φ a ∧ f' = f) y f := by
  induction y with
  | ret a => exact ⟨h, rfl⟩
  | draw l k ih => exact fun b _ => ih b (o b) (h b)
  | ask c k ih =>
    rcases c with (c | z) | z
    exacts [absurd o.1 (by simp), fun r => ih r (o.2 r) (h r), fun r => ih r (o.2 r) (h r)]

variable (hs : First.Home F C C') (nt : Notes F C C') (log : List (Title F.rings F.Dg)) (f : Below X)
/-- The tables of both games, for a memory, notes, titles and a state of the functionality. -/
structure Joins (s : Left X) (t : Right X) : Prop where
  near : Near s t
  below : t.2.2 = f
  rows : Joint RowDom (RowLink L hs log) rowConv s.2.2.2.1 t.1
  parts : Joint PartDom (PartLink nt) (partConv X nt) s.2.2.1 t.1
/-- Two pieces of code give related results and keep the tables joined. -/
def Along {β γ : Type} (x : First.Code F _ (Tall F C C') β) (y : Above X γ) (Rel : β → γ → Prop) : Prop := ∀ s t, Joins L hs nt log f s t →
  Coupled (fun a b => Rel a.1 b.1 ∧ Joins L hs nt log f a.2 b.2) 1 0 (lawWith (leftH X) x s) (lawWith (rightH X) y t)
variable {L hs nt log f}
theorem row_secret {z : Table F.rings} (h : RowDom z) : Secret z = true := by cases z <;> first | rfl | exact h.elim
theorem part_secret {z : Table F.rings} (h : PartDom z) : Secret z = true := by cases z <;> first | rfl | exact h.elim
theorem Joins.still {s s' t t'} (h : Joins L hs nt log f s t) {f'} (n : Near s' t') (e : Still s s' t t') (b : t'.2.2 = f') : Joins L hs nt log f' s' t' :=
  ⟨n, b, e.rows ▸ h.rows.other row_inside fun y d => e.cells y (row_secret d), e.parts ▸ h.parts.other part_inside fun y d => e.cells y (part_secret d)⟩
section
variable {β γ β' γ' : Type} {Rel : β → γ → Prop} {Rel' : β' → γ' → Prop}
theorem Along.bind {x y} (a : Along L hs nt log f x y Rel) {g : β → First.Code F _ (Tall F C C') β'} {g' : γ → Above X γ'}
    (b : ∀ u v, Rel u v → Along L hs nt log f (g u) (g' v) Rel') : Along L hs nt log f (x >>= g) (y >>= g') Rel' := fun s t h => by
  rw [lawWith_seq, lawWith_seq]
  exact coupled_seq (a s t h) fun u v e => b _ _ e.1 _ _ e.2
theorem Along.seq {x y} (a : Along L hs nt log f x y (Eq (α := β))) {g : β → First.Code F _ (Tall F C C') β'} {g' : β → Above X γ'}
    (b : ∀ u, Along L hs nt log f (g u) (g' u) Rel') : Along L hs nt log f (x >>= g) (y >>= g') Rel' := a.bind fun u _ e => e ▸ b u
theorem Along.pure {u v} (e : Rel u v) : Along L hs nt log f (pure u) (pure v) Rel := fun _ _ h => .pure ⟨e, h⟩
theorem Along.code (y : Above X β) (hy : y.Calls secret 0) (o : y.Calls (Sum.elim Sum.isLeft fun _ => false) 0) :
    Along L hs nt log f (lifted tallCall y) y Eq := fun _ t h =>
  (coupled_code y hy h.near (walk_leaves o (SeedEngine.Keyed.Proof.Ends.triv y) t.2.2)).mono
    (fun _ _ e => ⟨e.1, h.still e.2.1 e.2.2.1 (e.2.2.2.2.trans h.below)⟩) le_rfl le_rfl
end
variable (k : Facts X hs nt)
include k
/-- A row and the table that it stands for. -/
theorem along_row (clean : ¬ Clash L log) {r z} (l : RowLink L hs log r z) (φ : Row (Seated F.rings F.Dg) r → z.Val) (hφ : ∀ v, rowConv r v z = some (φ v))
    (law : (rowLaw _ r).map φ = z.law) : Along L hs nt log f (φ <$> row r) (look z) Eq := by
  rintro ⟨T, TH, TD, TR, v⟩ ⟨T', TH', v'⟩ h
  rw [lawWith_map, lawWith_call, look, lawWith_call, leftH, rightH, coded, coded, tall, wide, under_inl, under_inl, under_inl, under_inr, under_inr]
  simp only [PMF.map_comp]
  refine Coupled.map ((h.rows.read row_inside (k.row_one clean) k.row_one' l φ hφ law).mono (fun a b e => ⟨e.1.symm, ⟨fun y m => ?_, h.near.outer,
    h.near.below⟩, h.below, e.2.1, h.parts.other part_inside fun y d => e.2.2 y ?_⟩) le_rfl le_rfl)
  · exact (h.near.shared y m).trans (e.2.2 y (by rintro rfl; rw [row_secret (row_inside _ _ l)] at m; cases m)).symm
  · rintro rfl; have := row_inside _ _ l; cases y <;> first | exact d | exact this
/-- A cell of a pool and the table that it stands for. -/
theorem along_part {r z} (l : PartLink nt r z) (φ : Part F r → z.Val) (hφ : ∀ v, partConv X nt r v z = some (φ v))
    (law : (unif _).map φ = z.law) : Along L hs nt log f (part r) (look z) fun a b => b = φ a := by
  rintro ⟨T, TH, TD, TR, v⟩ ⟨T', TH', v'⟩ h
  rw [lawWith_call, look, lawWith_call, leftH, rightH, coded, coded, tall, under_inl, under_inl, under_inr, under_inr]
  simp only [PMF.map_comp]
  refine Coupled.map ((h.parts.read part_inside k.part_one part_one' (ν := fun z => unif (Part F z)) l φ hφ law).mono (fun a b e => ⟨e.1, ⟨fun y m => ?_,
    h.near.outer, h.near.below⟩, h.below, h.rows.other row_inside fun y d => e.2.2 y ?_, e.2.1⟩) le_rfl le_rfl)
  · exact (h.near.shared y m).trans (e.2.2 y (by rintro rfl; rw [part_secret (part_inside _ _ l)] at m; cases m)).symm
  · rintro rfl; have := part_inside _ _ l; cases y <;> first | exact d | exact this

end MoulinCores.Run.First.Keyed
