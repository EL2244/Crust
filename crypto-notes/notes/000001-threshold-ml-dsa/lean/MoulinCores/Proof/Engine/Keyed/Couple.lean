import MoulinCores.Proof.Engine.Keyed.Rows

/-! # Second kind on keys: tables by digest and tables by label, step by step -/
noncomputable section
namespace MoulinCores.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog Tabled
open MoulinCores.Wire (Label Tested Rings With look Message Table cover secretsOf)
open Run.Frame Frame.Supply
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C') (L : Later K) {B α : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z) (ν : Vec 5 Short → PMF Pair) (N : Counts)

variable (F) in
/-- The tables of pieces and of rows. -/
abbrev Pieces' := Tab fun _ : F.Dg => F.rings.Secrets
variable (F) in
@[inherit_doc Pieces'] abbrev Rows := Tab (Row (Pad.Val (p := p) (D := F.Dg × p.Crew) F.rings))
/-- The states below the two games. -/
abbrev Left := Tab (Table.Val (R := F.rings)) × Tab (fun _ : Bytes => Out) × Pieces' F × Rows F × Below X
@[inherit_doc Left] abbrev Right := Tab (Table.Val (R := F.rings)) × Tab (fun _ : Bytes => Out) × Below X
/-- The hosts below the two games. -/
abbrev left := coded F (tall (passed X))
@[inherit_doc left] abbrev right := coded F (passed X)
/-- The cells of pads and secrets. -/
def Secret : Table F.rings → Bool | .hash _ => false | _ => true
/-- The calls of such cells. -/
def secret {Q : Type} : Q ⊕ Table F.rings → Bool := Sum.elim (fun _ => false) Secret
variable {X}
/-- The two states agree on `H`, on `Hash` and on the functionality. -/
structure Near (s : Left X) (t : Right X) : Prop where
  hash : ∀ z, s.1 (.hash z) = t.1 (.hash z)
  outer : s.2.1 = t.2.1
  below : s.2.2.2.2 = t.2.2
/-- Pieces, rows, pads and secrets have stayed. -/
structure Still (s s' : Left X) (t t' : Right X) : Prop where
  pieces : s'.2.2.1 = s.2.2.1
  rows : s'.2.2.2.1 = s.2.2.2.1
  cells : ∀ z, Secret z → t'.1 z = t.1 z
theorem Still.trans {s s' s'' : Left X} {t t' t'' : Right X} (a : Still s s' t t') (b : Still s' s'' t' t'') : Still s s'' t t'' :=
  ⟨b.pieces.trans a.pieces, b.rows.trans a.rows, fun z h => (b.cells z h).trans (a.cells z h)⟩
/-- The calls of the functionality, in the game on rows. -/
abbrev tallCall (c : (F.setting C C').Both) : Prog _ (Tall F C C') (Both.Ans _ c) := call (R := Tall F C C') (.inl (.inl c))

/-- **Code that reads no pad and no secret runs alike on both sides.** -/
theorem coupled_code {β : Type} {Φ : β → Below X → Prop} (y : F.Code (F.setting C C').Both (Both.Ans _) β) (hy : y.Calls secret 0) {s : Left X} {t : Right X}
    (n : Near s t) (k : Walk X Φ y t.2.2) : Coupled (fun a b => a.1 = b.1 ∧ Near a.2 b.2 ∧ Still s a.2 t b.2 ∧ Φ b.1 b.2.2.2) 1 0
      (lawWith (left X) (lifted tallCall y) s) (lawWith (right X) y t) := by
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
    · show Coupled _ 1 0 ((left X (.inl (.inl (.inl (.inl c)))) _).bind _) ((right X (.inl (.inl c)) _).bind _)
      rw [left, right, coded, coded, tall, under_inl, under_inl, under_inl, under_inl, under_inl, under_inl]
      simp only [PMF.bind_map]
      exact coupled_binds _ fun r hr => next r.1 ⟨h₁, rfl, rfl⟩ ⟨rfl, rfl, fun _ _ => rfl⟩ (k r hr)
    · show Coupled _ 1 0 ((left X (.inl (.inr z)) _).bind _) ((right X (.inl (.inr z)) _).bind _)
      rw [left, right, coded, coded, under_inl, under_inl, under_inr, under_inr]
      simp only [PMF.bind_map]
      exact coupled_binds _ fun r _ => next r.1 ⟨h₁, rfl, rfl⟩ ⟨rfl, rfl, fun _ _ => rfl⟩ (k r.1)
    · obtain ⟨z, rfl⟩ : ∃ y, z = .hash y := by
        rcases z with z | _ | _
        exacts [⟨z, rfl⟩, absurd hy.1 (by simp [secret, Secret]), absurd hy.1 (by simp [secret, Secret])]
      show Coupled _ 1 0 ((left X (.inr (.hash z)) _).bind _) ((right X (.inr (.hash z)) _).bind _)
      rw [left, right, coded, coded, under_inr, under_inr]
      simp only [PMF.bind_map]
      refine coupled_seq (coupled_cell _ _ (e := id) (.refl _) ((h₁ z).symm.trans Option.map_id'.symm)) fun a b ⟨e, g, g'⟩ => ?_
      obtain ⟨a, Ta⟩ := a
      obtain ⟨b, Tb⟩ := b
      obtain rfl : a = b := e
      refine next a ⟨fun y => ?_, rfl, rfl⟩ ⟨rfl, rfl, fun y h => g'.other y (by rintro rfl; cases h)⟩ (k a)
      by_cases q : y = z
      · subst q; exact g.here.trans g'.here.symm
      · exact (g.other _ (by simpa using q)).trans ((h₁ y).trans (g'.other _ (by simpa using q)).symm)
theorem walk_leaves {β : Type} {Φ : β → Prop} {y : F.Code (F.setting C C').Both (Both.Ans _) β} (o : y.Calls (Sum.elim Sum.isLeft fun _ => false) 0)
    (h : Leaves Φ y) (f : Below X) : Walk X (fun a f' => Φ a ∧ f' = f) y f := by
  induction y with
  | ret a => exact ⟨h, rfl⟩
  | draw l k ih => exact fun b _ => ih b (o b) (h b)
  | ask c k ih =>
    rcases c with (c | z) | z
    exacts [absurd o.1 (by simp), fun r => ih r (o.2 r) (h r), fun r => ih r (o.2 r) (h r)]
theorem lifted_self {β : Type} (y : F.Code (F.setting C C').Both (Both.Ans _) β) : lifted call y = y := by
  refine Eq.trans ?_ (via_self y)
  rw [lifted]; congr; funext c; rcases c with (_ | _) | _ <;> rfl

/-! ## The titles under which signers have sent -/
theorem Titled.stays {s s' : F.Home C C'} {l t} (h : Titled s l t) (e : ∀ j n o, s.results j n = some o → s'.results j n = some o) : Titled s' l t := by
  obtain ⟨j, rfl, a, b⟩ := h
  have k {n} (h : digests s j n ≠ none) : digests s' j n = digests s j n := by
    unfold digests at h ⊢
    rcases q : s.results j n with _ | o
    exacts [absurd (by rw [q]; rfl) h, by rw [e j n o q]]
  refine ⟨j, ?_, (k a).symm ▸ a, ?_⟩ <;> rcases l with _ | ⟨_, n, v⟩ | _
  · exact congrArg (·, _) (k a).symm
  · simp only [title, Label.attempt] at a ⊢
    rw [k a]
    by_cases q : n = p.last
    · rw [if_pos q, if_pos q, k (by simpa [q] using b)]
    · rw [if_neg q, if_neg q]
  · simp only [title, Label.attempt] at a ⊢; rw [k a, k b]
  · trivial
  · by_cases q : n = p.last
    · simp only [if_pos q] at b ⊢; exact (k b).symm ▸ b
    · simpa only [if_neg q] using b
  · exact fun q => b ((k b).symm.trans q)
/-- Two titles with one digest or name. -/
def Clash (log : List (Title F.Dg)) : Prop := ∃ t ∈ log, ∃ t' ∈ log, t ≠ t' ∧ (L.digest t = L.digest t' ∨ L.name t = L.name t')
/-- The cells of both sides, for the titles `tl` of the labels in use. -/
structure Seen (tl : Label → Option (Title F.Dg)) (u : St Z) (log : List (Title F.Dg)) (TD : Pieces' F) (TR : Rows F) (T : Tab (Table.Val (R := F.rings))) : Prop where
  fresh : ∀ l, tl l = none → T (.pads l) = none ∧ ∀ a v, l = .release a v → T (.secrets a v) = none ∧ u.1.desk.marks a v = none
  used : ∀ l t, tl l = some t → t ∈ log ∧ Titled u.1 l t ∧ u.2.2.keyed.Nonempty ∧ ∃ o, u.2.2.orders[l.attempt.1]? = some o ∧
    (∃ ρ, TR (use l, L.digest t, o.crew) = some ρ ∧ T (.pads l) = some (asPads _ l ρ)) ∧ ∀ a v, l = .release a v → ∃ x, TD (L.name t) = some x ∧
      T (.secrets a v) = some (x + sums o.crew (pieces L Z w u.2.1 (L.name t))) ∧ u.1.desk.marks a v = some (marks o.crew (pieces L Z w u.2.1 (L.name t)))
  rows : ∀ r, TR r ≠ none → ∃ l t, tl l = some t ∧ r.2.1 = L.digest t
  pieces : ∀ d, TD d ≠ none → ∃ l t, tl l = some t ∧ d = L.name t
variable {L Z w}
theorem Seen.stays {tl u u' log TD TR T T'} (h : Seen L Z w tl u log TD TR T) (s : Stays Z u u') (m : u'.1.desk.marks = u.1.desk.marks)
    (e : ∀ z, Secret z → T' z = T z) : Seen L Z w tl u' log TD TR T' := by
  refine ⟨fun l q => ⟨(e _ rfl).trans (h.fresh l q).1, fun a v r => ⟨(e _ rfl).trans ((h.fresh l q).2 a v r).1, m ▸ ((h.fresh l q).2 a v r).2⟩⟩,
    fun l t q => ?_, h.rows, h.pieces⟩
  obtain ⟨a, b, c, o, d, ⟨ρ, f, g⟩, i⟩ := h.used l t q
  have same : Keyed.pieces L Z w u'.2.1 = Keyed.pieces L Z w u.2.1 := by
    funext d U; simp only [Keyed.pieces, Frame.Supply.known, s.named c]
  refine ⟨a, b.stays s.results, c.mono s.keyed, o, s.orders _ _ d, ⟨ρ, f, (e _ rfl).trans g⟩, fun a v r => ?_⟩
  obtain ⟨x, y, y', y''⟩ := i a v r
  exact ⟨x, y, same ▸ (e _ rfl).trans y', same ▸ m ▸ y''⟩

end MoulinCores.Run.Keyed
