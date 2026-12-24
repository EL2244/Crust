import MoulinCores.Proof.Engine.KeyedFirst.TablesWays

/-! # First kind on keys: rows of pads and cells of pools -/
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

section Sheets
variable {R : Rings p} {D : Type}
variable (p D) in
/-- A row of values under keys: the pads of a round, the hand pads of an item, or the keys of an answer. -/
inductive Sheet | round (u : Use) (c : p.Crew) (d : D) | hand (c : p.Crew) (pool batch : Option D) (y : Lot) | own (d : D)
variable (p) in
/-- The places in a row. -/
abbrev Seat := Sym2 p.Party ⊕ p.Party × p.Party ⊕ p.Party
variable (R) in
abbrev Sheet.Val : Sheet p D → Type
  | round .top .. => Place × Fin R.digits → R.Digit | round (.stage _) .. => Vec 6 Fq × Fp × (p.Party → Tag R) | round .open .. => Twin R
  | round .answer .. => (p.Party → R.Λ .mask) × (p.Party → R.Λ .pass) × Vec 5 Fq | hand _ _ _ y => y.Msg R | own _ => Twin R
variable (R D) in
/-- The value at a place of a row. -/
def Seated (z : Seat p × Sheet p D) : Type := z.2.Val R
instance : (r : Sheet p D) → Fintype (r.Val R)
  | .round .top .. | .round (.stage _) .. | .round .open .. | .round .answer .. | .hand _ _ _ (.pool _) | .hand _ _ _ (.kit _)
  | .hand _ _ _ (.nonce _) | .own _ => inferInstance
instance : (r : Sheet p D) → Nonempty (r.Val R)
  | .round .top .. | .round (.stage _) .. | .round .open .. | .round .answer .. | .hand .. | .own _ => ⟨0⟩
instance (z : Seat p × Sheet p D) : Fintype (Seated R D z) := inferInstanceAs (Fintype (z.2.Val R))
instance (z : Seat p × Sheet p D) : Nonempty (Seated R D z) := inferInstanceAs (Nonempty (z.2.Val R))
/-- The place and the row of a value. -/
def seat : Pad p D → Seat p × Sheet p D
  | .round a u c d => (.inl a, .round u c d) | .hand j l c g g' y => (.inr (.inl (j, l)), .hand c g g' y) | .own j d => (.inr (.inr j), .own d)
theorem seat_inj : Injective (seat : Pad p D → _) := by
  rintro (_ | _ | _) (_ | _ | _) h <;> simp only [seat, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Sheet.round.injEq, Sheet.hand.injEq, Sheet.own.injEq,
    reduceCtorEq, and_false] at h <;> simp_all
def unseat : (z : Pad p D) → Seated R D (seat z) ≃ z.Val R
  | .round _ .top .. | .round _ (.stage _) .. | .round _ .open .. | .round _ .answer .. | .hand .. | .own .. => .refl _
/-- The use of the pads under a label. -/
def use : Label R → Use | .top .. => .top | .stage _ s _ => .stage s | .open .. => .open | .answer .. => .answer
/-- The pads of a label, from their row. -/
def padRow (c : p.Crew) (d : D) : (l : Label R) → Row (Seated R D) (.round (use l) c d) → Sym2 p.Party → l.Msg
  | .top .., ρ, a | .stage .., ρ, a | .open .., ρ, a | .answer .., ρ, a => ρ (.inl a)
/-- The row of the hand pads of a lot. -/
def handSheet (c : p.Crew) (g : ℕ → Option D) (n : ℕ) : Lot → Sheet p D
  | .pool _ => .hand c (g n) none (.pool 0) | .kit κ => .hand c (g n) none (.kit (0, κ.2)) | .nonce m => .hand c (g n) (g m.1) (.nonce (0, m.2))
/-- The hand pads of a lot, from their row. -/
def handRow (c : p.Crew) (g : ℕ → Option D) (n : ℕ) : (y : Lot) → Row (Seated R D) (handSheet c g n y) → p.Party → p.Party → y.Msg R
  | .pool _, ρ, i, j | .kit _, ρ, i, j | .nonce _, ρ, i, j => ρ (.inr (.inl (i, j)))
end Sheets
variable (F) in
/-- The hidden piece of the blinds of a pool, or of the screens and factors of a kit. -/
def Part : Option F.Index × F.Dg → Type | (none, _) => Twin F.rings | (some _, _) => Twin F.rings × (p.Party → Twin F.rings)
instance : (z : Option F.Index × F.Dg) → Fintype (Part F z)
  | (none, _) => inferInstanceAs (Fintype (F.L × F.K.Λ)) | (some _, _) => inferInstanceAs (Fintype ((F.L × F.K.Λ) × (p.Party → F.L × F.K.Λ)))
instance : (z : Option F.Index × F.Dg) → Nonempty (Part F z)
  | (none, _) => ⟨(0 : F.L × F.K.Λ)⟩ | (some _, _) => ⟨(0 : (F.L × F.K.Λ) × (p.Party → F.L × F.K.Λ))⟩
variable (F C C') in
/-- The answers to calls of the functionality and of rows. -/
abbrev Wide : (F.setting C C').Both ⊕ Sheet p F.Dg → Type := Two (Both.Ans _) (Row (Seated F.rings F.Dg))
variable (F C C') in
/-- The same, with cells of pools. -/
abbrev Tall : ((F.setting C C').Both ⊕ Sheet p F.Dg) ⊕ Option F.Index × F.Dg → Type := Two (Wide F C C') (Part F)
/-- A call from code. -/
abbrev cell {Q : Type} {A : Q → Type} (c : Q) : First.Code F Q A (A c) := call (R := Two (Two A fun _ => Out) Table.Val) (.inl (.inl c))
@[inherit_doc cell] abbrev row (r : Sheet p F.Dg) : First.Code F _ (Tall F C C') (Row (Seated F.rings F.Dg) r) := cell (A := Tall F C C') (.inl (.inr r))
@[inherit_doc cell] abbrev part (z : Option F.Index × F.Dg) : First.Code F _ (Tall F C C') (Part F z) := cell (A := Tall F C C') (.inr z)
/-- A value, from its row. -/
def padT (z : Pad p F.Dg) : Prog _ (Tall F C C') (z.Val F.rings) :=
  (fun ρ : Row (Seated F.rings F.Dg) (seat z).2 => unseat z (ρ (seat z).1)) <$> call (R := Tall F C C') (.inl (.inr (seat z).2))
/-- The hidden piece for the blinds of a pool, and for a kit. -/
def blindAt (rid : F.Dg) : First.Code F _ (Tall F C C') (Twin F.rings) := part (none, rid)
@[inherit_doc blindAt] def kitAt (rid : F.Dg) (i : F.Index) : First.Code F _ (Tall F C C') (Twin F.rings × (p.Party → Twin F.rings)) := part (some i, rid)
@[inherit_doc blindAt] def screenAt (rid : F.Dg) (i : ℕ) : First.Code F _ (Tall F C C') (Twin F.rings × (p.Party → Twin F.rings)) :=
  if h : i < F.most then kitAt rid ⟨i, h⟩ else pure 0
/-- The name of a batch. -/
def ridOf (t : Notes F C C') (n : ℕ) : F.Dg := (t.name n).getD (Classical.arbitrary _)
/-- The pieces that `j` reads, with `v` under the hidden seed. -/
def piecesAt (t : Notes F C C') (j : p.Party) (κ : Name) (v : Twin F.rings × Twin F.rings × (p.Party → Twin F.rings)) (U : Sets p.Party p.f) :
    Twin F.rings × Twin F.rings × (p.Party → Twin F.rings) := if j ∈ U.1 then 0 else if U = C' then v else ofKit (knownPool X t κ.1 U) κ.2
def pointsT (u : Full Z) (j : p.Party) (κ : Name) : First.Code F _ (Tall F C C') (Held F.rings) :=
  blindAt (ridOf u.1.2.2 κ.1) >>= fun bl => screenAt (ridOf u.1.2.2 κ.1) κ.2 >>= fun sc => pure (held (piecesAt X u.1.2.2 j κ (bl, sc)) j)
/-- The calls of the functionality, in the game on rows. -/
abbrev tallCall (c : (F.setting C C').Both) : Prog _ (Tall F C C') (Both.Ans _ c) := call (R := Tall F C C') (.inl (.inl c))
/-- The middle game, on rows and cells. -/
def rowed : Way Z _ (Tall F C C') := ⟨tallCall, fun _ _ => pure none, sendOn panel L Z w padT (pointsT X Z), giveOn panel L Z w padT (pointsT X Z)⟩

variable {σ : Type} (h : (c : (F.setting C C').Both) → σ → PMF (Both.Ans _ c × σ))
variable (F) in
/-- The tables for `H` and for the oracles after the message, above a host. -/
def coded {Q σ : Type} {A : Q → Type} (h : (c : Q) → σ → PMF (A c × σ)) := Common.under (Common.under h (keeps fun _ : Bytes => unif Out)) (keeps (Table.law (R := F.rings)))
/-- The table of rows, above a host for the functionality. -/
def wide := Common.under h (keeps (rowLaw (Seated F.rings F.Dg)))
/-- The table of cells of pools, above it. -/
def tall := Common.under (wide h) (keeps fun z => unif (Part F z))
variable {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Caller K B RB (Bytes × Sig))
/-- A value is read from its row. -/
def toRows (c : (F.setting C C').Both ⊕ Pad p F.Dg) : Prog _ (Wide F C C') (Low F C C' c) := (renamed seat unseat c).via byRow
/-- A row of cells is a pool. -/
def asPool (rid : F.Dg) : Row (Part F) rid ≃ F.Pool := Equiv.piOptionEquivProd
theorem cells_coded {Q σ : Type} {A : Q → Type} {g : (c : Q) → σ → PMF (A c × σ)} {S : Q → Prop} (c : Cells g S) :
    Cells (coded F g) (Sum.elim (Sum.elim S fun _ => True) fun _ => True) := (c.below _).below _
theorem seq_fixed {Q σ β γ : Type} {A : Q → Type} {H : (c : Q) → σ → PMF (A c × σ)} {x : Prog Q A β} {s a} (e : lawWith H x s = .pure (a, s))
    (f : β → Prog Q A γ) : lawWith H (x >>= f) s = lawWith H (f a) s := by rw [lawWith_seq, e, PMF.pure_bind]
theorem points_blurs (u j κ) : Blurs (coded F (Common.under (wide h) (keeps (rowLaw (Part F)))))
    ((fun v => held (piecesOf X u.1.2.2 j κ (asPool _ v)) j) <$> cell (A := Two (Wide F C C') (Row (Part F))) (.inr (ridOf u.1.2.2 κ.1)))
    ((pointsT X Z u j κ).via (lower byRow)) := by
  have cells := cells_coded (F := F) ((cells_none (H := wide h)).below (rowLaw (Part F)))
  refine (Blurs.of_idle (cells.idle (.inl (.inl (.inr _))) trivial) fun s r hr => ?_).symm
  have has := (cells.sets (.inl (.inl (.inr _))) s r trivial hr).1
  have e (i) : lawWith (coded F (Common.under (wide h) (keeps (rowLaw (Part F))))) ((part (i, ridOf u.1.2.2 κ.1)).via (lower byRow)) r.2 =
      .pure (r.1 i, r.2) := has.map fun ρ : Row (Part F) _ => ρ i
  rw [pointsT, via_bind]
  refine (seq_fixed (e none) _).trans ?_
  rw [via_bind, screenAt]
  by_cases q : κ.2 < F.most
  · rw [dif_pos q]
    refine (seq_fixed (e (some ⟨_, q⟩)) _).trans (congrArg (fun x => PMF.pure (held x j, r.2)) (funext fun U => ?_))
    simp only [piecesAt, piecesOf, apply_ite (ofKit · κ.2)]
    simp only [ofKit, dif_pos q]; rfl
  · rw [dif_neg q]
    refine congrArg (fun x => PMF.pure (held x j, r.2)) (funext fun U => ?_)
    simp only [piecesAt, piecesOf, apply_ite (ofKit · κ.2)]
    simp only [ofKit, dif_neg q]; rfl
theorem law_play {Q : Type} {A : Q → Type} (g : (c : Q) → σ → PMF (A c × σ)) (W : Way Z Q A) (s : σ) :
    (lawWith g (playBy panel X L opens Z w ν N W show' P) s).map Prod.fst =
      (lawWith (coded F g) (inner panel X L opens Z w ν N W show' P) (fun _ => none, fun _ => none, s)).map Prod.fst := by
  rw [playBy, law_aside, law_aside]; rfl
theorem law_lower {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} (g : (c : Q') → σ → PMF (A' c × σ)) (k : (c : Q) → Prog Q' A' (A c)) (W : Way Z Q A) (s : σ) :
    (lawWith g ((playBy panel X L opens Z w ν N W show' P).via k) s).map Prod.fst =
      (lawWith (coded F g) (inner panel X L opens Z w ν N (W.below k) show' P) (fun _ => none, fun _ => none, s)).map Prod.fst := by
  rw [lawWith_via, law_play, coded, under_raise, under_raise, ← lawWith_via, inner_lower]; rfl
/-- **The middle game, on rows and cells.** -/
theorem closed_law (f : σ) : (lawWith h (closedMid panel X L opens Z w ν N show' P) f).map Prod.fst =
    ((lawWith (coded F (tall h)) (inner panel X L opens Z w ν N (rowed panel X L Z w) show' P)
      (fun _ => none, fun _ => none, fun _ => none, fun _ => none, f)).map Prod.fst).map (Clean L) := by
  let g : (c : ((F.setting C C').Both ⊕ Pad p F.Dg) ⊕ F.Dg) → Prog _ (Two (Wide F C C') (Row (Part F))) (Mid F C C' c) :=
    fun c => (renamed id asPool c).via (raise toRows)
  have a : (lawWith h (closedMid panel X L opens Z w ν N show' P) f).map Prod.fst = (lawWith (Common.under (wide h) (keeps (rowLaw (Part F))))
      ((Clean L <$> playBy panel X L opens Z w ν N (middle panel X L Z w) show' P).via g) (fun _ => none, fun _ => none, f)).map Prod.fst := by
    rw [closedMid, aside_renamed seat_inj unseat, by_rows, law_aside, via_via, lawWith_via, aside_renamed (lab := id) injective_id asPool, law_aside,
      under_raise, ← lawWith_via, via_via]
    congr! 4
    funext z; unfold rowLaw; congr; exact Subsingleton.elim _ _
  have e : (fun z => (call (R := Mid F C C') (.inl (.inr z))).via g) = fun z => (padT z).via byRow := funext fun _ => rfl
  have b := law_aside (fun z => unif (Part F z)) (wide h) (Clean L <$> playBy panel X L opens Z w ν N (rowed panel X L Z w) show' P) (fun _ => none, f)
  rw [by_rows, law_aside] at b
  rw [a, ← law_play, ← law_map, tall, ← b, via_map, via_map, law_map, law_map, law_lower, law_lower]
  refine congrArg _ (Blurs.law (inner_blurs panel X L opens Z w ν N show' P ?_ ?_ (fun key u r j l => ?_) fun key u c j y => ?_) _)
  · rfl
  · rfl
  · dsimp only [Way.below, middle, rowed]
    rw [sendOn_lower, sendOn_lower, e]
    refine sendOn_blurs panel L Z w _ (fun u j κ => ?_) key u r j l
    exact points_blurs X Z h u j κ
  · dsimp only [Way.below, middle, rowed]
    rw [giveOn_lower, giveOn_lower, e]
    refine giveOn_blurs panel L Z w _ (fun u j κ => ?_) key u c j y
    exact points_blurs X Z h u j κ

end MoulinCores.Run.First.Keyed
