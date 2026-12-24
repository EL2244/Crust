import Refine.Stateless.Statement.Messages
/-! # The equations of the replies of steps 7 and 8 -/
noncomputable section
namespace Refine.Stateless.Setting
open Common Rust _root_.Stateless _root_.Stateless.Sessions Classical
open _root_.Nunatak (dither)

variable (L : Setting)
theorem answer7_nil (o : List Item) : L.answer7 [] o = ([], [], o) := rfl
section Seven
variable {e : Entry} (l : List Entry) {o : List Item}
theorem answer7_skip (h : e.i.1 ∈ o.map (·.1)) : L.answer7 (e :: l) o = L.answer7 l o := by
  show (if e.i.1 ∈ o.map (·.1) then L.answer7 l o else _) = _
  rw [if_pos h]
theorem answer7_pass (h : e.i.1 ∉ o.map (·.1)) (hp : PassesLow L.t (L.c e.i) (L.w1 e.i) (L.seen e.i e.claim).low) :
    L.answer7 (e :: l) o =
      (2 :: (L.shows e.i lows ++ L.shows e.i highs) ++ (L.answer7 l (e.i :: o)).1, (L.answer7 l (e.i :: o)).2) := by
  show (if e.i.1 ∈ o.map (·.1) then L.answer7 l o else
    if PassesLow L.t (L.c e.i) (L.w1 e.i) (L.seen e.i e.claim).low then _ else _) = _
  rw [if_neg h, if_pos hp]
theorem answer7_fail (h : e.i.1 ∉ o.map (·.1)) (hp : ¬ PassesLow L.t (L.c e.i) (L.w1 e.i) (L.seen e.i e.claim).low) :
    L.answer7 (e :: l) o = ((firstOut InLowWindow fun p => L.seen e.i e.claim (.inr p)).elim (1 :: L.shows e.i lows)
        (fun p => 0 :: p.castLE (by norm_num) :: L.shows e.i [.inr p]) ++ (L.answer7 l o).1,
      failed e.i ++ (L.answer7 l o).2.1, (L.answer7 l o).2.2) := by
  show (if e.i.1 ∈ o.map (·.1) then L.answer7 l o else
    if PassesLow L.t (L.c e.i) (L.w1 e.i) (L.seen e.i e.claim).low then _ else _) = _
  rw [if_neg h, if_neg hp]
  generalize (firstOut InLowWindow fun p => L.seen e.i e.claim (.inr p)) = y
  cases y <;> rfl
end Seven
theorem answer8_nil (es : List Entry) (free : Bool) : L.answer8 es [] free = ([], []) := rfl
/-- The facts on the attempts of ν that did not open. -/
def lowFacts (es : List Entry) (ν : Index) : List Told :=
  (es.filter fun e => e.i.1 = ν ∧ (e.test matches .window | .low)).flatMap fun e => failed e.i
section Eight
variable {es : List Entry} {ν : Index} (l : List Index) (free : Bool)
theorem answer8_none (h : (es.find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys) = none) : L.answer8 es (ν :: l) free =
    (0 :: (L.answer8 es l (free && decide ((ν, 1023) ∈ L.items))).1,
      lowFacts es ν ++ (L.answer8 es l (free && decide ((ν, 1023) ∈ L.items))).2) := by
  show answer8.match_6 _ (es.find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys) _ _ = _
  rw [h]; rfl
theorem answer8_fails {e : Entry} (h : (es.find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys) = some e) {p : Fin 5}
    (hp : (firstOut InResponseWindow fun p => L.seen e.i e.claim (.inl p)) = some p) : L.answer8 es (ν :: l) free =
    (1 :: (le 4 e.i.2 ++ p.castLE (by norm_num) :: L.shows e.i [.inl p]) ++ (L.answer8 es l free).1,
      lowFacts es ν ++ .high ν :: (L.answer8 es l free).2) := by
  show answer8.match_6 _ (es.find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys) _ _ = _
  rw [h]
  dsimp only
  rw [hp]; rfl
theorem answer8_passes {e : Entry} (h : (es.find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys) = some e)
    (hp : (firstOut InResponseWindow fun p => L.seen e.i e.claim (.inl p)) = none) : L.answer8 es (ν :: l) free =
    ((if free then 2 :: (le 4 e.i.2 ++ L.shows e.i highs ++ bitPack 3 (fun k => (dither (L.X ν L.other) k).val) ++
      bitPack 8 fun k => ((L.P e.i L.other).1 k).val) else [0]) ++ (L.answer8 es l false).1,
      lowFacts es ν ++ (L.answer8 es l false).2) := by
  show answer8.match_6 _ (es.find? fun e => e.i.1 = ν ∧ e.claim.ps = respPolys) _ _ = _
  rw [h]
  dsimp only
  rw [hp]; rfl
end Eight

end Refine.Stateless.Setting
