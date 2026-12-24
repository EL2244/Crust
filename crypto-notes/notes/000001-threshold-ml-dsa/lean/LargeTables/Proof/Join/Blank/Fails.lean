import LargeTables.Proof.Join.Blank.Plan

/-! # A key that fails its test gives no win on messages -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Stock still Desk)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}

def Shut (B : Book p) : Prop := B.key = none ∧ B.keyed
theorem step_shut {B : Book p} (h : Shut B) (x : LargeTables.Call p) : Book.step C N x B = pure (x.refuse, B) := by
  unfold Book.step; rw [h.1]; cases x <;> first | rfl | exact if_pos h.2
theorem still_shut {B : Book p} (h : Shut B) (x : LargeTables.Call p) : still C N B x = B := by unfold still; rw [step_shut h]; rfl
theorem move_shut {R : Wire.Rings p} {Y : Type} {Y' : Y → Type} (hashed : Bytes → Wire.With R Y Y' Out) {W : Desk R} (h : Shut W.book) (x : Wire.Move R) :
    Lands (fun r => Shut r.2.book) (W.move C N hashed ν x) := by
  have booked (y) : W.booked C N hashed y = pure (y.refuse, W) := by unfold Desk.booked; rw [step_shut h]; rfl
  match x with
  | .hash z => exact .map (.all _ fun _ => h)
  | .commit j a =>
    simp only [Desk.move]; split_ifs
    · exact .after _ fun _ => .map (.all _ fun _ => by unfold Desk.commits; dsimp only; split_ifs <;> exact h)
    · exact h
  | .release j n d k π =>
    simp only [Desk.move]
    cases W.book.next j n d k with
    | none => exact h
    | some o =>
      simp only [Option.elim, still_shut h]
      have k (ok : Prop) {c : Wire.With R Y Y' (Wire.Message R)} : Lands (fun r : Option (Wire.Message R) × Desk R => Shut r.2.book)
          (if ok then (fun u => (some u, W)) <$> c else pure (none, W)) := by
        split_ifs; exacts [.map (.all _ fun _ => h), h]
      split_ifs <;> exact .after _ fun ok => k ok
  | .show j n i k =>
    simp only [Desk.move]
    cases W.shown j n i with
    | none => exact h
    | some v => exact .after _ fun _ => .pure (by split_ifs <;> exact h)
  | .late y => cases y <;> simp only [Desk.move, booked, pure_bind, still_shut h] <;> first | exact h | (split_ifs <;> exact h)
theorem wired_shut (x : Wire.Turn F.rings) {w : Stock F.rings} (h : Shut w.desk.book) : Lands (fun r => Shut r.2.desk.book) (wiredO C C' N ν key x w) := by
  refine Lands.via ?_ _
  have asks (y) : Lands (fun r => Shut r.2.desk.book) (w.asks C N key y) := by unfold Stock.asks; rw [step_shut h]; exact h
  match x with
  | .key => exact asks .key
  | .share y => exact .pure (by rw [if_neg fun e => e.1 h.1]; exact h)
  | .make y => exact .map (asks _)
  | .hold j y =>
    simp only [Wire.turn]; split_ifs
    · exact .after _ fun _ => .pure (by simpa only [still_shut h] using h)
    · exact h
  | .move x => exact .map (move_shut _ h x)
theorem all_shut (l : List (Wire.Turn F.rings)) {w : Stock F.rings} (h : Shut w.desk.book) : Lands (fun r => Shut r.desk.book) (wiredAll C C' N ν key l w) := by
  induction l generalizing w with
  | nil => exact h
  | cons x l ih => exact (wired_shut x h).bind fun _ => ih
theorem right_shut (dealer : Bool) (M : Mode F) (x : Move' F) {u : Right F} (h : Shut u.2.desk.book) :
    Lands (fun r => Shut r.2.2.desk.book) (right C C' N X ν key dealer M x u) := by
  have played {y : Move' F} {w : Stock F.rings} (h : Shut w.desk.book) :
      Lands (fun r : y.Ans × Right F => Shut r.2.2.desk.book) ((fun o => (o.1, o.2, w)) <$> playedO C C' N X M y u.1) := .map (.all _ fun _ => h)
  match x with
  | .key => exact h
  | .share .. | .collect .. => exact (all_shut _ h).bind fun _ => played
  | .take .. => exact .after _ fun _ => .map (all_shut _ h)
  | .draw _ | .start .. | .weights _ | .matrix | .engine _ => exact played h
  | .move y =>
    have k : Lands (fun r : Move'.Ans (F := F) (Turn.move y) × Right F => Shut r.2.2.desk.book) (if u.1.1.desk.book.key = none then
        (fun o => (o.1, o.2, u.2)) <$> playedO C C' N X M (.move y) u.1 else (fun o => (o.1, u.1, o.2)) <$> wiredO C C' N ν key (.move y) u.2) := by
      split_ifs; exacts [played h, .map (wired_shut _ h)]
    rcases y with _ | _ | _ | _ | y
    · exact .map (wired_shut _ h)
    iterate 3 exact k
    cases y <;> first | exact k | exact .map (wired_shut _ h)
theorem fails (bad : ¬ KeyTest key.2) (dealer : Bool) (P : F.Runner) : Lands (fun r => ¬ r) (gameS C C' N X ν key dealer P) := by
  have first : Lands (fun w => Shut w.desk.book) (wiredAll C C' N ν key [.key] ({} : Stock F.rings)) := by
    refine Lands.bind (P := fun r => Shut r.2.desk.book) (Lands.via ?_ _) fun _ h => Lands.pure h
    simp [Wire.turn, Stock.asks, Book.step, vault, Common.call, Prog.serve, Vault.answer, Lands, Functor.map, bind, Prog.bind, sample, bad, Shut, pure]
  refine Lands.bind (P := fun r => Shut r.2.2.desk.book) (first.bind fun w hw => ?_) fun r hr => ?_
  · unfold whole
    refine Lands.keeps (I := fun u : Right F => Shut u.2.desk.book) (fun x u h => ?_) P hw
    cases x with
    | inl z => exact .map (.all _ fun _ => h)
    | inr x => exact right_shut dealer _ x h
  exact .map (.after _ fun _ => .pure fun e => e.1.2.1 hr.1)

end LargeTables.Run.Blank
