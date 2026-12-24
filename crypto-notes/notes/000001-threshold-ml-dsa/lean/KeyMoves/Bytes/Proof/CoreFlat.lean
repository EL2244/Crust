import KeyMoves.Bytes.Proof.CoreFlatSteps
import KeyMoves.Bytes.Proof.CoreFlatMove

/-! # Static counts: no draws, the calls ahead of an act, and what the translator spends -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical

section
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q R α}
theorem noDraw_via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, NoDraw (g x)) (h : NoDraw p) : NoDraw (p.via g) := by
  induction p with
  | ret a => trivial
  | draw => exact h
  | ask x k ih => exact noDraw_bind (hg x) fun r => ih r (h r)
theorem noDraw_serve {g : (x : Q) → σ → Prog Q' R' (R x × σ)} (hg : ∀ x s, NoDraw (g x s)) (h : NoDraw p) (s : σ) : NoDraw (p.serve g s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw => exact h
  | ask x k ih => exact noDraw_bind (hg x s) fun r => ih r.1 (h r.1) r.2
theorem noDraw_call (x : Q) : NoDraw (call x : Prog Q R (R x)) := fun _ => trivial
end
variable {T : Sorts} {F : Frame T} (G : Scene F) (C : Picks (On T)) (i : Bool)

theorem world_noDraw (P : Public) (m z) : NoDraw (world (midB (F := F) C i P) m z) := by
  cases m
  case act x ev =>
    simp only [world]; split
    exacts [noDraw_map _ (still_midB ..).out, trivial]
  case str o => cases o <;> first | trivial | exact fun _ => trivial
  case check => exact noDraw_map _ (still_signed ..).out
  all_goals exact fun _ => trivial
theorem toldB_noDraw (m z) : NoDraw (toldB G C i m z) := by
  have lift {α : Type} {p : Prog (Call F) Call.Ans α} (h : NoDraw p) : NoDraw (lift p) := noDraw_via (fun _ => noDraw_call _) h
  cases m
  case act x ev =>
    simp only [toldB, told]; split
    exacts [noDraw_bind (lift (ahead_flat ..).noDraw) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (lift (world_noDraw C i _ _ _)) fun _ =>
      noDraw_bind (noDraw_call _) fun _ => trivial, lift (world_noDraw C i _ _ _)]
  all_goals exact lift (world_noDraw C i _ _ _)
theorem hostT_noDraw (x z) : NoDraw (hostT G C i x z) :=
  noDraw_map _ (noDraw_map _ (noDraw_map _ (Plain.ite _ (plain_idealStep ..) ((plain_step ..).map _))))

theorem mark_none : Mark (T := T) fun _ => false := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
theorem move_price (m v) : Flat (fun _ => True) Beg.cost (Tr.move G m v) (Move.weight m) := by
  have := move_flat (κ := 1) (w := 0) G mark_none (fun _ _ => le_rfl) (fun _ _ _ => rfl) m v
  rw [show price (T := T) (fun _ => false) 1 = Beg.cost from funext fun c => by cases c <;> simp [price, Beg.cost]] at this
  exact this.mono (by cases m <;> simp [marked])
theorem move_noDraw (m v) : NoDraw (Tr.move G m v) := (move_price G m v).noDraw
theorem move_spent (m v) : (Tr.move G m v).Spent Beg.cost (Move.weight m) := (move_price G m v).spent
theorem move_marks {o : Act (On T) → Bool} (ho : Mark o) {w : ℕ} (hw : ∀ a e, (o (.weights a e)).toNat ≤ w) (ha : ∀ (b : Book F) s x, o (b.act G s x) = o x)
    (m v) : (Tr.move G m v).Calls (Beg.marks o) (marked o w m) :=
  ((move_flat (κ := 0) G ho hw ha m v).calls fun c _ => by cases c <;> simp [price, Beg.marks]).mono (by simp)
theorem move_coin (m v) : (Tr.move G m v).Calls (Beg.marks Act.opensCoin) (Move.marks Act.opensCoin m).toNat :=
  (move_marks G ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (w := 0) (fun _ _ => le_rfl)
    (fun _ _ x => by cases x <;> rfl) m v).mono (by cases m <;> exact le_rfl)
theorem move_weighs (m v) : (Tr.move G m v).Calls (Beg.marks Act.weighs) (Move.weighs m).toNat :=
  (move_marks G ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (w := 1) (fun _ _ => le_rfl)
    (fun _ _ x => by cases x <;> rfl) m v).mono (by cases m <;> exact le_rfl)
theorem move_tests (m v) : (Tr.move G m v).Calls (Beg.marks Act.tests) (Move.marks Act.tests m).toNat :=
  (move_marks G ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (w := 0) (fun _ _ => le_rfl)
    (fun _ _ x => by cases x <;> rfl) m v).mono (by cases m <;> exact le_rfl)

theorem namerHost_noDraw (c u) : NoDraw (namer G c u) := by
  have fresh (u : Store F) (σ) : NoDraw (u.fresh σ) := noDraw_map _ (noDraw_call _)
  rcases c with c | f; swap; · trivial
  cases c
  case kem a =>
    cases a <;> simp only [namer, Store.answer]
    · split
      exacts [trivial, noDraw_bind (fresh _ _) fun _ => noDraw_bind (fresh _ _) fun _ => trivial]
    · trivial
  case opens | check => trivial
  case sign => exact noDraw_map _ (noDraw_call _)
  all_goals
    simp only [namer, Store.answer]
    repeat' first | trivial | exact noDraw_map _ (fresh _ _) | exact noDraw_map _ (noDraw_call _) | split
theorem desk_noDraw (c e) : NoDraw (desk G c e) := by
  rcases c with x | σ | _
  · exact noDraw_map _ (noDraw_call _)
  · cases σ <;> first | trivial | exact noDraw_map _ (noDraw_call _)
  · trivial
theorem onBytes_noDraw (m z) : NoDraw (onBytes G (toldB G C i) m z) := by
  unfold onBytes; exact noDraw_map _ (noDraw_serve (namerHost_noDraw G) (toldB_noDraw G C i m z.1) z.2)
theorem outer_noDraw (c z) : NoDraw (outer (F := F) (hostT G C i) c z) := by
  rcases c with x | σ
  exacts [noDraw_via (fun _ => noDraw_call _) (hostT_noDraw G C i x z), noDraw_map _ (noDraw_call _)]
theorem innerHost_noDraw (c y) : NoDraw (inner G (hostT G C i) c y) := by
  unfold inner; exact noDraw_map _ (noDraw_serve (outer_noDraw G C i) (desk_noDraw G c y.1) y.2)
theorem onTable_noDraw (m z) : NoDraw (onTable G (hostT G C i) (Tr.move G) m z) := by
  unfold onTable; exact noDraw_map _ (noDraw_serve (innerHost_noDraw G C i) (move_noDraw G m z.1) z.2)
theorem byteRun_noDraw {α : Type} {A : Prog (@Move T) (fun _ => @Answer T) α} (hA : NoDraw A) : NoDraw (byteRun G C i A) := by
  unfold byteRun; exact noDraw_serve (onBytes_noDraw G C i) hA _
theorem tableRun_noDraw {α : Type} {A : Prog (@Move T) (fun _ => @Answer T) α} (hA : NoDraw A) : NoDraw (tableRun G C i A) := by
  unfold tableRun; exact noDraw_serve (onTable_noDraw G C i) hA _

end KeyMoves.Bytes
