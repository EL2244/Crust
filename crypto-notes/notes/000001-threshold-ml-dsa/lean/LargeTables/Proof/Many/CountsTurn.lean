import LargeTables.Proof.Many.Engine
import LargeTables.Proof.Join.Calls

/-! # The calls of one move of a run -/
noncomputable section
namespace LargeTables.Run.Several
open Common Common.KeyOnly Finset Function Classical LargeTables.Setting Frame Calls
open MoulinCores (Costs costs_iff)
open LargeTables.Signer.Counting (Short act_kept)
open MoulinTables (Shares)
open MoulinTables.Run.Local (leaves_bind leaves_map leaves_map' leaves_seq leaves_ite leaves_via)

theorem leaves_serve {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {x : Prog Q R α} (hx : Leaves P x)
    (h : (c : Q) → σ → Prog Q' R' (R c × σ)) (s : σ) : Leaves (P ·.1) (x.serve h s) := by
  induction x generalizing s with
  | ret a => exact hx
  | draw l k ih => exact fun b => ih b (hx b) s
  | ask c k ih => exact leaves_seq (h c s) fun r => ih r.1 (hx r.1) r.2
theorem costs_off {Q α : Type} {R : Q → Type} {c c₀ c₁ : Q → ℕ} (e : ∀ x, c₀ x = 0 → c x ≤ c₁ x) {x : Prog Q R α} {n : ℕ} (h₀ : Costs c₀ x 0) (h₁ : Costs c₁ x n) :
    Costs c x n := by
  induction x generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h₀ b hb) (h₁ b hb)
  | ask z k ih =>
    have l := e z (Nat.le_zero.1 h₀.1)
    exact ⟨l.trans h₁.1, fun r => (ih r ((h₀.2 r).le (Nat.sub_le ..)) (h₁.2 r)).le (Nat.sub_le_sub_left l _)⟩
variable {p : Profile}
theorem step_kept (C : Finset p.Party) (Q j : ℕ) (x : Call p) {B : Book p} (i : Short B) :
    Costs (Sum.elim (fun _ => j) fun _ => 0) (Book.step C Q x B) (544 * j) ∧ Leaves (Short ·.2) (Book.step C Q x B) := by
  unfold Book.step
  split
  · exact act_kept (j := j) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => Nat.zero_le _) (by omega) _ x i
  · split
    · split_ifs; exacts [⟨trivial, i⟩, ⟨Costs.map (Costs.call (x := Sum.inr Ask.key) (Nat.zero_le _)), leaves_map _ fun _ => i⟩]
    · exact ⟨trivial, i⟩
theorem still_short (C : Finset p.Party) (Q : ℕ) (x : Call p) {B : Book p} (i : Short B) : Short (Wire.still C Q B x) := by
  have := (step_kept C Q 0 x i).2
  unfold Wire.still
  split
  · rename_i r e; rw [e] at this; exact this
  · exact i
theorem fold_short (C : Finset p.Party) (Q : ℕ) (l : p.Party) (items : List MoulinTables.Item) {B : Book p} (i : Short B) :
    Short (items.foldl (fun B y => Wire.still C Q B (.hold l y)) B) := by
  induction items generalizing B with
  | nil => exact i
  | cons y t ih => exact ih (still_short C Q _ i)

section
variable {R : Wire.Rings p} {X : Type} {Y : X → Type} {c : X ⊕ Wire.Table R → ℕ} (hc : ∀ z, c (.inr z) = 0) {j : ℕ} {hashed : Bytes → Wire.With R X Y Out}
  (hh : ∀ z, Costs c (hashed z) j) (W : Wire.Desk R) (i : Short W.book) (C : Finset p.Party) (Q : ℕ)
include hh i
theorem booked_kept (x : Call p) : Costs c (W.booked C Q hashed x) (544 * j) ∧ Leaves (Short ·.2.book) (W.booked C Q hashed x) := by
  refine ⟨Costs.map (Costs.serve (fun z T => ?_) (step_kept C Q j x i).1 _), leaves_map' (leaves_serve (step_kept C Q j x i).2 _ _) fun _ h => h⟩
  rcases z with z | z
  · exact (hh z).map
  · cases z <;> first | trivial | exact Costs.sample _ _
include hc
theorem move_kept (ν) (x : Wire.Move R) : Costs c (W.move C Q hashed ν x) (544 * j) ∧ Leaves (Short ·.2.book) (W.move C Q hashed ν x) := by
  have z {α : Type} {y : Wire.With R X Y α} (h : Costs c y 0) : Costs c y (544 * j) := h.le (Nat.zero_le _)
  cases x with
  | hash z' => exact ⟨z (look0 hc _).map, leaves_map _ fun _ => i⟩
  | commit l a =>
    refine ⟨z (ite0 (bind0 (Costs.sample _ 0) fun _ => (send0 hc ..).map)), leaves_ite (leaves_seq _ fun _ => leaves_map _ fun _ => ?_) i⟩
    show Short (if _ then _ else _); split_ifs <;> exact i
  | release l n d k π =>
    simp only [Wire.Desk.move]
    cases W.book.next l n d k with
    | none => exact ⟨trivial, i⟩
    | some o =>
      simp only [Option.elim]
      have s := still_short C Q (.release l n d k) i
      generalize Wire.still C Q W.book (.release l n d k) = b at s
      constructor
      · split_ifs
        · exact z (bind0 (holds0 hc ..) fun _ => ite0 (send0 hc ..).map)
        · exact z (bind0 trivial fun _ => ite0 (send0 hc ..).map)
      · split_ifs
        all_goals
          refine leaves_seq _ fun ok => ?_
          by_cases h : ok
          · rw [if_pos h]
            generalize (W.mine l).send (X := X) (Y := Y) C l o.chals W.matrix 0 (.release o.view) = y
            exact leaves_map y fun _ => s
          · rw [if_neg h, Signer.Counting.leaves_pure]; dsimp only; exact i
  | «show» l n m k =>
    simp only [Wire.Desk.move]
    cases W.shown l n m with
    | none => exact ⟨trivial, i⟩
    | some o =>
      refine ⟨z (end0 (look0 hc _)), leaves_seq _ fun _ => ?_⟩
      show Short (Wire.Desk.book (Prod.snd (if _ then _ else _)))
      split_ifs; exacts [i.leave _ _ _, i]
  | late x =>
    cases x
    case plus κ l n => exact booked_kept hh W i C Q (.plus κ l n)
    case list l y =>
      have b := booked_kept hh W i C Q (.list l y)
      exact ⟨b.1.bind (b := 0) (fun _ => ite0 (send0 hc ..).map) le_rfl, leaves_bind b.2 fun r h => leaves_ite (leaves_map _ fun _ => h) h⟩
    case number l n t =>
      have b := booked_kept hh W i C Q (.number l n t)
      refine ⟨b.1.bind (b := 0) (fun _ => Signer.Counting.elim_of (P := (Costs c · 0)) trivial fun _ => (send0 hc ..).map) le_rfl, leaves_bind b.2 fun r h => ?_⟩
      exact Signer.Counting.elim_of (P := Leaves _) h fun _ => leaves_map _ fun _ => h
    case take l a w => refine ⟨trivial, ?_⟩; show Short (Wire.Desk.book (if _ then _ else _)); split_ifs; exacts [still_short C Q _ i, i]
    case close | spend | restart => exact ⟨trivial, still_short C Q _ i⟩
    all_goals exact ⟨trivial, i⟩
end

variable {F : Frame p} (C C' : Finset p.Party) (N : ℕ) {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F Q A Z β B)
/-- The cost of a move. -/
def own (dr st w j : ℕ) (en : Z → ℕ) : F.Turn Z → ℕ
  | .draw _ => dr | .start .. => st | .collect .. | .weights _ => w | .move (.hash _) => 0 | .move _ => 544 * j | .engine z => en z | _ => 0
theorem turn_kept {c : ((Q ⊕ Bytes) ⊕ F.Table) ⊕ Wire.Table F.rings → ℕ} {dr st w j : ℕ} {en : Z → ℕ} (hc : ∀ z, c (.inr z) = 0)
    (hh : ∀ z, c (.inl (.inl (.inr z))) ≤ j) (hm : ∀ l a b y, c (.inl (.inr (.mac l a b y))) = 0) (hw : ∀ g, c (.inl (.inr (.weights g))) ≤ w)
    (draw : ∀ l, Costs c (port (E.draw l)) dr) (start : ∀ l x a, Costs c (port (E.start l x a)) st) (result : ∀ l n, Costs c (port (E.result l n)) 0)
    (pass : ∀ z, Costs c (port (E.pass z)) (en z)) (M u last ν) (x : F.Turn Z) (s : F.Home) (i : Short s.desk.book) :
    Costs c (turn C C' N E none M u last ν x s) (own dr st w j en x) ∧ Leaves (Short ·.2.desk.book) (turn C C' N E none M u last ν x s) := by
  have mac (l a b y) : Costs c (look (Q := Q) (A := A) (.mac l a b y)) 0 := Costs.call (hm ..).le
  have list (s : F.Home) (i : Short s.desk.book) (l y o₁ o₂ v) : Costs c (s.list (Q := Q) (A := A) C l y o₁ o₂ v) 0 ∧
      Leaves (Short ·.2.desk.book) (s.list (Q := Q) (A := A) C l y o₁ o₂ v) := ⟨end0 (each0 fun _ => ite0 (mac ..)), leaves_seq _ fun _ => i⟩
  cases x with
  | key | share | matrix => exact ⟨trivial, i⟩
  | draw l => refine ⟨(draw l).map, leaves_map _ fun g => ?_⟩; dsimp only; split_ifs <;> exact i
  | start l x =>
    have one (a) (next : F.Stage) : Leaves (fun r : _ × F.Home => Short r.2.desk.book) (port (E.start l x a) >>= fun b => (pure (b, if b.isSome then
        { s.at l next with runs := put (G := F.setting) s.runs l (s.salts l) (some x.1) } else s) : F.Code Q A _)) :=
      leaves_seq _ fun b => by show Short (Wire.Desk.book (Home.desk (if _ then _ else _))); split_ifs <;> exact i
    simp only [turn, Option.isSome_none, Bool.false_eq_true, false_and, if_false]
    split
    · split
      · exact ⟨(Costs.sample _ 0).bind (fun _ => (start ..).bind (b := 0) (fun _ => trivial) le_rfl) (by simp [own]), leaves_seq _ fun a => one a _⟩
      · exact ⟨(start ..).bind (b := 0) (fun _ => trivial) le_rfl, one _ _⟩
    · exact ⟨trivial, i⟩
  | collect l n =>
    simp only [turn]
    cases s.runs l n with
    | none => exact ⟨trivial, i⟩
    | some o =>
      refine ⟨(result l n).bind (b := w) (fun r => ?_) (by simp [own]), leaves_seq _ fun r => ?_⟩ <;> split
      · exact (list s i ..).1.le (Nat.zero_le _)
      · exact (Costs.call (hw _)).bind (fun _ => (list s i ..).1) le_rfl
      · trivial
      · trivial
      · exact (list s i ..).2
      · exact leaves_seq _ fun _ => (list s i ..).2
      · exact fold_short C N l _ i
      · exact i
  | take l a y =>
    simp only [turn]
    split
    · refine ⟨bind0 (each0 fun _ => ite0 (mac ..)) fun _ => ?_, leaves_seq _ fun _ => ?_⟩
      · exact else0 (else0 (Costs.ite (ite0 (list { s with seeded := True } i ..).1) (ite0 (list s i ..).1)))
      · exact leaves_ite i (leaves_ite i (leaves_ite (leaves_ite (list { s with seeded := True } i ..).2 i) (leaves_ite (list s i ..).2 i)))
    · exact ⟨trivial, i⟩
  | weights g => exact ⟨(Costs.call (hw g)).map, leaves_map _ fun _ => i⟩
  | engine z => exact ⟨(pass z).map, leaves_map _ fun _ => i⟩
  | move x =>
    have m := move_kept (c := c) hc (j := j) (hashed := hashed (F := F) (A := A)) (fun z => Costs.call (hh z)) s.desk i C N ν x
    have m' := And.intro (m.1.map (f := fun r => (r.1, { s with desk := r.2 }))) (leaves_map' (P := fun r : _ × F.Home => Short r.2.desk.book)
      (f := fun r => (r.1, { s with desk := r.2 })) m.2 fun _ h => h)
    cases x with
    | hash z => exact ⟨(look0 hc _).map.map, m'.2⟩
    | late y => cases y <;> first | exact m' | exact ⟨(Costs.sample _ _).map, leaves_map _ fun _ => i⟩
    | _ => exact m'

end LargeTables.Run.Several
