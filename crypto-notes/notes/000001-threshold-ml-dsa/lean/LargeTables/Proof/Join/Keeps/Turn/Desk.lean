import LargeTables.Proof.Join.Keeps.Lands
import LargeTables.Statement.Wire.Game

/-! # Moves after a pass keep the key and the points -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical LargeTables.Wire
open MoulinTables (Shares)
variable {p : Profile} (C : Finset p.Party) (N : ℕ)

theorem Lands.ite {Q α : Type} {R : Q → Type} {P : α → Prop} {t : Prop} {_ : Decidable t} {c c' : Prog Q R α} (h : t → Lands P c) (h' : ¬ t → Lands P c') :
    Lands P (if t then c else c') := by
  split_ifs with e; exacts [h e, h' e]
theorem Lands.elim {Q α β : Type} {R : Q → Type} {P : α → Prop} {o : Option β} {c : Prog Q R α} {g : β → Prog Q R α} (h : Lands P c) (h' : ∀ b, o = some b → Lands P (g b)) :
    Lands P (o.elim c g) := by
  cases o; exacts [h, h' _ rfl]

theorem act_key (B : Book p) (k : Public) (x : Call p) : Lands (fun r => r.2.key = B.key) (B.act C N k x) := by
  cases x with
  | key => rfl
  | nonce a | kit a | coin a => exact .ite (fun _ => rfl) fun _ => .map (.all _ fun _ => rfl)
  | commit a s => exact .ite (fun _ => .map (.all _ fun _ => rfl)) fun _ => rfl
  | plus κ l i => exact .map (.all _ fun _ => rfl)
  | hold j y | take j y w | reclaim j y i => show _ = _; dsimp only; split_ifs <;> rfl
  | list j l => exact .ite (fun _ => .ite (fun _ => .map (.all _ fun _ => rfl)) fun _ => rfl) fun _ => rfl
  | number j n t =>
    exact .elim rfl fun o _ => .ite (fun _ => .after _ fun _ => .ite (fun _ => rfl) fun _ => .elim rfl fun r _ =>
      .ite (fun _ => .after _ fun _ => rfl) fun _ => rfl) fun _ => rfl
  | release j n D c =>
    show _ = _
    cases B.next j n D c with
    | none => rfl
    | some o =>
      simp only [Option.elim]
      cases (B.send j n o).records n <;> dsimp only <;> split_ifs <;> rfl
  | ask n =>
    refine .elim rfl fun r _ => ?_
    split
    · exact .ite (fun _ => .map (.all _ fun _ => rfl)) fun _ => rfl
    · rfl
  | close j n | restart j => rfl
  | spend j y => show _ = _; dsimp only; split <;> rfl
theorem step_key (B : Book p) {x : Call p} (hx : x ≠ .key) : Lands (fun r => r.2.key = B.key) (Book.step C N x B) := by
  unfold Book.step
  split
  · exact act_key C N B _ x
  · cases x <;> first | exact absurd rfl hx | rfl
theorem still_key (B : Book p) {x : Call p} (hx : x ≠ .key) : (still C N B x).key = B.key := by
  have := step_key C N B hx
  unfold still
  split
  · next r e => rw [e] at this; exact this
  · rfl
variable {R : Rings p} {X : Type} {Y : X → Type} (hashed : Bytes → With R X Y Out) (ν : Shares → PMF Pair)
theorem booked_keeps (W : Desk R) {x : Call p} (hx : x ≠ .key) :
    Lands (fun r => r.2.mine = W.mine ∧ r.2.book.key = W.book.key) (W.booked C N hashed x) :=
  .map (((step_key C N W.book hx).serve _ _).mono fun _ h => ⟨rfl, h⟩)
theorem move_keeps (W : Desk R) (x : Move R) : Lands (fun r => r.2.mine = W.mine ∧ r.2.book.key = W.book.key) (W.move C N hashed ν x) := by
  cases x with
  | hash z => exact .map (.all _ fun _ => ⟨rfl, rfl⟩)
  | commit j a =>
    refine .ite (fun _ => .after _ fun _ => .map (.all _ fun _ => ⟨rfl, ?_⟩)) fun _ => ⟨rfl, rfl⟩
    simp only [Desk.commits]; split_ifs <;> rfl
  | release j n D c π =>
    have e := still_key C N W.book (x := .release j n D c) nofun
    rw [Desk.move]
    refine .elim ⟨rfl, rfl⟩ fun o _ => ?_
    dsimp only
    generalize still C N W.book (.release j n D c) = B at e
    refine Lands.ite (fun _ => ?_) fun _ => ?_ <;> with_reducible_and_instances refine Lands.after _ fun ok => ?_
    all_goals
      refine Lands.ite (fun _ => ?_) fun _ => ⟨rfl, rfl⟩
      with_reducible_and_instances refine Lands.map (Lands.all _ fun _ => ?_)
      exact ⟨rfl, e⟩
  | «show» j n i k =>
    refine .elim ⟨rfl, rfl⟩ fun v _ => .after _ fun _ => ?_
    show _ ∧ _
    split_ifs <;> exact ⟨rfl, rfl⟩
  | late x =>
    cases x with
    | plus κ l i => exact booked_keeps C N hashed W (x := .plus κ l i) nofun
    | list j l => exact (booked_keeps C N hashed W (x := .list j l) nofun).bind fun r h => .ite (fun _ => .map (.all _ fun _ => h)) fun _ => h
    | number j n t => exact (booked_keeps C N hashed W (x := .number j n t) nofun).bind fun r h => .elim h fun _ _ => .map (.all _ fun _ => h)
    | take j a w =>
      show _ ∧ _
      dsimp only; split_ifs; exacts [⟨rfl, still_key C N _ nofun⟩, ⟨rfl, rfl⟩]
    | close j n | spend j n | restart j => exact ⟨rfl, still_key C N _ nofun⟩
    | _ => exact ⟨rfl, rfl⟩

end LargeTables.Run.Over
