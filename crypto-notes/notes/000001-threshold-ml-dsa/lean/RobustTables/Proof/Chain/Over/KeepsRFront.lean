import RobustTables.Proof.Chain.Over.Plan
import RobustTables.Proof.Batches.Over.Eager.Keeps

/-! # Names stay, and a batch past its lock is named -/
noncomputable section
namespace RobustTables.Chain.Onto.KeepR
open Common Common.KeyOnly Finset Function Classical MoulinTables MoulinTables.Wire Firm
open MoulinTables.Run.Local (leaves_map leaves_ite leaves_seq)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {N : ℕ} {key : Key} {G G' G'' : X.Front} {j : p.Party} {b : Name}

/-- All items of a batch past its lock are named. -/
def Past (G : X.Front) : Prop := ∀ j b, G.stage j b = .fresh ∨ G.stage j b = .gone ∨ ∀ y ∈ X.items b, G.names (some y) ≠ none
/-- Names stay, and so does this rule. -/
def Grown (G G' : X.Front) : Prop := (Past G → Past G') ∧ ∀ y, G.names y ≠ none → G'.names y ≠ none
theorem Grown.refl (G : X.Front) : Grown G G := ⟨id, fun _ => id⟩
theorem Grown.trans (a : Grown G G') (c : Grown G' G'') : Grown G G'' := ⟨c.1 ∘ a.1, fun y => c.2 y ∘ a.2 y⟩
theorem grown_stages (a : G'.names = G.names)
    (d : Past G → ∀ j n, G'.stage j n = G.stage j n ∨ G'.stage j n = .gone ∨ ∀ y ∈ X.items n, G.names (some y) ≠ none) : Grown G G' := by
  refine ⟨fun h j n => ?_, fun y => by rw [a]; exact id⟩
  rw [a]; rcases d h j n with e | e
  exacts [e ▸ h j n, .inr e]
theorem move_stage (G : X.Front) (j b s l n) : (G.move j b s).stage l n = if l = j ∧ n = b then s else G.stage l n := by
  by_cases e : l = j <;> simp [Front.move, e, update_apply]
theorem grown_move {s} (a : G'.names = G.names) (d : G'.stage = (G.move j b s).stage)
    (e : Past G → s = .gone ∨ ∀ y ∈ X.items b, G.names (some y) ≠ none) : Grown G G' :=
  grown_stages a fun h l n => by
    rw [d, move_stage]; split_ifs with u
    exacts [.inr (u.2 ▸ e h), .inl rfl]
theorem Past.named (h : Past G) (a : G.stage j b ≠ .fresh) (c : G.stage j b ≠ .gone) : ∀ y ∈ X.items b, G.names (some y) ≠ none :=
  ((h j b).resolve_left a).resolve_left c
/-- Nothing more is told, and names stay. -/
def Mild (G G' : X.Front) : Prop := G'.told = G.told ∧ Grown G G'
theorem Mild.refl (G : X.Front) : Mild G G := ⟨rfl, .refl G⟩
theorem Mild.trans (a : Mild G G') (c : Mild G' G'') : Mild G G'' := ⟨c.1.trans a.1, a.2.trans c.2⟩
theorem mild_note (made) (x : X.Move) : Mild G (G.note made x) := by
  have same := Mild.refl G
  cases x with
  | name y n k =>
    simp only [Front.note]; split_ifs with e
    swap
    · exact same
    have old {z} (u : G.names z ≠ none) : update G.names y (some n) z ≠ none := (update_of_ne (by rintro rfl; exact u e.1) ..).trans_ne u
    exact ⟨rfl, fun h j b => (h j b).imp_right (Or.imp_right fun a z u => old (a z u)), fun _ => old⟩
  | spoil b => simp only [Front.note]; split_ifs; exacts [same, ⟨rfl, grown_stages rfl fun _ _ _ => .inl rfl⟩]
  | ready j b =>
    simp only [Front.note]; split_ifs with e
    exacts [⟨rfl, grown_move rfl rfl fun h => .inr (h.named (j := j) (by simp [e.1]) (by simp [e.1]))⟩, same]
  | pass j b K =>
    simp only [Front.note]; split_ifs with e
    exacts [⟨rfl, grown_move rfl rfl fun h => .inr (h.named (j := j) (by simp [e.1]) (by simp [e.1]))⟩, same]
  | dismiss j b => exact ⟨rfl, grown_move rfl rfl fun _ => .inl rfl⟩
  | late x =>
    cases x with
    | call x named =>
      cases x with
      | restart j =>
        refine ⟨rfl, grown_stages rfl fun _ l n => ?_⟩
        by_cases e : l = j
        · subst e; simp only [Front.note, update_self]; split_ifs with u
          exacts [.inl u.symm, .inr (.inl rfl)]
        · exact .inl (congrFun (update_of_ne e ..) n)
      | _ => exact same
    | _ => exact same
  | _ => exact same
/-- The move sends no sum and no single key. -/
def Mute : X.Move → Prop | .sums .. | .single .. => False | _ => True
theorem mild_move (x : X.Move) (h : Mute x) (s : X.State) : Leaves (fun r => Mild s.1 r.2.1) (Firm.move C C' N key x s) := by
  obtain ⟨G, W, V⟩ := s
  have same := Mild.refl G
  cases x with
  | ask | keys | judge => exact leaves_map _ fun _ => same
  | shown => exact same
  | name y m n => exact mild_note W.desk.book.made (.name y m n)
  | spoil b => exact mild_note ∅ (.spoil b)
  | ready j b => exact mild_note ∅ (.ready j b)
  | pass j b K => exact mild_note ∅ (.pass j b K)
  | dismiss j b => exact mild_note ∅ (.dismiss j b)
  | lock j b =>
    simp only [Firm.move]
    split_ifs with a
    · exact leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨rfl, grown_move rfl rfl fun _ => .inr a.2.2.2⟩
    · exact same
  | hold j y => exact leaves_ite (leaves_map _ fun _ => same) same
  | commit j a =>
    refine leaves_ite (leaves_seq _ ?_) same
    rintro ⟨⟨r, B⟩, V'⟩
    show Mild G (ite .. : _ × X.State).2.1
    split_ifs <;> exact same
  | audit => exact leaves_ite (leaves_map _ fun _ => same) same
  | sums | single => exact h.elim
  | late x =>
    by_cases hx : ∃ j y n, x = .call (.hold j y) n
    · obtain ⟨j, y, n, rfl⟩ := hx; exact same
    · rw [Firm.move]
      exacts [leaves_map _ fun _ => mild_note ∅ (.late x), fun j y n e => hx ⟨j, y, n, e⟩]
theorem sums_move (j a t) (s : X.State) : Leaves (fun r => Grown s.1 r.2.1 ∧ r.2.1.told = r.1.elim s.1.told fun y =>
    update s.1.told j (insert (.sums a ((s.1.chosen (X.batch (.attempt a))).getD ∅) t y) (s.1.told j))) (Firm.move C C' N key (.sums j a t) s) :=
  leaves_ite (leaves_map _ fun _ => ⟨grown_stages rfl fun _ _ _ => .inl rfl, rfl⟩) ⟨.refl _, rfl⟩
theorem single_move (j a) (s : X.State) : Leaves (fun r => Grown s.1 r.2.1 ∧ r.2.1.told = r.1.elim s.1.told fun y =>
    update s.1.told j (insert (.keys a y) (s.1.told j))) (Firm.move C C' N key (.single j a) s) :=
  leaves_ite (leaves_map _ fun _ => ⟨grown_stages rfl fun _ _ _ => .inl rfl, rfl⟩) ⟨.refl _, rfl⟩

end RobustTables.Chain.Onto.KeepR
