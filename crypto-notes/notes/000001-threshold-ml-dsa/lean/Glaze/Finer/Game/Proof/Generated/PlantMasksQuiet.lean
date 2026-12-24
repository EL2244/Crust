import Glaze.Finer.Game.Proof.Generated.PlantMasksTweak
-- A copy of `Glaze.Game.Proof.Generated.PlantMasksQuiet` for cells of 11 bits and more signers.
/-! # What the answers of the machine keep -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Masking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {α β : Type}

def Seedy : Ora₅ Γ.ρ → Prop | .salt .. | .matrix _ => True | _ => False
/-- Masks, salts and matrices that are fixed stay, and the notes on views and runs do not change. -/
structure Quiet (m m' : Mach Γ R) : Prop where
  stop : m.stop → m'.stop
  masks : ∀ c x, m.board.masks c = some x → m'.board.masks c = some x
  table : ∀ z, Seedy z → ∀ a, m.table z = some a → m'.table z = some a
  (coins : m'.coins = m.coins) (count : m'.count = m.count) (number : m'.number = m.number) (owner : m'.owner = m.owner)
  (sent : m'.sent = m.sent) (made : m'.made = m.made) (parts : m'.parts = m.parts)
theorem Quiet.refl (m : Mach Γ R) : Quiet m m := ⟨id, fun _ _ => id, fun _ _ _ => id, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Quiet.trans {m m' m'' : Mach Γ R} (a : Quiet m m') (b : Quiet m' m'') : Quiet m m'' :=
  ⟨b.stop ∘ a.stop, fun c x h => b.masks c x (a.masks c x h), fun z s x h => b.table z s x (a.table z s x h), b.coins.trans a.coins,
    b.count.trans a.count, b.number.trans a.number, b.owner.trans a.owner, b.sent.trans a.sent, b.made.trans a.made, b.parts.trans a.parts⟩
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr R₀ : ℕ) (X : Fin R → Full Γ) (m : Mach Γ R)

theorem quiet_set (z) (a) (h : Seedy z → m.table z = none) : Quiet m { m with table := update m.table z (some a) } :=
  { Quiet.refl m with table := fun y s b e => (upd_ne (by rintro rfl; cases (h s).symm.trans e) ..).trans e }
theorem quiet_read (z) : Leaves (fun r => Quiet m r.2) (m.read z) := by
  unfold Mach.read
  rcases e : m.table z with _ | a
  · exact fun a => quiet_set m z a fun _ => e
  · exact Quiet.refl m
theorem read_some {z a} (h : m.table z = some a) : m.read z = pure (a, m) := by unfold Mach.read; rw [h]; rfl
theorem quiet_ask (c x) : Leaves (fun r => Quiet m r.2) (m.ask C c x) := by
  have key : Leaves (fun r => ∀ d a, m.board.masks d = some a → r.2.masks d = some a)
      (board (Q := Hash₃ Γ) (R := Hashes₃ Γ) (· ∈ C) c x m.board) := by
    cases x with
    | sign x => cases c <;> exact fun _ _ => id
    | check l x => exact fun _ _ => id
    | send v U l s => simp only [board]; split_ifs <;> exact fun _ _ => id
    | read v U => exact fun _ _ => id
    | mask v l =>
      cases c with
      | none => exact fun _ _ => id
      | some i => exact Leaves.map _ (cell_grows ..)
    | coins x y => simp only [board]; split_ifs <;> exact fun _ _ _ => id
  exact Leaves.map _ (key.mono fun r h => { Quiet.refl m with masks := h })
theorem quiet_low (k i v y) : Leaves (fun r => Quiet m r.2) (low C k i v y m) := by
  rcases y with (z | z) | x
  · exact Leaves.map _ (.of_forall (fun _ => .refl m) _)
  · have q := quiet_read m z
    cases z <;> simp only [low] <;> (try split_ifs) <;>
      first | exact q | exact Leaves.map _ (.of_forall (fun _ => { Quiet.refl m with }) _) | exact Quiet.refl m
  · exact quiet_ask C m _ x
theorem quiet_served (k i v) (p : Calls₅ Γ α) : Leaves (fun r => Quiet m r.2) (p.serve (low C k i v) m) :=
  Leaves.serve (B := Quiet m) _ (fun y s h => (quiet_low C s k i v y).mono fun _ => h.trans) p m (.refl m)
theorem quiet_byCode (k i run v x) : Leaves (fun r => Quiet m r.2) (byCode test C k i run v x m) :=
  Leaves.map _ ((quiet_served C m k i v _).mono fun _ h => { h with })
theorem quiet_unsealing (i t part) : Leaves (fun r => Quiet m r.2) (unsealing m i t part) := fun _ => quiet_set m _ _ False.elim
theorem quiet_coined (i run v c) : Quiet m (coined m i run v c) := { quiet_set m (.coin i c) (v i).digest False.elim with }
theorem quiet_ready (y) : Quiet m (ready C n Qr R₀ m y) := by
  have : Quiet m (m.halt (¬ m.Allows C n Qr R₀ y)) := { Quiet.refl m with stop := Or.inl }
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact this
  · exact this
  · exact this
  · cases x <;> exact { this with }

/-! ## The flag never falls -/
theorem ready_stop (y) (h : ¬ m.Allows C n Qr R₀ y) : (ready C n Qr R₀ m y).stop := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact .inr h
  · exact .inr h
  · exact .inr h
  · cases x <;> exact .inr h
theorem after_stop (y a) : (m.after y a).stop = m.stop := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · rfl
  · rfl
  · rfl
  · cases x
    case digests => simp only [Mach.after]; split_ifs <;> rfl
    case test => simp only [Mach.after]; split_ifs <;> rfl
    case session => cases a <;> rfl
    all_goals rfl
theorem answer_stop (y) (h : m.stop) : Leaves (fun r => r.2.stop) (answer test C 4 X y m) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact fun _ => h
  · exact (quiet_read m z).mono fun _ q => q.stop h
  · exact (quiet_ask C m c x).mono fun _ q => q.stop h
  · have code : Leaves (fun r => r.2.stop) (byCode test C 4 i run (fun _ => {}) x m) := (quiet_byCode ..).mono fun _ q => q.stop h
    cases x with
    | ora z => exact (quiet_read m z).mono fun _ q => q.stop h
    | coin v =>
      rw [answer_coin test C X m (by omega)]
      refine fun c => Leaves.map _ ?_
      unfold numbering
      split_ifs
      · exact fun _ _ => .inl h
      · exact h
      · exact h
    | commit t salt A =>
      rw [answer_commit test C X m le_rfl]
      refine (quiet_read m _).bind fun y q => (quiet_read y.2 _).bind fun a q' => ?_
      have s : (seeded a.2 (t.step 1) salt A y.1 a.1).stop := .inl (q'.stop (q.stop h))
      generalize seeded a.2 (t.step 1) salt A y.1 a.1 = m' at s
      unfold committing
      cases m'.number (t.step 1) with
      | none => exact (quiet_byCode test C m' 4 i run (t.step 1) (.commit t salt A)).mono fun _ q => q.stop s
      | some r => exact (quiet_served C m' 4 i _ _).bind fun _ q _ => q.stop s
    | «open» t => exact fun _ => h
    | _ => exact code
theorem machine_stop (y) (h : (ready C n Qr R₀ m y).stop) : Leaves (fun r => r.2.stop) (machine test C n Qr R₀ 4 X y m) :=
  Leaves.map _ ((answer_stop test C X _ y h).mono fun _ s => (after_stop ..).symm ▸ s)

/-! ## The parties' code -/
theorem free_operate (i run) : ∀ x : Op₅ Γ, (∀ t salt A, x ≠ .commit t salt A) → ∀ s, Free Plain (operate₅ test i run x s)
  | .ora _, _, _ | .sign _, _, _ | .check .., _, _ => .map _ (.call trivial)
  | .toss, _, _ => .bind (.sample _) fun _ => .map _ (.call trivial)
  | .deal _, _, _ => .bind (.sample _) fun _ => .bind (.across fun (U, l) => by
      dsimp only; split_ifs; exacts [.call trivial, .pure _]) fun _ => .pure _
  | .digests _, _, _ => .bind (.across fun U => by split_ifs; exacts [.pure _, .call trivial]) fun s => by
      split_ifs
      · exact .map _ (.across fun U => by cases s U; exacts [.pure _, .call trivial])
      · exact .pure _
  | .coin _, _, _ | .open _, _, _ | .test _, _, _ | .load _, _, _ => .pure _
  | .commit .., h, _ => (h _ _ _ rfl).elim
  | .session x y, _, s => by
      simp only [operate₅]
      cases s.2 x with
      | none => exact .pure _
      | some z => exact .map _ (.via (fun y => by cases y <;> exact .call trivial) _)
/-- The operation leaves the contribution of the run alone. -/
def Aside : Op₅ Γ → Prop | .toss | .commit .. | .open _ => False | _ => True
theorem operate_part (i run x) (h : Aside x) (s : Secrets Γ.ρ) (π K) : operate₅ test i run x ({ s with part := π }, K) =
    (fun r => (r.1, { r.2.1 with part := π }, r.2.2)) <$> operate₅ test i run x (s, K) := by
  cases x with
  | toss | commit | «open» => exact h.elim
  | deal v => simp only [operate₅, map_bind, map_pure]
  | digests v =>
    simp only [operate₅, map_bind]
    refine bind_congr fun seeds => ?_
    split_ifs
    · rw [Functor.map_map]
    · rfl
  | session x y =>
    simp only [operate₅]
    cases K x with
    | none => rfl
    | some z => simp only [Option.elim, Functor.map_map]
  | _ => rfl

end Glaze.Game.Generated.Plant.Masking
