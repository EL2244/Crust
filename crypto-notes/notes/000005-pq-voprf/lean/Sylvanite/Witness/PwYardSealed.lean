import Sylvanite.Spec.Lemmas.Witness.PwYardSealed
import Sylvanite.Spec.Passwords.YardSealed
import Sylvanite.Witness.PwYardLive
/-! Runs of the game of YardSealed on a toy host, from the point where the hidden password is drawn. -/
namespace Sylvanite.Witness.PwYardSealed
open Final Pw Pw.Yard Pw.Harden Impl.Pw
open PwYardLive (shape rates desk cfg served bending)
local instance : Raid.Channel := .closed

abbrev World := State Unit Bytes Unit × Veil
noncomputable def start : World := ({ book.pw := some (.pure [7], [7]) }, {})
noncomputable abbrev step (real : Bool) := veiled (K := Unit) (St := Bytes) (SK := Unit) shape rates [] (fun _ => true) real

/-- Enrols, steals the record, asks the service once with the password that it knows, opens the record itself, and
compares the key with the one shown. -/
noncomputable def robber (real : Bool) : Hon Unit Bytes Unit (Bool × World) := do
  let (_, s) ← step real .key start
  let (_, s) ← step real (.enrol (cfg 0 []) desk [] none) s
  let (a, s) ← step real (served 0) s
  let (r, s) ← step real (.steal []) s
  let .ok (m, p, _) ← ((cfg 0 []).web s.1.book.keys >>= (verify shape · [] [7] r)).run | pure (false, s)
  let (.ok y, s) ← step real (.send [] m ⟨[0], 0, false, fun _ => true⟩) s | pure (false, s)
  let .ok o ← (verified p false y).run | pure (false, s)
  pure (Out.key a.2 = some o.secret, s)

/-- The keys that the calls show. -/
noncomputable def shown (real : Bool) : List Op → World → Hon Unit Bytes Unit (List Bytes × World)
  | [], s => pure ([], s)
  | .answer d j src c :: l, s => do
    let (a, s) ← step real (.answer d j src c) s
    Prod.map ((Out.key a.2).toList ++ ·) id <$> shown real l s
  | q :: l, s => do shown real l (← step real q s).2

/-- Enrol, check, check under a newer key, move, check under that key alone. -/
def story : List Op := [.key, .key, .enrol (cfg 0 []) desk [] none, served 0, .check (cfg 0 []) desk [] none, served 1,
  .check (cfg 1 [0]) desk [] none, served 2, .renew (cfg 1 [0]) desk 0, served 3, .check (cfg 1 []) desk [] none, served 4]

/-- The veil is whole, nothing is forged, and `g` guesses were made. -/
def Sound (g : ℕ) (s : World) : Prop := s.2.Whole ∧ s.1.first.isNone ∧ ¬ s.1.book.lost ∧ s.1.book.corrupt = [] ∧
  (∀ e ∈ s.1.book.exposed, e.1 ∈ s.1.book.secrets.map Prod.fst) ∧ s.1.book.online + s.1.book.tried = g
instance (g s) : Decidable (Sound g s) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem Sound.judge {g s} (h : Sound g s) (real b) : (sealed shape rates [] (fun _ => true) g 1 real).judge b s = b := by
  obtain ⟨a, b', c, d, e, f⟩ := h
  have : s.1.book.Fair false g g 1 := by
    refine ⟨?_, fun _ _ _ _ => Privacy.Pr_le_one ..⟩
    rw [Raid.Site.guesses, if_neg (by simpa [c] using fun a b x => by simpa using e _ x), d, ← f]
    simp
  simp [sealed, kept, this, a, Option.isNone_iff_eq_none.1 b']

/-- With one guess and a law of one password, the thief is right in both worlds. -/
theorem robber_tells (real : Bool) : ∃ o, exec bending (robber real) (1, 0) = some o ∧
    (sealed shape rates [] (fun _ => true) 1 1 real).judge o.1.1 o.1.2 = real := by
  have : ((exec bending (robber real) (1, 0)).map fun o => (o.1.1, decide (Sound 1 o.1.2))) = some (real, true) := by
    rw [PwYardLive.exec_eq]; cases real <;> decide +kernel
  obtain ⟨o, e, x⟩ := Option.map_eq_some_iff.1 this
  obtain ⟨x, y⟩ := Prod.mk.inj x
  exact ⟨o, e, ((of_decide_eq_true y).judge ..).trans x⟩

/-- An honest run costs no guess. All five answers show the key that was drawn, or all show its stand-in. -/
theorem story_sound (real : Bool) : ∃ o k x, exec bending (shown real story start) (1, 0) = some o ∧ Sound 0 o.1.2 ∧
    o.1.2.2.pairs = [(k, x)] ∧ k ≠ x ∧ o.1.1 = List.replicate 5 (if real then k else x) ∧ o.1.2.1.past.length = 2 := by
  have : ((exec bending (shown real story start) (1, 0)).map fun o => decide (Sound 0 o.1.2 ∧ ∃ e ∈ o.1.2.2.pairs,
      o.1.2.2.pairs = [e] ∧ e.1 ≠ e.2 ∧ o.1.1 = List.replicate 5 (if real then e.1 else e.2) ∧ o.1.2.1.past.length = 2)) =
      some true := by
    rw [PwYardLive.exec_eq]; cases real <;> decide +kernel
  obtain ⟨o, e, x⟩ := Option.map_eq_some_iff.1 this
  obtain ⟨x, y, -, z⟩ := of_decide_eq_true x
  exact ⟨o, y.1, y.2, e, x, z⟩

/-- Draw number 5 repeats draw number 4. -/
def stuck : ∀ q : Call Unit Bytes Unit, ℕ × ℕ → q.Ans × ℕ × ℕ
  | .rand k, n => (List.replicate k (.ofNat 8 (if n.1 = 5 then 4 else n.1)), n.1 + 1, n.2)
  | q, n => bending q n
/-- Compares the key with the handle in the message. -/
noncomputable def reader (real : Bool) : Hon Unit Bytes Unit (Bool × World) := do
  let (_, s) ← step real .key start
  let (_, s) ← step real .key s
  let (some (.ok (.send m), _), s) ← step real (.enrol (cfg 0 []) desk [] none) s | pure (false, s)
  let (a, s) ← step real (served 0) s
  pure (Out.key a.2 = some (m.take 32), s)
theorem reader_tells (real : Bool) :
    ((exec stuck (reader real) (1, 0)).map fun o => (o.1.1, decide (Sound 0 o.1.2))) = some (real, true) := by
  rw [PwYardLive.exec_eq]; cases real <;> decide +kernel

end Sylvanite.Witness.PwYardSealed
