import MoulinMajority.Sealed.OnBytes.Moves.Tables.Atoms
import MoulinMajority.Sealed.OnBytes.Tables.Cuts
/-! # Values as parts of strings -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
/-- Points and further points. -/
abbrev Pt (G : Setup) := Spot G ⊕ More G
abbrev Pt.Ans (G : Setup) : Pt G → Type := Two Spot.Ans More.Ans
variable (T : Site) (w : Pinned G) (top : Made → Bytes)
def atomOf : Pt G → Atom G | .inl x => .whole x | .inr x => .more x
abbrev inp (x : Pt G) : Option Fun := (atomOf x).input T w.1 w.cx top
def cutAt : (x : Pt G) → (ℕ → Fin 256) → Pt.Ans G x | .inl x => cutSpot x | .inr x => cutMore x
def fixAt : (x : Pt G) → Pt.Ans G x → ℕ → Option (Fin 256) | .inl x => fixesSpot x | .inr x => fixesMore x
def lenAt : Pt G → ℕ
  | .inl (.keyed _ (.echo ..)) | .inr (.coins ..) => 32 | .inl (.keyed _ (.mark ..)) => 48 | .inl (.seeds ..) => 4096 | .inl (.bindKey ..) | .inl (.bindSeed ..) => 192
  | .inl (.cover ..) | .inl (.audit ..) => 2 ^ 25 | .inl (.streams ..) | .inl (.dither ..) | .inr (.wide _) | .inr (.pad ..) => 0 | _ => 64
def lowAt : Pt G → ℕ | .inr (.context ..) => 2 | _ => 0
/-- The value fixes byte k. -/
def Covers (x : Pt G) (k : ℕ) : Prop := lowAt x ≤ k ∧ k < lenAt x
/-- One call answers the point. -/
def Single : Pt G → Prop | .inl (.streams ..) | .inl (.dither ..) | .inr (.wide _) | .inr (.pad ..) => False | _ => True
variable {T w top} {x : Pt G} {f : Fun} {k : ℕ}
theorem fix_none (y : Pt.Ans G x) (h : ¬ Covers x k) (hk : k < 2 ^ 25) : fixAt x y k = none := by
  rcases x with (_ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _
  case inr.context =>
    simp only [Covers, lowAt, lenAt] at h
    show (if k < 2 then none else _) = _
    split_ifs; exacts [rfl, (ofFn_at ..).trans (dif_neg (by omega))]
  all_goals replace h := fun u => h ⟨Nat.zero_le _, u⟩
  all_goals first | rfl | exact absurd hk h | exact if_neg h | exact (ofFn_at ..).trans (dif_neg h)
theorem fix_cut (u : ℕ → Fin 256) (h : Covers x k) : fixAt x (cutAt x u) k = some (u k) := by
  obtain ⟨l, h⟩ := h
  rcases x with (_ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _
  case inr.context =>
    have l : 2 ≤ k := l; have h : k < 64 := h
    refine (if_neg (by omega)).trans ((ofFn_at ..).trans ((dif_pos (by omega)).trans (congrArg (fun n => some (u n)) (show k - 2 + 2 = k by omega))))
  case inl.seeds =>
    have h : k < 4096 := h
    refine (if_pos h).trans (congrArg some ?_)
    simp only [cutAt, cutSpot, nth, dif_pos (show k / 64 < 64 by omega), dif_pos (show k % 64 < 64 by omega), Nat.div_add_mod]
  case inl.cover | inl.audit => exact congrArg some (dif_pos h)
  case inl.streams | inl.dither | inr.wide | inr.pad => exact absurd h (Nat.not_lt_zero _)
  all_goals exact (ofFn_at ..).trans (dif_pos h)
theorem cut_fix (y : Pt.Ans G x) {u : ℕ → Fin 256} (pos : lenAt x ≠ 0) (h : ∀ k, Covers x k → ∀ v, fixAt x y k = some v → u k = v) : cutAt x u = y := by
  rcases x with (_ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _
  case inr.context =>
    funext k
    refine h (k + 2) ⟨Nat.le_add_left 2 k, by show _ < 64; omega⟩ _ ?_
    show (if k.1 + 2 < 2 then none else (List.ofFn y)[k.1 + 2 - 2]?) = _
    rw [if_neg (by omega), Nat.add_sub_cancel]; exact (ofFn_at ..).trans (dif_pos k.2)
  case inl.seeds =>
    funext c k
    have lt : 64 * c.1 + k.1 < 4096 := by omega
    refine h _ ⟨Nat.zero_le _, lt⟩ _ ((if_pos lt).trans (congrArg some ?_))
    rw [show (64 * c.1 + k.1) / 64 = c.1 by omega, show (64 * c.1 + k.1) % 64 = k.1 by omega]
    simp only [nth, dif_pos c.2, dif_pos k.2]
  case inl.cover | inl.audit => exact funext fun k => h k ⟨Nat.zero_le _, k.2⟩ _ (congrArg some (dif_pos k.2))
  case inl.streams | inl.dither | inr.wide | inr.pad => exact absurd rfl pos
  all_goals exact funext fun k => h k ⟨Nat.zero_le _, k.2⟩ _ ((ofFn_at ..).trans (dif_pos k.2))
theorem len_within (h : inp T w top x = some f) : lenAt x ≠ 0 ∧ lenAt x ≤ sizeOf' f := by
  obtain ⟨ok, rfl⟩ := Atom.of_input h
  rcases x with ((_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, _ | _⟩ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨_, _, _, _, _, _⟩ | _ | _ | _ | _ | _
  case inl.hash.rid => simp only [atomOf, Atom.spell]; split_ifs <;> exact ⟨by simp [lenAt], le_rfl⟩
  all_goals first | exact ok.elim | exact ⟨by simp [lenAt], le_rfl⟩ | exact ⟨by simp [lenAt], by show lenAt _ ≤ 2 ^ 25; simp only [lenAt]; omega⟩
theorem single_of (h : inp T w top x = some f) : Single x := by
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | trivial | cases h
theorem stream_wide {rk n u h} (e : streamIn (G := G) rk n u h = some f) : ∃ l y, f = .g l y := by
  obtain ⟨-, _, -, rfl⟩ := stream_input e; exact ⟨_, _, rfl⟩
theorem pad_wide {k rid n h} (e : padIn (G := G) k rid n h = some f) : ∃ k l y, f = .prf k l y := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨_, _, _, rfl⟩
end MoulinMajority.Sealed.OnBytes.Moves.Making
