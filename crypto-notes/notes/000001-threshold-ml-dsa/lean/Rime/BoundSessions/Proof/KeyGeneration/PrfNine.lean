import Rime.BoundSessions.Proof.KeyGeneration.PrfBase
import Rime.Proof.KeyGeneration.PrfNine
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' triesWith)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Kem
export Rime.Keygen.Kem (Avoids Cpl Cpl.map Off avoids_of_blank blank blank_off off off_last on_tab put)
end Rime.BoundSessions.Keygen.Kem
namespace Rime.BoundSessions.Keygen.Prf
export Rime.Keygen.Prf (star_at upd_off)
end Rime.BoundSessions.Keygen.Prf
noncomputable section
namespace Rime.BoundSessions.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Kem
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
def withTries (h : (x : Op T) → Box' T → Prog Z V (x.Reply × Box' T)) (f : ℕ → Dig → OptionT (Prog Z V) (Option (Fin 64 × Pair))) :
    (x : Op T) → Box' T → Prog Z V (x.Reply × Box' T)
  | .tries, s => triesWith ld f s
  | x, s => h x s
theorem withTries_ne (h : (x : Op T) → Box' T → Prog Z V (x.Reply × Box' T)) (f) {x : Op T} (n : x ≠ .tries) (s) :
    withTries ld h f x s = h x s := by cases x <;> first | rfl | exact (n rfl).elim
def spare (c : Win) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (lawBelow T) (boxFirst T) (withTries ld (answer C' ld 9) (pieceBy C' fun _ _ => cell (.root ld))) (boxLast c)
def Dead (s : Box' T) : Ora T ⊕ Cell G → Prop
  | .inr (.pieceKey m _) => m ∉ s.shown.map (·.1) | .inr (.root _) => True | _ => False
theorem helps_nine {ρ ρ' : Route T V} (s : Box' T) (k : ∀ a, ρ (.inr (.rootKey a)) = ρ' (.inr (.rootKey a)))
    (p : ∀ a j, ρ (.inr (.pairKey a j)) = ρ' (.inr (.pairKey a j)))
    (pr : ∀ a j W i ct, ρ (.inr (.pair a j W i ct)) = ρ' (.inr (.pair a j W i ct))) : Helps ρ ρ' 9 9 s s.sent := by
  have key (i) : Like ρ ρ' id (keyOf 9 s i) (keyOf 9 (put s.sent s) i) :=
    (like_starOf s.sent _).discard.both fun _ => .up (by simp [cell, k])
  exact ⟨fun _ _ => .rfl, fun i => ⟨id, fun _ => rfl, key i⟩, fun i _ => (key i).map fun _ => rfl, fun i j _ =>
    (Like.must .rfl).both fun _ => Like.map ((Like.got _).both fun _ => .up (by simp [cell, p])) fun _ => rfl,
    fun _ _ => rfl, fun a j W i => (Like.got _).both fun _ => .ite (by omega) (fun _ => .up (by simp [cell, pr])) fun _ => by omega⟩
theorem near_dead (s : Box' T) : Near' call (blank (Dead s) some') 9 9 s :=
  ⟨fun _ => blank_off id, fun c h => blank_off fun u => by cases c <;> first | exact u | exact h trivial,
    fun _ _ h => blank_off fun u => u h, by decide, fun _ _ _ => .rfl⟩
theorem nine_avoids (s : Box' T) {x : Op T} (n : x ≠ .tries) : Avoids (Dead s) (answer C' ld 9 x s) :=
  avoids_of_blank (high_like C' ld (near_dead s) (by decide) (fun _ => blank_off id) (fun _ _ => blank_off id)
    (helps_nine s (fun _ => blank_off id) (fun _ _ => blank_off id) fun _ _ _ _ _ => blank_off id) x n)
structure Clean (s : Box' T) (U U' : Tab (Below T)) : Prop where
  (past : ∀ m ∈ s.shown.map (·.1), m ∈ s.past) (star : ∀ ms ∈ s.star, ms ld ∉ s.shown.map (·.1))
  (left : ∀ m ∉ s.shown.map (·.1), ∀ sid, (s.piece = none ∨ ∀ ms ∈ s.star, ms ld ≠ m) → U (.inr (.pieceKey m sid)) = none)
  (right : ∀ m ∉ s.shown.map (·.1), ∀ sid, U' (.inr (.pieceKey m sid)) = none) (root : s.piece = none → U' (.inr (.root ld)) = none)
theorem Clean.keep {s s' : Box' T} {U U' : Tab (Below T)} (h : Clean ld s U U') (shown : s'.shown = s.shown) (star : s'.star = s.star)
    (piece : s'.piece = s.piece) (past : s.past ⊆ s'.past) : Clean ld s' U U' :=
  ⟨fun m e => past (h.past m (shown ▸ e)), shown ▸ star ▸ h.star, shown ▸ star ▸ piece ▸ h.left, shown ▸ h.right, piece ▸ h.root⟩
theorem Clean.step (hl : Honest ld) {s s' : Box' T} {U U' : Tab (Below T)} {x : Op T} (o : Off (Dead s) U U') (h : s.lost ∨ Clean ld s U U')
    (u : Stepped ld 9 s x s') (n : x ≠ .tries) : Off (Dead s') U U' ∧ (s'.lost ∨ Clean ld s' U U') := by
  have same (e : s'.shown = s.shown) : Off (Dead s') U U' := fun z c => o z fun d => c (by
    rcases z with z | z
    · exact d
    · cases z <;> first | exact d | (change _ ∉ _; rw [e]; exact d))
  rcases u with rfl | ⟨l, -, rfl | u⟩
  · exact ⟨o, h⟩
  · exact ⟨same rfl, .inl rfl⟩
  have h := h.resolve_left l
  cases x
  case tries => exact (n rfl).elim
  case send => exact ⟨same u.1.shown, .inr (h.keep ld u.1.shown u.1.star u.1.piece u.1.past)⟩
  case take => exact ⟨same u.1.shown, .inr (h.keep ld u.1.shown u.1.star u.1.piece u.1.past)⟩
  case star ms =>
    obtain ⟨rfl, e, u⟩ := u
    refine ⟨same rfl, .inr ⟨h.past, fun _ c q => ?_, fun m c sid _ => h.left m c sid (.inr fun _ q => ?_), h.right, h.root⟩⟩
    · cases c; exact (u ld hl).1 (h.past _ q)
    · rw [e] at q; cases q
  case deal m _ =>
    obtain ⟨k, e | ⟨y, e, new, pa, -, st⟩⟩ := u
    · exact ⟨same e, .inr (h.keep ld e k.star k.piece k.past)⟩
    have ids (m') : m' ∈ s'.shown.map (·.1) ↔ m' ∈ s.shown.map (·.1) ∨ m' = m := by simp [e]
    have st' : s'.star = s.star := k.star
    have pi : s'.piece = s.piece := k.piece
    refine ⟨fun z c => ?_, .inr ⟨fun m' c => ((ids m').1 c).elim (fun c => k.past (h.past _ c)) fun c => c ▸ pa, fun ms c q => ?_,
      fun m' c sid q => h.left m' (fun w => c ((ids _).2 (.inl w))) sid (st' ▸ pi ▸ q),
      fun m' c => h.right m' fun w => c ((ids _).2 (.inl w)), pi ▸ h.root⟩⟩
    · by_cases d : Dead s z
      swap
      · exact o z d
      rcases z with z | z
      · exact d.elim
      cases z
      case pieceKey m' sid =>
        obtain rfl : m' = m := ((ids m').1 (not_not.1 c)).resolve_left d
        rw [h.left _ d sid (.inr fun ms q => st ms q hl), h.right _ d]
      case root => exact (c trivial).elim
      all_goals exact d.elim
    · rw [st'] at c; exact ((ids _).1 q).elim (h.star ms c) (st ms c hl)
  all_goals exact ⟨same u.shown, .inr (h.keep ld u.shown u.star u.piece u.past)⟩
theorem nine_le (hl : Honest ld) (c : Win) (B : Caller T) : (boxed C' ld 9 T c).chance B ≤ (spare C' ld c).chance B := by
  rw [boxed_eq]
  refine on_tab (fun s U t U' => s = t ∧ Off (Dead s) U U' ∧ (s.lost ∨ Clean ld s U U')) ?_ ?_
    (fun a s U t U' r => r.1 ▸ off_last (avoids_verdict (fun _ => id) ..) r.2.1) B
  · exact .same _ fun x => .pure ⟨rfl, rfl, fun _ _ => rfl, .inr ⟨nofun, nofun, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩⟩
  rintro x s U _ U' ⟨rfl, o, i⟩
  by_cases n : x = .tries
  swap
  · rw [withTries_ne _ _ _ n]
    refine ((off (nine_avoids C' ld s n) o).left (leaves_of_path (answer_steps C' ld 9 s x))).mono fun r r' ⟨⟨a, b, d⟩, f⟩ =>
      ⟨a ▸ rfl, a ▸ rfl, Clean.step ld hl b (i.imp id fun i => ⟨i.past, i.star, fun m c sid q => (d (.inr (.pieceKey m sid)) c).1.trans (i.left m c sid q),
        fun m c sid => (d (.inr (.pieceKey m sid)) c).2.trans (i.right m c sid), fun q => (d (.inr (.root ld)) trivial).2.trans (i.root q)⟩) f n⟩
  subst n
  rw [tries_nine]
  simp only [withTries, triesWith]
  split_ifs with l
  · exact .pure ⟨rfl, rfl, o, i⟩
  have i := i.resolve_left fun u => l (.inl u)
  split
  swap
  · exact .pure ⟨rfl, rfl, o, .inl rfl⟩
  rename_i m y pi sa _
  obtain ⟨-, ms, st, rfl⟩ := star_at sa
  have d := i.star ms st
  rw [lazyT_map, lazyT_map]
  refine Cpl.map ?_
  change Cpl (lazyT _ (.ask _ _) _) (lazyT _ (.ask _ _) _) _
  rw [lazyT_ask_none _ (i.left _ d _ (.inl pi)), lazyT_ask_none _ (i.root pi)]
  refine .same _ fun k => (off (avoids_like (like_triesOf C' (near_dead s) k y.2.2.1 (List.finRange 64) []))
    (upd_off o (z := .inr (.pieceKey (ms ld) y.2.2.1)) (z' := .inr (.root ld)) d trivial _ _)).mono fun r r' ⟨a, b, e⟩ => ?_
  rw [← a]
  cases r.1 with
  | none => exact ⟨rfl, rfl, b, .inl rfl⟩
  | some p =>
    refine ⟨rfl, rfl, b, .inr ⟨i.past, i.star, fun m c sid q => ?_, fun m c sid => ?_, nofun⟩⟩
    · have q := (q.resolve_left nofun) ms st
      rw [(e (.inr (.pieceKey m sid)) c).1, Moment.upd_ne (by simp [q.symm])]; exact i.left m c sid (.inl pi)
    · rw [(e (.inr (.pieceKey m sid)) c).2, Moment.upd_ne (by simp)]; exact i.right m c sid
end Rime.BoundSessions.Keygen.Prf
