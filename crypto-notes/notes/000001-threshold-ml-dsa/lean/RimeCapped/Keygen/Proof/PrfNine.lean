import Common.Hops.Proof.Table
import RimeCapped.Keygen.Proof.KemFresh
import RimeCapped.Keygen.Proof.PrfBase
open Common.Hop
noncomputable section
namespace RimeCapped.Keygen.Hops.Prf
open Classical Function Shared.Games Shared.GamesRime Common RimeCapped.Keygen.Hops.Kem
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
def withTries (h : (x : Op T) → Box' T → Prog Z V (x.Reply × Box' T)) (f : ℕ → Dig → OptionT (Prog Z V) (Option (Tried G × Pair))) :
    (x : Op T) → Box' T → Prog Z V (x.Reply × Box' T)
  | .tries, s => triesWith ld f s
  | x, s => h x s
theorem withTries_ne (h : (x : Op T) → Box' T → Prog Z V (x.Reply × Box' T)) (f) {x : Op T} (n : x ≠ .tries) (s) :
    withTries ld h f x s = h x s := by cases x <;> first | rfl | exact (n rfl).elim
def spare (c : Win T) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (lawBelow T) (boxFirst T) (withTries ld (answer C' ld 9) (pieceBy C' fun _ _ => cell (.root ld))) (boxLast c)
def Dead : Ora T ⊕ Cell G → Prop | .inr (.pieceKey _) | .inr (.root _) => True | _ => False
theorem helps_nine {ρ ρ' : Route T V} (s : Box' T) (k : ∀ a, ρ (.inr (.rootKey a)) = ρ' (.inr (.rootKey a)))
    (p : ∀ a j, ρ (.inr (.pairKey a j)) = ρ' (.inr (.pairKey a j))) : Helps ρ ρ' 9 9 s s.sent := by
  have key (i) : Like ρ ρ' id (keyOf 9 s i) (keyOf 9 (put s.sent s) i) :=
    (like_starOf s.sent _).discard.both fun _ => .up (by simp [cell, k])
  exact ⟨fun _ _ => .rfl, fun i => ⟨id, fun _ => rfl, key i⟩, fun i _ => (key i).map fun _ => rfl, fun i j _ =>
    (Like.must .rfl).both fun _ => Like.map ((Like.got _).both fun _ => .up (by simp [cell, p])) fun _ => rfl⟩
theorem near_dead (s : Box' T) : Near' call (blank Dead some') 9 9 s :=
  ⟨fun _ => blank_off id, fun c h => blank_off fun u => by cases c <;> first | exact u | exact h trivial, by decide, fun _ _ _ => .rfl⟩
theorem nine_avoids (s : Box' T) {x : Op T} (n : x ≠ .tries) : Avoids Dead (answer C' ld 9 x s) :=
  avoids_of_blank (high_like C' ld (near_dead s) (by decide) (fun _ => blank_off id) (fun _ _ => blank_off id)
    (helps_nine s (fun _ => blank_off id) fun _ _ => blank_off id) x n)
def Clean (s : Box' T) (U U' : Tab (Below T)) : Prop :=
  s.piece = none → (∀ sid, U (.inr (.pieceKey sid)) = none) ∧ U' (.inr (.root ld)) = none
theorem Clean.step {s s' : Box' T} {U U' : Tab (Below T)} {x : Op T} (h : s.lost ∨ Clean ld s U U')
    (u : Stepped ld 9 s x s') (n : x ≠ .tries) : s'.lost ∨ Clean ld s' U U' := by
  rcases u with rfl | ⟨l, -, rfl | u⟩
  · exact h
  · exact .inl rfl
  have h := h.resolve_left l
  refine .inr fun e => h (Eq.trans (Eq.symm ?_) e)
  cases x
  case tries => exact (n rfl).elim
  case send => exact u.1.piece
  case take => exact u.1.piece
  case star => rw [u.1]
  all_goals exact u.piece
theorem upd_off {S : Z → Prop} {U U' : Tab V} (o : Off S U U') {z z' : Z} (c : S z) (c' : S z') (v v') :
    Off S (update U z v) (update U' z' v') := fun y n =>
  (update_of_ne (fun e : y = z => n (e ▸ c)) ..).trans ((o y n).trans (update_of_ne (fun e : y = z' => n (e ▸ c')) ..).symm)
theorem star_at {s : Box' T} {a : Party G} {m : ℕ} (h : starAt s a = some m) : Honest a ∧ ∃ ms ∈ s.star, ms a = m := by
  unfold starAt at h; split_ifs at h with c
  simp only [Option.filter_eq_some_iff, Option.map_eq_some_iff] at h
  exact ⟨c, h.1⟩
theorem nine_le (c : Win T) (B : Caller T) : (boxed C' ld 9 T c).chance B ≤ (spare C' ld c).chance B := by
  rw [boxed_eq]
  refine on_tab (fun s U t U' => s = t ∧ Off Dead U U' ∧ (s.lost ∨ Clean ld s U U')) ?_ ?_
    (fun a s U t U' r => r.1 ▸ off_last (avoids_verdict (fun _ => id) ..) r.2.1) B
  · exact .same _ fun x => .pure ⟨rfl, rfl, fun _ _ => rfl, .inr fun _ => ⟨fun _ => rfl, rfl⟩⟩
  rintro x s U _ U' ⟨rfl, o, i⟩
  by_cases n : x = .tries
  swap
  · rw [withTries_ne _ _ _ n]
    refine ((off (nine_avoids C' ld s n) o).left (leaves_of_path (answer_steps C' ld 9 s x))).mono fun r r' ⟨⟨a, b, d⟩, f⟩ =>
      ⟨a ▸ rfl, a ▸ rfl, b, Clean.step ld (i.imp id fun i q => ⟨fun sid => (d (.inr (.pieceKey sid)) trivial).1.trans ((i q).1 sid),
        (d (.inr (.root ld)) trivial).2.trans (i q).2⟩) f n⟩
  subst n
  rw [tries_nine]
  simp only [withTries, triesWith]
  split_ifs with l
  · exact .pure ⟨rfl, rfl, o, i⟩
  have i := i.resolve_left fun u => l (.inl u)
  split
  swap
  · exact .pure ⟨rfl, rfl, o, .inl rfl⟩
  rename_i m y pi _ _
  rw [lazyT_map, lazyT_map]
  refine Cpl.map ?_
  change Cpl (lazyT _ (.ask _ _) _) (lazyT _ (.ask _ _) _) _
  rw [lazyT_ask_none _ ((i pi).1 _), lazyT_ask_none _ (i pi).2]
  refine .same _ fun k => (off (avoids_like (like_triesOf C' (near_dead s) k y.2.2.1 (List.finRange 64) [] []))
    (upd_off o (z := .inr (.pieceKey y.2.2.1)) (z' := .inr (.root ld)) trivial trivial _ _)).mono fun r r' ⟨a, b, _⟩ => ?_
  rw [← a]
  cases r.1 with
  | none => exact ⟨rfl, rfl, b, .inl rfl⟩
  | some p => exact ⟨rfl, rfl, b, .inr nofun⟩
end RimeCapped.Keygen.Hops.Prf
