import Rime.Estimates.Repair.Proof.KeyGeneration.KemGen
import Rime.Estimates.Repair.Proof.KeyGeneration.KemLike
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {Z : Type} {V : Z → Type} {ρ ρ' : Route T V} {lv lv' : ℕ} {s : Box' T}
  (C' : PieceSet G) (ld : Party G) {σ : Sent G}
def Ready (s : Box' T) : Prop := (s.seen.isSome ∧ ∃ ms ∈ s.star, ∀ a, Honest a → (s.made (ms a)).isSome) ∧
  (s.group.isSome ∨ ∀ i, Honest i → (s.shares i).isSome)
structure Helps (C' : PieceSet G) (ρ ρ' : Route T V) (lv lv' : ℕ) (s : Box' T) (σ : Sent G) : Prop where
  (own : ∀ a u, Honest a → Ready s → Like ρ ρ' id (ownF C' lv s a u) (ownF C' lv' (put σ s) a u))
  (both : ∀ a j u, Honest a → Honest j → a ≤ j → Ready s → Like ρ ρ' id (bothF C' lv s a j u) (bothF C' lv' (put σ s) a j u))
  (piece : ∀ sid m, (∃ x ∈ s.seen, x.2.2.1 = sid) → (∃ ms ∈ s.star, ∃ b ∈ dealer C', ms b = m) →
    Like ρ ρ' id ((fun r : Key × Dig => ((0 : Key), r.2)) <$> hidAt C' lv s (.piece sid C') (fun _ => m) 0)
      ((fun r : Key × Dig => ((0 : Key), r.2)) <$> hidAt C' lv' (put σ s) (.piece sid C') (fun _ => m) 0))
def Easy : Op T → Prop | .ek .. | .dec .. | .send .. | .take .. | .tries => False | _ => True
abbrev putBoth {β : Type} (σ : Sent G) (r : β × Box' T) : β × Box' T := (r.1, put σ r.2)
variable {C'} (n : Near' C' ρ ρ' lv lv' s) (h : Helps C' ρ ρ' lv lv' s σ)
include n
theorem Near'.move {s' : Box' T} (e : s'.shown = s.shown) : Near' C' ρ ρ' lv lv' s' := by
  have u : marks s' = marks s := by funext st x; simp only [marks, e]
  exact ⟨n.base, n.cell, fun st x c => by rw [u] at c ⊢; exact n.shown st x c, n.three, n.level⟩
theorem dealOf_like (s' : Box' T) (m x) : Like ρ ρ' id (dealOf lv s' m x) (dealOf lv' (put σ s') m x) := by
  have a := n.three; have b := three' n
  exact .ite (by omega) (fun _ => (Like.got _).discard.both fun _ => .up (via_cell n id)) fun c => by omega
theorem drawOf_like (s' : Box' T) (m W x) : Like ρ ρ' id (drawOf lv s' m W x) (drawOf lv' (put σ s') m W x) := by
  have a := n.three; have b := three' n
  exact (Like.got _).both fun _ => .ite (by omega) (fun _ => .up (via_cell n id)) fun c => by omega
theorem like_seedsOf (l : List (PieceSet G)) (mf : PieceSet G → ℕ) (rest : PieceSet G → Key) :
    Like ρ ρ' id (seedsOf C' lv s l mf rest) (seedsOf C' lv' (put σ s) l mf rest) := by
  unfold seedsOf
  exact Like.mapM (fun C => .ite .rfl (fun _ => dealOf_like (σ := σ) n s (mf C) (.seed C)) fun _ => .pure rfl) l
theorem like_hidAt (st : Stem G) (hs : ¬ stemSpecial C' st ∨ lv < 8) (mf : PieceSet G → ℕ) (rest : PieceSet G → Key) :
    Like ρ ρ' id (hidAt C' lv s st mf rest) (hidAt C' lv' (put σ s) st mf rest) := by
  refine .ite (lvAnd n 8 (by decide) (by decide) _) (fun c => (Like.must .rfl).both fun _ => .up (via_cell n ?_))
    fun _ => (like_seedsOf n ..).both fun _ => .up (via_plain n ..)
  obtain ⟨C, m, -⟩ := c.2
  have hs' : ¬ stemSpecial C' st := hs.resolve_right (by have := c.1; omega)
  simp only [Special, hs', false_or]
  intro e
  have := List.map_eq_nil_iff.1 e; simp [this] at m
theorem like_keyOf (a j : Party G) (l : lv < 8) : Like ρ ρ' id (keyOf C' lv s a j) (keyOf C' lv' (put σ s) a j) :=
  (Like.got _).both fun _ => (Like.got _).both fun _ => like_hidAt n _ (.inr l) ..
theorem like_leadOf (C : PieceSet G) : Like ρ ρ' id (leadOf s C) (leadOf (put σ s) C) :=
  (Like.got _).both fun _ => like_starOf σ _
include h
theorem via_serves (i k x) (hi : Honest i) (hr : Ready s) : (serves C' lv s i k x).via ρ = (serves C' lv' (put σ s) i k x).via ρ' := by
  cases x
  case h => exact via_base n _
  case f => exact via_base n _
  case own => exact via_fmap _ (h.own _ _ hi hr).run
  case pair j u =>
    refine via_ite' .rfl (fun hj => via_fmap _ (h.both _ _ _ ?_ ?_ (min_le_max ..) hr).run) fun _ => by rfl
    · rcases min_choice i j with e | e <;> rw [e] <;> assumption
    · rcases max_choice i j with e | e <;> rw [e] <;> assumption
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem like_pub (z) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.pub z)) (act C' ld lv' (put σ s) (.pub z)) := by
  exact (Like.up (via_ask ld σ n _)).map fun _ => by rfl
theorem like_own (i x) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.own i x)) (act C' ld lv' (put σ s) (.own i x)) := by
  cases x
  · exact (Like.up (via_cell n id)).map fun _ => by rfl
  all_goals exact (Like.must .rfl).both fun _ => (Like.up (via_cell n id)).map fun _ => by rfl
theorem like_make (m i pid mine) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.make m i pid mine)) (act C' ld lv' (put σ s) (.make m i pid mine)) := by
  have a := n.three; have b := three' n
  have L (k : ℕ) (u : k ≠ 4 := by decide) (w : k ≠ 10 := by decide) := n.level k u w
  have l13 : lv < 13 ↔ lv' < 13 := by have := L 13; omega
  refine (Like.must .rfl).both fun _ => (Like.up (via_draw _)).both fun r =>
    (drawOf_like n _ ..).both fun k => .pure ?_
  simp only [putBoth, put, l13]; rfl
theorem like_watch (k) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.watch k)) (act C' ld lv' (put σ s) (.watch k)) := by
  rfl
theorem like_draw (m W x) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.draw m W x)) (act C' ld lv' (put σ s) (.draw m W x)) := by
  cases x
  case sig => exact (like_drawOf σ n ..).map fun _ => by rfl
  case m => exact (Like.must .rfl).both fun _ => (drawOf_like n _ ..).map fun _ => by rfl
  all_goals rfl
theorem like_deal (m x) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.deal m x)) (act C' ld lv' (put σ s) (.deal m x)) := by
  refine (Like.must .rfl).both fun _ => ?_
  cases x
  case seed C =>
    by_cases c : Late C' (Deal.seed C) <;> simp only [c, ↓reduceIte] <;>
    exact .ite .rfl (fun _ => ((dealOf_like n _ ..).map (g := put σ) fun _ => by rfl).bind fun s' =>
      (dealOf_like n s' ..).map fun _ => by rfl) fun _ => (Like.pure (f := put σ) rfl).bind fun s' => (dealOf_like n s' ..).map fun _ => by rfl
  all_goals
    split_ifs <;> exact (Like.pure (f := put σ) rfl).bind fun s' => (dealOf_like n s' ..).map fun _ => by rfl
theorem like_dealt (m j r) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.dealt m j r)) (act C' ld lv' (put σ s) (.dealt m j r)) := by
  exact (Like.got _).both fun _ => (Like.got _).both fun _ => (Like.must .rfl).both fun _ =>
    Like.map (like_hidAt n _ (.inl (by simp [stemSpecial])) ..) fun _ => by rfl
theorem like_coinDig : Like ρ ρ' (putBoth σ) (act C' ld lv s .coinDig) (act C' ld lv' (put σ s) .coinDig) := by
  have a := n.three; have b := three' n
  have L (k : ℕ) (u : k ≠ 4 := by decide) (w : k ≠ 10 := by decide) := n.level k u w
  have l13 : lv < 13 ↔ lv' < 13 := by have := L 13; omega
  exact (Like.got _).both fun _ => (Like.got _).discard.both fun _ => Like.map (.ite (L 5) (fun _ => .up (via_cell n id))
    fun _ => (like_coinOf σ n).both fun _ => .up (via_base n _)) fun _ => by rfl
theorem like_star (ms) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.star ms)) (act C' ld lv' (put σ s) (.star ms)) := by
  exact (Like.must .rfl).both fun _ => by rfl
theorem like_toss (W cs ds) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.toss W cs ds)) (act C' ld lv' (put σ s) (.toss W cs ds)) := by
  have a := n.three; have b := three' n
  have L (k : ℕ) (u : k ≠ 4 := by decide) (w : k ≠ 10 := by decide) := n.level k u w
  have l13 : lv < 13 ↔ lv' < 13 := by have := L 13; omega
  exact (Like.must .rfl).both fun _ => .ite (L 5) (fun _ => ((Like.got _).discard.both fun _ => .up (via_draw _)).both fun _ => by rfl)
    fun _ => (like_coinOf σ n).both fun _ => by rfl
theorem like_seen (c) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.seen c)) (act C' ld lv' (put σ s) (.seen c)) := by
  refine (Like.got _).both fun ⟨k, W, cs, ds⟩ => (Like.got _).both fun _ => (Like.got _).discard.both fun _ => ?_
  refine Like.both (Like.up (via_all fun j => ?_)) fun _ => ?_
  · exact via_ite' .rfl (fun _ => rfl) fun _ => via_base n _
  refine (Like.must .rfl).both fun _ => (Like.up (via_read ld σ n (.rho W c))).both fun ⟨rho, _⟩ => ?_
  exact (Like.up (via_ask ld σ n (.a rho))).both fun _ => .pure rfl
theorem like_ident (C) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.ident C)) (act C' ld lv' (put σ s) (.ident C)) := by
  refine (Like.must .rfl).both fun _ => ?_
  by_cases hC : C = C'
  · subst hC
    have e (q : Act T (Key × Dig)) (s' : Box' T) : (q >>= fun r => pure (((0 : Key), r.2), s')) =
        ((fun r : Key × Dig => ((0 : Key), r.2)) <$> q) >>= fun r' => pure (r', s') := by
      simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]
    simp only [leadOf, starOf_eq, LawfulMonad.bind_assoc, if_true, ite_true]
    refine Like.got' fun b hb => Like.got' fun m hm => Like.got' fun x hx => ?_
    rw [e, e]
    obtain ⟨-, -, ms, hms, e'⟩ := starAt_some hm
    exact (h.piece _ _ ⟨x, hx, rfl⟩ ⟨ms, hms, b, hb, e'⟩).both fun _ => .pure rfl
  · exact (like_leadOf n C).both fun _ => (Like.got _).both fun _ =>
      (like_hidAt n _ (.inl (by simp [stemSpecial, hC])) ..).both fun _ => .pure (by simp [hC])
theorem like_image (W ims) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.image W ims)) (act C' ld lv' (put σ s) (.image W ims)) := by
  have a := n.three; have b := three' n
  have L (k : ℕ) (u : k ≠ 4 := by decide) (w : k ≠ 10 := by decide) := n.level k u w
  have l13 : lv < 13 ↔ lv' < 13 := by have := L 13; omega
  exact (Like.must .rfl).both fun _ => (Like.got _).both fun _ => (Like.got _).both fun _ => (Like.got _).both fun _ =>
    .ite (L 9) (fun _ => ((Like.up (via_draw _)).map fun _ => by rfl).both fun _ => by rfl)
    fun _ => (like_siOf ld σ n _).both fun _ => (Like.up (via_base n _)).both fun _ => by rfl
theorem like_guessSi (x) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.guessSi x)) (act C' ld lv' (put σ s) (.guessSi x)) := by
  have a := n.three; have b := three' n
  have L (k : ℕ) (u : k ≠ 4 := by decide) (w : k ≠ 10 := by decide) := n.level k u w
  have l13 : lv < 13 ↔ lv' < 13 := by have := L 13; omega
  exact (Like.got _).both fun _ => (Like.must (and_congr_right' l13)).both fun _ => (like_siOf ld σ n _).both fun _ =>
    (Like.must .rfl).both fun _ => by rfl
theorem like_showSi (l) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.showSi l)) (act C' ld lv' (put σ s) (.showSi l)) := by
  exact (Like.got _).both fun _ => (Like.must .rfl).both fun _ => (like_siOf ld σ n _).both fun _ => by rfl
theorem like_opened (x) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.opened x)) (act C' ld lv' (put σ s) (.opened x)) := by
  exact (Like.got _).both fun _ => (Like.got _).both fun _ => (Like.must .rfl).both fun _ =>
    (Like.up (via_all fun j => via_fmap _ (via_ite' .rfl (fun _ => by rfl) fun _ => via_read ld σ n _))).both fun _ =>
    (Like.must .rfl).both fun _ => (Like.got _).both fun _ => (Like.must .rfl).both fun _ => by rfl
theorem like_load (i E k x) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.load i E k x)) (act C' ld lv' (put σ s) (.load i E k x)) := by
  exact (Like.got _).both fun _ => (Like.got _).both fun _ => (Like.got _).both fun _ => (Like.got _).both fun _ =>
    (Like.must .rfl).both fun _ => (Like.must .rfl).both fun _ => (Like.must .rfl).both fun _ => by rfl
theorem like_close (i gid x) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.close i gid x)) (act C' ld lv' (put σ s) (.close i gid x)) := by
  have a := n.three; have b := three' n
  have L (k : ℕ) (u : k ≠ 4 := by decide) (w : k ≠ 10 := by decide) := n.level k u w
  exact (Like.got _).both fun _ => (Like.must .rfl).both fun _ => (Like.must .rfl).both fun _ => .ite (L 1)
    (fun _ => (Like.up (via_draw _)).both fun _ => (Like.up (via_draw _)).both fun _ => by rfl) fun c => by omega
theorem like_name (gid vs) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.name gid vs)) (act C' ld lv' (put σ s) (.name gid vs)) := by
  refine (Like.got _).both fun _ => (Like.got _).both fun _ => Like.must' .rfl fun c1 => ?_
  unfold settled
  refine Like.must' .rfl fun c2 => (Like.mapM (fun i => .ite .rfl (fun hi => (Like.got _).both fun a =>
    (like_starOf σ _).discard.both fun _ => (Like.up ?_).both fun _ => .pure rfl) fun _ => .pure rfl) _).both fun _ =>
      (Like.must .rfl).both fun _ => by rfl
  rw [via_via, via_via]; congr 1; funext z; exact via_serves n h i a.2 z hi ⟨c2, .inr c1.2⟩
theorem like_request (i l free x) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.request i l free x)) (act C' ld lv' (put σ s) (.request i l free x)) := by
  refine Like.got' fun g hg => (Like.got _).both fun ⟨E, k⟩ => Like.must' .rfl fun hi => ?_
  unfold settled
  refine Like.must' .rfl fun c2 => (Like.up ?_).both fun _ => by rfl
  rw [via_via, via_via]; congr 1; funext z; exact via_serves n h i k z hi ⟨c2, .inl (by rw [hg]; rfl)⟩
theorem like_quit : Like ρ ρ' (putBoth σ) (act C' ld lv s .quit) (act C' ld lv' (put σ s) .quit) := by
  rfl
theorem act_like (x : Op T) (px : Easy x) : Like ρ ρ' (putBoth σ) (act C' ld lv s x) (act C' ld lv' (put σ s) x) := by
  cases x
  case ek => exact px.elim
  case dec => exact px.elim
  case send => exact px.elim
  case take => exact px.elim
  case tries => exact px.elim
  case pub => exact like_pub ld n h ..
  case own => exact like_own ld n h ..
  case make => exact like_make ld n h ..
  case watch => exact like_watch ld n h ..
  case draw => exact like_draw ld n h ..
  case deal => exact like_deal ld n h ..
  case dealt => exact like_dealt ld n h ..
  case coinDig => exact like_coinDig ld n h ..
  case star => exact like_star ld n h ..
  case toss => exact like_toss ld n h ..
  case seen => exact like_seen ld n h ..
  case ident => exact like_ident ld n h ..
  case image => exact like_image ld n h ..
  case guessSi => exact like_guessSi ld n h ..
  case showSi => exact like_showSi ld n h ..
  case opened => exact like_opened ld n h ..
  case load => exact like_load ld n h ..
  case close => exact like_close ld n h ..
  case name => exact like_name ld n h ..
  case request => exact like_request ld n h ..
  case quit => exact like_quit ld n h ..
omit n h
variable (C')
theorem refuse_like {x : Op T} (u : Like ρ ρ' (putBoth σ) (act C' ld lv s x) (act C' ld lv' (put σ s) x)) :
    putBoth σ <$> (refuse C' ld lv s x).via ρ = (refuse C' ld lv' (put σ s) x).via ρ' := by
  unfold refuse
  by_cases c : s.lost ∨ s.won
  · rw [if_pos c, if_pos (show (put σ s).lost ∨ (put σ s).won from c)]; rfl
  · rw [if_neg c, if_neg (show ¬ ((put σ s).lost ∨ (put σ s).won) from c), Hop.via_map, Hop.via_map, ← u, Functor.map_map, Functor.map_map]
    congr 1; funext r; cases r <;> rfl
theorem answer_like (n : Near' C' ρ ρ' lv lv' s) {x : Op T} (u : Like ρ ρ' (putBoth σ) (act C' ld lv s x) (act C' ld lv' (put σ s) x)) :
    putBoth σ <$> (answer C' ld lv x s).via ρ = (answer C' ld lv' x (put σ s)).via ρ' := by
  cases x
  case pub z => simp only [answer, Hop.via_map, via_ask ld σ n z, Functor.map_map]
  all_goals exact refuse_like C' ld u
end Rime.Estimates.Repair.Still.Keygen.Kem
