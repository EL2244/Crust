import Rime.BoundSessions.Proof.KeyGeneration.KemLike
import Rime.Proof.KeyGeneration.KemAct
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Late calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Kem
export Rime.Keygen.Kem (Sent put putBoth via_via)
end Rime.BoundSessions.Keygen.Kem
noncomputable section
namespace Rime.BoundSessions.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {Z : Type} {V : Z → Type} {ρ ρ' : Route T V} {lv lv' : ℕ} {s : Box' T}
  (C' : PieceSet G) (ld : Party G) {σ : Sent G}
structure Helps (ρ ρ' : Route T V) (lv lv' : ℕ) (s : Box' T) (σ : Sent G) : Prop where
  (sent : ∀ a j, (s.sent a j).isSome ↔ (σ a j).isSome)
  (key : ∀ a, ∃ f : Key × Key → Key × Key, (∀ k, (f k).2 = k.2) ∧ Like ρ ρ' f (keyOf lv s a) (keyOf lv' (put σ s) a))
  (own : ∀ a u, Like ρ ρ' id (ownF lv s a u) (ownF lv' (put σ s) a u))
  (both : ∀ a j u, Like ρ ρ' id (bothF lv s a j u) (bothF lv' (put σ s) a j u))
  (sentV : ∀ a j, (s.sent a j).map (·.2.2) = (σ a j).map (·.2.2))
  (pair : ∀ a j W i, Like ρ ρ' id (pairOf lv s a j W i) (pairOf lv' (put σ s) a j W i))
def Easy : Op T → Prop | .ek .. | .dec .. | .send .. | .take .. | .tries => False | _ => True
variable (n : Near' ρ ρ' lv lv' s) (h : Helps ρ ρ' lv lv' s σ)
include n
theorem Near'.move {s' : Box' T} (e : ∀ m ∈ s'.shown.map (·.1), m ∈ s.shown.map (·.1)) : Near' ρ ρ' lv lv' s' :=
  ⟨n.base, n.cell, fun m sid c => n.shown m sid (e m c), n.three, n.level⟩
theorem dealOf_like (s' : Box' T) (m x) : Like ρ ρ' id (dealOf lv s' m x) (dealOf lv' (put σ s') m x) := by
  have a := n.three; have b := three' n
  exact .ite (by omega) (fun _ => (Like.got _).discard.both fun _ => .up (via_cell n id)) fun c => by omega
theorem drawOf_like (s' : Box' T) (m W x) : Like ρ ρ' id (drawOf lv s' m W x) (drawOf lv' (put σ s') m W x) := by
  have a := n.three; have b := three' n
  exact (Like.got _).both fun _ => .ite (by omega) (fun _ => .up (via_cell n id)) fun c => by omega
include h
theorem like_kidOf (a) : Like ρ ρ' id (kidOf lv s a) (kidOf lv' (put σ s) a) :=
  (Like.got _).both fun _ => (Like.up (via_base n _)).both fun _ => h.own ..
theorem via_serves (i k x) : (serves lv s i k x).via ρ = (serves lv' (put σ s) i k x).via ρ' := by
  cases x
  case h => exact via_base n _
  case f => exact via_base n _
  case own => exact via_fmap _ (h.own ..).run
  case pair => exact via_ite' .rfl (fun _ => via_fmap _ (h.both ..).run) fun _ => by rfl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem like_pub (z) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.pub z)) (act C' ld lv' (put σ s) (.pub z)) := by
  exact (Like.up (via_ask C' ld σ n _)).map fun _ => by rfl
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
  by_cases c : Late C' x <;> simp only [c, ↓reduceIte] <;>
  exact .ite .rfl (fun _ => ((dealOf_like n _ ..).map (g := put σ) fun _ => by rfl).bind fun s' =>
    (dealOf_like n s' ..).map fun _ => by rfl) fun _ => (dealOf_like n _ ..).map fun _ => by rfl
theorem like_dealt (m j r) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.dealt m j r)) (act C' ld lv' (put σ s) (.dealt m j r)) := by
  have a := n.three; have b := three' n
  have L (k : ℕ) (u : k ≠ 4 := by decide) (w : k ≠ 10 := by decide) := n.level k u w
  have l13 : lv < 13 ↔ lv' < 13 := by have := L 13; omega
  exact (Like.got _).both fun _ => (Like.must .rfl).both fun _ => Like.map (.ite (L 8)
    (fun _ => (Like.got _).discard.both fun _ => .up (via_cell n id))
    fun _ => (like_dealOf σ n ..).both fun _ => .up (via_base n _)) fun _ => by rfl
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
  refine (Like.must .rfl).both fun _ => (Like.up (via_read C' ld σ n (.rho W c))).both fun ⟨rho, _⟩ => ?_
  exact (Like.up (via_ask C' ld σ n (.a rho))).both fun _ => .pure rfl
theorem like_kid (i) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.kid i)) (act C' ld lv' (put σ s) (.kid i)) := by
  exact (like_kidOf n h _).both fun _ => by rfl
theorem like_ids (i j) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.ids i j)) (act C' ld lv' (put σ s) (.ids i j)) := by
  exact (Like.must .rfl).both fun _ => (Like.got _).both fun _ => (Like.up (via_base n _)).both fun _ => (h.both ..).map fun _ => by rfl
theorem like_vs (i) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.vs i)) (act C' ld lv' (put σ s) (.vs i)) := by
  obtain ⟨f, e, u⟩ := h.key i; exact u.bind fun k => .pure (by rw [e])
theorem like_guessKid (i d) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.guessKid i d)) (act C' ld lv' (put σ s) (.guessKid i d)) := by
  have a := n.three; have b := three' n
  have L (k : ℕ) (u : k ≠ 4 := by decide) (w : k ≠ 10 := by decide) := n.level k u w
  have l13 : lv < 13 ↔ lv' < 13 := by have := L 13; omega
  exact (Like.must (and_congr_right' l13)).both fun _ => (like_kidOf n h _).both fun _ => (Like.must .rfl).both fun _ => by rfl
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
    (Like.up (via_all fun j => via_fmap _ (via_ite' .rfl (fun _ => by rfl) fun _ => via_read C' ld σ n _))).both fun _ =>
    (Like.must .rfl).both fun _ => (Like.got _).both fun _ => (Like.must .rfl).both fun _ => by rfl
theorem like_load (i E k) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.load i E k)) (act C' ld lv' (put σ s) (.load i E k)) := by
  exact (Like.got _).both fun _ => (Like.got _).both fun _ => (Like.got _).both fun _ => (Like.got _).both fun _ =>
    (Like.must .rfl).both fun _ => (Like.must .rfl).both fun _ => by rfl
theorem like_close (i gid k x) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.close i gid k x)) (act C' ld lv' (put σ s) (.close i gid k x)) := by
  have a := n.three; have b := three' n
  have L (k : ℕ) (u : k ≠ 4 := by decide) (w : k ≠ 10 := by decide) := n.level k u w
  have l13 : lv < 13 ↔ lv' < 13 := by have := L 13; omega
  exact (like_starOf σ _).both fun _ => (Like.must .rfl).both fun _ => .ite (L 1)
    (fun _ => (Like.up (via_draw _)).both fun _ => (Like.up (via_draw _)).both fun _ => by rfl) fun c => by omega
theorem like_name (gid vs) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.name gid vs)) (act C' ld lv' (put σ s) (.name gid vs)) := by
  refine (Like.got _).both fun _ => (Like.got _).both fun _ => (Like.must ?_).both fun _ => (Like.mapM (fun j => .ite .rfl
    (fun _ => ?_) fun _ => by rfl) _).both fun _ => by rfl
  · simp only [h.sent]; rfl
  · obtain ⟨f, e, u⟩ := h.key j
    rw [map_eq_pure_bind, map_eq_pure_bind]; exact u.bind fun k => .pure (by rw [e]; rfl)
theorem like_request (i l free x) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.request i l free x)) (act C' ld lv' (put σ s) (.request i l free x)) := by
  obtain ⟨f, e, u⟩ := h.key i
  refine (Like.got _).both fun _ => (Like.got _).both fun _ => u.bind fun k => ?_
  rw [e]
  refine (Like.up ?_).both fun _ => by rfl
  rw [via_via, via_via]; congr 1; funext z; exact via_serves n h ..
theorem like_lock (a j W) : Like ρ ρ' (putBoth σ) (act C' ld lv s (.lock a j W)) (act C' ld lv' (put σ s) (.lock a j W)) := by
  have a6 := n.level 6 (by decide) (by decide)
  refine (Like.must .rfl).both fun _ => ?_
  have e := h.sentV a j
  change Like _ _ _ (got (s.sent a j) >>= _) (got (σ a j) >>= _)
  cases hs : s.sent a j <;> cases hs' : σ a j <;> simp only [hs, hs', Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at e
  · rfl
  · change Like _ _ _ ((·, s) <$> (if _ then _ else _)) ((·, put σ s) <$> (if _ then _ else _))
    refine Like.map (.ite a6 (fun _ => .up (via_cell n id)) fun _ => ?_) fun _ => rfl
    rw [e]; exact (h.pair ..).both fun _ => .up (via_base n _)
theorem like_quit : Like ρ ρ' (putBoth σ) (act C' ld lv s .quit) (act C' ld lv' (put σ s) .quit) := by
  rfl
theorem act_like (x : Op T) (px : Easy x) : Like ρ ρ' (putBoth σ) (act C' ld lv s x) (act C' ld lv' (put σ s) x) := by
  cases x
  case ek => exact px.elim
  case dec => exact px.elim
  case send => exact px.elim
  case take => exact px.elim
  case tries => exact px.elim
  case pub => exact like_pub C' ld n h ..
  case own => exact like_own C' ld n h ..
  case make => exact like_make C' ld n h ..
  case watch => exact like_watch C' ld n h ..
  case draw => exact like_draw C' ld n h ..
  case deal => exact like_deal C' ld n h ..
  case dealt => exact like_dealt C' ld n h ..
  case coinDig => exact like_coinDig C' ld n h ..
  case star => exact like_star C' ld n h ..
  case toss => exact like_toss C' ld n h ..
  case seen => exact like_seen C' ld n h ..
  case kid => exact like_kid C' ld n h ..
  case ids => exact like_ids C' ld n h ..
  case vs => exact like_vs C' ld n h ..
  case guessKid => exact like_guessKid C' ld n h ..
  case image => exact like_image C' ld n h ..
  case guessSi => exact like_guessSi C' ld n h ..
  case showSi => exact like_showSi C' ld n h ..
  case opened => exact like_opened C' ld n h ..
  case load => exact like_load C' ld n h ..
  case close => exact like_close C' ld n h ..
  case name => exact like_name C' ld n h ..
  case request => exact like_request C' ld n h ..
  case quit => exact like_quit C' ld n h ..
  case lock => exact like_lock C' ld n h ..
omit n h
theorem refuse_like {x : Op T} (u : Like ρ ρ' (putBoth σ) (act C' ld lv s x) (act C' ld lv' (put σ s) x)) :
    putBoth σ <$> (refuse C' ld lv s x).via ρ = (refuse C' ld lv' (put σ s) x).via ρ' := by
  unfold refuse
  by_cases c : s.lost ∨ s.won
  · rw [if_pos c, if_pos (show (put σ s).lost ∨ (put σ s).won from c)]; rfl
  · rw [if_neg c, if_neg (show ¬ ((put σ s).lost ∨ (put σ s).won) from c), Hop.via_map, Hop.via_map, ← u, Functor.map_map, Functor.map_map]
    congr 1; funext r; cases r <;> rfl
theorem answer_like (n : Near' ρ ρ' lv lv' s) {x : Op T} (u : Like ρ ρ' (putBoth σ) (act C' ld lv s x) (act C' ld lv' (put σ s) x)) :
    putBoth σ <$> (answer C' ld lv x s).via ρ = (answer C' ld lv' x (put σ s)).via ρ' := by
  cases x
  case pub z => simp only [answer, Hop.via_map, via_ask C' ld σ n z, Functor.map_map]
  all_goals exact refuse_like C' ld u
end Rime.BoundSessions.Keygen.Kem
