import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Rime.Estimates.Repair.Proof.KeyGeneration.KemSpec
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β γ δ Z : Type} {V : Z → Type}
abbrev Route (T : Signer G) (V : Z → Type) := (z : Ora T ⊕ Cell G) → Prog Z V (Below T z)
variable (ρ ρ' : Route T V)
def Like (f : α → β) (p : Act T α) (p' : Act T β) : Prop := Option.map f <$> p.run.via ρ = p'.run.via ρ'
variable {ρ ρ'}
theorem Like.bind {f : α → β} {g : γ → δ} {p : Act T α} {p' : Act T β} {k : α → Act T γ} {k' : β → Act T δ}
    (h : Like ρ ρ' f p p') (h' : ∀ a, Like ρ ρ' g (k a) (k' (f a))) : Like ρ ρ' g (p >>= k) (p' >>= k') := by
  unfold Like at *
  simp only [OptionT.run_bind, Option.elimM, Hop.via_bind, ← h, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun | none => rfl | some a => h' a)
theorem Like.both {g : γ → δ} {p p' : Act T α} {k : α → Act T γ} {k' : α → Act T δ}
    (h : Like ρ ρ' id p p') (h' : ∀ a, Like ρ ρ' g (k a) (k' a)) : Like ρ ρ' g (p >>= k) (p' >>= k') := h.bind h'
theorem Like.pure {f : α → β} {a : α} {b : β} (h : f a = b) : Like ρ ρ' f (Pure.pure a) (Pure.pure b) := h ▸ rfl
theorem Like.map {g : γ → δ} {p p' : Act T α} {k : α → γ} {k' : α → δ} (h : Like ρ ρ' id p p') (h' : ∀ a, g (k a) = k' a) :
    Like ρ ρ' g (k <$> p) (k' <$> p') := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.both fun a => .pure (h' a)
theorem Like.discard {p p' : Act T α} (h : Like ρ ρ' id p p') : Like ρ ρ' id (Functor.discard p) (Functor.discard p') := h.map fun _ => rfl
theorem Like.up {p p' : Low T α} (h : p.via ρ = p'.via ρ') : Like ρ ρ' id (Keygen.up p) (Keygen.up p') := by
  unfold Like Keygen.up
  simp only [OptionT.run_lift, Hop.via_bind, h, Option.map_id_fun, id_map]; rfl
theorem Like.got (o : Option α) : Like ρ ρ' id (Keygen.got o : Act T α) (Keygen.got o) := by cases o <;> rfl
theorem Like.must {p p' : Prop} (h : p ↔ p') : Like ρ ρ' id (Keygen.must p : Act T Unit) (Keygen.must p') := by
  obtain rfl := propext h; unfold Keygen.must; split_ifs <;> rfl
theorem Like.must' {g : α → β} {p p' : Prop} (h : p ↔ p') {k : Unit → Act T α} {k' : Unit → Act T β}
    (u : p → Like ρ ρ' g (k ()) (k' ())) : Like ρ ρ' g (Keygen.must p >>= k) (Keygen.must p' >>= k') := by
  obtain rfl := propext h
  unfold Keygen.must; split_ifs with e
  · rw [pure_bind, pure_bind]; exact u e
  · rfl
theorem Like.got' {g : α → β} {o : Option γ} {k : γ → Act T α} {k' : γ → Act T β} (h : ∀ a, o = some a → Like ρ ρ' g (k a) (k' a)) :
    Like ρ ρ' g (Keygen.got o >>= k) (Keygen.got o >>= k') := by
  cases o
  · rfl
  · exact h _ rfl
theorem Like.ite {f : α → β} {c c' : Prop} [Decidable c] [Decidable c'] {p q : Act T α} {p' q' : Act T β} (h : c ↔ c')
    (u : c → Like ρ ρ' f p p') (w : ¬ c → Like ρ ρ' f q q') : Like ρ ρ' f (if c then p else q) (if c' then p' else q') := by
  by_cases e : c
  · rw [if_pos e, if_pos (h.1 e)]; exact u e
  · rw [if_neg e, if_neg (mt h.2 e)]; exact w e
theorem Like.mapM {ι : Type} {f f' : ι → Act T α} (h : ∀ i, Like ρ ρ' id (f i) (f' i)) (l : List ι) :
    Like ρ ρ' id (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h i).both fun _ => ih.both fun _ => .pure rfl
theorem Like.run {p p' : Act T α} (h : Like ρ ρ' id p p') : p.run.via ρ = p'.run.via ρ' := by simpa [Like] using h
theorem via_ite' {c c' : Prop} [Decidable c] [Decidable c'] {p q p' q' : Low T α} (h : c ↔ c') (u : c → p.via ρ = p'.via ρ')
    (w : ¬ c → q.via ρ = q'.via ρ') : (if c then p else q).via ρ = (if c' then p' else q').via ρ' := by
  by_cases e : c
  · rw [if_pos e, if_pos (h.1 e)]; exact u e
  · rw [if_neg e, if_neg (mt h.2 e)]; exact w e
theorem via_both {p p' : Low T α} {k k' : α → Low T β} (h : p.via ρ = p'.via ρ') (h' : ∀ a, (k a).via ρ = (k' a).via ρ') :
    (p >>= k).via ρ = (p' >>= k').via ρ' := by rw [Hop.via_bind, Hop.via_bind, h]; exact congrArg _ (funext h')
theorem via_fmap {p p' : Low T α} (k : α → β) (h : p.via ρ = p'.via ρ') : (k <$> p).via ρ = (k <$> p').via ρ' := by
  rw [Hop.via_map, Hop.via_map, h]
theorem via_all {n : ℕ} {f f' : Fin n → Low T α} (h : ∀ i, (f i).via ρ = (f' i).via ρ') : (each n f).via ρ = (each n f').via ρ' := by
  rw [via_each, via_each]; exact congrArg _ (funext h)
theorem via_draw (p : PMF α) : (sample p : Low T α).via ρ = (sample p : Low T α).via ρ' := rfl

def stemSpecial (C' : PieceSet G) : Stem G → Prop | .key .. => True | .piece _ C => C = C' | .dealt .. => False
def Special (C' : PieceSet G) : Cell G → Prop
  | .kem _ | .enc .. | .key .. | .own .. | .both .. => True
  | .hid st x => stemSpecial C' st ∨ x = []
  | _ => False
structure Near' (C' : PieceSet G) (ρ ρ' : Route T V) (lv lv' : ℕ) (s : Box' T) : Prop where
  (base : ∀ z, ρ (.inl z) = ρ' (.inl z)) (cell : ∀ c, ¬ Special C' c → ρ (.inr c) = ρ' (.inr c))
  (shown : ∀ st x, (∃ y ∈ marks s st x, y.isRight) → ρ (.inr (.hid st (marks s st x))) = ρ' (.inr (.hid st (marks s st x))))
  (three : 3 ≤ lv) (level : ∀ k, k ≠ 4 → k ≠ 10 → (k ≤ lv ↔ k ≤ lv'))
abbrev Sent (G : Setting) := Party G → Party G → Option (G.W.kem.CT × Key × Dig)
def put (σ : Sent G) (s : Box' T) : Box' T := { s with sent := σ }
variable {lv lv' : ℕ} {s : Box' T} (C' : PieceSet G) (ld : Party G) (σ : Sent G) {C'} (n : Near' C' ρ ρ' lv lv' s)
include n
theorem via_base (z : Ora T) : (base z).via ρ = (base z).via ρ' := by simp [base, n.base]
theorem via_cell {c : Cell G} (h : ¬ Special C' c) : (cell c : Low T _).via ρ = (cell c).via ρ' := by simp [cell, n.cell c h]
theorem lvAnd (k : ℕ) (h : k ≠ 4) (h' : k ≠ 10) (p : Prop) : k ≤ lv ∧ p ↔ k ≤ lv' ∧ p := and_congr_left' (n.level k h h')
theorem three' : 3 ≤ lv' := (n.level 3 (by decide) (by decide)).1 n.three
theorem via_readImage (W j x) : (readImage (T := T) lv W j x).via ρ = (readImage lv' W j x).via ρ' :=
  via_ite' (n.level 12 (by decide) (by decide))
    (fun _ => via_both (via_base n _) fun _ => via_both (via_cell n id) fun _ => rfl) fun _ => via_base n _
theorem via_plain (st : Stem G) (x : List Key) : (st.plain x : Low T _).via ρ = (st.plain x).via ρ' := by
  cases st <;> exact via_base n _
theorem via_readHid (st : Stem G) (x : List Key) : (readHid lv s st x).via ρ = (readHid lv' (put σ s) st x).via ρ' := by
  have e : marks (put σ s) = marks s := rfl
  simp only [readHid, e]
  exact via_ite' (lvAnd n 8 (by decide) (by decide) _) (fun h => by simp [cell, n.shown st x h.2]; rfl) fun _ => via_plain n st x
theorem via_read (x : Point G) : (read ld lv s x).via ρ = (read ld lv' (put σ s) x).via ρ' := by
  cases x
  case coin => exact via_ite' (lvAnd n 5 (by decide) (by decide) _) (fun _ => via_cell n id) fun _ => via_base n _
  case rho W c =>
    simp only [read, put]
    rcases s.toss with _ | ⟨k, W', cs, ds⟩
    · exact via_base n _
    · exact via_ite' (lvAnd n 5 (by decide) (by decide) _) (fun _ => via_ite' (lvAnd n 11 (by decide) (by decide) _)
        (fun _ => via_both (via_all fun j => via_ite' .rfl (fun _ => rfl) fun _ => via_base n _) fun _ =>
          via_ite' .rfl (fun _ => rfl) fun _ => via_cell n id) fun _ => via_cell n id) fun _ => via_base n _
  case dealDigest pid i j x => exact via_readHid σ n _ x
  case pieceKey k sid C => exact via_readHid σ n _ [k]
  case partyKey sid a x => exact via_readHid σ n _ x
  case image W j x =>
    simp only [read, put]
    rcases s.image with _ | ⟨W', ims, di, y⟩
    · exact via_readImage n ..
    · exact via_ite' (lvAnd n 9 (by decide) (by decide) _) (fun _ => via_ite' .rfl (fun _ => rfl) fun _ => via_cell n id)
        fun _ => via_readImage n ..
  all_goals exact via_base n _
theorem via_ask (z : Ora T) : (ask ld lv s z).via ρ = (ask ld lv' (put σ s) z).via ρ' := by
  cases z
  case h x => exact via_read ld σ n x
  case a => exact via_ite' (lvAnd n 11 (by decide) (by decide) _) (fun _ => rfl) fun _ => via_base n _
  all_goals exact via_base n _
theorem like_drawOf (m W x) : Like ρ ρ' id (drawOf lv s m W x) (drawOf lv' (put σ s) m W x) := by
  have a := n.three; have b := three' n
  exact (Like.got _).both fun _ => .ite (by omega) (fun _ => .up (via_cell n id)) fun c => by omega
omit n in
theorem like_starOf (a) : Like ρ ρ' id (starOf s a) (starOf (put σ s) a) :=
  (Like.must .rfl).both fun _ => (Like.got _).both fun _ => (Like.got _).discard.both fun _ => .pure rfl
theorem like_coinOf : Like ρ ρ' id (coinOf lv s) (coinOf lv' (put σ s)) := by
  have a := n.three; have b := three' n
  exact (Like.got _).both fun _ => .ite (by omega) (fun _ => .up (via_cell n id)) fun c => by omega
theorem like_siOf (W) : Like ρ ρ' id (siOf ld lv s W) (siOf ld lv' (put σ s) W) := by
  have a := n.three; have b := three' n
  exact (like_starOf σ _).both fun _ => .ite (by omega) (fun _ => .up (via_cell n id)) fun c => by omega
theorem like_triesOf (key sid l used) : Like ρ ρ' id (triesOf (T := T) C' key sid l used) (triesOf C' key sid l used) := by
  induction l generalizing used with
  | nil => rfl
  | cons r l ih =>
    refine (Like.up (via_base n _)).both fun lab => (Like.must .rfl).both fun _ => ?_
    cases G.dist.draw (G.W.prf.use key (.piece lab))
    · rfl
    · exact .ite .rfl (fun _ => rfl) fun _ => ih _
omit n in
theorem starOf_eq (s : Box' T) (a : Party G) : starOf s a = got (starAt s a) := by
  unfold starOf starAt must
  split_ifs
  · cases s.star with
    | none => rfl
    | some ms =>
      change (discard (got (s.made (ms a))) >>= fun _ => pure (ms a)) = got (if (s.made (ms a)).isSome then some (ms a) else none)
      cases s.made (ms a) <;> rfl
  · rfl
omit n in
theorem starAt_some {s : Box' T} {a : Party G} {m : ℕ} (h : starAt s a = some m) :
    Honest a ∧ (s.made m).isSome ∧ ∃ ms ∈ s.star, ms a = m := by
  unfold starAt at h; split_ifs at h with c
  simp only [Option.filter_eq_some_iff, Option.map_eq_some_iff] at h
  exact ⟨c, h.2, h.1⟩
end Rime.Estimates.Repair.Still.Keygen.Kem
