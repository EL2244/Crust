import KeyMoves.Bytes.Proof.CoreBase

/-! # Each new call of the namer reads an unread place of the table -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal

section
variable {Q α σ τ : Type} {R : Q → Type}
/-- A host read through a map of states, on the states of an invariant. -/
theorem lawWith_abs_inv {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ) {Inv : σ → Prop}
    (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s) ∧ ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) {s} (hs : Inv s) :
    (lawWith h p s).map (fun r => (r.1, abs r.2)) = lawWith h' p (abs s) := by
  induction p generalizing s with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih _ hs]
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, ← (e x s hs).1, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 ((e x s hs).2 r hr)
variable {Z : Type} {V : Z → Type} {t t' : Common.Tab V} {z y : Z} {v : V z}
/-- The table with one more entry. -/
def put (t : Common.Tab V) (z : Z) (v : V z) : Common.Tab V := update t z (some v)
theorem eq_put (h : t' z = some v) (h' : ∀ y, y ≠ z → t' y = t y) : t' = put t z v := eq_update_iff.2 ⟨h, h'⟩
theorem put_ne_none (h : put t z v y ≠ none) : y = z ∨ t y ≠ none := by
  by_cases e : y = z
  exacts [.inl e, .inr (by rwa [put, update_of_ne e] at h)]
theorem ro_put (ν : (z : Z) → PMF (V z)) (h : t z = none) : ro ν z t = (ν z).map fun v => (v, put t z v) := ro_none ν h
end

variable {T : Sorts} {F : Frame T} (G : Scene F)
def Term.isSig : Term T → Bool | .sig .. => true | _ => false
def Term.isSpare : Term T → Bool | .spare _ => true | _ => false
/-- The law of an entry that holds no signature. -/
def Scene.blank : PMF (Raw F) := G.law (.spare 0)
theorem Scene.law_blank {σ : Term T} (h : σ.isSig = false) : G.law σ = G.blank := by cases σ <;> first | exact Bool.noConfusion h | rfl
theorem Scene.mean_law (σ : Term T) (φ : Raw F → ℝ≥0∞) : mean (G.law σ) φ = mean (unif (Val (On T))) fun a => mean (unif (Fin (2 ^ F.bits))) fun b =>
    mean (unif F.suite.Coins) fun c => mean (unif GyreHelped.Links.Key) fun d =>
      mean (match σ with | .sig _ p d => G.signLaw p d | _ => .pure 0) fun e : ℕ => φ ⟨a, b, c, d, e⟩ := by
  refine (mean_bind ..).trans (congrArg _ (funext fun a => (mean_bind ..).trans (congrArg _ (funext fun b => (mean_bind ..).trans (congrArg _ (funext fun c =>
    (mean_bind ..).trans (congrArg _ (funext fun d => ?_))))))))
  cases σ <;> exact (mean_bind ..).trans (congrArg _ (funext fun e => mean_pure ..))
theorem blank_val : G.blank.map (·.val) = unif _ := ext_mean fun φ => by simp only [mean_map, Scene.blank, Scene.mean_law, mean_const]
theorem blank_str : G.blank.map (·.str) = unif _ := ext_mean fun φ => by simp only [mean_map, Scene.blank, Scene.mean_law, mean_const]
theorem blank_coins : G.blank.map (·.coins) = unif _ := ext_mean fun φ => by simp only [mean_map, Scene.blank, Scene.mean_law, mean_const]
theorem blank_secret : G.blank.map (·.secret) = unif _ := ext_mean fun φ => by simp only [mean_map, Scene.blank, Scene.mean_law, mean_const]
theorem law_sig (n p d : ℕ) : (G.law (.sig n p d)).map (·.sig) = G.signLaw p d := ext_mean fun φ => by simp only [mean_map, Scene.mean_law, mean_const]
theorem flip_flip (a : Fin (2 ^ F.bits)) (n : ℕ) : flip (flip a n) n = a := Fin.ext (by simp [flip])
theorem blank_flip (n : ℕ) : G.blank.map (fun r => flip r.str n) = unif _ := by
  rw [show (fun r : Raw F => flip r.str n) = (flip · n) ∘ (·.str) from rfl, ← PMF.map_comp, blank_str]
  exact unif_map_equiv (Involutive.toPerm (flip · n) (flip_flip · n))

abbrev Read' (F : Frame T) := Common.Tab (Spot.Val F)
/-- Each place of the table that was read is named, seen or an earlier signature. -/
structure Tidy (u : Store F) (t : Read' F) : Prop where
  terms : ∀ σ, t (.inr σ) ≠ none → u.book.Has σ ∨ ∃ n p d, σ = .sig n p d ∧ n < u.signed.length
  seen : ∀ y, t (.inl y) ≠ none → y ∈ u.seen
  spare : ∀ n, u.book.Has (.spare n) → n < u.named.length
  sig : ∀ σ, u.book.Has σ → σ.isSig = false
def Store.pick (u : Store F) (σ : Term T) : Term T := if u.book.Has σ then .spare u.named.length else σ
def Store.note (u : Store F) (σ : Term T) (r : Raw F) : Store F := { u with book.got := update u.book.got (u.pick σ) (some r), named := u.pick σ :: u.named }
variable {G} {u : Store F} {t : Read' F} {σ : Term T}
theorem fresh_law (h : Tidy u t) (a : σ.isSig = false) (b : σ.isSpare = false ∨ σ = .spare u.named.length) :
    lawWith (ro G.laws) (u.fresh σ) t = G.blank.map (fun r => ((r, u.note σ r), put t (.inr (u.pick σ)) r)) ∧
      ∀ r, Tidy (u.note σ r) (put t (.inr (u.pick σ)) r) := by
  have sg : (u.pick σ).isSig = false := by unfold Store.pick; split; exacts [rfl, a]
  have new : ¬ u.book.Has (u.pick σ) := by
    unfold Store.pick; split
    exacts [fun e => (h.spare _ e).false, ‹_›]
  have has {r σ'} : (u.note σ r).book.Has σ' ↔ σ' = u.pick σ ∨ u.book.Has σ' := by
    by_cases e : σ' = u.pick σ <;> simp [Store.note, Book.Has, e]
  refine ⟨?_, fun r => ⟨fun σ' e => ?_, fun y e => ?_, fun n e => ?_, fun σ' e => ?_⟩⟩
  · have : t (.inr (u.pick σ)) = none := by_contra fun e => (h.terms _ e).elim new fun ⟨_, _, _, e, _⟩ => by rw [e] at sg; cases sg
    show lawWith _ ((fun r => (r, u.note σ r)) <$> call (R := Spot.Val F) (.inr (u.pick σ))) t = _
    rw [lawWith_map, lawWith_call, ro_put _ this, PMF.map_comp, ← G.law_blank sg]; rfl
  · exact (put_ne_none e).elim (fun e => .inl (has.2 (.inl (Sum.inr.inj e)))) fun e => (h.terms _ e).imp_left fun e => has.2 (.inr e)
  · exact h.seen y ((put_ne_none e).resolve_left Sum.inl_ne_inr)
  · refine Nat.lt_succ_of_le ((has.1 e).elim (fun e => ?_) fun e => (h.spare n e).le)
    unfold Store.pick at e; split at e
    · cases e; rfl
    · subst e; rcases b with b | b <;> cases b; rfl
  · exact (has.1 e).elim (· ▸ sg) (h.sig _)
theorem book_term (b : Book F) (o : Ora T) : (b.term G o).isSig = false ∧ (b.term G o).isSpare = false := by
  cases o <;> simp only [Book.term] <;> repeat' first | exact ⟨rfl, rfl⟩ | split
theorem store_term (o : Ora T) : (u.term G o).1.isSig = false ∧ (u.term G o).1.isSpare = false := by
  cases o <;> simp only [Store.term] <;> repeat' first | exact book_term u.book _ | exact ⟨rfl, rfl⟩ | split | dsimp only
theorem spot_term {b : Book F} {z} (h : b.spot G z = .inr σ) : σ.isSig = false ∧ σ.isSpare = false := by
  unfold Book.spot at h
  repeat' first | (cases h; exact ⟨rfl, rfl⟩) | cases h | split at h

end KeyMoves.Bytes
