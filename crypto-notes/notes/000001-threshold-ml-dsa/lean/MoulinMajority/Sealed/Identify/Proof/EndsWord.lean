import MoulinMajority.Sealed.Identify.Ends
import MoulinMajority.Sealed.Identify.Proof.SureLate
import MoulinMajority.Proof.Correct.Arithmetic
/-! # The public part of a commitment is the image of the public part of the nonce -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
theorem Gives.all {o : Table G} {p : Coordinator D α} {f : α → Coordinator D β} {Q : β → Held G → St D → Prop} (u : ∀ a m z, Gives o (f a) m z Q) :
    Gives o (p >>= f) m z Q := Gives.bind ((show Gives o p m z fun _ _ _ => True from Wp.trivial).mono fun a m z _ => u a m z)
def wordOf (t : Task G) (A : Mat) (h : RoundLog G) : Vals := if t.slots = 0 then
  ofQ fun k => nth (imageOf A (after (2816 * candidateOf t (h.rounds[2]?.elim {} (·.2.broadcast)) (k / 1536)) (h.roundingSum t))) (k % 1536) else h.word t A
theorem wordOf_congr (A : Mat) {h h' : RoundLog G} (e : ∀ n < if t.slots = 0 then 3 else 6, h'.rounds[n]? = h.rounds[n]?) : wordOf t A h' = wordOf t A h := by
  unfold wordOf
  split_ifs at e ⊢
  · unfold RoundLog.roundingSum; rw [e 2 (by omega)]
  · unfold RoundLog.word RoundLog.read RoundLog.roundingSum; rw [e 1 (by omega), e 2 (by omega), e 5 (by omega)]
def WordOk (t : Task G) (A : Mat) (h : RoundLog G) : Prop := ∀ y ∈ h.rounds[if t.slots = 0 then 3 else 6]?, y.2.broadcast.word = wordOf t A h
theorem WordOk.next {A} {l l' : RoundLog G} {y} (u : WordOk t A l) (e : l'.rounds = l.rounds ++ [y])
    (new : l.rounds.length = (if t.slots = 0 then 3 else 6) → y.2.broadcast.word = wordOf t A l) : WordOk t A l' := fun x hx => by
  generalize hn : (if t.slots = 0 then 3 else 6) = n at *
  have le : n ≤ l.rounds.length := by have := (List.getElem?_eq_some_iff.1 hx).1; rw [e] at this; simp at this; omega
  rw [wordOf_congr A (h := l) fun k hk => by rw [e, List.getElem?_append_left (by omega)]]
  rw [e] at hx
  rcases le.lt_or_eq with lt | eq
  · exact u x (by rw [hn]; rwa [Option.mem_def, List.getElem?_append_left lt] at hx)
  · rw [eq, Option.mem_def, List.getElem?_concat_length] at hx; cases hx; exact new eq.symm
theorem early_word {key} (p : PreCommit G (PrepResult G)) : ∀ (h : Record G) x m (z : St D), WordOk t (ora w (.a key.rho)) h.log →
    Gives w.o (early (D := D) dec t key c p h x) m z fun y _ _ => ∀ κ h' x', y = .inr (κ, h', x') → WordOk t (ora w (.a key.rho)) h'.log := by
  have left {p : Coordinator D (Finding G)} {m z} : Gives w.o (Sum.inl <$> p) m z fun (y : Finding G ⊕ PrepResult G × Record G × (Party G → Input G V)) _ _ =>
      ∀ κ h' x', y = .inr (κ, h', x') → WordOk t (ora w (.a key.rho)) h'.log := Gives.map ((show Gives w.o p m z fun _ _ _ => True from Wp.trivial).mono fun _ _ _ _ => nofun)
  induction p with
  | done κ => exact fun _ _ _ _ u => Gives.pure fun _ _ _ e => by cases e; exact u
  | fail => exact fun _ _ _ _ _ => left
  | ask z => exact z.elim
  | send s k ih =>
    intro h x m z ok
    rw [early]
    refine Gives.all fun y m z => ?_
    extract_lets jp
    have u (r) (hr : ∀ y ∈ r.getRight?, y.1.log = h.log) (m z) : Gives w.o (jp r) m z fun y _ _ => ∀ κ h' x', y = .inr (κ, h', x') → WordOk t (ora w (.a key.rho)) h'.log := by
      unfold jp
      split
      swap
      · exact Gives.pure nofun
      rename_i h₁ m₁
      have e : h₁.log = h.log := hr _ rfl
      extract_lets b jp₁
      have u₁ (r) (hw : h.log.rounds.length = (if t.slots = 0 then 3 else 6) → r.word = wordOf t (ora w (.a key.rho)) h.log) (m z) :
          Gives w.o (jp₁ r) m z fun y _ _ => ∀ κ h' x', y = .inr (κ, h', x') → WordOk t (ora w (.a key.rho)) h'.log := by
        unfold jp₁
        extract_lets v v' jp₂
        have u₂ (names m z) : Gives w.o (jp₂ names) m z fun y _ _ => ∀ κ h' x', y = .inr (κ, h', x') → WordOk t (ora w (.a key.rho)) h'.log := by
          unfold jp₂
          split
          · exact Gives.pure nofun
          refine Gives.bind (Gives.all fun _ _ _ => Gives.bind (Gives.point (Gives.pure ?_)))
          dsimp only
          split
          · exact left
          · exact ih _ _ _ _ _ _ (ok.next (by rw [e]) fun a => (show v'.broadcast.word = r.word by unfold v'; split <;> rfl).trans (hw a))
        split
        exacts [Gives.all u₂, Gives.all u₂]
      have call' {f : Mat → Broadcast G} {m z} (a : h.log.rounds.length = (if t.slots = 0 then 3 else 6) → (f (ora w (.a key.rho))).word = wordOf t (ora w (.a key.rho)) h.log) :
          Gives w.o ((f <$> oracles (call (Ora.a key.rho))) >>= jp₁) m z fun y _ _ => ∀ κ h' x', y = .inr (κ, h', x') → WordOk t (ora w (.a key.rho)) h'.log :=
        Gives.bind (Gives.map (Gives.oracles (fun _ => trivial) (u₁ _ a _ _)))
      split
      · rename_i a; exact call' fun _ => by rw [wordOf, if_neg a.1, e]
      rename_i n6
      split
      · rename_i a; exact Gives.bind (Gives.pure (u₁ _ (fun l => (n6 ⟨a.1, by rwa [if_neg a.1] at l⟩).elim) _ _))
      rename_i n3
      have plain (l : h.log.rounds.length = if t.slots = 0 then 3 else 6) : t.slots = 0 ∧ h.log.rounds.length = 3 := by
        split_ifs at l with a
        exacts [⟨a, l⟩, (n6 ⟨a, l⟩).elim]
      split
      · rename_i a; exact Gives.bind (Gives.pure (u₁ _ (fun l => by have := (plain l).2; omega) _ _))
      · rename_i a; exact Gives.all fun _ _ _ => u₁ _ (fun l => by have := (plain l).2; omega) _ _
      · refine call' fun l => ?_
        rw [wordOf, if_pos (plain l).1, e, List.getLast?_eq_getElem?, (plain l).2]
      · rename_i a; exact Gives.bind (Gives.pure (u₁ _ (fun l => (a (plain l).2).elim) _ _))
    split
    · refine Gives.bind ?_
      rcases e : Record.dealt t h y with f | ⟨h₁, m₁⟩
      · exact Gives.pure (u (.inl f) nofun _ _)
      have l : h₁.log = h.log := by
        unfold Record.dealt at e; dsimp only at e
        split at e <;> cases e; rfl
      refine Gives.map ((show Gives w.o (salted ⟨t, c, h₁, fun j => (m₁ j).1.1⟩) m z fun a _ _ => a.log = h₁.log from fun _ _ _ => Eq.refl h₁.log).mono fun a _ _ e' => ?_)
      exact u (.inr (a, m₁)) (fun _ e => by cases e; exact e'.trans l) _ _
    · exact Gives.bind (Gives.map ((show Gives w.o _ m z fun _ _ _ => True from Wp.trivial).mono fun a _ _ _ => u _ (fun y e => by cases a <;> cases e; rfl) _ _))
theorem image_part {A : Mat} {l : RoundLog G} (ok : WordOk t A l) (long : (if t.slots = 0 then 3 else 6) < l.rounds.length) {told τ x} (e : told τ = some x) :
    (fun k : Fin (6 * 256) => ((l.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word) : Vals) (1536 * τ + k)).2 + Common.image A (rounded t.afterCommit x 0) k) =
      A.app (publicNonce t l told τ).1 + (publicNonce t l told τ).2 := by
  funext k
  have lt := k.2
  have d : (1536 * τ + k) / 1536 = τ ∧ (1536 * τ + k) % 1536 = k := by omega
  have rd : rounded t.afterCommit x 0 = rounded t x 0 := by unfold rounded; rw [Task.after_row]
  have md {n} (x y : Vec n ℤ) : modq (x + y) = modq x + modq y := funext fun k => Int.cast_add ..
  have nt (u : Vec 6 Fq) : nth u k = u k := dif_pos lt
  rw [List.getElem?_eq_getElem long, Option.elim_some, ok _ (List.getElem?_eq_getElem long), rd]
  simp only [publicNonce, wordOf, e, Option.getD_some]
  split_ifs
  · simp only [ofQ, d.1, d.2, add_zero, Prod.fst_add, Prod.snd_add, Correct.app_add, Pi.add_apply, Common.image, imageOf, nt]
    rw [add_add_add_comm]
    rfl
  · simp only [RoundLog.word, ofQ, d.1, d.2, Prod.fst_add, Prod.snd_add, md, Correct.app_add, Pi.add_apply, Common.image, imageOf, nt]
    exact (fun a b c d e f : Fq => (by ring : a + b + (c + d) + (e + f) = a + (e + c) + (b + (f + d)))) _ _ _ _ _ _
end MoulinMajority.Sealed.Identify.Sure
