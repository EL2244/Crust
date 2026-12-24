import Refine.MoulinMajorityFull.Proof.CoordinatorPackedAt
open _root_.Rust MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {d : coordinator.Relay} {D D₀ : RunState G} {b : Board G} {first : link.received.Received}
open Refine.MoulinMajorityFull.Coordinator.AtRunState' Refine.MoulinMajorityFull.PackedRun
open MoulinMajority.ByteBlame.Road (Batch)
namespace AtRunState'
theorem forall₂_idx {α β} {R : α → β → Prop} {l : List α} {l' : List β} (e : l.length = l'.length)
    (h : ∀ (k : ℕ) a b, l[k]? = some a → l'[k]? = some b → R a b) : List.Forall₂ R l l' :=
  List.forall₂_iff_get.2 ⟨e, fun k h1 h2 => h k _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)⟩
theorem give_fields (hb : Batch t) (z : t.slots ≠ 0) {n} (lo : 3 ≤ n) (hi : n ≤ 11) : let F := t.rounds.getD (n - 1) []
    (codeFields F)[giveAt n]? = some (.packed n) ∧ (∀ (k : ℕ) m, (codeFields F)[k]? = some (.packed m) → k = giveAt n) ∧
    (∀ (k : ℕ) f, (codeFields F)[k]? = some f → Added f → n = 3 ∧ f = .word 64 ∨ n = 7 ∧ f = .image (1536 * t.attempts)) ∧
    (∀ f ∈ F, ∀ a b x y, f ≠ .echo "locked" a b x y) ∧ F[giveAt n]? = some (.packed n) := by
  obtain ⟨S, key, ⟨K, _ | k, w⟩, rfl⟩ := hb.form
  · exact (z rfl).elim
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · interval_cases n <;> rfl
  · rintro (_ | _ | _ | _ | k) m <;> interval_cases n <;> simp [Task.rounds, codeFields, giveAt]
  · rintro (_ | _ | _ | _ | k) f <;> interval_cases n <;> simp [Task.rounds, codeFields, Task.attempts] <;> rintro rfl <;> simp [Added]
  · interval_cases n <;> simp [Task.rounds]
  · interval_cases n <;> rfl
end AtRunState'
variable [X : MoulinMajority.Rust.Ext]
theorem give_boards (z : D₀.l.task.slots ≠ 0) {n} {γ : ℕ → Broadcast G} {g shows fs dt bd i} (A : PackedAt D₀ first n d D) (lo : 3 ≤ n) (hi : n ≤ 11) (hγ : 4 ≤ n → γ 3 = D.drawn)
    (gr : GroundIs false D₀.l.task D.told g) (sh : ShowsAre D₀.l.task (γ 3) n shows) (fa : FieldsAre D₀.l.task n g shows (fs : alloc.vec.Vec wire.Field).val)
    (ed : owned (dt : alloc.vec.Vec (alloc.vec.Vec U8)).val = (codeFields (D₀.l.task.rounds.getD (n - 1) [])).map
      (entryAt false D₀.l.task i (X.ora (.a D₀.key.rho)) views D bd)) :
    ∃ w, Boards X.toTables D₀.l.task d fs dt false true D .other (earlyBoard D w) := by
  obtain ⟨A, tf, -⟩ := A
  obtain ⟨e, et, -⟩ := A.runState
  have nx : D.l.n = n - 1 := by have := A.next; omega
  have ky := A.same.1
  rw [← et] at z gr sh fa ed tf e ⊢
  have game := fa.game
  rw [← nx] at ed game
  obtain ⟨g1, g2, g3, g4, -⟩ := give_fields e.group.batch z lo hi
  rw [← nx] at g1 g2 g3 g4
  obtain ⟨w, hw⟩ : ∃ w, Computes X.toTables D.word w := by
    unfold RunState.word; dsimp only
    split_ifs <;> first | exact ⟨_, computes_pure _⟩ | exact ⟨_, (computes_ora _).map _⟩
  have at' (k : ℕ) (f) (u : (codeFields (D.l.task.rounds.getD D.l.n []))[k]? = some f) :
      (owned dt.val).getD k [] = entryAt false D.l.task i (X.ora (.a D₀.key.rho)) views D bd f := by
    rw [ed, List.getD_eq_getElem?_getD, List.getElem?_map, u]; rfl
  have nf : ¬ (D.l.task.slots = 0 ∨ D.l.n < 2 ∨ 10 < D.l.n) := by omega
  obtain ⟨c, ec, c1, c2, c3⟩ := fa.give
  obtain ⟨-, x, gx, ex⟩ := gr.coord rfl
  refine ⟨w, early_boards e A.before (by rw [if_neg z]; omega) (by simpa [show (D.l.n = 2) = (n = 3) by simp; omega] using game)
    (fun c m => (fa.thin c m).2.1) (fun c m => (fa.thin c m).1.trans (by decide)) hw (fun k f u a => ?_)
    (forall₂_idx game.length_eq fun k c' f u v => ?_) (fun k m u _ => (at' k _ u).trans (if_neg nf).symm) (fun _ _ _ => ?_)
    (read_of ⟨c, List.mem_of_getElem? ec, (fa.thin c (List.mem_of_getElem? ec)).2.2⟩ g4)⟩
  · rw [at' k f u]
    rcases g3 k f u a with ⟨n3, rfl⟩ | ⟨n7, rfl⟩
    · exact computes_eq ((word_early A.before).2 (by omega)) hw
    · refine computes_eq ?_ hw
      unfold RunState.word; dsimp only
      rw [if_neg (by simp [A.before.attempts]), if_neg (by omega), if_neg (by omega), if_pos z, if_pos (by omega), ← ky]
      exact (computes_ora _).map _
  · cases f <;> try trivial
    rename_i m
    obtain rfl := g2 k m v
    obtain rfl : m = n := by rw [g1] at v; cases v; rfl
    obtain rfl : c' = c := by simpa [ec] using u.symm
    have th := fa.thin _ (List.mem_of_getElem? ec)
    refine ⟨⟨th.1, th.2.1⟩, ?_⟩
    rw [if_neg (by omega)]
    refine ⟨c3, ⟨x, c2.trans gx, _, gr.shape, ex⟩, γ 3, ⟨c1 ▸ sh.flat, c1 ▸ sh.each, c1 ▸ sh.three, c1 ▸ sh.six⟩, (if_neg nf).trans ?_⟩
    rw [show D.l.n + 1 = m by omega, Packed.opensIn, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    by_cases m3 : m = 3
    · subst m3; simp [coverOf, Packed.ahead]
    · rw [hγ (by omega)]; rfl
  · obtain ⟨v, ev⟩ := tf lo
    exact ⟨v, (if_neg nf).trans ev⟩
end Refine.MoulinMajorityFull.Coordinator
