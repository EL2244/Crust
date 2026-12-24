import Graupel.Moves.Proof.RareCcaNear
/-! # States from which the capsule of a slot can no longer be found -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Cca
open Classical Finset Common Common.Hop
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {g : Table L kem} {w : Caps L kem} {v : Vault L kem}
  {x : Door L kem} {κ : Pairs L kem} {Q n : ℕ} {ρ : Room L} {l : List (Mark L kem.CT)} {s a d : Seat L} {dk : kem.DK}
  {y : kem.CT × Key} {j : Source L kem} {t : Bool × Vault L kem} {h : Label L kem.CT}

theorem turn_fallen : a ∈ (turn F g w x v).2.fallen ↔ a ∈ v.fallen ∨ ∃ z, x = .fall a z := by
  rcases x with ⟨b, ek, x⟩ | _ | _ | _ | _
  · have : (turn F g w (.key b ek x) v).2.fallen = v.fallen := by
      cases x <;> first | rfl | (simp only [turn, Vault.after]; split <;> rfl)
    simp [this]
  · simp [turn, more]
  · simp [turn, or_comm, eq_comm]
  all_goals simp [turn, Vault.join]
theorem hidden_turn (o : (turn F g w x v).2.Hidden h) : v.Hidden h := ⟨fun i => o.1 (turn_fallen.2 (.inl i)), fun i => o.2 (turn_fallen.2 (.inl i))⟩
theorem log_turn {e} (m : e ∈ v.log) : e ∈ (turn F g w x v).2.log := turn_log F g w x v ▸ List.mem_append_right _ m
theorem toward_turn : (turn F g w x v).2.toward s = (news F g w x v).countP (aims s) + v.toward s := by
  simp only [toward_eq, turn_log, List.countP_append]
theorem exists_equal {c : kem.CT} {m : List (Event L kem.CT)} (o : m.countP (equal c) ≠ 0) : ∃ K a b, .wrapped c K a b true ∈ m := by
  by_contra i; exact o (countP_equal.2 fun K a b z => i ⟨K, a, b, z⟩)
theorem le_toward : v.toward s ≤ (turn F g w x v).2.toward s := by rw [toward_turn]; omega
theorem slot_none (o : v.toward s ≤ n) : slot s n v.log = none := by
  rcases z : slot s n v.log with _ | _; exacts [rfl, absurd (slot_lt z) (by rw [← toward_eq]; omega)]
section
variable {ek r me fresh k tid} (b : Sane κ Q ρ (v, l)) (o : ρ.Lets (.key a ek (.send r me fresh k tid d)))
include b o
theorem send_plain {k' z} : .asked k' z ∉ news F g w (.key a ek (.send r me fresh k tid d)) v := by
  obtain ⟨h, k', -, -, -, z⟩ := trace_send (v := v) (me := me) (fresh := fresh) (k := k) (tid := tid) (mt (b.fallen a).1 o.1)
  simp [news_send, z]
/-- Coins that are read twice make a clash. -/
theorem repeat_clash {h' κ' u} (m : .used h' κ' (.capsule me fresh k tid) u ∈ v.log) :
    ¬ Calm (step F g (.key a ek (.send r me fresh k tid d)) (v, l)).2.2 := fun c => by
  obtain ⟨h, k', -, -, -, z⟩ := trace_send (v := v) (me := me) (fresh := fresh) (k := k) (tid := tid) (mt (b.fallen a).1 o.1)
  simp only [step, added, news_send, z, noted, List.map_cons, List.nil_append, List.cons_append] at c
  have m' : Mark.Uses h' κ' (.capsule me fresh k tid) (.event (.used h' κ' (.capsule me fresh k tid) u)) := by
    cases u; exacts [.inr rfl, .inl ⟨rfl, rfl, rfl⟩]
  have i := List.mem_append_right (List.map Mark.event [] ++ warned l v (.key a ek (.send r me fresh k tid d))) (b.mem.2 m)
  refine c.tail.head (.inr (.inr ⟨h, k', _, .inl ⟨rfl, rfl, rfl⟩, ?_⟩))
  by_cases e : h' = h
  · subst e
    by_cases e' : κ' = k'
    · exact .inr (.inr (.inr (.inr (.inl ⟨trivial, _, i, e' ▸ m'⟩))))
    · exact .inr (.inr (.inl ⟨κ', e', _, _, i, m'⟩))
  · exact .inl ⟨id, h', e, κ', _, rfl, _, i, m'⟩
/-- A capsule for an honest machine that was made or opened before is a rare event. -/
theorem twin_luck (f : d ∉ v.fallen) (m : v.log.countP (equal (capsule g .own v a ek me fresh k tid d).1) ≠ 0 ∨
    .opened d (capsule g .own v a ek me fresh k tid d).1 ∈ l) : ¬ Calm (step F g (.key a ek (.send r me fresh k tid d)) (v, l)).2.2 := fun c => by
  simp only [step, added, news_send, noted, List.map_cons, List.nil_append, List.cons_append, decide_eq_true f] at c
  rcases m with m | m
  · obtain ⟨K, a', b', m⟩ := exists_equal m
    exact c.head (.inl (.inr (.inr (.inl ⟨_, _, _, _, K, a', b', rfl, .inl (List.mem_append_right _ (b.mem.2 m))⟩))))
  · exact c.head (.inl (.inr (.inr (.inl ⟨_, _, _, _, 0, a, a, rfl, .inr (List.mem_append_right _ m)⟩))))
end
theorem news_wrapped {c K} {u : Bool} (m : .wrapped c K a d u ∈ news F g w x v) : ∃ ek r me fresh k tid, x = .key a ek (.send r me fresh k tid d) ∧
    c = (capsule g w v a ek me fresh k tid d).1 ∧ (u ↔ d ∉ v.fallen) := by
  rcases news_aims (F := F) (g := g) (w := w) (v := v) (x := x) d with z | ⟨a', ek, r, me, fresh, k, tid, rfl⟩
  · exact absurd (by simp [aims]) (List.countP_eq_zero.1 z _ m)
  rcases List.mem_cons.1 (news_send .. ▸ m) with m | m
  · cases m; exact ⟨_, _, _, _, _, _, rfl, rfl, by simp⟩
  · exact (quiet_marks _ m).elim
/-- So is a second capsule that equals c. -/
theorem twice_luck (b : Sane κ Q ρ (v, l)) (o : ρ.Lets x) {c} (i : v.log.countP (equal c) < 2) (i' : 2 ≤ (turn F g .own x v).2.log.countP (equal c)) :
    ¬ Calm (step F g x (v, l)).2.2 ∧ ∀ k z, .asked k z ∉ news F g .own x v := by
  rw [turn_log, List.countP_append] at i'
  obtain ⟨K, a, d, m⟩ := exists_equal (c := c) (m := news F g .own x v) (by omega)
  obtain ⟨ek, r, me, fresh, k, tid, rfl, rfl, f⟩ := news_wrapped m
  refine ⟨twin_luck b o (f.1 rfl) (.inl ?_), fun _ _ => send_plain b o⟩
  have : (trace v a (coinAt a me) (.capsule me fresh k tid)).countP (equal (capsule g .own v a ek me fresh k tid d).1) = 0 :=
    countP_equal.2 fun _ _ _ m => quiet_marks _ m
  rw [news_send, List.countP_cons, this] at i'
  split at i' <;> omega
/-- The game on hidden keys can no longer find the capsule y in the slot with the source j. -/
def Spoilt (s : Seat L) (n : ℕ) (y : kem.CT × Key) (j : Source L kem) (z : St L kem) : Prop :=
  ¬ Calm z.2 ∨ ¬ Shut z.2 (star s y.1 j) ∨ slot s n z.1.log ≠ some (y, j) ∧ (n < z.1.toward s ∨ ¬ z.1.Hidden j.h ∨
    (∃ k, .used j.h k j.x true ∈ z.1.log) ∨ z.1.log.countP (equal y.1) ≠ 0 ∨ .opened s y.1 ∈ z.2)
theorem Spoilt.step (b : Sane κ Q ρ (v, l)) (o : ρ.Lets x) (p : Spoilt s n y j (v, l)) :
    Spoilt s n y j (step F g x (v, l)).2 ∧ (Found s n y j (step F g x (v, l)).2.2 → Found s n y j l) := by
  refine ⟨?_, fun f => (found_step b f).resolve_right fun ⟨c, c', c'', _⟩ => p.elim (· c) (·.elim (· c') (·.1 c''))⟩
  rcases p with p | p | ⟨p, p'⟩
  · exact .inl fun c => p (c.suffix (List.suffix_append ..))
  · exact .inr (.inl fun c => p ⟨fun i => c.1 (List.mem_append_right _ i), fun i => c.2 (List.mem_append_right _ i)⟩)
  by_cases z : slot s n (turn F g .own x v).2.log = some (y, j)
  · obtain ⟨c, c', f, f', ek, r, rfl, -, rfl⟩ := (slot_news (turn_log F g .own x v ▸ z)).resolve_left p
    rcases p' with p' | p' | ⟨_, p'⟩ | p' | p'
    · exact absurd c p'.ne'
    · exact absurd f' p'
    · exact .inl (repeat_clash b o p')
    · exact absurd c' p'
    · exact .inl (twin_luck b o f (.inr p'))
  refine .inr (.inr ⟨z, p'.imp (·.trans_le le_toward) (.imp (mt hidden_turn) (.imp (.imp fun _ => log_turn) (.imp (fun i => ?_) (List.mem_append_right _))))⟩)
  simp only [Rare.step, turn_log, List.countP_append] at i ⊢; omega
/-- The reduction accepts with this source, or can no longer do so. -/
def Took (s : Seat L) (n : ℕ) (y : kem.CT × Key) (j : Source L kem) (t : Bool × Vault L kem) : Prop :=
  Accepts s n y t.2 ∧ slot s n t.2.log = some (y, j)
def Lost (s : Seat L) (n : ℕ) (y : kem.CT × Key) (j : Source L kem) (t : Bool × Vault L kem) : Prop :=
  slot s n t.2.log ≠ some (y, j) ∧ (t.1 ∨ n < t.2.toward s ∨ ¬ t.2.Hidden j.h ∨ ∃ k, .used j.h k j.x true ∈ t.2.log)
theorem probed_cases : (probed F s n dk y g x t).2 = (true, t.2) ∨ ¬ t.1 ∧ ¬ Stops s n y t.2 x ∧
    ¬ Twice y (turn F g (swapped s n dk y) x t.2).2 ∧ (probed F s n dk y g x t).2 = (false, (turn F g (swapped s n dk y) x t.2).2) := by
  unfold probed
  split
  · exact .inl rfl
  · rename_i o; dsimp only; split; exacts [.inl rfl, .inr ⟨fun i => o (.inl i), fun i => o (.inr i), ‹_›, rfl⟩]
theorem Took.step (p : Took s n y j t) : Took s n y j (probed F s n dk y g x t).2 := by
  rcases probed_cases (F := F) with z | ⟨-, -, -, z⟩ <;> rw [z]
  · exact p
  · obtain ⟨⟨a, x', m, b⟩, c⟩ := p
    exact ⟨⟨a.trans_le le_toward, x', log_turn m, b⟩, turn_log F .. ▸ slot_append c _⟩
theorem Lost.step (p : Lost s n y j t) : Lost s n y j (probed F s n dk y g x t).2 := by
  rcases probed_cases (F := F) with z | ⟨f, o, -, z⟩ <;> rw [z]
  · exact ⟨p.1, .inl rfl⟩
  refine ⟨fun i => ?_, .inr ((p.2.resolve_left f).imp (·.trans_le le_toward)
    (.imp (mt hidden_turn) (.imp fun _ => log_turn)))⟩
  obtain ⟨c, -, -, f', ek, r, rfl, -⟩ := (slot_news (turn_log F .. ▸ i)).resolve_left p.1
  rcases p.2.resolve_left f with p | p | ⟨_, p⟩
  exacts [p.ne' c, p f', o ⟨_, _, _, p⟩]
end Graupel.Reshare.Moves.Rare.Cca
