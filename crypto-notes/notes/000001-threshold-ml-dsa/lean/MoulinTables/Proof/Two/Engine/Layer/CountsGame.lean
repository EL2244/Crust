import MoulinTables.Proof.Two.Engine.Layer.Counts
import MoulinTables.Proof.Two.Engine.Layer.Tallies

/-! # The calls of the game on keys and of the translator, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Keying
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Layer
open MoulinTables.Run.Local (leaves_map leaves_seq leaves_ite)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} {α : Type}

/-! ## The game -/
section Game
variable {w : V.Call → ℕ} {N : ℕ} {key : Key}
/-- The weight on all calls of honest code. -/
abbrev wide (L : Layers V) (w : V.Call → ℕ) : Big L → ℕ := Sum.elim (Sum.elim (Sum.elim w fun _ => 0) fun _ => 0) fun _ => 0
theorem free_send (m k j chals t A y l) : (L.send m k j chals t A y l).Spent (wide L w) 0 :=
  Spend.zero (free_pads (fun _ => spent_ask _ le_rfl) ..) fun _ => Spend.zero (free_bare (fun _ => rfl) ..) fun _ =>
    Spend.zero (free_streams (fun _ => rfl) ..) fun _ => trivial
theorem play_spent {r n : ℕ} (store : ∀ k l v y, w (.inl (.inr (.run (.store k l v y)))) = 0) (result : ∀ j n, w (.inl (.inr (.run (.result j n)))) = 0)
    (read : ∀ j a x, w (.inl (.inr (.stream j a x))) ≤ r) {P : KeyShown → L.Player (Bytes × Sig)}
    (hP : ∀ y, (P y).Spent (fun | .inl _ => 0 | .inr x => handed (wide L w) x.1) n) : (L.play N P).Spent w (n + p.N * r * p.N) := by
  refine Spend.aside _ (Spend.aside _ (Spend.aside _ fun key y => ?_))
  show Prog.Spent (wide L w) (Prog.serve (σ := F.Home × L.Rings) _ (P y) ({ fixed := True }, fun _ => none) >>= _) _
  refine Spend.last ?_ fun _ => free_last (fun _ => rfl) key _ _
  rw [← congrArg (p.N * r * ·) (unread_first (L := L))]
  refine spent_stock (fun s : F.Home × L.Rings => p.N * r * unread s.2) ?_ (hP y) _
  rintro (z | ⟨x, hx⟩) ⟨s, k⟩ m γ f hf
  · refine stock_stays (c := 0) ?_ ?_ hf
    exacts [Spend.map (free_hashed (fun _ => rfl) z), leaves_map _ fun _ => le_rfl]
  by_cases pl : Plain x ∧ ∀ j, x ≠ .draw j
  · show Prog.Spent _ (L.turn N key 0 x (s, k) >>= f) _
    rw [turn_plain pl.1 pl.2]
    refine stock_stays ?_ ?_ hf
    exacts [Spend.map (turn_spent (fun _ => rfl) store result pl.1 s), leaves_map _ fun _ => le_rfl]
  cases x
  case fix | read => exact hx.elim
  case draw j =>
    refine stock_falls (turn_spent (x := .draw j) (fun _ => rfl) store result trivial s) (Run.Local.leaves_true _) (fun g _ => ?_) hf
    by_cases e : g.1.isSome ∧ k j = none
    · refine ⟨p.N * r, (falls e.2 (fun _ => none) _).1, ?_, ?_⟩ <;> simp only [if_pos e]
      exacts [Spend.last (Spend.each fun _ => spent_top _ (read ..)) fun _ => trivial, leaves_seq _ fun u => (falls e.2 u _).2]
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩ <;> simp only [if_neg e]
      exacts [trivial, le_rfl]
  case commit j a =>
    refine stock_stays (c := 0) ?_ ?_ hf <;> simp only [Layers.turn]
    · refine Spend.ite (Spend.zero (Spend.sample _ _) fun _ => Spend.zero (spent_ask _ le_rfl) fun _ => Spend.zero (spent_ask _ le_rfl) fun _ =>
        Spend.zero (free_parts (fun _ => spent_ask _ le_rfl) ..) fun _ => Spend.zero (free_send ..) fun _ => ?_) ?_ <;> trivial
    · refine leaves_ite (leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => ?_) ?_ <;> exact le_rfl
  case late x =>
    refine stock_stays (c := 0) ?_ ?_ hf <;> simp only [Layers.turn]
    · refine Spend.ite (Spend.zero (free_beside (fun _ => rfl) ..) fun u => ?_) (Spend.pure _ _)
      split
      exacts [Spend.zero (free_beside (fun _ => rfl) ..) fun _ => Spend.map (free_send ..), trivial]
    · refine leaves_ite (leaves_seq _ fun u => ?_) (by exact le_rfl)
      split
      exacts [leaves_seq _ fun _ => leaves_map _ fun _ => le_rfl, le_rfl]
  all_goals exact (pl ⟨trivial, nofun⟩).elim
theorem play_calls {o : V.Call → Bool} {c : Move L → Bool} {n} {P : KeyShown → L.Player (Bytes × Sig)} (h : ∀ y, (P y).Calls c n) (r : ℕ)
    (store : ∀ k l v y, o (.inl (.inr (.run (.store k l v y)))) = false) (result : ∀ j n, o (.inl (.inr (.run (.result j n)))) = false)
    (read : ∀ j a x, (o (.inl (.inr (.stream j a x)))).toNat ≤ r) (draw : ∀ j, o (.inl (.inr (.draw j (V.beside j)))) → c (.inr ⟨.draw j, trivial⟩))
    (start : ∀ j x, o (.inl (.inr (.run (.start j x ())))) → c (.inr ⟨.start j x, trivial⟩))
    (pass : ∀ (z : V.Post) h, o z.call → c (.inr ⟨.engine (.inl z), h⟩)) : (L.play N P).Calls o (n + p.N * r * p.N) := by
  refine Spend.calls (play_spent (fun _ _ _ _ => by rw [store]; rfl) (fun _ _ => by rw [result]; rfl) read fun y => Spend.of_le ?_ (.of_calls (h y)))
  rintro (z | ⟨z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | (z | z), hx⟩) <;> try exact Nat.zero_le _
  exacts [Bool.toNat_le_toNat (draw j), Bool.toNat_le_toNat (start j x), Bool.toNat_le_toNat (pass z hx)]
end Game

/-- **The counts of the game.** -/
theorem tallies : Tallies := fun p F C C' V L N P c q h => by
  have e : c.steps + p.N * 1 * p.N = c.steps + p.N ^ 2 := by ring
  have z (n : ℕ) : n + p.N * 0 * p.N = n := by simp
  have steps {o} (a b d f g i) : (L.play N P).Calls o (c.steps + p.N ^ 2) := e ▸ play_calls (fun w => (h w).steps) 1 a b d f g i
  have exact {o c' n} (u : ∀ y, (P y).Calls c' n) (a b d f g i) : (L.play N P).Calls o n := z n ▸ play_calls u 0 a b d f g i
  refine ⟨⟨⟨exact (fun w => Prog.Calls.none _ 0) ?_ ?_ ?_ ?_ ?_ ?_, steps ?_ ?_ ?_ ?_ ?_ ?_, steps ?_ ?_ ?_ ?_ ?_ ?_, steps ?_ ?_ ?_ ?_ ?_ ?_,
    Step.few_of_calls (o := fun | .inl (.inr (.run (.start ..))) => true | _ => false) ?_ (steps ?_ ?_ ?_ ?_ ?_ ?_)⟩,
    exact (fun w => (h w).raw) ?_ ?_ ?_ ?_ ?_ ?_, steps ?_ ?_ ?_ ?_ ?_ ?_⟩,
    exact (fun w => (h w).fn) ?_ ?_ ?_ ?_ ?_ ?_, fun o => exact (fun w => (h w).setup o) ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals first
    | exact fun _ _ _ _ => rfl | exact fun _ _ => rfl | exact fun _ _ _ => rfl | exact fun _ _ _ => le_rfl | exact fun _ _ _ => Bool.toNat_le _
    | (intro _ e; cases e; done) | (intro _ _ e; cases e; done)
    | (rintro ((_ | _) | _ | _ | _ | _ | _ | _ | _) _ e <;> first | exact e | rfl)
    | (rintro ((_ | c | _ | _ | _ | _) | _) a e <;> first | rfl | (cases c <;> first | rfl | cases e))

/-! ## The translator -/
/-- The move that the translator hands on. -/
def passed (w : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays} → ℕ) : Move L → ℕ
  | .inl z => w (.inl z) | .inr ⟨.hash z, _⟩ => w (.inr ⟨.hash z, trivial⟩) | .inr ⟨.key a b c, _⟩ => w (.inr ⟨.key a b c, trivial⟩)
  | .inr ⟨.draw j, _⟩ => w (.inr ⟨.draw j, trivial⟩) | .inr ⟨.start j x, _⟩ => w (.inr ⟨.start j x, trivial⟩)
  | .inr ⟨.collect j n _, _⟩ => w (.inr ⟨.collect j n 0, trivial⟩) | .inr ⟨.commit j a, _⟩ => w (.inr ⟨.commit j a, trivial⟩)
  | .inr ⟨.show j n i y, _⟩ => w (.inr ⟨.show j n i y, trivial⟩) | .inr ⟨.late x, _⟩ => w (.inr ⟨.late x, trivial⟩)
  | .inr ⟨.engine (.inl z), _⟩ => w (.inr ⟨.engine z, trivial⟩) | _ => 0
theorem unpadded_spent {w : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays} → ℕ} {r n : ℕ} (read : ∀ j a x, w (.inr ⟨.engine (.stream j a x), trivial⟩) ≤ r)
    (named : ∀ j n ρ, w (.inr ⟨.collect j n ρ, trivial⟩) ≤ w (.inr ⟨.collect j n 0, trivial⟩)) {P : L.Player α} (hP : P.Spent (passed w) n) :
    (L.unpadded P).Spent w (n + p.N * r * p.N) := by
  let R := Two (Two (fun _ : Bytes => Out) fun x : {x : F.Turn C C' V.Post // x.Stays} => x.1.Reply (p.Party → F.Mac) Build.Post.Ans) (Layers.Ask.Ans (L := L))
  have out (x) {m} (e : w x ≤ m) : (call (R := R) (.inl x)).Spent (Sum.elim w fun _ => 0) m := Spend.call e
  have own (z) : (call (R := R) (.inr z)).Spent (Sum.elim w fun _ => 0) 0 := Spend.call le_rfl
  refine Spend.aside _ (Spend.map ?_)
  rw [← congrArg (p.N * r * ·) (unread_first (L := L))]
  refine spent_stock (fun s : L.Rings × (p.Party → ℕ) × (p.Party → ℕ → Option F.Dg) => p.N * r * unread s.1) ?_ hP _
  rintro (z | ⟨z | _ | _ | _ | j | _ | ⟨j, i, _⟩ | _ | _ | x | (z | z), hx⟩) ⟨k, t, u⟩ m γ f hf
  case inr.fix | inr.read => exact hx.elim
  case inr.draw =>
    refine stock_falls (out _ le_rfl) (Run.Local.leaves_true _) (fun g _ => ?_) hf
    by_cases e : Option.isSome g ∧ k j = none
    · refine ⟨p.N * r, (falls e.2 (fun _ => none) _).1, ?_, ?_⟩ <;> simp only [if_pos e]
      exacts [Spend.last (Spend.each fun _ => out _ (read ..)) fun _ => trivial, leaves_seq _ fun u => (falls e.2 _ _).2]
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩ <;> simp only [if_neg e]
      exacts [trivial, le_rfl]
  all_goals refine stock_stays ?_ ?_ hf
  case inr.collect.refine_1 =>
    refine Spend.zero (free_each fun _ => free_each fun _ => ?_) fun _ => Spend.map (out _ (named ..))
    cases u j i; exacts [trivial, free_parts own ..]
  case inr.collect.refine_2 => exact leaves_seq _ fun _ => leaves_map _ fun _ => le_rfl
  case inr.commit.refine_1 =>
    refine Spend.last (out _ le_rfl) fun y => Spend.zero ?_ fun _ => Spend.pure _ _
    cases y; exacts [trivial, Spend.map (free_pads own ..)]
  case inr.commit.refine_2 => exact leaves_seq _ fun _ => leaves_seq _ fun _ => le_rfl
  case inr.late.refine_1 =>
    refine Spend.last (out _ le_rfl) fun y => ?_
    cases Layers.sender x
    · trivial
    · refine Spend.map ?_
      obtain ⟨_, _ | _⟩ := y
      exacts [trivial, Spend.map (free_pads own ..)]
  case inr.late.refine_2 =>
    refine leaves_seq _ fun _ => ?_
    cases Layers.sender x; exacts [le_rfl, leaves_map _ fun _ => le_rfl]
  all_goals first | exact Spend.map (out _ le_rfl) | exact Spend.map (own _) | exact leaves_map _ fun _ => le_rfl
/-- **The counts of the translator.** -/
theorem unpadded_calls {P : L.Player α} {c : Tally} {q : ℕ} (h : L.Calls P c q) : KeyedCalls (L.unpadded P) { c with steps := c.steps + p.N ^ 2 } := by
  have one {o : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays} → Bool} {o' n} (r) (u : P.Calls o' n) (a : ∀ j a x, (o (.inr ⟨.engine (.stream j a x), trivial⟩)).toNat ≤ r)
      (b : ∀ j n ρ, o (.inr ⟨.collect j n ρ, trivial⟩) = o (.inr ⟨.collect j n 0, trivial⟩)) (d : ∀ x, passed (fun x => (o x).toNat) x ≤ (o' x).toNat) :
      (L.unpadded P).Calls o (n + p.N * r * p.N) := Spend.calls (unpadded_spent a (fun _ _ _ => by rw [b]) (Spend.of_le d (.of_calls u)))
  have z (n : ℕ) : n + p.N * 0 * p.N = n := by simp
  have e : c.steps + p.N * 1 * p.N = c.steps + p.N ^ 2 := by ring
  refine ⟨z c.h ▸ one 0 h.h ?_ ?_ ?_, z c.h' ▸ one 0 h.h' ?_ ?_ ?_, z c.raw ▸ one 0 h.raw ?_ ?_ ?_, z c.fn ▸ one 0 h.fn ?_ ?_ ?_, e ▸ one 1 h.steps ?_ ?_ ?_,
    z c.moves ▸ one 0 h.moves ?_ ?_ ?_, z c.items ▸ one 0 h.items ?_ ?_ ?_, fun o => z (if o then c.e else c.d) ▸ one 0 (h.setup o) ?_ ?_ ?_⟩
  all_goals first
    | exact fun _ _ _ => le_rfl | exact fun _ _ _ => rfl
    | (rintro (z | ⟨z | _ | _ | _ | _ | _ | _ | _ | _ | _ | (((_ | _) | _ | _ | _ | _ | _ | _ | _) | z), hx⟩) <;> first | exact le_rfl | exact Nat.zero_le _)

end MoulinTables.Two.Run.Keying
