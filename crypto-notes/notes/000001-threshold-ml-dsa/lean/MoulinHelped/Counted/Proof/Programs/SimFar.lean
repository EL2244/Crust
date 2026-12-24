import MoulinHelped.Model.MacField
import MoulinHelped.Model.PackedParty
open MoulinHelped.Packed
noncomputable section
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Simulator
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Common
variable {G : Setup} {α β γ Q : Type} {R : Q → Type}

section
variable {S : Type} {P : α → Prop} {T : β → Prop} {m n : ℕ}
def Tall (P : α → Prop) : Program S α → ℕ → Prop
  | .done a, n => n = 0 ∧ P a | .fail, _ => True | .step _ k, n => ∀ r, Tall P (k r) (n - 1)
theorem Tall.mono {P' : α → Prop} (e' : ∀ a, P a → P' a) : ∀ {p : Program S α} {m n}, Tall P p m → n ≤ m → Tall P' p n
  | .done _, _, _, h, e => ⟨by have := h.1; omega, e' _ h.2⟩ | .fail, _, _, _, _ => trivial
  | .step .., _, _, h, e => fun r => (h r).mono e' (by omega)
theorem Tall.zero : ∀ p : Program S α, Tall (fun _ => True) p 0
  | .done _ => ⟨rfl, trivial⟩ | .fail => trivial | .step _ k => fun r => Tall.zero (k r)
theorem Tall.bind {f : α → Program S β} (hf : ∀ a, P a → Tall T (f a) n) : ∀ {p : Program S α} {m}, Tall P p m → Tall T (p >>= f) (m + n)
  | .done a, _, h => by rw [h.1, Nat.zero_add]; exact hf a h.2
  | .fail, _, _ => trivial
  | .step .., _, h => fun r => (Tall.bind hf (h r)).mono (fun _ => id) (by omega)
theorem Tall.map {p : Program S α} {f : α → β} (h : Tall P p m) (e : ∀ a, P a → T (f a)) : Tall T (f <$> p) m :=
  Tall.bind (n := 0) (f := fun a => .done (f a)) (fun a g => ⟨rfl, e a g⟩) h
theorem Tall.par : ∀ {p : Program S α} {q : Program S β} {m n}, Tall P p m → Tall T q n → Tall (fun z => P z.1 ∧ T z.2) (p.par q) (max m n)
  | .done a, q, _, _, h, h' => by
    rw [show (Program.done a).par q = (a, ·) <$> q by cases q <;> rfl, h.1, Nat.zero_max]; exact h'.map fun _ g => ⟨h.2, g⟩
  | .fail, q, _, _, _, _ => by cases q <;> trivial
  | .step .., .fail, _, _, _, _ => trivial
  | .step .., .done _, _, _, h, h' => by rw [Program.par, h'.1, Nat.max_zero]; exact h.map fun _ g => ⟨g, h'.2⟩
  | .step .., .step .., _, _, h, h' => by rw [Program.par]; exact fun r => ((h _).par (h' _)).mono (fun _ => id) (by omega)
theorem Tall.left {p : Program S α} (q : Program S β) (h : Tall P p m) : Tall (fun _ => True) (p.par q) m :=
  (h.par (.zero q)).mono (fun _ _ => trivial) (by omega)
theorem Tall.right (p : Program S α) {q : Program S β} (h : Tall T q m) : Tall (fun _ => True) (p.par q) m :=
  ((Tall.zero p).par h).mono (fun _ _ => trivial) (by omega)
theorem Tall.seq {p : Program S α} {f : α → Program S β} (m : ℕ) (h : Tall P p m) (hf : ∀ a, Tall T (f a) (n - m)) : Tall T (p >>= f) n :=
  (Tall.bind (fun a _ => hf a) h).mono (fun _ => id) (by omega)
theorem Tall.all [Zero α] {k} {p : ℕ → Program S α} (e : 0 < k) (h : Tall P (p 0) n) : Tall (fun _ => True) (MoulinHelped.all k p) n := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold MoulinHelped.all; rw [List.range_succ_eq_map]
  exact ((h.left _).map (T := fun _ => True) fun _ _ => trivial).map fun _ _ => trivial
variable [AddCommGroup S]
theorem Tall.masked {b k} {p : Pairs S} {v} : Tall (fun _ => True) (maskedOpen b k p v) 1 := fun _ => ⟨rfl, trivial⟩
theorem Tall.good {k} {x : ℕ → S} : Tall (fun _ => True) (revealBits k x) 1 := fun _ => .zero _
theorem Tall.round : ∀ l : List (S × S), Tall (·.length = (l.length + 1) / 2) (mergeRound l) (if 2 ≤ l.length then 1 else 0)
  | [] => ⟨rfl, by simp⟩ | [_] => ⟨rfl, by simp⟩
  | _ :: _ :: l => by
    rw [mergeRound, if_pos (show 2 ≤ (_ :: _ :: l).length by simp)]
    exact ((Tall.masked.par (Tall.round l)).map fun z g => by have := g.2; simp only [List.length_cons] at *; omega).mono (fun _ => id) (by omega)
theorem Tall.rounds : ∀ (n : ℕ) (l : List (S × S)), 2 ^ n < 2 * l.length → Tall (fun _ => True) (mergeRounds n l) n
  | 0, _, _ => ⟨rfl, trivial⟩
  | n + 1, l, e => by
    have := Nat.one_le_two_pow (n := n)
    rw [pow_succ] at e
    exact (Tall.bind (fun l' g => Tall.rounds n l' (by omega)) (Tall.round l)).mono (fun _ => id) (by rw [if_pos (by omega)]; omega)
variable [Module Moulin.Fp S] [One S]
attribute [local irreducible] Tall
theorem Tall.less (x : Num S) (k : ℕ) (e : 16 < x.g) : Tall (fun _ => True) (x.less k) 5 :=
  (Tall.rounds 5 _ (by simp only [Num.segments, List.length_map, List.length_reverse, List.length_range]; omega)).map fun _ _ => trivial
theorem tall_batching (r : Row) (kept e : ℕ → S) {K} (h : 0 < K) (live) : Tall (fun _ => True) (batchProgram r kept e K live) 7 :=
  .seq 7 (.right _ (.seq 1 (.all h .masked) fun _ => .seq 5 (.left _ (.all (by omega) (.less ⟨23, _, _⟩ _ (show 16 < 23 by decide)))) fun _ =>
    .seq 1 (.left _ .good) fun _ => .zero _)) fun _ => .zero _
theorem tall_making (r : Row) (kept e : ℕ → S) : Tall (fun _ => True) (keygenProgram r kept e) 7 :=
  .seq 7 (.right _ (.all (by decide) (.seq 1 .masked fun _ => .seq 5 (.less ⟨22, _, _⟩ _ (show 16 < 22 by decide)) fun _ =>
    .seq 1 .good fun _ => .zero _))) fun _ => .zero _
end

def Far : PreCommit G α → ℕ → Prop
  | .done _, n => n = 0 | .send _ k, n => ∀ r l, Far (k r l) (n - 1) | _, _ => True
theorem Far.mono : ∀ {p : PreCommit G α} {m n : ℕ}, Far p m → n ≤ m → Far p n
  | .done _, _, _, h, e => by have : _ = 0 := h; change _ = 0; omega
  | .fail, _, _, _, _ => trivial | .ask .., _, _, _, _ => trivial
  | .send .., _, _, h, e => fun r l => (h r l).mono (by omega)
theorem Far.zero : ∀ p : PreCommit G α, Far p 0
  | .done _ => rfl | .fail => trivial | .ask .. => trivial | .send _ k => fun r l => Far.zero (k r l)
theorem Far.bind {f : α → PreCommit G β} {n : ℕ} (hf : ∀ x, Far (f x) n) : ∀ {p : PreCommit G α} {m : ℕ}, Far p m → Far (p >>= f) (m + n)
  | .done x, _, h => by obtain rfl : _ = 0 := h; rw [Nat.zero_add]; exact hf x
  | .fail, _, _ => trivial | .ask .., _, _ => trivial
  | .send .., _, h => fun r l => (Far.bind hf (h r l)).mono (by omega)
theorem Far.skip {f : α → PreCommit G β} {n : ℕ} (p : PreCommit G α) (hf : ∀ x, Far (f x) n) : Far (p >>= f) n :=
  (Far.bind hf (Far.zero p)).mono (by omega)
theorem Far.fly {f : Broadcast G × (Party G → MoulinMajority.Vals) → PreCommit G β} {n : ℕ} (s) (hf : ∀ x, Far (f x) n) : Far (exchange s >>= f) (n + 1) :=
  fun r l => hf (r, l)
theorem Far.one {f : α → PreCommit G β} {n : ℕ} {p : PreCommit G α} (h : Far p 1) (hf : ∀ x, Far (f x) n) : Far (p >>= f) (n + 1) :=
  (Far.bind hf h).mono (by omega)
variable (t : Task G) (i : Party G)
theorem far_listing (s e x y) : Far (listing (G := G) (O := PartyState G) (Q := Empty) (R := fun _ => Unit) i s e x y) 1 := fun _ _ => rfl
theorem far_coin (x) : Far (openCoin t i x) 1 := .one (far_listing _ _ _ _ _) fun _ => .zero _
theorem far_check (P : Plan) (l n) : Far (P.check t i l n) 6 :=
  .one (far_coin _ _ _) fun _ => .one (fun _ _ => rfl) fun _ => .one (far_coin _ _ _) fun _ => .one (fun _ _ => rfl) fun _ =>
    .one (far_coin _ _ _) fun _ => .skip _ fun _ => .one (far_listing _ _ _ _ _) fun _ => .zero _
theorem far_packCheck (l l') : Far (check t i l l') 6 :=
  .one (far_listing _ _ _ _ _) fun _ => .skip _ fun _ => .skip _ fun _ => .one (fun _ _ => rfl) fun _ => .one (far_coin _ _ _) fun _ =>
    .one (fun _ _ => rfl) fun _ => .one (far_coin _ _ _) fun _ => .skip _ fun _ => .one (far_listing _ _ _ _ _) fun _ => .zero _
theorem far_shows (P : Plan) : ∀ {F : Program Affine β} {m}, Tall (fun _ => True) F m → ∀ a s n x, Far (P.openings t i F a s n x) m
  | .done _, _, h, _, _, _, _ => h.1 | .fail, _, _, _, _, _, _ => trivial
  | .step .., _, h, _, _, _, _ => fun _ _ => far_shows P (h _) _ _ _ _
theorem far_packShows (r) : ∀ (F : Program Affine β) n s u, Far (openings t i r F n s u) (12 - n)
  | .done _, _, _, _ => trivial | .fail, _, _, _ => trivial
  | .step c k, n, s, u => by
    rw [openings]
    by_cases e : n < 11
    · rw [if_pos e]; exact fun _ _ => far_packShows r _ _ _ _
    · rw [if_neg e]; exact fun _ _ => (Far.zero _).mono (by omega)
attribute [local irreducible] Tall in
theorem tall_plan (h : t.Ok) (e l) : Tall (fun _ => True) (t.plan.program e l) 7 := by
  cases t with
  | batch S key K => exact tall_batching _ _ _ (by have := h.2.2.2.1; omega) _
  | keygen ρ => exact tall_making _ _ _
  | reshare S key ρ => exact tall_making _ _ _
theorem far_engine (h : t.Ok) : Far (t.plan.engine t i) 15 :=
  .fly _ fun _ => .skip _ fun _ => Far.bind (n := 7) (fun _ => Far.bind (n := 1) (fun _ => .fly _ fun _ => .zero _) (far_check _ _ _ _ _))
    (far_shows t i _ (tall_plan t h _ _) _ _ _ _)
theorem far_pack : Far (engine t i) 17 :=
  .fly _ fun _ => .fly _ fun _ => .skip _ fun _ => Far.bind (n := 7)
    (fun _ => Far.bind (n := 1) (fun _ => .fly _ fun _ => .zero _) (far_packCheck _ _ _ _)) (far_packShows t i _ _ 4 _ _)
def ahead (t : Task G) : ℕ := if t.receivers = ∅ then 17 else 3
theorem far_member (h : t.Ok) : Far (t.plan.party t i) (ahead t) := by
  intro r l
  change Far (if t.slots ≠ 0 then _ else _) _
  unfold ahead
  split_ifs with e e' e'
  · exact (far_pack t i).mono (by omega)
  · exact (far_pack t i).mono (by omega)
  · exact fun _ _ => far_engine t i h
  · exact fun _ _ _ _ => rfl
end MoulinHelped.Counted.Programs.Simulator
