import Common.Hops.Statement.Tally
import Common.OracleGames.Proof.Tally
/-! # The counts of a layer count the calls of its run: proofs -/
noncomputable section
namespace Common.Tally
open Hop
variable {I Q α β I' Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {o' : Q' → Bool}

theorem calls_left' (p : Prog Q' R' α) (c : Q → Bool) (n : ℕ) :
    Law.Calls (Sum.elim o' c) (left (R := R) p) n ↔ Law.Calls o' p n := by
  induction p generalizing n with
  | ret a => rfl
  | draw q g ih => exact forall₂_congr fun b _ => ih b n
  | ask x g ih => exact and_congr_right' (forall_congr' fun r => ih r _)
theorem mine_iff (L : Layer I R α I' R' α') (o c) (p : Prog Q R α) (s : L.σ) (n : ℕ) : L.Mine o c p s n ↔
    Law.Calls (Sum.elim c fun _ => false) ((p.serve (opened o L.host) s).bind fun r => left (L.last r.1 r.2)) n := by
  induction p generalizing s n with
  | ret a => exact (calls_left' _ _ _).symm
  | draw q g ih => exact forall₂_congr fun b _ => ih b s n
  | ask x g ih =>
    rw [Layer.Mine, Prog.serve, opened, Law.bind_assoc]; split_ifs
    · exact (forall_congr' fun r => ih r s n).trans (and_iff_right (Nat.zero_le _)).symm
    · simp only [calls_left, ih]
theorem weigh_map (f : α → β) (k : ℕ) (p : Prog (Q' ⊕ Z) (Two R' V) α) (m : ℕ) : Weigh o' k (f <$> p) m ↔ Weigh o' k p m := by
  induction p generalizing m with
  | ret a => rfl
  | draw q g ih => rfl
  | ask x g ih =>
    cases x with
    | inl x => exact and_congr_right' (and_congr_right' (forall_congr' fun r => ih r _))
    | inr z => exact and_congr_right' (forall_congr' fun r => ih r _)
theorem layers : Layers := fun _ _ _ _ _ _ _ _ L o o' A n => by
  refine ⟨fun c => forall_congr' fun i => ?_, fun ne => forall_congr' fun i => ((counters _ _ _ _ _ _).1 ne).1, fun c => ?_, fun f => ?_⟩
  · simp only [mine_iff]; exact (calls_left _ _ _ _).symm
  · refine forall₃_congr fun x s _ => ⟨fun ⟨f, e, w⟩ => ?_, fun ⟨l, w⟩ => ⟨_, pair_fst l, fun k => (weigh_map _ _ _ _).2 (w k)⟩⟩
    rw [e]; exact ⟨leaves_pair s f, fun k => (weigh_map _ _ _ _).2 (w k)⟩
  · induction f generalizing n with
    | ret a => rfl
    | draw q g ih => rfl
    | ask x g ih => cases x <;> simp [Weigh, Law.Plain, ih, Nat.succ_le_iff]

theorem spends_times (f : Unit → α) (k n : ℕ) (P : α → ℕ → Prop) :
    Law.Spends (Q := Bool ⊕ Unit) (R := Two Bit Bit) Sum.isRight (f <$> times (.inr ()) k) n P ↔ k ≤ n ∧ P (f ()) (n - k) := by
  induction k generalizing n with
  | zero => exact (and_iff_right (Nat.zero_le _)).symm
  | succ k ih =>
    show 1 ≤ n ∧ (∀ _ : Bool, Law.Spends _ (f <$> times _ k) (n - 1) P) ↔ _
    rw [forall_const, ih, Nat.sub_sub, add_comm 1 k, ← and_assoc]; exact and_congr_left' (by omega)
theorem calls_times (k n : ℕ) :
    Law.Calls (Q := Bool ⊕ Unit) (R := Two Bit Bit) Sum.isRight (times (.inr ()) k) n ↔ k ≤ n := by
  have := spends_times id k n fun _ _ => True
  rwa [id_map, ← calls_spends, and_true] at this
theorem host_false (a b c n : ℕ) (P) : Law.Spends Sum.isRight ((layer a b c).host false ()) n P ↔
    b ≤ n ∧ ∀ y, P (y, ()) (n - b) := by
  refine (forall₂_congr fun y _ => spends_times (fun _ => (y, ())) b n P).trans ?_
  simp only [PMF.mem_support_uniformOfFintype, forall_const, forall_and]; rfl
theorem smallLayers : SmallLayers := fun a b c n => by
  have first (P) : Law.Spends Sum.isRight ((layer a b c).first ()) n P ↔ a ≤ n ∧ P ((), ()) (n - a) := spends_times _ a n P
  have last (m) : Law.Calls Sum.isRight ((layer a b c).last () ()) m ↔ c ≤ m := calls_times c m
  refine ⟨?_, ?_, fun f => ?_, fun f h => ?_, ⟨fun h => ?_, fun h => ?_⟩, fun left N => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp [Sends, player, Law.Calls]; omega
  · refine ((forall_congr' fun _ => first _).trans (forall_const Unit)).trans ?_
    simp only [player, Layer.Mine, id, if_true, Bool.false_eq_true, if_false, host_false, last, forall_const]; omega
  · rw [(layers _ _ _ _ _ _ _ _ _ _ _ player 0).2.2.1]
    refine ⟨fun h k => ?_, fun h x s hx => ?_⟩
    · have w := (h true () rfl).2 k; have := w.2.1; have := (w.2.2 true).1; omega
    · obtain rfl : x = true := hx
      exact ⟨fun _ _ => rfl, fun k => ⟨rfl, by have := h k; omega, fun _ => ⟨by have := h k; omega, fun _ => trivial⟩⟩⟩
  · rw [(layers _ _ _ _ _ _ _ _ _ _ _ player 0).2.2.1] at h
    exact absurd ((h true () rfl).2 0).1 (by decide)
  · exact ⟨((first _).1 (h.first ())).1, ((host_false ..).1 (h.host false () (by decide) trivial)).1, (last _).1 (h.last () () trivial)⟩
  · refine ⟨fun _ => (first _).2 ⟨h.1, trivial⟩, fun x s hx _ => ?_, fun _ _ _ => (last _).2 h.2.2⟩
    obtain rfl : x = false := by simpa using hx
    exact (host_false ..).2 ⟨h.2.1, fun _ => trivial⟩
  · refine ⟨?_, fun m => ?_, fun m => (last _).1 (h.last () () m)⟩
    · have := (first _).1 (h.first ()); dsimp only at this; omega
    · have := (host_false ..).1 (h.host false () m (by decide)); have e := this.2 true; dsimp only at e; omega
  · refine ⟨fun _ => (first _).2 ⟨by omega, by dsimp only; omega⟩, fun x s m hx => ?_, fun _ _ m => (last _).2 (h.2.2 m)⟩
    obtain rfl : x = false := by simpa using hx
    have := h.2.1 m
    exact (host_false ..).2 ⟨by show b ≤ left () (m + 1); omega, fun _ => by show left () m ≤ left () (m + 1) - b; omega⟩
end Common.Tally
