import Common.Hops.Proof.PassMeets
import Rime.Proof.Adaptive.Cost
import Rime.Proof.Adaptive.CostFaces
import Rime.Proof.Adaptive.Guess
import Rime.Proof.Adaptive.MoveFaces
import Rime.Proof.Adaptive.Narrow
import Rime.Proof.Adaptive.Sum
import Rime.Proof.AdaptiveClaims
import Rime.Proof.Bound.Fit
import Rime.Proof.Game.Cut
open Common.Hop Rime.Encoding
noncomputable section
namespace Rime.Model.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
variable {ρ : Row} {W : World ρ.n}

theorem Views.imp {P P' : View ρ W → Prop} (h : Views P) (i : ∀ V, P V → P' V) : Views P' :=
  ⟨i _ h.1, fun w hw => let ⟨a, b, c, d⟩ := h.2 w hw; ⟨i _ a, i _ b, i _ c, i _ d⟩⟩
theorem Views.and {P P' : View ρ W → Prop} (h : Views P) (h' : Views P') : Views fun V => P V ∧ P' V :=
  ⟨⟨h.1, h'.1⟩, fun w hw => let ⟨a, b, c, d⟩ := h.2 w hw; let ⟨a', b', c', d'⟩ := h'.2 w hw
    ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, ⟨d, d'⟩⟩⟩

def fitAt (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (cs : Guess ρ) (s : State ρ W) (gid : Dig) (msg y : Bytes) : Prop :=
  Wins c k least weak (Moves.mvAState cs s) gid msg y ∧ Fits k least weak cs.1 (Moves.mvAState cs s) gid msg
def View.One (V : View ρ W) : Prop :=
  ∀ x c k least weak cs A, (judged V.face x (fitAt c k least weak cs)).chance A ≤ V.static x k least weak cs A
theorem one_strings (w : Wire (setting ρ W)) : (strings w).One := fun x c k least weak cs A =>
  (Moves.judged_bytes cs x w (fun s gid msg y => Wins c k least weak s gid msg y ∧ Fits k least weak cs.1 s gid msg)
    true (.inl rfl) A).symm.le.trans
    (within_le_guess _ _ x (Narrow.bytes_steady _ true) (Narrow.bytes_runs _) c k least weak _)
theorem one_streams (w : Wire (setting ρ W)) : (streams w).One := fun x c k least weak cs A =>
  (Moves.judged_full cs x w (fun s gid msg y => Wins c k least weak s gid msg y ∧ Fits k least weak cs.1 s gid msg)
    A).symm.le.trans (within_le_guess _ _ x (Narrow.full_steady _) (Narrow.full_runs _) c k least weak _)
theorem one : Views (View.One (W := W)) :=
  ⟨fun x c k least weak cs A =>
    (Moves.judged_move cs x (fun s gid msg y => Wins c k least weak s gid msg y ∧ Fits k least weak cs.1 s gid msg) A).symm.le.trans
      (within_le_guess _ _ x (steadies ρ _).1 (typed_runs _) c k least weak _),
  fun w _ => ⟨one_strings w, fun x c k least weak cs A => (Narrow.whole_eq _ x _ A).le.trans (one_strings w x c k least weak cs _),
    one_streams w, fun x c k least weak cs A => (Narrow.full_eq _ x _ A).le.trans (one_streams w x c k least weak cs _)⟩⟩

theorem guessed : Guessed := fun ρ W => one.imp fun V h x c k least weak A hc =>
  (judged_le_sum V.face x (guesses ρ.n c weak) _ (fun C => fitAt c k least weak (C, W.h)) (fun _ _ _ _ e =>
    let ⟨C, m, f⟩ := fits_some hc e
    ⟨C, m, (Moves.wins_mv (C, W.h) rfl ..).2 e, (Moves.fits_mv (C, W.h) rfl ..).2 f⟩) A).trans
    (sum_le_sum fun C _ => h x c k least weak (C, W.h) A)
theorem outside {c : ℕ} {k : Counts} {weak : Bool} {C : Finset (Fin ρ.n)} {s : State ρ W} {gid : Dig} {msg y : Bytes}
    (e : Wins c k False weak s gid msg y) (f : Fits k False weak C s gid msg) : W.h ∉ C := by
  cases weak with
  | true => obtain ⟨-, j, hj, a, -⟩ := (if_pos rfl).mp f; exact (a.resolve_left id) ▸ hj
  | false =>
    obtain ⟨-, -, -, ⟨j, hj, a, -⟩, -⟩ := (if_neg Bool.false_ne_true).mp e
    exact (a.resolve_left id) ▸ (if_neg Bool.false_ne_true).mp f ▸ hj
theorem mem_pairs {c : ℕ} {least : Prop} {weak : Bool} {cs : Guess ρ} :
    cs ∈ pairs W c least weak ↔ cs.1 ∈ guesses ρ.n c weak ∧ cs.2 ∉ cs.1 ∧ (least ∨ cs.2 = W.h) := by
  simp [pairs]
theorem parties : Parties := fun ρ W => one.imp fun V h x c k least weak A hc => by
  refine (judged_le_sum V.face x (pairs W c least weak) _ (fitAt c k False weak) (fun s gid msg y e => ?_) A).trans
    (sum_le_sum fun cs _ => h x c k False weak cs A)
  obtain ⟨C, m, f⟩ := fits_some hc e
  by_cases l : least
  · obtain rfl := eq_true l
    obtain ⟨j, hj, a⟩ := Moves.fits_party c k weak C s gid msg y e f
    exact ⟨(C, j), mem_pairs.2 ⟨m, hj, .inl trivial⟩, a⟩
  · obtain rfl := eq_false l
    exact ⟨(C, W.h), mem_pairs.2 ⟨m, outside e f, .inr rfl⟩,
      (Moves.wins_mv (C, W.h) rfl ..).2 e, (Moves.fits_mv (C, W.h) rfl ..).2 f⟩
theorem factor : Factor := fun ρ W => (guessed ρ W).imp fun V h x k least A => by
  refine ⟨fun ht => (h x ρ.t k least true A fun _ => ht).trans ?_, (h x ρ.t k least false A nofun).trans ?_⟩
  · rw [← card_weak]
    refine sum_le_card_mul _ _ _ fun C m => ?_
    exact le_ciSup (f := fun C : {C : Finset (Fin ρ.n) // #C = ρ.t - 1} => V.static x k least true (C, W.h) A)
      (Set.finite_range _).bddAbove ⟨C, (mem_powersetCard.1 m).2⟩
  · rw [← card_released]
    refine sum_le_card_mul _ _ _ fun C m => ?_
    exact le_ciSup (f := fun C : {C : Finset (Fin ρ.n) // #C < ρ.t} => V.static x k least false (C, W.h) A)
      (Set.finite_range _).bddAbove ⟨C, (mem_filter.1 m).2⟩

def View.Costs (V : View ρ W) : Prop := ∀ x cs A N, Sends Sum.isLeft A N → Sends Sum.isLeft (V.reduce x cs A) N ∧
  (∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (V.reduce x cs A i) (q + V.own N)) ∧
  ∀ v : Gains, v.Bounds Sum.isLeft A → (v.under id (V.own N)).Bounds Sum.isLeft (V.reduce x cs A)
theorem costs_strings (w : Wire (setting ρ W)) : (strings w).Costs := fun x cs A N hN =>
  have n := Moves.carry_sends cs A N hN; have κ := Cost.bytes_one (code (Moves.wire cs w))
  ⟨guess_sends (Φ := bytes _ true) x κ n, fun q hq => guess_calls (Φ := bytes _ true) x κ (Moves.carry_calls cs A q hq) n,
    fun v hv => guess_bounds (Φ := bytes _ true) x κ (Moves.carry_bounds cs A v hv) n⟩
theorem costs_streams (w : Wire (setting ρ W)) : (streams w).Costs := fun x cs A N hN =>
  have n := Moves.carry_sends cs A N hN; have κ := Cost.full_thirty (code (Moves.wire cs w))
  ⟨guess_sends (Φ := Shake.full _) x κ n, fun q hq => guess_calls (Φ := Shake.full _) x κ (Moves.carry_calls cs A q hq) n,
    fun v hv => guess_bounds (Φ := Shake.full _) x κ (Moves.carry_bounds cs A v hv) n⟩
theorem costs : Costs := fun ρ W =>
  ⟨fun x cs A N hN => have n := Moves.move_sends cs A N hN
    ⟨guess_sends x Cost.typed_one n, fun q hq => guess_calls x Cost.typed_one (Moves.move_calls cs A q hq) n,
      fun v hv => guess_bounds x Cost.typed_one (Moves.move_bounds cs A v hv) n⟩,
  fun w _ => ⟨costs_strings w, fun x cs A N hN =>
      have p := (Narrow.passes ρ W (code w) _).1 A; have c := costs_strings w x cs _ N (p.2.1 N hN)
      ⟨c.1, fun q hq => c.2.1 q (p.2.2 q hq), fun v hv => c.2.2 v (p.1 v hv)⟩,
    costs_streams w, fun x cs A N hN =>
      have p := (Narrow.passes ρ W (code w) _).2 A; have c := costs_streams w x cs _ N (p.2.1 N hN)
      ⟨c.1, fun q hq => c.2.1 q (p.2.2 q hq), fun v hv => c.2.2 v (p.1 v hv)⟩⟩⟩
theorem heavy : Heavy := fun _ _ _ k s D => few_heavy k s D
theorem fitting : Fitting := fun ρ hρ W sound small least weak => by
  obtain ⟨t1, tn, -⟩ := row_sizes ρ hρ
  have big (C : Finset (Fin ρ.n)) : ∃ C' : Finset (Fin ρ.n), #C' = ρ.t - 1 ∧ (#C ≤ ρ.t - 1 → C ⊆ C') := by
    by_cases c : #C ≤ ρ.t - 1
    · obtain ⟨C', a, b⟩ := exists_superset_card_eq c (by simp; omega); exact ⟨C', b, fun _ => a⟩
    · obtain ⟨C', -, b⟩ := exists_superset_card_eq (s := (∅ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simp) (by simp; omega)
      exact ⟨C', b, fun e => absurd e c⟩
  choose up size sub using big
  have first (cs : Guess ρ) : ∃ j, dealer (G := setting ρ (recast W cs)) ⟨up cs.1, size cs.1⟩ = some j := by
    obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card (s := up cs.1) (t := univ) (by simp [size]; omega)
    exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, List.mem_finRange j, by simpa using hj⟩)
  choose ld led using first
  refine ⟨fun cs => ⟨up cs.1, size cs.1⟩, ld, fun cs m => ⟨(mem_pairs.1 m).2.1, sub _ ?_, led cs, small, sound⟩⟩
  have g := (mem_pairs.1 m).1
  cases weak with
  | true => exact (mem_powersetCard.1 g).2.le
  | false => exact Nat.le_sub_one_of_lt (mem_filter.1 g).2
theorem reduces : Reduces := ⟨guessed, factor, parties, costs, heavy, fitting⟩

theorem sides (H : Model.Bound) (F : Shake.Full) (hρ : ρ ∈ allowed) : Views fun V : View ρ W => ∀ x k weak y (v : Gains) N cs B C' ld,
    Choice.Ok y → Tests.Ok x ρ → Counts.Under k W → Bound.Fit C' ld → Pos v → v.Bounds Sum.isLeft B → Sends Sum.isLeft B N →
    Model.chance x (V.low cs) k False weak B ≤ V.side cs C' ld y weak B v N := by
  refine ⟨fun x k weak y v N cs B C' ld oy ox u f p b n => (H ρ hρ _ C' ld y f oy x k weak v N ox u).1 B ⟨p, b⟩ n, fun w hw => ?_⟩
  have a x k weak y v N cs B C' ld oy ox u f p b n :=
    ((H ρ hρ (recast W cs) C' ld y f oy x k weak v N ox u).2 _ (Moves.wired_mv cs w hw)).1 true B ⟨p, b⟩ n
  have c x k weak y v N cs B C' ld oy ox u f p b n :=
    F ρ hρ (recast W cs) C' ld y f oy x k weak v N ox u _ (Moves.wired_mv cs w hw) B p b n
  exact ⟨a, a, c, c⟩
theorem bound_of (H : Model.Bound) (F : Shake.Full) : Bound := fun ρ hρ W =>
  (((parties ρ W).and (costs ρ W)).and (sides H F hρ)).imp fun _ h x k least weak y v N A C' ld oy ox u f p n =>
    (h.1.1 x ρ.t k least weak A fun _ => (row_sizes ρ hρ).2.1).trans (sum_le_sum fun cs m =>
      have c := h.1.2 x cs A N n
      h.2 x k weak y _ N cs _ (C' cs) (ld cs) oy ox u (f cs m) (Cost.pos_under p.1 _ _) (c.2.2 v p.2) c.1)
theorem each_mono {P P' : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) (H : Each P) : Each P' :=
  fun ρ hρ W => (H ρ hρ W).imp fun _ b x k least weak y v N A C' ld oy ox u f p =>
    b x k least weak y v N A C' ld oy ox u f (h _ _ _ _ _ _ _ p)
theorem printed_le (Φ : Face (signer ρ W)) (x c) (k : Counts) (least weak d) (A : Player Φ (Output ρ W)) :
    printed Φ x c k least weak A ≤ chance Φ x c k least weak (capped k d A) := by
  let Γ : Game (Keys ρ W) (Replies Φ) (Output ρ W × ℕ) := Game.on Φ.ν (opening.via Φ.text) (host Φ x) fun f s =>
    (· && decide (f.2 ≤ k.qH)) <$> (final c k least weak f.1 s).via Φ.text
  have e : chance Φ x c k least weak (capped k d A) = Γ.chance fun vk => (·, 0) <$> capped k d A vk := by
    unfold chance game Γ
    rw [chance_on, chance_on]
    simp only [play, serve_map, bind_map_left, Nat.zero_le, decide_true, Bool.and_true, id_map']
  have fin (a : Output ρ W) (n : ℕ) (s : State ρ W × Tab Φ.V) : Γ.fin (a, n) s =
      avg (lazy Φ.ν ((final c k least weak a s.1).via Φ.text) s.2) fun b => indB (b && decide (n ≤ k.qH)) := by
    simp only [Game.fin, Γ, Game.on, raise_lower]
    rw [lazy_map, map_true]
  have pos : 0 ≤ Γ.chance fun vk => (·, 0) <$> capped k d A vk := ENNReal.toReal_nonneg
  show Γ.chance _ ≤ _
  rw [e, ← ENNReal.ofReal_le_ofReal_iff pos, valued, valued]
  refine avg_le_avg fun y _ => Roster.Core.val_cut (p := Sum.isLeft) (N := k.qH) d ?_ ?_ (A y.1.1) 0 _ (Nat.zero_le _)
  · intro a n (s : State ρ W × Tab Φ.V) e
    refine (fin a n s).trans (le_antisymm ((avg_le_avg fun b _ => ?_).trans (avg_const _ 0).le) bot_le)
    simp [indB, e.not_ge]
  · intro a n (s : State ρ W × Tab Φ.V)
    refine (fin a n s).le.trans ((avg_le_avg fun b _ => ?_).trans (fin a 0 s).ge)
    cases b <;> cases decide (n ≤ k.qH) <;> simp [indB]
theorem claims_of (H : Model.Bound) (F : Shake.Full) : Claims :=
  have B := bound_of H F
  have C : Counted := each_mono (by rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (Pass.meets _ _ _ _ _).1 A q c⟩) B
  ⟨reduces, B, C,
    each_mono (by rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (Pass.meets _ _ _ _ _).2 F q d h c⟩) B,
    fun ρ hρ W => (C ρ hρ W).imp fun V b x k least weak y N A d C' ld oy ox u f n => (printed_le V.face x ρ.t k least weak d A).trans
      (b x k least weak y _ N (capped k d A) C' ld oy ox u f ⟨k.qH, rfl, fun _ => cut_calls _ _ _ _⟩ fun i => cut_keeps _ _ _ (n i))⟩
end Rime.Model.Adaptive
