import Common.OracleGames.Witness.ClosedChainBase
import Common.Prog
import Common.Oracle
/-! # A game with names off the part

After a look in the part, 32 points each name a row of 32 heads. Two more points name the heads that those points got,
and each wins if its own head lies in one of the rows. The points off the part hold the value in the part. -/
noncomputable section
namespace Common.HashChain.Closed.Wit.Names
open Classical Function Finset
open scoped ENNReal

abbrev Head := Fin 8 × Fin 32 × Fin 32
abbrev V := Head × Fin 64
abbrev Pt := Option (V × (Fin 32 ⊕ Bool × (Fin 32 → Head)))
def row (i : Fin 32) : Finset Head := {0} ×ˢ {i} ×ˢ univ
def game : Game Unit Pt V Head := ⟨.pure (), Prod.fst, fun _ x => x.elim (some 0) fun _ => none,
  fun _ x => x.elim ∅ fun a => a.2.elim row fun b => univ.image b.2,
  fun _ D x => x = none ∧ ∃ y i j h u v, u.1 = h i ∧ v.1 ∈ row i ∧
    ∀ e, e ∈ D ↔ e = (none, y) ∨ e = (some (y, .inl i), u) ∨ e = (some (y, .inr (j, h)), v)⟩
theorem card_V : Fintype.card V = 524288 := by simp [Fintype.card_prod]
theorem game_ok : game.Ok ⟨1, 32, 32, 1 / 8192, fun _ => 1 / 64⟩ where
  spread t := share_le ({t} ×ˢ univ) (fun y hy => mem_product.2 ⟨mem_singleton.2 hy, mem_univ _⟩) 64 8192 (by norm_num)
    (by simp) (by rw [card_V]) (by norm_num)
  few := by
    rintro _ (_ | ⟨y, i | ⟨j, h⟩⟩)
    · exact Nat.zero_le _
    · exact (show #(row i) = 32 by simp [row]).le
    · exact card_image_le.trans (by simp)
  parts := by
    rintro _ (_ | _) r h <;> cases h
    exact one_pos
  last := by
    rintro _ D _ ⟨rfl, y, i, j, h, u, v, -, -, e⟩
    exact ⟨⟨y, (e _).2 (.inl rfl)⟩, rfl⟩
  one := by
    rintro _ D _ ⟨rfl, y, i, j, h, u, v, -, -, e⟩ a ha b hb h1 h2
    obtain rfl | rfl | rfl := (e a).1 ha <;> obtain rfl | rfl | rfl := (e b).1 hb <;> first | rfl | (cases h2; done) | cases h1
  rest := by
    rintro _ D _ ⟨rfl, y, i, j, h, u, v, -, -, e⟩
    refine (card_filter_le _ _).trans ((card_le_card (t := [(none, y), (some (y, .inl i), u), (some (y, .inr (j, h)), v)].toFinset)
      fun a ha => by simpa using (e a).1 ha).trans ((List.toFinset_card_le _).trans (by simp)))
  linked := by
    rintro _ D _ ⟨rfl, y, i, j, h, u, v, hu, hv, e⟩ a ha ne
    obtain rfl | rfl | rfl := (e a).1 ha
    · exact absurd rfl ne
    · exact ⟨_, (e _).2 (.inr (.inr rfl)), by simp, mem_image.2 ⟨i, mem_univ _, hu.symm⟩⟩
    · exact ⟨_, (e _).2 (.inr (.inl rfl)), by simp, hv⟩
  rare _ D x r hf hc new _ := by
    have card : #D ≤ 8192 := (card_le_card_of_injOn (t := univ) (fun a => a.2.1) (fun _ _ => mem_coe.2 (mem_univ _))
      fun a ha b hb e => hf a ha b hb (by_contra fun hne => hc ⟨a, ha, b, hb, hne, e⟩)).trans (by simp [Fintype.card_prod])
    refine share_le (D.image fun a => (a.1.map Prod.fst).getD 0) ?_ 8192 64 (by norm_num) (card_image_le.trans card)
      (by rw [card_V]) (by norm_num)
    rintro y ⟨D', hD, rfl, y', i, j, h, u, v, -, -, e⟩
    obtain rfl : y' = y := (mem_add.1 (hD ((e _).2 (.inl rfl)))).elim (fun e => (Prod.mk.inj e).2) fun e => absurd e (new _)
    exact mem_image.2 ⟨_, (mem_add.1 (hD ((e _).2 (.inr (.inl rfl))))).resolve_left (by simp), rfl⟩

def tries (y : V) (t : Fin 32 → Head) : Prog (Ask Pt) (fun _ => V) Unit :=
  .ask (.send (some (y, .inr (false, t)))) fun _ => .ask (.send (some (y, .inr (true, t)))) fun _ => .ret ()
def scan (y : V) : List (Fin 32) → (Fin 32 → Head) → Prog (Ask Pt) (fun _ => V) Unit
  | [], t => tries y t
  | i :: l, t => .ask (.send (some (y, .inl i))) fun u => scan y l (update t i u.1)
def player : Prog (Ask Pt) (fun _ => V) Unit := .ask (.send none) fun y => scan y (List.finRange 32) 0
theorem wins {y t j v} {D : Finset (Pt × V)} (h0 : (none, y) ∈ D) (h1 : ∀ i, ∃ u, (some (y, .inl i), u) ∈ D ∧ u.1 = t i)
    (h2 : (some (y, .inr (j, t)), v) ∈ D) (hv : v.1.1 = 0) : game.Wins () D := by
  obtain ⟨u, hu, e⟩ := h1 v.1.2.1
  refine .inr ⟨[(none, y), (some (y, .inl v.1.2.1), u), (some (y, .inr (j, t)), v)].toFinset, fun a ha => ?_, none, rfl,
    y, v.1.2.1, j, t, u, v, e, mem_product.2 ⟨mem_singleton.2 hv, mem_product.2 ⟨mem_singleton_self _, mem_univ _⟩⟩,
    fun _ => by simp⟩
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha
  obtain rfl | rfl | rfl := ha <;> assumption
/-- The chance that one of two new values has a head in the rows. -/
def hit : ℝ≥0∞ := (unif V).toOuterMeasure {v | v.1.1 = 0} +
  (unif V).toOuterMeasure {v | ¬ v.1.1 = 0} * (unif V).toOuterMeasure {v | v.1.1 = 0}
theorem hit_eq : hit.toReal = 15 / 64 := by
  rw [hit, share (({0} ×ˢ univ) ×ˢ univ) (by simp [eq_comm]), share ((univ.erase 0 ×ˢ univ) ×ˢ univ) (by simp), card_V]
  rw [ENNReal.toReal_add (by simp [ENNReal.div_eq_top]) (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top])]
  simp [Fintype.card_prod]
  norm_num
theorem scan_ge (y : V) (l : List (Fin 32)) : ∀ t (D : Finset (Pt × V)) (U : Pt → Option V), (none, y) ∈ D →
    (∀ i, i ∈ l ∨ ∃ u, (some (y, .inl i), u) ∈ D ∧ u.1 = t i) → (∀ b, U (some (y, .inr b)) = none) →
    hit ≤ lazy (fun _ => unif V) (prog game (fun _ => false) 0 (scan y l t) D) U true := by
  induction l with
  | nil =>
    intro t D U h0 h1 hU
    have h1 (i) := (h1 i).resolve_left List.not_mem_nil
    have up (a v a' v' i) : ∃ u, (some (y, .inl i), u) ∈ add a' v' (add a v D) ∧ u.1 = t i :=
      let ⟨u, hu, e⟩ := h1 i; ⟨u, mem_add.2 (.inr (mem_add.2 (.inr hu))), e⟩
    have h0' (a v a' v') : (none, y) ∈ add a' v' (add a v D) := mem_add.2 (.inr (mem_add.2 (.inr h0)))
    rw [scan, tries, prog_send, lazy_none _ (hU _), PMF.bind_apply]
    refine mean_split _ _ (fun v hv => ?_) fun v _ => last_ge ((upd_ne (by simp) _).trans (hU _)) _ fun v' hv =>
      wins (h0' ..) (up _ _ _ _) (mem_add.2 (.inl rfl)) hv
    rw [prog_send]
    have w (v') : game.Wins () (add (some (y, .inr (true, t))) v' (add (some (y, .inr (false, t))) v D)) :=
      wins (h0' ..) (up _ _ _ _) (mem_add.2 (.inr (mem_add.2 (.inl rfl)))) hv
    exact ask_ge fun v' => ⟨ret_wins (w v'), ret_wins (w v')⟩
  | cons i l ih =>
    intro t D U h0 h1 hU
    rw [scan, prog_send]
    have next (u : V) (i') : i' ∈ l ∨ ∃ u', (some (y, .inl i'), u') ∈ add (some (y, .inl i)) u D ∧
        u'.1 = update t i u.1 i' := by
      by_cases e : i' = i
      · subst e; exact .inr ⟨u, mem_add.2 (.inl rfl), by simp⟩
      · exact (h1 i').imp (List.mem_of_ne_of_mem e) fun ⟨u', hu, e'⟩ => ⟨u', mem_add.2 (.inr hu), by simpa [e] using e'⟩
    exact ask_ge fun u => ⟨ih _ _ _ (mem_add.2 (.inr h0)) (next u) hU,
      ih _ _ _ (mem_add.2 (.inr h0)) (next u) fun b => (upd_ne (by simp) _).trans (hU b)⟩
theorem scan_mine {c : Probe Pt → Bool} {w : ℕ} (hc : ∀ a, (c (.look (some a))).toNat ≤ w) (y : V) (l : List (Fin 32)) :
    ∀ t n, w * (l.length + 2) ≤ n → (relay (fun _ => false) (0 : V)).Mine o c (scan y l t) () (fun _ => none) n := by
  induction l with
  | nil => exact fun t n h => mine_send (n' := w) (hc _) (by simp at h; omega) fun _ _ h =>
      mine_send (n' := 0) (hc _) h fun _ _ _ => trivial
  | cons i l ih => exact fun t n h => mine_send (hc _) (by simp [Nat.mul_add] at h ⊢; omega) fun u m => ih _ m
theorem scan_calls (y : V) (l : List (Fin 32)) : ∀ t, Law.Calls (fun x => o x && k x) (scan y l t) 0 := by
  induction l with
  | nil => exact fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  | cons i l ih => exact fun _ => ⟨le_rfl, fun _ => ih _⟩
/-- The program wins with the chance `hit` at least. -/
def Hits (p : Prog (Ask Pt) (fun _ => V) Unit) : Prop :=
  hit ≤ lazy (fun _ => unif V) (prog game (fun _ => false) 0 p ∅) (fun _ => none) true
theorem Hits.won {p} (h : Hits p) : value 0 32 35 1 (1 / 8192) (1 / 64) < won game (relay (fun _ => false) 0) p :=
  won_gt rfl (c := hit) (by rw [hit_eq]; norm_num [value]) h
attribute [local irreducible] scan List.finRange in
theorem needsNames (counted : Counted) : NeedsNames := by
  have calls : Law.Calls (fun x => o x && k x) player 0 := ⟨le_rfl, fun y => scan_calls y _ _⟩
  refine ⟨Pt, V, Head, inferInstance, inferInstance, game, 0, player, calls,
    ruled counted calls _ _ _ (by norm_num) (by norm_num), by norm_num [value], game_ok, (fit_iff nofun).2
      ⟨mine_send (w := 1) (n' := 34) le_rfl le_rfl fun y _ h => scan_mine (w := 1) (fun _ => le_rfl) y _ _ _ (by simpa using h),
        mine_send (w := 1) (n' := 0) le_rfl le_rfl fun y _ _ => scan_mine (w := 0) (fun _ => le_rfl) y _ _ _ (by simp)⟩,
    Hits.won ?_⟩
  rw [Hits, player, prog_send, lazy_none _ rfl, PMF.bind_apply]
  exact mean_ge _ fun y => scan_ge y _ _ _ _ (mem_add.2 (.inl rfl)) (fun i => .inl (List.mem_finRange i))
    fun b => upd_ne (by simp) _
end Common.HashChain.Closed.Wit.Names
