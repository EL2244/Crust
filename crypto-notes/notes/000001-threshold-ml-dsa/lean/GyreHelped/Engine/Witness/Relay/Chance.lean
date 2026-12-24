import GyreHelped.Engine.Witness.Relay.Tables
import GyreHelped.Engine.Witness.RunWin
import GyreHelped.Engine.Proof.Luck.Steps
import GyreHelped.Engine.Proof.Luck.Figures
/-! # The chance of the relay

The forger that relays one key generation and then searches (`relayForger`) calls the coin hash at most 21 times and starts one key
generation of the least honest helper (`relayForger_bounded`). Its key generation ends unless a draw of batch 1 is zero, which has
chance at most `5904/q` (`void_chance`), or a coin falls on one of the 33 nodes of the folds (`node_chance`). So it wins with chance at least
`99/100` once the relay is shown to end on every other path (`relay_wins_of`), while its term for luck is below `2^-300` (`luck_small`). -/
set_option maxRecDepth 8000
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Luck
open Finset hiding image
open Gyre.Circuit (KeyDraw)
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {α γ : Type}
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {w : Own p L}

/-! ## Counts of moves -/

section Counts
variable {o : Move p L → Bool}

theorem each_sum {Q : Type} {R : Q → Type} {o : Q → Bool} {n : ℕ} {f : Fin n → Prog Q R α} {a : Fin n → ℕ}
    (h : ∀ i, (f i).Calls o (a i)) : (each n f).Calls o (∑ i, a i) := by
  induction n with
  | zero => exact Prog.Calls.pure _ _
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (h 0).bind fun _ => (ih fun i => h i.succ).bind_le (b := 0) (fun _ => Prog.Calls.pure _ _) le_rfl

theorem ask_calls (st : Step p) (n : PId) : (st.ask n : Prg p L _).Calls o (o (st.move n)).toNat := by
  cases st <;> exact Prog.Calls.call _

variable (h1 : ∀ (st : Step p) n, st ≠ .toss → o (st.move n) = false)
include h1
theorem ask_zero {st : Step p} (h : st ≠ .toss) (n : PId) : (st.ask n : Prg p L _).Calls o 0 :=
  (ask_calls st n).mono (by rw [h1 st n h]; rfl)
theorem askAll_zero (C : Crew p L κ) (D : Desk p κ) {st : Fin p.M → Step p} (h : ∀ j, st j ≠ .toss) :
    (C.askAll E sl w D st).Calls o 0 := c0_each fun j => (Prog.Calls.pure _ _).ite (ask_zero h1 (h j) _)
theorem tellAll_zero (C : Crew p L κ) {st : Fin p.M → Step p} (h : ∀ j, st j ≠ .toss) : (C.tellAll st).Calls o 0 :=
  c0_each fun j => (Prog.Calls.pure _ _).ite (ask_zero h1 (h j) _)

variable {a b : ℕ} (h2 : ∀ x, (o (.coin x)).toNat ≤ a) (h3 : ∀ n, (o (.toss n)).toNat ≤ b)
include h2 h3
theorem drive_calls (C : Crew p L κ) (c : Plan κ Unit γ) : ∀ (D : Desk p κ) (m : ℕ), Coins c m →
    (C.drive E sl w c D).Calls o (m * (a + p.M * b)) := by
  have z {β β' : Type} {q : Prg p L β} {f : β → Prg p L β'} {n : ℕ} (hq : q.Calls o 0) (hf : ∀ x, (f x).Calls o n) :
      (q >>= f).Calls o n := hq.bind_le hf (by omega)
  induction c with
  | deal r n k ih => exact fun D m h => z (askAll_zero h1 C D (by simp)) fun _ => ih _ m h
  | take k ih => exact fun D m h => z (tellAll_zero h1 C (by simp)) fun _ => ih _ m h
  | «show» v k ih =>
    exact fun D m h => z (askAll_zero h1 C D (by simp)) fun _ => z (tellAll_zero h1 C (by simp)) fun _ => ih _ _ m (h _)
  | echo k ih => exact fun D m h => z (askAll_zero h1 C D (by simp)) fun _ => z (tellAll_zero h1 C (by simp)) fun _ => ih _ m h
  | list v k ih =>
    exact fun D m h => z (askAll_zero h1 C D (by simp)) fun _ => z (tellAll_zero h1 C (by simp)) fun _ => ih _ _ m (h _)
  | sealed v k ih =>
    exact fun D m h => z (askAll_zero h1 C D (by simp)) fun _ => z (tellAll_zero h1 C (by simp)) fun _ => ih _ _ m (h _)
  | coin t k ih =>
    intro D m h
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := h.1; omega⟩
    refine ((Prog.Calls.call _).mono (h2 _)).bind_le (b := p.M * b + m * (a + p.M * b)) (fun r => Prog.Calls.bind ?_ fun _ =>
      ih r _ m (h.2 r)) (by ring_nf; rfl)
    exact Prog.Calls.each fun j => (Prog.Calls.pure _ _).ite ((ask_calls .toss _).mono (h3 _))
  | pass a => exact fun _ _ _ => Prog.Calls.pure _ _
  | stop => exact fun _ _ _ => Prog.Calls.pure _ _

theorem relayForger_calls (hc : Coins (keySkeleton p E sl) 21) (r : Run p) (h4 : ∀ i, o (.keygen (.inr i) r) = false)
    (h5 : ∀ i rc, o (.receive i r rc) = false) :
    (relayForger H E sl w r).Calls o (∑ j, (o (.keygen (.inl j) r)).toNat + 21 * (a + p.M * b)) := by
  refine Prog.Calls.bind_le (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) le_rfl
  refine Prog.Calls.bind (each_sum fun j => (Prog.Calls.pure _ _).ite (Prog.Calls.call _)) fun ns => ?_
  refine Prog.Calls.bind_le (a := 0) (c0_each fun i => (Prog.Calls.pure _ _).ite ((Prog.Calls.pure _ _).ite
    (c0_bind (Prog.Calls.call_zero (h4 i) 0) fun _ => ask_zero h1 (by simp) _))) (fun hold => ?_) (Nat.zero_add _).le
  refine Prog.Calls.bind_le (b := 0) (drive_calls h1 h2 h3 _ _ _ 21 hc) (fun y => ?_) le_rfl
  exact c0_bind (c0_each fun i => (Prog.Calls.pure _ _).ite (Prog.Calls.call_zero (h5 i _) 0)) fun _ => Prog.Calls.pure _ _
end Counts

theorem card_first : #p.first ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  have key {a b : Fin p.M} (ha : a ∈ p.first) (hb : b ∈ p.first) : ¬ a < b := fun h => by
    simp only [Setup.first, firstOut, mem_filter, mem_univ, true_and, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff] at ha hb
    exact hb.2 trivial ⟨ha.1, h⟩
  exact le_antisymm (not_lt.1 (key hb ha)) (not_lt.1 (key ha hb))

/-- **The forger asks little**: at most 21 calls of the coin hash, none of `G`, no batch and one key generation. -/
theorem relayForger_bounded (hc : Coins (keySkeleton p E sl) 21) (r : Run p) : Bounded (relayForger H E sl w r) 21 0 0 1 := by
  refine ⟨(relayForger_calls (a := 1) (b := 0) (fun st n h => by cases st <;> rfl) (fun _ => le_rfl) (fun _ => le_rfl) hc r
      (fun _ => rfl) fun _ _ => rfl).mono (by simp),
    (relayForger_calls (a := 0) (b := 0) (fun st n h => by cases st <;> rfl) (fun _ => le_rfl) (fun _ => le_rfl) hc r
      (fun _ => rfl) fun _ _ => rfl).mono (by simp),
    (relayForger_calls (a := 0) (b := 0) (fun st n h => by cases st <;> rfl) (fun _ => le_rfl) (fun _ => le_rfl) hc r
      (fun _ => rfl) fun _ _ => rfl).mono (by simp),
    (relayForger_calls (a := 0) (b := 0) (fun st n h => by cases st <;> rfl) (fun _ => le_rfl) (fun _ => le_rfl) hc r
      (fun _ => rfl) fun _ _ => rfl).mono ?_⟩
  refine le_trans (le_of_eq ?_) (card_first (p := p))
  rw [card_eq_sum_ones, ← filter_mem_eq_inter.trans (univ_inter p.first), sum_filter]
  simp only [mul_zero, add_zero]
  exact sum_congr rfl fun j _ => by by_cases h : j ∈ p.first <;> simp [h]

/-! ## Coins on a node -/

/-- The moves that may call the coin hash. -/
def tosses : Move p L → Bool | .coin _ => true | .toss _ => true | _ => false
/-- The table holds a coin on a node. -/
def NodeHit (T : Tab p L) : Prop := ∃ z v, T (.coin z) = some v ∧ ¬ Off v

theorem off_chance : mean (unif (Ext Fq)) (fun v => ind (¬ Off v)) ≤ 33 / (q : ℝ≥0∞) ^ 16 := by
  have h := mean_unif_set (α := Ext Fq) ((fun j : ℕ => Ext.of (j : Fq)) '' (range 33 : Finset ℕ)) 33
    ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, card_range]))
  rw [card_ext] at h
  refine (mean_ind_mono _ fun v _ hv => ?_).trans (h.trans_eq (by push_cast; rfl))
  simp only [Off, not_forall, not_not] at hv
  obtain ⟨j, hj, rfl⟩ := hv
  exact ⟨j, by simpa using Nat.lt_succ_of_le hj, rfl⟩

theorem tab_node (q' : Inner p L α) {n : ℕ} (h : q'.Calls isCoin n) (T : Tab p L) :
    mean (lawWith tabHost q' T) (fun r => ind (NodeHit r.2)) ≤ ind (NodeHit T) + n * (33 / (q : ℝ≥0∞) ^ 16) := by
  refine mean_lawWith_le_calls (Ψ := fun T => ind (NodeHit T)) (Inv := fun _ _ => True) (c := fun _ => false)
    (fun _ _ _ _ _ _ _ => trivial) (fun x T _ _ _ => ?_) h.law (Prog.Calls.none q' 0).law trivial
  rcases x with e | z
  · exact e.elim
  cases hz : T z with
  | some v => simp only [tabHost, hz, mean_pure]; exact le_self_add
  | none =>
    simp only [tabHost, hz, mean_map]
    by_cases hc : ∃ y, z = .coin y
    · obtain ⟨y, rfl⟩ := hc
      refine (mean_ind_mono (E' := fun v => NodeHit T ∨ ¬ Off v) _ fun v _ hv => ?_).trans
        ((mean_ind_or_le _ _ _).trans ?_)
      · obtain ⟨z', v', h1, h2⟩ := hv
        by_cases e : z' = y
        · subst e; rw [update_self] at h1; exact .inr (Option.some.inj h1 ▸ h2)
        · rw [update_of_ne (by simpa using e)] at h1; exact .inl ⟨z', v', h1, h2⟩
      · rw [mean_const]
        exact add_le_add le_rfl (off_chance.trans_eq (by simp [isCoin]))
    · refine (mean_le _ fun v _ => ind_mono fun hv => ?_).trans le_self_add
      obtain ⟨z', v', h1, h2⟩ := hv
      refine ⟨z', v', ?_, h2⟩
      rwa [update_of_ne fun e => hc ⟨z', e.symm⟩] at h1

theorem answer_coins (ω : Table p L) (mv : Move p L) (s : State p L) :
    (answer (Q := Empty) (R := fun _ => Unit) H E sl ω mv s).Calls isCoin (tosses mv).toNat := by
  by_cases hc : ∃ x, mv = .coin x
  · obtain ⟨x, rfl⟩ := hc
    exact (Prog.Calls.call_one _).map
  by_cases ht : ∃ n, mv = .toss n
  · obtain ⟨n, rfl⟩ := ht
    have step {κ : ℕ} {β : Type} (mk : Marks p κ) j cv sent (c : Plan κ Fq β) x said :
        (stepPlan (L := L) (Q := Empty) (R := fun _ => Unit) mk j cv sent c (.toss n) x said).Calls isCoin 1 := by
      by_cases h : x.halted = true ∨ ∀ t k, c ≠ .coin t k
      · exact (stepPlan_toss_noCoin _ _ _ _ _ _ _ _ h).mono (by omega)
      · simp only [not_or, not_forall, not_not, Bool.not_eq_true] at h
        obtain ⟨hh, t, k, rfl⟩ := h
        rw [stepPlan_toss_coin _ _ _ _ _ _ _ _ _ hh]
        exact (Prog.Calls.call_one _).map
    show (procStep (Q := Empty) (R := fun _ => Unit) E sl (fun _ _ _ _ v => v) ω (.toss n) n s).Calls isCoin 1
    unfold procStep
    split
    · split
      · split
        · exact (step ..).map
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · split
      · split
        · exact (step ..).map
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
  · exact (answer_noCoin H E sl ω mv s (fun x e => hc ⟨x, e⟩) fun n e => ht ⟨n, e⟩).mono (Nat.zero_le _)

/-- **Coins on a node.** A program with at most `n` calls of the coin hash and tosses leaves a coin on a node with chance at most
`33 n/q^16`. -/
theorem node_chance (ω : Table p L) {𝒜 : Prg p L α} {n : ℕ} (h : 𝒜.Calls tosses n) (s : State p L) :
    mean (lawWith (host H E sl ω) 𝒜 (s, fun _ => none)) (fun r => ind (NodeHit r.2.2)) ≤ n * (33 / (q : ℝ≥0∞) ^ 16) := by
  refine (mean_lawWith_le_calls (Ψ := fun st : State p L × Tab p L => ind (NodeHit st.2)) (Inv := fun _ _ => True)
    (δ := 33 / (q : ℝ≥0∞) ^ 16) (c := fun _ => false) (fun _ _ _ _ _ _ _ => trivial) (fun mv st _ _ _ => ?_) h.law (Prog.Calls.none 𝒜 0).law trivial).trans ?_
  · simp only [host, mean_map]
    exact tab_node _ (answer_coins ω mv st.1) st.2
  · rw [ind_neg (by rintro ⟨_, _, h, -⟩; cases h), zero_add]

/-- A table that the run leaves, with no coin on a node, is part of answers with all coins off the nodes. -/
theorem exists_fix (ω : Table p L) {𝒜 : Prg p L α} {s : State p L} {r : α × State p L × Tab p L}
    (hr : r ∈ (lawWith (host H E sl ω) 𝒜 (s, fun _ => none)).support) (hn : ¬ NodeHit r.2.2) :
    ∃ O : Fix p L, O.Ok ∧ Agrees O r.2.2 ∧ ∀ z, Off (O (.coin z)) := by
  have ok : ∀ z v, r.2.2 z = some v → v ∈ (Oracle.law z).support :=
    lawWith_inv (Inv := fun st : State p L × Tab p L => ∀ z v, st.2 z = some v → v ∈ (Oracle.law z).support)
      (fun mv st hT y hy => by
        obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        refine lawWith_inv (Inv := fun T : Tab p L => ∀ z v, T z = some v → v ∈ (Oracle.law z).support)
          (fun c T hT y hy z v hz => ?_) _ hT x hx
        rcases c with e | c
        · exact e.elim
        cases hc : T c with
        | some u => simp only [tabHost, hc, PMF.mem_support_pure_iff] at hy; rw [hy] at hz; exact hT z v hz
        | none =>
          simp only [tabHost, hc] at hy
          obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
          by_cases e : z = c
          · subst e; simp only [update_self] at hz; exact Option.some.inj hz ▸ hu
          · simp only [update_of_ne e] at hz; exact hT z v hz) 𝒜 (fun _ _ h => by cases h) r hr
  refine ⟨fun z => (r.2.2 z).getD (zeroFix p L z), fun z => ?_, fun z v h => by simp [h], fun z => ?_⟩
  · cases h : r.2.2 z with
    | none => simp only [h]; exact zeroFix_ok z
    | some v => simp only [h]; exact ok z v h
  · cases h : r.2.2 (.coin z) with
    | none => simp only [h]; exact offNode_ne
    | some v => simp only [h]; by_contra h'; exact hn ⟨z, v, h, h'⟩

/-! ## A void key batch -/

theorem mean_zero {Ω : Type} [Fintype Ω] [Nonempty Ω] [AddGroup Ω] (f : Ω → Fq) (h : ∀ a : Fq, ∃ s, ∀ x, f (x + s) = f x + a) :
    mean (unif Ω) (fun x => ind (f x = 0)) ≤ 1 / (q : ℝ≥0∞) := by
  have e (a : Fq) : mean (unif Ω) (fun x => ind (f x + a = 0)) = mean (unif Ω) fun x => ind (f x = 0) := by
    obtain ⟨s, hs⟩ := h a
    rw [← mean_unif_equiv (Equiv.addRight s) fun x => ind (f x = 0)]
    simp only [Equiv.coe_addRight, hs]
  have one : ∑ a : Fq, mean (unif Ω) (fun x => ind (f x + a = 0)) = 1 := by
    rw [← mean_sum]
    refine (mean_congr _ fun x _ => ?_).trans (mean_const _ 1)
    rw [sum_eq_single (-f x) (fun a _ ha => ind_neg fun h => ha (eq_neg_of_add_eq_zero_right h)) (by simp), ind_pos (by simp)]
  simp only [e, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at one
  rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num [q])) (.inl (by simp)), mul_comm, one]

attribute [local irreducible] Gyre.Circuit.places in
theorem live_of_ne {τ : ℕ → Fin 1 → Fq} (h : ∀ x < 5904, τ x 0 ≠ 0) : (Key.circuit LinearMap.id τ).run.2 ≠ none := by
  have one (x : ℕ) : τ x = Key.one (τ x 0) := funext fun s => by rw [Subsingleton.elim s 0]; rfl
  rw [(Key.circuit_run (a := fun i => τ (Key.bitPlace i) 0) (t := fun i => τ (Key.tritPlace i) 0)
    (l := fun i => τ (Key.maskPlace i) 0) (fun _ _ => one _) (fun _ _ => one _) fun _ _ => one _).2]
  refine Key.bind_map_ne _ (Key.places_isSome (fun i hi => ?_) (by norm_num)) (Key.places_isSome (fun i hi => ?_) (by norm_num))
  · have := h (Key.bitPlace i) (by unfold Key.bitPlace; omega)
    exact mul_ne_zero this this
  · have := h (Key.tritPlace i) (by unfold Key.tritPlace; omega)
    exact mul_ne_zero this (mul_ne_zero this this)

/-- **A void key batch.** Over the uniform table, batch 1 gives no draw with chance at most `5904/q`: each of its 5,904 draws is uniform,
since a shift of streams between honest helpers moves it by any value. -/
theorem void_chance (hp : p.Ok) (r : Run p) :
    mean (unif (Table p L)) (fun ω => ind (¬ ∃ k, DrawsKey (w.lanes ω 1 r (.inr ()) 1) k)) ≤ 5904 / (q : ℝ≥0∞) := by
  refine (mean_ind_mono (E' := fun ω => ∃ x ∈ range 5904, w.lanes ω 1 r (.inr ()) 1 x 0 = 0) _ fun ω _ hω => ?_).trans
    ((mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ (1 / (q : ℝ≥0∞)) fun x hx => ?_).trans ?_))
  · by_contra hn
    exact hω (exists_drawsKey (live_of_ne fun x hx h => hn ⟨x, mem_range.2 hx, h⟩))
  · refine mean_zero (fun ω => w.lanes ω 1 r (.inr ()) 1 x 0) fun a => ?_
    obtain ⟨δ, -, h⟩ := exists_shift w hp (geo_ok hp) r (.inr ()) (k := 1) (by norm_num) (n := 5904) (by norm_num) fun _ _ => a
    exact ⟨_, fun ω => congrFun (h ω x (mem_range.1 hx)).1 0⟩
  · rw [card_range, nsmul_eq_mul, mul_one_div]
    exact le_of_eq (by norm_num)

/-! ## The forger wins -/

theorem accepts_eq (pk : PK) (m : Bytes) (σ : Sig) :
    accepts (LowerBounds.Exact.fixedHash H) 55 pk m σ = pure (Accepted H pk m σ) := by
  unfold Accepted
  rw [Gyre.Online.accepts_fixed]
  exact congrArg pure (propext ⟨fun h => congrArg pure (eq_true h), fun h => of_eq_true (Prog.ret.inj h)⟩)

/-- The chance that an event of the end of the game fails, through the host. -/
theorem pr_fail (φ : Run p × Bytes × Sig → State p L → Table p L → Prop) (𝒜 : Adversary p L) :
    1 - Env.closed.Pr ((fun z => φ z.1 z.2.1 z.2.2) <$> play (Q := Empty) (R := fun _ => Unit) H E sl 𝒜) =
      (mean (unif (Table p L)) fun ω => mean (lawWith (host H E sl ω) 𝒜 (State.empty, fun _ => none))
        fun r => ind (¬ φ r.1 r.2.1 ω)).toReal := by
  rw [← Env.pr_not, Env.Pr, Env.law_map, Env.law_map, law_play, PMF.map_bind, PMF.map_bind, ← mean_ind_true, mean_bind]
  refine congrArg _ (congrArg _ (funext fun ω => ?_))
  rw [PMF.map_comp, PMF.map_comp, mean_map]
  rfl

/-- **The forger wins** with chance at least `99/100`, once the relay of key generation ends on every path off the two bad events. -/
theorem relay_wins_of (hp : p.Ok) {r : Run p} (hK : KeyRelays H E sl w r) (hc : Coins (keySkeleton p E sl) 21) {count : ℕ}
    (h1 : 1 ≤ count) (n : ℕ) : (99 / 100 : ℝ) ≤ (Layer.W H E).Pr (game H E sl count n (relayForger H E sl w r)) := by
  let φ (y : Run p × Bytes × Sig) (s : State p L) (ω : Table p L) : Prop :=
    Accepted H (PK.of (keyOf E ω s y.1).1 (keyOf E ω s y.1).2) y.2.1 y.2.2 ∧ y.1 ∈ s.born ∧ ¬ s.Signed y.1 y.2.1 ∧
      s.born.length ≤ count ∧ ∀ r' ∈ s.born, (s.lanes r').length ≤ n
  have e : game H E sl count n (relayForger H E sl w r) =
      (fun z => φ z.1 z.2.1 z.2.2) <$> play (Q := Empty) (R := fun _ => Unit) H E sl (relayForger H E sl w r) := by
    rw [map_eq_bind_pure_comp]
    refine congrArg _ (funext fun ⟨⟨r', m, σ⟩, s, ω⟩ => ?_)
    exact congrArg (· >>= _) (accepts_eq (H := H) (PK.of (keyOf E ω s r').1 (keyOf E ω s r').2) m σ)
  have win (ω : Table p L) (k : KeyDraw) (hk : DrawsKey (w.lanes ω 1 r (.inr ()) 1) k) (O : Fix p L) (hO : O.Ok)
      (hc : ∀ z, Off (O (.coin z))) : Must O H E sl ω (relayForger H E sl w r) State.empty fun y s => φ y s ω := by
    refine (hK ω k O hk hO hc).bind fun K s hs => ?_
    refine ⟨?_, by rw [hs.rest]; simp, ?_, by rw [hs.rest]; exact h1, by rw [hs.rest]; simp [State.lanes, State.empty]⟩
    · simp only [hs.key, hs.pk]
      exact epsilon_spec (GyreHelped.Witness.exists_accepted H (k.2.2, E k.2.2) (draw_short k))
    · rw [hs.rest]
      rintro ⟨a, -, ⟨j, hj⟩, h⟩
      cases h j hj
  have calls : (relayForger H E sl w r).Calls tosses (21 * 1025) :=
    (relayForger_calls (a := 1) (b := 1) (fun st n h => by cases st <;> first | rfl | exact (h rfl).elim) (fun _ => le_rfl)
      (fun _ => le_rfl) hc r (fun _ => rfl) fun _ _ => rfl).mono (by have := hp.1.2.2.2; simp [tosses]; omega)
  have bound : (mean (unif (Table p L)) fun ω => mean (lawWith (host H E sl ω) (relayForger H E sl w r) (State.empty, fun _ => none))
      fun y => ind (¬ φ y.1 y.2.1 ω)) ≤ (21 * 1025 : ℕ) * (33 / (q : ℝ≥0∞) ^ 16) + 5904 / (q : ℝ≥0∞) := by
    refine (mean_le_add_bad _ (g' := fun _ => (21 * 1025 : ℕ) * (33 / (q : ℝ≥0∞) ^ 16))
      (B := fun ω => ¬ ∃ k, DrawsKey (w.lanes ω 1 r (.inr ()) 1) k) (fun ω => mean_ind_le_one _ _) fun ω _ hω => ?_).trans
      (add_le_add (mean_const _ _).le (void_chance hp r))
    obtain ⟨k, hk⟩ := not_not.1 hω
    refine (mean_ind_mono _ fun y hy hφ => ?_).trans (node_chance ω calls State.empty)
    by_contra hn
    obtain ⟨O, hO, hA, hoff⟩ := exists_fix ω hy hn
    exact hφ ((win ω k hk O hO hoff).support hy hA)
  have h := pr_fail (H := H) (E := E) (sl := sl) φ (relayForger H E sl w r)
  have small : ((21 * 1025 : ℕ) * (33 / (q : ℝ≥0∞) ^ 16) + 5904 / (q : ℝ≥0∞)).toReal ≤ 1 / 100 := by
    have hq : (q : ℝ≥0∞) ≠ 0 := by norm_num [q]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (pow_ne_zero _ hq)))
      (ENNReal.div_ne_top (by simp) hq)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    norm_num [q]
  have hle := (ENNReal.toReal_mono (by
    have hq : (q : ℝ≥0∞) ≠ 0 := by norm_num [q]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (pow_ne_zero _ hq)),
      ENNReal.div_ne_top (by simp) hq⟩) bound).trans small
  rw [e]
  show _ ≤ Env.closed.Pr _
  linarith

/-- The forger's term for luck is below `2^-300`. -/
theorem luck_small (hp : p.Ok) : luck p 21 0 1 ≤ 1 / 2 ^ 300 := by
  unfold luck
  have he := eps_lt p hp.2.2.2.1
  have h : ((21 : ℕ) : ℝ) / (q : ℝ) ^ 16 ≤ 1 / 2 ^ 343 := by
    rw [div_le_div_iff₀ (by norm_num [q]) (by positivity), one_mul]
    have : (21 : ℕ) * 2 ^ 343 ≤ q ^ 16 := by decide +kernel
    exact_mod_cast this
  have h' : (3 : ℝ) * (1 / 2 ^ 343) ≤ 1 / 2 ^ 300 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : (3 : ℕ) * 2 ^ 300 ≤ 2 ^ 343 := by decide +kernel
    exact_mod_cast this
  push_cast at h ⊢
  linarith
end GyreHelped.Engine.Witness
