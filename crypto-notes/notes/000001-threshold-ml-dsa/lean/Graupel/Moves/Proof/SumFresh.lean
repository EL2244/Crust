import Graupel.Moves.Proof.SumSteps
/-! # Across resharing under adaptive corruption: the coins of a sum are fresh, and a corruption writes them -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Common (Nothing)
open Graupel.Proof.Up (Reads still maskOf yields_mask val_yields)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Falls.Sums (cast_mod)
open Graupel.Falls.Sums.Offset (val_route)
open scoped ENNReal
variable {L : Line} {k : Kind} {α β : Type}
attribute [local irreducible] each

/-! ## The oracles of the real game -/
variable (g : (z : Top) → z.Ans engine)
/-- A call on the points of coins. -/
abbrev reading (z : Place L) : Prog (Empty ⊕ Cell L) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr (Sum.inr (Sum.inl z)))
theorem val_reading (z : Place L) (fin) (T s) : val (ground g) fin (reading z) (T, s) =
    (T z).elim (avg z.law fun v => fin v (update T z (some v), s)) fun v => fin v (T, s) :=
  (Up.val_call ..).trans ((avg_map ..).trans (avg_drawn ..))
theorem ground_cells (p : Prog (Deal.Cell L) Deal.Cell.Ans α) (fin) (A D u) :
    val (ground g) fin (p.via fun z => call (Sum.inr (Sum.inr (Sum.inr z)))) (A, D, u) =
      val (drawn Deal.Cell.law) (fun a D => fin a (A, D, u)) p D :=
  val_route (H := ground g) (H' := drawn Deal.Cell.law) (fun D => (A, D, u))
    (fun z _ _ => (Up.val_call _ (Sum.inr (Sum.inr (Sum.inr z))) ..).trans ((avg_map ..).trans (Eq.symm (Up.val_call ..)))) fin p D
theorem reads_plain (E : Evaluator) (κ : Up.Keys engine) : Reads g (ground g) (plain (L := L) E κ).up := fun _ _ =>
  (lawWith_call ..).trans (PMF.pure_map ..)
/-- Reading new points, one for each marked party, is drawing their coins. -/
theorem read_new (r : L.Place) (u : Use) (s : Cells L × Unit) (d : β) : ∀ {n : ℕ} (p : Fin n → Party) (w : Fin n → Seed)
    (x : Fin n → Context) (c : Fin n → Prop) [DecidablePred c] (ψ : Fin n → Prog (Empty ⊕ Cell L) (Two Nothing Cell.Ans) β)
    (φ : Fin n → u.Coins → β) (T : Coins L) (F : (Fin n → β) → _ → ℝ≥0∞) (F' : (Fin n → u.Coins) → ℝ≥0∞), Injective p →
    (∀ i fin T, val (ground g) fin (ψ i) (T, s) = val (ground g) (fun v t => fin (φ i v) t) (reading ⟨r, p i, w i, u, x i⟩) (T, s)) →
    (∀ i, c i → T ⟨r, p i, w i, u, x i⟩ = none) →
    (∀ v T₁, (∀ i, c i → T₁ ⟨r, p i, w i, u, x i⟩ = some (v i)) → (∀ z, (∀ i, c i → ⟨r, p i, w i, u, x i⟩ ≠ z) → T₁ z = T z) →
      F (fun i => if c i then φ i (v i) else d) (T₁, s) ≤ F' v) →
    val (ground g) F (each n fun i => if c i then ψ i else pure d) (T, s) ≤ avg (each n fun i => Place.law ⟨r, p i, w i, u, x i⟩) F'
  | 0, _, _, _, _, _, _, _, T, F, F', _, _, _, go => by
    rw [each_zero, each_zero]
    exact (val_pure ..).trans_le ((le_of_eq_of_le (congrArg (F · _) (funext fun i => i.elim0))
      (go Fin.elim0 T (fun i => i.elim0) fun _ _ => rfl)).trans_eq (avg_pure ..).symm)
  | n + 1, p, w, x, c, _, ψ, φ, T, F, F', inj, hψ, new, go => by
    have ne (i : Fin n) : (⟨r, p i.succ, w i.succ, u, x i.succ⟩ : Place L) ≠ ⟨r, p 0, w 0, u, x 0⟩ := fun e =>
      Fin.succ_ne_zero i (inj (congrArg Place.j e))
    have rest (v : u.Coins) (T₀ : Coins L) (e0 : c 0 → T₀ ⟨r, p 0, w 0, u, x 0⟩ = some v)
        (e1 : ∀ z, (c 0 → ⟨r, p 0, w 0, u, x 0⟩ ≠ z) → T₀ z = T z) :
        val (ground g) F ((each n fun i => if c i.succ then ψ i.succ else pure d) >>=
          fun r => pure (Fin.cons (if c 0 then φ 0 v else d) r)) (T₀, s) ≤
        avg (each n fun i => Place.law ⟨r, p i.succ, w i.succ, u, x i.succ⟩) fun r => F' (Fin.cons v r) := by
      rw [val_bind]
      refine read_new r u s d _ _ _ _ _ (fun i => φ i.succ) T₀ _ _ (inj.comp (Fin.succ_injective n)) (fun i => hψ i.succ)
        (fun i ci => (e1 _ fun _ => (ne i).symm).trans (new _ ci)) fun r T₁ a b => (val_pure ..).trans_le (le_of_eq_of_le
          (congrArg (F · _) (funext fun i => by cases i using Fin.cases <;> rfl)) (go (Fin.cons v r) T₁ (fun i ci => ?_) fun z n => ?_))
      · cases i using Fin.cases
        exacts [(b _ fun i _ => ne i).trans (e0 ci), a _ ci]
      · exact (b z fun i => n i.succ).trans (e1 z (n 0))
    rw [each_succ, each_succ]
    refine (val_bind ..).trans_le (le_of_le_of_eq ?_ ((mean_bind ..).trans (congrArg _ (funext fun _ => mean_map ..))).symm)
    by_cases c0 : c 0
    · rw [if_pos c0, hψ]
      refine (val_reading g ⟨r, p 0, w 0, u, x 0⟩ ..).trans_le ?_
      rw [new 0 c0]
      refine avg_le_avg fun v _ => ?_
      have := rest v _ (fun _ => update_self ..) fun z n => update_of_ne (n c0).symm ..
      rwa [if_pos c0] at this
    · rw [if_neg c0, val_pure, ← avg_const (Place.law ⟨r, p 0, w 0, u, x 0⟩) (val ..)]
      refine avg_le_avg fun v _ => ?_
      have := rest v T (absurd · c0) fun _ _ => rfl
      rwa [if_neg c0] at this

/-! ## The tables -/
theorem places_law (y : Family L k) : (each 128 fun j => (y.place j).law) =
    (unif (Party → Fin k.n → NoiseBytes)).map fun u j => k.coins (u j) := Falls.Sums.places_law y.old
variable {P P' : Place L → Prop} {C : L.Place → Finset Party} {H : Finset Party} {T T' T₁ W : Coins L} {K : Place L → Option Key}
  {l : List (Given L)} (c : Core P C T T' W K l)
include c
theorem Core.congr (e : ∀ z, P' z ↔ P z) : Core P' C T T' W K l := (funext fun z => propext (e z) : P' = P) ▸ c
theorem Core.grow {e : Party → Place L} {K' l'} (new : ∀ j ∈ H, ¬ P (e j)) (b : ∀ z, (∀ j ∈ H, e j ≠ z) → T₁ z = T z)
    (b' : ∀ z, (∀ j ∈ H, e j ≠ z) → K' z = K z) (sub : ∀ a ∈ l, a ∈ l')
    (given : ∀ a ∈ l', a ∈ l ∨ L.t a.y.c ≤ #a.H + #(C a.y.c) ∧
      ∀ j ∈ a.H, j ∉ C a.y.c ∧ T₁ (a.y.place j) = some (a.k.coins (a.u j)) ∧ ∃ i ∈ H, e i = a.y.place j)
    (noise : ∀ j ∈ H, (e j).u ≠ .unlock → ∃ a ∈ l', (e j).j ∈ a.H ∧ a.y.place (e j).j = e j)
    (keys : ∀ i ∈ H, ∀ r j s x, e i = ⟨r, j, s, .unlock, x⟩ → ∃ k, K' ⟨r, j, s, .unlock, x⟩ = some k ∧ T₁ ⟨r, j, s, .unlock, x⟩ = some k) :
    Core (fun z => (∃ j ∈ H, e j = z) ∨ P z) C T₁ T' W K' l' := by
  have old {z} (p : P z) : ∀ j ∈ H, e j ≠ z := fun j hj a => new j hj (a ▸ p)
  refine ⟨fun z n => ?_, fun a ha => ?_, ?_, fun r j s x p => ?_⟩
  · have o : ∀ j ∈ H, e j ≠ z := fun j hj a => n (.inl ⟨j, hj, a⟩)
    rw [b z o, b' z o]; exact c.free z fun p => n (.inr p)
  · rcases given a ha with m | m
    · refine ⟨(c.given a m).1, fun j hj => ?_⟩
      obtain ⟨a1, a2, a3⟩ := (c.given a m).2 j hj
      exact ⟨a1, (b _ (old a3)).trans a2, .inr a3⟩
    · exact ⟨m.1, fun j hj => ⟨(m.2 j hj).1, (m.2 j hj).2.1, .inl (m.2 j hj).2.2⟩⟩
  · rintro z (⟨j, hj, rfl⟩ | p) n
    · exact .inr (noise j hj n)
    · rw [b z (old p)]; exact (c.noise z p n).imp_right fun ⟨a, ha, m⟩ => ⟨a, sub a ha, m⟩
  · rcases p with ⟨i, hi, a⟩ | p
    · exact ⟨(c.free _ (a ▸ new i hi)).2.1, keys i hi r j s x a⟩
    · rw [b _ (old p), b' _ (old p)]; exact c.keys r j s x p
omit c in
theorem shows_eq (m : Seat L) : ∀ (l : List (Given L)) (W : Coins L),
    (∀ a ∈ l, m.2 ∈ a.H → T (a.y.place m.2) = some (a.k.coins (a.u m.2))) → ∀ z,
    shows m l W z = if ∃ a ∈ l, Within m a.y.c a.H ∧ a.y.place m.2 = z then T z else W z
  | [], _, _, _ => (if_neg (by simp)).symm
  | a :: l, W, h, z => by
    rw [shows, shows_eq m l _ fun b hb => h b (List.mem_cons_of_mem _ hb)]
    by_cases e : ∃ a ∈ l, Within m a.y.c a.H ∧ a.y.place m.2 = z
    · rw [if_pos e, if_pos (e.imp fun _ m => ⟨List.mem_cons_of_mem _ m.1, m.2⟩)]
    rw [if_neg e]
    by_cases d : Within m a.y.c a.H ∧ a.y.place m.2 = z
    · obtain ⟨d, rfl⟩ := d
      rw [if_pos d, if_pos ⟨a, List.mem_cons_self, d, rfl⟩, update_self, h a List.mem_cons_self d.2.1]
    · have no : ¬ ∃ b ∈ a :: l, Within m b.y.c b.H ∧ b.y.place m.2 = z :=
        fun ⟨b, hb, u⟩ => (List.mem_cons.1 hb).elim (fun q => d (q ▸ u)) fun q => e ⟨b, q, u⟩
      rw [if_neg no]
      split_ifs with u
      exacts [update_of_ne (fun q => d ⟨u, q.symm⟩) .., rfl]
omit c in
theorem Core.fall {r : Deal.Record L} (c : Core P r.fallen T T' W K l) {m : Seat L} (f : r.Falls m) :
    Core P (r.fall m).fallen T T' (shows m l W) K (l.map (Given.drop m)) := by
  have e := shows_eq (T := T) m l W fun a ha u => ((c.given a ha).2 _ u).2.1
  have within {a} (ha : a ∈ l) (q : a.y.c = m.1) (u : m.2 ∈ a.H) : Within m a.y.c a.H :=
    ⟨q, u, by have := (c.given a ha).1; have := f.2; rw [q] at *; omega⟩
  refine ⟨fun z n => ?_, ?_, fun z p n => ?_, fun r j s x p => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := c.free z n
    exact ⟨a1, (e z).trans ((if_neg fun ⟨a, ha, u, q⟩ => n (q ▸ ((c.given a ha).2 _ u.2.1).2.2)).trans a2), a3,
      fun u => a4 fun q => u (mem_fall.2 (.inr q))⟩
  · refine List.forall_mem_map.2 fun a ha => ?_
    obtain ⟨b1, b2⟩ := c.given a ha
    by_cases u : Within m a.y.c a.H
    · rw [Given.drop, if_pos u]
      refine ⟨?_, fun j hj => ⟨fun q => (mem_fall.1 q).elim (fun q => ne_of_mem_erase hj q.2) (b2 j (mem_of_mem_erase hj)).1,
        (b2 j (mem_of_mem_erase hj)).2⟩⟩
      have := u.2.2
      simp only [u.1, Deal.Record.fall, update_self, card_erase_of_mem u.2.1, card_insert_of_notMem f.1] at b1 ⊢
      omega
    · rw [Given.drop, if_neg u]
      exact ⟨b1.trans (Nat.add_le_add_left (card_le_card fun _ q => mem_fall.2 (.inr q)) _), fun j hj =>
        ⟨fun q => (mem_fall.1 q).elim (fun q => u (within ha q.1 (q.2 ▸ hj))) (b2 j hj).1, (b2 j hj).2⟩⟩
  · rcases c.noise z p n with ⟨a1, a2, a3⟩ | ⟨a, ha, a1, a2⟩
    · exact .inl ⟨mem_fall.2 (.inr a1), a2, (e z).trans (by rw [a3, ite_self])⟩
    have zc : a.y.c = z.c := congrArg Place.c a2
    by_cases q : z.c = m.1 ∧ z.j = m.2
    · exact .inl ⟨mem_fall.2 (.inl q), by rw [← a2, ((c.given a ha).2 _ a1).2.1]; rfl,
        (e z).trans (if_pos ⟨a, ha, within ha (zc.trans q.1) (q.2 ▸ a1), q.2 ▸ a2⟩)⟩
    · refine .inr ⟨_, List.mem_map_of_mem ha, ?_⟩
      by_cases u : Within m a.y.c a.H
      · rw [Given.drop, if_pos u]; exact ⟨mem_erase.2 ⟨fun d => q ⟨zc.symm.trans u.1, d⟩, a1⟩, a2⟩
      · rw [Given.drop, if_neg u]; exact ⟨a1, a2⟩
  · exact ⟨(e _).trans ((if_neg fun ⟨a, _, _, q⟩ => a.k.use_ne (congrArg Place.u q)).trans (c.keys r j s x p).1), (c.keys r j s x p).2⟩
theorem Core.look {z} (n : ¬ P z) (m : z.j ∈ C z.c) (v) : Core P C (update T z (some v)) (update T' z (some v)) W K l := by
  have old {w} (p : P w) : update T z (some v) w = T w := update_of_ne (fun e : w = z => n (e ▸ p)) ..
  refine ⟨fun w q => ?_, fun a ha => ⟨(c.given a ha).1, fun j hj => ?_⟩, fun w p q => old p ▸ c.noise w p q,
    fun r j s x p => old p ▸ c.keys r j s x p⟩
  · obtain ⟨a1, a2, a3, a4⟩ := c.free w q
    by_cases e : w = z
    · subst e; exact ⟨by rw [update_self, update_self], a2, a3, (absurd m ·)⟩
    · rw [update_of_ne e, update_of_ne e]; exact ⟨a1, a2, a3, a4⟩
  · obtain ⟨a1, a2, a3⟩ := (c.given a ha).2 j hj
    exact ⟨a1, (old a3).trans a2, a3⟩
omit c

/-! ## The steps -/
variable {g} {E : Evaluator} {κ : Up.Keys engine}
theorem val_veil {σ : Type} {key} (h : (x : Ask L) → σ → PMF (x.Reply × σ)) (x : Joint L) (F) (A b u) :
    val (withCoins (veilHost key h)) F (ask x) (A, b, u) =
      val (beside Deal.Cell.law h) (fun r u => F r.1 (A, r.2, u)) (toVeil key x b) u := (val_left ..).trans (avg_map ..)
theorem close_le {r : Deal.Record L} (c : Core P r.fallen T T' W K l) {key : RQ} {y : Family L k} {t} (few : #(r.fallen y.c) < L.t y.c)
    (held : L.t y.c ≤ #y.S ∧ ∀ j ∈ y.S \ r.fallen y.c, r.held (y.c, j)) (fits : ∃ ℓ, Fits key y t ℓ)
    (new : ∀ j ∈ y.S \ r.fallen y.c, ¬ P (y.place j)) {o st D F F'}
    (go : ∀ v u T₁, Core (fun z => (∃ j ∈ y.S \ r.fallen y.c, y.place j = z) ∨ P z) r.fallen T₁ T' W K (⟨k, y, y.S \ r.fallen y.c, u⟩ :: l) →
      F v (T₁, D, ()) ≤ F' (fun i => v i % k.m) (T', (o, r, st), D, ⟨k, y, y.S \ r.fallen y.c, u⟩ :: l, W)) :
    val (ground g) F (total E st.share reading y (y.S \ r.fallen y.c)) (T, D, ()) ≤
      val (withCoins (veilHost key (realBox E))) F' (ask (.close k y t)) (T', (o, r, st), D, l, W) := by
  have ne : (y.S \ r.fallen y.c).Nonempty := sdiff_nonempty.2 fun e => absurd (few.trans_le held.1) (not_lt.2 (card_le_card e))
  rw [val_veil, toVeil, dif_pos ⟨held, fits⟩, val_map]
  refine le_of_le_of_eq ?_ (Eq.symm (val_left _ _ (Ask.close k y ..) ..))
  rw [realBox, if_pos (good_of fits.choose_spec sdiff_subset ne _), total, val_map]
  refine (read_new g y.c k.use (D, ()) 0 id y.who (fun _ => y.x) (· ∈ y.S \ r.fallen y.c) _
    (fun j u i => smudge E k.noise k.m (y.part j (st.share (y.c, j)) i) (k.coins.symm u i)) T _
    (fun v => F' (fun i => (∑ j ∈ y.S \ r.fallen y.c, smudge E k.noise k.m (y.part j (st.share (y.c, j)) i) (k.coins.symm (v j) i)) % k.m)
      (T', (o, r, st), D, ⟨k, y, y.S \ r.fallen y.c, fun j => k.coins.symm (v j)⟩ :: l, W)) injective_id (fun _ _ _ => val_map ..)
    (fun j hj => (c.free _ (new j hj)).2.2.2 (mem_sdiff.1 hj).2) fun v T₁ a b => ?_).trans_eq ?_
  · refine (go _ (fun j => k.coins.symm (v j)) T₁ (c.grow new b (fun _ _ => rfl) (fun _ => List.mem_cons_of_mem _) (List.forall_mem_cons.2
      ⟨.inr ⟨held.1.trans (card_le_card_sdiff_add_card ..), fun j hj => ⟨(mem_sdiff.1 hj).2, (a j hj).trans (by simp), j, hj, rfl⟩⟩,
        fun _ => .inl⟩) (fun j hj _ => ⟨_, List.mem_cons_self, hj, rfl⟩) fun _ _ _ _ _ _ e => (k.use_ne (congrArg Place.u e)).elim)).trans_eq ?_
    congr 1; funext i
    simp only [Finset.sum_apply, ite_apply, Pi.zero_apply, sum_ite_mem, univ_inter]
  · erw [places_law]
    simp only [Common.avg_eq_mean, mean_map, Equiv.symm_apply_apply]
theorem lock_place {Y} (E T) (h : Kept L Y) (j l' B x) : (h.lock E T j l' 0 x).place = (h.lock E T j l' B x).place :=
  funext fun _ => by simp only [Family.place, Kept.lock]
theorem mem_one {Y} {t : Tries L Y} {H p z} : z ∈ (t.taking H [p]).taken ↔ (∃ j ∈ H, p j = z) ∨ z ∈ t.taken := by simp [mem_taking]
theorem mem_two {Y} {t : Tries L Y} {H p p' z} :
    z ∈ (t.taking H [p, p']).taken ↔ (∃ j ∈ H, p' j = z) ∨ (∃ j ∈ H, p j = z) ∨ z ∈ t.taken := by
  simp only [mem_taking, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc]; exact or_left_comm
variable (g) (o : Option Table)
theorem step_ora (z) : Step (L := L) g E κ o (.ora z) := fun _ _ _ _ _ _ _ _ _ _ _ sound c go => by
  rw [val_ora (c := plain E κ) (reads_plain g E κ), val_ora (reads_boxed E g κ _)]; exact go _ _ _ _ _ _ _ _ _ _ sound c
theorem step_more (pre nb) : Step (L := L) g E κ o (.more pre nb) := fun t _ _ _ _ _ _ _ _ _ _ sound c go => by
  rw [val_more (c := plain E κ) (reads_plain g E κ), val_more (reads_boxed E g κ _)]; split_ifs
  · refine (val_sample ..).trans_le (le_of_le_of_eq ?_ (val_sample ..).symm)
    exact avg_le_avg fun v _ => go _ (t.grown g pre nb v) _ _ _ _ _ _ _ _ (sound.grows rfl rfl rfl rfl fun _ => id) c
  · exact go _ _ _ _ _ _ _ _ _ _ sound c
theorem step_fall (m) : Step (L := L) g E κ o (.fall m) := fun t st fr T D W K T' l F F' sound c go => by
  by_cases a : t.deal.Falls m
  swap; · rw [no_fall _ a, no_fall _ a, val_pure, val_pure]; exact go _ _ _ _ _ _ _ _ _ _ sound c
  rw [val_fall _ _ a, val_fall _ _ a]
  refine (val_pure ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (val_veil ..)).symm)
  rw [toVeil, if_pos a, val_map]
  exact (go _ { t with deal := t.deal.fall m } _ _ _ _ _ _ _ _ (sound.fall a) (c.fall a)).trans_eq
    (Eq.symm ((val_left _ _ (Ask.corrupt m) ..).trans (avg_pure ..)))
theorem step_deal (y) : Step (L := L) g E κ (some (.above κ.table)) (.deal y) := fun t st fr T D W K T' l F F' sound c go => by
  rw [val_deal, val_deal]
  refine ((val_map ..).trans ((congrArg (val _ _ · _) (Deal.serve_via _ _ none ..)).trans (ground_cells ..))).trans_le
    (le_of_le_of_eq ?_ ((val_map ..).trans ((val_veil ..).trans ((val_table ..).trans (val_map ..)))).symm)
  refine avg_le_avg fun ⟨⟨v, r, st'⟩, D'⟩ h => ?_
  obtain rfl : r = _ := (lawWith_leaves (Deal.serve_onward _ _ _ y t.deal st) _ _ h).1
  exact go _ { t with deal := Deal.onward y t.deal } _ _ _ _ _ _ _ _ (sound.deal y) ((Deal.onward_fallen y t.deal).symm ▸ c)
theorem step_look (z) : Step (L := L) g E κ o (.look z) := fun t st fr T D W K T' l F F' sound c go => by
  have same (r) := go r _ st fr _ D _ _ _ _ sound c
  simp only [Code.serve]; split_ifs with a
  swap; · rw [val_pure, val_pure]; exact same _
  rw [val_map, val_map]
  refine (val_reading ..).trans_le ?_
  simp only [boxed]
  by_cases p : z ∈ t.taken
  · by_cases d : z.u = .unlock
    · obtain ⟨r, j, s, _, x⟩ := z
      cases d
      obtain ⟨e0, v, e, e'⟩ := c.keys r j s x p
      rw [e0, e, e']; exact le_of_le_of_eq (same _) (Eq.symm (val_pure _ _ v _))
    · obtain ⟨-, a2, a3⟩ | ⟨b, hb, a1, a2⟩ := c.noise z p d
      · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 a2
        rw [a3, e]; exact le_of_le_of_eq (same _) (Eq.symm (val_pure _ _ v _))
      · exact (((c.given b hb).2 _ a1).1 ((show b.y.c = z.c from congrArg Place.c a2).symm ▸ a)).elim
  · obtain ⟨a1, a2, a3, -⟩ := c.free z p
    rw [a2, a3, a1]
    refine le_of_le_of_eq ?_ ((val_right ..).trans (avg_drawn ..)).symm
    cases T' z
    exacts [avg_le_avg fun v _ => go _ _ _ _ _ _ _ _ _ _ sound (c.look p a v), same _]
variable (ex : (Graupel.setup E 1 128 ∅).Exact κ)
include ex
theorem step_moment (x) : Step (L := L) g E κ o (.moment x) := fun t st fr T D W K T' l F F' sound c go => by
  by_cases a : ∃ α, Ready E (.above κ.table) x t α
  swap; · rw [no_moment _ (not_exists.1 a), no_moment _ (not_exists.1 a), val_pure, val_pure]; exact go _ _ _ _ _ _ _ _ _ _ sound c
  obtain ⟨α, a⟩ := a
  obtain ⟨g1, g2⟩ := fits_nonce ex (sound.one a.2.2.2.2.2.1) a.2.2.2.2.2.2.1
  have held := And.intro a.2.2.2.2.2.1 a.2.2.2.2.2.2.2
  rw [val_moment (c := plain E κ) (reads_plain g E κ) _ _ a, val_moment (reads_boxed E g κ _) _ _ a]
  refine (val_bind ..).trans_le (le_of_le_of_eq (close_le c (sound.few _) held g1 (a.2.1 _ (by simp)) fun y _ _ c => ?_) (val_bind ..).symm)
  refine (val_bind ..).trans_le (le_of_le_of_eq (close_le c (sound.few _) held g2 (fun j hj p => ?_) fun y' _ _ c => ?_) (val_bind ..).symm)
  · exact p.elim (fun ⟨_, _, e⟩ => nomatch congrArg Place.u e) (a.2.1 _ (by simp) j hj)
  have e {m} (v : Vec m ℤ) : modq (fun i => v i % q) = modq v := funext fun _ => cast_mod _
  have e' : Common.image κ.table.A (fun i => y i % q, fun i => y' i % q) = Common.image κ.table.A (y, y') := by
    simp only [Common.image]; rw [e, e]
  rw [val_pure, val_pure]
  refine (go _ (t.after g E _ x α _ _) _ _ _ _ _ _ _ _ (sound.after a _ _) (c.congr fun _ => mem_two)).trans_eq ?_
  exact congrArg₂ (fun w v => F' (some w, t.after g E (.above κ.table) x α w v, _) _) e'.symm (e y).symm
theorem step_tell (τ j x) : Step (L := L) g E κ o (.tell τ j x) := fun t st fr T D W K T' l F F' sound c go => by
  by_cases a : ∃ h, Tells E (.above κ.table) t τ j x h
  swap; · rw [no_tell _ (not_exists.1 a), no_tell _ (not_exists.1 a), val_pure, val_pure]; exact go _ _ _ _ _ _ _ _ _ _ sound c
  obtain ⟨h, a⟩ := a
  rw [val_tell _ _ a, val_tell _ _ a]
  refine (val_map ..).trans_le (le_of_le_of_eq (close_le c (sound.few _) (sound.held τ h a.1) (fits_value ex (sound.kept τ h a.1).1 j x)
    (a.2.1 _ (by simp)) fun y _ _ c => ?_) (val_map ..).symm)
  exact (go _ (t.telling E _ τ j x h) _ _ _ _ _ _ _ _ (sound.grows rfl rfl rfl rfl fun _ m => mem_taking.2 (.inr m))
    (c.congr fun _ => mem_one)).trans_eq (congrArg (fun v => F' (some v, _) _) (cast_mod _).symm)
theorem step_seal (τ x keys) : Step (L := L) g E κ o (.seal τ x keys) := fun t st fr T D W K T' l F F' sound c go => by
  by_cases a : ∃ h, Seals (.above κ.table) t τ x keys h
  swap; · rw [no_seal _ (not_exists.1 a), no_seal _ (not_exists.1 a), val_pure, val_pure]; exact go _ _ _ _ _ _ _ _ _ _ sound c
  obtain ⟨h, a⟩ := a
  rw [val_seal _ _ a, val_seal _ _ a]
  refine (val_bind ..).trans_le (le_of_le_of_eq (close_le c (sound.few _) (sound.held τ h a.1) (fits_response ex (sound.kept τ h a.1).1 x)
    (a.2.2 _ (by simp)) fun y u T₁ c => ?_) (val_bind ..).symm)
  have new : ∀ j ∈ t.honest h.x, ¬ ((∃ i ∈ t.honest h.x, (h.response (.above κ.table) x).place i = h.string keys j) ∨
      h.string keys j ∈ t.taken) := fun j hj p => p.elim (fun ⟨_, _, e⟩ => nomatch congrArg Place.u e) (a.2.2 _ (by simp) j hj)
  refine (val_bind ..).trans_le (le_of_le_of_eq ?_ ((val_bind ..).trans ((val_sample ..).trans
    (congrArg (avg · _) (Lock.unif_each ..)))).symm)
  refine read_new g h.x.c .unlock (D, ()) 0 id h.x.who keys (· ∈ t.honest h.x) _ (maskOf g h.x.τ) T₁ _ _ injective_id
    (fun _ _ _ => (val_bind ..).trans (congrArg (val _ · _ _) (funext₂ fun _ _ =>
      val_yields (yields_mask ((reads_plain g E κ).yields _ _) _ _ _))))
    (fun j hj => (c.free _ (new j hj)).2.2.2 (mem_sdiff.1 hj).2) fun sd T₂ a1 a2 => ?_
  have e : Up.fine (fun i => y i % Falls.Sums.Kind.response.m) = Up.fine y := funext fun _ => cast_mod _
  rw [val_pure, val_pure, e]
  refine go _ (t.sealing _ τ x keys h) _ _ _ _ _ _ _ _ (sound.sealing a) ((c.grow new a2 (fun z m => if_neg fun d => m _ d.1 d.2.symm)
    (fun _ => id) (fun _ => .inl) (fun _ _ d => (d rfl).elim) fun i hi _ _ _ _ e => ?_).congr fun _ => mem_two)
  cases e; exact ⟨sd i, if_pos ⟨hi, rfl⟩, a1 i hi⟩
theorem step_lock (τ j l' x) : Step (L := L) g E κ o (.lock τ j l' x) := fun t st fr T D W K T' l F F' sound c go => by
  by_cases a : ∃ h keys, Locks E (.above κ.table) t τ j l' x h keys
  swap; · rw [no_lock _ (by simpa using a), no_lock _ (by simpa using a), val_pure, val_pure]; exact go _ _ _ _ _ _ _ _ _ _ sound c
  obtain ⟨h, keys, a⟩ := a
  obtain ⟨ok, -, -, held⟩ := sound.kept τ h a.1
  rw [val_lock (c := plain E κ) (reads_plain g E κ) _ _ a, val_lock (reads_boxed E g κ _) _ _ a]
  refine (val_bind ..).trans_le (le_of_le_of_eq (close_le c (sound.few _) (sound.held τ h a.1) (fits_lock ex ok j l' _ x)
    (lock_place E _ h j l' _ x ▸ a.2.2.1 _ List.mem_cons_self) fun y u T₁ c => ?_) (val_map ..).symm)
  refine (Sign.Yields.each (ev := (val _ _ · (T₁, D, ()))) (w := fun j => if j ∈ t.honest h.x then (K (h.string keys j)).getD 0 else 0)
    (fun j k => ?_) _).trans_le ((val_pure ..).trans_le ?_)
  · split_ifs with m
    swap; · rfl
    obtain ⟨-, v, e, e'⟩ := c.keys _ j _ _ (.inr (held keys a.2.1 j m))
    show val _ _ _ _ = _
    rw [val_bind]
    refine (val_reading _ (h.string keys j) ..).trans ?_
    rw [e', e]; rfl
  refine (go _ (t.locking E _ τ j l' x h) _ _ _ _ _ _ _ _ (sound.grows rfl rfl rfl rfl fun _ m => mem_taking.2 (.inr m))
    (c.congr fun _ => lock_place E _ h j l' _ x ▸ mem_one)).trans_eq (congrArg (fun v => F' (some v, _) _) (funext fun π => ?_))
  exact if_congr .rfl (congrArg₂ _ (cast_mod _).symm (congrArg _ (sum_congr rfl fun j m => congrArg (encodeString _ j · π) (if_pos m)))) rfl
theorem step_all : ∀ x : Call L, Step g E κ (some (.above κ.table)) x
  | .ora z => step_ora g _ z
  | .more .. => step_more g _ _ _
  | .moment x => step_moment g _ ex x
  | .tell .. => step_tell g _ ex _ _ _
  | .seal .. => step_seal g _ ex _ _ _
  | .lock .. => step_lock g _ ex _ _ _ _
  | .fall m => step_fall g _ m
  | .look z => step_look g _ z
  | .deal y => step_deal g y
end Graupel.Reshare.Moves.Sums
