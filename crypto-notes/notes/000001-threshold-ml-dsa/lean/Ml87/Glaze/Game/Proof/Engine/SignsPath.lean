import Ml87.Glaze.Game.Witness.Engine
import Ml87.Glaze.MoulinUnaided.Proof.Joined.PathGame
-- A copy of `Glaze.Game.Proof.Engine.SignsPath` at the constants of ML-DSA-87.
/-! # Paths in the real joined game on fixed oracles, and the relayed session of a pool -/
noncomputable section
namespace Glaze.Game.OnEngine.Witness
open Common hiding Vec
open Function Classical Sign Fresh
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Cell Results Setup Heard Var Task Outputs honest distM World Crs Move Face Upper Tossed After)
open MoulinUnaided.Engine (Rest honestPart)
open MoulinUnaided.Engine.Witness (relays relaysAt Plain truly Tosses)
open MoulinUnaided.Joined.Path (still law_still fixed_map')
variable {G : Setup} {α β : Type}

theorem mem_then {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {k : α → Prog Z V β} {b} (a) (h : a ∈ (fixed g p).support)
    (h' : b ∈ (fixed g (k a)).support) : b ∈ (fixed g (p >>= k)).support := Hop.fixed_bind g p k ▸ (PMF.mem_support_bind_iff ..).2 ⟨a, h, h'⟩
theorem mem_map {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {f : α → β} {a} (h : a ∈ (fixed g p).support) :
    f a ∈ (fixed g (f <$> p)).support := fixed_map' g f p ▸ (PMF.mem_support_map_iff ..).2 ⟨a, h, rfl⟩
section Game
variable (K : Rest G α) (ρ : Moulin.Engine.Rules G) (s : Crs G) (g : (z : K.Z) → K.V z)
/-- The real game as a host. -/
def host (y : Move K.face) (t : World G × K.St) : Prog K.Z K.V (y.Reply × World G × K.St) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (Moulin.Engine.answer ρ s (Moulin.Engine.real ρ s) y t.1)).serve (K.after ρ.lay).around t.2
theorem tosses : Tosses 0 (still (K.after ρ.lay) g) (·.2) fun w c => (w.1, c) := by
  refine ⟨fun _ _ => ⟨rfl, fun _ => rfl, rfl⟩, fun v e w c => ?_, fun n v w => ?_⟩
  · refine (Moulin.Engine.Bridge.lawM_ofLaw ..).trans (Eq.trans ?_ (congrArg _ (Moulin.Engine.Bridge.lawM_ofLaw ..).symm))
    exact (congrArg (fixed g) (K.handOver_coins v e w c)).trans (fixed_map' ..)
  · refine (congrArg _ (bind_pure ((still (K.after ρ.lay) g).answer (.inr (none, .toss n v)) w))).trans
      ((Moulin.Engine.Bridge.lawM_ofLaw ..).trans ?_)
    by_cases h : List.length w.2 < G.R
    exacts [(congrArg (fixed g) (if_pos h)).trans (Eq.trans rfl (if_pos h).symm), (congrArg (fixed g) (if_neg h)).trans (Eq.trans rfl (if_neg h).symm)]
/-- Moves of the later game pass through the engine. -/
theorem serve_base (p : Prog K.Q K.R β) (d : (y : K.Q) → K.R y) (w l) (z : K.σ) :
    (p.via fun y => (·.getD (d y)) <$> call (Move.base (F := K.face) (.inl y))).serve (host K ρ s) (w, z, l) =
      (fun r => (r.1, w, r.2, l)) <$> p.serve K.answer z := by
  rw [serve_via]
  refine (serve_abs (fun z => (w, z, l)) (fun x z => ?_) p z).symm
  rw [serve_map, serve_call, host, Functor.map_map]
  simp only [Moulin.Engine.answer, Sum.isLeft_inl, if_true]
  change _ = _ <$> (_ <$> K.answer x z >>= _)
  erw [bind_map_left, _root_.map_bind]
  rfl
theorem fixed_draws (q : Moulin.Engine.M β) : fixed g (Moulin.Engine.draws q : Prog K.Z K.V β) = distM 0 q := by
  induction q with
  | ret => rfl
  | coin n k ih => exact congrArg (PMF.bind _) (funext ih)
  | ask x k ih => cases x <;> first | exact ih _ | exact congrArg (PMF.bind _) (funext ih)
attribute [local irreducible] Moulin.Engine.crs in
/-- A path on fixed oracles gives a positive chance. -/
theorem chance_pos (A : K.I × Crs G → Prog (Move K.face) Move.Reply α) (hg : ∀ z, g z ∈ (K.ν z).support)
    (hs : s ∈ (distM 0 Moulin.Engine.crs).support) {y} (hy : y ∈ (fixed g K.init).support) {r}
    (hr : r ∈ (fixed g ((A (y.1, s)).serve (host K ρ s) (⟨[], [], [], []⟩, y.2, []))).support)
    (win : true ∈ (fixed g (K.last r.1 r.2.2.1)).support) : 0 < ((K.after ρ.lay).real ρ).chance A := by
  refine MoulinUnaided.Joined.Path.pos_of _ _ _ _ (.refl _) g hg ?_
  simp only [Game.play, Hop.play, After.real, After.under, (Hop.plays.1 _ _ _).1]
  refine mem_then ((y.1, s), (s, Moulin.Engine.real ρ s), (⟨[], [], [], []⟩ : World G), y.2, []) (mem_then s (fixed_draws K g _ ▸ hs)
    (mem_then (y.1, y.2, []) (mem_map hy) ((PMF.mem_support_pure_iff ..).2 rfl))) (mem_then (r.1, (s, Moulin.Engine.real ρ s), r.2) ?_ ?_)
  · erw [← serve_abs (fun t : World G × K.St => ((s, Moulin.Engine.real ρ s), t)) (h := host K ρ s) (fun _ _ => by rw [host, Functor.map_map]; rfl)]
    exact mem_map hr
  · exact (congrArg (· ∈ _) (by simp)).mp (mem_map win)
end Game

open MoulinUnaided.Engine.Witness Moulin.Engine in
/-- A relayed session on the fresh values `z` passes, and its outputs enter the later game. -/
theorem relayed_at (K : MoulinUnaided.Engine.Rest G α) {ρ : Moulin.Engine.Rules G} (g : (z : K.Z) → K.V z) {t : Task G} {n} (hG : G.Ok) (ht : t.Ok) (hn : G.n ≤ ρ.nb)
    (hd : Disjoint (t.old ∪ t.new) G.C) (hF : (ρ.lay t).Fits t) (hP : Plain t (ρ.lay t) n) (z)
    (hz : ∀ (D : Moulin.Engine.Scene G) x, D.t = t → D.L = ρ.lay t → fresh D x = z → ¬ Halts D 0 x) (hR : 0 < G.R) :
    ∃ s ∈ (distM 0 crs).support, ∃ (e : Outputs G) (l : Tossed G) (w : World G),
      (∃ (D : Moulin.Engine.Scene G) (x : _) (out : _) (σ : Moulin.Engine.Party G → Var → Fp), e.t = t ∧ D.t = t ∧ D.L = ρ.lay t ∧ fresh D x = z ∧
        (MoulinUnaided.Engine.Witness.ran D 0 x).1 = some out ∧ (∀ j ∈ t.old, e.shares j = out.held.map (D.share j (σ j))) ∧
        ∀ v, InRun D.L v → (∀ p c, v = .inr (p, c) → ¬ D.L.Shown t p c) → ∑ j ∈ t.old, σ j v = D.L.exact z v) ∧
      ∀ v y r y', K.takes t y → (r, y') ∈ (fixed g (K.enter v (honestPart e) y)).support → (some r, w, y', l) ∈
        (fixed g ((ofCoins (relays (F := K.face) t (ρ.lay t) (n + 7) v)).serve (host K ρ s) (⟨[], [], [], []⟩, y, []))).support := by
  obtain ⟨s, hs, τ', c, hD, hτ, hf, hg⟩ := reaches G t (ρ.lay t) n 0 z hG ht hF hP
  obtain ⟨out, ho⟩ := Option.ne_none_iff_exists'.1 (hz ⟨s, t, ρ.lay t, 0, 0, 0, 0⟩ (fun j => (τ' j).x) rfl rfl hf)
  obtain ⟨a, hk, -, sums, -, ha⟩ := calm_holds ownR sums_hold G _ ⟨τ', c, 0⟩ hD (fun j _ => rangedOf G j _ (hτ j)) out ho hg
  obtain ⟨e, l, w, he, -, -, -, go⟩ := Enter.At.entersAt G K.face 0 _ _ _ ρ s t n 0 (fun j => if j ∈ t.old ∪ t.new then some (a j) else none) a out
    ⟨[], [], [], []⟩ ∅ 0 hG ht ⟨nofun, nofun, nofun, le_rfl⟩ id (fun _ => hR) ((Nat.zero_add _).trans_le ((card_le_univ _).trans (by simpa using hn))) hd
    (tosses K ρ g) hF hP (by
      rw [lifts, PMF.mem_support_bind_iff]
      refine ⟨τ', by rw [lawD_eq]; exact (mem_support_family _).2 fun j => lawD_eq false (taped j) ▸ hτ j, ?_⟩
      rw [PMF.mem_support_bind_iff]
      exact ⟨c, PMF.mem_support_uniformOfFintype c, (congrArg (_ ∈ PMF.support ·) hk).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)⟩)
    (fun j hj => if_pos hj) fun j hj => (ha j hj).1
  refine ⟨s, (congrArg (s ∈ PMF.support ·) (lawM_string (G := G) 0)).mpr hs, e, l, w, ⟨⟨s, t, ρ.lay t, 0, 0, 0, 0⟩, fun j => (τ' j).x, out,
    fun j => (a j).σ, he.1, rfl, rfl, hf, ho, fun j hj => (he.2.2.1 j hj).1, fun v h1 h2 => hf ▸ sums v h1 h2⟩, fun v y r y' tk hr => ?_⟩
  have path := go v (y, []) r (y', []) hR (by
    refine (Bridge.lawM_ofLaw ..).symm ▸ ?_
    rw [show (K.after ρ.lay).enter v e (y, []) = _ from if_pos (he.1.symm ▸ tk)]
    exact mem_map hr)
  have same : relaysAt (F := K.face) 0 t (ρ.lay t) (n + 7) v = relays (F := K.face) t (ρ.lay t) (n + 7) v := by
    rw [relaysAt, show HAdd.hAdd (0 : ℕ) = fun c : ℕ => c from funext Nat.zero_add]; rfl
  erw [same, law_still, ofCoins_serve, serve_serve_pair, fixed_map', PMF.mem_support_map_iff] at path
  obtain ⟨r', hr', e'⟩ := path
  obtain rfl : r' = (some r, w, y', l) := Prod.ext (congrArg (·.1.1) e') (Prod.ext (congrArg (·.1.2) e') ((congrArg (·.2) e').trans (congrArg (y', ·) (List.append_nil l))))
  exact hr'
/-- Fresh values on which the program does not halt, and whose outputs sum to the values `x`. -/
theorem fresh_for {Γ : Setting} {C : Finset (Party Γ.ρ)} {R S B} (h : Γ.Δ.OnRows) (hC : #C < Γ.ρ.T) (hd : Disjoint S C) (hS : #S = (Γ.row #S).T')
    (ok : (Row.request (Γ.row #S) (B * Γ.ρ.K)).Accepted) {x} (hx : x ∈ (each (B * Γ.ρ.K) fun _ => (Γ.row #S).values).support) : let t := task (R := R) S B
    ∃ z, (∀ (D : Moulin.Engine.Scene (setup Γ C R)) y, D.t = t → D.L = layout t → MoulinUnaided.Engine.Witness.fresh D y = z →
      ¬ MoulinUnaided.Engine.Witness.Halts D 0 y) ∧ ∀ o : Outputs (setup Γ C R), (∃ (D : Moulin.Engine.Scene (setup Γ C R)) (y : _) (out : _)
      (σ : Moulin.Engine.Party (setup Γ C R) → Var → Fp), o.t = t ∧ D.t = t ∧ D.L = layout t ∧ MoulinUnaided.Engine.Witness.fresh D y = z ∧
      (MoulinUnaided.Engine.Witness.ran D 0 y).1 = some out ∧ (∀ j ∈ t.old, o.shares j = out.held.map (D.share j (σ j))) ∧
      ∀ v, MoulinUnaided.Engine.Witness.InRun D.L v → (∀ p c, v = .inr (p, c) → ¬ D.L.Shown t p c) → ∑ j ∈ t.old, σ j v = D.L.exact z v) →
      ∀ k, ∑ i ∈ S, coinAt ((honestPart o).shares i) k.val = x k := by
  intro t
  let q := Row.request (Γ.row #S) (B * Γ.ρ.K)
  have e : layout t = q.layout True _ := layout_task hS ok
  rw [← drawn, Ladder.each_map _ _ fun _ => coinOf (Γ.row #S), Ladder.each_unif, PMF.mem_support_map_iff] at hx
  obtain ⟨f, -, rfl⟩ := hx
  obtain ⟨z, hz⟩ := exists_fresh (r := q) ok f
  obtain ⟨-, inside, prod⟩ := placing q (setup Γ C R) ok
  obtain ⟨-, -, -, sq, -⟩ := masking q.n ok.2.1
  let cells (p c) : Fp := if (q.layout True (setup Γ C R)).Shown t p c then (q.layout True (setup Γ C R)).exact z (.inr (p, c)) else 0
  have one (k) (hk : k < q.A) (a) (ha : a ∈ signs q.n) : q.rt cells k a = root 1 := congrArg root <|
    (if_pos ⟨trivial, k, hk, a, ha, rfl⟩).trans (((prod k hk _ _ (sq a ha)).2 z).trans (((hz ⟨k, hk⟩).1 a ha).trans (root_sq root_one)))
  have good : ∀ k < q.A, ∀ a ∈ signs q.n, root (uncurry cells (q.square k a)) ≠ 0 := fun k hk a ha => (one k hk a ha).trans_ne root_one
  have run (D : Moulin.Engine.Scene (setup Γ C R)) (x) (hD : D.L = q.layout True _) (ht : D.t = t) (hx : MoulinUnaided.Engine.Witness.fresh D x = z) :
      ∃ g y, ∃ h₀ : Heard (setup Γ C R), (MoulinUnaided.Engine.Witness.ran D 0 x).1 = (truly ((q.layout True (setup Γ C R)).exact z) g y (q.rounds cells
        ((List.range (max (q.n - 1) 6)).map fun s => opens q.n s ×ˢ List.range q.A) 0) h₀).1 := by
    unfold MoulinUnaided.Engine.Witness.ran Moulin.Engine.program
    simp only [hx, hD, ht]
    rw [show ∀ cells g, (q.layout True (setup Γ C R)).run cells g = q.program cells from fun _ _ => if_pos trivial, Request.program,
      if_pos good]
    exact ⟨_, _, _, rfl⟩
  refine ⟨z, fun D x ht hD hx c => ?_, fun o ⟨D, x, out, σ, he, ht, hD, hx, ho, sh, sums⟩ k => ?_⟩
  · obtain ⟨g, y, h₀, e'⟩ := run D x (hD.trans e) ht hx
    exact rounds_live _ _ _ _ _ _ _ _ (e'.symm.trans c)
  obtain ⟨g, y', h₀, e'⟩ := run D x (hD.trans e) ht hx
  obtain ⟨seen, last, ran, true⟩ := rounds_truly cells _ _ _ _ _ _ _ (e'.symm.trans ho)
  obtain ⟨roots, t', rfl, opened⟩ := running masking reading q _ cells h₀ last seen out ok.2.1 (by
    rw [Request.program, if_pos good]; exact ran)
  have tr : q.True (setup Γ C R) cells t' z := ⟨fun k hk a ha => (one k hk a ha).symm ▸ (hz ⟨k, hk⟩).1 a ha, (opened _).1 true⟩
  obtain ⟨i₀, hi⟩ := leads (R := R) h hC hS B
  have old : D.t.old = S := by rw [ht]; rfl
  have some : D.t.old.Nonempty := ⟨i₀, old ▸ (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? hi))).1⟩
  have each (i) (hi : i ∈ S) : coinAt ((honestPart o).shares i) k = coinOn ((List.range (23 * q.A)).map fun i =>
      (q.wires cells t' (i / 23)).output q.n q.far (i % 23)) k (D.share i (σ i)) :=
    congrArg (coinAt · k) ((if_pos (he ▸ mem_sdiff.2 ⟨hi, disjoint_left.1 hd hi⟩)).trans (sh i hi))
  rw [sum_congr rfl each, ← map_sum]
  refine .trans (congrArg (coinAt · k) (List.map_congr_left fun F hF => ?_)) ((outputs_true placing valued _ ok roots tr k.2).trans
    (congrArg _ (.trans ?_ (hz k).2)))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hF
    have hk : i / 23 < q.A := by have := List.mem_range.1 hi; omega
    rw [Finset.sum_apply, ← old, sum_share D some, old]
    have at' (v) (h1 : MoulinUnaided.Engine.Witness.InRun (q.layout True (setup Γ C R)) v)
        (h2 : ∀ p c, v = .inr (p, c) → ¬ (q.layout True (setup Γ C R)).Shown t p c) :
        ev (∑ j ∈ S, σ j) (Moulin.Engine.one v) = ev ((q.layout True (setup Γ C R)).exact z) (Moulin.Engine.one v) := by
      rw [ev_one, ev_one, Finset.sum_apply, ← e, ← show D.L = layout t from hD]
      exact sums v ((hD.trans e).symm ▸ h1) ((hD.trans e).symm ▸ h2)
    refine output_mem (far := q.far) ok.2.1 (q.wires cells t' (i / 23)) (LinearMap.eqLocus (ev (∑ j ∈ S, σ j)) (ev ((q.layout True (setup Γ C R)).exact z)))
      ((ev_const _).trans (ev_const _).symm) (fun y hy => at' (.inl (q.spot _ y)) ((inside _ hk y hy).trans_eq (if_pos trivial).symm)
        fun _ _ c => (Sum.inl_ne_inr c).elim) (fun y y' hp ne => at' (.inr (q.product _ y y')) ?_ ?_) (Nat.mod_lt i (by norm_num : 23 > 0))
    · exact (prod _ hk y y' hp).1.trans_eq (by simp [Request.layout])
    · rintro p c e' ⟨-, k', hk', a, ha, e''⟩
      exact apart ok hk hp ne hk' ha (e''.symm.trans (Sum.inr.inj e').symm)
  · refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) rfl
    · exact congrArg (fun c => decide (z (q.spot k (source (bit i))) = c)) (one k k.2 _ (mem_signs.2 (.inl ⟨i, rfl⟩)))
    · exact congrArg (fun c => decide (z (q.spot k (source (index i))) = c)) (one k k.2 _ (mem_signs.2 (.inr ⟨i, rfl⟩)))
/-- **The session of a pool**, relayed among honest members, enters shares of any values that the ideal coins can draw. -/
theorem pool_at {Γ : Setting} {C : Finset (Party Γ.ρ)} {R r S B} (K : Rest (setup Γ C R) α) (g : (z : K.Z) → K.V z) (h : Γ.ρ ∈ rows)
    (sized : Γ.Δ.OnRows) (h0 : 0 < R) (hr : Γ.ρ.N ≤ r) (hC : #C < Γ.ρ.T) (hd : Disjoint S C) (hS : #S = (Γ.row #S).T')
    (ok : (Row.request (Γ.row #S) (B * Γ.ρ.K)).Accepted) {x} (hx : x ∈ (each (B * Γ.ρ.K) fun _ => (Γ.row #S).values).support) : let t := task S B
    ∃ s ∈ (distM 0 Moulin.Engine.crs).support, ∃ (o : Outputs (setup Γ C R)) (l : Tossed _) (w : World _), o.t = t ∧
      (∀ k, ∑ i ∈ S, coinAt ((honestPart o).shares i) k.val = x k) ∧
      ∀ v y a y', K.takes t y → (a, y') ∈ (fixed g (K.enter v (honestPart o) y)).support → (some a, w, y', l) ∈ (fixed g ((ofCoins
        (relays (F := K.face) t (layout t) (max ((Γ.row #S).chain - 1) 6 + 7) v)).serve (host K (rules r) s) (⟨[], [], [], []⟩, y, []))).support := by
  intro t
  obtain ⟨z, live, sums⟩ := fresh_for (R := R) sized hC hd hS ok hx
  obtain ⟨s, hs, o, l, w, facts, go⟩ := relayed_at K (ρ := rules r) g (setup_ok h hC) (task_ok sized hS B) hr
    (by simpa [t, task, Task.old, Task.new, Task.to] using hd) (Main.layoutFits _ _ _ _ (task_ok sized hS B))
    (by rw [show (rules r).lay (task S B) = _ from layout_task hS ok]; exact plain ok rfl) z live h0
  exact ⟨s, hs, o, l, w, let ⟨_, _, _, _, he, _⟩ := facts; he, sums o facts, go⟩

end Glaze.Game.OnEngine.Witness
