import Graupel.Moves.Proof.MirrorLiftEarly
/-! # Across resharing: from fixed tables to the games -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Memory Both Table')
open Graupel.Reshare.AfterKeygen (machines title dealing)
open Graupel.Adaptive.After (rest blank)
open Graupel.Proof.Up (Fix beside)
open Graupel.Tamper (above)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (S : Source) (F : Prims E L kem.CT) (rel : Bool) (D : Data L kem)
attribute [local irreducible] Short

theorem sim_pure {Q Q' τ τ' α β : Type} {R : Q → Type} {R' : Q' → Type} {H : (x : Q) → τ → PMF (R x × τ)} {H' : (x : Q') → τ' → PMF (R' x × τ')}
    {w : τ × τ'} {p : Prog Q R α} {p' : Prog Q' R' β} {post a t b t'} (e : lawWith H p w.1 = .pure (a, t))
    (e' : lawWith H' p' w.2 = .pure (b, t')) (h : post a b (t, t')) : (simJudge H H').J w p p' post := fun _ _ l => by
  rw [e, e', avg_pure, avg_pure]; exact l _ _ h
abbrev world (κ : Up.Keys engine) (pick : Option Digest := none) : World E L kem := ⟨F, rel, D, κ, pick⟩
/-- The states of both sides before the change, where b says whether the choice was made. -/
def Before (b : Bool) (s : Waiting F) (h : Holding F) (u : Shelf L kem × (floor S F rel D).σ) : Prop :=
  ∃ κ C f t t₀ t' ek l roll, let c := machines F ek t₀ 0 0
    u.2 = early S (world F rel D κ) b (fresh C f) ∧ s = ⟨above κ, fun j => f (0, j), ⟨(t, ek), l⟩, roll⟩ ∧
    h = ⟨⟨(t', ek), l⟩, roll, c, c, fun _ => [], .start, ⟨fun _ _ => none, [], []⟩, u.1.1⟩ ∧
    fill 0 t₀ = fill 0 (.above κ.table) ∧ fill 0 t' = fill 0 (.above κ.table) ∧ (b → t' = .above κ.table) ∧
    (world F rel D κ).Under s.log C ∧ Unused (world F rel D κ) s.log u.1.1 u.1.2
theorem bare_eq {t t₀ : Table} (e : fill 0 t₀ = fill 0 t) (ek x) (i : Seat L) {y} (h : i.1 = 0 → y = x i.2) (g : Ring kem) :
    bare ((machines F ek t 0 x i, g), []) = bare ((withShare (machines F ek t₀ 0 0 i) y, g), []) := by
  by_cases c : i.1 = 0
  · simp only [bare, machines, cores, withShare, if_pos c, Option.map_some, e, h c]
  · simp only [bare, machines, cores, withShare, if_neg c, Option.map_none, e]
theorem law_choice (κ s c) : lawWith (beside D.side (floor S F rel D).host) (call (Sum.inl (Sum.inr c))) (early S (world F rel D κ) false s) =
    (S.draw c (above κ)).map fun y => (some y.1, early S (world F rel D (After.put κ y)) true s) :=
  (lawWith_call ..).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..)))
/-- The states of both sides at a change that passes. -/
def Changed (g : Players F) (h : Holding F) (u : Shelf L kem × (floor S F rel D).σ) : Prop := ∃ κ pick m b,
  u.2 = late S (world F rel D κ pick) true (m, b) ∧ (world F rel D κ pick).Begun ⟨g, u.1.1, u.1.2⟩ ⟨h, m, b⟩
attribute [local irreducible] Tamper.Change.passes in
/-- One move before the change. -/
theorem early_step (x) {b s h u u'} (r : Before S F rel D b s h (u, u')) (φ φ') (dead : ∀ r s u, Gone F s → φ (r, s, u) = 0)
    (pre : ∀ r b s h u u', Before S F rel D b s h (u, u') → φ (r, .inl (b, s), u) ≤ φ' (r, .inl (b, h), u'))
    (post : ∀ r g h u u', Changed S F rel D g h (u, u') → φ (r, .inr (true, g), u) ≤ φ' (r, .inr (true, h), u')) :
    avg ((lower S F rel D).host x (.inl (b, s), u)) φ ≤ avg ((upper S F rel D).host x (.inl (b, h), u')) φ' := by
  refine staged_step (shelves F D) D.oracles (floor S F rel D) D.side (Before S F rel D) (fun t => Unfit F t.log) (Changed S F rel D)
    ?_ ?_ ?_ x r φ φ' (fun _ _ _ _ h => dead _ _ _ (.inl h)) (fun _ _ _ => dead _ _ _ (.inr ⟨_, rfl⟩)) pre post
  · rintro b x _ _ ⟨⟨v, led⟩, _⟩ ⟨κ, C, f, t, t₀, t', ek, l, roll, rfl, rfl, rfl, e₀, e', eb, under, unused⟩
    let G := world F rel D κ
    have right {α : Type} {p : Lower E L kem α} {a s} (e : lawWith (fun y s => .pure (soon G y s)) p (fresh C f) = .pure (a, s)) :
        lawWith (beside D.side (floor S F rel D).host) (p.via After.widen) (early S G b (fresh C f)) = .pure (a, early S G b s) :=
      (law_early S G b p (fresh C f)).trans ((congrArg _ e).trans (PMF.pure_map ..))
    rcases x with (z | ⟨k, x⟩) | ⟨i, run, x⟩ | i | ⟨c, x⟩
    · exact sim_pure ((lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..)))
        (right ((lawWith_map ..).trans ((congrArg _ ((lawWith_map ..).trans ((congrArg _ (soon_relay G z _)).trans (PMF.pure_map ..)))).trans
          (PMF.pure_map ..)))) (.inr ⟨rfl, κ, C, f, t, t₀, t', ek, l, roll, rfl, rfl, rfl, e₀, e', eb, under, unused⟩)
    · have n := unused.shown k x
      have ask : shelf F D.spot (.ask k x) (v, led) =
          (D.side (.inl (.inl (.inl k, x))), v.note (.asked k x), .event (.asked k x) :: led) := by
        simp only [shelf, stores, Vault.ask, show v.shown k x = none from n, Option.elim_none, eval_map, ledger, Vault.note,
          List.length_cons, Nat.add_sub_cancel_left]
        rfl
      refine sim_pure ((lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans (congrArg PMF.pure ask))).trans (PMF.pure_map ..)))
        (right (a := (_, _)) (s := fresh C f) ?_)
        (.inr ⟨rfl, κ, C, f, t, t₀, t', ek, l, roll, rfl, rfl, rfl, e₀, e', eb, under, unused.ask k x⟩)
      · simp only [before, fronting, querying, Vault.ask, show v.shown k x = none from n, Option.elim_none]
        exact PMF.pure_bind ..
    · exact sim_pure rfl (right rfl) (.inr ⟨rfl, κ, C, f, t, t₀, t', ek, l, roll, rfl, rfl, rfl, e₀, e', eb, under, unused⟩)
    · simp only [waiting, before, fronting]
      by_cases c : Log.Corrupt (S := scheme F) ⟨(t, ek), l⟩ i
      · erw [if_neg (not_not.2 c), if_neg (not_not.2 c)]
        exact sim_pure rfl (right rfl) (.inr ⟨rfl, κ, C, f, t, t₀, t', ek, l, roll, rfl, rfl, rfl, e₀, e', eb, under, unused⟩)
      erw [if_pos c, if_pos c]
      have o : v.origin i = none := congrFun unused.names.2.2.1 i
      have fall (y) : shelf F D.spot (.fall i y) (v, led) = (v.start i, { v with fallen := insert i v.fallen }, .fell i :: led) := by
        simp only [shelf, stores, o, Option.elim_none, eval_pure, ledger, Nat.sub_self]; rfl
      have left := (lawWith_map (h := beside D.oracles (shelves F D).host) (fun (ring : Ring kem) =>
        (some (bare ((machines F ek (above κ).table 0 (fun j => f (0, j)) i, ring), [])),
          (⟨above κ, fun j => f (0, j), Log.add ⟨(t, ek), l⟩ (.corrupt i), roll⟩ : Waiting F))) (door (.fall i 0)) (v, led)).trans
        ((congrArg _ ((lawWith_call ..).trans (congrArg PMF.pure (fall 0)))).trans (PMF.pure_map ..))
      obtain ⟨few, many⟩ := under_fall under c
      by_cases d : #{j | Log.Corrupt (S := scheme F) ⟨(t, ek), l⟩ (i.1, j)} + 1 < L.t i.1
      · erw [if_pos d]
        refine sim_pure left (right (a := (_, _)) (s := fresh _ f) ((lawWith_seq ..).trans ((congrArg (PMF.bind · _) (soon_falling G (few d).1 f _ v)).trans
          ((PMF.pure_bind ..).trans ?_)))) (.inr ⟨congrArg some (bare_eq F e₀ ek _ i (y := f i) (fun e => by rw [← e]) _),
            κ, _, f, t, t₀, t', ek, .corrupt i :: l, roll, rfl, rfl, rfl, e₀, e', eb, (few d).2, unused.fall i⟩)
        simp only [stores, o, Option.elim_none]; rfl
      · erw [if_neg d]
        by_cases z : i.1 = 0
        · exact fun H H' le => ((congrArg (avg · H) left).trans (avg_pure ..)).trans_le ((avg_const _ _).symm.trans_le
            (avg_le_avg fun _ _ => le _ _ (.inl (by have := (many d).1; rw [z] at this; exact this))))
        refine sim_pure left (right (a := (_, _)) (s := fresh C f) ?_) (.inr ⟨congrArg some (bare_eq F e₀ ek _ i (y := 0) (fun e => (z e).elim) _),
          κ, C, f, t, t₀, t', ek, .corrupt i :: l, roll, rfl, rfl, rfl, e₀, e', eb, (many d).2, unused.fall i⟩)
        simp only [pure_bind, stores, o, Option.elim_none]; rfl
    · exact sim_pure rfl (right rfl) (.inr ⟨rfl, κ, C, f, t, t₀, t', ek, l, _, rfl, rfl, rfl, e₀, e', eb, under, unused⟩)
  · rintro c _ _ ⟨⟨v, led⟩, _⟩ ⟨κ, C, f, t, t₀, t', ek, l, roll, rfl, rfl, rfl, e₀, e', -, under, unused⟩
    refine sim_of (S.draw c (above κ)) (fun y => ((y.1, ⟨above (After.put κ y), fun j => f (0, j), ⟨(t, ek), l⟩, roll⟩), v, led))
      (fun y => ((y.1, ⟨⟨(fill y.1 t', ek), l⟩, roll, machines F ek t₀ 0 0, machines F ek t₀ 0 0, fun _ => [], .start,
        ⟨fun _ _ => none, [], []⟩, v⟩), early S (world F rel D (After.put κ y)) true (fresh C f))) ?_ ?_ fun y => ?_
    · rfl
    · exact (lawWith_map ..).trans ((congrArg _ (law_choice S F rel D κ _ c)).trans (PMF.map_comp ..))
    · have e : fill y.1 t' = .above (After.put κ y).table := (congrArg (fill y.1) e' : fill y.1 (fill 0 t') = _)
      exact ⟨rfl, After.put κ y, C, f, t, t₀, _, ek, l, roll, rfl, rfl, rfl, e₀, congrArg (fill 0) e, fun _ => e, under, { unused with }⟩
  · rintro d _ _ ⟨⟨v, led⟩, _⟩ ⟨κ, C, f, t, t₀, t', ek, l, roll, rfl, rfl, rfl, -, -, eb, under, unused⟩
    obtain rfl := eb rfl
    let G := world F rel D (d.low κ) d.handle
    let g s := picked (· ∈ v.fallen) d.keys s (v.start s); let v' : Vault L kem := { v with ring := g, start := g }
    let name := F.hash (title d.handle G.T)
    let s := fresh (E := E) C f
    let s' : Memory E L × Base L := (s.1.dealt name, { s.2 with r := s.2.r.dealt, s := s.2.s.changed d.shares })
    have pick : shelf F D.spot (.pick d.keys) (v, led) = ((), v', led) := by simp only [shelf, stores, eval_pure, ledger, Nat.sub_self]; rfl
    refine sim_pure ((lawWith_map ..).trans ((congrArg _ ((lawWith_call ..).trans (congrArg PMF.pure pick))).trans (PMF.pure_map ..)))
      (t' := late S G (d.passes κ) s') ((congrArg (PMF.bind · _) (PMF.pure_map ..)).trans (PMF.pure_bind ..)) fun pass => ⟨rfl, d.low κ, d.handle, s'.1, s'.2, ?_, ?_⟩
    · rw [show d.passes κ = true by unfold Tamper.Change.passes; exact pass]
    have u := unused.pick d.keys
    have x : (fun j => f (0, j)) + d.shares = fun j => s'.2.s.share (0, j) := funext fun _ => by simp [s', s, fresh, Deal.Stock.changed]
    exact ⟨⟨⟨_, rfl⟩, rfl, rfl, u.log, u.fallen, u.ring, u.pairs, u.names, u.asked, u.ledger, u.events⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl⟩, ⟨rfl, congrArg (machines F ek G.T name) x, rfl, rfl⟩, rfl, C, under, rfl, rfl⟩
theorem stages (sim : Simulated) (size : Sized L) (p b s h u u') (r : Before S F rel D b s h (u, u')) :
    val (lower S F rel D).host (lower S F rel D).fin p (.inl (b, s), u) ≤ val (upper S F rel D).host (upper S F rel D).fin p (.inl (b, h), u') := by
  refine After.val_le_rest (H := (lower S F rel D).host) (H' := (upper S F rel D).host)
    (fun s t => ∃ b g h, s.1 = .inl (b, g) ∧ t.1 = .inl (b, h) ∧ Before S F rel D b g h (s.2, t.2)) ?_ ?_ p _ _ ⟨b, s, h, rfl, rfl, r⟩
  · rintro a ⟨_, u⟩ ⟨_, u'⟩ ⟨b, g, h, rfl, rfl, -⟩
    exact ((val_ret ..).trans (by simp [shelves, indB])).trans_le zero_le
  rintro x ⟨_, u⟩ ⟨_, u'⟩ k ⟨b, g, h, rfl, rfl, r⟩ ih
  refine early_step S F rel D x r _ _ (fun _ s u => Up.val_lost (Gone F ·.1) (gone_stays S F rel D) (gone_lost S F rel D) _ (s, u))
    (fun _ b g h u u' r => ih _ _ _ ⟨b, g, h, rfl, rfl, r⟩) ?_
  rintro y g h ⟨v, l⟩ _ ⟨κ, pick, m, b, rfl, begun⟩
  let G := world F rel D κ pick
  exact (After.under_after (shelves F D) D.oracles (k y) true g (v, l)).trans_le (le_of_le_of_eq ((left_le G _ ⟨g, v, l⟩).trans
    ((sim E L kem G _ _ _ size begun).trans (right_le S G _ ⟨h, m, b⟩))) (After.under_after (floor S F rel D) D.side (k y) true h _).symm)

/-! ## The first steps -/
theorem law_route {Z Q τ α : Type} {V : Z → Type} {R : Q → Type} {H : (x : Q) → τ → PMF (R x × τ)} {r : (z : Z) → Prog Q R (V z)}
    (g : (z : Z) → V z) (h : ∀ z t, lawWith H (r z) t = .pure (g z, t)) (p : Prog Z V α) (t) :
    lawWith H (p.via r) t = (fixed g p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw d k ih => exact (congrArg d.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact (lawWith_seq ..).trans ((congrArg (PMF.bind · _) (h z t)).trans ((PMF.pure_bind ..).trans (ih _)))
theorem val_route {Z Q τ α : Type} {V : Z → Type} {R : Q → Type} {H : (x : Q) → τ → PMF (R x × τ)} {r : (z : Z) → Prog Q R (V z)}
    (g : (z : Z) → V z) {p : Prog Z V α} {t fin} (h : ∀ z t, lawWith H (r z) t = .pure (g z, t)) :
    val H fin (p.via r) t = avg (fixed g p) fun a => fin a t := (congrArg (avg · _) (law_route g h p t)).trans (avg_map ..)
theorem keyGen_below : (fixed D.oracle keyGen).map Falls.Mirror.below = fixed D.top (Two.Up.start engine) := by
  simp only [keyGen, Two.Up.start, fixed_bind, fixed_pure, Two.Sign.holder, sample, call, fixed, PMF.map_bind, PMF.pure_map,
    PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_pure]
  rfl
theorem start_fits : ∀ k ∈ (fixed D.top (Two.Up.start engine)).support, k.table.A = D.oracles (.inl (.expandA k.table.rho)) ∧
    k.table.a = D.oracles (.inl (.halvesSk k.table.seed)) ∧ k.table.a' = D.oracles (.inl (.halvesOk k.table.seed)) := by
  intro k hk
  simp only [Two.Up.start, fixed_bind, fixed_pure, sample, call, fixed, PMF.pure_bind, PMF.bind_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hk
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hk
  exact ⟨rfl, rfl, rfl⟩
attribute [local irreducible] each in
theorem rings_unused (G : World E L kem) (pub) : ∀ k ∈ (fixed (fun e : Empty => e.elim) (rings L kem)).support,
    Unused G ⟨pub, []⟩ (.first k.1 k.2) [] := fun k m => by
  have : (∀ i r n, (k.2 i).sent r n = none) ∧ ∀ a b, (k.2 (0, a)).held b = (k.2 (0, b)).held a := by
    refine Falls.Mirror.leaves_fixed (P := fun k => (∀ i r n, (k.2 i).sent r n = none) ∧ ∀ a b, (k.2 (0, a)).held b = (k.2 (0, b)).held a)
      _ ?_ k m
    unfold rings
    exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
      ⟨fun _ _ _ => rfl, fun a b => by simp only [if_true, min_comm b a, max_comm b a]⟩
  exact ⟨nofun, fun _ => by simp [Vault.first, Log.Corrupt], ⟨rfl, this.1⟩, this.2, ⟨rfl, rfl, rfl, rfl⟩, nofun, nofun, nofun, nofun⟩
theorem first_step (size : Sized L) (φ φ')
    (pre : ∀ i s h u u', Before S F rel D false s h (u, u') → φ (i, .inl (false, s), u) ≤ φ' (i, .inl (false, h), u')) :
    avg (lower S F rel D).first φ ≤ avg (upper S F rel D).first φ' := by
  let f (κ : Up.Keys engine) (a : Fin (L.t 0 - 1) → RQ) := (Deal.Stock.start (ringElement κ.x') a).share
  let low (κ a) := early S (world F rel D κ) false (fresh (fun _ => ∅) (f κ a))
  let keys := fixed (fun e : Empty => e.elim) (rings L kem)
  let hold (t : Table) (k : (Seat L → kem.EK) × (Seat L → Ring kem)) : Holding F := let c := machines F k.1 t 0 0
    ⟨⟨(t, k.1), []⟩, (k.1, ∅), c, c, fun _ => [], .start, ⟨fun _ _ => none, [], []⟩, .first k.1 k.2⟩
  have left : avg (lower S F rel D).first φ = avg (fixed D.oracle keyGen) fun κ => avg (unif (Fin (L.t 0 - 1) → RQ)) fun a => avg keys fun k =>
      φ ((fill 0 κ.table, k.1), .inl (false, ⟨κ, fun j => f (Falls.Mirror.below κ) a (0, j), ⟨(κ.table, k.1), []⟩, k.1, ∅⟩),
        .first k.1 k.2, []) := by
    refine (Up.first_under ..).trans ((avg_map ..).trans (Eq.trans (congrArg _ (funext fun k => ?_)) ((Hops.Tool.Hyb.avg_comm ..).trans
      (congrArg _ (funext fun _ => Hops.Tool.Hyb.avg_comm ..)))))
    dsimp only [comp, checked, players, After.staged]
    refine (Hops.Tool.Hyb.val_map ..).trans ((Hops.Tool.Hyb.val_map ..).trans ((val_route D.oracle ?_).trans ?_))
    · exact fun _ _ => lawWith_call ..
    rw [dealing, fixed_bind, Falls.Mirror.avg_seq]
    exact congrArg _ (funext fun κ => (Falls.Mirror.avg_seq ..).trans (congrArg _ (funext fun a => avg_pure ..)))
  have right : avg (upper S F rel D).first φ' = avg (fixed D.top (Two.Up.start engine)) fun κ => avg (unif (Fin (L.t 0 - 1) → RQ)) fun a =>
      val (beside D.side (floor S F rel D).host) (fun r t => φ' (r.1, r.2, t))
        ((front F S).first (blank κ.table.toPublic)) (low κ a) := by
    refine (Up.first_under ..).trans ((Up.first_under ..).trans ((avg_pure ..).trans ((Hops.Tool.Hyb.val_map ..).trans
      ((Hops.Tool.Hyb.val_bind ..).trans ((val_route D.top ?_).trans ?_)))))
    · exact fun _ _ => lawWith_call ..
    exact congrArg _ (funext fun κ => (val_draw ..).trans (congrArg _ (funext fun a => val_ret ..)))
  rw [left, right, ← keyGen_below, avg_map]
  refine avg_le_avg fun κ m => avg_le_avg fun a _ => ?_
  obtain ⟨f1, f2, f3⟩ := start_fits D _ (keyGen_below D ▸ (PMF.mem_support_map_iff ..).2 ⟨κ, m, rfl⟩)
  let G := world F rel D (Falls.Mirror.below κ)
  have first : lawWith (beside D.side (floor S F rel D).host) ((front F S).first (blank G.κ.table.toPublic)) (low G.κ a) =
      keys.map fun k => (((fill 0 κ.table, k.1), .inl (false, hold (fill 0 κ.table) k)), low G.κ a) := by
    refine (lawWith_map ..).trans ((congrArg _ ((law_early S G false _ _).trans (congrArg _ (?_ : _ = keys.map fun k =>
      (((fill 0 κ.table, k.1), hold (fill 0 κ.table) k), fresh (fun _ => ∅) (f G.κ a)))))).trans
      ((congrArg _ (PMF.map_comp ..)).trans (PMF.map_comp ..)))
    refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) (law_route (fun e : Empty => e.elim) (fun e => e.elim) _ _)).trans
      ((PMF.bind_map ..).trans (congrArg _ (funext fun k => ?_))))
    have o (z v s) (h : v = D.oracles z) := (soon_relay G z s).trans (congrArg (fun v => PMF.pure (v, _)) h.symm)
    simp only [comp, lawWith_seq]
    erw [o (.inl (.expandA _)) _ _ f1, PMF.pure_bind, o (.inl (.halvesSk _)) _ _ f2, PMF.pure_bind, o (.inl (.halvesOk _)) _ _ f3,
      PMF.pure_bind]
    rfl
  refine le_of_le_of_eq (avg_le_avg fun k m => ?_) ((congrArg (avg · _) first).trans (avg_map ..)).symm
  exact pre _ _ _ _ _ ⟨G.κ, fun _ => ∅, f G.κ a, κ.table, _, _, k.1, [], _, rfl, rfl, rfl, rfl, rfl, nofun,
    fun c => ⟨(size c).1, nofun, fun _ => nofun⟩, rings_unused G _ k m⟩

/-! ## One family of tables -/
/-- The tables of the right game. -/
abbrev Joint (L : Line) (kem : Kem) := Side L kem.CT ⊕ Table' L ⊕ Latch
abbrev Joint.Ans : Joint L kem → Type := Two Side.Ans (Two Table'.Ans Latch.Ans)
def data (g : (z : Joint L kem) → z.Ans) : Data L kem :=
  ⟨fun | .inl z => g (.inr (.inr z)) | .inr z => g (.inr (.inl z)), fun z => g (.inl z)⟩
/-- The place of each table of the left game, and the value that is read there. -/
def place : Oracles ⊕ Spot L kem.CT → Joint L kem
  | .inl (.inl (.H x)) => .inr (.inl (.top (.inl (.inl (.inl (.h x))))))
  | .inl (.inl (.expandA ρ)) => .inr (.inl (.top (.inr (.a ρ))))
  | .inl (.inl (.halvesSk seed)) => .inr (.inl (.top (.inr (.main seed))))
  | .inl (.inl (.halvesOk seed)) => .inr (.inl (.top (.inr (.sub seed))))
  | .inl (.inl (.coinCommit tid i o)) => .inr (.inl (.seal (.coin tid i, o)))
  | .inl (.inl (.coin tid l pieces)) => .inr (.inl (.coin (tid, l, pieces)))
  | .inl (.inl (.blockId coin b)) => .inr (.inl (.top (.inl (.inr (.name coin b)))))
  | .inl (.inl (.streams id)) => .inr (.inl (.top (.inl (.inr (.gen id)))))
  | .inl (.inl (.wCommit rid a i o)) => .inr (.inl (.seal (.w rid a i, o)))
  | .inl (.inl (.gate view i κ a)) => .inr (.inr (.inr (view, i, κ, a)))
  | .inl (.inl (.lockMatrix rid a ct tag)) => .inr (.inl (.top (.inl (.inl (.inr ⟨((rid, a), ct), tag⟩)))))
  | .inl (.inl (.zMask rid a i uk)) => .inr (.inl (.top (.inl (.inl (.inl (.hide (rid, a) i uk))))))
  | .inl (.inr z) => .inl (.inr z)
  | .inr (.pad c z) => .inr (.inl (.pad c z))
  | .inr (.gate e) => .inr (.inr (.inl e))
  | .inr (.coins z) => .inr (.inl (.place z))
  | .inr (.deal z) => .inr (.inl (.deal z))
  | .inr (.own z) => .inl (.inl z)
def reading : (z : Oracles ⊕ Spot L kem.CT) → (place z).Ans → Two Oracles.Ans Spot.Ans z
  | .inl (.inl (.coinCommit ..)), y => (y.1, y.2.1)
  | .inl (.inl (.wCommit ..)), y => (y.1, y.2.2)
  | .inl (.inl (.H _)), y | .inl (.inl (.expandA _)), y | .inl (.inl (.halvesSk _)), y | .inl (.inl (.halvesOk _)), y
  | .inl (.inl (.coin ..)), y | .inl (.inl (.blockId ..)), y | .inl (.inl (.streams _)), y | .inl (.inl (.gate ..)), y
  | .inl (.inl (.lockMatrix ..)), y | .inl (.inl (.zMask ..)), y | .inl (.inr _), y | .inr (.pad ..), y | .inr (.gate _), y
  | .inr (.coins _), y | .inr (.deal _), y | .inr (.own _), y => y
/-- The game that is lost at a rare event or a clash, but not at a guess. -/
def clean := hidden F fun b l => b ∧ Clean l
def leftPart : Up.Part ((checked F S rel).comp (clean F)) ((front F S).comp ((Wide.gated L S F.base rel).comp Gates.real)).ν where
  e := place
  m := reading
  inj := by rintro ((a | a) | a) ((b | b) | b) h <;> (try cases a) <;> (try cases b) <;> cases h <;> rfl
  law := by
    rintro ((a | a) | a)
    · cases a
      case coinCommit tid i o => exact Falls.Mirror.place_law (.inl (.coinCommit tid i o))
      case wCommit rid a i o => exact Falls.Mirror.place_law (.inl (.wCommit rid a i o))
      all_goals exact PMF.map_id _
    · exact PMF.map_id _
    · cases a <;> exact PMF.map_id _
instance countable_joint (z : Joint L kem) : Countable z.Ans := by
  rcases z with ((⟨_, x⟩ | _) | _) | z | _ | _
  · show Countable x.Ans
    rcases x with x | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _
    exacts [Falls.Mirror.countable_prf x, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance]
  · exact inferInstanceAs (Countable Key)
  · exact inferInstanceAs (Countable (Fin 40 → Vec 180 (Fin 256)))
  · exact Wide.table_countable z
  · exact inferInstanceAs (Countable Key)
  · exact inferInstanceAs (Countable Opener)
theorem good_le (B) : (good F).chance B ≤ (clean F).chance B := by
  have (z : Spot L kem.CT) : Countable z.Ans := by
    have := countable_joint (place (.inr z)); cases z <;> exact this
  refine on_le _ (fun _ => Eq) (fun _ _ _ h => avg_le_avg fun _ _ => h _ _ _ rfl)
    (fun _ _ _ _ _ _ e h => e ▸ avg_le_avg fun _ _ => h _ _ _ rfl) ?_ B
  rintro _ b s _ rfl
  rw [← avg_true, ← avg_true, fixed_pure, fixed_pure, avg_pure, avg_pure]
  exact indB_le (by simpa using fun a b c => ⟨a, Steady.never_rare b, c⟩)
theorem clean_fix : (clean F).fix D.spot = shelves F D := by
  refine (Up.fix_on ..).trans ?_
  unfold Fix.on shelves
  congr 1
  · exact (fixed_map ..).trans (congrArg _ (Falls.Mirror.fixed_route (fun e => e.elim) _))
  · funext x s
    exact (fixed_map ..).trans ((congrArg _ (fixed_eval _ (noDraw_stores F (fun _ => noDraw_call _) ..))).trans (PMF.pure_map ..))
  · funext b s
    exact (avg_true _).symm.trans ((avg_pure ..).trans (congrArg indB (decide_eq_decide.2 Iff.rfl)))
theorem real_fix : Gates.real.fix (fun z => D.ground (.inl z)) = gates D := by
  refine (box_fix ..).trans ?_
  unfold gates
  congr 1
  funext b t; congr
theorem lifted : Lifted := fun sim S E L kem F A _ _ _ size _ rel => by
  have : ∀ z, Countable (((front F S).comp ((Wide.gated L S F.base rel).comp Gates.real)).V z) := countable_joint
  refine (good_le ..).trans ?_
  rw [← chance_comp, ← chance_comp, ← chance_comp]
  refine Up.compare' (leftPart S F rel) (.self _) A A fun g => ?_
  have l : Game.fix ((checked F S rel).comp (clean F)) ((leftPart S F rel).pull g) =
      (shelves F (data g)).under (checked F S rel) (data g).oracles := by
    refine (Up.fix_comp ..).trans (congrArg₂ (Fix.under · (checked F S rel) ·) (Eq.trans (congrArg _ (funext fun z => ?_)) (clean_fix F (data g)))
      (funext fun z => ?_))
    · cases z <;> rfl
    · rcases z with z | z
      exacts [by cases z <;> rfl, rfl]
  have r : Game.fix ((front F S).comp ((Wide.gated L S F.base rel).comp Gates.real)) g =
      (floor S F rel (data g)).under (front F S) (data g).side :=
    (Up.fix_comp ..).trans (congrArg (Fix.under · _ _) ((Up.fix_comp ..).trans (congrArg (Fix.under · _ _) (real_fix (data g)))))
  exact l ▸ r ▸ first_step S F rel (data g) size _ _ fun i s h u u' => stages S F rel (data g) sim size (A i) _ s h u u'
end Graupel.Reshare.Moves.Mirror
