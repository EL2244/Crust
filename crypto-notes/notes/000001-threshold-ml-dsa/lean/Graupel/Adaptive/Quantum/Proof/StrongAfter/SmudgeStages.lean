import Graupel.Adaptive.Quantum.Proof.StrongAfter.SmudgeTrack
/-! # After influenced keys: the rules on sums with picked points over the box, in three stages -/
noncomputable section
namespace Graupel.Falls.Sums.Turned
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Common (Layer)
open Graupel.Adaptive.After (Source Staged staged isEarly blank)
open Graupel.Falls.Sums.Marked (noted tracked Fits fits_serve val_leaves sums_host sums_last lazily)
open Graupel.Falls.Sums.Offset (tail stages_le midHost Stage sound_only ground val_raise val_real val_sim val_route shifts)
open Graupel.IdealKeygen (fill)
open Graupel.Proof.Up (hashOf still)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Release.Marks (Points yields_beaten)
open Graupel.Tamper (Change above any)
open scoped ENNReal
attribute [local irreducible] each
set_option exponentiation.threshold 1300
variable (S : Source) (g : (z : Top) → z.Ans engine) (E : Evaluator) (n : ℕ) (κ : Up.Keys engine) (P : Output → Prop)

/-- The state after the change, with the record. -/
abbrev Late := ((Up.Keys engine × (Party → RQ)) × Tries (Vec 5 Fq) × Mid) × Points
def noting (x : Call) (s : Late) : Over (x.Reply × Late) :=
  (fun r => (r.1, r.2, noted g s.1.1.1.table.pk x r.1 s.1.2.2.freed r.2.2.2.freed s.2)) <$> midHost g E n κ x s.1
/-- The verdict, which also asks for P. -/
def ending (o : Output) (s : Late) : Over Bool := pure (decide (P o) && Marked.verdict g s.1.1.1.table.pk o s.2)
/-- The rules over the box in three stages, for the first keys κ. -/
def mid : Layer (Public engine) (Staged Call.Reply Change S.Choice) Output Unit Ask.Reply Bool :=
  staged (τ := Up.Keys engine × Tries (Vec 5 Fq) × Mid) Place.law (noting g E n κ) (ending g P) false
    (fun _ => pure (blank κ.table.toPublic, κ, .start, ⟨fun _ => none, fun _ => none, []⟩))
    (fun x s => if isEarly x then (fun r => (r.1, s.1, r.2)) <$> (boxed g E s.1).serve E (.above s.1.table) n x s.2 else pure (any x, s))
    (fun c s => (fun y => (y.1, After.put s.1 y, s.2)) <$> sample (S.draw c (above s.1)))
    fun d s => pure (d.passes s.1, ((d.low s.1, d.shares), s.2), .start)
variable {S E n κ} (fine : ∀ c, ∀ y ∈ (S.draw c (above κ)).support, Offset.Fine E n (After.put κ y)) (n1 : 1 ≤ n) (n2 : n ≤ 128)

/-! ## The real side -/
include n1 n2 in
theorem real_after {κ' : Up.Keys engine} (same : κ'.x' = κ.x') (ex : (setup E n 128 ∅).Exact κ') (f v C) (few : #C < n) (p) :
    tail (ground g) (fun b _ => indB b) (Strong.sums E n).host (Strong.sums E n).last p (((κ', f + v), Offset.only C, []), .start) (fun _ => none, ()) ≤
      tail (withCoins (realBox E n (ringElement κ.x') f)) (fun b _ => indB b) (noting g E n κ) (ending g fun _ => True) p
        (((κ', v), Offset.only C, ⟨fun _ => none, fun _ => none, []⟩), .start) (fun _ => none, C, [], fun _ => none) := by
  refine (val_bind ..).trans_le (le_of_le_of_eq ?_ (val_bind ..).symm)
  refine serve_le (fun s u s' u' => ∃ t fr T W K T' l q, s = (((κ', f + v), t, fr), q) ∧ u = (T, ()) ∧ s' = (((κ', v), t, ⟨W, K, fr⟩), q) ∧
    u' = (T', t.fallen, shifts v l, W) ∧ Sound E (.above κ'.table) n t ∧ Core (· ∈ t.taken) t.fallen T T' W K l) ?_ ?_ _ _ _ _ _
    ⟨_, _, _, _, _, _, [], _, rfl, rfl, rfl, rfl, sound_only few, fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, nofun, nofun, nofun⟩
  · rintro x _ _ _ _ F F' ⟨t, fr, T, W, K, T', l, q, rfl, rfl, rfl, rfl, sound, c⟩ go
    refine ((val_raise ..).symm.trans (sums_host ..)).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans ((val_map ..).trans (val_real ..))).symm)
    rw [← same]
    exact step_all g n1 n2 ex x _ _ _ _ _ _ _ _ _ sound c fun _ _ _ _ _ _ _ _ s c =>
      go _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, s, c⟩
  · rintro o _ _ _ _ ⟨t, fr, T, W, K, T', l, q, rfl, rfl, rfl, rfl, -⟩
    refine ((val_raise ..).symm.trans (sums_last ..)).trans_le (le_of_le_of_eq ?_ (val_pure _ (fun b _ => indB b) _ _).symm)
    rw [decide_true, Bool.true_and]
include fine n1 n2 in
theorem real_le (pk : κ.k.pk = κ.table.pk) (f p) :
    tail (ground g) (fun b _ => indB b) (After.Strong.sums S E n).host (After.Strong.sums S E n).last p
      (.inl (false, ((κ, f), .start, []), .start)) (fun _ => none, ()) ≤
    tail (withCoins (realBox E n (ringElement κ.x') f)) (fun b _ => indB b) (mid S g E n κ fun _ => True).host
      (mid S g E n κ fun _ => True).last p (.inl (false, κ, .start, ⟨fun _ => none, fun _ => none, []⟩)) (fun _ => none, ∅, [], fun _ => none) := by
  refine stages_le (fun b t u t' u' => ∃ κ' C, t = (((κ', f), Offset.only C, []), .start) ∧ u = (fun _ => none, ()) ∧
    t' = (κ', Offset.only C, ⟨fun _ => none, fun _ => none, []⟩) ∧ u' = (fun _ => none, C, [], fun _ => none) ∧ #C < n ∧ Stage E n κ b κ')
    (fun _ => rfl) ?_ ?_ ?_ p _ _ _ _ _ ⟨κ, ∅, rfl, rfl, rfl, rfl, n1, rfl, pk, rfl⟩
  · rintro b x _ _ _ _ F F' ⟨κ', C, rfl, rfl, rfl, rfl, few, st⟩ go
    have same (r) := go r _ _ _ _ ⟨κ', C, rfl, rfl, rfl, rfl, few, st⟩
    cases x
    case ora z =>
      refine ((val_raise ..).symm.trans ((sums_host g E n f (.ora z) ..).trans (val_ora (E := E) (T := .above κ'.table) (n := n) (c := plain E κ' f)
        (reads_plain g) ..))).trans_le ((same _).trans_eq ?_)
      exact Eq.symm ((val_map ..).trans (val_ora (reads_boxed g E κ' _) ..))
    case fall i =>
      refine ((val_raise ..).symm.trans (sums_host g E n f (.fall i) ..)).trans_le (le_of_le_of_eq ?_ (val_map ..).symm)
      simp only [Code.serve]; split_ifs with a
      swap; · rw [val_pure, val_pure]; exact same _
      refine ((val_map ..).trans (val_pure ..)).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans ((val_map ..).trans
        ((val_left ..).trans (avg_pure ..)))).symm)
      exact go _ _ _ _ _ ⟨κ', insert i C, rfl, rfl, rfl, rfl, (card_insert_of_notMem a.1).trans_lt a.2, st⟩
    all_goals exact (val_pure ..).trans_le ((same _).trans_eq (Eq.symm (val_pure ..)))
  · rintro c _ _ _ _ F F' ⟨κ', C, rfl, rfl, rfl, rfl, few, -, pk', rfl⟩ go
    refine ((val_map ..).trans (val_sample ..)).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (val_sample ..)).symm)
    exact avg_le_avg fun y hy => go _ _ _ _ _ ⟨_, C, rfl, rfl, rfl, rfl, few, rfl, pk', fine c y hy⟩
  · rintro d _ _ _ _ p ⟨κ', C, rfl, rfl, rfl, rfl, few, same, -, ok⟩
    refine (val_pure ..).trans_le (le_of_le_of_eq ?_ (Eq.symm (val_pure ..)))
    dsimp only
    split_ifs with a
    exacts [real_after g n1 n2 (κ' := d.low κ') same (ok d a) f d.shares C few p, le_rfl]

/-! ## The simulated side -/
theorem staying_ora (z T s) : withCoins (staying g S).host (.inl (.inl (.inl (.ora z)))) (T, .inl s) = .pure (g z, T, .inl s) := by
  refine (congrArg _ ((lawWith_map ..).trans (congrArg _ (lawWith_call ..)))).trans ?_
  exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)
theorem val_widen {α : Type} (F) (p : Below α) (T s) : val (withCoins (staying g S).host) F (p.via After.widen) (T, .inr (true, s)) =
    val (withCoins (Strong.sign.fix g).host) (fun a u => F a (u.1, .inr (true, u.2))) p (T, s) := by
  refine val_route (H := withCoins (staying g S).host) (fun (u : Tab Place.Ans × _) => (u.1, .inr (true, u.2))) ?_ F p (T, s)
  rintro (x | z) F ⟨T, s⟩
  · refine (val_left ..).trans (Eq.trans ?_ (val_left ..).symm)
    exact (congrArg (avg · _) (staying_host g x s)).trans (avg_map ..)
  · exact (val_right ..).trans (Eq.symm (val_right ..))
include n1 n2 in
theorem sim_after {κ' : Up.Keys engine} (same : κ'.x' = κ.x') (pk : κ'.k.pk = κ'.table.pk) (ex : (setup E n 128 ∅).Exact κ') (v C)
    (few : #C < n) {share chains W} (sh : ∀ j, share j = none ↔ j ∉ C) (T p) :
    tail (withCoins (simBox E n (ringElement κ.x'))) (fun b _ => indB b) (noting g E n κ) (ending g (Sign.Low.Sound (hashOf g) κ'.table.pk)) p
      (((κ', v), Offset.only C, ⟨W, fun _ => none, []⟩), .start) (T, ⟨share, chains, W, fun _ => none⟩) ≤
    tail (withCoins (staying g S).host) (fun o u => (staying g S).fin o u.2)
      (fun x (s : (Table × (Party → RQ)) × Tries Own × Held) =>
        ((fun r => (r.1, s.1, r.2)) <$> (After.calling E s.1.2 s.1.1).serve E s.1.1 n x s.2).via After.widen) (fun o _ => pure o) p
      ((.above κ'.table, v), Offset.only C, ⟨share, chains, W, fun _ => none⟩)
      (T, .inr (true, ((κ'.k, engine.key κ'.x), (.start, ()), .start), .start)) := by
  refine (val_bind ..).trans_le (le_of_le_of_eq ?_ (val_bind ..).symm)
  refine serve_le (fun a b a' b' => ∃ t φ K fr share chains W m u s T q q', a = (((κ', v), t, ⟨W, K, fr⟩), q) ∧
    b = (T, ⟨share, chains, W, fun _ => none⟩) ∧ a' = ((.above κ'.table, v), t.put φ, ⟨share, chains, W, m⟩) ∧
    b' = (T, .inr (true, ((κ'.k, engine.key κ'.x), (u, ()), s), q')) ∧ Sound E (.above κ'.table) n t ∧ Tied κ' t φ K fr share m u s ∧
    Marked.Within q q') ?_ ?_
    _ _ _ _ _ ⟨_, fun _ => (none, 0), _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, sound_only few, ⟨rfl, rfl, rfl, fun _ _ => rfl,
      fun _ _ => nofun, sh, fun _ _ => rfl, fun _ _ _ => nofun, fun _ => .inl ⟨rfl, rfl⟩, fun _ => empty_subset _, rfl, List.Subset.refl _⟩,
      rfl, List.Subset.refl _⟩
  · rintro x _ _ _ _ F F' ⟨t, φ, K, fr, share, chains, W, m, u, s, T, q, q', rfl, rfl, rfl, rfl, sound, c, w⟩ go
    refine (((val_map ..).trans ((val_map ..).trans (val_sim ..))).trans_le (val_leaves (fits_serve g E κ' n x t ⟨W, K, fr⟩) _ _)).trans
      (le_of_le_of_eq ?_ ((val_widen ..).trans ((val_map ..).trans (track (lazily g) E v _ n x
        (fun τ h e => let ⟨k, a, b⟩ := of_put e; b ▸ (sound.kept τ k a).2.1) _ (T, (κ'.k, engine.key κ'.x), (u, ()), s) q' _))).symm)
    rw [← same]
    refine Offset.known_all v g true n1 n2 ex pk x _ _ _ _ _ _ _ _ _ _ _ _ _ sound c fun _ _ _ _ _ _ _ _ _ _ _ _ sound' c' => ?_
    split_ifs with fit
    exacts [go _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, sound', c', w.next g n1 n2 ex pk sound c c' fit⟩, zero_le]
  rintro o _ _ _ _ ⟨t, φ, K, fr, share, chains, W, m, u, s, T, q, q', rfl, rfl, rfl, rfl, -, -, w⟩
  refine (val_pure ..).trans_le (le_of_le_of_eq ?_ (Eq.symm (val_pure ..)))
  show _ ≤ (Strong.sign.fix g).fin o (((κ'.k, engine.key κ'.x), (u, ()), s), q')
  have hash (z) : Sign.Yields (fixed g : Prog _ _ Bool → _) (Up.hashing call z) (hashOf g z) := fun _ => rfl
  refine le_of_le_of_eq ?_ ((congrArg (fixed g · true) (raise_lower _)).trans (congrArg (· true) (yields_beaten q' κ'.k.pk hash o).fixed)).symm
  by_cases ok : Sign.Low.Sound (hashOf g) κ'.table.pk o
  swap; · rw [decide_eq_false ok]; exact zero_le
  cases e : Marked.verdict g κ'.table.pk o q
  · rw [Bool.and_false]; exact zero_le
  · rw [pk, decide_eq_true (w.beaten g ok e)]; exact (indB_le _).trans (PMF.pure_apply_self _).ge
include fine n1 n2 in
theorem sim_le (pk : κ.k.pk = κ.table.pk) (p) : let L := mid S g E n κ (Sign.Low.Sound (hashOf g) κ.table.pk)
    tail (withCoins (simBox E n (ringElement κ.x'))) (fun b _ => indB b) L.host L.last p
      (.inl (false, κ, .start, ⟨fun _ => none, fun _ => none, []⟩)) (fun _ => none, .start) ≤
    tail (withCoins (staying g S).host) (fun o u => (staying g S).fin o u.2) (After.toSign S E n).host (After.toSign S E n).last p
      (.inl (false, fill 0 (.above κ.table), .start, .start)) (fun _ => none, .inl (false, κ)) := by
  refine stages_le (fun b t u t' u' => ∃ κ' C share chains W T, t = (κ', Offset.only C, ⟨W, fun _ => none, []⟩) ∧
    u = (T, ⟨share, chains, W, fun _ => none⟩) ∧ t' = (if b then .above κ'.table else fill 0 (.above κ'.table), Offset.only C,
      ⟨share, chains, W, fun _ => none⟩) ∧ u' = (T, .inl (b, κ')) ∧ #C < n ∧ (∀ j, share j = none ↔ j ∉ C) ∧ Stage E n κ b κ' ∧
      κ'.table.pk = κ.table.pk)
    (fun _ => rfl) ?_ ?_ ?_ p _ _ _ _ _ ⟨κ, ∅, _, _, _, _, rfl, rfl, rfl, rfl, n1, by simp, ⟨rfl, pk, rfl⟩, rfl⟩
  · rintro b x _ _ _ _ F F' ⟨κ', C, share, chains, W, T, rfl, rfl, rfl, rfl, few, sh, st⟩ go
    have same (r) := go r _ _ _ _ ⟨κ', C, share, chains, W, T, rfl, rfl, rfl, rfl, few, sh, st⟩
    cases x
    case ora z =>
      refine ((val_map ..).trans (val_ora (reads_boxed g E κ' _) ..)).trans_le ((same _).trans_eq (Eq.symm ?_))
      exact (val_ask ..).trans ((congrArg (avg · _) (staying_ora g z T _)).trans ((avg_pure ..).trans (val_ret ..)))
    case fall i =>
      refine (val_map ..).trans_le ?_
      simp only [isEarly, if_true, toSign, Code.serve]
      by_cases a : i ∉ C ∧ #C + 1 < n
      swap
      · erw [if_neg a, if_neg a]; exact (val_pure ..).trans_le ((same _).trans_eq (Eq.symm (val_pure ..)))
      erw [if_pos a, if_pos a]
      refine ((val_map ..).trans ((val_map ..).trans (val_left ..))).trans_le (le_of_le_of_eq ?_ (val_draw ..).symm)
      simp only [simBox, (sh i).2 a.1, Option.elim, Common.avg_eq_mean, mean_bind, mean_map]
      refine avg_le_avg fun v _ => le_of_le_of_eq ?_ (val_draw ..).symm
      refine avg_le_avg fun r _ => (go _ _ _ _ _ ⟨κ', insert i C, update share i (some v), r.1, r.2, T, rfl, rfl, rfl, rfl,
        (card_insert_of_notMem a.1).trans_lt a.2, fun j => ?_, st⟩).trans_eq (Eq.symm (val_ret ..))
      by_cases e : j = i
      · simp [e]
      · simp [e, sh]
    all_goals exact (val_pure ..).trans_le ((same _).trans_eq (Eq.symm (val_pure ..)))
  · rintro c _ _ _ _ F F' ⟨κ', C, share, chains, W, T, rfl, rfl, rfl, rfl, few, sh, ⟨-, pk', rfl⟩, -⟩ go
    refine ((val_map ..).trans (val_sample ..)).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (val_left ..)).symm)
    refine le_of_le_of_eq (avg_le_avg fun y hy => ?_) ((congrArg (avg · _) (staying_choose g ..)).trans (avg_map ..)).symm
    exact go y.1 _ _ _ _ ⟨After.put κ' y, C, share, chains, W, T, rfl, rfl, rfl, rfl, few, sh, ⟨rfl, pk', fine c y hy⟩, rfl⟩
  · rintro d _ _ _ _ p ⟨κ', C, share, chains, W, T, rfl, rfl, rfl, rfl, few, sh, ⟨same, pk', ok⟩, key⟩
    refine (val_pure ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans ((val_left (staying g S).host (.inl (.inr d.shift)) ..).trans
      ((congrArg (avg · _) (staying_move g ..)).trans (avg_pure ..)))).symm)
    by_cases a : d.passes κ'
    swap; · exact (if_neg a).trans_le zero_le
    refine (if_pos a).trans_le (le_of_le_of_eq ?_ (if_pos rfl).symm)
    have e : Tamper.shifted d.shift (κ'.k, seedOf κ'.x) = ((d.low κ').k, engine.key (d.low κ').x) :=
      congrArg (Prod.mk (d.gamma.move κ'.k)) (Tamper.seedOf_add κ'.x d.seed).symm
    rw [e, ← key]
    exact sim_after g n1 n2 (κ' := d.low κ') same pk' (ok d a) d.shares C few sh T p
end Graupel.Falls.Sums.Turned
