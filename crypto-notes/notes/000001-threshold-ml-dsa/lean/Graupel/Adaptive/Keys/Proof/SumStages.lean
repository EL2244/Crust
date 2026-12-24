import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Adaptive.Keys.Proof.SumKnown
import Graupel.Proof.Tamper.Known
/-! # After influenced keys: the rules on sums over the box in three stages, between the real sums and the ideal signer -/
noncomputable section
namespace Graupel.Falls.Sums.Offset
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Common (Layer Nothing)
open Graupel.Adaptive.After (Source Staged staged drop serve_after isEarly blank put)
open Graupel.IdealKeygen (fill)
open Graupel.Tamper (Change above any)
open Graupel.Proof.Up (still fixed_still)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open scoped ENNReal
attribute [local irreducible] each

/-! ## Two layers in three stages, over any hosts -/
section
variable {I I' I'' Q Q' Q'' α α' α'' C D Z Z' σ σ' τ τ' μ μ' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {V' : Z' → Type}
/-- The value of a run of host and last over the host H. -/
def tail (H : (y : Q') → μ → PMF (R' y × μ)) (fin : α' → μ → ℝ≥0∞) (host : (x : Q) → σ → Prog Q' R' (R x × σ))
    (last : α → σ → Prog Q' R' α') (p : Prog Q R α) (s : σ) (u : μ) : ℝ≥0∞ := val H fin (p.serve host s >>= fun r => last r.1 r.2) u
variable {ν : (z : Z) → PMF (V z)} {host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α'}
  {lost : α'} {first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)} {early : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)}
  {choose : C → τ → Prog (Q' ⊕ Z) (Two R' V) (IdealKeygen.Bodies × τ)} {move : D → τ → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ)}
  {H : (y : Q' ⊕ Z) → μ → PMF (Two R' V y × μ)} {fin : α' → μ → ℝ≥0∞}
theorem tail_ask (x k s u) : tail H fin host last (.ask x k) s u = val H (fun r u => tail H fin host last (k r.1) r.2 u) (host x s) u :=
  (congrArg (val H fin · u) (LawfulMonad.bind_assoc (host x s) _ _)).trans (val_bind ..)
theorem tail_after (p b s u) : let L := staged ν host last lost first early choose move
    tail H fin L.host L.last p (.inr (b, s)) u = tail H fin host (fun a s => if b then last a s else pure lost) (drop p) s u := by
  refine congrArg (val H fin · u) ((congrArg (· >>= _) (serve_after p b s)).trans ((bind_map_left ..).trans ?_))
  cases b <;> rfl
variable {ν' : (z : Z') → PMF (V' z)} {host' : (x : Q) → σ' → Prog (Q'' ⊕ Z') (Two R'' V') (R x × σ')}
  {last' : α → σ' → Prog (Q'' ⊕ Z') (Two R'' V') α''} {lost' : α''} {first' : I'' → Prog (Q'' ⊕ Z') (Two R'' V') (I × τ')}
  {early' : (x : Q) → τ' → Prog (Q'' ⊕ Z') (Two R'' V') (R x × τ')}
  {choose' : C → τ' → Prog (Q'' ⊕ Z') (Two R'' V') (IdealKeygen.Bodies × τ')} {move' : D → τ' → Prog (Q'' ⊕ Z') (Two R'' V') (Bool × σ')}
  {H' : (y : Q'' ⊕ Z') → μ' → PMF (Two R'' V' y × μ')} {fin' : α'' → μ' → ℝ≥0∞}
theorem stages_le (Pre : Bool → τ → μ → τ' → μ' → Prop) (zero : ∀ u, fin lost u = 0)
    (e : ∀ b x t u t' u' F F', Pre b t u t' u' → (∀ r t u t' u', Pre b t u t' u' → F (r, t) u ≤ F' (r, t') u') →
      val H F (early x t) u ≤ val H' F' (early' x t') u')
    (c : ∀ y t u t' u' F F', Pre false t u t' u' → (∀ r t u t' u', Pre true t u t' u' → F (r, t) u ≤ F' (r, t') u') →
      val H F (choose y t) u ≤ val H' F' (choose' y t') u')
    (m : ∀ d t u t' u' p, Pre true t u t' u' → val H (fun r u => if r.1 then tail H fin host last p r.2 u else 0) (move d t) u ≤
      val H' (fun r u => if r.1 then tail H' fin' host' last' p r.2 u else 0) (move' d t') u') (p) :
    let L := staged ν host last lost first early choose move; let L' := staged ν' host' last' lost' first' early' choose' move'
    ∀ b t u t' u', Pre b t u t' u' → tail H fin L.host L.last p (.inl (b, t)) u ≤ tail H' fin' L'.host L'.last p (.inl (b, t')) u' := by
  intro L L'
  induction p with
  | ret a => exact fun b t u t' u' _ => ((val_pure ..).trans (zero u)).trans_le zero_le
  | draw q k ih => exact fun b t u t' u' h => (val_draw ..).trans_le ((avg_le_avg fun a _ => ih a b t u t' u' h).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    intro b t u t' u' h
    refine (tail_ask ..).trans_le (le_of_le_of_eq ?_ (tail_ask ..).symm)
    rcases x with (x | d) | y
    · exact (val_map ..).trans_le ((e b x t u t' u' _ _ h fun r => ih r b).trans_eq (val_map ..).symm)
    · cases b
      · exact (val_pure ..).trans_le ((ih _ _ _ _ _ _ h).trans_eq (Eq.symm (val_pure ..)))
      refine (val_map ..).trans_le (le_of_le_of_eq (le_trans ?_ ((m d t u t' u' (drop (k ())) h).trans ?_)) (val_map ..).symm)
      · refine avg_le_avg fun ⟨⟨b, s⟩, u⟩ _ => (tail_after ..).trans_le ?_
        cases b
        · exact (val_bind ..).trans_le ((avg_le_avg fun r _ => ((val_pure ..).trans (zero _)).le).trans (avg_const ..).le)
        · rfl
      · refine avg_le_avg fun ⟨⟨b, s⟩, u⟩ _ => le_of_le_of_eq ?_ (tail_after ..).symm
        cases b
        exacts [zero_le, le_rfl]
    · cases b
      · exact (val_map ..).trans_le ((c y t u t' u' _ _ h fun r => ih (some r) true).trans_eq (val_map ..).symm)
      · exact (val_pure ..).trans_le ((ih _ _ _ _ _ _ h).trans_eq (Eq.symm (val_pure ..)))
end

/-! ## The rules over the box -/
variable (S : Source) (g : (z : Top) → z.Ans engine) (E : Evaluator) (n : ℕ) (rel : Bool) (κ : Up.Keys engine)
/-- After the change, on the moved keys and the named vectors. -/
def midHost (x : Call) (s : (Up.Keys engine × (Party → RQ)) × Tries (Vec 5 Fq) × Mid) :
    Over (x.Reply × (Up.Keys engine × (Party → RQ)) × Tries (Vec 5 Fq) × Mid) := (fun r => (r.1, s.1, r.2)) <$>
  ((boxed g E s.1.1).serve E (.above s.1.1.table) n x s.2).via (reroute n (ringElement κ.x') s.1.2)
def midLast (o : Output) (s : (Up.Keys engine × (Party → RQ)) × Tries (Vec 5 Fq) × Mid) : Over Bool :=
  pure (Sign.forgesOf (Up.hashOf g) s.1.1.table.pk o (if rel then s.2.2.freed else s.2.1.mus))
/-- The rules over the box in three stages, for the first keys κ. -/
def mid : Layer (Public engine) (Staged Call.Reply Change S.Choice) Output Unit Ask.Reply Bool :=
  staged (τ := Up.Keys engine × Tries (Vec 5 Fq) × Mid) Place.law (midHost g E n κ) (midLast g rel) false
    (fun _ => pure (blank κ.table.toPublic, κ, .start, ⟨fun _ => none, fun _ => none, []⟩))
    (fun x s => if isEarly x then (fun r => (r.1, s.1, r.2)) <$> (boxed g E s.1).serve E (.above s.1.table) n x s.2 else pure (any x, s))
    (fun c s => (fun y => (y.1, put s.1 y, s.2)) <$> sample (S.draw c (above s.1)))
    fun d s => pure (d.passes s.1, (d.low s.1, d.shares), s.2)
/-- Each change that passes leaves the bounds on phases. -/
def Fine (κ : Up.Keys engine) : Prop := ∀ d : Change, d.passes κ → (setup E n 128 ∅).Exact (d.low κ)
/-- The keys before and after the choice. -/
def Stage (b : Bool) (κ' : Up.Keys engine) : Prop := κ'.x' = κ.x' ∧ κ'.k.pk = κ'.table.pk ∧ if b then Fine E n κ' else κ' = κ
/-- No request but corruptions was answered. -/
def only {Y : Type} (C : Finset Party) : Tries Y := { Tries.start with fallen := C }
variable {S E n κ} (fine : ∀ c, ∀ y ∈ (S.draw c (above κ)).support, Fine E n (put κ y)) (n1 : 1 ≤ n) (n2 : n ≤ 128)
theorem sound_only {Y T C} (few : #C < n) : Sound E T n (only C : Tries Y) := ⟨few, fun _ _ => nofun, fun _ _ => rfl⟩

/-! ## The real side -/
/-- The oracles of the game on sums, with Top fixed and the coins drawn when they are read. -/
def ground : (y : Empty ⊕ Cell) → Tab Place.Ans × Unit → PMF (Two Nothing Cell.Ans y × Tab Place.Ans × Unit)
  | .inl e, _ => e.elim
  | .inr z, u => withCoins (still g) z u
theorem val_lower {α : Type} (F) (p : Prog Cell Cell.Ans α) (u) : val (ground g) F (lower p) u = val (withCoins (still g)) F p u :=
  val_route (H := ground g) id (fun z _ _ => (Up.val_call _ (Sum.inr z) ..).trans (Up.val_call ..).symm) F p u
theorem val_raise {α : Type} (F) (p : Prog _ (Two Nothing Cell.Ans) α) (u) : val (withCoins (still g)) F (raise p) u = val (ground g) F p u :=
  val_route id (fun | .inl e => e.elim | .inr _ => fun _ _ => (Up.val_call ..).trans (Up.val_call ..).symm) F p u
include n1 n2 in
theorem real_after {κ' : Up.Keys engine} (same : κ'.x' = κ.x') (ex : (setup E n 128 ∅).Exact κ') (f v C) (few : #C < n) (p) :
    tail (ground g) (fun b _ => indB b) (sums E n rel).host (sums E n rel).last p ((κ', f + v), only C, []) (fun _ => none, ()) ≤
      tail (withCoins (realBox E n (ringElement κ.x') f)) (fun b _ => indB b) (midHost g E n κ) (midLast g rel) p
        ((κ', v), only C, ⟨fun _ => none, fun _ => none, []⟩) (fun _ => none, C, [], fun _ => none) := by
  refine (val_bind ..).trans_le (le_of_le_of_eq ?_ (val_bind ..).symm)
  refine serve_le (fun s u s' u' => ∃ t fr T W K T' l, s = ((κ', f + v), t, fr) ∧ u = (T, ()) ∧ s' = ((κ', v), t, ⟨W, K, fr⟩) ∧
    u' = (T', t.fallen, shifts v l, W) ∧ Sound E (.above κ'.table) n t ∧ Core (· ∈ t.taken) t.fallen T T' W K l) ?_ ?_ _ _ _ _ _
    ⟨_, _, _, _, _, _, [], rfl, rfl, rfl, rfl, sound_only few, fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, nofun, nofun, nofun⟩
  · rintro x _ _ _ _ F F' ⟨t, fr, T, W, K, T', l, rfl, rfl, rfl, rfl, sound, c⟩ go
    refine ((val_lower ..).trans (val_map ..)).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (val_real ..)).symm)
    rw [← same]
    exact step_all g n1 n2 ex x _ _ _ _ _ _ _ _ _ sound c fun _ _ _ _ _ _ _ _ s c => go _ _ _ _ _ ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, s, c⟩
  · rintro o _ _ _ _ ⟨t, fr, T, W, K, T', l, rfl, rfl, rfl, rfl, -⟩
    exact ((val_lower ..).trans (Up.val_yields (Up.yields_forges ((reads_plain g).yields _ _) _ _ _))).trans_le (Eq.ge (val_pure ..))
include fine n1 n2 in
theorem real_le (pk : κ.k.pk = κ.table.pk) (f p) :
    tail (ground g) (fun b _ => indB b) (After.sums S E n rel).host (After.sums S E n rel).last p (.inl (false, (κ, f), .start, []))
      (fun _ => none, ()) ≤ tail (withCoins (realBox E n (ringElement κ.x') f)) (fun b _ => indB b) (mid S g E n rel κ).host
      (mid S g E n rel κ).last p (.inl (false, κ, .start, ⟨fun _ => none, fun _ => none, []⟩)) (fun _ => none, ∅, [], fun _ => none) := by
  refine stages_le (fun b t u t' u' => ∃ κ' C, t = ((κ', f), only C, []) ∧ u = (fun _ => none, ()) ∧
    t' = (κ', only C, ⟨fun _ => none, fun _ => none, []⟩) ∧ u' = (fun _ => none, C, [], fun _ => none) ∧ #C < n ∧ Stage E n κ b κ')
    (fun _ => rfl) ?_ ?_ ?_ p _ _ _ _ _ ⟨κ, ∅, rfl, rfl, rfl, rfl, n1, rfl, pk, rfl⟩
  · rintro b x _ _ _ _ F F' ⟨κ', C, rfl, rfl, rfl, rfl, few, st⟩ go
    have same (r) := go r _ _ _ _ ⟨κ', C, rfl, rfl, rfl, rfl, few, st⟩
    cases x
    case ora z =>
      refine ((val_lower ..).trans ((val_map ..).trans (val_ora (E := E) (T := .above κ'.table) (n := n) (c := plain E κ' f)
        (reads_plain g) ..))).trans_le ((same _).trans_eq ?_)
      exact Eq.symm ((val_map ..).trans (val_ora (reads_boxed g E κ' _) ..))
    case fall i =>
      refine ((val_lower ..).trans (val_map ..)).trans_le (le_of_le_of_eq ?_ (val_map ..).symm)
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
    exacts [real_after g rel n1 n2 (κ' := d.low κ') same (ok d a) f d.shares C few p, le_rfl]

/-! ## The simulated side -/
variable (S) in
/-- The ideal signer in three stages at the table g. -/
abbrev staying := (After.sign S rel).fix g
theorem staying_ora (z T s) : withCoins (staying S g rel).host (.inl (.inl (.inl (.ora z)))) (T, .inl s) = .pure (g z, T, .inl s) := by
  refine (congrArg _ ((lawWith_map ..).trans (congrArg _ (lawWith_call ..)))).trans ?_
  exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)
theorem staying_move (d κ) : (staying S g rel).host (.inl (.inr d)) (.inl (true, κ)) =
    .pure ((), .inr (true, Tamper.shifted d (κ.k, seedOf κ.x), (.start, ()), .start)) := rfl
theorem staying_choose (c κ) : (staying S g rel).host (.inr c) (.inl (false, κ)) =
    (S.draw c (above κ)).map fun y => (some y.1, .inl (true, put κ y)) := rfl
theorem val_widen {α : Type} (F) (p : Below α) (T s) : val (withCoins (staying S g rel).host) F (p.via After.widen) (T, .inr (true, s)) =
    val (withCoins (signer g rel)) (fun a u => F a (u.1, .inr (true, u.2))) p (T, s) := by
  refine val_route (H := withCoins (staying S g rel).host) (fun (u : Tab Place.Ans × _) => (u.1, .inr (true, u.2))) ?_ F p (T, s)
  rintro (x | z) F ⟨T, s⟩
  · refine (val_left ..).trans (Eq.trans ?_ (val_left ..).symm)
    exact (congrArg (avg · _) ((congrArg _ (raise_map ..)).trans (fixed_map ..))).trans (avg_map ..)
  · exact (val_right ..).trans (Eq.symm (val_right ..))
include n1 n2 in
theorem sim_after {κ' : Up.Keys engine} (same : κ'.x' = κ.x') (pk : κ'.k.pk = κ'.table.pk) (ex : (setup E n 128 ∅).Exact κ') (v C)
    (few : #C < n) {share chains W} (sh : ∀ j, share j = none ↔ j ∉ C) (T p) :
    tail (withCoins (simBox E n (ringElement κ.x'))) (fun b _ => indB b) (midHost g E n κ) (midLast g rel) p
      ((κ', v), only C, ⟨W, fun _ => none, []⟩) (T, ⟨share, chains, W, fun _ => none⟩) ≤
    tail (withCoins (staying S g rel).host) (fun o u => (staying S g rel).fin o u.2)
      (fun x (s : (Table × (Party → RQ)) × Tries Own × Held) =>
        ((fun r => (r.1, s.1, r.2)) <$> (After.calling E s.1.2 s.1.1).serve E s.1.1 n x s.2).via After.widen) (fun o _ => pure o) p
      ((.above κ'.table, v), only C, ⟨share, chains, W, fun _ => none⟩)
      (T, .inr (true, (κ'.k, engine.key κ'.x), (.start, ()), .start)) := by
  refine (val_bind ..).trans_le (le_of_le_of_eq ?_ (val_bind ..).symm)
  refine serve_le (fun a b a' b' => ∃ t φ K fr share chains W m u s T, a = ((κ', v), t, ⟨W, K, fr⟩) ∧
    b = (T, ⟨share, chains, W, fun _ => none⟩) ∧ a' = ((.above κ'.table, v), t.put φ, ⟨share, chains, W, m⟩) ∧
    b' = (T, .inr (true, (κ'.k, engine.key κ'.x), (u, ()), s)) ∧ Sound E (.above κ'.table) n t ∧ Tied κ' t φ K fr share m u s) ?_ ?_
    _ _ _ _ _ ⟨_, fun _ => (none, 0), _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, sound_only few, rfl, rfl, rfl, fun _ _ => rfl,
      fun _ _ => nofun, sh, fun _ _ => rfl, fun _ _ _ => nofun, fun _ => .inl ⟨rfl, rfl⟩, fun _ => empty_subset _, rfl, List.Subset.refl _⟩
  · rintro x _ _ _ _ F F' ⟨t, φ, K, fr, share, chains, W, m, u, s, T, rfl, rfl, rfl, rfl, sound, c⟩ go
    refine ((val_map ..).trans (val_sim ..)).trans_le (le_of_le_of_eq ?_ ((val_widen ..).trans (val_map ..)).symm)
    rw [← same]
    exact known_all v g rel n1 n2 ex pk x _ _ _ _ _ _ _ _ _ _ _ _ _ sound c fun _ _ _ _ _ _ _ _ _ _ _ _ s c =>
      go _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, s, c⟩
  rintro o _ _ _ _ ⟨t, φ, K, fr, share, chains, W, m, u, s, T, rfl, rfl, rfl, rfl, -, c⟩
  refine (val_pure ..).trans_le (le_of_le_of_eq ?_ (Eq.symm (val_pure ..)))
  show _ ≤ ((Signer.sign caps engine rel).fix g).fin o ((κ'.k, engine.key κ'.x), (u, ()), s)
  refine le_of_le_of_eq ?_ ((Up.fin_on ..).trans ((Hops.Tool.Hyb.avg_ind _).symm.trans ((fixed_still ..).trans
    (Up.val_yields (Sign.yields_forges _ _ _ _ (v := Up.hashOf g) fun _ => (Up.reads_still (g := g)).yields _ _ _))))).symm
  rw [pk]
  cases rel
  · exact (congrArg (fun l => indB (Sign.forgesOf _ _ o l)) c.mus).ge
  · rcases o with _ | o
    · exact le_rfl
    simp only [Sign.forgesOf, Option.elim, if_true, indB, decide_eq_true_eq]
    split_ifs with a b
    exacts [le_rfl, (b ⟨a.1, fun q => a.2 (c.freed q)⟩).elim, zero_le, le_rfl]
include fine n1 n2 in
theorem sim_le (pk : κ.k.pk = κ.table.pk) (p) :
    tail (withCoins (simBox E n (ringElement κ.x'))) (fun b _ => indB b) (mid S g E n rel κ).host (mid S g E n rel κ).last p
      (.inl (false, κ, .start, ⟨fun _ => none, fun _ => none, []⟩)) (fun _ => none, .start) ≤
    tail (withCoins (staying S g rel).host) (fun o u => (staying S g rel).fin o u.2) (After.toSign S E n).host (After.toSign S E n).last p
      (.inl (false, fill 0 (.above κ.table), .start, .start)) (fun _ => none, .inl (false, κ)) := by
  refine stages_le (fun b t u t' u' => ∃ κ' C share chains W T, t = (κ', only C, ⟨W, fun _ => none, []⟩) ∧
    u = (T, ⟨share, chains, W, fun _ => none⟩) ∧ t' = (if b then .above κ'.table else fill 0 (.above κ'.table), only C,
      ⟨share, chains, W, fun _ => none⟩) ∧ u' = (T, .inl (b, κ')) ∧ #C < n ∧ (∀ j, share j = none ↔ j ∉ C) ∧ Stage E n κ b κ')
    (fun _ => rfl) ?_ ?_ ?_ p _ _ _ _ _ ⟨κ, ∅, _, _, _, _, rfl, rfl, rfl, rfl, n1, by simp, rfl, pk, rfl⟩
  · rintro b x _ _ _ _ F F' ⟨κ', C, share, chains, W, T, rfl, rfl, rfl, rfl, few, sh, st⟩ go
    have same (r) := go r _ _ _ _ ⟨κ', C, share, chains, W, T, rfl, rfl, rfl, rfl, few, sh, st⟩
    cases x
    case ora z =>
      refine ((val_map ..).trans (val_ora (reads_boxed g E κ' _) ..)).trans_le ((same _).trans_eq (Eq.symm ?_))
      exact (val_ask ..).trans ((congrArg (avg · _) (staying_ora g rel z T _)).trans ((avg_pure ..).trans (val_ret ..)))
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
  · rintro c _ _ _ _ F F' ⟨κ', C, share, chains, W, T, rfl, rfl, rfl, rfl, few, sh, -, pk', rfl⟩ go
    refine ((val_map ..).trans (val_sample ..)).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans (val_left ..)).symm)
    refine le_of_le_of_eq (avg_le_avg fun y hy => ?_) ((congrArg (avg · _) (staying_choose g rel ..)).trans (avg_map ..)).symm
    exact go y.1 _ _ _ _ ⟨put κ' y, C, share, chains, W, T, rfl, rfl, rfl, rfl, few, sh, rfl, pk', fine c y hy⟩
  · rintro d _ _ _ _ p ⟨κ', C, share, chains, W, T, rfl, rfl, rfl, rfl, few, sh, same, pk', ok⟩
    refine (val_pure ..).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans ((val_left (staying S g rel).host (.inl (.inr d.shift)) ..).trans
      ((congrArg (avg · _) (staying_move g rel ..)).trans (avg_pure ..)))).symm)
    by_cases a : d.passes κ'
    swap; · exact (if_neg a).trans_le zero_le
    refine (if_pos a).trans_le (le_of_le_of_eq ?_ (if_pos rfl).symm)
    have e : Tamper.shifted d.shift (κ'.k, seedOf κ'.x) = ((d.low κ').k, engine.key (d.low κ').x) :=
      congrArg (Prod.mk (d.gamma.move κ'.k)) (Tamper.seedOf_add κ'.x d.seed).symm
    rw [e]
    exact sim_after g rel n1 n2 (κ' := d.low κ') same pk' (ok d a) d.shares C few sh T p
end Graupel.Falls.Sums.Offset
