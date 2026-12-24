import Graupel.Adaptive.Keygen.Statement.RoundsBackCosts
import Graupel.Adaptive.Keygen.Proof.NetBack.Costs
import Graupel.Adaptive.Keygen.Proof.Rounds.Costs
import Graupel.Adaptive.Keygen.Proof.Wire.Costs
import Graupel.Adaptive.Keygen.Proof.Net.Link
/-! # Part (b) on real messages: the calls of the layers and of the solvers -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Cost
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Falls Graupel.Proof MoulinUnaided.EngineWire
open Graupel.Keygen.Whole (Names Stream)
open Graupel.Keygen.Whole.Counting (serve_one calls_aside)
open Graupel.Keygen.Links (Tools)
open Graupel.Keygen.Links.Counts (Weighs Rates weighs_among weighs_plus)
open Graupel.Keygen.Program (netMark reduce)
open Graupel.Proof.Whole (costs_add costs_le costs_map costs_ite costs_elim costs_drawn costs_via costs_serve costs_of_calls costs_call sided)
open Graupel.Falls.Signer (costs_run)
open Net (Seat rivals)
open Rounds (marked)
open Wire (rate paid weighs_note weighs_real)
open Counting After.Exact
set_option exponentiation.threshold 512
variable {T N : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count}

/-! ## Tables -/
section
variable {Λ : Tools} {Q : Type} {R : Q → Type} {w : Q → ℕ} {a : ℕ}
theorem weighs_primed (y k i o) : Weighs (sided w 0) (primed (Λ := Λ) (R := R) y k i o) 0 := by
  unfold primed
  split
  exacts [costs_ite (fun _ => weighs_note ..) trivial, costs_ite (fun _ => weighs_note ..) trivial, trivial]
theorem weighs_tabled {α : Type} {p : Wire.Over Λ R α} {n : ℕ} (u : Weighs (sided w 0) p n) : Weighs w (tabled p) n := by
  refine costs_map (costs_serve (fun x t => ?_) u _)
  rcases x with x | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | read z => exact costs_elim (fun _ _ => trivial) fun _ => trivial
  | _ => trivial
theorem weighs_spread {ask : (z : Ask) → Prog Q R z.Ans} (o : ∀ z, Weighs w (ask z) a) (k : Wire.Desk Λ) (S x) :
    Weighs (sided w 0) (spread T N ask k S x) 0 :=
  costs_map (weighs_among (n := 0) fun _ _ => costs_map (weighs_among (n := 0) fun _ _ => costs_map (weighs_real o ..)))
end

/-! ## The layer for one guess -/
section
variable {Λ : Tools} {h : Party} {w : Solo.Call T N F ⊕ Names → ℕ} {a l r d m : ℕ}
  (oracle : ∀ z, w (.inl (.move (.oracle z))) ≤ a) (stream : ∀ z, w (.inl (.stream z)) ≤ a) (list : ∀ i, w (.inl (.list i)) ≤ l)
  (reply : ∀ x, w (.inl (.reply x)) ≤ r) (change : ∀ x, w (.inl (.change x)) ≤ d) (same : ∀ x x', w (.inl (.change x)) = w (.inl (.change x')))
  (move : ∀ x : Move (scheme F T N), w (.inl (.move x)) ≤ if x.isOracle then a else m) (step : r + l + 3 * a + d ≤ m)
  (fall : ∀ i, w (.inl (.move (.corrupt i))) + w (.inl (.point i)) ≤ m) (name : ∀ σ, w (.inr σ) ≤ m)
include oracle stream list reply change same move step fall name
theorem weighs_priming (e y x) (k : Wire.Desk Λ) : Weighs (sided w 0) (priming T N loads F Λ h e y x k) (rate a 0 m x) := by
  have ask (z) : Weighs w (toSolo T N F z) a := by cases z; exacts [⟨oracle _, fun _ => trivial⟩, ⟨stream _, fun _ => trivial⟩]
  unfold priming
  extract_lets jp
  have jp' (u) : Weighs (sided w 0) (jp u) (rate a 0 m x) := by
    refine costs_add (m := 0) (costs_via (w := sided w 0) (fun z => ?_)
      (Wire.weighs_serving oracle stream list reply change move step fall name e false x k)) fun _ => trivial
    rcases z with ((z | z | z | z | z | z) | z) | z
    on_goal 6 => exact costs_le (n := 0) (weighs_spread ask ..) (fun _ => Wire.weighs_solo _ (same ..).le) (zero_add _).le
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
  split
  · exact costs_ite (fun _ => costs_le (n := 0) (weighs_primed ..) jp' (zero_add _).le) (jp' ())
  · exact jp' ()
theorem weighs_wired {A : Wire.Adversary Λ T N F} {qH q M : ℕ} (u : Wire.Counted Λ T N F A qH q M) :
    Weighs w (wired T N loads F c Λ h A ()) (a * qH + m * M) :=
  costs_drawn fun e => costs_drawn fun y => costs_map (weighs_tabled ((costs_serve
    (weighs_priming oracle stream list reply change same move step fall name e y) (Wire.weighs_counted u a 0 m) _).mono (by simp)))
end
section
variable {Λ : Tools} {h : Party} {A : Wire.Adversary Λ T N F} {qH q M : ℕ} (u : Wire.Counted Λ T N F A qH q M)
include u
theorem within : Law.Calls (fun _ => true) (wired T N loads F c Λ h A ()) (qH + 6 * M) := by
  have := weighs_wired (h := h) (loads := loads) (c := c) (w := fun _ => 1) (a := 1) (l := 1) (r := 1) (d := 1) (m := 6) (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) (fun x => by split_ifs <;> simp) le_rfl
    (fun _ => by simp) (fun _ => by simp) u
  rw [one_mul] at this
  exact this.calls fun _ => le_rfl
theorem bounded : After.Bounded F T N (Solo.forger T N F c h (wired T N loads F c Λ h A)) (qH + 6 * M) (M + 1) := by
  have a := weighs_wired (h := h) (loads := loads) (c := c) (w := fun x => (asks x).toNat) (a := 1) (l := 0) (r := 0) (d := 0) (m := 3)
    (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl)
    (fun x => by cases x <;> simp [asks, Move.isOracle]) le_rfl (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) u
  have b := weighs_wired (h := h) (loads := loads) (c := c) (w := fun x => (steps x).toNat) (a := 0) (l := 0) (r := 1) (d := 0) (m := 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) (fun _ => Nat.zero_le _) le_rfl
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) u
  have m := weighs_wired (h := h) (loads := loads) (c := c) (w := fun x => (moves x).toNat) (a := 0) (l := 0) (r := 0) (d := 1) (m := 1)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl)
    (fun x => by cases x <;> simp [moves, Move.isOracle]) le_rfl (fun _ => le_rfl) (fun _ => Nat.zero_le _) u
  have := forger_calls (a.calls fun _ => le_rfl) (b.calls fun _ => le_rfl) (m.calls fun _ => le_rfl)
  rwa [show 1 * qH + 3 * M + 3 * (0 * qH + 1 * M) = qH + 6 * M by ring, show 0 * qH + 1 * M + 1 = M + 1 by ring] at this
end

/-! ## One cell -/
variable {J : Rounds.Joint N} {h : Seat N}
theorem agreeing_calls {Q : Type} {R : Q → Type} {m : Q → Bool} {P : Rounds.Parts T J F R} {k : Rounds.Move T J F → ℕ}
    (all : ∀ C x u, Law.Calls m (Rounds.moves 1 P C x u) (k x)) (x u) : Law.Calls m (agreeing P x u) (k x) := by
  unfold agreeing
  split
  exacts [calls_ite (Law.calls_map.2 (all ..)) trivial, Law.calls_map.2 (all ..)]
/-- A party goes on at a pass alone. -/
theorem went_same {Q : Type} {R : Q → Type} {P : Rounds.Parts T J F R} {x} (n : ∀ j i t, x ≠ .pass j i t) (u p) :
    Leaves (fun r => r.2.1.went p = u.1.went p) (agreeing P x u) := by
  have all {α : Type} (p : Prog Q R α) : Leaves (fun _ => True) p := leaves_true p
  have e : agreeing P x u = Rounds.tracked 1 P x u := by unfold agreeing; split; exacts [(n _ _ _ rfl).elim, rfl]
  rw [e]
  refine leaves_bind (show Leaves (fun r => r.2.went p = u.1.went p) (Rounds.moves 1 P u.2 x u.1) from ?_) fun _ q => q
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨s, j⟩
  · rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | _
    case order.begin =>
      simp only [Rounds.moves]
      cases u.1.went i
      exacts [rfl, leaves_bind (all _) fun _ _ => rfl]
    case seat => rfl
    all_goals exact leaves_bind (all _) fun _ _ => rfl
  · simp only [Rounds.moves]; split_ifs; exacts [rfl, leaves_bind (all _) fun _ _ => rfl]
  · simp only [Rounds.moves]; split_ifs
    exacts [rfl, leaves_bind (all _) fun _ _ => leaves_bind (all _) fun _ _ => leaves_bind (all _) fun _ _ => rfl]
  · simp only [Rounds.moves]
    rcases Option.bind _ _ with _ | ⟨y, e, ns⟩
    · rfl
    dsimp only [Option.elim_some]
    generalize (if y.dg = [] then ns else r.nonces) = a, (if y.dg = [] then names else (u.1.lines j i).names) = b
    split_ifs
    · rfl
    refine leaves_bind (all _) fun _ _ => ?_
    split_ifs
    · refine leaves_bind (all _) fun o _ => ?_
      cases o
      exacts [rfl, leaves_bind (all _) fun _ _ => leaves_bind (all _) fun _ _ => leaves_bind (all _) fun _ _ => rfl]
    · rfl
  · exact (n _ _ _ rfl).elim
  · exact leaves_bind (all _) fun _ _ => rfl
  · simp only [Rounds.moves]; split_ifs; exacts [leaves_bind (all _) fun _ _ => rfl, rfl]
  · rfl
  · simp only [Rounds.moves]; split_ifs; exacts [leaves_bind (all _) fun _ _ => rfl, rfl]
theorem went_other {Q : Type} {R : Q → Type} {P : Rounds.Parts T J F R} {j : Seat N} {p : Party} (n : p ≠ j.party) (i t u) :
    Leaves (fun r => r.2.1.went p = u.1.went p) (agreeing P (.pass j i t) u) := by
  rw [agreeing]
  split_ifs
  swap
  · rfl
  refine leaves_bind (show Leaves (fun r => r.2.went p = u.1.went p) (Rounds.moves 1 P u.2 (.pass j i t) u.1) from ?_) fun _ q => q
  simp only [Rounds.moves]
  rcases Option.bind _ _ with _ | ⟨y, k⟩
  · rfl
  dsimp only [Option.elim_some]
  split_ifs
  · rfl
  refine leaves_bind (leaves_true _) fun _ _ => ?_
  split_ifs
  exacts [leaves_bind (leaves_true _) fun _ _ => update_of_ne n .., rfl]
theorem calls_after {Q α β : Type} {R : Q → Type} {m : Q → Bool} {S : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {n k : ℕ}
    (u : Law.Calls m p n) (l : Leaves S p) (v : ∀ a, S a → Law.Calls m (f a) k) : Law.Calls m (p >>= f) (n + k) := by
  induction p generalizing n with
  | ret a => exact Law.calls_mono (v a l) (Nat.le_add_left ..)
  | draw μ g ih => exact fun b e => ih b (u b e) (l b)
  | ask x g ih => exact ⟨u.1.trans (Nat.le_add_right ..), fun r => Law.calls_mono (ih r (u.2 r) (l r)) (by have := u.1; omega)⟩
variable {a : Wire.Call J.late T N F → Bool} {b : Bool}
theorem cell_calls (most : N ≤ 128) (seat : ∀ j x, a (.seat j x) = b) (order : ∀ i o o', a (.order i o) = a (.order i o'))
    {A : Rounds.Adversary T J F} {k : ℕ} (u : ∀ s, Law.Calls (marked a b) (A s) k) (y) :
    Law.Calls (netMark (H := Rounds.after T J loads F c h) a b) (cell T loads F c J h A y) k := by
  let m₁ : Rounds.Upper T J loads F c h → Bool := onBelow (netMark (H := Rounds.after T J loads F c h) a b)
  let m : Rounds.Upper T J loads F c h ⊕ Rounds.Toss J → Bool := onBelow m₁
  have watch' (i d w y) : Law.Calls m (Rounds.watch T J loads F c h i d w y) 0 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have up (x) : Law.Calls m (Rounds.onward T J loads F c h x) (a x).toNat := Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
  have all (s C x v) : Law.Calls m (Rounds.moves 1 (far T loads F c J h s) C x v) (marked a b x).toNat :=
    Rounds.moves_calls (P := far T loads F c J h s) up (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun j _ _ => by
        by_cases q : j = h
        · simp only [far, Rounds.far, q, ne_eq, not_true_eq_false, if_false]; exact ⟨le_rfl, fun _ => watch' ..⟩
        · simp only [far, ne_eq, q, not_false_eq_true, if_true]; exact fun _ _ => trivial)
      (fun j _ _ _ _ _ => by
        by_cases q : j = h
        · simp only [far, Rounds.far, q, ne_eq, not_true_eq_false, if_false]; exact ⟨le_rfl, fun _ => watch' ..⟩
        · simp only [far, ne_eq, q, not_false_eq_true, if_true]; exact fun _ _ => trivial)
      (fun j _ _ => by
        by_cases q : j = h
        · simp only [far, q, ne_eq, not_true_eq_false, if_false]; trivial
        · simp only [far, Rounds.far, ne_eq, q, not_false_eq_true, if_true]
          exact Law.calls_mono (up _) (congrArg Bool.toNat (seat ..)).le) order ..
  have own (s C i t v) : Law.Calls m (Rounds.moves 1 (far T loads F c J h s) C (.pass h i t) v) 0 := by
    simp only [Rounds.moves]
    rcases Option.bind _ _ with _ | ⟨y, k⟩
    · trivial
    refine calls_ite trivial (calls_add (n := 0) (m := 0) (Rounds.tested_free (P := far T loads F c J h s) (fun _ => ⟨le_rfl, fun _ => trivial⟩) ..) fun _ =>
      calls_ite trivial (Law.calls_map.2 ?_))
    simp only [far, ne_eq, not_true_eq_false, if_false]; trivial
  have one (s x v) : Law.Calls m (serving T loads F c J h s x v) (marked a b x).toNat := by
    have kept (l : Leaves (fun r => r.2.1.went h.party = v.2.1.went h.party) (agreeing (far T loads F c J h s) x v.2)) :
        Law.Calls m (serving T loads F c J h s x v) (marked a b x).toNat :=
      calls_after (k := 0) (agreeing_calls (all s) x v.2) l fun r q => by
        dsimp only
        rw [if_neg fun z => z.2 (q.trans z.1)]; trivial
    by_cases p : ∃ j i t, x = .pass j i t
    · obtain ⟨j, i, t, rfl⟩ := p
      by_cases q : j = h
      · subst q
        refine calls_le (n := 0) (m := b.toNat) ?_ (fun r => ?_) (zero_add _).le
        · rw [agreeing]; exact calls_ite (Law.calls_map.2 (own ..)) trivial
        · exact calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial
      · exact kept (went_other (fun e => q (_root_.Graupel.Adaptive.Keygen.Net.party_inj most e).symm) ..)
    · exact kept (went_same (fun j i t e => p ⟨j, i, t, e⟩) ..)
  refine calls_aside _ (Law.calls_map.2 (serve_one (o := m) (fun x z => ?_) (serve_one (one _) (u _) _) _))
  rcases x with x | x
  · exact Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | reveal s j d =>
    rw [Rounds.tossing]
    split
    exacts [⟨le_rfl, fun _ _ _ => trivial⟩, fun _ _ => trivial]
  | _ => exact fun _ _ => trivial
variable {A : Rounds.Adversary T J F} {qH q M m : ℕ}
variable (T loads F c J h A) in
/-- The adversary of the later rounds over the ideal engine. -/
def reduced : Wire.Adversary J.late T N F := reduce (Rounds.after T J loads F c h) N N (rivals N h) 0 1 (cell T loads F c J h A)
attribute [local irreducible] Law.Calls reduce cell in
theorem counted (most : N ≤ 128) (u : Rounds.Counted T J F A qH q M m) : Wire.Counted J.late T N F (reduced T loads F c J h A) qH q M := by
  have go {o : Wire.Call J.late T N F ⊕ Names → Bool} {b k} (e : ∀ σ, o (.inr σ) = b) (seat : ∀ j x, o (.inl (.seat j x)) = b)
      (order : ∀ i x x', o (.inl (.order i x)) = o (.inl (.order i x'))) (v : ∀ s, Law.Calls (marked (o ∘ .inl) b) (A s) k) :
      Law.Calls o (reduced T loads F c J h A ()) k := by
    obtain ⟨a, rfl⟩ : ∃ a, o = Sum.elim a fun _ => b := ⟨o ∘ .inl, funext fun | .inl _ => rfl | .inr σ => e σ⟩
    exact Keygen.Program.Main.network_counts _ (Rounds.after T J loads F c h) N N _ 0 1 _ a b _ (cell_calls most seat order v) ()
  refine ⟨go (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun s => ?_, go (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun s => ?_,
    go (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun s => ?_⟩
  · convert u.oracles s using 2 with x; cases x <;> rfl
  · refine Rounds.fewer (fun x => ?_) (u.hashes s)
    rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [marked, Wire.isHash]
  · convert u.later s using 2 with x; cases x <;> rfl
theorem forger_eq : forger T loads F c J h A = Solo.forger T N F c h.party (wired T N loads F c J.late h.party (reduced T loads F c J h A)) := rfl
theorem forger_bounded (most : N ≤ 128) (u : Rounds.Counted T J F A qH q M m) :
    After.Bounded F T N (forger T loads F c J h A) (qH + 6 * M) (M + 1) := bounded (counted most u)

/-! ## The run on dummy secrets -/
section
variable {Λ : Tools} {w : After.Call After.ideal F T N ⊕ Stream → ℕ} {k k' j : ℕ} (oracle : ∀ z, w (.inl (.inl (.inl (.oracle z)))) ≤ k)
  (stream : ∀ z, w (.inr z) = 0) (move : ∀ x : Move (scheme F T N), w (.inl (.inl (.inl x))) ≤ if x.isOracle then k else k')
  (change : ∀ d, w (.inl (.inl (.inr d))) ≤ j) (step : 3 * k + j ≤ k')
theorem weighs_lower {α : Type} {p : Below T N F α} {n : ℕ} (u : Weighs w p n) : Weighs (sided w 0) (lower (Λ := Λ) N p) n :=
  costs_via (fun _ => ⟨le_rfl, fun _ => trivial⟩) u
include oracle stream in
theorem weighs_relay (P z) : Weighs w (relay T N F P z) k := by
  rcases z with z | (z | z | z)
  · exact ⟨oracle _, fun _ => trivial⟩
  all_goals exact costs_ite (fun _ => trivial) ⟨(stream _).trans_le (Nat.zero_le _), fun _ => trivial⟩
include oracle stream in
theorem weighs_keeping (P o e C l x) (v : Wire.Vault Λ) : Weighs (sided w 0) (keeping N P o e C l x v) ((paid k 0 0 0 0).weight x) := by
  have real (x) := weighs_real (N := N) (weighs_relay oracle stream P) v C x
  rcases x with z | x
  · exact real _
  cases x with
  | stored => exact costs_ite (fun _ => costs_map (weighs_note ..)) trivial
  | coinKey => trivial
  | _ => exact real _
include oracle stream change step in
theorem weighs_ordered (P d b o e y l) (u : Stage Λ) (i r) : Weighs (sided w 0) (ordered N loads P d b o e y l u i r) k' := by
  have ask := weighs_relay oracle stream P
  refine costs_le (n := 0) (weighs_primed ..) (m := 3 * k + j) (fun _ => costs_add (costs_serve (weighs_keeping oracle stream P o e _ l)
    (((paid k 0 0 0 0).rated ..).step (k := 0) (by simp [Rates.Fits, paid]) r) _) fun z => costs_ite (fun _ => trivial) ?_) (by omega)
  exact costs_elim trivial fun p => costs_le (n := 0) (Wire.weighs_keys ask ..) (fun _ => costs_le (n := 0) (weighs_spread ask ..)
    (fun _ => costs_add (m := 0) (weighs_lower ⟨change _, fun _ => trivial⟩) fun _ => trivial) (zero_add _).le) (zero_add _).le
theorem weighs_handing (o) (u : Stage Λ) (i) : Weighs (sided w 0) (u.handing (T := T) (F := F) N o i) 0 := by
  have shift (z) : Weighs (sided w 0) (shifted (Λ := Λ) (T := T) (F := F) N z) 0 := ⟨le_rfl, fun _ => weighs_note ..⟩
  refine costs_ite (fun _ => trivial) ?_
  generalize [23, 25, 26, 27, 28, 29, 30] = L
  induction L with
  | nil => trivial
  | cons ι L ih => exact costs_add (n := 0) (m := 0) (costs_add (n := 0) (m := 0) (costs_elim trivial shift) fun _ => costs_elim trivial shift) fun _ => ih
include oracle stream move change step in
theorem weighs_acting (P d b o e y x) (u : Stage Λ) : Weighs (sided w 0) (acting N loads P d b o e y x u) (rate k 0 k' (.inl x)) := by
  rcases x with x | z | x | ⟨i, r⟩ | i | z | _
  · refine costs_map (costs_ite (fun _ => weighs_lower ⟨(move x).trans ?_, fun _ => trivial⟩) trivial)
    simp only [rate, Wire.isOracle, Wire.isMessage]; cases x.isOracle <;> simp
  · exact costs_map (weighs_lower ((weighs_relay oracle stream ..).mono (by simp [rate, Wire.isOracle])))
  · exact costs_map (weighs_note ..)
  · exact costs_ite (fun _ => trivial) ((weighs_ordered oracle stream change step ..).mono (by simp [rate, Wire.isMessage]))
  · refine costs_ite (fun _ => trivial) (costs_le (m := 0) (weighs_lower ⟨move (.corrupt i), fun _ => trivial⟩) (fun _ => costs_elim trivial fun _ =>
      costs_add (n := 0) (m := 0) (weighs_handing ..) fun _ => costs_add (n := 0) (m := 0) (Wire.weighs_shows ..) fun _ => trivial) ?_)
    simp [rate, Wire.isMessage, Move.isOracle]
  · exact costs_ite (fun _ => costs_map (weighs_note ..)) trivial
  · trivial
end
/-- The calls of the later rounds with the mark a that the engine's code makes. -/
theorem near_calls (seat : ∀ j x, a (.seat j x) = b) (order : ∀ i o o', a (.order i o) = a (.order i o')) {k : ℕ}
    (u : ∀ s, Law.Calls (marked a b) (A s) k) (s v) :
    Law.Calls (onBelow a) ((A s).serve (fun x u => agreeing (near T F J s u.1.world) x u) v) k := by
  let o : Calls T F J → Bool := onBelow a
  have all (w C x u) : Law.Calls o (Rounds.moves 1 (near T F J s w) C x u) (marked a b x).toNat :=
    Rounds.moves_calls (P := near T F J s w) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ => Back.calls_draw fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun _ _ _ _ _ _ => fun _ _ => trivial)
      (fun _ _ _ => ⟨Nat.zero_le _, fun _ => ⟨(congrArg Bool.toNat (seat ..)).le, fun _ => trivial⟩⟩) order ..
  exact serve_one (h := fun x u => agreeing (near T F J s u.1.world) x u) (fun x u => agreeing_calls (all _) x u) (u s) v
theorem dummy_calls {o : After.Call After.ideal F T N → Bool} {k k' j : ℕ} (oracle : ∀ z, (o (.inl (.inl (.oracle z)))).toNat ≤ k)
    (move : ∀ x : Move (scheme F T N), (o (.inl (.inl x))).toNat ≤ if x.isOracle then k else k') (change : ∀ d, (o (.inl (.inr d))).toNat ≤ j)
    (choice : ∀ x, (o (.inr x)).toNat ≤ j) (step : 3 * k + j ≤ k') (u : Rounds.Counted T J F A qH q M m) (s π who keep κ y) :
    Law.Calls o (dummy T loads F J s π who keep κ A y) (j + (k * qH + k' * M)) := by
  have one := near_calls (A := A) (a := fun x => Wire.isOracle J.late T N F (.inl x)) (b := false) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun s => by convert u.oracles s using 2 with x; cases x <;> rfl) s (.start J, ∅)
  have two := near_calls (A := A) (a := fun x => Wire.isMessage J.late T N F (.inl x)) (b := true) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun s => by convert u.later s using 2 with x; cases x <;> rfl) s (.start J, ∅)
  have both := weighs_plus (costs_of_calls (d := k) one fun _ => le_rfl) (costs_of_calls (d := k') two fun _ => le_rfl)
  refine calls_aside _ (Back.calls_draw fun P => Back.calls_draw fun _ => Back.calls_draw fun _ => Back.calls_draw fun _ =>
    Hop.calls_add ?_ fun b => Back.calls_draw fun e => Back.calls_draw fun z => Hop.calls_add (m := 0)
      ((weighs_tabled (w := fun x => (onBelow o x).toNat) (costs_serve (fun x v => ?_) both _)).calls fun _ => le_rfl) fun _ => trivial)
  · cases Back.rounding κ.s
    exacts [trivial, ⟨choice _, fun _ => trivial⟩]
  obtain ⟨t, g, f, l, v⟩ := v
  rcases x with x | (x | x) | (⟨i, x⟩ | ⟨i, x⟩)
  · exact costs_map ((weighs_acting oracle (fun _ => rfl) move change step ..).mono (by simp [rate, onBelow]))
  · exact fun _ _ => trivial
  · exact costs_elim (fun _ _ => trivial) fun _ => trivial
  · trivial
  · trivial
theorem dummy_bounded (u : Rounds.Counted T J F A qH q M m) (s π who keep κ) :
    After.Bounded F T N (dummy T loads F J s π who keep κ A) (qH + 3 * M) (M + 1) := fun y =>
  ⟨Law.calls_mono (dummy_calls (k := 1) (k' := 3) (j := 0) (fun _ => le_rfl)
      (fun x => by cases x <;> simp [After.isOracle, onBelow, Move.isOracle]) (fun _ => le_rfl) (fun _ => le_rfl) le_rfl u s π who keep κ y) (by omega),
    Law.calls_mono (dummy_calls (k := 0) (k' := 1) (j := 1) (fun _ => le_rfl)
      (fun x => by cases x <;> simp [After.isOracle, onBelow, Move.isOracle]) (fun _ => le_rfl) (fun _ => le_rfl) le_rfl u s π who keep κ y) (by omega)⟩
attribute [local irreducible] Law.Calls Whole.Costs firstSome forger dummy in
theorem _root_.Graupel.Adaptive.Keygen.RoundsBack.costs : Costs := fun T N J loads E F c A qH q M m t l l' u => by
  refine ⟨fun h => ⟨forger_bounded l' u, Back.asks_solving .., Back.asks_solving .., fun i => ?_⟩, dummy_bounded u, fun i => ?_⟩
  · have low := After.central_costs After.fronted After.imitated After.paid t l l'
      (forger_bounded (loads := loads) (c := c) (h := h) l' u) 1 0 35
    refine calls_le (Back.asks_tries _ _ _) (fun o => ?_) (Nat.zero_add _).le
    cases o
    · unfold Law.Calls; trivial
    refine Back.calls_draw fun _ => Back.calls_draw fun _ => Back.calls_draw fun _ => Back.calls_draw fun a =>
      Law.calls_mono (Back.asks_forger _ (costs_run (pays_rows _ a _ 1 0 35 0 zero_le_one) low) i) ?_
    rw [Nat.max_zero]; omega
  · refine Back.calls_draw fun κ => NetBack.calls_draws _ fun s => NetBack.calls_draws _ fun π => Law.calls_mono (Back.asks_forger _
      (costs_run (After.pays_toCore Back.exactly 1 0 35 0 zero_le_one)
        (Back.central_costs t l l' (Back.reseeded_bounded (dummy_bounded u _ _ _ _ κ)) _ 1 0 35)) i) ?_
    rw [Nat.max_zero]; omega
end Graupel.Adaptive.Keygen.RoundsBack.Cost
