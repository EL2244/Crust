import Graupel.Turns.Crew.Proof.Costs
import Graupel.Turns.Crew.Proof.NamedStep
import Graupel.Turns.Keys.Proof.FormZero.Runs
/-! # After key generation, form 0 by turns: the calls of the three reductions to a PRF -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof
open Graupel.Proof.Whole (sided costs_call costs_map costs_ite costs_elim costs_via costs_sample)
open Graupel.Proof.Text (leaves_then leaves_via)
open Graupel.Turns.Crew (Sizes Approval Direction PairCall Conf Only Until only_true only_call namedPair)
open Graupel.Turns.Crew.Priced (Shaped free_via rate_step naming_step calls_only)
open Graupel.Turns.Crew.Ways (Names Member between gather)
attribute [local irreducible] Dealt.playing
namespace Priced
section
variable {Aux Mark O D N α β Q σ Y : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} {K : Dealt S D} {o : Origin}
  {C : Finset Party} {R : Q → Type} {V : Y → Type} {ν : (z : Y) → PMF (V z)} {ora : (z : O) → Prog (Q ⊕ Y) (Two R V) (RO z)} {u : σ}
  {host : Runs.Host S (Two R V) σ} {note : Noting S N} {last : α → List N → Config S × σ → Prog (Q ⊕ Y) (Two R V) β} {lost : β}
  {turn : Config S → σ → σ} {A : Player o S D α}
/-- The choice and the change make no call, so a run costs what its messages cost. -/
theorem costs_playing {w : Q → ℕ} {k qH M : ℕ} (h₀ : ∀ z, Whole.Costs (sided w 0) (ora z) 0)
    (h₁ : ∀ x s, Whole.Costs (sided w 0) (host x s) (if x.isOracle then 0 else k)) (h₂ : ∀ a l s, Whole.Costs (sided w 0) (last a l s) 0)
    (b : Bounded o A qH M) : Whole.Costs w ((K.playing o C ν ora u host note last lost turn).run A ()) (k * M) := by
  rw [Dealt.playing_eq]
  refine (Crew.costs_run (a := 0) (b := 0) (w := fun x => if isOracle o x then 0 else k) ⟨fun _ => costs_map (free_via h₀ _), ?_, ?_⟩
    (fun i => Crew.costs_two (b i).1 (b i).2) ()).mono (by omega)
  · rintro ((x | d) | c) s
    exacts [costs_ite (fun _ => costs_map (costs_map (h₁ ..))) trivial, trivial, costs_ite (fun _ => costs_map (costs_sample _)) trivial]
  · rintro a ⟨t, _ | b, s⟩
    exacts [trivial, costs_map (h₂ ..)]
theorem only_playing {P : Q → Prop} (h₀ : ∀ z, Only (Sum.elim P fun _ => True) (ora z))
    (h₁ : ∀ x s, Only (Sum.elim P fun _ => True) (host x s)) (h₂ : ∀ a l s, Only (Sum.elim P fun _ => True) (last a l s)) :
    Only P ((K.playing o C ν ora u host note last lost turn).run A ()) := by
  rw [Dealt.playing_eq]
  refine Only.map (Only.served (P := Sum.elim P fun _ => True) (J := fun _ => True) (Only.bind (Only.map ((only_true _).via
    fun z _ => h₀ z)) fun _ => Only.bind ((only_true _).served (J := fun _ => True) ?_ _ trivial) ?_) ?_ _ trivial)
  · refine fun x s _ _ => ⟨?_, leaves_true _⟩
    rcases x with (x | d) | c <;> simp only [Dealt.hosted, staged] <;> split_ifs
    exacts [(h₁ ..).map.map, trivial, trivial, trivial, fun _ => trivial, trivial]
  · rintro ⟨a, t, _ | b, s⟩
    exacts [trivial, (h₂ ..).map]
  · rintro (x | y) T u -
    · exact ⟨⟨u, fun _ => trivial⟩, leaves_true _⟩
    · refine ⟨?_, leaves_true _⟩
      cases e : T y <;> simp only [keeps, e]
      exacts [fun _ => trivial, trivial]
end
variable {E : Evaluator} {F : Crew.Primitives E} {Z : Sizes} {o : Origin} {C : Finset Party} {Q P β : Type} {R : Q → Type} {V : P → Type}
theorem costs_host {a e : ℕ} {f : Approval → ℕ} (h : ∀ x, Shaped x → f x ≤ a) {ν : (z : P) → PMF (V z)} {ora hidden approval} (w : Q → ℕ)
    (h₀ : ∀ z, Whole.Costs (sided w 0) (ora z) 0) (h₁ : ∀ i j x, Whole.Costs (sided w 0) (hidden ((min i j, max i j), x)) e)
    (h₂ : ∀ x, Whole.Costs (sided w 0) (approval x) (f x)) (x s) : Whole.Costs (sided w 0)
      ((Crew.playing F Z C (Crew.barred F Z) (R := R) ν ora hidden approval).host x s)
      (if x.isOracle then 0 else max (14504 * e) (256 * e + 128 * a)) := by
  obtain ⟨c, u⟩ := s
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact costs_map (costs_map (h₀ z))
  · refine costs_ite (fun _ => costs_map (costs_elim trivial fun _ => costs_map (costs_via ?_ (rate_step h ..)))) trivial
    rintro ((z | y | ⟨j, y⟩) | (q | ⟨j, y⟩))
    exacts [h₀ _, trivial, costs_ite (fun _ => trivial) (h₁ ..), h₀ _, costs_ite (fun _ => trivial) (h₂ _)]
  · trivial
  · exact x.elim
theorem named_pairs (A : Forger F Z o) : Only (fun c : PairCall => c.1.1 ≤ c.1.2 ∧ c.1 = namedPair c.2) ((toPairPrf F Z o C).run A ()) := by
  refine only_playing (fun _ => only_call trivial) ?_ fun _ _ _ => Only.map ((only_true _).via fun _ _ => only_call trivial)
  rintro (z | ⟨i, r, x⟩ | i | ⟨_, x⟩) ⟨g, u⟩
  · exact Only.map (Only.map (only_call trivial))
  · dsimp only [Crew.toPairPrf, Crew.playing]
    rw [Crew.hosting_step]
    refine Only.ite (Only.map ?_) trivial
    cases e : Crew.input Z (g.state i : State E).secrets x with
    | none => trivial
    | some x =>
      refine Only.map ((naming_step Z (g.state i) r fun z u => Crew.input_noSign Z (u ▸ e)).via ?_)
      rintro ((z | y | ⟨k, y⟩) | (q | ⟨k, y⟩)) u
      exacts [only_call trivial, trivial, Only.ite trivial (only_call ⟨min_le_max, u⟩), only_call trivial,
        Only.ite trivial (Only.map (only_call ⟨u, rfl⟩))]
  · trivial
  · exact x.elim

/-! ## Directions -/
/-- All calls of the problem name directions of one small set. -/
def Few (p : Prog (Approval ⊕ P) (Two (fun _ => Key) V) β) : Prop := ∃ D, #D ≤ 16256 ∧ Only (Names D) p
theorem leaves_until {ν : (y : P) → PMF (V y)} {p : Prog (Approval ⊕ P) (Two (fun _ => Key) V) β} (h : Until (Names ∅) Few p) (T) :
    Leaves (#·.2 ≤ 16256) ((p.serve (keeps ν) T).serve gather ∅) := by
  induction h generalizing T with
  | here h => exact Crew.Ways.leaves_late (p := pure ()) (k := fun _ => _) trivial h T
  | draw _ ih => exact fun b => ih b T
  | @ask x f u _ ih =>
    rcases x with x | y
    · exact absurd u (notMem_empty _)
    · show Leaves _ (((keeps ν (.inr y) T).bind fun r => (f r.1).serve (keeps ν) r.2).serve gather ∅)
      cases e : T y <;> simp only [keeps, e]
      exacts [fun v => ih v _, ih _ _]
theorem aimed_host {h : Digest} (x) (c : Conf F Z × Unit) (j : ∀ i, Member h (c.1.state i)) :
    let p := (Crew.toApprovalPrf F Z C (Crew.barred F Z)).host x c
    Only (Names (between h)) p ∧ Leaves (fun y => ∀ i, Member h (y.2.1.state i)) p := by
  obtain ⟨g, u⟩ := c
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact ⟨Only.map (Only.map (only_call trivial)), leaves_map _ fun _ => j⟩
  · dsimp only [Crew.toApprovalPrf, Crew.playing]
    rw [Crew.hosting_step]
    split_ifs
    swap; · exact ⟨trivial, j⟩
    have keep {y} (m : Member h y.2) (k) : Member h ((Crew.after F Z g i r x y).state k) := by
      by_cases c : k = i
      · subst c; exact (congrArg (Member h) (dif_pos rfl)).mpr m
      · exact (congrArg (Member h) (dif_neg c)).mpr (j k)
    cases Crew.input Z (g.state i : State E).secrets x with
    | none => exact ⟨trivial, keep (j i)⟩
    | some x =>
      refine ⟨Only.map (Only.map (((j i).step Z r x).1.via ?_)),
        leaves_then (leaves_then (P' := (Member h ·.1.2)) (leaves_via ((j i).step Z r x).2 _) fun _ u => u) fun _ => keep⟩
      rintro ((z | y | ⟨k, y⟩) | (q | ⟨k, y⟩)) u
      exacts [only_call trivial, trivial, Only.ite trivial (only_call trivial), only_call trivial, Only.ite trivial (only_call u)]
  · exact ⟨trivial, j⟩
  · exact x.elim
/-- No approval value is asked before the change, and from then on all parties hold one handle. -/
theorem until_change {last : Forgery Crew.types → List Release.Entry → _ → Prog _ _ Bool} (quiet : ∀ D a l s, Only (Names D) (last a l s))
    {note turn} (p t κ g l) (idle : Runs.Idle F Z C g) : Until (Names ∅) Few (Prog.serve ((dealt F Z C).hosted o
      (Crew.toApprovalPrf F Z C (Crew.barred F Z)).host note turn) p (t, none, (κ, g, ()), l) >>= fun r =>
        Runs.closing false last r.1 r.2) := by
  induction p generalizing t κ g l with
  | ret a => exact .here ⟨∅, by simp, trivial⟩
  | draw q k ih => exact .draw fun b => ih b t κ g l idle
  | ask x k ih =>
    rcases x with ((z | _ | _ | _) | d) | c <;> cases t
    iterate 2 exact .ask (x := .inr (.inl z)) trivial fun r => ih r _ κ g _ idle
    iterate 6 exact ih _ _ κ g l idle
    · obtain ⟨-, p, T, same, e⟩ := idle
      refine .here ⟨between (d.handle.getD (F.hash (.sharing (d.table T).toPublished (Z.f + 1) Z.N))), Crew.Ways.card_between, ?_⟩
      refine (congrArg (Only _ <| · >>= _) (serve_signing ..)).mpr (Only.bind (Only.map ((only_true _).served
        (J := fun s : Dealt.Held _ Unit _ => ∀ i, Member _ (s.1.2.1.state i)) (fun x s _ j => ⟨(aimed_host x _ j).1.map,
          leaves_then (aimed_host x _ j).2 fun _ u => u⟩) _ fun i => ?_)) ?_)
      · refine (congrArg (fun s => Member _ ((dealt F Z C).change d κ i s)) (congrFun e i)).mpr ⟨?_, fun _ => trivial, fun _ => trivial⟩
        rw [← (same i).2]; rfl
      · rintro ⟨a, t, _ | b, s⟩
        exacts [trivial, (quiet ..).map]
    · exact ih _ _ κ g l idle
    · exact ih _ _ κ g l idle
    · exact .draw fun κ' => ih _ _ κ' _ l (idle.filled _)
theorem until_after {α : Type} {J : α → Prop} {M : Q → Prop} {K} {p : Prog Q R α} {f : α → Prog Q R β} (h : Only M p) (l : Leaves J p)
    (h' : ∀ a, J a → Until M K (f a)) : Until M K (p >>= f) := by
  induction p with
  | ret a => exact h' a l
  | draw q k ih => exact .draw fun b => ih b (h b) (l b)
  | ask x k ih => exact .ask h.1 fun r => ih r (h.2 r) (l r)
theorem few_directions (A : Forger F Z o) : Leaves (#· ≤ 16256) (Crew.directions ((toApprovalPrf F Z o C).run A ())) := by
  have all {p : Prog (Approval ⊕ _) (Two (fun _ => Key) _) Bool} (h : Until (Names ∅) Few p) :
      Leaves (#· ≤ 16256) (Crew.directions (aside (Crew.toApprovalPrf F Z C (Crew.barred F Z)).ν p)) :=
    leaves_then (P := (#·.2 ≤ 16256)) ((congrArg _ (Proof.Text.serve_map ..)).mpr (leaves_then (leaves_until h _) fun _ u => u)) fun _ u => u
  erw [toApprovalPrf, Runs.playing_run, Runs.run, play]
  refine all (until_after ?_ (Runs.idle_begun F Z C _ ()) ?_)
  · exact Only.map ((only_true _).via fun _ _ => only_call trivial)
  rintro ⟨y, _⟩ ⟨κ, g, idle, rfl⟩
  refine until_change (fun _ _ _ _ => ?_) _ _ κ g [] idle
  exact Only.map ((only_true _).via fun _ _ => only_call trivial)
theorem free_last {O α : Type} {RO : O → Type} {w : Q → ℕ} {r : (z : O) → Prog (Q ⊕ P) (Two R V) (RO z)}
    (h : ∀ z, Whole.Costs (sided w 0) (r z) 0) (g : α → β) (p : Prog O RO α) : Whole.Costs (sided w 0) (g <$> p.via r) 0 :=
  costs_map (free_via h p)
end Priced
open Priced in
theorem costs_of (counted : Counted) : Costs := fun E F Z o C A qH M b => by
  refine ⟨?_, calls_only (named_pairs A), ?_, ?_, few_directions A, ?_⟩
  · refine Whole.Costs.calls (w := fun _ => 1) (Whole.Costs.mono (costs_playing ?_
      (costs_host (e := 1) (a := 1) (f := fun _ => 1) (fun _ _ => le_rfl) _ ?_ ?_ ?_) (fun _ _ _ => free_last ?_ ..) b)
      (Nat.mul_le_mul_right _ (by norm_num))) fun _ => le_rfl
    all_goals intros; exact costs_call _ le_rfl
  · refine Whole.Costs.calls (w := fun _ => 1) (Whole.Costs.mono (costs_playing ?_
      (costs_host (e := 0) (a := 1) (f := fun _ => 1) (fun _ _ => le_rfl) _ ?_ ?_ ?_) (fun _ _ _ => free_last ?_ ..) b)
      (Nat.mul_le_mul_right _ (by norm_num))) fun _ => le_rfl
    all_goals intros; exact costs_call _ le_rfl
  · let w (x : Approval) := (decide (¬ (x.lo ≤ x.hi ∧ (x.receiver = x.lo ∨ x.receiver = x.hi)))).toNat
    refine Whole.Costs.calls (w := w) (Whole.Costs.mono (costs_playing ?_ (costs_host (e := 0) (a := 0) (f := w)
      (fun x u => by simp only [w, u.1, u.2, and_self, not_true, decide_false]; rfl) w ?_ ?_ ?_) (fun _ _ _ => free_last ?_ ..) b)
      (by simp)) fun _ => le_rfl
    all_goals intros; exact costs_call _ le_rfl
  · refine Whole.Costs.calls (w := fun _ => 1) (Whole.Costs.mono (costs_playing ?_
      (pays_toPrf F.toPrimitives (Z.f + 1) Z.N .opened C (d := 0) (e := 1)).host (fun _ _ _ => free_last ?_ ..)
      (counted E F Z o C A qH M b)) (by omega)) fun _ => le_rfl
    all_goals intros; exact costs_call _ le_rfl
end Graupel.Turns.Keys.FormZero
