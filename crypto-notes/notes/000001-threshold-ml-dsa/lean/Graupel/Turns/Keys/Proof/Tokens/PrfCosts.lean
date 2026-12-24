import Graupel.Turns.Keys.Proof.Tokens.Costs
import Graupel.Turns.Keys.Proof.Tokens.Mus
import Graupel.Turns.Whole.Proof.Pass.Costs
/-! # After key generation, Graupel with tokens: the counts of the reductions that play the whole game -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Upper
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Proof
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_via costs_serve costs_of_calls)
open Graupel.Proof.Text (then_assoc leaves_then leaves_via)
open Graupel.Turns.Crew (Approval Only only_call only_true costs_run)
open Graupel.Turns.Crew.Ways (Names between card_between leaves_late)
open Graupel.Turns.Whole (Conf PairCall hosting_step)
open Graupel.Turns.Whole.Priced (costs_routed rate rate_step)
open Graupel.Turns.Whole.Ways (Member)
open Graupel.Turns.Keys.FormZero
open Graupel.Tamper.Release (Opens)
open Graupel.Solver (Counted)
attribute [local irreducible] Tamper.Short
variable {Q Y N α β σ : Type} {R : Q → Type} {V : Y → Type} {E : Evaluator} {F : Whole.Primitives E} {Z : Whole.Sizes} {o : Origin}
  {C : Finset Party} {d e a b n M : ℕ}

/-! ## Weights of calls -/
theorem costs_opening {w : Q → ℕ} {ora : (z : Whole.Oracle) → Prog Q R z.Ans} (h : ∀ z, Proof.Whole.Costs w (ora z) d) :
    Proof.Whole.Costs w (((dealt F Z C).opening C).via ora) (d * 3) :=
  costs_via (w := fun _ => d) h (costs_of_calls (c := fun _ => true)
    (fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => (mul_one d).ge)
theorem costs_hosted {w : Q → ℕ} {host : Runs.Host (Whole.scheme F Z) R σ} {note : Noting _ N}
    (step : ∀ x s, Proof.Whole.Costs w (host x s) (if x.isOracle then d else n)) (x s) :
    Proof.Whole.Costs w ((dealt F Z C).hosted o host note (fun _ u => u) x s) (if isOracle o x then d else n) := by
  rcases x with (x | _) | _ <;> simp only [staged] <;> split_ifs
  any_goals first | trivial | exact fun _ _ => trivial
  exacts [costs_map (costs_map ((step ..).mono (if_pos ‹_›).le)), costs_map (costs_map ((step ..).mono (if_neg ‹_›).le))]
variable {ν : (z : Y) → PMF (V z)} {ora : (z : Whole.Oracle) → Prog (Q ⊕ Y) (Two R V) z.Ans}
theorem pays_playing {w : Q → ℕ} {u : σ} {host} {note : Noting _ N} {last : α → _ → _ → Prog _ _ β} {lost}
    (h : ∀ z, Proof.Whole.Costs (sided w e) (ora z) d) (step : ∀ x s, Proof.Whole.Costs (sided w e) (host x s) (if x.isOracle then d else n))
    (fin : ∀ y l s, Proof.Whole.Costs (sided w e) (last y l s) b) :
    Pays ((dealt F Z C).playing o C ν ora u host note last lost) w e (fun x => if isOracle o x then d else n) (d * 3) b := by
  rw [Dealt.playing_eq]
  refine ⟨fun _ => costs_map (costs_opening h), costs_hosted step, ?_⟩
  rintro y ⟨t, _ | b, s⟩
  exacts [trivial, costs_map (fin ..)]
/-- The run of a layer that plays the game, where w weighs the calls of its problem. -/
theorem costs_playing {win : Whole.Pass.Aim F Z α} {hidden : (c : PairCall) → Prog (Q ⊕ Y) (Two R V) c.Ans}
    {approval : Secrets → Party → Approval → Prog (Q ⊕ Y) (Two R V) Key} (w : Q → ℕ) (h₀ : ∀ z, Proof.Whole.Costs (sided w 0) (ora z) 0)
    (h₁ : ∀ i j x, Proof.Whole.Costs (sided w 0) (hidden ((min i j, max i j), x)) e) (h₂ : ∀ p j x, Proof.Whole.Costs (sided w 0) (approval p j x) a)
    {A : Caller F Z o α} (b : Sends (isOracle o) A M) : Proof.Whole.Costs w (((dealt F Z C).playing o C ν ora ()
      (Whole.hosting F Z (fun z _ u => (·, u) <$> ora z) (Whole.stepping Z (Whole.routed F C ora hidden approval))) (noting F Z Opens)
      (judge F Z win ora) false).run A ()) ((7336 * e + 128 * a) * M) := by
  refine (costs_run (pays_playing (n := 7336 * e + 128 * a) (b := 0) h₀ (Whole.Priced.costs_hosting (fun z _ _ => costs_map (h₀ z))
    fun _ _ _ _ _ => costs_map ?_) fun _ _ _ => costs_map (Crew.Priced.free_via h₀ _))
    (fun i => costs_of_calls (d := 7336 * e + 128 * a) (b i) fun x => by cases isOracle o x <;> simp) ()).mono (by omega)
  exact (costs_via (costs_routed _ h₀ h₁ h₂) (rate_step ..)).mono (by omega)
theorem asks_pairs (win : Whole.Pass.Aim F Z α) {A : Caller F Z o α} (b : Sends (isOracle o) A M) :
    Asks ((toPairPrf F Z o C win).run A ()) (2 ^ 13 * M) := by
  refine Proof.Whole.Costs.calls (w := fun _ => 1) (Proof.Whole.Costs.mono (costs_playing (e := 1) (a := 1) _ ?_ ?_ ?_ b) (by omega)) fun _ => le_rfl
  exacts [fun _ => costs_call _ le_rfl, fun _ _ _ => costs_call _ le_rfl, fun _ _ _ => costs_map (costs_call _ le_rfl)]
theorem asks_approvals (win : Whole.Pass.Aim F Z α) {A : Caller F Z o α} (b : Sends (isOracle o) A M) :
    Asks ((toApprovalPrf F Z o C win).run A ()) (2 ^ 7 * M) := by
  refine Proof.Whole.Costs.calls (w := fun _ => 1) (Proof.Whole.Costs.mono (costs_playing (e := 0) (a := 1) _ ?_ ?_ ?_ b) (by omega)) fun _ => le_rfl
  exacts [fun _ => costs_call _ le_rfl, fun _ _ _ => costs_call _ le_rfl, fun _ _ _ => costs_call _ le_rfl]

/-! ## The keys that the calls name -/
theorem only_closing {P : Q → Prop} {last : α → List N → Conf F Z × σ → Prog Q R β} (h : ∀ y l s, Only P (last y l s)) (lost y s) :
    Only P (Runs.closing lost last y s) := by
  obtain ⟨t, _ | b, s⟩ := s
  exacts [trivial, (h ..).map]
theorem named_pairs (win : Whole.Pass.Aim F Z α) (A : Caller F Z o α) :
    Only (fun c : PairCall => c.1.1 ≤ c.1.2 ∧ c.1 = Whole.namedPair c.2) ((toPairPrf F Z o C win).run A ()) := by
  let P : PairCall ⊕ Whole.Oracle → Prop := Sum.elim (fun c => c.1.1 ≤ c.1.2 ∧ c.1 = Whole.namedPair c.2) fun _ => True
  have free {β : Type} (p : Prog Whole.Oracle Whole.Oracle.Ans β) : Only P (p.via fun z =>
    call (R := Two PairCall.Ans Whole.Oracle.Ans) (Sum.inr z)) := (only_true p).via fun _ _ => only_call trivial
  rw [pair_run]
  refine Only.map (Crew.Only.served (P := P) (J := fun _ => True) (Only.bind (free _).map fun _ => Only.bind ((only_true _).served
    (J := fun _ => True) (fun x s _ _ => ⟨?_, leaves_true _⟩) _ trivial) fun _ => only_closing (fun _ _ _ => (free _).map) ..) ?_ _ trivial)
  swap
  · rintro (x | y) T u -
    · exact ⟨⟨u, fun _ => trivial⟩, leaves_true _⟩
    · refine ⟨?_, leaves_true _⟩
      cases e : T y <;> simp only [keeps, e]
      exacts [fun _ => trivial, trivial]
  obtain ⟨t, b, ⟨κ, g, u⟩, l⟩ := s
  rcases x with (x | _) | _ <;> simp only [staged] <;> split_ifs
  any_goals first | trivial | exact fun _ => trivial
  refine Only.map (Only.map ?_)
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact Only.map (Only.map (only_call trivial))
  · rw [hosting_step]
    refine Only.ite (Only.map ?_) trivial
    cases Whole.input Z (g.state i : Whole.State E).secrets x with
    | none => trivial
    | some x =>
      refine Only.map ((Whole.paired_step Z (g.state i) r x).via ?_)
      rintro ((z | y | ⟨k, y⟩) | (q | y | ⟨k, y⟩ | ⟨k, y⟩)) u
      · exact only_call trivial
      · trivial
      · refine Only.ite trivial (only_call ⟨min_le_max, ?_⟩)
        cases y
        exacts [Prod.ext u.2.1.symm u.2.2.symm, Prod.ext u.1.symm u.2.symm, by simp [Whole.namedPair, u.1, u.2]]
      · exact only_call trivial
      · trivial
      · refine Only.ite trivial (only_call ⟨min_le_max, ?_⟩)
        cases y
        exacts [by simp [Whole.namedPair, u.1, u.2], Prod.ext u.2.1.symm u.2.2.symm, u.elim]
      · exact Only.ite trivial (Only.map (only_call ⟨min_le_max, Prod.ext u.1.symm u.2.symm⟩))
  · trivial
  · exact x.elim
/-- The calls of the program name at most n directions. -/
def Few (ν : (y : Y) → PMF (V y)) (n : ℕ) (p : Prog (Approval ⊕ Y) (Two (fun _ => Key) V) β) : Prop :=
  ∀ T, Leaves (#·.2 ≤ n) ((p.serve (keeps ν) T).serve Crew.Ways.gather ∅)
theorem Few.only {p : Prog (Approval ⊕ Y) (Two (fun _ => Key) V) β} {D} (few : #D ≤ n) (h : Only (Names D) p) : Few ν n p :=
  leaves_late (p := pure ()) (k := fun _ => p) trivial ⟨D, few, h⟩
theorem Few.bind {p : Prog (Approval ⊕ Y) (Two (fun _ => Key) V) α} {k : α → Prog _ _ β} (quiet : Only (Names ∅) p)
    (rest : Leaves (fun a => Few ν n (k a)) p) : Few ν n (p >>= k) := by
  intro T
  induction p generalizing T with
  | ret a => exact rest T
  | draw q f ih => exact fun b => ih b (quiet b) (rest b) T
  | ask x f ih =>
    rcases x with x | y
    · exact absurd quiet.1 (notMem_empty _)
    · show Leaves _ (((keeps ν (.inr y) T).bind fun r => (f r.1 >>= k).serve (keeps ν) r.2).serve Crew.Ways.gather ∅)
      cases e : T y <;> simp only [keeps, e]
      exacts [fun v => ih v (quiet.2 v) (rest v) _, ih _ (quiet.2 _) (rest _) _]
/-- The host of the reduction to the PRF for approvals. -/
abbrev approvals (F : Whole.Primitives E) (Z : Whole.Sizes) (C : Finset Party) :=
  (Whole.toApprovalPrf F Z C (Whole.barred F Z (α := Unit))).host
theorem member_step {h} (x) (s : Conf F Z × Unit) (j : ∀ i, Member h (s.1.state i)) :
    Only (Names (between h)) (approvals F Z C x s) ∧ Leaves (fun y => ∀ i, Member h (y.2.1.state i)) (approvals F Z C x s) := by
  obtain ⟨g, u⟩ := s
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact ⟨Only.map (Only.map (only_call trivial)), leaves_map _ fun _ => j⟩
  · dsimp only [approvals, Whole.toApprovalPrf, Whole.playing]
    rw [hosting_step]
    split_ifs
    swap; · exact ⟨trivial, j⟩
    have keep {y} (m : Member h y.2) (k) : Member h ((Whole.after F Z g i r x y).state k) := by
      by_cases c : k = i
      · subst c; exact (congrArg (Member h) (dif_pos rfl)).mpr m
      · exact (congrArg (Member h) (dif_neg c)).mpr (j k)
    cases Whole.input Z (g.state i : Whole.State E).secrets x with
    | none => exact ⟨trivial, keep (j i)⟩
    | some x =>
      refine ⟨Only.map (Only.map (((j i).aimed Z r x).via ?_)),
        leaves_then (leaves_then (P' := (Member h ·.1.2)) (leaves_via ((j i).keeps Z r x) _) fun _ u => u) fun _ => keep⟩
      rintro ((z | y | ⟨k, y⟩) | (q | y | ⟨k, y⟩ | ⟨k, y⟩)) u
      exacts [only_call trivial, trivial, Only.ite trivial (only_call trivial), only_call trivial, trivial,
        Only.ite trivial (only_call trivial), Only.ite trivial (only_call u)]
  · exact ⟨trivial, j⟩
  · exact x.elim
/-- No call is made before the change, and the change gives all parties one handle. -/
theorem few_staged {k : α × _ → Prog _ _ β} (free : ∀ D y, Only (Names D) (k y)) (p : Prog _ (Reply o (Whole.Moves F Z) Shift) α)
    (t κ g l) (idle : Barred.Idle F Z C g) : Few Whole.Cell.dist 16256
      (p.serve ((dealt F Z C).hosted o (approvals F Z C) (noting F Z Opens) fun _ u => u) (t, none, (κ, g, ()), l) >>= k) := by
  induction p generalizing t κ g l with
  | ret a => exact .only (D := ∅) (Nat.zero_le _) (free ..)
  | draw q f ih => exact fun T b => ih b t κ g l idle T
  | ask x f ih =>
    refine (congrArg _ (then_assoc ..)).mpr ?_
    rcases x with ((z | _ | _ | _) | d) | c <;> cases t
    any_goals exact ih _ _ _ _ _ idle
    any_goals exact Few.bind (only_call trivial) fun _ => ih _ _ _ _ _ idle
    · obtain ⟨-, h, new⟩ := idle.changed d κ
      refine .only (card_between (h := h)) (show Only _ ((f ()).serve _ (none, some _, _) >>= k) from Only.bind ?_ (free _))
      refine (congrArg _ (serve_signing ..)).mpr (Only.map ((only_true _).served
        (J := fun s : Dealt.Held _ Unit _ => ∀ i, Member h (s.1.2.1.state i))
        (fun x s _ j => ⟨(member_step x _ j).1.map, leaves_then (member_step x _ j).2 fun _ u => u⟩) _ fun i => ?_))
      exact ⟨(new i).2.2.1, fun r => (congrArg _ (congrFun (new i).2.2.2.1 r)).mpr trivial,
        fun r => (congrArg _ (congrFun (new i).2.2.2.2 r)).mpr trivial⟩
    · exact fun T κ' => ih _ _ _ _ _ (idle.filled _) T
theorem few_directions (win : Whole.Pass.Aim F Z α) (A : Caller F Z o α) :
    Leaves (#· ≤ 16256) (Crew.directions ((toApprovalPrf F Z o C win).run A ())) := by
  have free {β : Type} (D) (p : Prog Whole.Oracle Whole.Oracle.Ans β) : Only (Names D) (p.via fun z =>
    call (R := Two (fun _ : Approval => Key) Whole.Cell.Ans) (Sum.inr (Sum.inl z))) := (only_true p).via fun _ _ => only_call trivial
  refine leaves_then (P := (#·.2 ≤ 16256)) ((congrArg (Leaves _ <| Prog.serve _ · _) (Runs.playing_run ..)).mpr ?_) fun _ u => u
  refine (congrArg _ (Text.serve_map ..)).mpr (leaves_then (Few.bind (free ..).map (Out.leaves_mono (Barred.leaves_begun _ _) ?_) _)
    fun _ u => u)
  rintro ⟨y, _⟩ ⟨κ, g, idle, rfl⟩
  exact few_staged (fun D _ => only_closing (fun _ _ _ => (free ..).map) ..) _ _ _ _ _ idle

/-! ## The counts of the quantum reductions -/
theorem profile_playing {u : σ} {host} {last : α → _ → _ → Prog _ _ β} {lost} (e : ∀ z s, host (.oracle z) s = (·, s) <$> ora z)
    (h : ∀ z k, Weigh (fun _ => false) k (ora z) 1) :
    ((dealt F Z C).playing o C ν ora u host (noting F Z Opens) last lost).Profile (isOracle o) (fun _ => false) fun _ => 1 := by
  rw [Dealt.playing_eq]
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  refine ⟨ora z, (if_pos (.inr rfl)).trans ?_, h z⟩
  simp only [Dealt.kept, e, Text.map_twice]; rfl
theorem profile_toPairPrf (win : Whole.Pass.Aim F Z α) : (toPairPrf F Z o C win).Profile (isOracle o) (fun _ => false) fun _ => 1 := by
  unfold toPairPrf; exact profile_playing (fun _ _ => rfl) fun _ _ => weigh_side _ le_rfl
theorem profile_toCollision : (toCollision F Z o C).Profile (isOracle o) (fun _ => false) fun _ => 1 := by
  unfold toCollision; exact profile_playing (fun _ _ => rfl) fun _ _ => weigh_side _ le_rfl
theorem pays_toCollision : Pays (toCollision F Z o C) (fun _ => 0) 1 (fun x => if isOracle o x then 1 else 16424) (1 * 3) 0 := by
  have side (z : Whole.Cell) : Proof.Whole.Costs (sided (fun _ : Empty => 0) 1)
    (call (Sum.inr z) : Prog _ (Two Nothing Whole.Cell.Ans) _) 1 := costs_call _ le_rfl
  refine pays_playing (fun z => side (.inl z)) ?_ fun _ _ _ => trivial
  dsimp only [Whole.toCollision]
  refine Whole.Priced.costs_hosting (fun z _ _ => costs_map (side (.inl z))) fun _ _ _ _ _ => ?_
  refine costs_serve (w := rate 1 1 1) (fun x _ => costs_map (costs_routed _ (fun z => side (.inl z)) ?_ ?_ x)) (rate_step ..) _
  exacts [fun _ _ _ => side _, fun _ _ _ => costs_map (side _)]
variable {A : Forger F Z o} (sends : Sends (isOracle o) A M)
include sends
theorem counted_pairs : Counted (toPairPrf F Z o C (Whole.Pass.clean F Z)) (isOracle o) (fun _ => false) A 1 (2 ^ 14 * (M + 2)) := by
  have side (z : Whole.Oracle) : Proof.Whole.Costs (sided (fun _ : PairCall => 0) 1)
    (call (Sum.inr z) : Prog _ (Two PairCall.Ans Whole.Oracle.Ans) _) 1 := costs_call _ le_rfl
  have mark : ∀ y : PairCall ⊕ Whole.Oracle, (Solver.oracles (fun _ => false) y).toNat ≤ sided (fun _ => 0) 1 y := by
    rintro (_ | _) <;> simp
  refine ⟨⟨_, profile_toPairPrf _, rfl⟩, ?_⟩
  unfold toPairPrf Whole.toPairPrf Whole.playing
  dsimp only
  rw [Dealt.playing_eq]
  refine (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.1 (fun (s : Staged (Dealt.Held (Whole.scheme F Z) Unit Whole.Pass.Entry)) m =>
    8962 * m + 2 * s.2.2.1.2.1.log.events.length + 4) _ ⟨fun _ => ?_, fun x s m hx => ?_, fun a s m => ?_⟩
  · exact Pass.spends_up (spends_of (n := 1 * 3) ((costs_map (costs_opening side)).calls mark) (begun_short F Z C _ _)) (by omega)
      fun y _ j u l => by omega
  · refine Pass.spends_up (spends_of (n := 8960) (P := fun y => y.2.2.2.1.2.1.log.events.length ≤ s.2.2.1.2.1.log.events.length + 1)
      (Proof.Whole.Costs.calls ?_ mark) ?_) (by omega) fun y _ j u l => by omega
    · refine (costs_hosted (d := 1) (n := 8960) (Whole.Priced.costs_hosting (fun z _ _ => costs_map (side z)) fun _ _ _ _ _ => costs_map ?_) x s).mono
        (if_neg hx).le
      refine (costs_via (costs_routed (d := 1) (e := 0) (a := 0) _ side ?_ ?_) (rate_step ..)).mono (by omega)
      exacts [fun _ _ _ => costs_call _ le_rfl, fun _ _ _ => costs_map (costs_call _ le_rfl)]
    obtain ⟨t, b, ⟨κ, g, u⟩, l⟩ := s
    rcases x with (x | _) | _ <;> simp only [staged] <;> split_ifs
    any_goals first | exact Nat.le_succ _ | exact fun _ => Nat.le_succ _
    refine leaves_then (leaves_then (P := fun y => y.2.1.log.events.length ≤ g.log.events.length + 1) ?_ fun _ => id) fun _ => id
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · exact (hx rfl).elim
    · rw [hosting_step]
      split_ifs
      exacts [leaves_map _ fun _ => le_rfl, Nat.le_succ _]
    · exact Nat.le_succ _
    · exact x.elim
  · obtain ⟨t, _ | b, s⟩ := s
    exacts [trivial, Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (n := 1 * (4 + 2 * s.1.2.1.log.events.length))
      (calls_via (Whole.Pass.Solver.calls_last F Z s.2 a s.1.2.1) fun _ => calls_one _) (by dsimp only; omega)))]
theorem counted_collision : Counted (toCollision F Z o C) (isOracle o) (fun _ => false) A 1 (2 ^ 15 * (M + 2)) :=
  ⟨⟨_, profile_toCollision, rfl⟩, pays_toCollision.own (k := 2 ^ 15) sends (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp)
    (by omega)⟩
end Upper
open Common Upper
attribute [local irreducible] Law.Calls Leaves in
theorem prfCosts : PrfCosts := fun _ _ _ _ _ _ win A _ _ b => have m := fun i => (b i).2
  ⟨asks_pairs win m, Whole.Ways.calls_only (named_pairs win A), asks_approvals win m, few_directions win A⟩
theorem playing : Playing := fun _ _ _ _ _ _ _ m => ⟨counted_pairs m, asks_pairs _ m, counted_collision m⟩
end Graupel.Turns.Keys.WithTokens
