import Glaze.Game.Quantum.Proof.Argument.MeasureCount
/-! # Part E: extraction disturbs little

At a fixed table of the private oracles, world four notes the plan of each block behind a root that is accepted for the first time. The plans may
run with their results dropped, and world five stores these results where no answer reads them. -/
noncomputable section
namespace Glaze.Game.Quantum.Argument
open Common hiding Vec
open Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call Plan Slot)
open Databases (Linked)
open Game.Argument (Able Sized eight_le)
open Board (linked_pure linked_both linked_right linked_map host_read slot_read)
namespace Measure
variable {Γ : Setting} {α : Type}
attribute [local irreducible] each plant front measure Opening.check Faked.prove columns

/-! ## World four with notes -/
/-- A root, the size of its pool and a block. -/
abbrev Note (Γ : Setting) := Root Γ × ℕ × Fin (2 ^ 16)
def plan (i : Note Γ) : Plan (Cell Γ) (Tag Γ) (Behind Γ) := if i.2.1 * Γ.ρ.K < 2 ^ 16 then measure i.1 i.2.1 i.2.2 else pure default
abbrev Fourth (Γ : Setting) := Noted Γ × Bench Γ × (B32 × Party Γ.ρ → ℕ → Leaf)
abbrev Marks (Γ : Setting) := Noting (Cell Γ) (Tag Γ) Dig (Note Γ) Nothing
def note (i : Note Γ) : Marks Γ Unit := call (R := Two (Call.Reply Dig Nothing) fun _ : Note Γ => Unit) (.inr i)
variable (C : Finset (Party Γ.ρ)) (cap : ℕ) (a : (z : Apart Γ) → Apart.Ans z)
/-- The notes of a use, and the roots accepted so far. -/
def notes : Ora₃ Γ ⊕ Use Γ → Fourth Γ × Set (Root Γ) → Marks Γ (Set (Root Γ))
  | .inr (.accept r B), s => if s.1.1.Allows C cap (.accept r B) then
      (fun _ => insert r s.2) <$> if r ∉ s.2 ∧ r.2.1 ∈ C then each B fun b => note (r, B, .ofNat _ b) else pure fun _ => ()
    else pure s.2
  | _, s => pure s.2
def fourth (x : Ora₃ Γ ⊕ Use Γ) (s : Fourth Γ) : Extract.Code (Cell Γ) (Tag Γ) Dig Nothing (Uses Γ x × Fourth Γ) :=
  (serving C cap (fun z s => (·, s) <$> s.1.read z) (runFake true true) x s).via (tabled a)
def marking (x : Ora₃ Γ ⊕ Use Γ) (s : Fourth Γ × Set (Root Γ)) : Marks Γ (Uses Γ x × Fourth Γ × Set (Root Γ)) :=
  notes C cap x s >>= fun L => (fun y => (y.1, y.2, L)) <$> quiet (fourth C cap a x s.1)
/-- The host for no call. -/
def idle : (x : Empty) → Unit → PMF (Nothing x × Unit) := fun _ _ => .pure ((), ())
theorem still_idle : Still (fun _ => true) idle := fun _ _ _ => ⟨(), rfl⟩
def start : Fourth Γ × Set (Root Γ) := (({}, {}, fun _ _ => (⟨0, 0, 0, 0⟩, 0)), ∅)
theorem fourth_read (z s) : fourth C cap a (.inl z) s = (·, s) <$> (s.2.1.read z).via (tabled a) := by
  simp only [fourth, serving, Functor.map_map, via_map]
theorem marking_read (x s) (hx : x.isLeft) : ∃ f, Slot (fun _ => true) 1 f ∧ marking C cap a x s = (·, s) <$> quiet f := by
  obtain z | x := x
  · exact ⟨_, (slot_tabled a (slot_read s.1.2.1 z)).mono (by omega), by simp only [marking, notes, pure_bind, fourth_read, quiet, via_map, Functor.map_map]⟩
  · cases hx
theorem marking_ran (soon x s) : (marking C cap a x s).via (ran plan soon) =
    (notes C cap x s).via (ran plan soon) >>= fun L => (fun y => (y.1, y.2, L)) <$> fourth C cap a x s.1 := by
  simp only [marking, via_bind, via_map, quiet_ran]
theorem late_eq (𝒟 : User Γ) : (noting plan (marking C cap a) start false).player 𝒟 () = (atTable (fake C cap true true) a).player 𝒟 () := by
  refine tree_abs (h := (noting (α := Prop) plan (marking C cap a) start false).host) (h' := (atTable (fake C cap true true) a).host)
    (fin := fun a _ => pure a) (fin' := (atTable (fake C cap true true) a).last) Prod.fst (fun x s => ?_) (fun _ _ => rfl) _ _
  obtain ⟨L, e⟩ : ∃ L, (notes C cap x s).via (ran plan false) = pure L := by
    unfold notes; split
    · split_ifs
      · exact ⟨_, by simp only [via_map, via_each, note, via_call, ran, Bool.false_eq_true, if_false, each_pure, map_pure]; rfl⟩
      all_goals exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  simp only [noting, marking_ran, e, pure_bind, Functor.map_map]
  exact id_map' _

/-! ## Counts -/
theorem spends_quiet {c : Call (Cell Γ) (Tag Γ) Empty ⊕ Note Γ → Bool} {p : Extract.Code (Cell Γ) (Tag Γ) Dig Nothing α} {n P}
    (h : Law.Spends (fun x => c (.inl x)) p n P) : Law.Spends c (quiet p) n P := by
  induction p generalizing n with
  | ret => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_notes {c : Call (Cell Γ) (Tag Γ) Empty ⊕ Note Γ → Bool} {j} (h : ∀ i, (c (.inr i)).toNat ≤ j) (K : 8 ≤ Γ.ρ.K) (x s) :
    Law.Calls c (notes C cap x s) (if x.isLeft then 0 else 2 ^ 16 / Γ.ρ.K * j) := by
  unfold notes; split
  · rw [if_neg (c := _ = true) (by simp)]
    split_ifs with may
    · exact Law.calls_map.2 (Law.calls_mono (Hop.calls_each fun _ => Hop.calls_call _ (h _))
        (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by omega)).2 may.1.le)))
    all_goals trivial
  · trivial
variable {C cap a} (law : ∀ z, a z ∈ (Apart.law z).support) (K : 8 ≤ Γ.ρ.K) {D : Plays Γ} {h m : ℕ}
  (hh : Law.Calls Sum.isLeft D h) (hm : Law.Calls (!·.isLeft) D m)
include K hh hm
theorem count_notes : Law.Calls Sum.isRight (D.serve (marking C cap a) start) (2 ^ 16 / Γ.ρ.K * m) := by
  simpa using calls_budget (H := marking C cap a) (c := Sum.isRight) (s := start) (fun _ => True) (fun _ => 0) (v := 0) (w := 2 ^ 16 / Γ.ρ.K * 1) (fun x s _ => Law.spends_bind.2
    (Law.spends_of_calls (calls_notes C cap (fun _ => le_rfl) K x s) le_rfl fun L j _ => Law.spends_map.2 (spends_quiet
      (Law.spends_of_calls (calls_none _) (Nat.zero_le _) fun _ _ _ => ⟨trivial, Nat.zero_le _⟩)))) hh hm trivial
omit hh hm in
theorem count_extracts : Law.Calls extracts (D.serve (marking C cap a) start) 0 := by
  refine calls_none_serve (fun x s _ => Hop.calls_add (m := 0) (by simpa using calls_notes C cap (j := 0) (fun _ => le_rfl) K x s) fun L =>
    Law.calls_map.2 (Law.calls_iff.2 (spends_quiet (Law.calls_iff.1 ?_)))) (calls_none D) _
  have e : Makes a isExtract (serving C cap (fun z s => (·, s) <$> s.1.read z) (runFake true true) x s.1) 0 := by
    obtain z | x := x
    · exact (makes_read _ z fun _ => le_rfl).map.map
    · simp only [serving]; split_ifs
      exacts [(extracts_run ..).map, .pure _]
  rwa [show (fun y : Call (Cell Γ) (Tag Γ) Empty => extracts (Sum.inl y : _ ⊕ Note Γ)) = isExtract from funext fun y => by cases y <;> rfl]
include law in
theorem count_hashes : Law.Calls hashes (D.serve (marking C cap a) start) (digestReads h m cap) := by
  refine Law.calls_mono (calls_budget (fun s => Sized s.1.1) (fun s => 4096 * (cap - s.1.1.count)) (v := 1) (w := 512) (fun x s small =>
    Law.spends_bind.2 (Law.spends_of_calls (k := 0) (by simpa using calls_notes C cap (j := 0) (fun _ => le_rfl) K x s) (Nat.zero_le _)
      fun L j l => Law.spends_map.2 (spends_quiet ?_))) hh hm fun _ _ e => by cases e) (by
        show _ + 4096 * (cap - 0) ≤ _; unfold digestReads argumentCalls; omega)
  rw [show (fun y : Call (Cell Γ) (Tag Γ) Empty => hashes (Sum.inl y : _ ⊕ Note Γ)) = isHash from funext fun y => by cases y <;> rfl]
  obtain z | x := x
  · rw [fourth_read]
    exact Law.spends_map.2 (Law.spends_of_calls (makes_read _ z (n := 1) fun _ => le_rfl) (by simp at l; omega) fun _ _ u => ⟨small, by simp at l; dsimp only; omega⟩)
  · simp only [fourth, serving]; split_ifs with may
    · obtain ⟨small', n, cost, le⟩ := hashes_run law K small may s.1.2
      rw [via_map]
      exact Law.spends_map.2 (Law.spends_of_calls cost (by simp at l; omega) fun _ _ u => ⟨small', by simp at l; dsimp only; omega⟩)
    · exact ⟨small, by simp at l; dsimp only; omega⟩
omit K hh hm

/-! ## From dropped results to stored ones -/
/-- The simulator with other values behind roots. -/
def finding (φ : Root Γ → Option (ℕ → Option Leaf)) (g : Bench Γ) : Bench Γ := { g with found := φ }
variable {φ : Root Γ → Option (ℕ → Option Leaf)} {g : Bench Γ}
theorem read_finding : (finding φ g).read = g.read := funext fun z => by cases z <;> rfl
theorem pen_finding (t) (p : Pen Γ α) : (finding φ g).pen t p = (fun r => (r.1, finding φ r.2)) <$> g.pen t p := by
  refine (serve_abs (finding φ) ?_ p g).symm
  rintro (z | ⟨z, d⟩) g <;> cases z <;> first | rfl | simp only [Functor.map_map, read_finding] 
  rw [show (finding φ g).toil = g.toil from rfl]
  split_ifs <;> rfl
theorem made_finding (r B) : (finding φ g).made r B = finding φ <$> g.made r B := by
  simp only [Bench.made, Bench.reads, read_finding, _root_.map_bind, map_pure]; rfl
theorem linked_via {P P' β β' : Type} {RP : P → Type} {RP' : P' → Type} {Out Rel : β → β' → Prop} {p : Prog P RP β} {p' : Prog P RP β'}
    (h : Linked Out Rel 0 p p') (r : (x : P) → Prog P' RP' (RP x)) : Linked Out Rel 0 (p.via r) (p'.via r) := fun _ g u => by
  rw [lawWith_via, lawWith_via]; exact h _ _ u
theorem linked_drawn {P β β' γ γ' : Type} {RP : P → Type} {Out Rel : β → β' → Prop} (q : PMF γ) (j : γ → γ') {f : γ → Prog P RP β}
    {f' : γ' → Prog P RP β'} (h : ∀ x, Linked Out Rel 0 (f x) (f' (j x))) : Linked Out Rel 0 (sample q >>= f) (sample (q.map j) >>= f') :=
  fun τ g u F F' one le => by
    rw [mean_lawWith_sample_seq, mean_lawWith_sample_seq, Common.mean_map, one_mul, add_zero]
    exact mean_mono _ fun x _ => by simpa using h x τ g u F F' one le
theorem pull_tabled (r : Root Γ) {B} (lt : B * Γ.ρ.K < 2 ^ 16) :
    ∃ f, (pull r B).via (tabled a) = f <$> each B fun b => (plan (r, B, .ofNat _ b)).code := by
  have code (p : Plan (Cell Γ) (Tag Γ) (Behind Γ)) : (p.code : Deep Γ _).via (tabled a) = p.code := by
    simp only [Plan.code, via_via, via_call]; rfl
  have one (b : Fin B) : ∃ f, ((measure r B (.ofNat _ b)).code >>= fun y => (·, y.2) <$> y.1.elim (pure none) fun z =>
      columns z.1.2 z.2 <$> apart (.inl (.degree (r.1, r.2.1, b) z.1.1)) : Deep Γ _).via (tabled a) = f <$> (plan (r, B, .ofNat _ b)).code := by
    refine ⟨fun y => (y.1.elim none fun z => columns z.1.2 z.2 (a (.inl (.degree (r.1, r.2.1, b) z.1.1))), y.2), ?_⟩
    rw [via_bind, code, plan, if_pos lt, ← bind_pure_comp]
    exact congrArg _ (funext fun ⟨y, _⟩ => by cases y <;> rfl)
  choose f e using one
  exact ⟨_, by rw [pull, via_bind, via_each]; simp only [e, each_map, via_pure, bind_pure_comp]; exact Functor.map_map ..⟩
/-- The same state but for the values behind roots, which stand exactly at the accepted roots. -/
def Stored (s : Fourth Γ × Set (Root Γ)) (t : Noted Γ × Bench Γ × Ghost Γ) : Prop :=
  s.1.1 = t.1 ∧ s.1.2.2 = t.2.2.1 ∧ ∃ φ, t.2.1 = finding φ s.1.2.1 ∧ ∀ r, r ∈ s.2 ↔ φ r ≠ none
theorem use_linked (n : Noted Γ) {x : Use Γ} (other : ∀ r B, x ≠ .accept r B) (e z f) :
    Linked (fun _ _ => False) (fun r r' => r.1 = r'.1 ∧ r.2.2 = r'.2.2.1 ∧ r'.2.1 = finding φ r.2.1) 0
      (runFake true true n x (g, e)) (runFive C n x (finding φ g, e, z, f)) := by
  cases x with
  | commit id i B v =>
    simp only [runFake, runFive, if_true, _root_.map_bind, Functor.map_map, made_finding, bind_map_left, ideal₂, Option.elim_some]
    refine linked_drawn _ _ fun root => ?_
    rw [← bind_pure_comp]
    exact linked_both _ fun _ => linked_pure (.inr ⟨rfl, rfl, rfl⟩)
  | accept r B => exact (other r B rfl).elim
  | prove id i c r =>
    simp only [runFake, runFive, Bench.opening, show (finding φ g).faked = g.faked from rfl]
    cases g.faked (id, i)
    · exact linked_pure (.inr ⟨rfl, rfl, rfl⟩)
    · refine linked_right _ fun _ _ => ?_
      dsimp only [Option.elim]
      split_ifs
      · rw [pen_finding, bind_map_left, ← bind_pure_comp]
        exact linked_both _ fun _ => linked_pure (.inr ⟨rfl, rfl, rfl⟩)
      · exact linked_pure (.inr ⟨rfl, rfl, rfl⟩)
  | verify r c o =>
    simp only [runFake, runFive, checks, Bench.reads, read_finding, ← bind_pure_comp]
    refine linked_both _ fun ok => ?_
    split_ifs with yes
    · exact linked_right _ fun _ _ => linked_right _ fun _ _ => linked_pure (.inr ⟨decide_eq_true yes, rfl, rfl⟩)
    · exact linked_pure (.inr ⟨decide_eq_false yes, rfl, rfl⟩)
theorem step_linked (x : Use Γ) {s t} (rel : Stored s t) : Linked (fun _ _ => False) (fun r r' => r.1 = r'.1 ∧ Stored r.2 r'.2) 0
    ((marking C cap a (.inr x) s).via (ran plan true)) (((five C cap).host (.inr x) t).via (tabled a)) := by
  obtain ⟨⟨n, g, e⟩, L⟩ := s
  obtain ⟨_, _, _, z, f⟩ := t
  obtain ⟨rfl, rfl, φ, rfl, seen⟩ := rel
  rw [marking_ran]
  by_cases other : ∀ r B, x ≠ .accept r B
  · have : notes C cap (.inr x) ((n, g, e), L) = pure L := by cases x <;> first | rfl | exact (other _ _ rfl).elim
    simp only [this, via_pure, pure_bind, fourth, five, world₄, serving]
    rw [← via_map]
    refine linked_via ?_ _
    split_ifs
    · rw [Functor.map_map]
      exact linked_map (use_linked n other e z f) (fun _ _ => id) fun _ _ c => ⟨c.1, rfl, c.2.1, φ, c.2.2, seen⟩
    · exact linked_pure (.inr ⟨rfl, rfl, rfl, φ, rfl, seen⟩)
  obtain ⟨r, B, rfl⟩ : ∃ r B, x = .accept r B := by simpa using other
  simp only [notes, fourth, five, world₄, serving]
  split_ifs with may new
  rotate_right
  · exact linked_pure (.inr ⟨trivial, rfl, rfl, φ, rfl, seen⟩)
  all_goals simp only [runFake, runFive, Bench.look, show (finding φ g).found = φ from rfl, via_map, via_bind, via_pure, via_sample, map_pure, _root_.map_bind,
    bind_map_left, pure_bind]
  have more (v) (r') : r' ∈ insert r L ↔ update φ r (some v) r' ≠ none := by
    by_cases c : r' = r
    · simp [c]
    · simpa [c, update_of_ne c] using seen r'
  · obtain ⟨k, pulled⟩ := pull_tabled (a := a) r may.1
    rw [show φ r = none from by_contra fun c => new.1 ((seen r).2 c)]
    simp only [Option.elim_none, if_pos new.2, via_map, pulled, via_each, note, via_call, ran, if_true, each_map, bind_map_left]
    exact linked_both _ fun _ => linked_right _ fun _ _ => linked_pure (.inr ⟨trivial, rfl, rfl, _, rfl, more _⟩)
  · rcases c : φ r with _ | v
    · simp only [Option.elim_none, if_neg fun bad => new ⟨fun old => (seen r).1 old c, bad⟩, via_pure, map_pure, pure_bind]
      refine linked_right _ fun _ _ => linked_pure (.inr ⟨trivial, rfl, rfl, update φ r (some fun _ => none), rfl, fun r' => ?_⟩)
      by_cases c : r' = r
      · simp [c]
      · simpa [c, update_of_ne c] using seen r'
    · simp only [Option.elim_some, via_pure, pure_bind]
      refine linked_right _ fun _ _ => linked_pure (.inr ⟨trivial, rfl, rfl, φ, rfl, fun r' => ?_⟩)
      rw [Set.insert_eq_of_mem ((seen r).2 (by simp [c]))]; exact seen r'
theorem chance_closed {β : Type} (p : Closed β) (E : β → Prop) :
    Extract.chance idle () (fun r => E r.1) p = (fixed (fun _ => ()) (E <$> p) True).toReal := by
  unfold Extract.chance
  rw [lawWith_still (host := idle) (a := fun _ => ()) fun _ => rfl, Hop.fixed_map, ← pr_prop, Textbook.pr_eq, Textbook.pr_eq, Textbook.avg_map,
    Textbook.avg_map]; rfl
end Measure
open Measure

theorem measured : Measured := by
  intro Γ C cap q d h m 𝒟 row caps sends
  have K := eight_le row
  have e : truly (fake C cap true true) (𝒟.shadow ()) id = (Env.random Apart.law).Pr (id <$> aside (fun _ : Cell Γ => Common.unif Dig)
      (((fake C cap true true).run (𝒟.shadow ())).via flat)) :=
    congrArg (fun k => (Env.random Apart.law).Pr (id <$> aside _ (Prog.via k _))) (funext fun x => by cases x <;> rfl)
  rw [e, deeply]
  refine root_of_tables _ (by positivity) fun a law => ?_
  rw [Hop.fixed_map, Hop.fixed_map, real_over (F := fake C cap true true) caps (Board.answers C cap _ _ _),
    simulated_over mark (F := five C cap) caps sends (Board.answers C cap _ _ _),
    ← Hop.fixed_map, ← Hop.fixed_map, ← chance_closed, ← chance_closed]
  have step := noted_root mark plan (marking_read C cap a) start caps (count_notes K (caps.2 ()).skel sends)
    (count_hashes law K (caps.2 ()).skel sends) (count_extracts K) (w := 16401 + Γ.ρ.K * 18) (fun i => by
      unfold plan; split_ifs with lt
      exacts [plain_measure _ (depth_le K lt) _, trivial]) rare still_idle () fun r => id r.1
  rw [late_eq] at step
  refine step.trans (add_le_add (Real.sqrt_le_sqrt ?_) ?_)
  · simpa using Databases.Proof.follows_holds _ _ _ _ _ _ _ _ _ _ _ mark (noting plan (marking C cap a) start true) (atTable (five C cap) a) 𝒟 _ _ _ q d h m 0
      idle () id (·.1) Stored (fun _ => False) (fun _ => False) caps sends (answers_noting plan (marking_read C cap a) _ _)
      (answers_over (Board.answers C cap _ _ _) a) still_idle ENNReal.zero_ne_top ⟨rfl, rfl, fun _ => none, rfl, fun _ => ⟨False.elim, fun c => c rfl⟩⟩
      (by
        rintro (z | x) s t hx ⟨-, -, φ, u, -⟩
        · refine (congrArg _ (marking_ran C cap a true _ s)).trans ?_
          simp only [notes, via_pure, pure_bind, fourth_read, atTable, five, world₄, serving, via_map, Functor.map_map, u, read_finding]
          exact Functor.map_map ..
        · cases hx)
      (by
        rintro (z | x) s t hx rel
        · exact (hx rfl).elim
        · exact fun τ o u => (step_linked x rel τ o u).mono (fun _ _ c => .inr (c.resolve_left id)) le_rfl le_rfl)
      (fun _ _ _ _ => linked_pure (.inl id)) (fun _ => False.elim) fun _ => False.elim
  · have : 2 ^ 16 / Γ.ρ.K * m * (16401 + Γ.ρ.K * 18) ≤ extractions m := by
      have u := Nat.div_mul_le_self (2 ^ 16) Γ.ρ.K
      have v := Nat.mul_le_mul_left (2 ^ 16 / Γ.ρ.K) K
      rw [extractions, mul_right_comm]
      refine Nat.mul_le_mul_right _ ?_
      rw [Nat.mul_add, ← Nat.mul_assoc]; omega
    rw [mul_one_div, ← Nat.cast_mul]
    gcongr
end Glaze.Game.Quantum.Argument
