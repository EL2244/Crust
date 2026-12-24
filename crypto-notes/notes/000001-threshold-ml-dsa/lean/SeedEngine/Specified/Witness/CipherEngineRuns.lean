import SeedEngine.Specified.Witness.CipherEngineForm
import SeedEngine.Specified.Witness.JoinVariants
/-! # The price of a cipher in the engine: two environments that see the blocks of a hidden seed -/
noncomputable section
namespace SeedEngine.Specified.Witness.Cipher
open Finset Function Classical Common Setting Joining Streaming
open GyreHelped.Links (Key)
open Setup.Setting (Serves Gate Look Draw hiddenSets honestPairs)
open Setup.Witness.Serving (Direct direct next_start next_join kept_store)
open Setup.Proof (Promise.next)
open Setup.Proof.Stored (empty)
open Proof.Join Proof.JoinSets
open Keyed.Proof (Ends.bind Ends.seq Ends.via Ends.map Ends.map' Named)
open Common.Prog (Calls)

/-- Parties take strings as they come. -/
def asIs : Intake G := ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩
/-- Environments that call the ideal step themselves. -/
abbrev Reader := Joint ends up (Direct up) fun _ => Unit

/-- The simulator that hands these calls on. -/
abbrev handsOn := Setup.Witness.Serving.passes up

/-- The three honest holders start and join the name zero, and holder 1 stores. -/
def entering : List (Direct up) :=
  [.inl ((1 : Fin 4), (1 : Fin 4), ()), .inl ((2 : Fin 4), (2 : Fin 4), ()), .inl ((3 : Fin 4), (3 : Fin 4), ()),
    .inr (.join (1 : Fin 4) 0), .inr (.join (2 : Fin 4) 0), .inr (.join (3 : Fin 4) 0),
    .inr (.store (1 : Fin 4) 0 fun _ _ y => Classical.choice (up.out' y))]

theorem kept_entering : (entering.foldl (fun s c => Promise.next (direct c) s) (empty up)).kept (1 : Fin 4) =
    some (⟨(1 : Fin 4), (), 0⟩, 0, fun _ _ y => Classical.choice (up.out' y)) := by
  have c (j : Fin 4) (h : j ≠ 0) : j ∉ up.corrupt := notMem_singleton.2 h
  simp only [entering, List.foldl]
  rw [next_start rfl (c 1 (by decide)) (mem_univ _), next_start (by simp) (c 2 (by decide)) (mem_univ _),
    next_start (by simp) (c 3 (by decide)) (mem_univ _),
    next_join (P := up) (m := (1 : Fin 4)) (i := (1 : Fin 4)) (τ := ()) rfl (by simp),
    next_join (P := up) (m := (2 : Fin 4)) (i := (2 : Fin 4)) (τ := ()) (by simp) (by simp),
    next_join (P := up) (m := (3 : Fin 4)) (i := (3 : Fin 4)) (τ := ()) (by simp) (by simp)]
  · refine kept_store (by simp) (by simp) rfl fun j _ h => ⟨j, ?_⟩
    have : j ≠ 0 := notMem_singleton.1 h
    fin_cases j <;> simp at this ⊢
  all_goals
    refine fun m i τ h => ⟨rfl, fun e => ?_⟩
    simp only [update_apply] at h
    split_ifs at h <;> simp_all

/-- After these messages holder 1 admits its run. -/
def admitted {α : Type} (k : Reader α) : Reader α := admitting entering (1 : Fin 4) (1 : Fin 4) k

theorem sets_plus : hiddenSets ({G.plus} : Finset G.Sets) = {.inl G.plus} := by
  ext a
  rcases a with U | b | B <;> simp [hiddenSets, honestPairs, hiddenKeys]

variable (F : up.Dg → ends.short.Fn)

/-- The calls for labels, beside the draws of the ideal step. -/
abbrev isLabel : (Y.Raw ⊕ Lab) ⊕ up.Draw → Bool := Sum.elim Sum.isRight fun _ => false
/-- The test on them. -/
def TwinBeside (b : Bool) : (c : (Y.Raw ⊕ Lab) ⊕ up.Draw) →
    (Two (Two Y.Ans fun z : Lab => ends.short.Ans z.2) (Draw.Ans up) c → Prop) → Prop
  | .inl c, φ => Twin b c φ
  | .inr _, _ => False
/-- The environment behind the code between the levels, over the ideal step and the honest parties. -/
abbrev Behind (b : Bool) (A : Reader Prop) (t : Gate G up) (u : (Unit × up.Func) × G.Real) : Prop :=
  Tests isLabel (TwinBeside b) (fun r => r.1.1) ((A.serve (gate served) t).serve (both X asIs served F Sum.getLeft? handsOn {G.plus}) u)

theorem behind_admitting {b : Bool} {k : Reader Prop} (l : List (Direct up)) (s₀ : up.Func) (r : G.Real) {v}
    (ke : (l.foldl (fun s c => Promise.next (direct c) s) s₀).kept (1 : Fin 4) = some (⟨(1 : Fin 4), (), 0⟩, v))
    (hk : ∀ s, Behind F b k (once (1 : Fin 4) (1 : Fin 4) 0) (((), s), { r with known := some fun _ => r.hid })) :
    Behind F b (admitting l (1 : Fin 4) (1 : Fin 4) k) ⟨none, fun _ => none, fun _ => False⟩ (((), s₀), r) := by
  induction l generalizing s₀ with
  | nil =>
    have e : both X asIs served F Sum.getLeft? handsOn {G.plus} (.inl (.inr (.result (1 : Fin 4)))) (((), s₀), r) =
        .ask (.inr (.inl 0)) fun hid => .ret (some (Setup.Proof.Promise.made ⟨(1 : Fin 4), (), 0⟩ v.1 hid), ((), s₀), r) := by
      show (_ <$> Prog.via _ (Setup.Setting.step (.inl (.look (.result (1 : Fin 4)))) s₀ >>= _)) = _
      simp only [Setup.Setting.step, show s₀.kept (1 : Fin 4) = _ from ke]
      rfl
    show Tests _ _ _ (both X asIs served F Sum.getLeft? handsOn {G.plus} (.inl (.inr (.result (1 : Fin 4)))) (((), s₀), r) >>= _)
    rw [e]
    intro hid
    show Tests _ _ _ (Prog.serve _ ((@ite (Between ends up _ _ _) _ (_) _ _) >>= _) _)
    rw [if_pos ⟨rfl, trivial, .inr ⟨rfl, id⟩⟩]
    exact hk s₀
  | cons c l ih =>
    have e : both X asIs served F Sum.getLeft? handsOn {G.plus} (.inl (.inl c)) (((), s₀), r) =
        pure ((), ((), Promise.next (direct c) s₀), r) := by rcases c with c | _ | _ <;> rfl
    show Tests _ _ _ (both X asIs served F Sum.getLeft? handsOn {G.plus} (.inl (.inl c)) (((), s₀), r) >>= _)
    rw [e]
    exact ih _ ke

theorem tests_revealed {b : Bool} {k : Reader Prop} (hk : ∀ s, Behind F b k (once (1 : Fin 4) (1 : Fin 4) 0)
      (((), s), { Real.first (Classical.arbitrary _) with known := some fun _ => Classical.arbitrary _ })) :
    Tests Sum.isRight (Twin b) id (revealed served X asIs F Sum.getLeft? handsOn {G.plus} (admitted k)) := by
  rw [Proof.JoinSets.revealed_eq]
  intro s
  refine Tests.map _ (Tests.serve (lab := isLabel) (good := TwinBeside b) (out := id) ?_ ?_ (Tests.map _ ?_) _)
  · rintro ((y | z) | w) t h
    · exact (Calls.call_zero rfl _).map
    · exact absurd rfl h
    · exact Setup.Proof.calls_fetch (Draw.law up) w t _
  · rintro ((y | z) | w) t φ h g
    · cases h
    · exact ⟨.inr z, rfl, (·, t), rfl, g⟩
    · cases h
  · rw [gated, serve_map]
    exact Tests.map _ (behind_admitting F entering _ _ kept_entering hk)

theorem has_plus : Has (G := G) (1 : Fin 4) (.inl G.plus) := notMem_singleton.2 (by decide)
theorem once_one : (once (E := G) (P := up) (1 : Fin 4) (1 : Fin 4) 0).runs (1 : Fin 4) = some (1 : Fin 4) := by
  simp [Setup.Proof.Feed.admitted]
theorem request_plus (s j m l) (h : ends.short.keyOf l = .inl G.plus) : request served F {G.plus} s j m l =
    .ask (.inl (.inr ((s.name m).getD (Classical.arbitrary _), l))) .ret := if_pos (by rw [h, sets_plus]; exact mem_singleton_self _)

/-! ## A stream of another step -/

/-- Holder 1 reads the stream of the hidden seed under the label of another step. The event is that its two blocks are equal. -/
def readsTwin : Reader Prop := .ask (.inr (.stream (1 : Fin 4) (.inl G.plus) ())) fun v : Option (ends.long.Out ()) => .ret (∃ w ∈ v, twin w.2)

theorem behind_reads (u) : Behind F false readsTwin (once (1 : Fin 4) (1 : Fin 4) 0) u := by
  have e : gate (RB := fun _ : Direct up => Unit) served (.inr (.stream (1 : Fin 4) (.inl G.plus) ())) (once (1 : Fin 4) (1 : Fin 4) 0) =
      .ask (.inr (.stream (1 : Fin 4) (1 : Fin 4) (.inl G.plus) ())) fun r => .ret (some r, once (1 : Fin 4) (1 : Fin 4) 0) := by
    simp only [gate, once_one]
    exact if_pos has_plus
  show Tests _ _ _ (Prog.serve _ (gate served _ _ >>= _) _)
  rw [e]
  show Tests _ _ _ ((_ <$> (_ <$> (request served F {G.plus} u.1.2 (1 : Fin 4) (1 : Fin 4) (.inr (.inl G.plus, ())) >>= _))) >>= _)
  rw [request_plus F _ _ _ _ rfl]
  exact Tests.last rfl _ ⟨rfl, rfl, fun v => propext ⟨fun ⟨_, a, b⟩ => by cases a; exact b, fun b => ⟨_, rfl, b⟩⟩⟩

/-! ## A call for time -/

/-- Holder 1 draws a salt and starts, and the environment asks what time shows of the stream of the hidden seed. The event is that the two blocks that show are equal. -/
def clocksTwin : Reader Prop :=
  .ask (.inr (.draw (1 : Fin 4) fun _ => ())) fun a : Option G.Dg => .ask (.inr (.run (.start (1 : Fin 4) (fun _ => a.getD 0) ())))
    fun o : Option (G.Dg × (G.H → G.Mac)) => .ask (.inr (.clock (1 : Fin 4) 1 (.seed ((o.map Prod.fst).getD 0) G.plus)))
      fun v : Option Key => .ret (∃ w ∈ v, twin w)

theorem request_other (s j m l) (h : ends.short.keyOf l ≠ .inl G.plus) : (request served F {G.plus} s j m l).Calls isLabel 0 := by
  rw [request, if_neg (by rw [sets_plus]; simpa using h)]
  exact (Setup.Proof.Gated.calls_fromRun served F (k := 0) (fun _ => Setup.Proof.Sets.calls_draws _ _ 0)
    (fun _ _ _ => Setup.Proof.Sets.calls_draws _ _ 0) ..).mono (by simp)

theorem quiet_step (d : Down ends up) (u : (Unit × up.Func) × G.Real)
    (h : (code X asIs d u.2).Calls (Sum.elim (fun _ => false) fun y => ends.short.keyOf y.2 = .inl G.plus) 0) :
    (both (RB := fun _ : Direct up => Unit) X asIs served F Sum.getLeft? handsOn {G.plus} (.inr d) u).Calls isLabel 0 := by
  refine Calls.map (calls_parties X asIs (o := isLabel) (k := 1) (n := 0) (fun z => ?_) (fun j m l => ?_) h)
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  by_cases e : ends.short.keyOf l = .inl G.plus
  · rw [request_plus F _ _ _ _ e]
    exact Setup.Proof.calls_ask (k := id) _ (by simp [e])
  · exact (request_other F _ _ _ _ e).mono (Nat.zero_le _)

theorem behind_clocks (s : up.Func) : Behind F true clocksTwin (once (1 : Fin 4) (1 : Fin 4) 0)
    (((), s), { Real.first (Classical.arbitrary _) with known := some fun _ => Classical.arbitrary _ }) := by
  have e : gate (RB := fun _ : Direct up => Unit) served (.inr (.draw (1 : Fin 4) fun _ => ())) (once (1 : Fin 4) (1 : Fin 4) 0) =
      .ask (.inr (.draw (1 : Fin 4) ())) fun r => .ret (r, once (1 : Fin 4) (1 : Fin 4) 0) := by
    simp only [gate, once_one, Option.isSome_some, if_true]
    rfl
  show Tests _ _ _ (Prog.serve _ (gate served _ _ >>= _) _)
  rw [e]
  refine Tests.bind (p := both X asIs served F Sum.getLeft? handsOn {G.plus} (.inr (.draw (1 : Fin 4) ())) _)
    (Z := fun r => ∃ a, r.1 = some a ∧ r.2.2.salt (1 : Fin 4) = some a ∧ r.2.2.count (1 : Fin 4) = 1 ∧ Named ∅ r.2.2)
    (quiet_step F _ _ (code_asks X asIs (o' := fun _ => true) (fun _ _ _ _ => rfl) nofun nofun nofun)) ?_ ?_
  · refine Ends.map' (P := fun r => ∃ a, r.1 = some a ∧ r.2.salt (1 : Fin 4) = some a ∧ r.2.count (1 : Fin 4) = 1 ∧ Named ∅ r.2) ?_ fun _ => id
    rw [parties, salted, if_pos ⟨by decide, rfl⟩]
    exact fun _ a => ⟨a, rfl, by simp, by simp [Real.first], And.intro (fun _ _ _ h => by rcases h with h | h <;> cases h) fun _ _ _ h => by cases h⟩
  rintro ⟨_, u⟩ ⟨a, rfl, h₁, h₂, h₃⟩
  refine Tests.bind (p := both X asIs served F Sum.getLeft? handsOn {G.plus} (.inr (.run (.start (1 : Fin 4) (fun _ => a) ()) _)) u)
    (Z := fun r => ∃ o, r.1 = some o ∧ realStage r.2.2 (1 : Fin 4) 1 = some ⟨program, o.1, o.1⟩)
    (quiet_step F _ _ (code_asks X asIs (o' := fun y => ∃ n U, y.2.2 = .seed n U ∧ n ∉ (∅ : Finset G.Dg)) (fun j p w h => ?_) ?_ nofun nofun)) ?_ ?_
  · have k : w.key = .inl G.plus := of_decide_eq_true h
    cases w <;> cases k
    exact decide_eq_true ⟨_, _, rfl, notMem_empty _⟩
  · intro c' r e _
    obtain rfl : c' = .start (1 : Fin 4) (fun _ => a) () := (Down.run.inj e).1.symm
    exact (Keyed.Proof.asks_named (X := X) h₃ (.start (1 : Fin 4) (fun _ => a) ())).of_le fun x => by cases x <;> simp
  · refine Ends.map' (P := fun r => ∃ o, r.1 = some o ∧ realStage r.2 (1 : Fin 4) 1 = some ⟨program, o.1, o.1⟩) ?_ fun _ => id
    refine Ends.via (c := asks X (.start (1 : Fin 4) (fun _ => a) ()) u.2) ?_ _
    have hy : X.parse (fun _ => a) = some ⟨program, fun _ => a, fun _ c => c.elim⟩ := rfl
    simp only [asks]
    refine Ends.bind (P := fun o => ∃ a, o.1 = some a ∧ realStage o.2 (1 : Fin 4) 1 = some ⟨program, a.1, a.1⟩) (Ends.via ?_ _) ?_
    · simp only [engine, hy]
      rw [if_pos ⟨mem_univ _, h₁, trivial, fun _ l => l.elim, fun _ c => c.elim, fun _ c => c.elim⟩]
      exact Ends.seq _ fun rid => ⟨_, rfl, by simp [realStage, put, View.now, show u.2.count (1 : Fin 4) = 1 from h₂]⟩
    · rintro ⟨_, s'⟩ ⟨⟨rid, m⟩, rfl, st⟩
      simp only [hy]
      exact Ends.seq _ fun _ => ⟨_, rfl, st⟩
  rintro ⟨_, w⟩ ⟨o, rfl, st⟩
  have due : Stage.Due ⟨program, o.1, o.1⟩ (1 : Fin 4) (.seed o.1 G.plus) := ⟨has_plus, rfl⟩
  show Tests _ _ _ ((_ <$> (_ <$> clocked ends (realStage w.2 (1 : Fin 4) 1) (1 : Fin 4) (.seed o.1 G.plus) (stream ends _ _ _ (.inl (.seed o.1 G.plus))))) >>= _)
  rw [show realStage w.2 (1 : Fin 4) 1 = _ from st, clocked, if_pos due, stream, once_one, Option.elim, request_plus F _ _ _ _ rfl]
  exact Tests.last rfl _ ⟨rfl, rfl, fun v => propext ⟨fun ⟨_, a, b⟩ => by cases a; exact b, fun b => ⟨_, rfl, b⟩⟩⟩

end SeedEngine.Specified.Witness.Cipher
