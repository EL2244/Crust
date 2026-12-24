import SeedEngine.Specified.Witness.RealTuplesRun
import SeedEngine.Specified.Witness.RealTuplesIdeal
import SeedEngine.Specified.Proof.ClockTools
import SeedEngine.Keyed.Proof.Local
import SeedEngine.Keyed.Proof.KeepsCount
/-! # The engine as specified: control on streams that run out

A party of the specification finds zeros in the place of the tuple. A program that reads the tuple, whatever the stream holds, meets
all rules of the plain engine. On the specified engine its weights are zero, and a false reply passes. -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Setting Streaming SeedEngine.Witness Proof.Promise
open Keyed (answering)
open Keyed.Proof (Ends.map' Ends.mono entries Veiled)
set_option linter.unusedSectionVars false

/-- The claim `RealizesUnkeyed` with no premise on streams that run out, and with no price for them. -/
def RealizesTuples : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (M : G.Program → G.Matching)
  (C : Finset G.Sets) (z : Sizes), G.Ok → X.Ok M → 1 ≤ z.k → (∀ c ∈ X.used, z.k ≤ residues (G.ring c).Λ) →
  (z.link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) → S.long.Reads X z.δ z.apart → S.Timed X z.δ z.apart →
  (∀ l, (S.reach l).keys ≤ z.most) → G.plus ∈ C → z.η = 0 → ∀ (I : Intake G) (F : S.short.Fn) (α : Type) (A : S.Holder α) (N : Counts) (p m : ℕ), Keeps A N p m →
    statDist (keyed X I C F (hiddenKeys C) A) (ideal X I C F M A) ≤ price Y X z N p m

section General
variable {G : Setting} [G.Chosen] {α β : Type}

variable (G) in
/-- One key and one page for the first coin, and as many fresh bytes as a digest has. -/
@[reducible] def realHashing : Hashing G where
  Page := G.Tail
  No := Unit
  first := ⟨1, fun _ => 1, fun _ => ⟨fun _ => (), fun _ _ _ => Subsingleton.elim _ _⟩⟩
  join := ⟨fun w => w 0 0, fun t _ _ => t, fun w => by
    funext k p
    rw [Subsingleton.elim k 0, Subsingleton.elim p 0], fun _ => rfl⟩
  Fresh := G.Dg
  Beside := Unit

variable (G) in
/-- Streams with no pages, which are the values themselves. -/
@[reducible] def realStreaming : Streaming (realHashing G) where
  Key := Unit
  Other := Unit
  reach _ := ⟨0, Fin.elim0, fun k => k.elim0⟩
  Plain
    | .inl u => Use.Ans G u
    | .inr _ => Unit
  plain
    | .inl u => Use.fin G u
    | .inr _ => inferInstance
  plain'
    | .inl u => Use.some G u
    | .inr _ => inferInstance
  read _ _ a := a.2
  seeds _ h := absurd rfl h

/-- These streams give exactly uniform values, and all programs read them alike. -/
theorem real_reading (X : G.Profile) (P : G.Program) : (realStreaming G).long.Reads X 0 0 := by
  refine ⟨le_rfl, fun x y _ u => (statDist_eq_zero.2 (ext_mean fun φ => ?_)).le, .inr ⟨P, fun _ _ _ => rfl⟩⟩
  rw [mean_map]
  refine (mean_unif_prod _).trans ((mean_congr _ fun _ _ => ?_).trans (mean_const _ _))
  exact congrArg (mean · φ) (by congr)

/-- Results of a sequence of two programs. -/
theorem real_leaves_bind {Q : Type} {R : Q → Type} {E : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} :
    Common.Leaves E (p >>= f) ↔ Common.Leaves (fun a => Common.Leaves E (f a)) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact forall_congr' fun b => ih b
  | ask x k ih => exact forall_congr' fun b => ih b

/-- Runs from a table that holds a whole function are runs under this function. -/
theorem real_ends (f : (z : G.Hash) → Hash.Ans G z) {p : Prog G.Hash (Hash.Ans G) α} {Q : α → Tb G → Prop}
    (h : Ends p (fun z => some (f z)) Q) : Common.Leaves (fun a => Q a fun z => some (f z)) (realFixed f p) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ih _ (h (f z) _ rfl (Grows.refl _))

/-- The same for an environment. -/
theorem real_runs_fixed (f : (z : G.Hash) → Hash.Ans G z) {eng : Engine G} {B : Prog G.Call (Call.Ans G) Prop} {s : G.Real}
    (h : Runs eng B s (fun z => some (f z)) fun a _ _ => a) : Common.Leaves id (realFixed f (Prod.fst <$> B.serve eng s)) := by
  induction B using Prog.induction_do generalizing s with
  | hp a => exact h
  | hs γ l k ih => exact fun b => ih b (h b)
  | hc c k ih =>
    simp only [realFixed, serve_seq, serve_call, map_bind, via_bind]
    exact real_leaves_bind.2 (Ends.mono (real_ends f h) fun r e => ih r.1 e)

variable (f : (z : (realHashing G).Raw) → (realHashing G).Ans z)

/-- The answers of the plain hash that a function on the calls of the specification gives. -/
def realTyped : (z : G.Hash) → Hash.Ans G z
  | .name x => f (.inl x)
  | .chain r g e => ((f (.inr (.chain r g e))).1, 0, (f (.inr (.chain r g e))).2)
  | .coin rid false o => (0, f (.inr (.page (f (.inr (.first rid o)) 0) ())))
  | .coin rid true o => (0, f (.inr (.second rid o)))
  | .link g j i h b => f (.inr (.link g j i h b))

variable (X : G.Profile) (C : Finset G.Sets) (F : (realStreaming G).short.Fn) (r : (realStreaming G).short.Streams)
  (k : (realStreaming G).short.Named)

/-- The values that honest parties read. -/
def realValues (_ : G.Program) : G.Answers := fun u => if u.key ∈ hiddenKeys C then (r (.inl u)).2 else (k.at F (.inl u)).2

/-- A step of the specified parties under fixed functions is a step in query form. -/
theorem real_step (c : G.Call) (h₁ : ∀ t, c ≠ .fix t) (h₂ : ∀ i, c ≠ .draw i) (s : G.Real) :
    realFixed f ((opened X (realAsIs G) C F (.run c) (s, some k)).via (answering r)) =
      (fun o => (o.1, o.2, some k)) <$> realFixed (realTyped f) ((asks X c s).via (give (realValues C F r k))) := by
  have tk : taking X (realAsIs G) c s = asks X c s := by
    cases c with
    | reply i n e y =>
      simp only [taking]
      split <;> rfl
    | _ => rfl
  have op : opened X (realAsIs G) C F (.run c) (s, some k) = (fun o => (o.1, o.2, some k)) <$>
      step X (realAsIs G) (realStreaming G) (fun z => call (R := Two (realHashing G).Ans (realStreaming G).short.Ans) (.inl z))
        (fun _ l => if (realStreaming G).short.keyOf l ∈ hiddenKeys C then
          call (R := Two (realHashing G).Ans (realStreaming G).short.Ans) (.inr l) else pure (k.at F l)) c s := by
    cases c <;> first | rfl | exact absurd rfl (h₁ _) | exact absurd rfl (h₂ _)
  rw [op, step, tk]
  simp only [realFixed, via_map, via_via]
  congr 2
  funext q
  rcases q with z | ⟨j, P, u⟩
  · rcases z with x | ⟨a, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> rfl
  · by_cases e : u.key ∈ hiddenKeys C
    · have e' : (realStreaming G).short.keyOf (.inl u) ∈ hiddenKeys C := e
      simp only [stream, give, realValues, if_pos e, if_pos e']
      rfl
    · have e' : (realStreaming G).short.keyOf (.inl u) ∉ hiddenKeys C := e
      simp only [stream, give, realValues, if_neg e, if_neg e']
      rfl

/-- The call names streams. -/
def realIsFix : G.Call → Bool
  | .fix _ => true
  | _ => false

/-- A program that names no streams is not changed by other names. -/
theorem real_naming {B : Prog G.Call (Call.Ans G) α} (hB : B.Calls realIsFix 0) (kn) : B.via (naming kn) = B := by
  induction B using Prog.induction_do with
  | hp a => rfl
  | hs γ l g ih => simp only [via_bind, via_sample, fun b => ih b (hB b)]
  | hc c g ih =>
    have e : naming kn c = call c := by cases c <;> first | rfl | exact absurd hB.1 (by simp [realIsFix])
    simp only [via_bind, via_call, e, fun b => ih b ((hB.2 b).mono (Nat.sub_le _ _))]

/-- An event that is sure for the parties in query form is sure for the specified parties, once keys are named. -/
theorem real_carry {B : Prog G.Call (Call.Ans G) Prop} (hB : B.Calls realIsFix 0) (s : G.Real)
    (h : Common.Leaves id (realFixed (realTyped f) ((Prod.fst <$> B.serve (asks X) s).via (give (realValues C F r k))))) :
    Common.Leaves id (realFixed f ((Prod.fst <$> (B.via (realLift k ())).serve (opened X (realAsIs G) C F) (s, some k)).via
      (answering r))) := by
  induction B using Prog.induction_do generalizing s with
  | hp a => exact h
  | hs γ l g ih => exact fun b => ih b (hB b) s (h b)
  | hc c g ih =>
    have h₁ : ∀ t, c ≠ .fix t := fun t e => by subst e; exact absurd hB.1 (by simp [realIsFix])
    have hg (a) : (g a).Calls realIsFix 0 := (hB.2 a).mono (Nat.sub_le _ _)
    simp only [realFixed, serve_seq, serve_call, map_bind, via_bind, via_call] at h ⊢
    rw [real_leaves_bind] at h ⊢
    by_cases h₂ : ∃ i, c = .draw i
    · obtain ⟨i, rfl⟩ := h₂
      simp only [realLift, serve_call, opened, salted, asks, hashOnly, engine] at h ⊢
      split_ifs at h ⊢
      · exact fun b => ih _ (hg _) _ (h _)
      · exact ih _ (hg _) _ h
    · have e : realLift k () c = call (R := Act.Ans) (.run c) := by
        cases c <;> first | rfl | exact absurd rfl (h₁ _) | exact absurd ⟨_, rfl⟩ h₂
      have st := real_step f X C F r k c h₁ (fun i e => h₂ ⟨i, e⟩) s
      simp only [realFixed] at st
      rw [e, serve_call, st]
      exact Ends.map' h fun a ha => ih _ (hg _) _ ha

/-- The same from the first state, for an environment that names the keys first, with the engine on tables in place of the query form. -/
theorem real_carry_first (hX : X.Shaped) {B : Prog G.Call (Call.Ans G) Prop} (hB : B.Calls realIsFix 0) (P : G.Program) (kn)
    (h : Common.Leaves id (realFixed (realTyped f) (Prod.fst <$> (call (Call.fix fun P => (realValues C F r k P).table) >>= fun _ => B).serve
      (engine X) (.first (realValues C F r k P).table)))) :
    Common.Leaves id (realFixed f ((exposed X (realAsIs G) C F ((call (Call.fix kn) >>= fun _ => B).via (realLift k ()))).via
      (answering r))) := by
  have same := Keyed.Proof.agrees G X hX (realValues C F r k) (realValues C F r k P) (fun _ _ _ => rfl) (Classical.arbitrary _) Prop
    (call (Call.fix fun _ => Classical.arbitrary _) >>= fun _ => B)
  rw [via_bind, via_call, real_naming hB] at same
  exact real_carry f X C F r k hB _ ((congrArg (fun p => Common.Leaves id (realFixed (realTyped f) p)) same).mpr h)
end General

open SeedEngine.Witness.Small
open NoRow (D X square none₀)

/-- The known streams are zero. -/
def realZeros : (realStreaming D).short.Named := fun _ => .inr fun
  | .inl u => (finZeroElim, entries none₀ u)
  | .inr _ => (finZeroElim, ())

/-- The environment of the control. -/
def realCheat : (realStreaming D).Holder Prop := (realAttack fun _ => none₀).via (realLift realZeros ())

/-- The event is sure on the specified engine. -/
theorem real_cheat_sure (F : (realStreaming D).short.Fn) :
    keyed X (realAsIs D) {D.plus} F (hiddenKeys {D.plus}) realCheat True = 1 := by
  rw [keyed, ← mean_ind_true, mean_bind]
  refine (mean_congr _ fun κ _ => ?_).trans (mean_const _ _)
  rw [mean_bind]
  refine (mean_congr _ fun r₀ _ => ?_).trans (mean_const _ _)
  rw [mean_ind_true]
  generalize (fun l => if (realStreaming D).short.keyOf l ∈ hiddenKeys {D.plus} then r₀ l
    else F (κ ((realStreaming D).short.keyOf l)) l) = r
  have : ∀ z, Nonempty ((realHashing D).Ans z) := fun z => by cases z <;> infer_instance
  refine real_sure _ fun f => ?_
  let t := realValues {D.plus} F r realZeros
  have mix : (t square).table.mix (t square).table = (t square).table.mix none₀ := by
    refine Keyed.Proof.tableEquiv.symm.injective (funext fun u => ?_)
    refine (Keyed.Proof.entries_mix _ _ u).trans (Eq.trans ?_ (Keyed.Proof.entries_mix _ _ u).symm)
    split_ifs with v
    · rfl
    · rw [Keyed.Proof.entries_table]
      refine if_neg fun h => v ?_
      rcases e : u.key with U | a | B <;> rw [e] at h <;> simp only [hiddenKeys, mem_filter, mem_univ, true_and] at h
      exacts [mem_singleton.1 h, h.1, h.1]
  have run := real_runs_fixed (realTyped f) (real_runs (t square).table (fun P => (t P).table) mix
    (T := fun z => some (realTyped f z)) fun _ _ _ => ⟨_, rfl, rfl⟩)
  have rest : realRest.Calls realIsFix 0 := by
    iterate 16 refine ⟨le_rfl, fun _ => ?_⟩
    trivial
  exact real_carry_first f X {D.plus} F r realZeros (Keyed.Proof.shaped_of_ok NoRow.profile_ok) rest square _ run

/-- The event never comes in the ideal world. -/
theorem real_cheat_never (C : Finset D.Sets) (F : (realStreaming D).short.Fn) :
    ideal X (realAsIs D) C F NoRow.matching realCheat True = 0 := by
  rw [realCheat, real_ideal_use, ← mean_ind_true, mean_bind]
  refine (mean_congr _ fun τ _ => ?_).trans (mean_const _ _)
  rw [mean_bind]
  refine (mean_congr _ fun g _ => ?_).trans (mean_const _ _)
  rw [mean_ind_true]
  exact never (real_always (realTables τ C F g realZeros)) _

/-- The numbers in the bound, with no share for streams that run out. -/
def realSizes : Sizes := ⟨q, 0, 0, 0, 0, 0⟩

/-- The counts, and the price at them. -/
theorem real_cheat_small : Keeps realCheat ⟨40, 40, 40, 40, 40⟩ 40 40 ∧
    price (realHashing D) X realSizes ⟨40, 40, 40, 40, 40⟩ 40 40 < 1 / 2 := by
  have calls : (realAttack fun _ => none₀).Calls (fun _ => true) 40 := by
    iterate 17 refine ⟨by dsimp only; decide, fun _ => ?_⟩
    trivial
  have all : realCheat.Calls (fun _ => true) 40 :=
    Keyed.Proof.calls_via_one (o := fun _ => true) (fun c => by cases c <;> exact .call_one _) calls
  refine ⟨⟨⟨all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl,
    by simpa using Few.of_calls (fun _ _ _ => rfl) all ∅⟩, all.of_le fun _ _ => rfl, all.of_le fun _ _ => rfl⟩, ?_⟩
  simp only [price, realSizes, readCost, bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg,
    ZMod.card, parts]
  rw [show residues (D.ring (.odd ())).Λ = q from residues_Z]
  norm_num

/-- **Control: the premise on streams that run out is needed.** The program reads the tuple and meets all rules. All premises of
`RealizesUnkeyed` but this one hold, and the price with no share for such streams is under one half. The event is sure on the specified
engine and never comes in its ideal world. -/
theorem real_tuples_control (F : (realStreaming D).short.Fn) : D.Ok ∧ X.Ok NoRow.matching ∧
    ((∀ c ∈ X.used, q ≤ residues (D.ring c).Λ) ∧ (∀ x y, X.parse x = some y → ¬ y.prog.Linked) ∧
      ∀ l, ((realStreaming D).reach l).keys ≤ 0) ∧ ((realStreaming D).long.Reads X 0 0 ∧ (realStreaming D).Timed X 0 0) ∧
    ¬ Suffices X 0 ∧ Keeps realCheat ⟨40, 40, 40, 40, 40⟩ 40 40 ∧
    price (realHashing D) X realSizes ⟨40, 40, 40, 40, 40⟩ 40 40 < 1 / 2 ∧
    keyed X (realAsIs D) {D.plus} F (hiddenKeys {D.plus}) realCheat True = 1 ∧
    ideal X (realAsIs D) {D.plus} F NoRow.matching realCheat True = 0 := by
  refine ⟨NoRow.ok, NoRow.profile_ok, ⟨fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge,
    fun x y e => by obtain rfl := Option.some.inj e; exact NoRow.not_linked, fun _ => le_rfl⟩,
    ⟨real_reading X square, Specified.Proof.timed_of_const (real_reading X square) _ fun _ _ _ => rfl⟩, fun ⟨short, hs, h⟩ => ?_, real_cheat_small.1, real_cheat_small.2,
    real_cheat_sure F, real_cheat_never _ F⟩
  have none : () ∉ short := fun m => by
    have : (0 : ℝ) < #short := by exact_mod_cast card_pos.2 ⟨_, m⟩
    rw [zero_mul] at hs
    exact hs.not_gt this
  have := (h ⟨false, fun _ => default, default, default⟩ _ rfl () none).1 1 1
  exact one_ne_zero (α := Z) (congrArg (fun c : D.Coins => (c (.odd ())).2) this)

/-- **The claim fails without this premise.** -/
theorem real_tuples_fails : ¬ RealizesTuples := fun k => by
  obtain ⟨ok, hX, ⟨rings, free, most⟩, rd, -, keeps, lt, re, id⟩ := real_tuples_control fun _ l => ((realStreaming D).short.some l).some
  have a := k D _ (realStreaming D) X NoRow.matching {D.plus} realSizes ok hX (by decide) rings
    (.inr free) rd.1 rd.2 most (mem_singleton_self _) rfl
    (realAsIs D) (fun _ l => ((realStreaming D).short.some l).some) _ realCheat _ _ _ keeps
  have c := ((abs_apply_sub_le _ _ True).trans a).trans_lt lt
  rw [re, id] at c
  norm_num at c

end SeedEngine.Specified.Witness
