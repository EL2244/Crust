import ExactSeeds.SlotBatch.Proof.Joined.GuessTools
/-! # The simulator of the engine: its calls of the chain, and its draw of the first coin -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Guess
open Classical Function Common SeedEngine.Setting
open SeedEngine (parts)
open Common.Prog.Calls hiding none
open scoped ENNReal

variable {G : SeedEngine.Setting} [G.Chosen]
/-- A call of the chain. -/
def chains : G.Hash → Bool | .chain .. => true | _ => false
def advChains : G.Adv → Bool | .hash z => chains z | _ => false
def bothChains : G.Both → Bool | .inr c => advChains c | _ => false

section Steps
variable {Q : Type} {R : Q → Type} {o : Q → Bool} {ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)}
theorem grow_calls (ha : ∀ z, (ask z).Calls o (chains z).toNat) (g : G.Dg) (j : G.H)
    {part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)} (hp : ∀ i z, (part i z).Calls o 0) (n : ℕ) :
    (grow ask g j part n).Calls o 0 := by
  induction n with
  | zero => exact pure _ _
  | succ n ih => exact bind_le ih (fun _ => bind (hp _ _) fun _ => bind (ha (.link ..)) fun _ => pure _ 0) le_rfl
theorem trees_calls (ha : ∀ z, (ask z).Calls o (chains z).toNat) (P : G.Program) (g : G.Dg) (m : G.Msg) (l : List G.H) :
    (trees ask P g m l).Calls o 0 := by
  induction l with
  | nil => exact pure _ _
  | cons j l ih => exact bind_le (grow_calls ha g j (fun _ _ => pure _ _) _) (fun _ => bind ih fun _ => pure _ 0) le_rfl
theorem advance_calls (ha : ∀ z, (ask z).Calls o (chains z).toNat) (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View)
    (sent : G.Msg) (e : G.Str) : (advance ask X P j v sent e).Calls o 1 := by
  unfold advance
  dsimp only
  split
  · exact pure _ _
  · refine ite (pure _ _) (bind_le (a := 1) (b := 0) (ha (.chain ..)) (fun _ => ?_) le_rfl)
    have last (o' : G.Expansion) (f : (G.H → ℕ → G.K.Λ) → Option G.View) (c : Prop) [Decidable c] (m : G.Msg) :
        (if c then trees ask P v.now m P.dealers.toList >>= fun z => Pure.pure (f z)
          else Pure.pure 0 >>= fun z => Pure.pure (f z) : Prog Q R _).Calls o 0 :=
      ite (bind_le (trees_calls ha ..) (fun _ => pure _ 0) le_rfl) (pure _ _)
    refine ite (bind_le (a := 0) (ha (.coin ..)).map (fun x => last x _ _ _) le_rfl) (ite ?_ ?_)
    · exact bind_le (a := 0) (ha (.coin ..)).map (fun x => last x _ _ _) le_rfl
    · exact last 0 _ _ _
theorem advance_rid (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    Leaves (fun y => ∀ v' ∈ y, v'.rid = v.rid) (advance ask X P j v sent e) := by
  unfold advance
  dsimp only
  split
  · exact leaves_pure (by simp)
  · split
    · exact leaves_pure (by simp)
    · have fin (c : Prop) [Decidable c] (l : List (G.Step × G.Dg)) :
          ∀ v' ∈ (if c then none else some ⟨v.rid, l⟩ : Option G.View), v'.rid = v.rid := by
        intro v' hv; split at hv <;> simp at hv; rw [← hv]
      have two {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : Leaves P p) (h' : Leaves P p') :
          Leaves P (if c then p else p') := by split <;> assumption
      exact leaves_any fun _ => two
        (leaves_any fun _ => two (leaves_any fun _ => leaves_pure (fin _ _)) (leaves_any fun _ => leaves_pure (fin _ _))) (two
        (leaves_any fun _ => two (leaves_any fun _ => leaves_pure (fin _ _)) (leaves_any fun _ => leaves_pure (fin _ _)))
        (leaves_any fun _ => two (leaves_any fun _ => leaves_pure (fin _ _)) (leaves_any fun _ => leaves_pure (fin _ _))))
end Steps

theorem hash_calls (z : G.Hash) : (Common.call (Adv.hash z) : G.Acts _).Calls advChains (chains z).toNat := call _
theorem quiet {c : G.Adv} (h : advChains c = false) : (Common.call c : G.Acts _).Calls advChains 0 := call_zero h 0

theorem follows_calls (P : G.Program) (v : G.View) (T : G.Track) : (follows P v T).Calls advChains 0 := by
  unfold follows
  dsimp only
  have last (c : Prop) [Decidable c] (a b : G.Track) (e : G.Replies) :
      (if c then Common.call (Adv.name v.rid e) >>= fun _ => Pure.pure a else Pure.pure b : G.Acts _).Calls advChains 0 :=
    ite (bind_le (quiet rfl) (fun _ => pure _ 0) le_rfl) (pure _ _)
  exact ite (bind_le (quiet rfl) (fun _ => sample_bind fun _ => last ..) le_rfl) (last ..)
theorem follows_coin (P : G.Program) (v : G.View) (T : G.Track) :
    Leaves (fun T' => T'.record (.coin false) = T.record (.coin false)) (follows P v T) := by
  unfold follows
  dsimp only
  have last (c : Prop) [Decidable c] (a b : G.Track) (e : G.Replies) (ha : a.record (.coin false) = T.record (.coin false))
      (hb : b.record (.coin false) = T.record (.coin false)) : Leaves (fun T' => T'.record (.coin false) = T.record (.coin false))
      (if c then Common.call (Adv.name v.rid e) >>= fun _ => Pure.pure a else Pure.pure b : G.Acts _) := by
    split
    exacts [leaves_any fun _ => ha, hb]
  split
  · exact leaves_any fun _ => leaves_any fun _ => last _ _ _ _ rfl rfl
  · refine last _ _ _ _ ?_ ?_ <;> split <;> rfl
theorem spoils_calls (D : G.Draw) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    (SeedEngine.Setting.spoilsBy D P t rid T).Calls advChains 0 := by
  unfold SeedEngine.Setting.spoilsBy
  refine ite (bind_le (b := 0) (quiet rfl) (fun y => ?_) le_rfl) (pure _ _)
  split
  · exact pure _ _
  · split
    exacts [(sample _ _).map, pure _ _]
theorem spoils_coin (D : G.Draw) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    Leaves (fun T' => T'.record = T.record) (SeedEngine.Setting.spoilsBy D P t rid T) := by
  unfold SeedEngine.Setting.spoilsBy
  split
  · refine leaves_any fun y => ?_
    split
    · exact leaves_pure rfl
    · split
      exacts [leaves_map (leaves_all (fun _ => rfl) _), leaves_pure rfl]
  · exact leaves_pure rfl

theorem sendsRound_calls (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) :
    (sendsRound s j n L T).Calls advChains 0 := by
  unfold sendsRound
  refine bind_le (b := 0) (quiet rfl) (fun _ => bind_le (b := 0) (quiet rfl) (fun _ => sample_bind fun _ => sample_bind fun _ =>
    bind_le (b := 0) (quiet rfl) (fun _ => bind_le (b := 0) (grow_calls hash_calls _ _ (fun _ _ => ?_) _) (fun _ => pure _ 0)
      le_rfl) le_rfl) le_rfl) le_rfl
  exact ite (pure _ _) (sample _ _)
/-- The message completes the place of the first coin. -/
abbrev Completes (s : G.Sim) (j : G.H) (L : G.Copy) : Prop := L.req.prog.Recorded (.coin false) ∧
  L.req.prog.when (.coin false) = L.view.len + 1 ∧ L.req.prog.Ends (.coin false) j (s.sent (L.view.len + 1) L.view.now)
theorem sendsRound_keeps {s : G.Sim} {j : G.H} (n : ℕ) {L : G.Copy} (T : G.Track) (h : ¬ Completes s j L) :
    Leaves (fun y => y.2.record (.coin false) = T.record (.coin false)) (sendsRound s j n L T) := by
  unfold sendsRound
  refine leaves_any fun _ => leaves_any fun _ => leaves_any fun _ => leaves_any fun _ => leaves_any fun _ => leaves_any fun _ =>
    leaves_pure ?_
  dsimp only
  rw [if_neg h, if_neg (by simp [Program.owner])]
theorem sendsRound_sets {s : G.Sim} {j : G.H} (n : ℕ) {L : G.Copy} (T : G.Track) (h : Completes s j L) :
    Leaves (fun y => y.2.record (.coin false) ≠ none) (sendsRound s j n L T) := by
  unfold sendsRound
  refine leaves_any fun _ => leaves_any fun _ => leaves_any fun _ => leaves_any fun _ => leaves_any fun _ => leaves_any fun _ =>
    leaves_pure ?_
  dsimp only
  rw [if_pos h]; simp
theorem sendsRound_draws {s : G.Sim} {j : G.H} (n : ℕ) {L : G.Copy} (T : G.Track) (h : Completes s j L) (B : Set G.K.Λ) :
    Seldom (fun y => ∃ τ ∈ B, y.2.record (.coin false) = some τ) (B.encard / Fintype.card G.K.Λ) (sendsRound s j n L T) := by
  unfold sendsRound
  refine .after _ fun _ => .after _ fun _ => Seldom.mono (ε := mean (unif G.Msg) fun u => ind (u (.coin false) ∈ B)) ?_
    (mean_entry (V := Spot.V G) (.coin false) B)
  refine Seldom.draw _ fun u => leaves_any fun _ => leaves_any fun _ => leaves_any fun _ => leaves_pure ?_
  dsimp only
  rw [if_pos h]
  rintro ⟨τ, hτ, e⟩
  exact (Option.some.inj e : u (.coin false) = τ) ▸ hτ

variable (X : G.Profile) (M : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track)
theorem sends_calls : (sends X M s j n L T).Calls advChains 0 := by
  unfold sends
  exact ite (ite (bind_le (sendsRound_calls ..) (fun _ => pure _ 0) le_rfl) (pure _ _))
    (bind_le (b := 0) (quiet rfl) (fun _ => bind_le (b := 0) (quiet rfl) (fun _ => sample_bind fun _ => pure _ _) le_rfl) le_rfl)
theorem fails_calls : (fails s j n).Calls advChains 0 := (quiet rfl).map
theorem fails_over : Leaves (fun y => y.runs j n = .over) (fails s j n) :=
  leaves_map (leaves_all (fun _ => by simp [put]) _)
/-- The first coin under a name. -/
def coinIn (s : G.Sim) (rid : G.Dg) : Option G.K.Λ := (s.tracks rid).bind (·.record (.coin false))
theorem sends_run : Leaves (fun y => ∃ L', y.2.runs j n = .live L' ∧ L'.view = L.view ∧ L'.req = L.req) (sends X M s j n L T) := by
  unfold sends
  dsimp only
  split
  · split
    · exact leaves_any fun o => leaves_pure ⟨{ L with sent := o.1 }, by simp [put], rfl, rfl⟩
    · exact leaves_pure ⟨{ L with sent := 0 }, by simp [put], rfl, rfl⟩
  · exact leaves_any fun _ => leaves_any fun _ => leaves_any fun _ => leaves_pure ⟨L, by simp [put], rfl, rfl⟩
/-- A message leaves the first coin as it is, or it sets it to a uniform value. -/
theorem sends_coin : Leaves (fun y => coinIn y.2 L.view.rid = T.record (.coin false)) (sends X M s j n L T) ∨
    (Leaves (fun y => coinIn y.2 L.view.rid ≠ none) (sends X M s j n L T) ∧ ∀ B : Set G.K.Λ,
      Seldom (fun y => ∃ τ ∈ B, coinIn y.2 L.view.rid = some τ) (B.encard / Fintype.card G.K.Λ) (sends X M s j n L T)) := by
  unfold sends
  dsimp only
  split
  · split
    · by_cases h : Completes s j L
      · exact .inr ⟨leaves_seq (leaves_mono (sendsRound_sets n T h) fun y hy => leaves_pure (by simpa [coinIn, Sim.note] using hy)),
          fun B => (sendsRound_draws n T h B).before fun y hy => by simpa [coinIn, Sim.note] using hy⟩
      · exact .inl (leaves_seq (leaves_mono (sendsRound_keeps n T h) fun y hy => leaves_pure (by simpa [coinIn, Sim.note] using hy)))
    · exact .inl (leaves_pure (by simp [coinIn, Sim.note]))
  · exact .inl (leaves_any fun _ => leaves_any fun _ => leaves_any fun _ => leaves_pure (by simp [coinIn, Sim.note]))

/-- The calls of the engine that may reach the chain. -/
def reaches : G.Call → Bool | .hash _ | .reply .. => true | _ => false
theorem acts_calls {α : Type} {p : G.Acts α} {m : ℕ} (hp : p.Calls advChains m) : (acts p).Calls bothChains m := by
  simpa [acts] using via (k := 1) (o' := bothChains) (g := fun c => Common.call (R := Both.Ans G) (Sum.inr c))
    (fun c => by rw [one_mul]; exact call (o := bothChains) (R := Both.Ans G) (Sum.inr c)) hp
theorem front_calls (M : G.Program → G.Matching) {D : G.Draw} (c : G.Call) (hc : ∀ i n e y, c ≠ .reply i n e y) :
    (SeedEngine.Setting.frontBy X M D c s).Calls bothChains (reaches c).toNat := by
  have user (u : G.User) : (Common.call (R := Both.Ans G) (Sum.inl u)).Calls bothChains 0 := call_zero rfl 0
  cases c with
  | hash z => exact (call_one _).map
  | fix k => exact acts_calls (quiet rfl).map
  | store | draw | result | peek => exact (user _).map
  | start i x priv =>
    refine bind_le (b := 0) (user _) (fun a => ?_) le_rfl
    split
    · exact pure _ _
    · refine (acts_calls ?_).map
      unfold simulator; dsimp only; split
      exacts [pure _ _, sample_bind fun _ => pure _ _]
  | join i n y entry =>
    refine bind_le (b := 0) (user _) (fun _ => acts_calls ?_) le_rfl
    unfold simulator; dsimp only; split
    · split
      exacts [ite (bind_le (b := 0) (quiet rfl) (fun _ => sends_calls ..) le_rfl) (fails_calls ..).map, pure _ _]
    · exact pure _ _
  | reply i n e y => exact absurd rfl (hc i n e y)
  | aside i n p y =>
    refine acts_calls ?_
    unfold simulator; dsimp only; split
    exacts [ite (pure _ _) (fails_calls ..).map, pure _ _]
  | verdict i n y =>
    refine acts_calls ?_
    unfold simulator; dsimp only; split
    · split
      · exact bind_le (b := 0) (quiet rfl) (fun _ => ite (bind_le (b := 0) (quiet rfl) (fun _ => pure _ _) le_rfl)
          (fails_calls ..).map) le_rfl
      · exact pure _ _
    · exact pure _ _
end ExactSeeds.SlotBatch.Joined.Proof.Guess
