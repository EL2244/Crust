import Graupel.Witness.Reuse.Close
import Graupel.Witness.Reuse.Real
open Graupel.Proof
/-! # Graupel: two openings of one attempt give s1 -/
noncomputable section
namespace Graupel.Reuse
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} {F : Primitives E} {T N ρ : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {t : Task}
  {a : Attempt} {m1 m2 : Bytes} {κ : Keys}

/-! ## The run up to step W2 of the second request -/
variable (F T N) in
/-- What the rounds give: the first record with its state, the first candidates, and the second record with its state. -/
abbrev Front := ((ByParty Output × Record) × ConfOf F T N stepCut) × ByAttempt Sig × (ByParty Output × Record) × ConfOf F T N stepCut
variable (F T N t a m1 m2) in
def front (pk : PK) (w : ConfOf F T N stepCut) : Prog Oracle Oracle.Ans (Front F T N) := do
  let b ← (prepareOf F T N stepCut t).serve (modelOf F T N stepCut).answer w
  let r1 ← (openRun F T N stepCut 1 pk t t.signers b.1.1 b.1.2 {a} m1).serve (modelOf F T N stepCut).answer b.2
  let σ1 ← (closeRun F T N stepCut 1 pk t r1.1.2).serve (modelOf F T N stepCut).answer r1.2
  let r2 ← (openRun F T N stepCut 2 pk t t.signers b.1.1 b.1.2 {a} m2).serve (modelOf F T N stepCut).answer σ1.2
  pure (r1, σ1.1, r2)
variable (F t a) in
/-- The test of twice, and the end of steal. -/
def both (κ : Keys) (y : Front F T N) : Prog Oracle Oracle.Ans Prop := do
  let l1 ← opensIn F κ t y.1.1.2 y.1.2.state 1 a
  let l2 ← opensIn F κ t y.2.2.1.2 y.2.2.2.state 2 a
  pure (l1 ∧ l2 ∧ ∃ p ∈ y.1.1.2.picks a, ∃ p' ∈ y.2.2.1.2.picks a, UnitQ (p.2.2.2 - p'.2.2.2))
variable (F t a) in
def finish (P : Keys → Prop) (κ : Keys) (y : Front F T N) : Prog Oracle Oracle.Ans Prop := do
  let σ2 ← (closeRun F T N stepCut 2 κ.table.pk t y.2.2.1.2).serve (modelOf F T N stepCut).answer y.2.2.2
  pure ((if Answered t.signers y.2.2.1.1 then extract <$> y.1.1.2.picks a <*> y.2.2.1.2.picks a <*> y.2.1 a <*> σ2.1 a else none) =
    some (modq κ.s.1) ∧ P κ)
theorem twice_eq : twice F T N C t a m1 m2 = (Env.random Oracle.dist).Pr (dealer F T N stepCut C >>= fun d =>
    front F T N t a m1 m2 d.1.table.pk d.2 >>= both F t a d.1) := by
  simp only [twice, front, LawfulMonad.bind_assoc, pure_bind]
  rfl
theorem recovers_eq {P} : recovers F T N stepCut P C t a m1 m2 = (Env.random Oracle.dist).Pr (dealer F T N stepCut C >>= fun d =>
    front F T N t a m1 m2 d.1.table.pk d.2 >>= finish F t a P d.1) := by
  simp only [recovers, steal, front, finish, serve_bindOf, LawfulMonad.bind_assoc, pure_bind]
  rfl
theorem sure_both (y : Front F T N) : Sure g (both F t a κ y) (· ↔ OpensAt F g κ t y.1.1.2 y.1.2.state 1 a ∧
    OpensAt F g κ t y.2.2.1.2 y.2.2.2.state 2 a ∧ ∃ p ∈ y.1.1.2.picks a, ∃ p' ∈ y.2.2.1.2.picks a, UnitQ (p.2.2.2 - p'.2.2.2)) :=
  (sure_opensIn ..).bind fun _ u => (sure_opensIn ..).bind fun _ v => and_congr u (and_congr v .rfl)

/-! ## What holds on each path -/
variable (F g T N) in
/-- After step W2 of run ρ, on the batch that the signers made. -/
def Heard (κ : Keys) (a₀ : Fin (T - 1) → RQ) (K : Party × Party → Key) (ρ : ℕ) (t : Task) (a : Attempt) (msg : Bytes) (r : Record)
    (after : Party → State E) : Prop := ∃ rid blocks u before view id,
  ToldAt F T N g (dealtBy F T N κ a₀ K) ρ t rid blocks u {a} msg before r after view ∧
    (∀ j ∈ t.signers, (before j).secrets = dealt F T N κ a₀ K j) ∧ blocks[a.val / 7]? = some (E.eval κ.table (g (.streams id)))
/-- Signers that hold no batch stay so in steps W1 and W2 of the variant. -/
theorem open_stuck {pk rid x I m} : Stays g (fun w : ConfOf F T N stepCut => ∀ j ∈ t.signers, Stuck (w.state j))
    (openRun F T N stepCut 1 pk t t.signers rid x I m) := fun w u => by
  refine Sure.mono (plays_open (Inv := fun w => ∀ j ∈ t.signers, Stuck (w.state j)) (P := fun _ => True) (Sure.mono
    (round_keepsOf (Inv := fun _ s => Stuck s) (Out := fun _ _ => True) _ w (fun _ s y c e => ?_) (fun _ => trivial) fun _ => trivial)
    fun _ k => ⟨fun j m => k.1 j (u j m), trivial⟩) fun o w u => Sure.mono (round_stuckOf agrees_cut (.inr rfl)
      (fun _ _ e => by cases Option.some.inj e) (fun _ _ _ _ _ e => by cases Option.some.inj e) _ w) fun _ k j m => k j (u j m))
    fun _ v => v.1
  simp only [input, request] at e
  split_ifs at e
  cases e
  rw [stepCut_sign c.2.1]
  exact sure_map.2 ((step_stuck (y := .sign ..) c c.2.1 nofun).mono fun z e => ⟨by rw [e]; exact c, trivial⟩)
theorem sure_front {a₀ K} (h : Signers T N C t a) (most : N ≤ 128) (alike : E.Alike) :
    Sure g (front F T N t a m1 m2 κ.table.pk (startOf F stepCut C (dealtBy F T N κ a₀ K))) fun y =>
      ((∃ id, ¬ E.passes (E.eval κ.table (g (.streams id)))) ∧ ¬ OpensAt F g κ t y.1.1.2 y.1.2.state 1 a) ∨
      Heard F T N g κ a₀ K 1 t a m1 y.1.1.2 y.1.2.state ∧
      (Two.Up.Setup.Exact (setup E T N C) κ.below → OpensAt F g κ t y.1.1.2 y.1.2.state 1 a →
        Heard F T N g κ a₀ K 2 t a m2 y.2.2.1.2 y.2.2.2.state ∧ (OpensAt F g κ t y.2.2.1.2 y.2.2.2.state 2 a →
          (∃ p ∈ y.1.1.2.picks a, ∃ p' ∈ y.2.2.1.2.picks a, UnitQ (p.2.2.2 - p'.2.2.2)) →
          ∀ P : Keys → Prop, P κ → Sure g (finish F t a P κ y) id)) := by
  obtain ⟨few, many, good, has⟩ := h
  obtain ⟨j₀, m₀⟩ : t.signers.Nonempty := card_pos.1 (by omega)
  refine Sure.bind (plays_batchOf (dealtBy F T N κ a₀ K) few many good agrees_cut) ?_
  rintro ⟨⟨rid, x⟩, w⟩ (⟨failed, -⟩ | ⟨sh, view, blocks, u, batch, h⟩)
  · refine Sure.bind (open_stuck w failed.2) fun r1 stuck => sure_skip fun _ => sure_skip fun _ => .inl ⟨failed.1, ?_⟩
    rintro ⟨_, -, _, -, _, _, _, live, -⟩
    obtain ⟨_, run, -⟩ := (live j₀ m₀).2
    cases run.symm.trans (stuck j₀ m₀).2.1
  dsimp only at sh batch h ⊢
  have holds run (ne : run ≠ 0) j (m : j ∈ t.signers) : Holds T N g (dealtBy F T N κ a₀ K) run t rid view x j
      (fun a => (made F T N g (dealtBy F T N κ a₀ K) t rid blocks u j a).map (·.1)) (w.state j) :=
    ⟨(h j m).1.secrets, (h j m).2 run ne, (h j m).1.batch, (h j m).1.has, (h j m).1.fit⟩
  have has' : ∀ b ∈ ({a} : Finset Attempt), t.Has b := fun b e => mem_singleton.1 e ▸ has
  have some b (e : b ∈ ({a} : Finset Attempt)) j (m : j ∈ t.signers) :
      (made F T N g (dealtBy F T N κ a₀ K) t rid blocks u j b).isSome := by
    simpa only [Option.isSome_map] using ((h j m).1.has b).2 (has' b e)
  obtain ⟨b, eb⟩ : ∃ b, blocks[a.val / 7]? = .some b :=
    Option.isSome_iff_exists.1 (by simpa only [made, Option.isSome_map] using some a (mem_singleton_self a) j₀ m₀)
  obtain ⟨id, rfl⟩ := batch.streams b (List.mem_of_getElem? eb)
  refine Sure.bind (plays_openCut _ few many good sh (by omega) (fun _ _ u => by cases u.1) batch (holds 1 one_ne_zero)
    (singleton_nonempty a) has') ?_
  rintro ⟨⟨y1, r1⟩, w1⟩ ⟨sh1, -, named, -, view1, told⟩
  have told1 : ToldAt F T N g (dealtBy F T N κ a₀ K) 1 t rid blocks u {a} m1 w.state r1 w1.state view1 :=
    ⟨named, told.1, told.2.1, told.2.2.1, told.2.2.2⟩
  clear told
  have heard1 : Heard F T N g κ a₀ K 1 t a m1 r1 w1.state := ⟨_, _, _, _, _, id, told1, fun j m => (h j m).1.secrets, eb⟩
  by_cases first : Two.Up.Setup.Exact (setup E T N C) κ.below ∧ OpensAt F g κ t r1 w1.state 1 a
  swap
  · exact sure_skip fun _ => sure_skip fun _ => .inr ⟨heard1, fun u v => (first ⟨u, v⟩).elim⟩
  refine Sure.bind (plays_closeCut told1 sh1 (by omega) batch (fun j m => (h j m).1.secrets)
    (fun j m => ⟨_, _, _, _, (h j m).1.batch⟩) some few most many good first.1 alike first.2) ?_
  rintro ⟨σ1, w2⟩ ⟨sh2, back, p, pick, σ, got, z⟩
  have holds2 j (m : j ∈ t.signers) : Holds T N g (dealtBy F T N κ a₀ K) 2 t rid view x j
      (fun a => (made F T N g (dealtBy F T N κ a₀ K) t rid blocks u j a).map (·.1)) (w2.state j) := by
    rw [show w2.state j = _ from back j m]; exact (holds 2 two_ne_zero j m).put (by decide) _
  refine Sure.bind (plays_openCut _ few many good sh2 (by omega) ?_ batch holds2 (singleton_nonempty a) has') ?_
  · rintro _ _ (u | u)
    · cases u.1
    · cases u.2.1
  rintro ⟨⟨y2, r2⟩, w3⟩ ⟨sh3, answered, named, -, view2, told⟩
  have told2 : ToldAt F T N g (dealtBy F T N κ a₀ K) 2 t rid blocks u {a} m2 w2.state r2 w3.state view2 :=
    ⟨named, told.1, told.2.1, told.2.2.1, told.2.2.2⟩
  clear told
  refine .inr ⟨heard1, fun _ _ => ⟨⟨_, _, _, _, _, id, told2, fun j m => (holds2 j m).secrets, eb⟩, fun second unit P key => ?_⟩⟩
  refine Sure.bind (plays_closeCut told2 sh3 (by omega) batch (fun j m => (holds2 j m).secrets)
    (fun j m => ⟨_, _, _, _, (holds2 j m).batch⟩) some few most many good first.1 alike second) ?_
  rintro ⟨σ2, _⟩ ⟨-, -, p', pick', σ', got', z'⟩
  obtain ⟨q, e, q', e', unit⟩ := unit
  cases (Option.mem_def.1 pick).symm.trans e
  cases (Option.mem_def.1 pick').symm.trans e'
  refine ⟨(if_pos answered).trans ?_, key⟩
  dsimp only at pick pick' got got' ⊢
  rw [Option.mem_def.1 pick, Option.mem_def.1 pick', Option.mem_def.1 got, Option.mem_def.1 got']
  exact congrArg Option.some (extract_eq z z' unit)

/-! ## The claim -/
theorem recovered : Recovers := fun E F T N C t a m1 m2 ε h most pos right alike => by
  obtain ⟨few, many, good, has⟩ := id h
  have room : T ≤ N := many.trans ((card_le_card_of_injOn (t := range N) (·.val) (fun j m => mem_coe.2 (mem_range.2 (good j m).1))
    fun _ _ _ _ e => Fin.ext e).trans_eq (card_range N))
  let bad (κ : Keys) : Prop := ¬ Two.Up.Setup.Exact (setup E T N C) κ.below
  have one : twice F T N C t a m1 m2 ≤ recovers F T N stepCut (fun _ => True) C t a m1 m2 +
      (Env.random Oracle.dist).Pr (dealer F T N stepCut C >>= fun d => pure (bad d.1)) := by
    rw [twice_eq, recovers_eq]
    refine random_le _ fun g => fixed_le (sure_dealer.mono ?_)
    rintro ⟨κ, _⟩ ⟨-, a₀, K, e⟩
    dsimp only at e ⊢
    subst e
    by_cases exact : bad κ
    · rw [fixed_one (p := pure (bad κ)) exact]; exact (PMF.coe_le_one ..).trans le_add_self
    refine le_trans (fixed_mono ((sure_front h most alike).mono fun y u => ?_)) le_self_add
    by_cases two : OpensAt F g κ t y.1.1.2 y.1.2.state 1 a ∧ OpensAt F g κ t y.2.2.1.2 y.2.2.2.state 2 a ∧
      ∃ p ∈ y.1.1.2.picks a, ∃ p' ∈ y.2.2.1.2.picks a, UnitQ (p.2.2.2 - p'.2.2.2)
    · rcases u with u | u
      · exact (u.2 two.1).elim
      · rw [fixed_one ((u.2 (not_not.1 exact) two.1).2 two.2.1 two.2.2 _ trivial)]; exact PMF.coe_le_one ..
    · rw [fixed_zero ((sure_both y).mono fun _ v w => two (v.1 w))]; exact zero_le
  have two : (Env.random Oracle.dist).Pr (dealer F T N stepCut C >>= fun d => pure (bad d.1)) ≤
      (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) := by
    refine random_mono fun g => ?_
    rw [dealer, LawfulMonad.bind_assoc]
    refine fixed_mono (sure_all _ fun κ => ?_)
    by_cases e : bad κ
    · rw [fixed_one (p := pure (bad κ)) e]; exact PMF.coe_le_one ..
    · refine (fixed_zero ?_).trans_le zero_le
      exact sure_bind.2 fun _ _ _ _ => e
  have three : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (bad κ)) ≤ ε + 2 ^ (-193 : ℝ) := by
    rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map]
    exact ENNReal.toReal_le_of_le_ofReal (add_nonneg pos (Real.rpow_nonneg zero_le_two _)) (inexact_le room most few pos right)
  linarith
end Graupel.Reuse
