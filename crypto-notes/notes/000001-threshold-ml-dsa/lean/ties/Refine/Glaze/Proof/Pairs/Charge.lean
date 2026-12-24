import Refine.Glaze.Proof.Pairs.Cap
import Refine.Glaze.Proof.Pairs.Worlds
/-! # The masks of a run, by the cap on answered blocks -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common (Leaves)
variable {Y : Setup} {α : Type}

/-- The responses R came from blocks that are used and answered, and the cap holds. -/
structure Charged (R : Finset (Party Y.ρ × B32 × ℕ)) (c : Config Y.S) : Prop where
  used : ∀ x ∈ R, UsedAt (c.state x.1).1.1.1.2.1 x.2
  answered : ∀ x ∈ R, x.2 ∈ answersOf c.log
  cap : (answersOf c.log).toFinset.card ≤ Y.n.Qs
theorem Charged.card (hN : Y.ρ.N ≤ 20) {R : Finset (Party Y.ρ × B32 × ℕ)} {T : Finset (B32 × ℕ)} (h : ∀ x ∈ R, x.2 ∈ T) (l : T.card ≤ Y.n.Qs) :
    R.card ≤ 20 * Y.n.Qs := by
  refine (Finset.card_le_card (t := Finset.univ ×ˢ T) fun x hx => Finset.mem_product.2 ⟨Finset.mem_univ _, h x hx⟩).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul hN l
theorem answers_add (w : Log Y.S) (i run x y n) : answersOf (w.add (.step i run x y n)) = answersOf w ∧
      (¬ ∃ id b z os v, x = .inr (.answer id b z, os) ∧ y.1 = .inner (.response v)) ∨
    ∃ id b z os v, x = .inr (.answer id b z, os) ∧ y.1 = .inner (.response v) ∧ answersOf (w.add (.step i run x y n)) = (id, b) :: answersOf w := by
  by_cases c : ∃ id b z os v, x = .inr (.answer id b z, os) ∧ y.1 = .inner (.response v)
  · obtain ⟨id, b, z, os, v, rfl, e⟩ := c
    obtain ⟨y, o⟩ := y
    cases e
    exact .inr ⟨_, _, _, _, _, rfl, rfl, rfl⟩
  · refine .inl ⟨?_, c⟩
    obtain ⟨y, o⟩ := y
    simp only [answersOf, Log.add, List.filterMap_cons]
    split
    · rfl
    · rename_i e
      split at e
      · rename_i k
        cases k
        exact (c ⟨_, _, _, _, _, rfl, rfl⟩).elim
      · cases e
/-- One move keeps the invariant, and it reads masks only if it adds a response. -/
theorem move_charged (hN : Y.ρ.N ≤ 20) (x : Common.Threshold.Move Y.S) (n : ¬ x.isOracle) {R} {c : Config Y.S} (h : Charged R c) :
    ∃ (G : Prop) (P : x.Reply × Config Y.S → Prop), (G → R.card + 1 ≤ 20 * Y.n.Qs) ∧ Unless atMask G P (Y.model.answer x c) ∧
      Leaves (fun r => Charged R r.2 ∧ (G → P r → ∃ y ∉ R, Charged (insert y R) r.2)) (Y.model.answer x c) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨w, x⟩ <;> unfold Common.Threshold.Model.answer
  · exact (n rfl).elim
  · dsimp only
    split
    swap; · exact ⟨False, fun _ => False, nofun, trivial, h, nofun⟩
    rename_i ok
    have fresh {id b} (p : provedAt (c.state i).1.1.1.2.1 id b ≠ none) : (i, id, b) ∉ R := fun m => by
      obtain ⟨q, hq, e⟩ := h.used _ m
      exact p (by rw [provedAt, show _ = some q from hq, Option.bind_some, show q.stage b = _ from e])
    have link (y z) : (Y.S.link c.log.Corrupt i y z).Calls atMask (1 * (at₅ y).toNat) := by
      rcases y with y | y
      · exact c_map (c_call (by simp [at₅]))
      · exact c_sample _ _
    refine ⟨Due (c.state i) x, fun r => ∃ y ∈ r.1, ∃ v, y.1.1 = .inner (.response v), ?_,
      .after _ (c_sample _ _) fun seed => (Unless.serve link _ _ (step_due hN i run x seed _).1).then id (fun _ => trivial) fun r e => ⟨_, rfl, e⟩,
      leaves_next _ fun seed => leaves_bind (leaves_serve _ _ _ (step_due hN i run x seed _).2) fun ⟨⟨y, s⟩, z⟩ ⟨st, us⟩ => ?_⟩
    · rintro ⟨id, b, y, os, rfl, p⟩
      rw [← Finset.card_insert_of_notMem (fresh p)]
      refine Charged.card hN (fun x hx => ?_) ((allows_answer ..).1 ok.2.1)
      rcases Finset.mem_insert.1 hx with rfl | m
      exacts [Finset.mem_insert_self .., Finset.mem_insert_of_mem (List.mem_toFinset.2 (h.answered x m))]
    have old : Charged R ⟨c.log.add (.step i run x y.1 y.2), @update _ _ (fun _ _ => propDecidable _) c.state i s, z⟩ := by
      refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
      · by_cases e : a.1 = i
        · simp only [e, update_self]; exact st _ (e ▸ h.used a ha)
        · simpa [update, e] using h.used a ha
      · rcases answers_add c.log i run x y.1 y.2 with e | ⟨_, _, _, _, _, -, -, e⟩
        · exact e.1 ▸ h.answered a ha
        · exact e ▸ List.mem_cons_of_mem _ (h.answered a ha)
      · rcases answers_add c.log i run x y.1 y.2 with e | ⟨_, _, _, _, _, rfl, -, e⟩
        · exact e.1 ▸ h.cap
        · rw [show answersOf _ = _ from e, List.toFinset_cons]; exact (allows_answer ..).1 ok.2.1
    refine ⟨old, ?_⟩
    rintro ⟨id, b, y', os, rfl, p⟩ ⟨_, ⟨⟩, v, e⟩
    refine ⟨(i, id, b), fresh p, fun a ha => ?_, fun a ha => ?_, old.cap⟩ <;> rcases Finset.mem_insert.1 ha with rfl | m
    · simp only [update_self]; exact us _ _ _ _ v rfl e
    · exact old.used a m
    · rcases answers_add c.log i run (.inr (.answer id b y', os)) y.1 y.2 with u | ⟨_, _, _, _, _, u, -, e'⟩
      · exact (u.2 ⟨_, _, _, _, _, rfl, e⟩).elim
      · cases u; exact e' ▸ List.mem_cons_self
    · exact old.answered a m
  · refine ⟨False, fun _ => False, nofun, trivial, ?_, nofun⟩
    rw [if_neg fun k => k.1]; exact h
  · dsimp only
    split
    · exact ⟨False, fun _ => False, nofun, .none _ (c_map (c_sample _ _)), leaves_map (leaves_all _) fun _ _ => ⟨⟨h.used, h.answered, h.cap⟩, nofun⟩⟩
    · exact ⟨False, fun _ => False, nofun, trivial, h, nofun⟩

def namedMask : Named Y → Bool | .inr z => atMask z.1 | _ => false
theorem tagged_mask (K : KeyTable Y) (z : Y.Point) : ((tagged K).run z).Calls namedMask (atMask z).toNat := ⟨by
  by_cases c : Hon z
  · rw [tagged_hon K c]; exact le_rfl
  · rw [tagged_not K c]; exact Nat.zero_le _, fun _ => trivial⟩
theorem run_charged (hN : Y.ρ.N ≤ 20) (K : KeyTable Y) {f : α × Config Y.S → Prog (Named Y) (Named.Ans Y) Prop}
    (hf : ∀ r, Common.Law.Calls namedMask (f r) 0) (p : Prog (Common.Threshold.Move Y.S) Common.Threshold.Move.Reply α) :
    ∀ R c n, Charged R c → 19 * (20 * Y.n.Qs - R.card) ≤ n → Common.Law.Calls namedMask (p.serve (hostNamed K) c >>= f) n := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => Common.Law.calls_mono (hf _) (Nat.zero_le _)
  | draw l k ih => exact fun R c n h e b _ => ih b R c n h e
  | ask x k ih =>
    intro R c n h e
    by_cases o : x.isOracle
    · cases x <;> first | cases o | skip
      exact ⟨Nat.zero_le _, fun r => ih r R c n h e⟩
    obtain ⟨G, P, g, u, l⟩ := move_charged hN x o h
    have host : hostNamed K x c = (Y.model.answer x c).via (tagged K).run := by cases x <;> first | exact (o rfl).elim | rfl
    have cl : Common.Law.Calls namedMask ((Y.model.answer x c).via (tagged K).run) 19 := by
      refine Common.Law.calls_mono (Common.Hop.calls_via (k := 1) (answer_calls hN x c) fun z =>
        Common.Ladder.law_calls_of_calls (Common.Ladder.calls_mono (tagged_mask K z) (Nat.one_mul _).ge)) ?_
      cases x <;> first | exact (o rfl).elim | exact le_rfl
    rw [show (Prog.ask x k).serve (hostNamed K) c = hostNamed K x c >>= fun r => (k r.1).serve (hostNamed K) r.2 from rfl, bind_assoc, host]
    refine Common.Law.calls_bind.2 ((Unless.spends (n := n) (fun a => by have := g a; omega) _ cl (.via (tagged_mask K) _ u)
      (leaves_via _ _ l)).imp fun r m ⟨⟨i, j⟩, w⟩ => ?_)
    rcases w with w | ⟨a, b, w⟩
    · exact ih r.1 R r.2 m i (e.trans w)
    · obtain ⟨y, ny, i'⟩ := j a b
      exact ih r.1 _ r.2 m i' (by rw [Finset.card_insert_of_notMem ny]; omega)
theorem named_charged (hN : Y.ρ.N ≤ 20) (K : KeyTable Y) (a d) (B : Adversary Y.S (Forgery (types Y.G))) :
    Common.Law.Calls namedMask (namedGame K a d B) (380 * Y.n.Qs) := by
  refine run_charged hN K (fun r => ?_) _ ∅ _ _ ⟨nofun, nofun, ?_⟩ (by simp; omega)
  · refine Common.Ladder.law_calls_of_calls (c_via (tagged_mask K) _ 0 ?_)
    exact c_then (c_then (c_via (o := fun y => atMask (Y := Y) (.inl y)) (fun _ => c_call le_rfl) _ 0 (by
      simp only [Common.accepts, Common.verify, Common.recompute, Common.digest, world₃, Common.World.romWith]; spare_walk)) fun _ => trivial) fun _ => trivial
  · simp [answersOf, opens₇, List.filterMap_map]

end Refine.Glaze.Play
