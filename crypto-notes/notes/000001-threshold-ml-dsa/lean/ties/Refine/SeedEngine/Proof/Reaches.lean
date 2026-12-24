import Refine.SeedEngine.Statement.Reaches
import Refine.SeedEngine.Proof.Honest.LinkRunBatch
import Refine.SeedEngine.Proof.Honest.OneBlind
import Refine.SeedEngine.Proof.Honest.VerdictSent
import Refine.SeedEngine.Proof.Honest.WidePadsMath
import Refine.SeedEngine.Proof.Relay
import Refine.SeedEngine.Proof.Run
/-! # Honest messages reach the code, and the tests refuse other replies -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open seed_engine.program hiding Ring Unit
open Common (Bytes)

theorem on_prepared {k : keys.Keys} {x z : Party} (g : x.prepare = .ok (.ok (), z)) : x.On k ↔ z.On k := by
  obtain ⟨a, -, c, d, -, p⟩ := prepare_keeps g
  unfold Party.On
  rw [a, c, d, p]

theorem sendPrepared_holds : SendPrepared := fun aes k x z o g => by
  obtain ⟨a, b, c, d, e, -⟩ := prepare_keeps g
  have s : x.stage ≠ .Prepared := by
    intro h
    simp [Party.prepare, h, pure, Except.pure] at g
  have o' := (on_prepared g).1 o
  unfold Party.send Party.message
  simp only [o, o', not_true, if_false, s, e, if_true, g, a, b]
  rfl

theorem sendReaches_holds : SendReaches := fun W X aes ha hl P k r g x z x' m ok S j hj e s hs => by
  obtain ⟨_, _, A⟩ := S.keys
  have p : (x j).plan = P := by rw [← (prepare_keeps e).1, (S.state j hj).1]
  refine sendsMessages_holds W X aes ha hl s (x j) (k j) _ _ (p ▸ ok) hs (A.fit j (S.plain.target_lt hj)).1 ?_
  rw [sendPrepared_holds aes _ _ _ ((on_prepared e).2 (S.on hj)) e, S.sent j hj]

theorem codePasses_holds : CodePasses := fun W X aes ha hl P k T x c z x' m ok F pl pa dl ap wi go e S cl ti => by
  have b : Before aes P k T (rounds P + 1) c z x' m := ⟨⟨x, go, fun j hj => ⟨(e j hj).1, (e j hj).2.1⟩⟩, S⟩
  obtain ⟨reply, h1, h2⟩ := honestBatch_holds aes P k T c z x' m ok S.plain F pl pa dl wi
    (oneBlind_holds aes P k T c z x' m ok pl ap wi b fun j hj => (e j hj).2.2) b (fun j hj => (e j hj).2.2) cl ti
  refine ⟨reply, fun d hd M hM => ?_, fun j hj s hs => ?_⟩
  · refine spec_mono (((relays_holds W P ok.plain).2 d c hd).1 M) fun r h => ?_
    obtain ⟨r1, r2⟩ := r
    have := h.1
    rwa [hM, h1] at this
  · refine spec_mono (sendReaches_holds W X aes ha hl P k _ _ x z x' m ok S j hj (e j hj).1 s hs) fun r h => ?_
    obtain ⟨o, s'⟩ := r
    refine ⟨h.1, fun b hb => ?_⟩
    have p : (x' j).plan = P := by
      obtain ⟨y, a, b⟩ := S.verdict hj rfl
      obtain ⟨-, _, _, -, -, -, -, q, -⟩ := Verdict.verdict_ok a
      rw [b, ← (S.state j hj).1, ← q]
    refine spec_mono ((finishes_holds W s' (x' j) (p ▸ ok) h.2).2.2 b) fun r h' => ?_
    obtain ⟨r1, r2⟩ := r
    have := h'.1
    rwa [hb, h2 j hj] at this

theorem joinRefuses_holds : JoinRefuses := fun aes k x reply o s n => by
  unfold Party.take Party.joined
  rw [if_pos ⟨o, s⟩]
  by_cases c : reply.length = 32
  · rw [if_neg (not_not.2 c), if_pos n, if_pos c]; rfl
  · rw [if_pos c, if_neg c]; rfl

theorem negated_cons (r : Ring) (rs : List Ring) (b : Bytes) : negated (r :: rs) b = (decode r 1 (b.take (ringBytes r 1))).bind fun v =>
    (negated rs (b.drop (ringBytes r 1))).map (encode 0 r v.neg ++ ·) := by
  simp only [negated, List.zipIdx_cons, Nat.zero_add, List.zipIdx_succ, List.mapM_cons, List.mapM_map, Function.comp_def, List.take_zero,
    List.take_succ_cons, eachBytes, List.map_nil, List.sum_nil, List.drop_zero, List.map_cons, List.sum_cons, List.drop_drop]
  cases decode r 1 (b.take (ringBytes r 1)) with
  | none => rfl
  | some v => simp only [Option.map_some, Option.bind_some]; cases List.mapM (m := Option) _ rs.zipIdx <;> rfl
/-- Minus minus a value is the value, on bytes. -/
theorem negated_twice : ∀ {rings : List Ring}, (∀ r ∈ rings, CheckRing r) → ∀ {a b : Bytes}, a.length = eachBytes rings →
    negated rings a = some b → b.length = eachBytes rings ∧ negated rings b = some a
  | [], _, a, b, l, h => by cases h; exact ⟨rfl, by rw [List.length_eq_zero_iff.1 l]; rfl⟩
  | r :: rs, w, a, b, l, h => by
    have k := w r (by simp)
    have e (v) : encode 0 r v = encode 2 r v := by rcases k with rfl | rfl | ⟨n, rfl, -⟩ | rfl | rfl | rfl <;> rfl
    have d : Degree 2 := .inl rfl
    rw [negated_cons] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have s : eachBytes (r :: rs) = ringBytes r 1 + eachBytes rs := by simp [eachBytes]
    obtain ⟨l1, h1⟩ := negated_twice (fun x hx => w x (by simp [hx])) (by rw [List.length_drop]; omega) hc
    have t := Wide.Told.of_decode (m := 2) k.ok hv
    have l2 : (encode 0 r v.neg).length = ringBytes r 1 := (t.neg.has d).encode_length k.ok
    have nn : v.neg.neg = v := t.neg.neg.ext d t fun i => by rw [t.neg.lanes_neg d, t.lanes_neg d, neg_neg]
    refine ⟨by rw [List.length_append, l1, l2, s], ?_⟩
    rw [negated_cons, List.take_left' l2, List.drop_left' l2, e, t.neg.reads d, h1, Option.bind_some, Option.map_some, nn, e,
      (encode_decode' d k.ok hv).1, List.take_append_drop]

theorem finishRefuses_holds : FinishRefuses := fun x reply h s l' => by
  have w := fun r (hr : r ∈ checkRings x.plan) => h.rings_whole hr
  intro minus
  split
  · rename_i e
    obtain ⟨a, b⟩ := negated_twice w l' e
    simp only [Party.finish, s, a, l', b, ne_eq, not_true, if_false, if_true, Party.ends]
  · rename_i e
    unfold Party.finish
    rw [if_neg (not_not.2 s)]
    by_cases c : reply.length = x.kept.length
    · rw [if_neg (not_not.2 c)]
      cases d : negated (checkRings x.plan) reply with
      | none => rw [if_neg (by simp [minus, d])]; rfl
      | some b =>
        have n : b ≠ x.kept := fun n => e (negated_twice w (c.trans l') (n ▸ d)).2
        rw [if_pos ⟨c, by simp [minus, d]⟩]
        simp only [if_neg n]
        rfl
    · rw [if_pos c, if_neg fun a => c a.1]; rfl

end Refine.SeedEngine.Batch.Proof
