import Refine.GlazeKeygen.Proof.Early.Second
import Refine.GlazeKeygen.Proof.Algebra
/-! # An honest run, rounds 1 to 4 -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Hon

/-- What holds of all runs after round n, from 0. -/
structure After (C : Crypto) (h : Honest) (n : ℕ) : Prop where
  fixed : ∀ i < h.s.c.N, let r := h.run n i; r.s = h.s ∧ r.k.c = h.s.c ∧ r.k.i = i ∧ r.round = n + 1 ∧ r.lasting = h.seed i ∧ (∀ a b, r.draw a b 32 = h.draw i a b) ∧ r.run = (h.run 0 i).run ∧
    h.s.both i = enrolled C (h.seed i) ∧ h.seed i ≠ .replicate 64 0
  seeds : 1 ≤ n → ∀ i < h.s.c.N, let r := h.run n i; r.k.sid = h.s.view (h.seen 1)[0]! ∧
    ∀ H ∈ r.k.held, r.k.seed H = (h.run 0 (h.s.c.dealer H)).k.seed H ∧ (r.k.seed H).length = 32
  tossed : 2 ≤ n → ∀ i < h.s.c.N, let r := h.run n i; let x := toss r.k.sid (h.seen 2)[1]!
    r.rho = x.take 32 ∧ r.k.salt = x.drop 32 ∧ r.k.Checked ∧ r.own = hashed "glaze/key-commit" (r.k.sid ++ two i ++ r.opening) 64 ∧
    ∃ v, (r.part []).run = some (.ok (v, [])) ∧ r.opening = pack h.s.c.centred v ++ pack h.s.c.par.k (h.s.c.image r.rho r.k.weighed) ++ r.draw 3 0 32
  listed : n = 3 → ∀ i < h.s.c.N, (h.run 3 i).listed = (range h.s.c.N).flatMap (fun j => (h.run 3 j).own) ∧ (h.seen 3)[2]! = (h.run 3 i).listed ∧
    h.sent 3 i = (h.run 3 i).opening ∧ h.reply 3 i = (range h.s.c.N).flatMap fun j => (h.run 3 j).opening
variable {C} {h : Honest} (hC : Correct C h) (hd : h.Described C)
include hC hd
theorem starts (i) (a : Admits C h.s (h.seed i) i (h.count i) (h.fresh i)) :
    ∃ y, (begin C (h.seed i) i h.s.desc (h.count i) (h.fresh i) []).run = some (.ok (y, [])) := ⟨_, begin_eq hC hd i a⟩
theorem after (n) (hn : n ≤ 3) (hs : ∀ m ≤ n, h.Sent C m) : After C h n := by
  have hN := (facts_of hd).sizes.2.2.1
  have h0 := hs 0 (by omega)
  have e0 := fun i hi => (sent0 hC hd h0 (i := i) hi).2.1
  have own (i) (hi : i < h.s.c.N) : h.s.both i = enrolled C (h.seed i) ∧ h.seed i ≠ .replicate 64 0 := by
    have a := (sent0 hC hd h0 hi).1.2.1
    refine ⟨a, fun z => ?_⟩
    have l := congrArg List.length a
    rw [enrolled, if_pos z, Setup.both, slice, List.length_take, List.length_drop, (setup_ok hd).2.2.2.2.1] at l
    simp only [List.length_nil] at l
    omega
  have sid := (relay0 hC hd h0).2.1 1 (by norm_num)
  have seeds (i H) (hH : H ∈ (h.blank i).k.held) : h.got C i H = (h.run 0 (h.s.c.dealer H)).k.seed H ∧ (h.got C i H).length = 32 := by
    rw [got_eq hN i hH, e0 _ (dealer_mem hN (m_pos _) (List.mem_filter.1 hH).1).1]
    exact ⟨rfl, mine_length ..⟩
  interval_cases n
  · refine ⟨fun i hi => ?_, by omega, by omega, by omega⟩
    rw [e0 i hi]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, own i hi⟩
  · have e1 := fun i hi => (sent1 hC hd h0 (hs 1 le_rfl) (i := i) hi).1
    refine ⟨fun i hi => ?_, fun _ i hi => ?_, by omega, by omega⟩
    · rw [e1 i hi, e0 i hi]
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, own i hi⟩
    · rw [e1 i hi, sid]
      exact ⟨rfl, seeds i⟩
  · have h1 := hs 1 (by omega)
    have coins := (relay1 hC hd h0 h1).2.1 2 (by norm_num)
    refine ⟨fun i hi => ?_, fun _ i hi => ?_, fun _ i hi => ?_, by omega⟩ <;> obtain ⟨g, v, a, e, -⟩ := sent2 hC hd h0 h1 (hs 2 le_rfl) hi
    · rw [e, e0 i hi]
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, own i hi⟩
    · rw [e, sid]
      exact ⟨rfl, seeds i⟩
    · rw [e, coins]
      exact ⟨rfl, rfl, g, rfl, v, a, rfl⟩
  · have h1 := hs 1 (by omega)
    have h2 := hs 2 (by omega)
    have h3 := hs 3 le_rfl
    have coins := (relay1 hC hd h0 h1).2.1 2 (by norm_num)
    have e3 := fun i hi => sent3 hC hd h0 h1 h2 h3 (i := i) hi
    refine ⟨fun i hi => ?_, fun _ i hi => ?_, fun _ i hi => ?_, fun _ i hi => ?_⟩ <;> obtain ⟨g, v, a, e, -⟩ := sent2 hC hd h0 h1 h2 hi
    · rw [(e3 i hi).1, Honest.run3, e, e0 i hi]
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, own i hi⟩
    · rw [(e3 i hi).1, Honest.run3, e, sid]
      exact ⟨rfl, seeds i⟩
    · rw [(e3 i hi).1, Honest.run3, e, coins]
      exact ⟨rfl, rfl, g, rfl, v, a, rfl⟩
    · refine ⟨?_, ?_, ?_, (relay3 hC hd h0 h1 h2 h3).2.2 i hi⟩
      · rw [(e3 i hi).1]
        exact List.flatMap_congr fun j hj => by rw [(e3 j (by simpa using hj)).1]; rfl
      · rw [(relay2 hC hd h0 h1 h2).2.1 3 (by norm_num), (e3 i hi).1]; rfl
      · rw [(e3 i hi).2, (e3 i hi).1]; rfl
theorem relayed (n) (hn : n ≤ 3) (hs : ∀ m ≤ n, h.Sent C m) : ∃ y, h.relay n = some (.ok y) := by
  interval_cases n
  · exact (relay0 hC hd (hs 0 le_rfl)).1
  · exact (relay1 hC hd (hs 0 (by omega)) (hs 1 le_rfl)).1
  · exact (relay2 hC hd (hs 0 (by omega)) (hs 1 (by omega)) (hs 2 le_rfl)).1
  · exact (relay3 hC hd (hs 0 (by omega)) (hs 1 (by omega)) (hs 2 (by omega)) (hs 3 le_rfl)).1
theorem goes (n) (hn : n < 3) (hs : ∀ m ≤ n, h.Sent C m) (i) (hi : i < h.s.c.N) : match h.result C n i with
    | some (.ok y) => y.2 = [] ∧ y.1.isLeft | some (.error e) => h.Excused C n i e | none => n = 1 ∧ h.s.c.Recentred := by
  have h0 := hs 0 (by omega)
  interval_cases n
  · rw [result0 hC hd h0 hi]; exact ⟨rfl, rfl⟩
  · have h1 := hs 1 le_rfl
    have ex (c : ¬ ((h.tossed C i).k.Checked ∧ (h.s.c.Recentred → (h.tossed C i).psi.isSome))) : h.Excused C 1 i .Own := by
      refine .inl ⟨rfl, rfl, ?_⟩
      rw [(sent1 hC hd h0 h1 hi).1, (relay1 hC hd h0 h1).2.1 2 (by norm_num)]
      exact c
    rw [result1 hC hd h0 h1 hi]
    by_cases g : (h.tossed C i).k.Checked
    · rw [if_pos g]
      rcases part_cases (h.tossed C i) with ⟨v, e⟩ | ⟨e, a, b⟩ | ⟨e, a⟩ <;> rw [e]
      · exact ⟨rfl, rfl⟩
      · exact ex fun c => by have := c.2 a; rw [b] at this; cases this
      · exact ⟨rfl, a⟩
    · rw [if_neg g]; exact ex fun c => g c.1
  · rw [result2 hC hd h0 (hs 1 (by omega)) (hs 2 le_rfl) hi]; exact ⟨rfl, rfl⟩

end Refine.GlazeKeygen
