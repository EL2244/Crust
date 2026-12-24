import Refine.GlazeKeygen.Proof.Early.First
/-! # An honest run, rounds 3 and 4 -/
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
open Refine.Pingo (take done need orElse ends within xor run_bind run_need run_orElse run_ends run_done run_take run_pure run_map run_within)
open Refine.Pingo.Witness (Eats)

open Hon
namespace Honest
variable (C : Crypto) (h : Honest)
def sid : Bytes := h.s.view h.cms
def coins : Bytes := (range h.s.c.N).flatMap h.coin
def tossed (i : ℕ) : Run := { h.run1 C i with rho := (toss h.sid h.coins).take 32, k := ⟨h.s.c, h.sid, (toss h.sid h.coins).drop 32, i, h.got C i⟩ }
def opened (i : ℕ) (v : ℕ → Fq) : Bytes := let r := h.tossed C i
  pack h.s.c.centred v ++ pack h.s.c.par.k (h.s.c.image r.rho r.k.weighed) ++ r.draw 3 0 32
def com (i : ℕ) (v : ℕ → Fq) : Bytes := hashed "glaze/key-commit" (h.sid ++ two i ++ h.opened C i v) 64
def run2 (i : ℕ) (v : ℕ → Fq) : Run := { h.tossed C i with opening := h.opened C i v, own := h.com C i v, round := 3 }
def coms : Bytes := (range h.s.c.N).flatMap fun j => (h.run 2 j).own
def run3 (i : ℕ) : Run := { h.run 2 i with listed := h.coms, round := 4 }
end Honest

namespace Hon
variable {C} {h : Honest}
theorem near (hN : h.s.c.N ≤ 25) (sid salt : Bytes) (i : ℕ) : let k : Held := ⟨h.s.c, sid, salt, i, h.got C i⟩
    (∀ j, k.root {i, j} = (h.whole sid salt 0).root {i, j}) ∧ ∀ j, k.common j = (h.whole sid salt i).common j := by
  have := Held.congr (k := h.whole sid salt i) (k' := ⟨h.s.c, sid, salt, i, h.got C i⟩) hN ⟨rfl, rfl, rfl, rfl⟩ fun H hH => got_eq hN i hH
  exact ⟨fun j => (this.1 _ (Finset.mem_insert_self ..)).1, this.2.2.2.2.2.2.1⟩
theorem same_swap (hN : h.s.c.N ≤ 25) (i j y) : (h.run1 C j).same j i i y = (h.run1 C i).same j i j y := by
  have a := (near (C := C) hN h.sid [] j).1 i
  have b := (near (C := C) hN h.sid [] i).1 j
  rw [Finset.pair_comm] at b
  have : (h.run1 C j).pairRoot i = (h.run1 C i).pairRoot j := by
    refine a.trans (b.symm.trans ?_)
    rw [Finset.pair_comm]; rfl
  unfold Run.same; rw [this]; rfl
theorem agree_swap (hN : h.s.c.N ≤ 25) {i j} (c : j ≠ i) : (h.tossed C j).agree j i i = (h.tossed C i).agree j i j := by
  have a := near (C := C) hN h.sid ((toss h.sid h.coins).drop 32) j
  have b := near (C := C) hN h.sid ((toss h.sid h.coins).drop 32) i
  have e1 : (h.tossed C j).pairRoot i = (h.tossed C i).pairRoot j := by
    refine (a.1 i).trans (Eq.trans ?_ (b.1 j).symm)
    rw [Finset.pair_comm]
  have e2 : (h.tossed C j).k.common i = (h.tossed C i).k.common j :=
    (a.2 i).trans ((common_swap (h.whole h.sid ((toss h.sid h.coins).drop 32) 0) c).symm.trans (b.2 j).symm)
  unfold Run.agree; rw [e1, e2]; rfl
theorem opened_length (i v) : (h.opened C i v).length = h.s.opening := by
  simp only [Honest.opened, List.length_append, pack_length, Run.draw, Pingo.Rl.hashed_length, Setup.opening]; ring
theorem others_length (l : List ℕ) (f : ℕ → Bytes) (e : ∀ j, (f j).length = 32) : (l.flatMap f).length = 32 * l.length := Pingo.Rl.flat_length _ _ _ fun _ _ => e _

variable (hC : Correct C h) (hd : h.Described C) (h0 : h.Sent C 0)
include hC hd h0
theorem sent1 (h1 : h.Sent C 1) {i} (hi : i < h.s.c.N) : h.run 1 i = h.run1 C i ∧
    h.sent 1 i = h.coin i ++ (others h.s.c.N i).flatMap fun j => (h.run1 C i).same i j j (h.link C j i) := by
  have := (h1 i hi).symm.trans (result0 hC hd h0 hi)
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, Nat.ofNat_pos, if_true, Sum.inl.injEq] at this
  exact this.1
variable (h1 : h.Sent C 1)
include h1
theorem relay1 : (∃ y, h.relay 1 = some (.ok y)) ∧ (∀ n > 1, (h.seen n)[1]! = h.coins) ∧
    ∀ i < h.s.c.N, h.reply 1 i = h.coins ++ (others h.s.c.N i).flatMap fun j => (h.run1 C j).same j i i (h.link C i j) :=
  relay_eq h 1 (by norm_num) h.coin (fun i j => (h.run1 C i).same i j j (h.link C j i)) (fun _ hi => (sent1 hC hd h0 h1 hi).2)
    (fun i _ => coin_length i) fun i _ j _ c => by rw [Setup.width, if_neg (by omega), if_neg (by omega)]; exact Pingo.Rl.hashed_length ..
theorem result1 {i} (hi : i < h.s.c.N) : h.result C 1 i = if (h.tossed C i).k.Checked then ((h.tossed C i).part []).run >>= fun
      | .ok v => some (.ok (.inl (h.run2 C i v.1, h.com C i v.1 ++ (others h.s.c.N i).flatMap fun j => (h.tossed C i).agree i j j), v.2))
      | .error e => some (.error e)
    else some (.error .Own) := by
  have hN := (facts_of hd).sizes.2.2.1
  have a : Eats (take (64 * (h.run1 C i).k.c.N)) h.coins h.coins := .take (range_length _ _ _ fun j _ => coin_length j)
  have b := (Eats.take (n := 32 * (h.run1 C i).k.others.length) (m := (others h.s.c.N i).flatMap fun j => (h.run1 C j).same j i i (h.link C i j))
    (others_length _ _ fun _ => Pingo.Rl.hashed_length ..)) []
  rw [List.append_nil] at b
  have c : (∀ j < (h.run1 C i).k.c.N, hashed "glaze/key-coin" ((h.run1 C i).s.did ++ two j ++ slice h.coins 64 j) 64 = slice (h.run1 C i).listed 64 j) ∧
      ((others h.s.c.N i).flatMap fun j => (h.run1 C j).same j i i (h.link C i j)) =
        ((h.run1 C i).k.others.zip (h.run1 C i).sent).flatMap fun y => (h.run1 C i).same y.1 (h.run1 C i).k.i y.1 y.2 := by
    refine ⟨fun j hj => ?_, ?_⟩
    · have hj : j < h.s.c.N := hj
      rw [Honest.coins, slice_range h.coin _ _ _ hj fun j _ => coin_length j]
      exact (slice_range h.cm _ _ _ hj fun j _ => cm_length j).symm
    · exact (List.flatMap_congr fun j _ => same_swap hN i j _).trans (zip_flat (others h.s.c.N i) (h.link C i)
        fun y => (h.run1 C i).same y.1 i y.1 y.2).symm
  unfold Honest.result
  rw [(sent1 hC hd h0 h1 hi).1, (relay1 hC hd h0 h1).2.2 i hi, Run.reply, if_pos (show (h.run1 C i).round < 4 from (by decide : 2 < 4)),
    if_neg (show (h.run1 C i).round ≠ 1 from (by decide : 2 ≠ 1)), if_pos (show (h.run1 C i).round = 2 from rfl), run_map, Run.commit, run_bind, a]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, b]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_need, if_pos c]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_need]
  by_cases g : (h.tossed C i).k.Checked
  · rw [if_pos g, if_pos (by exact g)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind]
    change Option.map _ (((h.tossed C i).part []).run >>= _) = _
    rcases ((h.tossed C i).part []).run with _ | _ | _
    · rfl
    · rfl
    · simp only [Option.bind_eq_bind, Option.bind_some]
      rw [Honest.run2, Honest.com, Honest.opened, Honest.tossed]
      rfl
  · rw [if_neg g, if_neg (by exact g)]; rfl
theorem sent2 (h2 : h.Sent C 2) {i} (hi : i < h.s.c.N) : (h.tossed C i).k.Checked ∧ ∃ v, ((h.tossed C i).part []).run = some (.ok (v, [])) ∧
    h.run 2 i = h.run2 C i v ∧ h.sent 2 i = (h.run 2 i).own ++ (others h.s.c.N i).flatMap fun j => (h.tossed C i).agree i j j := by
  have := (h2 i hi).symm.trans (result1 hC hd h0 h1 hi)
  rw [if_pos (by decide : 1 < 3)] at this
  by_cases g : (h.tossed C i).k.Checked
  · rw [if_pos g] at this
    refine ⟨g, ?_⟩
    rcases part_cases (h.tossed C i) with ⟨v, e⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at this
    · simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, Sum.inl.injEq] at this
      have a : h.run 2 i = _ := this.1.1
      exact ⟨v, e, a, this.1.2.trans (by rw [a]; rfl)⟩
    · cases this
    · cases this
  · rw [if_neg g] at this; cases this
variable (h2 : h.Sent C 2)
include h2
theorem own_length {i} (hi : i < h.s.c.N) : (h.run 2 i).own.length = 64 := by
  obtain ⟨-, v, -, e, -⟩ := sent2 hC hd h0 h1 h2 hi
  rw [e]; exact Pingo.Rl.hashed_length ..
theorem relay2 : (∃ y, h.relay 2 = some (.ok y)) ∧ (∀ n > 2, (h.seen n)[2]! = h.coms) ∧
    ∀ i < h.s.c.N, h.reply 2 i = h.coms ++ (others h.s.c.N i).flatMap fun j => (h.tossed C j).agree j i i :=
  relay_eq h 2 (by norm_num) (fun i => (h.run 2 i).own) (fun i j => (h.tossed C i).agree i j j)
    (fun _ hi => (sent2 hC hd h0 h1 h2 hi).2.choose_spec.2.2) (fun _ hi => own_length hC hd h0 h1 h2 hi)
    fun i _ j _ c => by rw [Setup.width, if_neg (by omega), if_neg (by omega)]; exact Pingo.Rl.hashed_length ..
theorem result2 {i} (hi : i < h.s.c.N) : h.result C 2 i = some (.ok (.inl (h.run3 i, (h.run 2 i).opening), [])) := by
  have hN := (facts_of hd).sizes.2.2.1
  have l := fun j hj => own_length hC hd h0 h1 h2 (i := j) hj
  have s := slice_range _ _ _ _ hi l
  obtain ⟨-, v, -, e, -⟩ := sent2 hC hd h0 h1 h2 hi
  have list : Eats (h.run2 C i v).list h.coms h.coms :=
    (Eats.take (range_length _ _ _ l)).bind1 ((Eats.need (s.trans (by rw [e]))).bind0 (.pure _))
  have b := (Eats.take (n := 32 * (h.run2 C i v).k.others.length) (m := (others h.s.c.N i).flatMap fun j => (h.tossed C j).agree j i i)
    (others_length _ _ fun _ => Pingo.Rl.hashed_length ..)) []
  rw [List.append_nil] at b
  have c : ((others h.s.c.N i).flatMap fun j => (h.tossed C j).agree j i i) =
      (h.run2 C i v).k.others.flatMap fun j => (h.run2 C i v).agree j (h.run2 C i v).k.i j :=
    List.flatMap_congr fun j hj => agree_swap hN (mem_others.1 hj).2
  unfold Honest.result Honest.run3
  rw [(relay2 hC hd h0 h1 h2).2.2 i hi, e, Run.reply, if_pos (show (h.run2 C i v).round < 4 from (by decide : 3 < 4)),
    if_neg (show (h.run2 C i v).round ≠ 1 from (by decide : 3 ≠ 1)), if_neg (show (h.run2 C i v).round ≠ 2 from (by decide : 3 ≠ 2)), run_map,
    Run.open, run_bind, list]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, b]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_need, if_pos c]
  rfl
theorem sent3 (h3 : h.Sent C 3) {i} (hi : i < h.s.c.N) : h.run 3 i = h.run3 i ∧ h.sent 3 i = (h.run 2 i).opening := by
  have := (h3 i hi).symm.trans (result2 hC hd h0 h1 h2 hi)
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, Nat.lt_add_one, if_true, Sum.inl.injEq] at this
  exact this.1
theorem relay3 (h3 : h.Sent C 3) : (∃ y, h.relay 3 = some (.ok y)) ∧ (∀ n > 3, (h.seen n)[3]! = (range h.s.c.N).flatMap fun j => (h.run 3 j).opening) ∧
    ∀ i < h.s.c.N, h.reply 3 i = (range h.s.c.N).flatMap fun j => (h.run 3 j).opening := by
  have := relay_eq h 3 (by norm_num) (fun i => (h.run 3 i).opening) (fun _ _ => []) (fun i hi => by
      obtain ⟨a, b⟩ := sent3 hC hd h0 h1 h2 h3 hi
      rw [a, b]; simp [Honest.run3]) (fun i hi => by
      obtain ⟨-, v, -, e, -⟩ := sent2 hC hd h0 h1 h2 hi
      rw [(sent3 hC hd h0 h1 h2 h3 hi).1, Honest.run3, e]; exact opened_length ..)
    fun i _ j _ c => by rw [Setup.width, if_pos (by omega)]; rfl
  exact ⟨this.1, this.2.1, fun i hi => (this.2.2 i hi).trans (by simp)⟩
end Hon

end Refine.GlazeKeygen
