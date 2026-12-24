import Refine.GlazeKeygen.Proof.Late.Keys
/-! # Round 5 of an honest run -/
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
open Refine.Pingo (take num done need orElse ends within run_bind run_need run_orElse run_ends run_done run_take run_pure run_map run_within)
open Refine.Pingo.Witness (Eats)
open Hon
open Late

namespace Honest
variable (C : Crypto) (h : Honest)
def rho : Bytes := (toss h.sid h.coins).take 32
def salt : Bytes := (toss h.sid h.coins).drop 32
def wd (i : ℕ) : Held := ⟨h.s.c, h.sid, h.salt, i, fun H => (h.run 0 (h.s.c.dealer H)).k.seed H⟩
def uq (e : ℕ) : Fq := h.centre e
def tq : ℕ → Fq := h.s.c.image h.rho fun e => h.key e - h.centre e
def head : Bytes := h.s.did ++ h.sid ++ hashed "glaze/key-list" (h.sid ++ h.coms) 64 ++ h.salt ++ h.rho
/-- The record of the run, if u_0 is short. -/
def made : Bytes := h.head ++ pack h.s.c.centred h.uq ++ pack h.s.c.par.k h.tq
def Short : Prop := ∀ e < 256 * h.s.c.centred, |(h.uq e).valMinAbs| < 2 ^ 18
def openings : Bytes := (range h.s.c.N).flatMap fun j => (h.run 3 j).opening
def string (i : ℕ) : Bytes := let b := (h.tossed C i).body (kidOf h.made); two i ++ h.made ++ b ++ tagOf (kidOf h.made) i b
end Honest

namespace Late
variable {C} {h : Honest} (hC : Correct C h) (hd : h.Described C) (h0 : h.Sent C 0) (h1 : h.Sent C 1) (h2 : h.Sent C 2)
include hC hd h0
theorem got_wd (i) : ∀ H ∈ (h.wd i).held, h.got C i H = (h.wd i).seed H ∧ ((h.wd i).seed H).length = 32 := fun H hH => by
  have hN := (facts_of hd).sizes.2.2.1
  have : (h.wd i).seed H = h.mine (h.s.c.dealer H) H := by
    show (h.run 0 _).k.seed H = _
    rw [(sent0 hC hd h0 (dealer_mem hN (m_pos _) (List.mem_filter.1 hH).1).1).2.1]; rfl
  rw [this]; exact ⟨got_eq hN i hH, mine_length ..⟩
theorem tossed_wd (i) : let k := h.wd i; let k' := (h.tossed C i).k
    (∀ G, k.i ∈ G → k'.root G = k.root G ∧ k'.draw G = k.draw G) ∧ k'.seeds = k.seeds ∧ k'.drawn = k.drawn ∧ k'.dealt = k.dealt ∧ k'.weighed = k.weighed ∧
    (∀ S, k'.share S = k.share S ∧ k'.rest S = k.rest S) ∧ (∀ j, k'.common j = k.common j) ∧ (k'.Good ↔ k.Good) ∧ (k'.Checked ↔ k.Checked) :=
  Held.congr (k := h.wd i) (k' := (h.tossed C i).k) (facts_of hd).sizes.2.2.1 ⟨rfl, rfl, rfl, rfl⟩ fun H hH => (got_wd hC hd h0 i H hH).1
theorem root_swap (i j) : (h.tossed C i).pairRoot j = (h.tossed C j).pairRoot i := by
  refine ((tossed_wd hC hd h0 i).1 _ (Finset.mem_insert_self ..)).1.trans (Eq.trans ?_ ((tossed_wd hC hd h0 j).1 _ (Finset.mem_insert_self ..)).1.symm)
  show (h.wd i).root {i, j} = (h.wd j).root {j, i}
  rw [Finset.pair_comm]; rfl
include h1 h2
theorem world_eq (i) : h.world i = h.wd i := by
  obtain ⟨-, v, -, e, -⟩ := sent2 hC hd h0 h1 h2 (i := 0) (by have := (facts_of hd).sizes; omega)
  rw [Honest.world, e]; rfl
theorem parts_sum (v : ℕ → ℕ → Fq) (hv : ∀ i < h.s.c.N, ((h.tossed C i).part []).run = some (.ok (v i, []))) (c : h.s.c.Recentred) (e) :
    ∑ i ∈ Finset.range h.s.c.N, v i e = h.uq e := by
  have hN := (facts_of hd).sizes.2.2.1
  have sym (i j) : (h.tossed C i).mask j = (h.tossed C j).mask i := by
    unfold Run.mask
    rw [root_swap hC hd h0 i j]
    show Option.map _ (Glaze.draws (Glaze.firstKept _ _ (cshake _ (h.salt ++ le 8 (word {i, j}) ++ _))) _ _) = _
    rw [Finset.pair_comm]; rfl
  have z := cancel h.s.c.N (fun i j => ((((h.tossed C i).mask j).getD [])[e]! : ℕ)) fun i _ j _ => by rw [sym]
  have d : (∑ i ∈ Finset.range h.s.c.N, (h.wd i).dealt) e = (∑ H ∈ h.s.c.holders, (h.wd 0).value H) e := congrFun (dealt_sum (k := h.wd 0) hN) e
  rw [Finset.sum_congr rfl fun i hi => part_eq (r := h.tossed C i) c (hv i (Finset.mem_range.1 hi)) e, Finset.sum_add_distrib, Finset.sum_add_distrib]
  erw [z]
  rw [add_zero, add_comm, Honest.uq, Honest.centre, if_pos c, Honest.key, world_eq hC hd h0 h1 h2, Pi.add_apply, ← d, Finset.sum_apply, Finset.sum_apply]
  push_cast
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun i _ => by rw [(tossed_wd hC hd h0 i).2.2.2.1]
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨-, w, -, a, -⟩ := sent2 hC hd h0 h1 h2 (Finset.mem_range.1 hi)
    rw [a]; rfl
variable (h3 : h.Sent C 3)
include h3
theorem record_run : (h.s.record h.sid h.rho h.salt h.coms h.openings).run = some (if h.Short then .ok (h.made, []) else .error .Test) := by
  have F := facts_of hd
  have S := F.sizes
  choose! v hv using fun i (hi : i < h.s.c.N) => (sent2 hC hd h0 h1 h2 hi).2
  let img (j : ℕ) := h.s.c.image h.rho (h.tossed C j).k.weighed
  let y (j : ℕ) := (back h.s.c.centred (v j), back h.s.c.par.k (img j))
  have one (j) (hj : j ∈ range h.s.c.N) : Eats (do
      let op ← take h.s.opening
      need (hashed "glaze/key-commit" (h.sid ++ two j ++ op) 64 = slice h.coms 64 j) .Test
      within (op.take (h.s.opening - 32)) do pure (← unpack h.s.c.centred, ← unpack h.s.c.par.k)) (h.run 3 j).opening (y j) := by
    have hj : j < h.s.c.N := by simpa using hj
    have e : (h.run 3 j).opening = h.opened C j (v j) := by rw [(sent3 hC hd h0 h1 h2 h3 hj).1, Honest.run3, (hv j hj).2.1]; rfl
    rw [e]
    refine (Eats.take (opened_length ..)).bind1 ((Eats.need ?_).bind0 (.within ?_))
    · rw [Honest.coms, slice_range _ _ _ _ hj fun _ hi => own_length hC hd h0 h1 h2 hi, (hv j hj).2.1]; rfl
    · rw [Honest.opened, List.take_left' (by simp only [List.length_append, pack_length, Setup.opening]; omega)]
      exact eats_two _ _ _ _
  have all := Eats.mapM _ _ _ one []
  rw [List.append_nil] at all
  have ay (j) (hj : j < h.s.c.N) : ((range h.s.c.N).map y)[j]! = y j := range_at _ _ _ hj
  have al (e) (he : e < 256 * h.s.c.par.k) := aligned (k := h.wd 0) F h.rho e (fun j => ((range h.s.c.N).map y)[j]!.2 e) fun j hj => by
    rw [ay j hj]
    exact (back_eq he).trans (congrArg (h.s.c.image h.rho · e) (tossed_wd hC hd h0 j).2.2.2.2.1)
  have us (e) (he : e < 256 * h.s.c.centred) : (((range h.s.c.N).map y).map (·.1 e)).sum = h.uq e := by
    have c : h.s.c.Recentred := by by_contra n; simp [Class.centred, n] at he
    rw [List.map_map, Alg.sum_upTo, ← parts_sum hC hd h0 h1 h2 v (fun i hi => (hv i hi).1) c]
    exact Finset.sum_congr rfl fun _ _ => back_eq he
  unfold Setup.record
  rw [run_bind]
  erw [all]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_need]
  by_cases g : h.Short
  · rw [if_pos g, if_pos ⟨fun j hj e he => (al e he).1 j hj, fun e he => us e he ▸ g e he⟩]
    simp only [Option.bind_eq_bind, Option.bind_some, run_pure]
    refine congrArg (fun b => some (Except.ok (b, []))) ?_
    rw [Honest.made, pack_congr us]
    refine congrArg (h.head ++ pack h.s.c.centred h.uq ++ ·) (pack_congr fun e he => ?_)
    rw [Honest.tq, image_sub, Honest.key, world_eq hC hd h0 h1 h2]
    refine congrArg₂ (· - ·) (al e he).2 ?_
    split
    · rename_i c
      exact image_congr _ _ (fun n hn => us n (by rwa [Class.centred, if_pos c])) e
    · rename_i c
      have := image_smul h.s.c h.rho 0 0 e
      rw [zero_mul, zero_smul] at this
      rw [← this, Honest.centre, if_neg c]
      exact congrArg (h.s.c.image h.rho · e) (funext fun _ => by simp)
  · rw [if_neg g, if_neg fun c => g fun e he => us e he ▸ c.2 e he]; rfl
theorem forms (g : h.Short) : h.Forms h.made := by
  unfold Honest.Forms Setup.relayed
  rw [run_bind, run_need, if_pos (by simp [Honest.seen])]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [(relay0 hC hd h0).2.1 4 (by norm_num), (relay1 hC hd h0 h1).2.1 4 (by norm_num), (relay2 hC hd h0 h1 h2).2.1 4 (by norm_num),
    (relay3 hC hd h0 h1 h2 h3).2.1 4 (by norm_num), run_within]
  erw [record_run hC hd h0 h1 h2 h3]
  rw [if_pos g]; rfl
theorem result3 {i} (hi : i < h.s.c.N) : h.result C 3 i = some (if h.Short then
    (h.sign C h.made i).elim (.error .Own) fun y => .ok (.inr (h.made, h.string C i, y), []) else .error .Test) := by
  obtain ⟨-, v, -, e, -⟩ := sent2 hC hd h0 h1 h2 hi
  unfold Honest.result
  rw [(relay3 hC hd h0 h1 h2 h3).2.2 i hi, (sent3 hC hd h0 h1 h2 h3 hi).1, Honest.run3, e, Run.reply, if_neg (lt_irrefl 4), run_map, Run.certify, run_bind]
  erw [record_run hC hd h0 h1 h2 h3]
  split
  · simp only [Option.bind_eq_bind, Option.bind_some]
    rw [run_bind, run_orElse]
    show Option.map _ (some ((h.sign C h.made i).elim _ _) >>= _) = _
    cases h.sign C h.made i <;> rfl
  · rfl
theorem sent4 (h4 : h.Sent C 4) : h.Short ∧ ∀ i < h.s.c.N, h.sign C h.made i = some (h.sent 4 i) ∧ h.record i = h.made ∧ h.stored i = h.string C i := by
  have one (i) (hi : i < h.s.c.N) : h.Short ∧ h.sign C h.made i = some (h.sent 4 i) ∧ h.record i = h.made ∧ h.stored i = h.string C i := by
    have := (h4 i hi).symm.trans (result3 hC hd h0 h1 h2 h3 hi)
    rw [if_neg (lt_irrefl 3)] at this
    by_cases g : h.Short
    · rw [if_pos g] at this
      cases s : h.sign C h.made i <;> rw [s] at this
      · cases this
      · simp only [Option.elim, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, Sum.inr.injEq] at this
        exact ⟨g, by rw [this.1.2.2], this.1.1, this.1.2.1⟩
    · rw [if_neg g] at this; cases this
  exact ⟨(one 0 (by have := (facts_of hd).sizes; omega)).1, fun i hi => (one i hi).2⟩
theorem relay4 (h4 : h.Sent C 4) : (∃ y, h.relay 4 = some (.ok y)) ∧ (h.seen 5)[4]! = (range h.s.c.N).flatMap (h.sent 4) ∧
    (∀ i < h.s.c.N, h.reply 4 i = (range h.s.c.N).flatMap (h.sent 4)) ∧
    ∀ i < h.s.c.N, (h.sent 4 i).length = 4627 ∧ C.verify (h.s.identity i) context (kidOf h.made ++ two i) (h.sent 4 i) := by
  obtain ⟨g, s⟩ := sent4 hC hd h0 h1 h2 h3 h4
  have v (i) (hi : i < h.s.c.N) := hC.sign _ (forms hC hd h0 h1 h2 h3 g) i hi _ (s i hi).1
  have := relay_eq h 4 (by norm_num) (h.sent 4) (fun _ _ => []) (fun i _ => by simp) (fun i hi => (v i hi).1)
    fun i _ j _ c => by rw [Setup.width, if_pos (by omega)]; rfl
  exact ⟨this.1, this.2.1 5 (by norm_num), fun i hi => (this.2.2 i hi).trans (by simp), v⟩
end Late

end Refine.GlazeKeygen
