import Refine.GlazeKeygen.Proof.Early.Tools
/-! # An honest run, rounds 1 and 2 -/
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
/-- The values of round 1. -/
def blank (i : ℕ) : Run := ⟨h.s, h.seed i, hashed "glaze/key-run" (h.seed i ++ h.s.did ++ two i ++ le 4 (h.count i) ++ h.fresh i) 64, 1,
  ⟨h.s.c, [], [], i, fun _ => []⟩, [], [], [], [], []⟩
def coin (i : ℕ) : Bytes := (h.blank i).draw 0 0 64
def cm (i : ℕ) : Bytes := hashed "glaze/key-coin" (h.s.did ++ two i ++ h.coin i) 64
def mine (i H : ℕ) : Bytes := if h.s.c.dealer H = i then (h.blank i).draw 1 ((h.blank i).k.held.idxOf H) 32 else .replicate 32 0
def link (i j : ℕ) : Bytes × Bytes := (C.encaps (h.s.kem j) (h.draw i 2 j)).getD ([], [])
def both (i j : ℕ) : List ℕ := (h.blank i).k.held.filter fun H => h.s.c.dealer H = i ∧ H.testBit j
def plain (i j : ℕ) : Bytes := (h.both i j).flatMap (h.mine i)
def key' (i j : ℕ) : Bytes := Run.keyed h.s.did i j (h.cm i) (h.link C i j)
def sealed (i j : ℕ) : Bytes := xor (h.plain i j) (hashed "glaze/key-pad" (h.key' C i j) (h.plain i j).length)
def parcel (i j : ℕ) : Bytes := (h.link C i j).1 ++ h.sealed C i j ++ hashed "glaze/key-tag" (h.key' C i j ++ h.sealed C i j) 32
def run0 (i : ℕ) : Run :=
  { h.blank i with own := h.cm i, sent := (others h.s.c.N i).map (h.link C i), k := { (h.blank i).k with seed := h.mine i } }
def cms : Bytes := (range h.s.c.N).flatMap h.cm
/-- The values of round 2. -/
def took (s : (ℕ → Bytes) × List (Bytes × Bytes)) (i j : ℕ) : (ℕ → Bytes) × List (Bytes × Bytes) :=
  (fun H => if H ∈ h.both j i then h.mine j H else s.1 H, s.2 ++ [h.link C j i])
def got (i : ℕ) : ℕ → Bytes := ((others h.s.c.N i).foldl (fun s j => h.took C s i j) (h.mine i, [])).1
def run1 (i : ℕ) : Run := { h.run0 C i with listed := h.cms, k := ⟨h.s.c, h.s.view h.cms, [], i, h.got C i⟩, round := 2 }
/-- All seeds, under some names. -/
def whole (sid salt : Bytes) (i : ℕ) : Held := ⟨h.s.c, sid, salt, i, fun H => h.mine (h.s.c.dealer H) H⟩
end Honest

namespace Hon
variable {C} {h : Honest}
theorem mine_length (i H) : (h.mine i H).length = 32 := by unfold Honest.mine Run.draw; split <;> simp [Pingo.Rl.hashed_length]
theorem plain_length (i j) : (h.plain i j).length = 32 * (h.both i j).length := Pingo.Rl.flat_length _ _ _ fun _ _ => mine_length ..
theorem cm_length (i) : (h.cm i).length = 64 := Pingo.Rl.hashed_length ..
theorem coin_length (i) : (h.coin i).length = 64 := Pingo.Rl.hashed_length ..
theorem facts_of (hd : h.Described C) : Facts h.s.c := by
  obtain ⟨-, -, ⟨_, _, e⟩, -⟩ := setup_ok hd
  exact facts e
theorem both_eq (hN : h.s.c.N ≤ 25) (i j : ℕ) : h.both i j = h.s.c.ordered.filter (fun H => h.s.c.dealer H = i ∧ H.testBit j) ∧
    h.both i j = (h.blank j).k.held.filter (h.s.c.dealer · = i) := by
  have a : h.both i j = h.s.c.ordered.filter (fun H => h.s.c.dealer H = i ∧ H.testBit j) := by
    unfold Honest.both Held.held
    rw [List.filter_filter]
    refine List.filter_congr fun H hH => ?_
    have := (dealer_mem hN (m_pos _) hH).2
    by_cases c : h.s.c.dealer H = i
    · subst c; simp [Honest.blank, this]
    · simp [c]
  refine ⟨a, a.trans ?_⟩
  unfold Held.held
  rw [List.filter_filter]
  exact List.filter_congr fun H _ => by simp [Honest.blank]
theorem took_fold (i : ℕ) (l : List ℕ) (s) : (l.foldl (fun s j => h.took C s i j) s).2 = s.2 ++ l.map (h.link C · i) ∧
    ∀ H, (l.foldl (fun s j => h.took C s i j) s).1 H =
      if h.s.c.dealer H ∈ l ∧ H ∈ h.both (h.s.c.dealer H) i then h.mine (h.s.c.dealer H) H else s.1 H := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    refine ⟨by rw [(ih _).1]; simp [Honest.took], fun H => ?_⟩
    rw [(ih _).2]
    have d : H ∈ h.both a i → h.s.c.dealer H = a := fun m => (of_decide_eq_true (List.mem_filter.1 m).2).1
    by_cases c : h.s.c.dealer H = a
    · subst c; by_cases m : H ∈ h.both (h.s.c.dealer H) i <;> simp [Honest.took, m]
    · have m : H ∉ h.both a i := fun m => c (d m)
      simp [Honest.took, m, c]
theorem got_eq (hN : h.s.c.N ≤ 25) (i : ℕ) {H} (hH : H ∈ (h.blank i).k.held) : h.got C i H = h.mine (h.s.c.dealer H) H := by
  rw [Honest.got, (took_fold ..).2]
  split
  · rfl
  · rename_i c
    by_contra e
    have hm := List.mem_filter.1 hH
    refine c ⟨mem_others.2 ⟨(dealer_mem hN (m_pos _) hm.1).1, fun e' => e (by rw [e'])⟩, ?_⟩
    rw [(both_eq hN ..).2]
    exact List.mem_filter.2 ⟨hH, by simp⟩

variable (hC : Correct C h) (hd : h.Described C)
include hC
theorem link_facts {i j} (hi : i < h.s.c.N) (hj : j < h.s.c.N) (ne : i ≠ j) : C.encaps (h.s.kem j) (h.draw i 2 j) = some (h.link C i j) ∧
    (h.link C i j).1.length = 1568 ∧ C.decaps (hashed "glaze/enrol-kem" (h.seed j) 64) (h.link C i j).1 = some (h.link C i j).2 := by
  obtain ⟨y, e, a, -, b⟩ := hC.kem i hi j hj ne
  rw [Honest.link, show C.encaps (h.s.kem j) (h.draw i 2 j) = some y from e]
  exact ⟨rfl, a, b⟩
include hd
theorem begin_eq (i) (a : Admits C h.s (h.seed i) i (h.count i) (h.fresh i)) : (begin C (h.seed i) i h.s.desc (h.count i) (h.fresh i) []).run =
    some (.ok ((h.run0 C i, h.cm i ++ (others h.s.c.N i).flatMap (h.parcel C i)), [])) := by
  have one (j) (hj : j ∈ others h.s.c.N i) : Eats (do
      let l ← orElse .Refused (C.encaps (h.s.kem j) ((h.blank i).draw 2 j 32))
      let x := Run.keyed h.s.did i j (h.cm i) l
      let sealed := xor (h.plain i j) (hashed "glaze/key-pad" x (h.plain i j).length)
      pure (l, l.1 ++ sealed ++ hashed "glaze/key-tag" (x ++ sealed) 32)) [] (h.link C i j, h.parcel C i j) :=
    Eats.last (.orElse (link_facts hC a.1 (mem_others.1 hj).1 (mem_others.1 hj).2.symm).1)
  have := ((Eats.need (e := .Refused) a).bind0 (f := fun _ => _) (Eats.last (f := fun y : List ((Bytes × Bytes) × Bytes) =>
    (({ h.blank i with own := h.cm i, sent := y.map (·.1), k := { (h.blank i).k with seed := h.mine i } } : Run), h.cm i ++ y.flatMap (·.2)))
    (Eats.mapM0 _ _ one))) []
  unfold begin
  rw [run_bind, hd]
  refine this.trans ?_
  simp only [List.map_map, List.flatMap_map]
  rfl
omit hC in
theorem begin_admits {i y} (e : (begin C (h.seed i) i h.s.desc (h.count i) (h.fresh i) []).run = some (.ok y)) :
    Admits C h.s (h.seed i) i (h.count i) (h.fresh i) := by
  unfold begin at e
  rw [run_bind, hd] at e
  simp only [Option.bind_eq_bind, Option.bind_some] at e
  rw [run_bind, run_need] at e
  by_contra c
  rw [if_neg c] at e
  cases e
theorem sent0 (h0 : h.Sent C 0) {i} (hi : i < h.s.c.N) : Admits C h.s (h.seed i) i (h.count i) (h.fresh i) ∧ h.run 0 i = h.run0 C i ∧
    h.sent 0 i = h.cm i ++ (others h.s.c.N i).flatMap (h.parcel C i) := by
  have a := begin_admits hd (h0 i hi)
  have := (h0 i hi).symm.trans (begin_eq hC hd i a)
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at this
  exact ⟨a, this.1.1, this.1.2⟩
theorem relay0 (h0 : h.Sent C 0) : (∃ y, h.relay 0 = some (.ok y)) ∧ (∀ n > 0, (h.seen n)[0]! = h.cms) ∧
    ∀ j < h.s.c.N, h.reply 0 j = h.cms ++ (others h.s.c.N j).flatMap (h.parcel C · j) := by
  refine relay_eq h 0 (by norm_num) h.cm (h.parcel C) (fun i hi => (sent0 hC hd h0 hi).2.2) (fun i _ => cm_length i) fun i hi j hj c => ?_
  rw [Setup.width, if_neg (by omega), if_pos rfl, ← (both_eq (facts_of hd).sizes.2.2.1 i j).1, ← plain_length]
  simp only [Honest.parcel, Honest.sealed, List.length_append, xor_length, Pingo.Rl.hashed_length, (link_facts hC hi hj (by omega)).2.1]
theorem result0 (h0 : h.Sent C 0) {i} (hi : i < h.s.c.N) : h.result C 0 i = some (.ok (.inl (h.run1 C i,
    h.coin i ++ (others h.s.c.N i).flatMap fun j => (h.run1 C i).same i j j (h.link C j i)), [])) := by
  have hN := (facts_of hd).sizes.2.2.1
  have list : Eats (h.run0 C i).list h.cms h.cms :=
    (Eats.take (range_length _ _ _ fun j _ => cm_length j)).bind1 ((Eats.need (slice_range _ _ _ _ hi fun j _ => cm_length j)).bind0 (.pure _))
  have one (s : (ℕ → Bytes) × List (Bytes × Bytes)) (j) (hj : j ∈ others h.s.c.N i) : Eats (do
      let mine := (h.blank i).k.held.filter (h.s.c.dealer · = j)
      let ct ← take 1568
      let sealed ← take (32 * mine.length)
      let ss ← orElse .Malformed (C.decaps (hashed "glaze/enrol-kem" (h.seed i) 64) ct)
      let x := Run.keyed h.s.did j i (slice h.cms 64 j) (ct, ss)
      need ((← take 32) = hashed "glaze/key-tag" (x ++ sealed) 32) .Test
      let plain := xor sealed (hashed "glaze/key-pad" x sealed.length)
      pure (fun H => if H ∈ mine then slice plain 32 (mine.idxOf H) else s.1 H, s.2 ++ [(ct, ss)])) (h.parcel C j i) (h.took C s i j) := by
    have hj := (mem_others.1 hj).1
    obtain ⟨-, l1, l2⟩ := link_facts hC hj hi (by first | omega | exact (mem_others.1 ‹_›).2 | exact (mem_others.1 ‹_›).2.symm)
    have ls : (h.sealed C j i).length = (h.plain j i).length := xor_length ..
    simp only [← (both_eq hN j i).2, Honest.cms, slice_range _ _ _ _ hj fun j _ => cm_length (h := h) j]
    rw [Honest.parcel, List.append_assoc]
    refine (Eats.take l1).bind ((Eats.take (ls.trans (plain_length ..))).bind ((Eats.orElse l2).bind0
      ((Eats.take (Pingo.Rl.hashed_length ..)).bind1 ((Eats.need rfl).bind0 ?_))))
    have : xor (h.sealed C j i) (hashed "glaze/key-pad" (h.key' C j i) (h.sealed C j i).length) = h.plain j i := by
      rw [ls]; exact xor_xor _ _ (by rw [Pingo.Rl.hashed_length])
    show Eats (pure (fun H => if H ∈ h.both j i then slice (xor (h.sealed C j i) (hashed "glaze/key-pad" (h.key' C j i) (h.sealed C j i).length)) 32
      ((h.both j i).idxOf H) else s.1 H, s.2 ++ [h.link C j i])) [] _
    rw [this]
    have : (fun H => if H ∈ h.both j i then slice (h.plain j i) 32 ((h.both j i).idxOf H) else s.1 H) =
        fun H => if H ∈ h.both j i then h.mine j H else s.1 H := funext fun H => by
      split
      · rename_i m
        rw [Honest.plain, Pingo.Rl.slice_flat _ _ _ _ (List.idxOf_lt_length_iff.2 m) fun _ _ => mine_length .., List.getElem_idxOf]
      · rfl
    rw [this]
    exact .pure _
  unfold Honest.result
  rw [(sent0 hC hd h0 hi).2.1, (relay0 hC hd h0).2.2 i hi, Run.reply, if_pos (show (h.run0 C i).round < 4 from (by decide : 1 < 4)),
    if_pos (show (h.run0 C i).round = 1 from rfl), run_map, Run.compare, run_bind, list]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have := eats_foldlM _ _ _ one (h.mine i, []) []
  rw [List.append_nil] at this
  rw [run_bind]
  erw [this]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some, run_pure, Option.map_some, (took_fold ..).1, List.nil_append]
  erw [zip_flat]
  rfl
end Hon

end Refine.GlazeKeygen
