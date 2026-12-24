import Refine.GlazeLasting.Statement.Joins
import Refine.GlazeLasting.Proof.Store.Returns
import Refine.GlazeJoined.Proof.Rules.Adds
import Refine.GlazeJoined.Proof.Rules.Gates
import Refine.GlazeJoined.Proof.Coord.Calls
import Refine.MoulinUnaided.Proof.Bytes
/-! # A signer reads what the coordinator writes -/
noncomputable section
namespace Refine.GlazeLasting.Desk.Meet
open Rust Classical
open Common (Bytes)
open Glaze (F Four two four Parse)
open GlazeJoined (Setting cut head packF unpackF verified)
open MoulinUnaided.Wire (packMod readMod Fits)
open Store (piece flat_len after)

theorem head_length {sid : Bytes} (b) (h : 8 ≤ sid.length) : (head sid b).length = 12 := by simp [head]; omega
theorem digits_eq {b : ℕ} (hb : 0 < b) : ∀ (x : List ℕ) (N : ℕ), N < b ^ x.length → (∀ i (h : i < x.length), N / b ^ i % b = x[i]) → N = Nat.ofDigits b x
  | [], N, h, _ => by simpa using h
  | a :: x, N, h, d => by
    rw [Nat.ofDigits_cons, ← digits_eq hb x (N / b) (by rw [Nat.div_lt_iff_lt_mul hb]; simpa [pow_succ] using h) fun i hi => by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact d (i + 1) (by simpa using hi), show a = N % b by have := d 0 (by simp); rw [pow_zero, Nat.div_one] at this; exact this.symm, Nat.mod_add_div]
theorem packF_length (x : List F) : (packF x).length = (44 * x.length + 7) / 8 := by rw [packF, Glaze.pack_length, List.length_map, mul_comm]
theorem packs (x : List F) : packMod x = packF x := by
  have small : ∀ v ∈ x.map ZMod.val, v < 2 ^ 44 := fun v m => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; exact (ZMod.val_lt y).trans (by decide)
  have u := Glaze.unpack_pack 44 _ small
  unfold Glaze.unpack at u
  split at u
  swap; · cases u
  next c =>
  have e := digits_eq (b := 2 ^ 44) (by norm_num) (x.map ZMod.val) _ (by rw [← pow_mul, mul_comm]; exact c.2) fun i h => by
    have := List.getElem_of_eq (Option.some.inj u) (i := i) (by simpa using h)
    rw [List.getElem_map, List.getElem_range, pow_mul] at this; exact this
  have lt (y : Bytes) : ∀ v ∈ y.map Fin.val, v < 256 := by simp
  refine List.map_injective_iff.2 Fin.val_injective (Nat.ofDigits_inj_of_len_eq (b := 256) (by norm_num) ?_ (lt _) (lt _) ?_)
  · simp [packMod, MoulinUnaided.Wire.pack, packF_length, MoulinUnaided.Wire.bitsOf_P, mul_comm]
  · rw [packMod, MoulinUnaided.Wire.bitsOf_P, MoulinUnaided.Wire.number_pack small]; exact e.symm
theorem cut_flat {α} {w} (f : α → Bytes) (l : List α) (h : ∀ x ∈ l, (f x).length = w) (rest : Bytes) : cut w l.length (l.flatMap f ++ rest) = l.map f :=
  List.ext_getElem (by simp [cut]) fun i h1 h2 => by
    simp only [cut, List.getElem_map, List.getElem_range]; exact piece f l h i (by simpa using h2) rest
theorem two_number {n} (h : n < 2 ^ 16) : number (two n) = n := by rw [two, number_le, Nat.mod_eq_of_lt (by omega)]
theorem mapM_all {α β γ} (f : β → Option γ) (g : α → β) (k : α → γ) : ∀ l : List α, (∀ x ∈ l, f (g x) = some (k x)) → (l.map g).mapM f = some (l.map k)
  | [], _ => rfl
  | a :: l, h => by rw [List.map_cons, List.mapM_cons, h a (by simp), mapM_all f g k l fun x m => h x (by simp [m])]; rfl

theorem heads : Heads := fun _ p b rest h1 h2 h3 => by
  have l : (p.run.sid.take 8).length = 8 := by simp; omega
  simp only [Sign.Pool.block, need_then]
  rw [if_pos (by rw [List.length_append, head_length b h1]; omega), head, List.append_assoc, List.drop_left' l, List.take_left' l, List.take_left' (le_length 4 b),
    number_le, Nat.mod_eq_of_lt (by omega), if_pos ⟨rfl, h2⟩]; rfl
theorem proves : Proves := by
  intro Γ B k group path h1 h2 h3 h4 h5 h6 h7 h8 h9
  have l0 := head_length B.d.block h1
  have l1 : (two k).length = 2 := le_length ..
  have l2 : path.flatten.length = 64 * Glaze.depth Γ.per := by rw [← List.flatMap_id, flat_len id path h7, h6]
  have l3 := packF_length B.d.scores[k]!
  rw [h9] at l3
  have c := cut_flat id path h7 (B.d.seeds ++ (packF B.d.scores[k]! ++ two group))
  rw [List.flatMap_id, List.map_id, h6] at c
  simp only [Sign.readCall, Block.proveRequest, GlazeJoined.Desk.proveRequest, if_neg (not_le.2 h2), List.append_assoc]
  rw [show guard _ = some () from if_pos (by simp only [List.length_append, l0, l1, h5, h8, l3, two, le_length]; rw [l2]; omega), List.drop_left' l0, List.take_left' l1,
    show 14 = 12 + 2 from rfl, after _ _ l0, List.drop_left' l1, after _ _ h5, List.drop_left' l2, List.drop_left' h8, List.drop_left' l3, List.take_left' l3,
    List.take_left' h5, List.drop_left' h5, c, List.take_left' h8, ← h9, GlazeJoined.Rules.unpackF_packF, two_number h3, two_number h4]
  rfl
theorem mapM_length {α β} (f : α → Option β) : ∀ {l : List α} {u}, l.mapM f = some u → u.length = l.length
  | [], _, h => by cases h; rfl
  | a :: l, u, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, v, e, rfl⟩ := h
    simp [mapM_length f e]
theorem wide (node : Bytes → Bytes → Bytes) (h : ∀ a b, (node a b).length = 64) (x : List Bytes) (hx : ∀ a ∈ x, a.length = 64) :
    ∀ j, ∀ a ∈ (GlazeJoined.up node)^[j] x, a.length = 64
  | 0 => hx
  | j + 1 => fun a m => by rw [Function.iterate_succ_apply', GlazeJoined.up] at m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact h _ _
theorem lengths : Lengths := by
  intro H Γ sid set b x M y picks z d hs ht e d₁ d₂ p1 p2
  simp only [GlazeJoined.Desk.start, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, g, v, -, rfl⟩ := e
  have g : x.length = set.length := by by_contra c; rw [guard, if_neg fun h => c h.1] at g; cases g
  simp only [d₂, d₁, GlazeJoined.Desk.takeSeeds] at p1 p2 ⊢
  split at p1
  swap; · cases p1
  next c =>
  simp only [if_pos c, GlazeJoined.Desk.scoreRequest, GlazeJoined.Desk.takeScores] at p2 ⊢
  split at p2
  swap; · cases p2
  next u eu =>
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at eu
  obtain ⟨_, g', eu⟩ := eu
  have g' : z.length = x.length := by by_contra c; rw [guard, if_neg fun h => c (by simpa using h.1)] at g'; cases g'
  have lu : u.length = z.length := mapM_length _ eu
  refine ⟨by simp, fun k hk => ⟨?_, ?_, fun a m => ?_, ?_, by simp [hk, lu, g', g, ht]⟩⟩
  · rw [getElem!_pos _ k (by simpa using hk), List.getElem_map, Glaze.pack_length]; simp [Setting.cb, Setting.cells]; omega
  · simp [Glaze.path, GlazeJoined.levels]
  · generalize hl : List.map _ (List.zipIdx _) = leaves at m
    have ll : leaves.length = Γ.per := by simp [← hl]
    obtain ⟨s1, s2⟩ := GlazeJoined.Coord.levels_shape (GlazeJoined.sumNode H) 64 leaves
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
    rw [s1, Nat.add_sub_cancel, List.mem_range] at hj
    have top : k < 2 ^ Glaze.depth leaves.length := (ll ▸ hk).trans_le (Nat.le_pow_clog (by norm_num) _)
    have lt : k / 2 ^ j ^^^ 1 < 2 ^ (Glaze.depth leaves.length - j) := Nat.xor_lt_two_pow (by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hj.le]; exact top) (Nat.one_lt_two_pow (by omega))
    rw [getElem!_pos (GlazeJoined.levels _ _ _)[j]! _ (by rw [s2 j hj.le]; exact lt)]
    refine wide (GlazeJoined.sumNode H) (fun _ _ => by simp [GlazeJoined.sumNode, GlazeJoined.short, Mldsa.read]) _ ?_ j _ (by
      have := List.getElem_mem (l := (GlazeJoined.levels (GlazeJoined.sumNode H) 64 leaves)[j]!) (by rw [s2 j hj.le]; exact lt)
      refine Eq.subst (motive := fun l => _ ∈ l) ?_ this
      rw [GlazeJoined.levels, Glaze.range_get _ (by omega)])
    intro a m
    rcases List.mem_append.1 m with m | m
    · rw [← hl] at m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; simp [GlazeJoined.sumLeaf, Glaze.digest, Mldsa.read]
    · rw [List.eq_of_mem_replicate m]; simp [GlazeJoined.zeros]
  · have ly : y.length = x.length := by simpa using c.1
    rw [← List.flatMap_id, flat_len (w := 32) id y fun a m => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; have := (c.2 i hi).1; rwa [getElem!_pos y i hi, hs] at this, ly, g, ht]
theorem weighs : Weighs := by
  intro _ p B tossed xs c t m h1 h2 h3 h4 h5
  have l22 (x : Sent) : (packF (List.ofFn x.link)).length = 22 := by rw [packF_length]; simp
  have lw x (h : x ∈ xs) : (packF x.shares).length = (44 * p.count + 7) / 8 := by rw [packF_length, (h5 x h).2.1]
  have a x : (Sent.bytes x).take 22 = packF (List.ofFn x.link) := by simp only [Sent.bytes, List.append_assoc]; exact List.take_left' (l22 x)
  have b x (h : x ∈ xs) : ((Sent.bytes x).drop 22).take m = x.string := by
    simp only [Sent.bytes, List.append_assoc]; rw [List.drop_left' (l22 x), List.take_left' (h5 x h).1]
  have d x (h : x ∈ xs) : (Sent.bytes x).drop (22 + m) = packF x.shares ++ x.rest := by
    simp only [Sent.bytes, List.append_assoc]; rw [after _ _ (l22 x), List.drop_left' (h5 x h).1, packs]
  have u (x : Sent) : unpackF 4 (packF (List.ofFn x.link)) = some (List.ofFn x.link) := by simpa using GlazeJoined.Rules.unpackF_packF (List.ofFn x.link)
  set S := (List.range p.count).map fun i => (xs.map (·.shares[i]!)).sum with hS
  have lS : S.length = p.count := by simp [hS]
  have l1 : (xs.flatMap fun x => packF (List.ofFn x.link)).length = 22 * t := flat_len _ _ fun x _ => l22 x
  have l2 : (xs.flatMap (·.string)).length = m * t := flat_len _ _ fun x h => (h5 x h).1
  refine ⟨(xs.flatMap fun x => packF (List.ofFn x.link)) ++ (xs.flatMap (·.string) ++ packF S), ?_, ?_, ?_, ?_⟩
  · simp only [Block.weighRequest]
    rw [show guard _ = some () from if_pos ⟨by simp [h2, t], List.forall_mem_map.2 fun x h => by
        have := h5 x h
        simp only [Sent.bytes, List.length_append, l22, packs, lw x h, this.1]
        exact ⟨by omega, fun e => by rw [this.2.2 e]; rfl⟩⟩,
      show guard _ = some () from if_pos (List.forall_mem_map.2 fun x _ => by rw [a, u]; rfl),
      mapM_all _ _ (·.shares) xs fun x h => by rw [d x h, List.take_left' (lw x h), ← (h5 x h).2.1, GlazeJoined.Rules.unpackF_packF]]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.flatMap_map, List.map_map, a, List.append_assoc]
    rw [List.flatMap_congr b, List.map_congr_left (l := xs) (g := Sent.rest) fun x h => by
      show (Sent.bytes x).drop _ = _
      rw [← List.drop_drop, d x h, List.drop_left' (lw x h)]]
    rfl
  · simp only [List.length_append, l1, l2, packF_length, lS, Sign.Pool.sumsBytes]; ring
  · rw [List.drop_left' l1, List.take_left' l2]
  · have c' := cut_flat (fun x : Sent => packF (List.ofFn x.link)) xs (fun x _ => l22 x) []
    rw [List.append_nil] at c'
    simp only [Sign.Pool.readSums]
    rw [List.take_left' l1, Nat.add_mul, after _ _ l1, List.drop_left' l2, h3, c', mapM_all _ _ (·.link) xs fun x _ => by
      rw [u]; exact congrArg some (funext fun j => by fin_cases j <;> rfl), ← packs]
    show need _ _ >>= _ = _
    rw [need_then, if_pos (lS ▸ MoulinUnaided.Wire.fits_pack S), need_then, if_pos h4, MoulinUnaided.Wire.read_pack (fun n => by rw [MoulinUnaided.Wire.bitsOf_P]; omega)]; rfl
theorem opens : Opens := fun B xs h1 h2 => by
  have c := cut_flat id xs h2 []
  rw [List.append_nil, List.flatMap_id, List.map_id] at c
  refine ⟨xs.flatten, ?_, by rw [← List.flatMap_id, flat_len id xs h2], c⟩
  rw [Block.openRequest, show guard _ = some () from if_pos ⟨h1.symm, h2⟩]; rfl
theorem frames (π : ℕ → Bytes) (h : ∀ l, (π l).length < 2 ^ 16) : ∀ (l i : List ℕ), i.length = l.length →
    (i.mapM fun _ => do Parse.take (← Parse.num 2) : Parse _).run (l.flatMap fun x => two (π x).length ++ π x) = some (l.map π, [])
  | [], [], _ => rfl
  | x :: l, _ :: i, e => by
    have l2 : (two (π x).length).length = 2 := le_length ..
    have t {n} (a b : Bytes) (e : a.length = n) : Parse.take n (a ++ b) = some (a, b) := by
      rw [Parse.take, if_pos (by simp; omega), List.take_left' e, List.drop_left' e]
    have := frames π h l i (by simpa using e)
    simp only [List.mapM_cons, List.flatMap_cons, List.append_assoc, StateT.run, Parse.num, Bind.bind, StateT.bind, Functor.map, StateT.map, t _ _ l2, Option.bind_some,
      Pure.pure, two_number (h x), t _ _ rfl, StateT.pure] at this ⊢
    rw [this]; rfl
theorem others {t l j} (hl : l < t) (hj : j < t) (ne : l ≠ j) : ∃ h, ((List.range t).erase l)[if l < j then j - 1 else j]'h = j := by
  rw [List.erase_eq_eraseIdx_of_idxOf (i := l) (by have := List.Nodup.idxOf_getElem (List.nodup_range (n := t)) l (by simpa using hl); rwa [List.getElem_range] at this)]
  refine ⟨by rw [List.length_eraseIdx_of_lt (by simpa using hl), List.length_range]; split <;> omega, ?_⟩
  rw [List.getElem_eraseIdx]; split_ifs <;> simp <;> omega
theorem answers : Answers := by
  intro Γ B w tossed m π t hm hπ hp hq
  have le l (h : l < t) : ((List.range t).erase l).length = t - 1 := by rw [List.length_erase_of_mem (List.mem_range.2 h), List.length_range]
  have lf l (h : l < t) (f : ℕ → Bytes) (hf : ∀ j, (f j).length = w) : (((List.range t).erase l).flatMap f).length = (t - 1) * w := by
    rw [flat_len f _ fun j _ => hf j, le l h, mul_comm]
  set R := (List.range t).map fun l => ((List.range t).erase l).flatMap (m l) ++ if tossed then π l else [] with hR
  have pf : (if tossed then R.map (·.drop ((t - 1) * w)) else B.proofs) = (List.range t).map π := by
    split
    · next c => rw [hR, List.map_map]; exact List.map_congr_left fun l h => by simp only [Function.comp, if_pos c]; exact List.drop_left' (lf l (List.mem_range.1 h) _ (hm l))
    · next c => exact hq c
  have at' l (h : l < t) : ((List.range t).map π)[l]! = π l := by simp [h]
  have low j (h : j < t) : ∀ l ∈ verified j t Γ.T, l < t := fun l e => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 e; exact Nat.mod_lt _ (by omega)
  simp only [Block.answerRequests]
  rw [show guard _ = some () from if_pos ⟨by simp [hR, t], hp, List.forall_mem_map.2 fun l h => by
      rw [List.length_append, lf l (List.mem_range.1 h) _ (hm l)]; exact ⟨Nat.le_add_right _ _, fun c => by rw [if_neg c]; rfl⟩⟩, pf,
    show guard _ = some () from if_pos fun j h l e => by rw [at' l (low j h l e)]; exact hπ l]
  refine ⟨_, rfl, by simp [t], fun j h => ⟨_, (verified j t Γ.T).flatMap fun l => two (π l).length ++ π l, ?_, rfl, lf j h _ (hm · j), ?_⟩⟩
  · rw [getElem!_pos _ j (by simpa using h), List.getElem_map, List.getElem_range]
    refine congrArg₂ _ (congrArg _ (List.flatMap_congr fun l e => ?_)) (List.flatMap_congr fun l e => by rw [at' l (low j h l e)])
    obtain ⟨ne, hl⟩ := (List.Nodup.mem_erase_iff List.nodup_range).1 e
    obtain ⟨k, e'⟩ := others (List.mem_range.1 hl) h ne
    rw [getElem!_pos R l (by simpa [hR] using hl)]
    simp only [hR, List.getElem_map, List.getElem_range]
    rw [piece (m l) _ (fun _ _ => hm _ _) _ k, e']
  · rw [GlazeJoined.Pool.framed, Parse.all, frames π hπ _ _ (by simp)]; rfl
theorem _root_.Refine.GlazeLasting.Desk.joins : Joins := ⟨fun _ b => head_length b, heads, proves, lengths, weighs, opens, answers, GlazeJoined.Masks.adds⟩
end Refine.GlazeLasting.Desk.Meet
