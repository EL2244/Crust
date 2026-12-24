import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Plan
/-! # How a party reads the replies of key generation -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open MoulinHelped.ByteMove.Two.Walk MoulinHelped.Byte

theorem places : placed tK (everyone tK) = [s0, s1, s2] := by
  rw [placed, everyone, kind.old, kind.new, union_empty, sdiff_empty, inter_empty, sort_empty, sorted]; rfl
theorem reads_first (a : Seat Tri) (i b) (ht : a.proc.t = tK) (hd : a.proc.depth = 0) : ∃ cts list own, a.reads i W (.reply (replyTo b 0 i)) = pure (.greet 0 cts list own) ∧
    W.cts (bare tK) i own = some cts ∧ list i = 0 ∧ list.row.getD ((placed tK (everyone tK)).idxOf i) 0 = list i := by
  obtain ⟨f₁, f₂, -, f₄⟩ := Keys.Making.Seen.framed (p := privateOf tK (F 0) b (fun _ _ => zeros 1568) i) (s := []) (short b (fun _ => zeros 64) (fun _ => List.length_replicate) (n := 0) (by omega))
  obtain ⟨c₁, c₂⟩ := cut_split (cut_at b 0 i {})
  have u : W.nonces tK (commonOf tK (F 0) b fun _ => zeros 64) = some 0 := by
    have : commonCut tK [.nonces] (commonOf tK (F 0) b fun _ => zeros 64) = some ⟨(cutOf tK (F 0) b (fun _ => zeros 64) (fun _ _ => zeros 1568) i).cs, []⟩ := by
      rw [← c₁]; simp [commonCut, plainLink, Link.fields, Task.rounds, Field.common]
    show (commonCut tK [.nonces] _).map _ = _
    rw [this]
    refine congrArg some (funext fun j => ?_)
    have := (listed_first (b := b) (ν := fun _ => zeros 64) (ct := fun _ _ => zeros 1568) first_round i j).1
    show block 64 ((Cut.listed (cutOf tK (F 0) b (fun _ => zeros 64) (fun _ _ => zeros 1568) i) j).elim [] (·.2)) 0 = _
    rw [this]; exact block_zeros ..
  obtain ⟨cts, v⟩ : ∃ cts, W.cts (bare tK) i (privateOf tK (F 0) b (fun _ _ => zeros 1568) i) = some cts := ⟨_, by
    show (ownCut (linkAt tK 0 i) _).map _ = _
    rw [link_eq, c₂]; rfl⟩
  refine ⟨cts, ⟨fun j => ((List.range [s0, s1, s2].length).map (block 64 (zeros 192))).getD ([s0, s1, s2].idxOf j) 0, commonOf tK (F 0) b fun _ => zeros 64,
    (List.range [s0, s1, s2].length).map (block 64 (zeros 192))⟩, _, ?_, v, row_zero i, by rw [places]⟩
  unfold Seat.reads replyTo
  simp only [ht, hd, places, Nat.zero_le, if_true, Bool.false_eq_true, if_false, List.length_cons, List.length_nil] at f₁ f₂ f₄ ⊢
  rw [if_neg f₁, f₂, f₄]
  simp only [u, v]
theorem reads_later (a : Seat Tri) (i b n) (ht : a.proc.t = tK) (hd : a.proc.depth = n) (h1 : 1 ≤ n) (hn : n < 31) (hl : lastEntry i a.proc.memory = (b i).entry i) :
    ∃ r list own, a.reads i W (.reply (replyTo b n i)) = pure (.layer (.reply r (handOf tK (F n) b i) 0 (if n ≤ 1 then none else some 0) list own)) ∧
      MoulinHelped.ByteMove.Two.Fits tK (F n) b r ∧ r.request = ([], []) ∧ list i = 0 := by
  let s : Bytes := if n ≤ 1 then [] else zeros 48
  have sl : s.length = if n ≤ 1 then 0 else 48 := by simp only [s]; split_ifs <;> simp [zeros]
  obtain ⟨f₁, f₂, f₃, f₄⟩ := Keys.Making.Seen.framed (p := privateOf tK (F n) b (fun _ _ => zeros 1568) i) (s := s) (short b (fun _ => zeros 64) (fun _ => List.length_replicate) hn)
  obtain ⟨c₁, c₂⟩ := cut_split (cut_at b n i (b i))
  set x := cutOf tK (F n) b (fun _ => zeros 64) (fun _ _ => zeros 1568) i
  set c := commonOf tK (F n) b fun _ => zeros 64
  have R : roundAt tK n = (tK, F n) := by simp [roundAt, kind.k, F, MoulinHelped.ByteMove.Two.at']
  have c₁' : commonCut tK (F n) c = some ⟨x.cs, []⟩ := c₁
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hr := heard_eq (l := plainLink 0 i) (w := { pk := fun _ => [] }) (F := F (k + 1)) (b := b) (ν := fun _ => zeros 64) (ct := fun _ _ => zeros 1568) (i := i)
    (first := none) rfl rfl ⟨Nat.zero_ne_one, no_nonces h1 hn⟩ kind.k
  obtain ⟨r, cr, fit, rq⟩ : ∃ r, W.common tK (k + 1) a.proc.rid 0 c = some r ∧ MoulinHelped.ByteMove.Two.Fits tK (F (k + 1)) b r ∧ r.request = ([], []) := by
    show ∃ r, commonAt tK (k + 1) _ 0 c = some r ∧ _
    unfold commonAt; rw [R]; dsimp only; rw [c₁', Option.map_some]
    refine ⟨_, rfl, ⟨congrArg (·.sum) hr, congrArg (·.list) hr, ?_, congrArg (·.rows) hr, congrArg (·.word) hr⟩, rfl⟩
    exact (if_neg fun v => v.2 trivial).trans (congrArg (·.audited) hr)
  have ow : W.own tK (k + 1) i ((b i).entry i) (privateOf tK (F (k + 1)) b (fun _ _ => zeros 1568) i) = some (handOf tK (F (k + 1)) b i, 0) := by
    show (let l : Link Tri := { linkAt tK (k + 1) i with last := { entry := fun _ => (b i).entry i } }; (ownCut l _).map fun x => (l.received x, tagIn x)) = _
    rw [link_eq]
    show ((ownCut (plainLink (k + 1) i (b i)) _).map fun x => ((plainLink (k + 1) i { entry := fun _ => (b i).entry i }).received x, tagIn x)) = _
    rw [c₂, Option.map_some, tag_zero]
    have hh : (plainLink (k + 1) i (b i)).received x = handOf tK (F (k + 1)) b i := handed_eq (l := plainLink (k + 1) i (b i)) rfl rfl kind.k
    rw [← hh]
    refine congrArg (fun y => some (y, 0)) (funext₂ fun d j => ?_)
    simp only [Link.received, plainLink]
    by_cases w : j = i
    · subst w; rfl
    · exact if_congr Iff.rfl rfl ((if_neg w).trans (if_neg w).symm)
  refine ⟨r, ⟨fun j => ((List.range [s0, s1, s2].length).map (block 64 (zeros 192))).getD ([s0, s1, s2].idxOf j) 0, c, (List.range [s0, s1, s2].length).map (block 64 (zeros 192))⟩,
    privateOf tK (F (k + 1)) b (fun _ _ => zeros 1568) i ++ s, ?_, fit, rq, row_zero i⟩
  unfold Seat.reads replyTo
  simp only [ht, hd, hl, places, Bool.false_eq_true, if_false, List.length_cons, List.length_nil, Nat.succ_ne_zero, ← sl] at f₁ f₂ f₃ f₄ ⊢
  rw [if_neg f₁, f₂, f₃, f₄, if_neg fun u : Departs i tK ∧ _ => nomatch u.1.1]
  simp only [cr, ow]
  congr 3
  by_cases v : k + 1 ≤ 1
  · rw [if_pos (by rw [sl, if_pos v]), if_pos v]
  · rw [if_neg (by rw [sl, if_neg v]; decide), if_neg v]; simp only [s, if_neg v, block_zeros]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
