import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.StoresPlan
import MoulinHelped.Witness.ResharingOnBytes.ScriptTight
/-! # How a party reads the replies of the run that moves a key -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinHelped.ByteMove.Hand (Tri Sit tK tH Kind zeros commonOf privateOf listOf handOf sumOf Plain keyTask handTask)
open MoulinHelped.Linking (passAt)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Hand.Walk hiding shape
open MoulinHelped.Byte
variable {t : Task Tri}

theorem kind : MoulinHelped.ByteMove.Hand.Script.Kind tK := rfl
theorem olds : tK.partyList = [st 0, st 1, st 2] := sort0
theorem news : tK.receiverList = [] := by simp [Task.receiverList, kind.new]
theorem dealers : tK.dealers = [st 0, st 1, st 2] := kind.dealers_eq.trans olds
theorem groups : tK.groups 1536 = 768 := by rw [Task.groups, kind.f]; rfl
theorem olds' (key) : (tH key).partyList = [st 0, st 1, st 2] := sort0
theorem news' (key) : (tH key).receiverList = [st 3, st 4, st 5] := sort1
theorem plain (k : Kind t) : t.slots = 0 := (MoulinHelped.ByteMove.Hand.Walk.shape k).plain
theorem block_zeros (n k p : ℕ) : block n (zeros k) p = 0 := funext fun x => by
  simp only [block, zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
theorem every_length (k : Kind t) : (placed t (everyone t)).length = places t := by
  rcases k with rfl | ⟨key, -, rfl⟩ <;> rw [placed, List.length_append, length_sort, length_sort]
  · decide +kernel
  · show #((Tri.members 0 ∪ Tri.members 1) \ Tri.members 1) + #((Tri.members 0 ∪ Tri.members 1) ∩ Tri.members 1) = 6
    decide
theorem folds : tK.plan.k1 ≤ 2 ^ 12 ∧ tK.plan.k2 ≤ 2 ^ 12 := by decide +kernel
theorem short (k : Kind t) (b ν) (hν : ∀ j, (ν j).length = 64) {n} (hn : n < reachOf t) : (commonOf t (F t n) b ν).length < 256 ^ 4 := by
  rcases k with rfl | ⟨key, -, rfl⟩
  · obtain ⟨k1, k2⟩ := folds
    have hn : n < 31 := hn
    interval_cases n <;>
      simp [F, MoulinHelped.ByteMove.Hand.at', Task.rounds, checkRounds, tagTestRounds, commonOf, Field.senders, Field.entry, olds, dealers, groups, news, hν, pack_length _, Form.size, width, kind.k] <;> omega
  · have hn : n < 9 := hn
    interval_cases n <;>
      simp [F, MoulinHelped.ByteMove.Hand.at', Task.rounds, tagTestRounds, commonOf, Field.senders, Field.entry, olds', news', hν, pack_length _, Form.size, width]
theorem cut_split {l : Link Tri} {c p x} (h : l.cut c p = some x) : commonCut l.task l.fields c = some ⟨x.cs, []⟩ ∧ ownCut l p = some ⟨[], x.ps⟩ := by
  unfold Link.cut at h; unfold commonCut ownCut
  dsimp only at h ⊢
  generalize cutBy _ c = u at h ⊢; generalize cutBy _ p = v at h ⊢
  cases u <;> cases v <;> cases h; exact ⟨rfl, rfl⟩
theorem framed {c p s : Bytes} (w : ℕ) (h : c.length < 256 ^ 4) : let y := le 4 c.length ++ c ++ p ++ s ++ zeros (64 * w); let n := y.length - 64 * w - s.length
    ¬ y.length < 64 * w + s.length ∧ unframe (y.take n) = (c, p) ∧ (y.drop n).take s.length = s ∧ y.drop (n + s.length) = zeros (64 * w) := by
  intro y n
  have l : y.length = (le 4 c.length ++ c ++ p).length + s.length + 64 * w := by
    simp only [y, List.length_append, zeros, List.length_replicate]
  have e : n = (le 4 c.length ++ c ++ p).length := by omega
  have t : y.take n = le 4 c.length ++ c ++ p := by rw [e]; simp only [y, List.append_assoc (le 4 c.length ++ c ++ p)]; exact List.take_left
  have d : y.drop n = s ++ zeros (64 * w) := by rw [e]; simp only [y, List.append_assoc (le 4 c.length ++ c ++ p)]; exact List.drop_left
  refine ⟨by omega, ?_, by rw [d]; exact List.take_left, by rw [← List.drop_drop, d]; exact List.drop_left⟩
  have a : (le 4 c.length ++ c ++ p).take 4 = le 4 c.length := by rw [List.append_assoc]; exact List.take_left' (le_length ..)
  have b : (le 4 c.length ++ c ++ p).drop 4 = c ++ p := by rw [List.append_assoc]; exact List.drop_left' (le_length ..)
  rw [t, unframe, a, b, integer_le, Nat.mod_eq_of_lt h, List.take_left, List.drop_left]
variable (t) in
def plainLink (n : ℕ) (i : Sit) (e : Message Tri := {}) : Link Tri := { party := i, task := t, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n, last := e }
theorem link_eq (k : Kind t) (n i) : linkAt t n i = plainLink t n i := by simp [linkAt, plainLink, plain k]
variable (t) in
abbrev cutAt (b : Sit → Message Tri) (n : ℕ) (i : Sit) : Cut Tri := cutOf t (F t n) b (fun _ => zeros 64) (fun _ _ => zeros 1568) i
theorem cut_at (b) (n i) (e : Message Tri) : (plainLink t n i e).cut (common t b n) (privateOf t (F t n) b (fun _ _ => zeros 1568) i) = some (cutAt t b n i) :=
  cut_eq (l := plainLink t n i e) rfl rfl (fun _ => List.length_replicate) fun _ _ _ _ _ => List.length_replicate
theorem tag_zero (b n i) : tagIn ⟨[], (cutAt t b n i).ps⟩ = 0 := funext fun j => by
  unfold tagIn
  cases e : List.find? _ _ with
  | none => rfl
  | some y =>
    obtain ⟨⟨f, k⟩, z⟩ := y
    obtain ⟨-, -, v⟩ := (mem_ps (ν := fun _ => zeros 64)).1 (List.mem_of_find?_eq_some e)
    have w₀ := List.find?_some e
    have w := (of_decide_eq_true w₀).2
    dsimp only at v w; subst v
    cases f <;> simp at w
    · simp [pieceAt, zeros]; exact block_zeros 32 32 0
    · have : ∀ u : Bytes, (u ++ zeros 32).drop ((u ++ zeros 32).length - 32) = zeros 32 := fun u => List.drop_left' (by simp [zeros])
      simp only [pieceAt, Option.elim, this]; exact block_zeros 32 32 0
theorem row_zero (n k x : ℕ) : ((List.range n).map (block 64 (zeros k))).getD x 0 = 0 := by
  rw [show block 64 (zeros k) = fun _ => 0 from funext (block_zeros 64 k), List.map_const', List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl

theorem shape_of_parts (k : Kind t) : W.shape (partsOf t) t.committee (target t) = some (bare t, nameOf t) := by
  have p : ((Tri.members 0).sort (· ≤ ·)).map Tri.point = [1, 2, 3] := by rw [sort0]; rfl
  rcases k with rfl | ⟨⟨a, a', ρ, c, d⟩, h, rfl⟩
  · have s : ((Tri.members 0).filter fun i => (counted [1, 2, 3]).tail.contains (.ofNat 256 (Tri.point i))) = Tri.members 0 := by decide +kernel
    show Making.shape (G := Tri) [text "moulin-h-1", [1], [0], List.ofFn (hashAt 0), counted [1, 2, 3], [], text "sealed"] 0 0 = _
    exact (if_pos ⟨rfl, by rw [s, p]; rfl⟩).trans (if_pos ⟨rfl, rfl, s, rfl⟩)
  · obtain rfl : ρ = 0 := h
    have s : ((Tri.members 0).filter fun i => ([3, 1, 0, 2, 0, 3, 0] : Bytes).tail.contains (.ofNat 256 (Tri.point i))) = Tri.members 0 := by decide +kernel
    show Making.shape (G := Tri) [text "moulin-h-1", [3], [0], List.ofFn (hashAt 0), [3, 1, 0, 2, 0, 3, 0], zeros 64, List.ofFn (hashAt 1), zeros 64, text "sealed"] 0 1 = _
    refine (if_pos ⟨rfl, by rw [s, p]; decide +kernel⟩).trans ((if_pos ⟨rfl, List.length_replicate, rfl⟩).trans ?_)
    rw [s]; rfl
theorem read_common (k : Kind t) (b n rid) : ∃ r, W.common t (n + 1) rid 0 (common t b (n + 1)) = some r ∧ MoulinHelped.ByteMove.Hand.Fits t (F t (n + 1)) b r ∧ r.request = ([], []) := by
  obtain ⟨c₁, -⟩ := cut_split (cut_at (t := t) b (n + 1) (st 0) {})
  have R : roundAt t (n + 1) = (t, F t (n + 1)) := by simp [roundAt, plain k, F, MoulinHelped.ByteMove.Hand.at']
  have c₁' : commonCut t (F t (n + 1)) (common t b (n + 1)) = some ⟨(cutAt t b (n + 1) (st 0)).cs, []⟩ := c₁
  have hr := heard_eq (l := plainLink t 0 (st 0)) (w := { pk := fun _ => [] }) (F := F t (n + 1)) (b := b) (ν := fun _ => zeros 64) (ct := fun _ _ => zeros 1568) (i := st 0)
    (first := none) rfl rfl ⟨Nat.zero_ne_one, fun m => ((MoulinHelped.ByteMove.Hand.Walk.shape k).late n _ m).1 rfl⟩ (plain k)
  show ∃ r, commonAt t (n + 1) _ 0 _ = some r ∧ _
  unfold commonAt; rw [R]; dsimp only; rw [c₁', Option.map_some]
  refine ⟨_, rfl, ⟨congrArg (·.sum) hr, congrArg (·.list) hr, ?_, congrArg (·.rows) hr, congrArg (·.word) hr⟩, rfl⟩
  exact (if_neg fun v => v.2 (by rw [audits_plain (plain k), (MoulinHelped.ByteMove.Hand.Walk.shape k).tries]; trivial)).trans (congrArg (·.audited) hr)
theorem got_fits (k : Kind t) (b n) : MoulinHelped.ByteMove.Hand.Fits t (F t n) b (gotAt t b n) ∧ (gotAt t b n).request = ([], []) := by
  rcases n with _ | n
  · refine ⟨⟨?_, funext fun i => ?_, ?_, rfl, rfl⟩, rfl⟩
    · rcases k with rfl | ⟨key, -, rfl⟩ <;> rfl
    · rw [listOf, (listed_first (b := b) (ν := fun _ => []) (ct := fun _ _ => []) (MoulinHelped.ByteMove.Hand.Walk.shape k).first i i).2]; rfl
    · rw [(MoulinHelped.ByteMove.Hand.Walk.shape k).tries]; rfl
  · obtain ⟨r, e, f⟩ := read_common k b n (ridAt t)
    rw [gotAt, if_neg (Nat.succ_ne_zero n), e]; exact f
theorem takes_pos (t : Task Tri) (i) : 0 < takesOf t i := by unfold takesOf; split; exacts [by omega, by split_ifs <;> omega]
theorem reads_first (k : Kind t) (a : Seat Tri) (b) (i) (ht : a.proc.t = t) (hd : a.proc.depth = 0) : ∃ cts list own, a.reads i W (.reply (replyTo t b 0 i)) = pure (.greet 0 cts list own) ∧
    W.cts (bare t) i own = some cts ∧ list i = 0 ∧ list.row.getD ((placed t (everyone t)).idxOf i) 0 = list i := by
  obtain ⟨f₁, f₂, -, f₄⟩ := framed (p := privateOf t (F t 0) b (fun _ _ => zeros 1568) i) (s := []) (places t) (short k b (fun _ => zeros 64) (fun _ => List.length_replicate) (takes_reach (takes_pos t i)))
  obtain ⟨c₁, -⟩ := cut_split (cut_at (t := t) b 0 i {})
  have k' : Kind (bare t) := by
    rcases k with rfl | ⟨key, h, rfl⟩
    exacts [.inl rfl, .inr ⟨⟨0, 0, key.committee, 0, 0⟩, h, rfl⟩]
  obtain ⟨-, c₂⟩ := cut_split (cut_at (t := bare t) b 0 i {})
  have same : privateOf (bare t) (F (bare t) 0) b (fun _ _ => zeros 1568) i = privateOf t (F t 0) b (fun _ _ => zeros 1568) i := by
    rcases k with rfl | ⟨key, h, rfl⟩ <;> rfl
  have u : W.nonces t (common t b 0) = some 0 := by
    have : commonCut t [.nonces] (common t b 0) = some ⟨(cutAt t b 0 i).cs, []⟩ := by
      rw [← c₁]
      rcases k with rfl | ⟨key, h, rfl⟩ <;> simp [commonCut, plainLink, Link.fields, Task.rounds, Field.common]
    show (commonCut t [.nonces] _).map _ = _
    rw [this]
    refine congrArg some (funext fun j => ?_)
    have := (listed_first (t := t) (b := b) (ν := fun _ => zeros 64) (ct := fun _ _ => zeros 1568) (MoulinHelped.ByteMove.Hand.Walk.shape k).first i j).1
    show block 64 ((Cut.listed (cutAt t b 0 i) j).elim [] (·.2)) 0 = _
    rw [this]; split_ifs
    exacts [block_zeros .., block_zeros 64 0 0]
  obtain ⟨cts, v⟩ : ∃ cts, W.cts (bare t) i (privateOf t (F t 0) b (fun _ _ => zeros 1568) i) = some cts := ⟨_, by
    show (ownCut (linkAt (bare t) 0 i) _).map _ = _
    rw [link_eq k', ← same, c₂]; rfl⟩
  let s := placed t (everyone t)
  have sl : s.length = places t := every_length k
  refine ⟨cts, ⟨fun j => ((List.range s.length).map (block 64 (zeros (64 * places t)))).getD (s.idxOf j) 0, common t b 0,
    (List.range s.length).map (block 64 (zeros (64 * places t)))⟩, _, ?_, v, row_zero .., (row_zero ..).trans (row_zero ..).symm⟩
  unfold Seat.reads replyTo
  refine (if_neg (by rw [ht]; rcases k with rfl | ⟨key, -, rfl⟩ <;> exact Bool.false_ne_true)).trans ?_
  simp only [ht, hd, Nat.zero_le, if_true, List.length_nil] at f₁ f₂ f₄ ⊢
  rw [show (placed t (everyone t)).length = places t from sl, if_neg f₁, f₂, f₄]
  simp only [u, v, s]
theorem reads_later (k : Kind t) (a : Seat Tri) (b n i) (ht : a.proc.t = t) (hr : a.proc.rid = ridAt t) (hd : a.proc.depth = n) (h1 : 1 ≤ n) (hn : n < reachOf t)
    (hl : lastEntry i a.proc.memory = (b i).entry i) :
    ∃ list own, a.reads i W (.reply (replyTo t b n i)) = pure (.layer (.reply (gotAt t b n) (handAt t b n i) 0 (if n ≤ 1 then none else some 0) list own)) ∧ list i = 0 := by
  let s : Bytes := if n ≤ 1 then [] else zeros 48
  have sl : s.length = if n ≤ 1 then 0 else 48 := by simp only [s]; split_ifs <;> simp [zeros]
  obtain ⟨f₁, f₂, f₃, f₄⟩ := framed (p := privateOf t (F t n) b (fun _ _ => zeros 1568) i) (s := s) (places t) (short k b (fun _ => zeros 64) (fun _ => List.length_replicate) hn)
  obtain ⟨-, c₂⟩ := cut_split (cut_at (t := t) b n i (b i))
  have pl := every_length k
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have cr : W.common t (m + 1) (ridAt t) 0 (common t b (m + 1)) = some (gotAt t b (m + 1)) := by
    obtain ⟨r, e, -⟩ := read_common k b m (ridAt t)
    rw [gotAt, if_neg (Nat.succ_ne_zero m), e]; rfl
  have ow : W.own t (m + 1) i ((b i).entry i) (privateOf t (F t (m + 1)) b (fun _ _ => zeros 1568) i) = some (handOf t (F t (m + 1)) b i, 0) := by
    show (let l : Link Tri := { linkAt t (m + 1) i with last := { entry := fun _ => (b i).entry i } }; (ownCut l _).map fun x => (l.received x, tagIn x)) = _
    rw [link_eq k]
    show ((ownCut (plainLink t (m + 1) i (b i)) _).map fun x => ((plainLink t (m + 1) i { entry := fun _ => (b i).entry i }).received x, tagIn x)) = _
    rw [c₂, Option.map_some, tag_zero]
    have hh : (plainLink t (m + 1) i (b i)).received (cutAt t b (m + 1) i) = handOf t (F t (m + 1)) b i := handed_eq (l := plainLink t (m + 1) i (b i)) rfl rfl (plain k)
    rw [← hh]
    refine congrArg (fun y => some (y, 0)) (funext₂ fun d j => ?_)
    simp only [Link.received, plainLink]
    by_cases w : j = i
    · subst w; rfl
    · exact if_congr Iff.rfl rfl ((if_neg w).trans (if_neg w).symm)
  let l := placed t (everyone t)
  refine ⟨⟨fun j => ((List.range (places t)).map (block 64 (zeros (64 * places t)))).getD (l.idxOf j) 0, common t b (m + 1), (List.range (places t)).map (block 64 (zeros (64 * places t)))⟩,
    privateOf t (F t (m + 1)) b (fun _ _ => zeros 1568) i ++ s, ?_, row_zero ..⟩
  unfold Seat.reads replyTo
  refine (if_neg (by rw [ht]; rcases k with rfl | ⟨key, -, rfl⟩ <;> exact Bool.false_ne_true)).trans ?_
  simp only [ht, hr, hd, hl, pl, if_false, Nat.succ_ne_zero, ← sl] at f₁ f₂ f₃ f₄ ⊢
  rw [if_neg f₁, f₂, f₃, f₄]
  simp only [cr, ow, handAt, Option.getD_some]
  by_cases dp : Departs i t ∧ 3 ≤ m + 1
  · have v : ¬ m + 1 ≤ 1 := by omega
    rw [if_pos dp, if_pos dp, if_neg v]; simp only [s, if_neg v, block_zeros]; rfl
  rw [if_neg dp, if_neg dp]
  congr 3
  by_cases v : m + 1 ≤ 1
  · rw [if_pos (by rw [sl, if_pos v]), if_pos v]
  · rw [if_neg (by rw [sl, if_neg v]; decide), if_neg v]; simp only [s, if_neg v, block_zeros]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Seen
