import MoulinHelped.Sealed.OnBytes.Keys.Witness.StoresInner
/-! # How a party reads the replies of the run that stores -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.Fast.Witness (mk0D_ok)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.ByteMove.Two.Walk MoulinHelped.Byte
open MoulinHelped.ByteMove.Two.Script (Kind)

theorem kind : Kind tK := .inl rfl
theorem olds : tK.partyList = [s0, s1, s2] := by rw [Task.partyList, kind.old, sorted]
theorem news : tK.receiverList = [] := by simp [Task.receiverList, kind.new]
theorem no_nonces {n} (h1 : 1 ≤ n) (hn : n < 31) : Field.nonces ∉ F n := by
  interval_cases n <;> simp [F, MoulinHelped.ByteMove.Two.at', Task.rounds, checkRounds, tagTestRounds]
theorem dealers : tK.dealers = [s0, s1, s2] := kind.dealers_eq.trans olds
theorem groups : tK.groups 1536 = 768 := by rw [Task.groups, kind.f]; rfl
theorem block_zeros (n k p : ℕ) : block n (zeros k) p = 0 := funext fun x => by
  simp only [block, zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
theorem tags_all (d : ℕ) : (tagging tK d).sort (· ≤ ·) = [s0, s1, s2] := by
  have : tagging tK d = univ := by unfold tagging taggers; dsimp only; split_ifs <;> exact kind.old
  rw [this, sorted]
theorem every : (everyone tK).sort (· ≤ ·) = [s0, s1, s2] := by rw [everyone, kind.old, kind.new, union_empty, sorted]
theorem folds : tK.plan.k1 ≤ 2 ^ 12 ∧ tK.plan.k2 ≤ 2 ^ 12 := by decide +kernel
theorem short (b ν) (hν : ∀ j, (ν j).length = 64) {n} (hn : n < 31) : (commonOf tK (F n) b ν).length < 256 ^ 4 := by
  obtain ⟨k1, k2⟩ := folds
  interval_cases n <;>
    simp [F, MoulinHelped.ByteMove.Two.at', Task.rounds, checkRounds, tagTestRounds, commonOf, Field.senders, Field.entry, olds, dealers, groups, news, hν, pack_length _, Form.size, width, kind.k] <;> omega
theorem cut_split {l : Link Tri} {c p x} (h : l.cut c p = some x) : commonCut l.task l.fields c = some ⟨x.cs, []⟩ ∧ ownCut l p = some ⟨[], x.ps⟩ := by
  unfold Link.cut at h; unfold commonCut ownCut
  dsimp only at h ⊢
  generalize cutBy _ c = u at h ⊢; generalize cutBy _ p = v at h ⊢
  cases u <;> cases v <;> cases h; exact ⟨rfl, rfl⟩
theorem framed {c p s : Bytes} (h : c.length < 256 ^ 4) : let y := le 4 c.length ++ c ++ p ++ s ++ zeros 192; let n := y.length - 64 * 3 - s.length
    ¬ y.length < 64 * 3 + s.length ∧ unframe (y.take n) = (c, p) ∧ (y.drop n).take s.length = s ∧ y.drop (n + s.length) = zeros 192 := by
  intro y n
  have l : y.length = (le 4 c.length ++ c ++ p).length + s.length + 192 := by
    simp only [y, List.length_append, zeros, List.length_replicate]
  have e : n = (le 4 c.length ++ c ++ p).length := by omega
  have t : y.take n = le 4 c.length ++ c ++ p := by rw [e]; simp only [y, List.append_assoc (le 4 c.length ++ c ++ p)]; exact List.take_left
  have d : y.drop n = s ++ zeros 192 := by rw [e]; simp only [y, List.append_assoc (le 4 c.length ++ c ++ p)]; exact List.drop_left
  refine ⟨by omega, ?_, by rw [d]; exact List.take_left, by rw [← List.drop_drop, d]; exact List.drop_left⟩
  have a : (le 4 c.length ++ c ++ p).take 4 = le 4 c.length := by rw [List.append_assoc]; exact List.take_left' (le_length ..)
  have b : (le 4 c.length ++ c ++ p).drop 4 = c ++ p := by rw [List.append_assoc]; exact List.drop_left' (le_length ..)
  rw [t, unframe, a, b, integer_le, Nat.mod_eq_of_lt h, List.take_left, List.drop_left]
def plainLink (n : ℕ) (i : Sit) (e : Message Tri := {}) : Link Tri := { party := i, task := tK, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n, last := e }
theorem link_eq (n i) : linkAt tK n i = plainLink n i := by simp [linkAt, plainLink, kind.k]
theorem cut_at (b) (n i) (e : Message Tri) : (plainLink n i e).cut (commonOf tK (F n) b fun _ => zeros 64) (privateOf tK (F n) b (fun _ _ => zeros 1568) i) =
    some (cutOf tK (F n) b (fun _ => zeros 64) (fun _ _ => zeros 1568) i) :=
  cut_eq (l := plainLink n i e) rfl rfl (fun _ => List.length_replicate) fun _ _ _ _ _ => List.length_replicate
theorem tag_zero (b n i) : tagIn ⟨[], (cutOf tK (F n) b (fun _ => zeros 64) (fun _ _ => zeros 1568) i).ps⟩ = 0 := funext fun j => by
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
theorem row_zero (i : Sit) : ((List.range [s0, s1, s2].length).map (block 64 (zeros 192))).getD ([s0, s1, s2].idxOf i) 0 = 0 := by
  rw [show block 64 (zeros 192) = fun _ => 0 from funext (block_zeros 64 192), List.map_const', List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl

theorem shape_of_parts : W.shape parts = some (tK, []) := by
  have m : Tri.members site.home = univ := trio_on0
  have s : (univ.filter fun i : Sit => (counted (((Tri.members site.home).sort (· ≤ ·)).map Tri.point)).tail.contains (.ofNat 256 (Tri.point i))) = univ := by
    rw [m, sorted]; decide +kernel
  show site.shape (G := Tri) (site.making (G := Tri) (zeros 64)) = _
  simp only [Site.making, Site.shape, m] at s ⊢
  rw [s]; simp
theorem reads_first (a : Seat Tri) (i b) (ht : a.proc.t = tK) (hd : a.proc.depth = 0) : ∃ cts list own, a.reads i W (.reply (replyTo b 0 i)) = pure (.greet 0 cts list own) ∧
    W.cts tK i own = some cts ∧ list i = 0 ∧ list.row.getD (((everyone tK).sort (· ≤ ·)).idxOf i) 0 = list i := by
  obtain ⟨f₁, f₂, -, f₄⟩ := framed (p := privateOf tK (F 0) b (fun _ _ => zeros 1568) i) (s := []) (short b (fun _ => zeros 64) (fun _ => List.length_replicate) (n := 0) (by omega))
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
  obtain ⟨cts, v⟩ : ∃ cts, W.cts tK i (privateOf tK (F 0) b (fun _ _ => zeros 1568) i) = some cts := ⟨_, by
    show (ownCut (linkAt tK 0 i) _).map _ = _
    rw [link_eq, c₂]; rfl⟩
  refine ⟨cts, ⟨fun j => ((List.range [s0, s1, s2].length).map (block 64 (zeros 192))).getD ([s0, s1, s2].idxOf j) 0, commonOf tK (F 0) b fun _ => zeros 64,
    (List.range [s0, s1, s2].length).map (block 64 (zeros 192))⟩, _, ?_, v, row_zero i, by rw [every]⟩
  unfold Seat.reads replyTo
  simp only [ht, hd, tags_all, Nat.zero_le, if_true, Bool.false_eq_true, if_false, List.length_cons, List.length_nil] at f₁ f₂ f₄ ⊢
  rw [if_neg f₁, f₂, f₄]
  simp only [u, v]
theorem reads_later (a : Seat Tri) (i b n) (ht : a.proc.t = tK) (hd : a.proc.depth = n) (h1 : 1 ≤ n) (hn : n < 31) (hl : lastEntry i a.proc.memory = (b i).entry i) :
    ∃ r list own, a.reads i W (.reply (replyTo b n i)) = pure (.layer (.reply r (handOf tK (F n) b i) 0 (if n ≤ 1 then none else some 0) list own)) ∧
      MoulinHelped.ByteMove.Two.Fits tK (F n) b r ∧ r.request = ([], []) ∧ list i = 0 := by
  let s : Bytes := if n ≤ 1 then [] else zeros 48
  have sl : s.length = if n ≤ 1 then 0 else 48 := by simp only [s]; split_ifs <;> simp [zeros]
  obtain ⟨f₁, f₂, f₃, f₄⟩ := framed (p := privateOf tK (F n) b (fun _ _ => zeros 1568) i) (s := s) (short b (fun _ => zeros 64) (fun _ => List.length_replicate) hn)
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
  simp only [ht, hd, hl, tags_all, Bool.false_eq_true, if_false, List.length_cons, List.length_nil, Nat.succ_ne_zero, ← sl] at f₁ f₂ f₃ f₄ ⊢
  rw [if_neg f₁, f₂, f₃, f₄]
  simp only [cr, ow]
  congr 3
  by_cases v : k + 1 ≤ 1
  · rw [if_pos (by rw [sl, if_pos v]), if_pos v]
  · rw [if_neg (by rw [sl, if_neg v]; decide), if_neg v]; simp only [s, if_neg v, block_zeros]
end MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
