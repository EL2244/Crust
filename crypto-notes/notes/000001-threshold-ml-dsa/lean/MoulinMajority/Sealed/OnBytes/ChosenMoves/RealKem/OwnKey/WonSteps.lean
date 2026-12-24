import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.OwnKey.WonInner
/-! # A run that wins the goal: the replies and the steps of a machine -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Won
section
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Run.Walk MoulinMajority.Byte
open MoulinMajority.ByteMove.Run.Script (Kind)

theorem kind : Kind tK := .inl rfl
theorem shaped : Shape tK := MoulinMajority.ByteMove.Run.Walk.shape (.inl rfl)
theorem olds : tK.partyList = [s0, s1, s2] := shaped.olds.trans sorted
theorem dealers : tK.dealers = [s0, s1, s2] := kind.dealers_eq.trans olds
theorem groups : tK.groups 1536 = 768 := by rw [Task.groups, kind.f]; rfl
theorem block_zeros (n k p : ℕ) : block n (zeros k) p = 0 := funext fun x => by
  simp only [block, zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
theorem tags_all (d : ℕ) : placed tK (tagging tK d) = [s0, s1, s2] := by
  rw [placed_tK]
  have : tagging tK d = univ := by unfold tagging taggers; dsimp only; split_ifs <;> exact kind.old
  rw [this, sorted]
theorem every : placed tK (everyone tK) = [s0, s1, s2] := by rw [placed_tK, everyone, kind.old, kind.new, union_empty, sorted]
theorem folds : tK.plan.k1 ≤ 2 ^ 12 ∧ tK.plan.k2 ≤ 2 ^ 12 := by decide +kernel
theorem short (b ν) (hν : ∀ j, (ν j).length = 64) {n} (hn : n < 27) : (commonOf tK (F n) b ν).length < 256 ^ 4 := by
  obtain ⟨k1, k2⟩ := folds
  interval_cases n <;>
    simp [F, MoulinMajority.ByteMove.Run.at', Task.rounds, checkRounds, commonOf, Field.senders, Field.entry, olds, dealers, groups, shaped.news, hν, pack_length _, Form.size, width, kind.k] <;> omega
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

theorem shape_of_parts : W.shape parts 0 0 = some (tK, []) := by
  have m : Tri.members 0 = univ := on_zero
  have s : (univ.filter fun i : Sit => (counted [1, 2, 3]).tail.contains (.ofNat 256 (Tri.point i))) = univ := by decide +kernel
  have l : ([s0, s1, s2] : List Sit).map Tri.point = [1, 2, 3] := rfl
  show Making.shape (G := Tri) parts 0 0 = _
  simp only [parts, Making.shape, m]
  rw [s, sorted, l]; simp
theorem reads_first (a : Seat Tri) (i b) (ht : a.proc.t = tK) (hd : a.proc.depth = 0) : ∃ cts list own, a.reads i W (.reply (replyTo b 0 i)) = pure (.greet 0 cts list own) ∧
    W.cts tK i own = some cts ∧ list i = 0 ∧ list.row.getD ((placed tK (everyone tK)).idxOf i) 0 = list i := by
  obtain ⟨f₁, f₂, -, f₄⟩ := framed (p := privateOf tK (F 0) b (fun _ _ => zeros 1568) i) (s := []) (short b (fun _ => zeros 64) (fun _ => List.length_replicate) (n := 0) (by omega))
  obtain ⟨c₁, c₂⟩ := cut_split (cut_at b 0 i {})
  have u : W.nonces tK (commonOf tK (F 0) b fun _ => zeros 64) = some 0 := by
    have : commonCut tK [.nonces] (commonOf tK (F 0) b fun _ => zeros 64) = some ⟨(cutOf tK (F 0) b (fun _ => zeros 64) (fun _ _ => zeros 1568) i).cs, []⟩ := by
      rw [← c₁]; simp [commonCut, plainLink, Link.fields, Task.rounds, Field.common]
    show (commonCut tK [.nonces] _).map _ = _
    rw [this]
    refine congrArg some (funext fun j => ?_)
    have := (listed_first (b := b) (ν := fun _ => zeros 64) (ct := fun _ _ => zeros 1568) shaped.first i j).1
    show block 64 ((Cut.listed (cutOf tK (F 0) b (fun _ => zeros 64) (fun _ _ => zeros 1568) i) j).elim [] (·.2)) 0 = _
    rw [this]; exact block_zeros ..
  obtain ⟨cts, v⟩ : ∃ cts, W.cts tK i (privateOf tK (F 0) b (fun _ _ => zeros 1568) i) = some cts := ⟨_, by
    show (ownCut (linkAt tK 0 i) _).map _ = _
    rw [link_eq, c₂]; rfl⟩
  refine ⟨cts, ⟨fun j => ((List.range [s0, s1, s2].length).map (block 64 (zeros 192))).getD ([s0, s1, s2].idxOf j) 0, commonOf tK (F 0) b fun _ => zeros 64,
    (List.range [s0, s1, s2].length).map (block 64 (zeros 192))⟩, _, ?_, v, row_zero i, by rw [every]⟩
  unfold Seat.reads replyTo
  simp only [ht, hd, every, bare_tK, Nat.zero_le, if_true, Bool.false_eq_true, if_false, List.length_cons, List.length_nil] at f₁ f₂ f₄ ⊢
  rw [if_neg f₁, f₂, f₄]
  simp only [u, v]
theorem reads_later (a : Seat Tri) (i b n) (ht : a.proc.t = tK) (hd : a.proc.depth = n) (h1 : 1 ≤ n) (hn : n < 27) (hl : lastEntry i a.proc.memory = (b i).entry i) :
    ∃ r list own, a.reads i W (.reply (replyTo b n i)) = pure (.layer (.reply r (handOf tK (F n) b i) 0 (if n ≤ 1 then none else some 0) list own)) ∧
      MoulinMajority.ByteMove.Run.Fits tK (F n) b r ∧ r.request = ([], []) ∧ list i = 0 := by
  let s : Bytes := if n ≤ 1 then [] else zeros 48
  have sl : s.length = if n ≤ 1 then 0 else 48 := by simp only [s]; split_ifs <;> simp [zeros]
  obtain ⟨f₁, f₂, f₃, f₄⟩ := framed (p := privateOf tK (F n) b (fun _ _ => zeros 1568) i) (s := s) (short b (fun _ => zeros 64) (fun _ => List.length_replicate) hn)
  obtain ⟨c₁, c₂⟩ := cut_split (cut_at b n i (b i))
  set x := cutOf tK (F n) b (fun _ => zeros 64) (fun _ _ => zeros 1568) i
  set c := commonOf tK (F n) b fun _ => zeros 64
  have R : roundAt tK n = (tK, F n) := by simp [roundAt, kind.k, F, MoulinMajority.ByteMove.Run.at']
  have c₁' : commonCut tK (F n) c = some ⟨x.cs, []⟩ := c₁
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hr := heard_eq (l := plainLink 0 i) (w := { pk := fun _ => [] }) (F := F (k + 1)) (b := b) (ν := fun _ => zeros 64) (ct := fun _ _ => zeros 1568) (i := i)
    (first := none) rfl rfl ⟨Nat.zero_ne_one, fun m => (shaped.late k _ m).1 rfl⟩ kind.k
  obtain ⟨r, cr, fit, rq⟩ : ∃ r, W.common tK (k + 1) a.proc.rid 0 c = some r ∧ MoulinMajority.ByteMove.Run.Fits tK (F (k + 1)) b r ∧ r.request = ([], []) := by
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
  simp only [ht, hd, hl, every, Bool.false_eq_true, if_false, List.length_cons, List.length_nil, Nat.succ_ne_zero, ← sl] at f₁ f₂ f₃ f₄ ⊢
  rw [if_neg f₁, f₂, f₃, f₄]
  simp only [cr, ow]
  congr 3
  by_cases v : k + 1 ≤ 1
  · rw [if_pos (by rw [sl, if_pos v]), if_pos v]
  · rw [if_neg (by rw [sl, if_neg v]; decide), if_neg v]; simp only [s, if_neg v, block_zeros]
theorem formPart : FormPart := ⟨shape_of_parts, reads_first, reads_later⟩
end
section
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Run (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
variable {S : Plot} {j : Sit} {n : ℕ} {m : Memory Tri} {a : (x : Wish Tri) → x.Ans}

theorem Holds.shows (h : Holds S n j m) : m.batch.isSome ∧ (∀ p : Proc Tri, p.memory = m → p.waits) ∧ lastEntry j m = (S.B n j).entry j ∧
    (faceOf m 0).task = tK ∧ (faceOf m 0).past.length = n ∧ ∀ r ∈ (faceOf m 0).past, r.request.1 = [] := by
  unfold Holds at h
  split_ifs at h with c
  · obtain ⟨b, s, k, rfl, fl, -⟩ := h
    refine ⟨rfl, fun p e => by simp [Proc.waits, e, fl.wait], by simp [lastEntry, fl.head], ?_⟩
    simp only [faceOf, if_true, faceAt, fl.head]; exact ⟨fl.task, fl.len, fl.quiet⟩
  · obtain ⟨b, s, k, bt, ph, fl, -⟩ := h
    rw [show 23 + (n - 23) = n by omega] at fl
    refine ⟨bt, fun p e => by simp [Proc.waits, e, ph, fl.wait], by simp [lastEntry, ph, fl.head], ?_⟩
    simp only [faceOf, ph, faceAt, fl.head]; exact ⟨fl.task, fl.len, fl.quiet⟩
variable (S) in
/-- The seat of party j after n replies. -/
structure Sits (n : ℕ) (j : Sit) (x : Seat Tri) : Prop where
  (task : x.proc.t = tK) (live : x.proc.live = true) (rid : x.proc.rid = 0) (th : x.proc.th = 0) (age : x.proc.age = n)
  (fresh : n = 0 → x.proc.memory = {} ∧ x.proc.nonce = 0 ∧ x.proc.past = [] ∧ x.ring.new = ∅) (later : 1 ≤ n → x.proc.past.length + 1 = n ∧ Holds S n j x.proc.memory)
theorem eval_old (κ : Ring Tri) (x : Want Tri) : eval a (old κ (want x)) = a (.old κ x) := rfl
theorem ev_ite {α β : Type} {c : Prop} {d : Decidable c} {p q : Acts Tri α} {f : α → Acts Tri β} {v} (h : eval a (@ite _ c d p q) = v) :
    eval a (@ite _ c d (p >>= f) (q >>= f)) = eval a (f v) := by subst h; split_ifs <;> exact eval_bind ..
theorem put_at {β : Type} {d : DecidableEq ℕ} (f : ℕ → Option β) (v : β) : v ∈ @update _ _ d f 0 (some v) 0 := @update_self _ _ d 0 (some v) f
theorem takes (ok : S.Ok) (form : FormPart) (q : Quiet S.g S.T j a) (hn : n < 27) {x : Seat Tri} (h : Sits S n j x) :
    ∃ w b y, eval a (x.take j W [] (eval a (x.reads j W (.reply (replyTo (S.B n) n j))))) = some (w, b, y) ∧ b.proc.depth ≠ 0 ∧
      Sits S (n + 1) j { b with proc.age := x.proc.age + 1 } ∧ (n = 26 → ∃ r ∈ y, r.1 = S.key) := by
  obtain ⟨⟨t, src, nn, ps, rid, fst, th, past, age, live, mem, ph⟩, ⟨rof, rnew⟩, share, snt, ab⟩ := x
  let ring : Ring Tri := ⟨rof, rnew⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  subst h₁ h₂ h₃ h₄ h₅
  rcases Nat.eq_zero_or_pos age with rfl | pos
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h₆ rfl
    obtain ⟨cts, list, own, rd, c₁, c₂, c₃⟩ := form.first ⟨⟨tK, src, 0, ps, 0, fst, 0, [], 0, true, {}, ph⟩, ring, share, snt, ab⟩ j (S.B 0) rfl rfl
    rw [rd, eval_pure]
    unfold Seat.take; dsimp only
    rw [if_pos ⟨rfl, rfl, Bool.false_ne_true, c₁, c₃⟩, Seat.greet, eval_bind, show eval a (wish (.cts _)) = a (.cts _) from rfl, q.cts, if_neg (by simp [c₂]),
      eval_bind, eval_old, q.hash, eval_bind, eval_old, q.hash, eval_bind, show eval a (contextOf tK ps) = (ps.getD 3 []).drop 2 from rfl]
    dsimp only
    rw [eval_bind, eval_via]
    obtain ⟨y, m, e, early⟩ := dealt_at (g := fun z => eval a (Seat.needs j W ⟨⟨tK, src, 0, ps, 0, 0, 0, [], 0, true, {}, ph⟩,
      ⟨fun i => let z := W.sealed (listing tK ab i) i (snt i); let n : Made := ⟨(ps.getD 3 []).drop 2, z.2, 0, 0⟩
        if i ∈ mates j tK then some (if j < i then (n, z.1, cts i) else (n, cts i, z.1)) else rof i, ∅⟩, share, snt, ab⟩ 0 z)) ok fun i out => q.flow ..
    erw [e]
    have hd : Holds S 1 j m := (if_pos (by omega)).mpr early
    exact ⟨_, _, _, rfl, by simp [Proc.depth, hd.shows.1], ⟨rfl, rfl, rfl, rfl, rfl, nofun, fun _ => ⟨rfl, hd⟩⟩, nofun⟩
  obtain ⟨len, hd⟩ := h₇ pos
  obtain ⟨bt, wt, le, f₁, f₂, f₃⟩ := hd.shows
  let x : Seat Tri := ⟨⟨tK, src, nn, ps, 0, fst, 0, past, age, true, mem, ph⟩, ring, share, snt, ab⟩
  have dp : x.proc.depth = age := by simp only [x, Proc.depth, bt, if_true, len]
  obtain ⟨r, list, own, rd, fit, rq, l₀⟩ := form.later x j (S.B age) age rfl dp pos hn le
  obtain ⟨b, y, m', z, e, hd', st⟩ := replied_at (g := fun z => eval a (x.needs j W 0 z)) ok (fun z => q.ora ..) pos hn hd fit rq (fun i e late past ne u => by
    show a (.old ring (.check i 0 (W.said (faceOf mem 0) i e) 0)) = true
    exact q.check _ _ _ _) share
  have wd (c : Prop) [Decidable c] : eval a (if c then wish (.wide src 0) else pure 0 : Acts Tri Vals) = 0 := by split_ifs; exacts [q.wide .., rfl]
  have sm : eval a (if x.proc.depth = 1 then pure (if age ≤ 1 then none else some (0 : Mark)).isNone else
      (if age ≤ 1 then none else some (0 : Mark)).elim (pure false) fun y => old ring (want (.due 0 (tagging tK x.proc.depth) y)) : Acts Tri Bool) = true := by
    rw [dp]
    by_cases u : age = 1
    · rw [if_pos u, if_pos u.le]; rfl
    · rw [if_neg u, if_neg (by omega)]; exact q.due ..
  show ∃ w b y, eval a (x.take j W [] (eval a (x.reads j W _))) = _ ∧ _
  rw [rd, eval_pure]
  unfold Seat.take; dsimp only
  rw [if_neg (by exact Bool.false_ne_true), if_pos ⟨rfl, wt _ rfl⟩, Seat.reply, eval_bind, eval_old, q.hash, if_neg (not_not.2 l₀)]
  dsimp only
  erw [ev_ite sm]
  rw [if_neg (by simp), eval_bind, eval_old, q.hash]
  erw [ev_ite (wd _)]
  rw [eval_bind, eval_via]
  erw [e]
  dsimp only
  rw [eval_bind, eval_bind, eval_pure]
  refine ⟨_, _, _, rfl, by simp [Proc.depth, hd'.shows.1], ⟨rfl, by simp, rfl, rfl, rfl, nofun, fun _ => ⟨congrArg (· + 1) len, hd'⟩⟩, fun u => ?_⟩
  obtain ⟨v, rfl⟩ := st u
  exact ⟨_, rfl, rfl⟩
variable (S) in
/-- The desk of party j before its start, or after its start and n - 1 replies. -/
def Desked (n : ℕ) (j : Sit) (d : Desk Tri) : Prop := d.armed = [] ∧ (n = 0 → d.procs 0 = none) ∧ (∀ k, n = k + 1 → ∃ x ∈ d.procs 0, Sits S k j x) ∧
  (n = 28 → ∃ r ∈ d.records, r.1 = S.key)
variable (S) in
def bid (n : ℕ) (j : Sit) : Order Tri := if n = 0 then .start 0 tK (2 ^ 64, 0) parts ([], []) else .feed 0 (.reply (replyTo (S.B (n - 1)) (n - 1) j))
theorem steps (ok : S.Ok) (form : FormPart) (q : Quiet S.g S.T j a) (hn : n < 28) {d : Desk Tri} (h : Desked S n j d) :
    let y := eval a (d.step j W (.inr (bid S n j)))
    Desked S (n + 1) j y.2 ∧ y.1.mark = (if n = 0 then none else some (tK, 0, n - 1)) ∧ (n = 27 → y.1.stored = some S.key) ∧ y.1.trusts = none := by
  obtain ⟨ar, h₀, h₁, -⟩ := h
  rcases n with _ | n
  · have hold : d.holds j W tK parts = some (0, ⟨fun _ => none, ∅⟩) := by
      have : W.shape parts tK.committee (target tK) = some (tK, []) := form.shape
      simp only [Desk.holds, this, Option.bind_some, bare_tK, if_true]; rfl
    have par : j ∈ tK.parties := by rw [show tK.parties = univ from MoulinMajority.Witness.trio_on_zero]; exact mem_univ j
    have mem : j ∈ everyone tK := mem_union_left _ par
    have adm : eval a (admits tK ([], []) parts) = true := by
      rw [admits, eval_bind, show eval a (wish (.cohort _ _)) = a (.cohort _ _) from rfl, q.cohort, eval_bind, eval_pure]
      refine decide_eq_true ⟨?_, ?_⟩
      · exact Eq.trans (by decide) (List.ofFn_const ..).symm
      · show ¬ (([1] : Bytes) = [3]); decide
    simp only [bid, if_true, Desk.step, hold]
    rw [if_pos ⟨h₀ rfl, MoulinMajority.Witness.mk0_ok, mem⟩, eval_bind, adm, if_neg (by simp), eval_bind, show eval a (wish (.old _ (.nonce _))) = a (.old _ (.nonce _)) from rfl, q.nonce, eval_bind, eval_pure]
    refine ⟨⟨ar, nofun, fun k e => ?_, nofun⟩, rfl, nofun, if_pos par⟩
    obtain rfl : k = 0 := by omega
    refine ⟨_, put_at d.procs _, ?_⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, nofun⟩
  obtain ⟨x, hx, sit⟩ := h₁ n rfl
  obtain ⟨w, b, y, e, dp, sit', st⟩ := takes ok form q (by omega) sit
  simp only [bid, if_neg (Nat.succ_ne_zero n), Desk.step, Nat.add_sub_cancel, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, ar, e, eval_pure, if_neg dp]
  refine ⟨⟨rfl, nofun, fun k u => ?_, fun u => ?_⟩, by rw [show b.proc.t = tK from sit'.task, show b.proc.rid = 0 from sit'.rid, sit.age], fun u => ?_, by trivial⟩
  · obtain rfl : k = n + 1 := by omega
    exact ⟨_, put_at d.procs _, sit'⟩
  · obtain ⟨r, rfl, v⟩ := st (by omega)
    exact ⟨r, by simp [Desk.records], v⟩
  · obtain ⟨r, rfl, v⟩ := st (by omega)
    exact congrArg some v
end
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Won
