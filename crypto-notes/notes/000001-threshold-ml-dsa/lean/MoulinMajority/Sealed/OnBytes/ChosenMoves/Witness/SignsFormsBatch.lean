import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsPlan
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.StoresForms
import MoulinMajority.Witness.OnBytes.RunIdealStart
/-! # How a party reads the replies of the batch, and what its tags cover -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Common.Hop (eval eval_bind eval_pure)
open MoulinMajority.ByteMove.Hand (Tri Sit zeros commonOf privateOf listOf handOf sumOf)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand.Walk hiding shape
open MoulinMajority.Byte
variable (key : KeyInfo)

theorem fb_olds : (tB key).partyList = [st 3, st 4, st 5] := sort1
theorem fb_f : (tB key).f = 1 := by simp [Task.f, Setup.f, MoulinMajority.Witness.trio]
theorem fb_k : Size.slots 4 = 0 := rfl
theorem fb_dealers : (tB key).dealers = [st 3, st 4, st 5] := by
  have : (tB key).dealers = (tB key).partyList.take (2 * (tB key).f + 1) := rfl
  rw [this, fb_f, fb_olds]; rfl
theorem fb_news : (tB key).receiverList = [] := by simp [Task.receiverList, Task.receivers]
theorem fb_groups : (tB key).groups 2816 = 1408 := by rw [Task.groups, fb_f]; rfl
theorem fb_folds : (tB key).plan.k1 ≤ 2 ^ 12 ∧ (tB key).plan.k2 ≤ 2 ^ 12 :=
  show (tB ⟨0, 0, 0, 0, 0⟩).plan.k1 ≤ 2 ^ 12 ∧ (tB ⟨0, 0, 0, 0, 0⟩).plan.k2 ≤ 2 ^ 12 by decide +kernel
theorem fb_tags (d : ℕ) : (taggers (tB key) d).sort (· ≤ ·) = [st 3, st 4, st 5] := by
  have : taggers (tB key) d = new := by unfold taggers; split_ifs <;> rfl
  rw [this, sort1]
theorem fb_first : MoulinMajority.ByteMove.Hand.Walk.First (FB key 0) := ⟨_, rfl, by simp [MoulinMajority.ByteBlame.Road.isList]⟩
theorem fb_late (n) : ∀ f ∈ FB key (n + 1), f ≠ .nonces := by
  rw [show FB key (n + 1) = (tB key).rounds.tail.getD n [] by simp [FB, MoulinMajority.ByteMove.Hand.at']]
  refine MoulinMajority.Linking.Keep.mem_getD (P := fun F => ∀ f ∈ F, f ≠ Field.nonces) ?_ (by simp)
  simp [Task.rounds, checkRounds]
theorem fb_none (n) (a a') : Field.ciphertexts a a' ∉ FB key n := by
  refine MoulinMajority.Linking.Keep.mem_getD (P := fun F => Field.ciphertexts a a' ∉ F) ?_ (by simp)
  simp [Task.rounds, checkRounds]
theorem fb_short (b ν) (hν : ∀ j, (ν j).length = 64) {n} (hn : n < 19) : (commonOf (tB key) (FB key n) b ν).length < 256 ^ 4 := by
  obtain ⟨k1, k2⟩ := fb_folds key
  have sum (a : ℕ) (l) : (a :: l).sum = a + l.sum := List.sum_cons
  interval_cases n <;>
    simp [-List.sum_cons, sum, FB, MoulinMajority.ByteMove.Hand.at', Task.rounds, checkRounds, commonOf, Field.senders, Field.entry, fb_olds, fb_dealers, fb_groups, fb_news, hν, pack_length _, Form.size, width,
      fb_k, zeros] <;> omega
def fbLink (n : ℕ) (i : Sit) (e : Message Tri := {}) : Link Tri := { party := i, task := tB key, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n, last := e }
theorem fb_link (n i) : linkAt (tB key) n i = fbLink key n i := by simp [linkAt, fbLink, fb_k]
theorem fb_cut (b) (n i) (e : Message Tri) : (fbLink key n i e).cut (commonOf (tB key) (FB key n) b fun _ => zeros 64) (privateOf (tB key) (FB key n) b (fun _ _ => []) i) =
    some (cutOf (tB key) (FB key n) b (fun _ => zeros 64) (fun _ _ => []) i) :=
  cut_eq (l := fbLink key n i e) rfl rfl (fun _ => List.length_replicate) fun _ _ _ m _ => (fb_none key n _ _ m).elim
theorem fb_tag (b n i) : tagIn ⟨[], (cutOf (tB key) (FB key n) b (fun _ => zeros 64) (fun _ _ => []) i).ps⟩ = 0 := funext fun j => by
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
theorem fb_served : ∀ k m s, k ≤ m → Served 0 k m s
  | 0, _, _, _ => trivial
  | k + 1, m, s, h => by
    have z := kept_zero (m := m) (by omega) s
    refine ⟨?_, fb_served k _ _ (by omega)⟩
    cases e : Stream.kept 0 m s with
    | nil =>
      have z (a n : ℕ) : integer (Stream.read 0 a n) = 0 := by
        simp only [Stream.read, nth_zero]
        induction List.range n <;> simp_all [integer]
      unfold Stream.kept at e
      dsimp only at e
      rw [show 2 ^ 22 + 1024 = (2 ^ 22 + 1023) + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.filter_cons_of_pos (by simp [z]; omega)] at e
      cases e
    | cons x l => rw [e] at z; exact ⟨x, rfl, by rw [show x = (0, 0) from z]; decide⟩

theorem framed' {c p s : Bytes} (h : c.length < 256 ^ 4) : let y := le 4 c.length ++ c ++ p ++ s ++ zeros 192; let n := y.length - 64 * 3 - s.length
    ¬ y.length < 64 * 3 + s.length ∧ unframe (y.take n) = (c, p) ∧ (y.drop n).take s.length = s ∧ y.drop (n + s.length) = zeros 192 := framed 3 h
theorem formB_shape : W.shape partsB 1 1 = some (.batch new ⟨0, 0, 1, 0, 0⟩ 4, zeros 64) := by
  have p : ((Tri.members 1).sort (· ≤ ·)).map Tri.point = [1, 2, 3] := by rw [sort1]; rfl
  have s : ((Tri.members 1).filter fun i => (counted [1, 2, 3]).tail.contains (.ofNat 256 (Tri.point i))) = Tri.members 1 := by decide +kernel
  show Making.shape (G := Tri) [text "moulin-m-1", [2], [4], List.ofFn (hashAt 1), counted [1, 2, 3], zeros 64, zeros 64, text "sealed"] 1 1 = _
  refine (if_pos ⟨rfl, by rw [s, p]; rfl⟩).trans ((if_pos rfl).trans ?_)
  rw [s]; rfl
theorem formB_first : ∀ (key : KeyInfo) (a : Proc Tri) i l b, i ∈ new → a.t = tB key → a.memory = {} →
    ∃ list, a.reads i (formOf W) l (.reply (replyB key b 0 i)) = pure (.first 0 list) ∧ list i = 0 := fun key a i l b _ ht hm => by
  have pv : privateOf (tB key) (FB key 0) b (fun _ _ => []) i = [] := by simp [privateOf, FB, MoulinMajority.ByteMove.Hand.at', Task.rounds]
  obtain ⟨f₁, f₂, -, f₄⟩ := framed' (p := []) (s := []) (fb_short key b (fun _ => zeros 64) (fun _ => List.length_replicate) (n := 0) (by omega))
  obtain ⟨c₁, -⟩ := cut_split (fb_cut key b 0 i {})
  have u : (formOf W).wire.nonces (tB key) (commonOf (tB key) (FB key 0) b fun _ => zeros 64) = some 0 := by
    have : commonCut (tB key) [.nonces] (commonOf (tB key) (FB key 0) b fun _ => zeros 64) =
        some ⟨(cutOf (tB key) (FB key 0) b (fun _ => zeros 64) (fun _ _ => []) i).cs, []⟩ := by
      rw [← c₁]; simp [commonCut, fbLink, Link.fields, Task.rounds, Field.common]
    show (commonCut (tB key) [.nonces] _).map _ = _
    rw [this]
    refine congrArg some (funext fun j => ?_)
    have := (listed_first (t := tB key) (b := b) (ν := fun _ => zeros 64) (ct := fun _ _ => []) (fb_first key) i j).1
    show block 64 ((Cut.listed (cutOf (tB key) (FB key 0) b (fun _ => zeros 64) (fun _ _ => []) i) j).elim [] (·.2)) 0 = _
    rw [this]; split_ifs
    exacts [block_zeros .., block_zeros 64 0 0]
  have hd : a.depth = 0 := by simp [Proc.depth, hm]
  have rd : ready a.memory = false := by simp [ready, hm]
  refine ⟨⟨fun j => ((List.range [st 3, st 4, st 5].length).map (block 64 (zeros 192))).getD ([st 3, st 4, st 5].idxOf j) 0, commonOf (tB key) (FB key 0) b fun _ => zeros 64,
    (List.range [st 3, st 4, st 5].length).map (block 64 (zeros 192))⟩, ?_, row_zero ..⟩
  unfold Proc.reads replyB
  simp only [ht, hd, rd, pv, fb_tags, Nat.zero_le, if_true, Bool.false_eq_true, if_false, List.length_cons, List.length_nil] at f₁ f₂ f₄ ⊢
  rw [if_neg f₁, f₂, f₄]
  simp only [u]
theorem formB_later : ∀ (key : KeyInfo) (a : Proc Tri) i l b n (w : (x : Want Tri) → x.Ans), key.committee = 1 → i ∈ new → a.t = tB key → a.depth = n → 1 ≤ n → n < 19 → ready a.memory = false →
    lastEntry i a.memory = (b i).entry i → (∀ rid (word : Bytes), w (.pub (.audit rid word)) = (0 : Stream)) →
    ∃ r list own, eval w (a.reads i (formOf W) l (.reply (replyB key b n i))) = .reply r (handOf (tB key) (FB key n) b i) 0 (if n ≤ 1 then none else some 0) list own ∧
      MoulinMajority.ByteMove.Hand.Fits (tB key) (FB key n) b r ∧ r.request = ([], []) ∧ list i = 0 := fun key a i l b n w _ _ ht hd h1 hn rd hl au => by
  let s : Bytes := if n ≤ 1 then [] else zeros 48
  have sl : s.length = if n ≤ 1 then 0 else 48 := by simp only [s]; split_ifs <;> simp [zeros]
  obtain ⟨f₁, f₂, f₃, f₄⟩ := framed' (p := privateOf (tB key) (FB key n) b (fun _ _ => []) i) (s := s) (fb_short key b (fun _ => zeros 64) (fun _ => List.length_replicate) hn)
  obtain ⟨c₁, c₂⟩ := cut_split (fb_cut key b n i (b i))
  set x := cutOf (tB key) (FB key n) b (fun _ => zeros 64) (fun _ _ => []) i
  set c := commonOf (tB key) (FB key n) b fun _ => zeros 64
  have R : roundAt (tB key) n = (tB key, FB key n) := by simp [roundAt, fb_k, FB, MoulinMajority.ByteMove.Hand.at']
  have c₁' : commonCut (tB key) (FB key n) c = some ⟨x.cs, []⟩ := c₁
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hr := heard_eq (l := fbLink key 0 i) (w := { pk := fun _ => [] }) (F := FB key (k + 1)) (b := b) (ν := fun _ => zeros 64) (ct := fun _ _ => []) (i := i)
    (first := none) rfl rfl ⟨Nat.zero_ne_one, fun m => fb_late key k _ m rfl⟩ rfl
  obtain ⟨r, cr, fit, rq⟩ : ∃ r, (formOf W).wire.common (tB key) (k + 1) a.rid 0 c = some r ∧ MoulinMajority.ByteMove.Hand.Fits (tB key) (FB key (k + 1)) b r ∧ r.request = ([], []) := by
    show ∃ r, commonAt (tB key) (k + 1) _ 0 c = some r ∧ _
    unfold commonAt; rw [R]; dsimp only; rw [c₁', Option.map_some]
    refine ⟨_, rfl, ⟨congrArg (·.sum) hr, congrArg (·.list) hr, ?_, congrArg (·.rows) hr, congrArg (·.word) hr⟩, rfl⟩
    exact (if_neg fun v => v.2 (fb_served _ _ _ (Nat.le_add_left ..))).trans (congrArg (·.audited) hr)
  have ow : (formOf W).wire.own (tB key) (k + 1) i ((b i).entry i) (privateOf (tB key) (FB key (k + 1)) b (fun _ _ => []) i) =
      some (handOf (tB key) (FB key (k + 1)) b i, 0) := by
    show (let l : Link Tri := { linkAt (tB key) (k + 1) i with last := { entry := fun _ => (b i).entry i } }; (ownCut l _).map fun x => (l.received x, tagIn x)) = _
    rw [fb_link]
    show ((ownCut (fbLink key (k + 1) i (b i)) _).map fun x => ((fbLink key (k + 1) i { entry := fun _ => (b i).entry i }).received x, tagIn x)) = _
    rw [c₂, Option.map_some, fb_tag]
    have hh : (fbLink key (k + 1) i (b i)).received x = handOf (tB key) (FB key (k + 1)) b i := handed_eq (l := fbLink key (k + 1) i (b i)) rfl rfl rfl
    rw [← hh]
    refine congrArg (fun y => some (y, 0)) (funext₂ fun d j => ?_)
    simp only [Link.received, fbLink]
    by_cases w : j = i
    · subst w; rfl
    · exact if_congr Iff.rfl rfl ((if_neg w).trans (if_neg w).symm)
  refine ⟨r, ⟨fun j => ((List.range [st 3, st 4, st 5].length).map (block 64 (zeros 192))).getD ([st 3, st 4, st 5].idxOf j) 0, c, (List.range [st 3, st 4, st 5].length).map (block 64 (zeros 192))⟩,
    privateOf (tB key) (FB key (k + 1)) b (fun _ _ => []) i ++ s, ?_, fit, rq, row_zero ..⟩
  have sm : (if s.length = 0 then none else some (block 48 s 0)) = if k + 1 ≤ 1 then none else some (0 : Mark) := by
    by_cases v : k + 1 ≤ 1
    · rw [if_pos (by rw [sl, if_pos v]), if_pos v]
    · rw [if_neg (by rw [sl, if_neg v]; decide), if_neg v]; simp only [s, if_neg v, block_zeros]
  unfold Proc.reads replyB
  simp only [ht, hd, hl, rd, fb_tags, Bool.false_eq_true, if_false, List.length_cons, List.length_nil, Nat.succ_ne_zero, ← sl] at f₁ f₂ f₃ f₄ ⊢
  rw [if_neg f₁, f₂, f₃, f₄]
  rw [← sm]
  by_cases v : k + 1 = 2
  · rw [if_pos v, eval_bind]
    erw [show ∀ rid (word : Bytes), eval w (want (.pub (.audit rid word))) = (0 : Stream) from au]
    simp only [eval_pure, cr, ow]
  · rw [if_neg v]
    simp only [pure_bind, eval_pure, cr, ow]

theorem fb_fields {f : Face Tri} (j) (ht : f.task = tB key) (hq : ∀ r ∈ f.past, r.request.1 = []) : linkOf f j = fbLink key f.past.length j := by
  have : f.depth = f.past.length := List.findIdx_eq_length.2 fun r m => by simp [hq r m]
  simp [linkOf, this, ht, fbLink]
/-- The name and the form of the entry that a tag of round n + 1 of the batch covers. -/
def fbForm (n : ℕ) : Bytes × MoulinMajority.Form :=
  if n = 2 then (text "dealt", []) else if n = 15 then (text "gate", [(false, 8), (true, 16), (false, 24), (false, 8)]) else if n = 16 then (text "locked", [])
  else if n = 17 then (text "load", [(false, 1408)]) else if n = 18 then (text "loaded", [(false, 1408)]) else ([], [])
theorem fb_mem {j : Sit} (h : j ∈ new) : j ∈ (tB key).dealers ∧ j ∈ (tB key).partyList := by rw [fb_dealers, fb_olds, ← sort1, and_self, mem_sort]; exact h
theorem fb_tagged {f : Face Tri} (j e) (hj : j ∈ new) (ht : f.task = tB key) (hn : f.past.length < 19) (hq : ∀ r ∈ f.past, r.request.1 = []) :
    W.tagged f j e = ((fbForm f.past.length).1, MoulinMajority.pack (fbForm f.past.length).2 e) := by
  show taggedAt f j e = _
  unfold taggedAt; rw [fb_fields key j ht hq]
  have d := (fb_mem key hj).1
  generalize f.past.length = n at hn
  interval_cases n <;> simp [fbLink, Link.fields, Task.rounds, checkRounds, fbForm, Field.entry, Field.piece, fb_groups, fb_k, d, MoulinMajority.pack]
theorem fb_back {n} (hn : n < 19) : let x := fbForm n
    (x.2 = [] ∨ OnBytes.formOf x.1 x.2.size = x.2) ∧ x.1.length < 2 ^ 64 ∧ x.2.size < 2 ^ 64 := by
  interval_cases n <;> decide +kernel
theorem fb_entry (b : Sit → Message Tri) (i j : Sit) {n e} (hj : j ∈ new) (hn : n < 19) (ne : j ≠ i)
    (h : e = listOf (tB key) (FB key n) b j ∧ (((FB key n).find? MoulinMajority.Linking.Field.Tags).isSome ∨ 17 ≤ n) ∨ e = handOf (tB key) (FB key n) b i false j ∧ 17 ≤ n) :
    cut (Form.span (fbForm n).2) e = e := by
  obtain ⟨d, o⟩ := fb_mem key hj
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · interval_cases n <;>
      simp [FB, MoulinMajority.ByteMove.Hand.at', Task.rounds, checkRounds, MoulinMajority.Linking.Field.Tags, listOf, MoulinMajority.ByteMove.Hand.listed, Field.senders, Field.entry, fbForm, fb_groups, fb_k, d, o,
        cut_cut, cut_nil, Form.span] at h ⊢
  · interval_cases n <;>
      simp [FB, MoulinMajority.ByteMove.Hand.at', Task.rounds, checkRounds, handOf, ne, fbForm, cut_nil, Field.piece, fb_groups, List.find?_cons]
    split <;> simp [fb_groups, cut_cut, cut_nil]
theorem formB_said : ∀ (key : KeyInfo) (f : Face Tri) (b : Sit → Message Tri) i j e, key.committee = 1 → i ∈ new → j ∈ new → f.task = tB key → f.past.length < 19 → (∀ r ∈ f.past, r.request.1 = []) → j ≠ i →
    (e = listOf (tB key) (FB key f.past.length) b j ∧ (((FB key f.past.length).find? MoulinMajority.Linking.Field.Tags).isSome ∨ 17 ≤ f.past.length) ∨
      e = handOf (tB key) (FB key f.past.length) b i false j ∧ 17 ≤ f.past.length) →
    ∃ x, W.said f j e = .inl x ∧ x.1.length < 2 ^ 64 ∧ x.2.length < 2 ^ 64 := fun key f b i j e _ _ hj ht hn hq ne h => by
  obtain ⟨c, l₁, l₂⟩ := fb_back hn
  have u := fb_entry key b i j hj hn ne h
  have len : (MoulinMajority.pack (fbForm f.past.length).2 e).length = (fbForm f.past.length).2.size := pack_length ..
  refine ⟨_, if_pos ?_, ?_⟩ <;> rw [fb_tagged key j e hj ht hn hq]
  · show MoulinMajority.unpack (OnBytes.formOf _ (List.length _)) _ = e
    dsimp only; rw [len]
    rcases c with c | c
    · rw [c] at u ⊢
      have z : ∀ g : MoulinMajority.Form, MoulinMajority.unpack g [] = 0 := fun g => by
        induction g with
        | nil => rfl
        | cons x l ih => funext n; simp [MoulinMajority.unpack, cat, ih, integer]
      rw [show MoulinMajority.pack [] e = [] from rfl, z, ← u]; exact (cut_zero _).symm
    · rw [c, unpack_pack', u]
  · exact ⟨l₁, len ▸ l₂⟩
theorem formB_sign : ∀ (key : KeyInfo) (a : Proc Tri) i v, a.t = tB key → a.rid = two →
    a.reads i (formOf W) [(i, key, v)] (.sign 0 request) = pure (.sign 0 (asked key)) := fun key a i v ht hr => by
  have d : decodeParts request = some [List.ofFn two, counted [0], []] := MoulinMajority.ByteMove.Run.Ideal.decode_short (by decide) fun p m => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [List.length_ofFn.le, by decide, by decide]
  have c : (counted [0]).tail.map (·.val) = [0] := by decide
  unfold Proc.reads
  simp only [d, ht, hr, show (tB key).afterCommit = tB key from rfl, c]
  rw [if_pos ⟨trivial, trivial, by decide⟩]; rfl
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
