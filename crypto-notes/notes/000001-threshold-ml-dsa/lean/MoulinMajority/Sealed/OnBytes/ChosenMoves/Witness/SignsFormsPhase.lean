import MoulinMajority.Sealed.OnBytes.ChosenMoves.Witness.SignsFormsBatch
/-! # How a party reads and writes in the online phase of the run that signs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open Classical Finset Common Common.Threshold Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types Mac Memory Need Out Batch Phase hear send)
open MoulinMajority.ByteMove.Hand (Tri Sit zeros commonOf privateOf listOf handOf sumOf Plain)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand.Walk hiding shape
open MoulinMajority.Byte
variable {key : KeyInfo} {f : Face Tri} {n : ℕ}

theorem formW_olds : (tB key).partyList = [st 3, st 4, st 5] := sort1
theorem formW_groups : (tB key).groups 1536 = 768 := by rw [Task.groups, fb_f]; rfl
theorem formW_entry (j : Sit) (name a b x) : Field.entry (tB key) j (.echo name a b x []) = x := by rw [Field.entry, ite_self, List.append_nil]
/-- The link of party i in the phase after n replies. -/
def phaseLink (key : KeyInfo) (n live taken : ℕ) (picks : Bytes) (i : Sit) (e : Message Tri := {}) : Link Tri :=
  { party := i, task := tB key, parts := [], runBelow := .inl 0, first := 0, keys := 0, n := n, attempts := 1, live := live, taken := taken, picks := picks, last := e }
theorem formW_depth (h : Phased key n f) : f.depth = n ∧ n < f.past.length ∧ (f.past.getD n {}).request.1.length = 1 := by
  obtain ⟨pre, base, e, rfl, q⟩ := h.past
  refine ⟨?_, by rw [e]; simp, by rw [e]; simp⟩
  rw [Face.depth, e, List.findIdx_append, if_neg (by rw [List.findIdx_eq_length.2 fun r m => by simp [q r m]]; omega), List.findIdx_cons]
  simp
theorem formW_link (h : Phased key n f) : ∃ live picks, (∀ i, linkOf f i = phaseLink key n live
      ((fit Tri.point new 1 (f.past.headD {}).list).elim 0 fun y => (List.range 32).countP fun n => (y 0 n).1 = 1) picks i) ∧
    (n = 3 ∨ n = 4 → live = 1) ∧ (n ≠ 3 → picks = []) ∧ picks.length ≤ 2 ^ 20 := by
  obtain ⟨d, l, a⟩ := formW_depth h
  refine ⟨_, _, fun i => by
    unfold linkOf; dsimp only
    rw [d, if_pos l, a, h.task, fb_f]; rfl, ?_, ?_, ?_⟩
  · rintro (rfl | rfl)
    · obtain ⟨y, e, c⟩ := (if_pos rfl).mp h.kind.test; rw [e]; exact c
    · obtain ⟨y, e, c⟩ := h.kind.accept rfl; rw [e]; exact c
  · intro u
    have := (if_neg u).mp h.kind.test
    cases e : f.step <;> first | rfl | exact (this _ e).elim
  · cases f.step <;> try exact Nat.zero_le _
    rename_i y
    have (l : List ℕ) : (l.flatMap fun τ => (y τ).elim ([] : Bytes) fun c => List.ofFn fun e => Fin.ofNat 256 (c e % 3).toNat).length ≤ 256 * l.length := by
      induction l with
      | nil => exact Nat.zero_le _
      | cons τ l ih => rw [List.flatMap_cons, List.length_append, List.length_cons]; cases y τ <;> simp only [Option.elim, List.length_nil, List.length_ofFn] at ih ⊢ <;> omega
    exact (this _).trans (by rw [List.length_range]; norm_num)
theorem formW_fields {live taken picks i e} (hn : n < 5) (h : n = 3 ∨ n = 4 → live = 1) : (phaseLink key n live taken picks i e).fields = FW key n := by
  interval_cases n <;> first | rfl | (rw [h (by simp)]; rfl)
/-- The name and the form of the entry that a tag of round n + 1 of the phase covers. -/
def waveForm (n : ℕ) : Bytes × MoulinMajority.Form :=
  if n = 0 then (text "sign", []) else if n = 1 then (text "w", [(true, 768)]) else if n = 2 then (text "w listed", [(true, 768)])
  else if n = 3 then (text "gv", [(false, 1)]) else (text "acc", [(false, 1)])
theorem formW_cut (B : Sit → Message Tri) (i j : Sit) (hj : j ∈ new) (hn : n < 5) (ne : j ≠ i ∨ n ≠ 1) : cut (Form.span (waveForm n).2) (gotW key B n i j) = gotW key B n i j := by
  have o : j ∈ (tB key).partyList := (fb_mem key hj).2
  interval_cases n <;>
    simp [gotW, FW, onlineRounds, listOf, MoulinMajority.ByteMove.Hand.listed, Field.senders, formW_entry, waveForm, formW_groups, o, cut_cut, Form.span]
  have ne : j ≠ i := by simpa using ne
  simp [handOf, ne, Field.piece, List.find?_cons]
  split <;> simp [formW_groups, cut_cut, cut_nil, Form.span]
theorem formW_out (B : Sit → Message Tri) {i j : Sit} (hi : i ∈ new) (hj : j ∉ new) (hn : n < 5) : gotW key B n i j = 0 := by
  have o : j ∉ (tB key).partyList := fun u => hj ((mem_sort _).1 u)
  have ne : j ≠ i := fun e => hj (e ▸ hi)
  interval_cases n <;> simp [gotW, FW, onlineRounds, listOf, MoulinMajority.ByteMove.Hand.listed, Field.senders, handOf, Field.sources, o, ne]
theorem formW_tagged (h : Phased key n f) (hn : n < 5) (j e) : ∃ picks : Bytes, W.tagged f j e = ((waveForm n).1 ++ picks, MoulinMajority.pack (waveForm n).2 e) ∧
    (n ≠ 3 → picks = []) ∧ picks.length ≤ 2 ^ 20 := by
  obtain ⟨live, picks, e', lv, pk, pl⟩ := formW_link h
  refine ⟨picks, ?_, pk, pl⟩
  show taggedAt f j e = _
  unfold taggedAt; dsimp only; rw [e', formW_fields hn lv]
  interval_cases n <;> simp [FW, onlineRounds, phaseLink, waveForm, formW_entry, Field.piece, formW_groups, MoulinMajority.pack]
theorem formW_back (hn : n < 5) {picks : Bytes} (h : n ≠ 3 → picks = []) : let x := waveForm n
    (x.2 = [] ∨ OnBytes.formOf (x.1 ++ picks) x.2.size = x.2) ∧ x.1.length < 2 ^ 10 ∧ x.2.size < 2 ^ 64 := by
  by_cases u : n = 3
  · subst u
    refine ⟨.inr ?_, by decide +kernel, by decide +kernel⟩
    have a : (waveForm 3).1 = [103, 118] := by decide +kernel
    have b : text "T" = [84] := by decide +kernel
    have c : text "gate" = [103, 97, 116, 101] := by decide +kernel
    have d : text "w" = [119] := by decide +kernel
    unfold OnBytes.formOf
    rw [a, b, c, d, if_neg (by simp), if_neg (by simp), if_neg (by simp)]
    decide +kernel
  · rw [h u]; simp only [List.append_nil]
    interval_cases n <;> first | exact absurd rfl u | decide +kernel
theorem formW_said : ∀ (key : KeyInfo) (f : Face Tri) (B : Sit → Message Tri) n i j, key.committee = 1 → i ∈ new → j ∈ new → Phased key n f → n < 5 → j ≠ i →
    ∃ x, W.said f j (gotW key B n i j) = .inl x ∧ x.1.length < 2 ^ 64 ∧ x.2.length < 2 ^ 64 := fun key f B n i j _ _ hj h hn ne => by
  obtain ⟨picks, t, pk, pl⟩ := formW_tagged h hn j (gotW key B n i j)
  obtain ⟨c, l₁, l₂⟩ := formW_back hn pk
  have u := formW_cut (key := key) B i j hj hn (.inl ne)
  generalize gotW key B n i j = e at t u ⊢
  have len : (MoulinMajority.pack (waveForm n).2 e).length = (waveForm n).2.size := pack_length ..
  refine ⟨_, if_pos ?_, ?_⟩ <;> rw [t]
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
  · exact ⟨by dsimp only; rw [List.length_append]; omega, len ▸ l₂⟩
theorem formW_second : ∀ (key : KeyInfo) (f : Face Tri) i (b : Message Tri) tags, i ∈ new → Phased key 1 f → ∃ z, W.clear f i b tags = MoulinMajority.pack [(true, 1536)] b.toCoordinator ++ z :=
  fun key f i b tags hi h => by
  obtain ⟨live, picks, e, lv, -⟩ := formW_link h
  have o : i ∈ (tB key).partyList := (fb_mem key hi).2
  show ∃ z, body (linkOf f i) b [] tags = _
  unfold body; rw [e, formW_fields (by omega) lv]
  exact ⟨_, by simp [FW, onlineRounds, phaseLink, Field.senders, o]; rfl⟩
theorem formW_sixth : ∀ (key : KeyInfo) (f : Face Tri) i (b : Message Tri) tags y, key.committee = 1 → i ∈ new → Phased key 5 f → fit Tri.point new 1 (f.past.headD {}).list = some y →
    (List.range 32).countP (fun n => (y 0 n).1 = 1) = 1 → W.clear f i b tags = MoulinMajority.pack [(true, 1280)] b.toCoordinator := fun key f i b tags y _ hi h e c => by
  obtain ⟨live, picks, e', -⟩ := formW_link h
  have o : i ∈ (tB key).partyList := (fb_mem key hi).2
  show body (linkOf f i) b [] tags = _
  unfold body; rw [e', e, Option.elim, c]
  simp [Link.fields, onlineRounds, phaseLink, Field.senders, o]

theorem formW_common (b) (hn : n < 5) : commonOf (tB key) (FW key n) b (fun _ => []) = commonOf (tB key) (FW key n) b fun _ => zeros 64 := by
  interval_cases n <;> simp [FW, onlineRounds, commonOf]
theorem formW_short (b ν) (hn : n < 5) : (commonOf (tB key) (FW key n) b ν).length < 256 ^ 4 := by
  interval_cases n <;> simp [FW, onlineRounds, commonOf, Field.senders, formW_entry, formW_olds, formW_groups, pack_length _, Form.size, width]
theorem formW_unframe {c p : Bytes} (h : c.length < 256 ^ 4) : unframe (le 4 c.length ++ c ++ p) = (c, p) := by
  have a : (le 4 c.length ++ c ++ p).take 4 = le 4 c.length := by rw [List.append_assoc]; exact List.take_left' (le_length ..)
  have b : (le 4 c.length ++ c ++ p).drop 4 = c ++ p := by rw [List.append_assoc]; exact List.drop_left' (le_length ..)
  rw [unframe, a, b, integer_le, Nat.mod_eq_of_lt h, List.take_left, List.drop_left]
theorem formW_tags {t F b ν ct i} : tagIn (cutOf t F b ν ct i) = 0 := funext fun j => by
  unfold tagIn
  cases e : List.find? _ _ with
  | none => rfl
  | some y =>
    obtain ⟨⟨f, k⟩, z⟩ := y
    obtain ⟨-, -, v⟩ := (mem_ps (ν := ν)).1 (List.mem_of_find?_eq_some e)
    have w₀ := List.find?_some e
    have w := (of_decide_eq_true w₀).2
    dsimp only at v w; subst v
    cases f <;> simp at w
    · simp [pieceAt, zeros]; exact block_zeros 32 32 0
    · have : ∀ u : Bytes, (u ++ zeros 32).drop ((u ++ zeros 32).length - 32) = zeros 32 := fun u => List.drop_left' (by simp [zeros])
      simp only [pieceAt, Option.elim, this]; exact block_zeros 32 32 0
theorem formW_entries (h : Phased key n f) (hn : n < 5) (B : Sit → Message Tri) (i : Sit) :
    entriesAt f i ((B i).entry i) (commonOf (tB key) (FW key n) B fun _ => []) (privateOf (tB key) (FW key n) B (fun _ _ => []) i) = some (gotW key B n i, 0) := by
  obtain ⟨live, picks, e, lv, -⟩ := formW_link h
  unfold entriesAt; dsimp only; rw [e]
  generalize Option.elim _ _ _ = taken
  let l := phaseLink key n live taken picks i { entry := fun _ => (B i).entry i }
  have fl : l.fields = FW key n := formW_fields hn lv
  have c : l.cut (commonOf (tB key) (FW key n) B fun _ => zeros 64) (privateOf (tB key) (FW key n) B (fun _ _ => []) i) =
      some (cutOf (tB key) (FW key n) B (fun _ => zeros 64) (fun _ _ => []) i) :=
    cut_eq (l := l) rfl fl (fun _ => List.length_replicate) fun _ _ _ m => by interval_cases n <;> simp [FW, onlineRounds] at m
  erw [fl]
  rw [if_neg (by interval_cases n <;> simp [FW, onlineRounds]), formW_common B hn]
  erw [c]
  rw [Option.map_some, formW_tags, h.kind.spread]
  refine congrArg (fun y => some (y, 0)) ?_
  unfold gotW
  by_cases u : n = 1
  · subst u
    rw [if_pos rfl, if_pos (by simp)]
    have hh : (phaseLink key 1 live taken picks i (B i)).received (cutOf (tB key) (FW key 1) B (fun _ => zeros 64) (fun _ _ => []) i) = handOf (tB key) (FW key 1) B i :=
      handed_eq (l := phaseLink key 1 live taken picks i (B i)) rfl rfl rfl
    rw [← hh]
    funext j
    simp only [Link.received, phaseLink, l]
    by_cases w : j = i
    · subst w; rfl
    · exact if_congr Iff.rfl rfl ((if_neg w).trans (if_neg w).symm)
  · rw [if_neg u, if_neg (by simpa using u)]
    have hr := heard_eq (l := plainLink (tB key) 0 i) (w := { pk := fun _ => [] }) (t := tB key) (F := FW key n) (b := B) (ν := fun _ => zeros 64) (ct := fun _ _ => []) (i := i)
      (first := none) rfl rfl ⟨Nat.zero_ne_one, fun m => by interval_cases n <;> simp [FW, onlineRounds] at m⟩ rfl
    exact congrArg (·.list) hr
theorem formW_listed (h : Phased key n f) (h2 : 2 ≤ n) (hn : n < 5) (e : Sit → Vals) (c : ∀ j ∈ new, cut (Form.span (waveForm n).2) (e j) = e j) (z : ∀ j ∉ new, e j = 0) :
    W.unlisted f.task f.depth (W.listed f e) = e := by
  obtain ⟨live, picks, e', lv, -⟩ := formW_link h
  have a : W.listed f e = MoulinMajority.pack (waveForm n).2 (e (st 3)) ++ MoulinMajority.pack (waveForm n).2 (e (st 4)) ++ MoulinMajority.pack (waveForm n).2 (e (st 5)) := by
    show (f.task.partyList.flatMap fun j => let l := linkOf f j; l.fields.flatMap fun y => MoulinMajority.pack (y.entry l.task j) (e j)) = _
    simp only [h.task, formW_olds, e', formW_fields hn lv]
    interval_cases n <;> simp [FW, onlineRounds, phaseLink, waveForm, formW_entry, formW_groups]
  have len (v) : (MoulinMajority.pack (waveForm n).2 v).length = (waveForm n).2.size := pack_length ..
  have fm : [if n = 2 then (true, 8 * (waveForm n).2.size / 23) else (false, 8 * (waveForm n).2.size / 44)] = (waveForm n).2 := by
    interval_cases n <;> decide +kernel
  rw [a, (formW_depth h).1, h.task]
  funext j
  show (let k := (_ : Bytes).length / #(tB key).parties; if j ∈ (tB key).parties then
    MoulinMajority.unpack [if n = 2 then (true, 8 * k / 23) else (false, 8 * k / 44)] (List.take k (List.drop (k * (tB key).partyList.idxOf j) _)) else 0) = _
  have k : (MoulinMajority.pack (waveForm n).2 (e (st 3)) ++ MoulinMajority.pack (waveForm n).2 (e (st 4)) ++ MoulinMajority.pack (waveForm n).2 (e (st 5))).length / #(tB key).parties = (waveForm n).2.size := by
    rw [show #(tB key).parties = 3 from (by decide : #(Tri.members 1) = 3)]; simp only [List.length_append, len]; omega
  dsimp only
  by_cases hj : j ∈ new
  swap; · rw [if_neg (show j ∉ (tB key).parties from hj), z j hj]
  rw [k, if_pos (show j ∈ (tB key).parties from hj), fm, formW_olds, ← c j hj, ← unpack_pack']
  congr 1
  rcases (show j = st 3 ∨ j = st 4 ∨ j = st 5 by revert j; decide) with rfl | rfl | rfl
  · rw [show [st 3, st 4, st 5].idxOf (st 3) = 0 by decide, Nat.mul_zero, List.drop_zero, List.append_assoc]; exact List.take_left' (len _)
  · rw [show [st 3, st 4, st 5].idxOf (st 4) = 1 by decide, Nat.mul_one, List.append_assoc, List.drop_left' (len _)]; exact List.take_left' (len _)
  · rw [show [st 3, st 4, st 5].idxOf (st 5) = 2 by decide, List.drop_left' (by rw [List.length_append, len, len]; omega)]; exact List.take_of_length_le (len _).le
theorem formW_online : ∀ (key : KeyInfo) (a : Proc Tri) i l (b : Phase Tri) (B : Sit → Message Tri) n s k, key.committee = 1 → i ∈ new → a.t = tB key → a.memory.phases 1 = some b → b.wait = some k →
    b.log.head? = some (s, B i) → Phased key n (faceAt b) → n < 5 → (s.lists → gotW key B n i i = (B i).entry i) →
    a.reads i (formOf W) l (.online 0 (replyW key B n i)) = pure (.online 0 (gotW key B n i) 0) := fun key a i l b B n s k _ hi ht hp hw hl h hn _ => by
  have un : unframe (replyW key B n i) = (commonOf (tB key) (FW key n) B fun _ => [], privateOf (tB key) (FW key n) B (fun _ _ => []) i) := formW_unframe (formW_short B _ hn)
  have en : (formOf W).wire.entries (faceAt b) i ((B i).entry i) (commonOf (tB key) (FW key n) B fun _ => []) (privateOf (tB key) (FW key n) B (fun _ _ => []) i) =
      some (gotW key B n i, 0) := formW_entries h hn B i
  have ec : (faceAt b).echo ≠ ∅ := by rw [h.kind.echo, if_neg (by omega)]; exact (show (new).Nonempty from ⟨i, hi⟩).ne_empty
  have hon : only a.t.signers (gotW key B n i) = gotW key B n i := by
    rw [ht]; funext j
    by_cases hj : j ∈ new
    exacts [if_pos hj, (if_neg hj).trans (formW_out B hi hj hn).symm]
  unfold Proc.reads
  simp only [Nat.zero_add, hp, hw, hl, un, en, if_neg ec, hon]
  rw [if_neg]
  intro v
  refine v.2.2 ?_
  have a₁ := h.kind.lists; have a₂ := h.kind.spread
  rw [v.1] at a₁
  have b₁ := of_decide_eq_true a₁.symm
  have b₂ : n ≠ 1 := fun u => v.2.1 (by rw [a₂]; exact decide_eq_true u)
  exact formW_listed h (by omega) hn _ (fun j hj => formW_cut B i j hj hn (.inr b₂)) fun j hj => formW_out B hi hj hn
theorem formNext : FormNext := ⟨formB_shape, formB_first, formB_later, formB_said, formB_sign, formW_online, formW_said, formW_second, formW_sixth⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
