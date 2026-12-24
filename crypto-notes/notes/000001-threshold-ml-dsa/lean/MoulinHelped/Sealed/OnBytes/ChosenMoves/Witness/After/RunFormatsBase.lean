import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.RunPlan
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.SixWalkHeard
import MoulinHelped.Proof.Programs.All
import MoulinHelped.Proof.ByteEncode
/-! # Frames, cuts and tags of the run on bytes -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.RunSix
open MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinHelped.Byte
open MoulinHelped.ByteMove.Six (Tri Sit S1 tb commonOf privateOf zeros handOf listOf listed heard)
open MoulinHelped.ByteMove.Six.Walk (cutOf cut_eq handed_eq heard_eq mem_ps pieceAt listed_first First nth_zero kept_zero)

open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {t : Task Tri} {F : List (Field Tri)} {b : Sit → Message Tri} {l : Link Tri} {c p : Bytes} {x : Cut Tri}

theorem unframe_at (h : c.length < 2 ^ 32) : unframe (le 4 c.length ++ c ++ p) = (c, p) := by
  have a : (le 4 c.length ++ c ++ p).take 4 = le 4 c.length := by rw [List.append_assoc, List.take_left' (le_length ..)]
  have d : (le 4 c.length ++ c ++ p).drop 4 = c ++ p := by rw [List.append_assoc, List.drop_left' (le_length ..)]
  rw [unframe, a, d, integer_le, Nat.mod_eq_of_lt (by omega), List.take_left, List.drop_left]
/-- A bound on the bytes of a field in the common part, among three parties. -/
def cap : Field Tri → ℕ
  | .nonces => 192 | .sum _ f => f.size | .word n => n | .image n => Form.size [(true, n)] | .clear n => Form.size [(false, n)]
  | .list f => 3 * f.size | .echo _ _ _ f more => 3 * (f.size + more.size) | _ => 0
theorem flat_le {α : Type} (L : List α) (u : α → Bytes) (n : ℕ) (h : ∀ a, (u a).length ≤ n) : (L.flatMap u).length ≤ L.length * n := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; have := h a; omega
theorem tb_three (key : KeyInfo) : (tb key).partyList.length = 3 := by rw [Task.partyList, length_sort]; show #S1 = 3; decide
theorem tb_mem (key : KeyInfo) {j : Sit} : j ∈ (tb key).partyList ↔ j ∈ S1 := by rw [Task.partyList, mem_sort]; rfl
theorem tb_dealers {key : KeyInfo} : (tb key).dealers = (tb key).partyList :=
  (show (tb key).dealers = (tb key).partyList.take (2 * 1 + 1) from rfl).trans (List.take_of_length_le (tb_three key).le)
theorem tb_ok {key : KeyInfo} (h : key.committee = 1) : (tb key).Ok :=
  ⟨by show S1 ⊆ Tri.members key.committee; rw [h], ⟨⟨3, by decide⟩, by show _ ∈ S1; decide⟩,
    ⟨by show 3 ≤ #S1; decide, by show #({1, 2, 3} : Finset ℕ) = 3; decide, by decide⟩, le_rfl, by decide, dvd_rfl, Or.inl ⟨rfl, rfl⟩⟩
theorem size_append (f g : MoulinHelped.Form) : Form.size (f ++ g) = f.size + g.size := by simp [Form.size]
theorem common_le {key : KeyInfo} (h : ∀ w s s' f m, .echo w s s' f m ∈ F → s = (tb key).partyList) : (commonOf (tb key) F b ν).length ≤ (F.map cap).sum := by
  have three := tb_three key
  rw [commonOf, List.length_flatMap]
  refine List.sum_le_sum fun f m => ?_
  cases f
  case nonces =>
    refine (flat_le _ _ 64 fun _ => by simp [ν, zeros]).trans ?_
    simp [Task.receiverList, show (tb key).receivers = ∅ from rfl, three, cap]
  case list f =>
    refine (flat_le _ _ f.size fun _ => (pack_length ..).le).trans ?_
    simp [Field.senders, tb_dealers, three, cap]
  case echo w s s' f more =>
    refine (flat_le _ _ (f.size + more.size) fun _ => (pack_length ..).le.trans ?_).trans ?_
    · simp only [Field.entry, size_append]; split_ifs <;> simp [Form.size]
    · simp [Field.senders, h _ _ _ _ _ m, three, cap]
  case word n => simp [zeros, cap]
  all_goals first | exact (pack_length ..).le | exact Nat.zero_le _
/-- A bound on the bytes of a field in a private part. -/
def pcap (t : Task Tri) (f : Field Tri) : ℕ := (f.senders t).length * ((f.piece t).1.size + 32)
theorem private_le (np : ∀ n, .packed n ∉ F) (j : Sit) : (privateOf t F b ct j).length ≤ (F.map (pcap t)).sum := by
  rw [privateOf, List.length_flatMap]
  refine List.sum_le_sum fun f m => (flat_le _ _ ((f.piece t).1.size + 32) fun i => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · cases f
    case packed => exact (np _ m).elim
    case deal => exact (pack_length ..).le.trans (Nat.le_add_right ..)
    case batched => exact (List.length_append.trans (congrArg₂ _ (pack_length ..) List.length_replicate)).le
    all_goals simp [ct, zeros]
  · cases f <;> first | exact (np _ m).elim | exact List.length_filter_le ..
theorem cut_split (l : Link Tri) (c p : Bytes) :
    l.cut c p = (commonCut l.task l.fields c).bind fun a => (ownCut l p).map fun b => ⟨a.cs, b.ps⟩ := by
  unfold Link.cut commonCut ownCut
  dsimp only
  generalize cutBy _ c = u; generalize cutBy _ p = v
  cases u <;> cases v <;> rfl
theorem cut_parts (hx : l.cut c p = some x) : commonCut l.task l.fields c = some ⟨x.cs, []⟩ ∧ ownCut l p = some ⟨[], x.ps⟩ := by
  rw [cut_split] at hx
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨ha.trans ?_, hb.trans ?_⟩
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ha; rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb; rfl
theorem cut_run (e : l.task = t) (e' : l.fields = F) (h : ∀ a a', Field.ciphertexts a a' ∉ F) :
    l.cut (commonOf t F b ν) (privateOf t F b ct l.party) = some (cutOf t F b ν ct l.party) :=
  cut_eq e e' (fun _ => by simp [ν, zeros]) fun a a' _ m _ => (h a a' m).elim
theorem block_zeros {n m : ℕ} : block n (zeros m) 0 = 0 := by
  funext k; simp only [block, zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem tags_zero {i} (y : Cut Tri) (e : y.ps = (cutOf t F b ν ct i).ps) : tagIn y = 0 := by
  funext j
  unfold tagIn
  rcases h : y.ps.find? _ with _ | z
  · rfl
  obtain ⟨-, -, v⟩ := mem_ps.1 (e ▸ List.mem_of_find?_eq_some h)
  have w := List.find?_some h
  have w := (of_decide_eq_true w).2
  obtain ⟨⟨f, s⟩, z⟩ := z
  dsimp only at v w ⊢; subst v
  cases f <;> simp at w
  · show block 32 ((zeros 32).drop ((zeros 32).length - 32)) 0 = _
    rw [show (zeros 32).length - 32 = 0 from rfl, List.drop_zero]; exact block_zeros
  · show block 32 ((_ ++ zeros 32).drop (List.length (_ ++ zeros 32) - 32)) 0 = _
    rw [List.length_append, show (zeros 32).length = 32 from rfl, Nat.add_sub_cancel, List.drop_left]; exact block_zeros
theorem received_run {i} (y : Cut Tri) (e : y.ps = (cutOf t F b ν ct i).ps) (et : l.task = t) (ei : l.party = i) (el : l.last.entry i = (b i).entry i)
    (hk : t.slots = 0) : l.received y = handOf t F b i := by
  subst ei
  rw [← handed_eq (l := { l with last := b l.party }) (ν := ν) (ct := ct) et rfl hk]
  funext d j
  simp only [Link.received, e]
  split_ifs with u v
  · rfl
  · rw [v, el]
  · rfl
theorem kept_head {m : ℕ} (u : 0 < m) (start : ℕ) : (Stream.kept 0 m start).head? = some (0, 0) := by
  have z (a n : ℕ) : integer (Stream.read 0 a n) = 0 := by
    simp only [Stream.read, nth_zero]
    induction List.range n <;> simp_all [integer]
  unfold Stream.kept
  dsimp only
  rw [show 2 ^ 22 + 1024 = (2 ^ 22 + 1023) + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.filter_cons_of_pos (by simp [z, u])]
  simp [z]
theorem served_zero : ∀ k m start : ℕ, k ≤ m → Served 0 k m start
  | 0, _, _, _ => trivial
  | k + 1, m, _, h => ⟨⟨_, kept_head (by omega) _, by norm_num⟩, served_zero k _ _ (by omega)⟩
theorem cut_cut (n : ℕ × ℕ) (v : Vals) : cut n (cut n v) = cut n v := by funext k; simp only [cut]; split_ifs <;> rfl
theorem size_p (n : ℕ) : 8 * MoulinHelped.Form.size [(false, n)] / 44 = n := by simp [MoulinHelped.Form.size, MoulinHelped.width]; omega
theorem size_q (n : ℕ) : 8 * MoulinHelped.Form.size [(true, n)] / 23 = n := by simp [MoulinHelped.Form.size, MoulinHelped.width]; omega
theorem form_p {y : Bytes} (n) (a₀ : y ≠ text "T") (a : y ≠ text "gate") (b : y.take 1 ≠ text "w")
    (c : ¬ (y = text "coin" ∨ y.take 3 = text "tag") := by decide) : formOf y (MoulinHelped.Form.size [(false, n)]) = [(false, n)] := by
  rw [formOf, if_neg a₀, if_neg a, if_neg b, if_neg c, size_p]
theorem form_q {y : Bytes} (n) (a₀ : y ≠ text "T") (a : y ≠ text "gate") (b : y.take 1 = text "w") : formOf y (MoulinHelped.Form.size [(true, n)]) = [(true, n)] := by
  rw [formOf, if_neg a₀, if_neg a, if_pos b, size_q]
/-- A tag covers bytes if the name and the length tell the form. -/
theorem spelt_of {N : Setting Tri Unit} {f : Face Tri} {i nm} {Φ Ψ : MoulinHelped.Form} {v : Vals} (h : taggedAt f i (cut Φ.span v) = (nm, pack Φ (cut Φ.span v)))
    (same : ∀ u, pack Φ u = pack Ψ u) (sp : Φ.span = Ψ.span) (back : formOf nm Ψ.size = Ψ) (a : nm.length < 2 ^ 64) (s : Ψ.size < 2 ^ 64) :
    Spelt (N.wire.said f i (cut Φ.span v)) := by
  have e : N.wire.tagged f i (cut Φ.span v) = (nm, pack Ψ (cut Φ.span v)) := h.trans (by rw [same])
  refine ⟨nm, pack Ψ (cut Φ.span v), ?_, a, by rw [pack_length]; exact s⟩
  rw [Wire.said, e, if_pos]
  show unpack (formOf nm (pack Ψ _).length) _ = _
  rw [pack_length, back, unpack_pack, ← sp, cut_cut]
theorem pack_nil (u : Vals) : pack [] u = pack [(false, 0)] u := rfl
theorem span_nil : Form.span [] = Form.span [(false, 0)] := rfl
theorem linkOf_task (f : Face Tri) (j : Sit) : (linkOf f j).task = f.task := by unfold linkOf; dsimp only; split <;> rfl
theorem linkOf_party (f : Face Tri) (j : Sit) : (linkOf f j).party = j := by unfold linkOf; dsimp only; split <;> rfl
theorem linkOf_batch {f : Face Tri} (h : ∀ r ∈ f.past, r.request.1 = []) (j : Sit) :
    (linkOf f j).fields = f.task.rounds.getD f.past.length [] ∧ (linkOf f j).picks = [] := by
  have e : f.depth = f.past.length := List.findIdx_eq_length.2 fun r hr => by simp [h r hr]
  unfold linkOf; dsimp only; rw [if_neg (by omega)]; exact ⟨rfl, rfl⟩
end MoulinHelped.Sealed.OnBytes.RunSix
