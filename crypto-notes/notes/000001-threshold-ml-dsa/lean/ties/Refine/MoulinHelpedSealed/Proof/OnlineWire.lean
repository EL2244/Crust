import Refine.MoulinHelpedSealed.Proof.OnlineModel
import Refine.MoulinHelpedSealed.Proof.Values
/-! # A phase of the process beside a state of the session model -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Refine.Helped.Sign
open Refine.MoulinHelpedSealed.Ev (answers sendP tookLate eval_reply eval_after eval_sign)
namespace Online
variable (F : Fixed G V)
/-- The run c of the process has sent the last message of H in an online phase, on the hash v. -/
structure Beside (c : Sessions.Phase G) (H : Here G) (v : Dig) (m : Outgoing G OutputShares) : Prop where
  (party : c.party = F.i ∧ H.l.party = F.i) (task : c.transcript.task = H.l.task) (head : c.log.head? = some (m, H.l.last))
  (echo : H.echo = m.echo) (lists : H.lists = m.lists) (spread : H.spread = m.spread)
  (fields : ∀ j, (linkOf (faceAt c) j).fields = H.l.fields) (picks : ∀ j, (linkOf (faceAt c) j).picks = H.l.picks) (digest : H.l.digest = List.ofFn v)
  (keys : ∀ j ∈ H.l.task.parties, j ≠ F.i → H.keys j = List.ofFn (F.store.2.1 j)) (home : ∀ j ∈ H.l.task.parties, F.In j)
  (plain : ∃ S key K T, H.l.task = .batch S key ⟨K, 0, 0, T⟩) (mem : F.i ∈ H.l.task.parties) (sound : Refine.Helped.Sound H.l.task) (short : H.l.picks.length ≤ 8192)
/-- The forms of the rounds that have tags. -/
inductive Shape (H : Here G) (e : ℕ) : Prop
  | quiet : e = 0 → H.l.fields = [.echo "sign" H.l.task.partyList H.l.task.partyList] → H.lists = false → H.spread = false → H.l.picks = [] → H.l.last = {} → Shape H e
  | spread n : e = 1 → n ≤ 32 → H.l.fields = [.batched "w" (true, 1536 * n)] → H.lists = true → H.spread = true → H.l.picks = [] →
      (∀ j ∈ H.l.task.parties, H.l.last.entry j = cut (0, H.l.task.groups (1536 * n)) (H.l.last.entry j)) → Shape H e
  | listed w h n : (e = 2 ↔ h = true) → n ≤ 1536 * 32 → H.l.fields = [.echo w H.l.task.partyList H.l.task.partyList [(h, n)]] → H.lists = true → H.spread = false →
      (w = "w listed" ∧ h = true ∧ H.l.picks = [] ∨ w = "gv" ∧ h = false ∨ w = "acc" ∧ h = false ∧ H.l.picks = []) →
      (∀ j, H.l.last.entry j = H.l.last.entry H.l.party) → H.l.last.entry H.l.party = cut (span (h, n)) (H.l.last.entry H.l.party) → Shape H e
variable {F} {c : Sessions.Phase G} {H : Here G} {v : Dig} {m : Outgoing G OutputShares} {e : ℕ}
open Refine.Helped (RoundOk FitsPiece isListed mem_olds echo_entry keepers_plain)
theorem Beside.slots (h : Beside F c H v m) : H.l.task.slots = 0 ∧ H.l.task.receivers = ∅ := by obtain ⟨_, _, _, _, e⟩ := h.plain; rw [e]; exact ⟨rfl, rfl⟩
theorem link_parts (f : Face G) (j) : (linkOf f j).task = f.task ∧ (linkOf f j).party = j := by unfold linkOf; dsimp only; split <;> exact ⟨rfl, rfl⟩
theorem Beside.face (h : Beside F c H v m) : (faceAt c).task = H.l.task ∧ (faceAt c).echo = H.echo ∧ (faceAt c).lists = H.lists ∧ (faceAt c).spread = H.spread := by
  unfold faceAt; rw [h.head]; exact ⟨h.task, h.echo.symm, h.lists.symm, h.spread.symm⟩
def isSpread : MoulinHelped.Field G → Bool | .batched .. => true | _ => false
/-- The field, its name and the form of what its tags cover. -/
structure Named (H : Here G) (f : MoulinHelped.Field G) (w : String) (x : Bool × ℕ) : Prop where
  fields : H.l.fields = [f]
  kind : (∃ Φ, f = .echo w H.l.task.partyList H.l.task.partyList Φ ∧ ∀ u, pack Φ u = pack [x] u) ∨ ∃ n, f = .batched w n ∧ x = (n.1, H.l.task.groups n.2)
  form : formOf (text w ++ H.l.picks) (MoulinHelped.Form.size [x]) = [x]
  small : x.2 ≤ 2 ^ 16 ∧ (text w).length ≤ 16
  spans : MoulinHelped.Form.span (f.entry H.l.task H.l.party) = span x ∨ isSpread f
theorem size_p (n : ℕ) : 8 * MoulinHelped.Form.size [(false, n)] / 44 = n := by simp [MoulinHelped.Form.size, MoulinHelped.width]; omega
theorem size_q (n : ℕ) : 8 * MoulinHelped.Form.size [(true, n)] / 23 = n := by simp [MoulinHelped.Form.size, MoulinHelped.width]; omega
theorem form_p {y : Bytes} (n) (a : y ≠ text "T" ∧ y ≠ text "gate") (b : y.take 1 ≠ text "w")
    (c : ¬ (y = text "coin" ∨ y.take 3 = text "tag") := by decide) : formOf y (MoulinHelped.Form.size [(false, n)]) = [(false, n)] := by
  rw [formOf, if_neg a.1, if_neg a.2, if_neg b, if_neg c, size_p]
theorem form_q {y : Bytes} (n) (a : y ≠ text "T" ∧ y ≠ text "gate") (b : y.take 1 = text "w") : formOf y (MoulinHelped.Form.size [(true, n)]) = [(true, n)] := by
  rw [formOf, if_neg a.1, if_neg a.2, if_pos b, size_q]
theorem groups_le (t : MoulinHelped.Task G) (n : ℕ) : t.groups n ≤ n := by
  unfold Task.groups Check.ceilDiv
  rcases n with _ | n
  · simp
  · exact (Nat.div_le_iff_le_mul_add_pred (by omega)).2 (by rw [Nat.add_sub_cancel]; have : n + 1 ≤ (t.f + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (by omega); omega)
theorem Shape.named (hs : Shape H e) : ∃ f w x, Named H f w x ∧ (∀ j ∈ H.l.task.parties, H.l.last.entry j = cut (span x) (H.l.last.entry j)) ∧
    (H.spread = true ↔ isSpread f) ∧ (H.spread = false → ∀ j, H.l.last.entry j = H.l.last.entry H.l.party) ∧
    (H.lists = false → x = (false, 0) ∧ H.spread = false) ∧ (H.lists = true → H.spread = false → (e = 2 ↔ x.1 = true) ∧ f = .echo w H.l.task.partyList H.l.task.partyList [x]) := by
  cases hs with
  | quiet _ a b d p l =>
    refine ⟨_, _, (false, 0), ⟨a, .inl ⟨_, rfl, fun _ => rfl⟩, by rw [p]; exact form_p 0 (by decide) (by decide), by decide, .inl (by rw [echo_entry]; rfl)⟩, fun j _ => ?_, by simp [d, isSpread], fun _ _ => by rw [l]; rfl,
      fun _ => ⟨rfl, d⟩, fun u => by simp [b] at u⟩
    rw [l]; funext k; simp [cut, span]; rfl
  | spread n _ a b d s p l =>
    refine ⟨_, _, (true, H.l.task.groups (1536 * n)), ⟨b, .inr ⟨_, rfl, rfl⟩, by rw [p]; exact form_q _ (by decide) (by decide), ⟨?_, by decide⟩, .inr rfl⟩, l, by simp [s, isSpread],
      fun u => by simp [s] at u, fun u => by simp [d] at u, fun _ u => by simp [s] at u⟩
    have := groups_le H.l.task (1536 * n); show _ ≤ _; omega
  | listed w h n a b d l s p q r =>
    refine ⟨_, w, (h, n), ⟨d, .inl ⟨_, rfl, fun _ => rfl⟩, ?_, ⟨by show n ≤ _; omega, ?_⟩, .inl (by rw [echo_entry]; simp [MoulinHelped.Form.span])⟩, fun j _ => by rw [q j]; exact r, by simp [s, isSpread], fun _ => q,
      fun u => by simp [l] at u, fun _ _ => ⟨a, rfl⟩⟩
    · rcases p with ⟨rfl, rfl, p⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, p⟩
      · rw [p]; exact form_q _ (by decide) (by decide)
      · exact form_p _ ⟨fun u => absurd (congrArg (·.take 1) u) (by show [_] ≠ _; decide), fun u => absurd (congrArg (·.take 2) u) (by show [_, _] ≠ _; decide)⟩ (by show [_] ≠ _; decide)
          fun u => u.elim (fun u => absurd (congrArg (·.take 1) u) (by show [_] ≠ _; decide)) fun u => absurd (congrArg (·.take 1) u) (by show [_] ≠ _; decide)
      · rw [p]; exact form_p _ (by decide) (by decide)
    · rcases p with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
variable {f : MoulinHelped.Field G} {w : String} {x : Bool × ℕ}
theorem span_one (y : Bool × ℕ) : MoulinHelped.Form.span [y] = span y := by simp [MoulinHelped.Form.span]
theorem said_eq (h : Beside F c H v m) (hn : Named H f w x) (j) {u : Vals} (hu : u = cut (span x) u) :
    F.D.wire.said (faceAt c) j u = .inl (text w ++ H.l.picks, pack [x] u) := by
  have e : F.D.wire.tagged (faceAt c) j u = (text w ++ H.l.picks, pack [x] u) := by
    show taggedAt _ _ _ = _
    unfold taggedAt
    dsimp only
    rw [h.fields, hn.fields, h.picks, (link_parts _ _).1, h.face.1]
    rcases hn.kind with ⟨Φ, rfl, p⟩ | ⟨n, rfl, rfl⟩
    · simp only [List.findSome?_cons, echo_entry, p, Option.getD_some]
    · rfl
  rw [Wire.said, e, if_pos]
  show unpack (formOf _ (pack [x] u).length) _ = u
  rw [Byte.pack_length, hn.form, Byte.unpack_pack, span_one, ← hu]
theorem tag_eq (h : Beside F c H v m) (hn : Named H f w x) {a b o : Party G} (ha : a ∈ H.l.task.parties) (hb : b ∈ H.l.task.parties)
    (ho : o = if a = F.i then b else a) (ne : o ≠ F.i) (u : Vals) :
    List.ofFn (echoAt F o a b v (.inl (text w ++ H.l.picks, pack [x] u))) = H.tagAt F.X w a b (pack [x] u) := by
  have := h.short; have := hn.small
  have pt (j : Party G) : H.l.task.part j = Sealed.OnBytes.part j := by simp [Task.part, Task.number, h.slots.2, Sealed.OnBytes.part]
  rw [echoAt, Fixed.point_echo (h.home a ha) (h.home b hb) (by rw [List.length_append]; omega) (by
    rw [Byte.pack_length]; simp only [MoulinHelped.Form.size, MoulinHelped.width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; split <;> omega),
    Fixed.ofFn_first, Here.tagAt, h.party.2, ← ho, h.keys o (by rw [ho]; split <;> assumption) ne, Link.tagged, pt, pt, h.digest]
theorem Named.targets (hn : Named H f w x) (j) : f.senders H.l.task = H.l.task.partyList ∧ f.targets H.l.task j = H.l.task.partyList.erase j := by
  rcases hn.kind with ⟨Φ, rfl, p⟩ | ⟨n, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
theorem nodup_list (t : MoulinHelped.Task G) : t.partyList.Nodup := Finset.sort_nodup ..
/-- The message of the run is that of H. -/
theorem clear_eq (h : Beside F c H v m) (hs : Shape H e) (he : H.echo = H.l.task.parties) :
    F.D.wire.clear (faceAt c) F.i H.l.last (tagsAt F v (faceAt c) (.sent H.l.last)) = H.messageAt F.X H.l.last := by
  obtain ⟨f, w, x, hn, cu, sp, same, -⟩ := hs.named
  have tg : ((H.l.task.partyList.erase F.i).flatMap fun j => List.ofFn (tagsAt F v (faceAt c) (.sent H.l.last) j)) =
      (H.l.task.partyList.erase F.i).flatMap fun j => H.tagAt F.X w F.i j (pack [x] (H.l.last.entry j)) := by
    refine List.flatMap_congr fun j hj => ?_
    have hj := (nodup_list _).mem_erase_iff.1 hj
    simp only [tagsAt]
    rw [if_pos (by rw [h.face.2.1, he]; exact h.mem), said_eq h hn _ (cu j (mem_olds.1 hj.2))]
    exact tag_eq h hn h.mem (mem_olds.1 hj.2) (if_pos rfl).symm hj.1 _
  show body _ _ _ _ = _
  unfold body Here.messageAt
  rw [h.fields, hn.fields, (link_parts _ _).1, (link_parts _ _).2, h.face.1, h.party.2,
    List.filter_cons_of_pos (by rw [(hn.targets F.i).1]; simpa using mem_olds.2 h.mem)]
  simp only [List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rcases hn.kind with ⟨Φ, rfl, p⟩ | ⟨n, rfl, rfl⟩
  · have s : H.spread = false := by simpa [isSpread] using sp
    simp only [Here.tagsAt, Here.entryAt, h.party.2, Field.targets, tg, echo_entry, p]
    congr 1
    exact List.flatMap_congr fun j _ => by rw [same s j, h.party.2]
  · simp only [Here.tagsAt, Here.entryAt, h.party.2, Field.targets, tg]; rfl
theorem clear_last (h : Beside F c H v m) {n} (hf : H.l.fields = [.toCoordinator H.l.task.partyList [(true, 1280 * n)]]) (tags) :
    F.D.wire.clear (faceAt c) F.i H.l.last tags = H.messageAt F.X H.l.last ∧ (n ≠ 0 → H.messageAt F.X H.l.last ≠ []) := by
  have e : H.messageAt F.X H.l.last = pack [(true, 1280 * n)] H.l.last.toCoordinator := by
    unfold Here.messageAt
    rw [hf, h.party.2, List.filter_cons_of_pos (by exact decide_eq_true (mem_olds.2 h.mem))]
    simp [Here.tagsAt, Here.entryAt]
  refine ⟨?_, fun u z => ?_⟩
  · show body _ _ _ _ = _
    unfold body
    rw [e, h.fields, hf, (link_parts _ _).1, (link_parts _ _).2, h.face.1, List.filter_cons_of_pos (by exact decide_eq_true (mem_olds.2 h.mem))]
    simp
  · have := congrArg List.length (e.symm.trans z)
    rw [Byte.pack_length] at this
    simp [MoulinHelped.Form.size, MoulinHelped.width] at this; omega
theorem cut_same (h : Beside F c H v m) (b y p) : ({ linkOf (faceAt c) F.i with last := b } : Link G).cut y p = H.l.cut y p := by
  have e : ({ linkOf (faceAt c) F.i with last := b } : Link G).fields = H.l.fields := h.fields F.i
  unfold Link.cut
  rw [e]
  simp only [(link_parts _ _).1, (link_parts _ _).2, h.face.1, h.party.2]
/-- A reply that does not cut is not read. -/
theorem entries_none (h : Beside F c H v m) {y p} (hc : H.l.cut y p = none) : F.D.wire.entries (faceAt c) F.i (H.l.last.entry F.i) y p = none := by
  show entriesAt _ _ _ _ _ = _
  unfold entriesAt
  dsimp only
  rw [cut_same h, hc]; simp
end Online
end Refine.MoulinHelpedSealed
