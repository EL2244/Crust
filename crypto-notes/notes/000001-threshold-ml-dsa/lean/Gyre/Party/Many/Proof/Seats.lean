import Gyre.Party.Many.Statement.Translator
import Gyre.Party.Many.Proof.AlgebraDeal
/-! # The committee that the identity keys of a record name: places, numbers and parties -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party)
open Gyre.Records (Public)
export Gyre.Records.Typed (num)
open Gyre.Party.Many.Deal (roll_rises)
open Gyre.Records.Typed (seat seats member everyone seat_some mem_seats seats_point mem_everyone member_iff member_some)
section Places
variable {p : Setup} {π : Records.Primitives} {pub : Public p.N π} {ids : List π.sig.PK} {f T k k' : ℕ} {j l : Party p}

/-- Honest parties have distinct identity keys. -/
def Apart (pub : Public p.N π) : Prop := ∀ j ∉ p.C, ∀ l ∉ p.C, pub j = pub l → j = l
/-- Each place of the list has a party of its own. -/
structure Seatable (p : Setup) {α : Type} (ids : List α) : Prop where (nodup : ids.Nodup) (short : ids.length ≤ 128) (room : ids.length ≤ #p.C)
theorem seat_lt (h : seat pub ids k = some j) : k < ids.length := let ⟨_, e, _⟩ := seat_some h; (List.getElem?_eq_some_iff.1 e).1
theorem seat_inj (nd : ids.Nodup) (h : seat pub ids k = some j) (h' : seat pub ids k' = some j) : k = k' := by
  obtain ⟨v, e, a⟩ := seat_some h
  obtain ⟨v', e', a'⟩ := seat_some h'
  rcases a with ⟨a, rfl⟩ | ⟨a, b, -⟩ <;> rcases a' with ⟨a', z⟩ | ⟨a', b', -⟩
  · exact (List.getElem?_inj (seat_lt h) nd).1 (e.trans (z ▸ e').symm)
  · exact absurd a' a
  · exact absurd a a'
  · exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 b).1 (nodup_toList _)).1 (b.trans b'.symm)
theorem seat_total (S : Seatable p ids) (hk : k < ids.length) : ∃ j, seat pub ids k = some j := by
  have lt : k < p.C.toList.length := by rw [length_toList]; have := S.room; omega
  rw [seat, List.getElem?_eq_getElem hk, Option.bind_some, List.getElem?_eq_getElem lt]
  cases (List.finRange p.N).find? _ <;> exact ⟨_, rfl⟩
theorem seat_honest (A : Apart pub) (hj : j ∉ p.C) (e : ids[k]? = some (pub j)) : seat pub ids k = some j := by
  rw [seat, e, Option.bind_some]
  rcases a : (List.finRange p.N).find? fun l => l ∉ p.C ∧ pub l = pub j with _ | l
  · simpa [hj] using List.find?_eq_none.1 a j (List.mem_finRange _)
  · have := List.find?_some a
    simp only [decide_eq_true_eq] at this
    rw [A l this.1 j hj this.2]; rfl
theorem num_seat (S : Seatable p ids) (h : seat pub ids k = some j) : num (seats pub f T ids) j = k + 1 := by
  obtain ⟨k', lt, s, e⟩ := seats_point (f := f) (T := T) (mem_seats.2 ⟨k, h⟩)
  have := S.short
  rw [num, e, ZMod.val_natCast_of_lt (by norm_num [q]; omega), seat_inj S.nodup s h]
theorem num_outside (hj : j ∉ (seats pub f T ids).members) : num (seats pub f T ids) j = 0 := by
  have : ((List.range ids.length).find? (seat pub ids · = some j)) = none :=
    Option.not_isSome_iff_eq_none.1 fun h => hj (mem_filter.2 ⟨mem_univ _, h⟩)
  simp only [num, seats, this, Option.elim_none, ZMod.val_zero]
theorem seat_at (S : Seatable p ids) (hj : j ∈ (seats pub f T ids).members) : seat pub ids (num (seats pub f T ids) j - 1) = some j := by
  obtain ⟨k, h⟩ := mem_seats.1 hj
  rwa [num_seat S h, Nat.add_sub_cancel]
theorem mem_seats_num (S : Seatable p ids) : j ∈ (seats pub f T ids).members ↔ num (seats pub f T ids) j ∈ upTo ids.length := by
  rw [upTo, List.mem_range'_1]
  refine ⟨fun h => ?_, fun h => by_contra fun n => by rw [num_outside n] at h; omega⟩
  obtain ⟨k, h⟩ := mem_seats.1 h
  have := seat_lt h
  rw [num_seat S h]; omega
theorem seats_onto (S : Seatable p ids) {i} (hi : i ∈ upTo ids.length) : ∃ j ∈ (seats pub f T ids).members, num (seats pub f T ids) j = i := by
  rw [upTo, List.mem_range'_1] at hi
  obtain ⟨j, h⟩ := seat_total (pub := pub) S (show i - 1 < ids.length by omega)
  exact ⟨j, mem_seats.2 ⟨_, h⟩, by rw [num_seat S h]; omega⟩
theorem seats_num_inj (S : Seatable p ids) (hj : j ∈ (seats pub f T ids).members) (hl : l ∈ (seats pub f T ids).members)
    (e : num (seats pub f T ids) j = num (seats pub f T ids) l) : j = l :=
  Option.some.inj ((seat_at S hj).symm.trans (e ▸ seat_at S hl))
theorem seats_card (S : Seatable p ids) : #(seats pub f T ids).members = ids.length := by
  have : ids.length = #(upTo ids.length).toFinset := by rw [upTo, List.toFinset_card_of_nodup List.nodup_range', List.length_range']
  rw [this]
  exact card_bij (fun j _ => num (seats pub f T ids) j) (fun j hj => List.mem_toFinset.2 ((mem_seats_num S).1 hj))
    (fun _ a _ b => seats_num_inj S a b) fun i hi => let ⟨j, hj, e⟩ := seats_onto S (List.mem_toFinset.1 hi); ⟨j, hj, e⟩
theorem seats_ok (S : Seatable p ids) (hT : ids.length ≤ p.T) (hf : f ≤ p.f) (a : 2 * f + 1 ≤ T) (b : T ≤ ids.length) : (seats pub f T ids).Ok := by
  refine ⟨by rw [seats_card S]; exact hT, a, by rw [seats_card S]; exact b, hf,
    fun j hj l hl e => seats_num_inj S hj hl (congrArg ZMod.val e), fun j hj e => ?_⟩
  have := (mem_seats_num S).1 hj
  rw [upTo, List.mem_range'_1, num, e, ZMod.val_zero] at this
  omega
theorem member_seats (S : Seatable p ids) (i : ℕ) : member (seats pub f T ids) i = if i = 0 then none else seat pub ids (i - 1) := by
  refine Option.ext fun j => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hj, rfl⟩ := member_some h
    have := (mem_seats_num S).1 hj
    rw [upTo, List.mem_range'_1] at this
    rw [if_neg (by omega), seat_at S hj]
  · split_ifs at h with z
    have hj := (mem_seats (f := f) (T := T)).2 ⟨_, h⟩
    have e : num (seats pub f T ids) j = i := by rw [num_seat S h]; omega
    rcases a : member (seats pub f T ids) i with _ | l
    · simpa [hj, e] using List.find?_eq_none.1 a j (List.mem_finRange _)
    · rw [seats_num_inj S (member_some a).1 hj ((member_some a).2.trans e.symm)]
theorem everyone_seats (S : Seatable p ids) (ok : (seats pub f T ids).Ok) : (everyone (seats pub f T ids)).map (num (seats pub f T ids)) = upTo ids.length := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ a b => absurd a (not_lt.2 b.le)) (roll_rises ok fun i h => by simpa using h)
    List.pairwise_lt_range' ((List.perm_ext_iff_of_nodup ((roll_rises ok fun i h => by simpa using h).imp ne_of_lt) List.nodup_range').2 fun i => ?_)
  simp only [List.mem_map]
  exact ⟨fun ⟨j, hj, e⟩ => e ▸ (mem_seats_num S).1 (mem_everyone.1 hj), fun h => let ⟨j, hj, e⟩ := seats_onto S h; ⟨j, mem_everyone.2 hj, e⟩⟩
/-- An honest party sits at the place of its key. -/
theorem seats_honest [BEq π.sig.PK] [LawfulBEq π.sig.PK] (S : Seatable p ids) (A : Apart pub) (hj : j ∉ p.C) (h : pub j ∈ ids) :
    j ∈ (seats pub f T ids).members ∧ num (seats pub f T ids) j = ids.idxOf (pub j) + 1 :=
  have s := seat_honest A hj (List.getElem?_idxOf h)
  ⟨mem_seats.2 ⟨_, s⟩, num_seat S s⟩
theorem mem_seats_honest (A : Apart pub) (hj : j ∉ p.C) (h : pub j ∈ ids) : j ∈ (seats pub f T ids).members :=
  let ⟨_, e⟩ := List.mem_iff_getElem?.1 h; mem_seats.2 ⟨_, seat_honest A hj e⟩
theorem key_of_seat (hj : j ∉ p.C) (h : j ∈ (seats pub f T ids).members) : pub j ∈ ids := by
  obtain ⟨k, h⟩ := mem_seats.1 h
  obtain ⟨v, e, ⟨-, rfl⟩ | ⟨a, -⟩⟩ := seat_some h
  exacts [List.mem_of_getElem? e, absurd a hj]
/-- The corrupt members are the places whose key is no honest party's. -/
theorem corrupt_card (S : Seatable p ids) : #(p.C ∩ (seats pub f T ids).members) = ids.countP fun k => ∀ j ∉ p.C, pub j ≠ k := by
  have : ids.countP (fun k => ∀ j ∉ p.C, pub j ≠ k) = #{v ∈ ids.toFinset | ∀ j ∉ p.C, pub j ≠ v} := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (S.nodup.filter _), List.toFinset_filter]; simp only [decide_eq_true_eq]
  rw [this]
  have at' {j} (hj : j ∈ p.C ∩ (seats pub f T ids).members) : ∃ h : num (seats pub f T ids) j - 1 < ids.length,
      ∀ l ∉ p.C, pub l ≠ ids[num (seats pub f T ids) j - 1] := by
    obtain ⟨v, e, ⟨a, -⟩ | ⟨-, -, a⟩⟩ := seat_some (seat_at S (mem_inter.1 hj).2)
    · exact absurd (mem_inter.1 hj).1 a
    · obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 e; exact ⟨h, a⟩
  refine card_bij (fun j hj => ids[num (seats pub f T ids) j - 1]'(at' hj).1) (fun j hj => mem_filter.2 ⟨List.mem_toFinset.2 (List.getElem_mem _), (at' hj).2⟩)
    (fun j a l b e => Option.some.inj ((seat_at S (mem_inter.1 a).2).symm.trans ((S.nodup.getElem_inj_iff.1 e) ▸ seat_at S (mem_inter.1 b).2))) fun v hv => ?_
  obtain ⟨hv, no⟩ := mem_filter.1 hv
  obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hv)
  obtain ⟨j, h⟩ := seat_total (pub := pub) S lt
  obtain ⟨v, e, ⟨a, rfl⟩ | ⟨a, -⟩⟩ := seat_some h
  · exact absurd (List.getElem?_eq_some_iff.1 e).2.symm (no j a)
  · exact ⟨j, mem_inter.2 ⟨a, mem_seats.2 ⟨k, h⟩⟩, by simp only [num_seat S h, Nat.add_sub_cancel]⟩
end Places

section Records
open Gyre.Party.Bridge (digestOf digestBytes)
variable {p : Setup} {κ : Fixed} {K : ℕ} {pub : Public p.N (primitives p κ K)} {c c' : Committee} {O : Oracles} {j l : Party p} {i : ℕ}
theorem mem_all : i ∈ c.all ↔ 1 ≤ i ∧ i ≤ c.keys.length := by
  simp only [Committee.all, upTo, List.mem_range'_1]; omega
theorem Formed.cap (F : Formed p c) : c.keys.length ≤ p.T := F.2.2.2.2.2.2.2.1
theorem seatable (V : c.Valid O) (F : Formed p c) (room : p.T ≤ #p.C) : Seatable p c.keys := ⟨V.2.2.2.2.2.1, V.2.2.2.1, F.cap.trans room⟩
theorem link_length (V : c.Valid O) (hi : i ∈ c.all) : (c.linkKey i).length = kemBytes := by
  rw [Committee.linkKey, List.length_take, (V.2.2.2.2.2.2.2 i hi).2.1]; rfl
theorem rec_mem (S : Seatable p c.keys) : j ∈ ((sheet κ K c).seated pub).com.members ↔ num ((sheet κ K c).seated pub).com j ∈ c.all :=
  mem_seats_num (π := primitives p κ K) S
theorem rec_onto (S : Seatable p c.keys) (hi : i ∈ c.all) :
    ∃ j ∈ ((sheet κ K c).seated pub).com.members, num ((sheet κ K c).seated pub).com j = i := seats_onto (π := primitives p κ K) S hi
theorem rec_ok (V : c.Valid O) (F : Formed p c) (room : p.T ≤ #p.C) : ((sheet κ K c).seated pub).com.Ok :=
  seats_ok (π := primitives p κ K) (seatable V F room) F.cap F.2.2.2.2.2.2.2.2 V.2.1 V.2.2.1
theorem rec_everyone (S : Seatable p c.keys) (ok : ((sheet κ K c).seated pub).com.Ok) :
    (everyone ((sheet κ K c).seated pub).com).map (num ((sheet κ K c).seated pub).com) = c.all := everyone_seats (π := primitives p κ K) S ok
theorem rec_card (S : Seatable p c.keys) : #((sheet κ K c).seated pub).com.members = c.keys.length := seats_card (π := primitives p κ K) S
theorem rec_member (S : Seatable p c.keys) (i : ℕ) : member ((sheet κ K c).seated pub).com i = party κ pub c i :=
  member_seats (π := primitives p κ K) S i
theorem rec_keys (S : Seatable p c.keys) (hj : j ∈ ((sheet κ K c).seated pub).com.members) :
    ((sheet κ K c).seated pub).keys j = c.linkKey (num ((sheet κ K c).seated pub).com j) := by
  have h := mem_all.1 ((rec_mem S).1 hj)
  refine (if_pos hj).trans ?_
  show (c.all.map c.linkKey).getD (num ((sheet κ K c).seated pub).com j - 1) [] = _
  generalize num ((sheet κ K c).seated pub).com j = n at h
  rw [List.getD_eq_getElem _ _ (by simp [Committee.all, upTo]; omega), List.getElem_map]
  simp only [Committee.all, upTo, List.getElem_range', one_mul]
  rw [Nat.add_sub_cancel' h.1]
theorem rec_vk (S : Seatable p c.keys) (hj : j ∈ ((sheet κ K c).seated pub).com.members) :
    ((sheet κ K c).seated pub).vk j = some (c.keys.getD (num ((sheet κ K c).seated pub).com j - 1) []) := by
  have h := mem_all.1 ((rec_mem S).1 hj)
  show c.keys[num ((sheet κ K c).seated pub).com j - 1]? = _
  rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem]
/-- The key of an honest member is its own. -/
theorem rec_honest (S : Seatable p c.keys) (hj : j ∈ ((sheet κ K c).seated pub).com.members) (hC : j ∉ p.C) :
    c.keys.getD (num ((sheet κ K c).seated pub).com j - 1) [] = pub j := by
  obtain ⟨v, e, ⟨-, rfl⟩ | ⟨a, -⟩⟩ := seat_some (seat_at (π := primitives p κ K) S hj)
  · rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD []) e
  · exact absurd a hC
theorem rec_place (S : Seatable p c.keys) (A : Apart pub) (hj : j ∉ p.C) (h : c.keys.idxOf (show Bytes from pub j) + 1 ∈ c.all) :
    j ∈ ((sheet κ K c).seated pub).com.members ∧ num ((sheet κ K c).seated pub).com j = c.keys.idxOf (show Bytes from pub j) + 1 :=
  have s := seat_honest (π := primitives p κ K) (ids := c.keys) A hj (k := c.keys.idxOf (show Bytes from pub j))
    (List.getElem?_idxOf (α := Bytes) (List.idxOf_lt_length_iff.1 (mem_all.1 h).2))
  ⟨mem_seats.2 ⟨_, s⟩, num_seat (π := primitives p κ K) S s⟩
theorem rec_links (S : Seatable p c.keys) (ok : ((sheet κ K c).seated pub).com.Ok) :
    (everyone ((sheet κ K c).seated pub).com).map ((sheet κ K c).seated pub).keys = c.all.map c.linkKey := by
  rw [← rec_everyone S ok, List.map_map]
  exact List.map_congr_left fun j hj => rec_keys S (mem_everyone.1 hj)
theorem rec_ids (S : Seatable p c.keys) (ok : ((sheet κ K c).seated pub).com.Ok) :
    (everyone ((sheet κ K c).seated pub).com).map ((sheet κ K c).seated pub).vk = c.keys.map some := by
  have : (c.all.map fun i => c.keys[i - 1]?) = c.keys.map some := by
    refine List.ext_getElem (by simp [Committee.all, upTo]) fun k a b => ?_
    simp only [Committee.all, upTo, List.getElem_map, List.getElem_range', one_mul, Nat.add_sub_cancel_left]
    exact List.getElem?_eq_getElem _
  exact .trans (by rw [← rec_everyone S ok, List.map_map]; rfl) this
theorem rec_inj (V : c.Valid O) (S : Seatable p c.keys) :
    Set.InjOn ((sheet κ K c).seated pub).keys ((sheet κ K c).seated pub).com.members := fun j hj l hl e => by
  rw [rec_keys S hj, rec_keys S hl] at e
  exact seats_num_inj (π := primitives p κ K) S hj hl (List.inj_on_of_nodup_map V.2.2.2.2.2.2.1 ((rec_mem S).1 hj) ((rec_mem S).1 hl) e)
theorem rec_foreign (S : Seatable p c.keys) {ids : Fin p.N → Seed} (e : ∀ j ∉ p.C, pub j = (identity κ ids j []).vk) :
    #(p.C ∩ ((sheet κ K c).seated pub).com.members) = foreign κ ids c :=
  (corrupt_card (π := primitives p κ K) S).trans (List.countP_congr fun k _ => by
    simp only [decide_eq_true_eq]; exact forall₂_congr fun j hj => by rw [e j hj]; rfl)
theorem rec_fit (S : Seatable p c.keys) {ids : Fin p.N → Seed} (e : ∀ j ∉ p.C, pub j = (identity κ ids j []).vk) :
    ((sheet κ K c).seated pub).com.Fit ↔ Fit κ ids c := by
  rw [Reshare.Committee.Fit, rec_foreign S e]; rfl
/-- The text behind the purpose of a record. -/
def purposeText (c : Committee) : Bytes := c.label ++ c.origin ++ c.parent ++ [byte c.f, byte c.T, byte c.keys.length] ++ c.keys.flatten
theorem byte_eq {a b : ℕ} (ha : a < 256) (hb : b < 256) (e : byte a = byte b) : a = b := by
  have := congrArg Fin.val e
  simp only [byte, Fin.val_ofNat] at this
  omega
theorem purpose_inj (F : Formed p c) (F' : Formed p c') (e : purposeText c = purposeText c') :
    c.label = c'.label ∧ c.origin = c'.origin ∧ c.parent = c'.parent ∧ c.f = c'.f ∧ c.T = c'.T ∧ c.keys = c'.keys := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, -⟩ := F
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, -⟩ := F'
  simp only [purposeText, List.append_assoc] at e
  obtain ⟨e₁, e⟩ := List.append_inj e (a₁.trans b₁.symm)
  obtain ⟨e₂, e⟩ := List.append_inj e (a₂.trans b₂.symm)
  obtain ⟨e₃, e⟩ := List.append_inj e (a₃.trans b₃.symm)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
  exact ⟨e₁, e₂, e₃, byte_eq a₄ b₄ e.1, byte_eq a₅ b₅ e.2.1, (Bridge.rows_append (u := []) (v := []) a₇ b₇
    (byte_eq (by omega) (by omega) e.2.2.1) (by simpa using e.2.2.2)).1⟩
/-- The texts behind the purpose and the name of a record fix what is written of it. -/
theorem sheet_eq {O' : Oracles} (F : Formed p c) (F' : Formed p c') (V : c.Valid O) (V' : c'.Valid O') (e : purposeText c = purposeText c')
    (e' : c.all.flatMap c.linkKey = c'.all.flatMap c'.linkKey) : sheet (p := p) κ K c = sheet κ K c' := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := purpose_inj F F' e
  have all {c : Committee} {O} (V : c.Valid O) : ∀ u ∈ c.all.map c.linkKey, u.length = kemBytes := by
    simp only [List.mem_map]; rintro _ ⟨i, hi, rfl⟩; exact link_length V hi
  have := (Bridge.rows_append (u := []) (v := []) (all V) (all V') (by simp [Committee.all, upTo, e₆])
    (by simpa only [List.flatMap_def, List.append_nil] using e')).1
  show Records.Typed.Sheet.mk _ _ _ _ _ _ _ = Records.Typed.Sheet.mk _ _ _ _ _ _ _
  congr 1
  exacts [congrArg _ e₂, congrArg _ e₃]
end Records
end Gyre.Party.Many
