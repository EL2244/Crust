import Caller.Sheet
import Caller.Front
import CallerProg.Parts
/-! Witnesses: two committees of five, a stored share, and frames within the rules on which the tests order each start and calls of begin and step. -/
namespace Threshold.Caller.Witness
open Lang Moulin CCode Classical

def blank : Bytes := List.replicate ML 0
def nought : Bytes := List.replicate 64 0
def keyHashed : Bytes := sha3 (List.replicate PK 0)
/-- Committee 1 has the keys 1 to 5 and makes the key; committee 2 has the keys 6 to 10 and takes it over. -/
def first (d : Nat) : Nat := if d = 1 then 1 else 6
def five (d : Nat) : List Nat := [first d, first d + 1, first d + 2, first d + 3, first d + 4]
def naming (d : Nat) : Naming := ⟨str "o", str "u", str "f", d, []⟩
def text (d : Nat) : Bytes := (naming d).text
def descr (d : Nat) : Bytes := le 8 d ++ [3, 1, 5] ++ ((five d).map key).flatten
def W : Num → Com := fun _ => ⟨3, 1, 5, []⟩
variable {d : Nat}
theorem naming_ok (h : d ∈ [1, 2]) : (naming d).Ok ∧ (text d).length ≤ 32768 ∧ ∀ v ∈ text d, v < 256 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem named_ok (h : d ∈ [1, 2]) : named d (text d) = some (naming d) := named_some.2 ⟨(naming_ok h).1, rfl, rfl⟩
theorem length_descr : (descr d).length = 11 + EK * 5 := by simp only [descr, five, List.length_append, length_le, length_keys', List.length_cons, List.length_nil]
theorem keys_descr : keys ((descr d).drop 11) 5 = (five d).map key := by
  rw [descr, List.drop_left' (by simp [length_le])]; exact keys_flat (l := five d)
theorem sizes_descr : Sizes.read ((descr d).drop 8) = ⟨3, 1, 5⟩ := by rw [descr, List.append_assoc, List.drop_left' length_le]; rfl
theorem count_descr : (descr d).getD 10 0 = 5 := by
  have := congrArg Sizes.N (sizes_descr (d := d))
  simpa only [Sizes.read, List.getD_eq_getElem?_getD, List.getElem?_drop] using this
theorem firsts (d : Nat) : first d = 1 ∨ first d = 6 := by unfold first; split <;> simp
theorem descr_bytes : ∀ v ∈ descr d, v < 256 :=
  append_bytes (append_bytes (bytes_le _ _) (by decide)) (keys_bytes (by unfold five; rcases firsts d with e | e <;> rw [e] <;> decide))
theorem described_ok : Described d (descr d) := by
  simp only [Described, sizes_descr, keys_descr]
  exact ⟨by simp [Sizes.Fit], by rw [descr, Sizes.head], length_descr,
    fun e m => by obtain ⟨v, a, rfl⟩ := List.mem_map.1 m; exact key_ok (by unfold five at a; rcases firsts d with e | e <;> rw [e] at a <;> simp at a ⊢ <;> omega),
    keys_apart (by unfold five; rcases firsts d with e | e <;> rw [e] <;> decide)⟩

/-- The public part of the stored share of party 0 in committee 1, under the name of zeros. -/
def held : Bytes := List.replicate (FP - 12) 0 ++ le 8 1 ++ [3, 1, 5, 0]
def task : Call := ⟨.batch, 0, [], List.replicate (EK + 64 + PK) 0, []⟩
def world : World Store :=
  ⟨fun p => some (key (first p.1 + p.2)), fun _ => List.replicate SK 0, [((1, 0), held, List.replicate FS 0)], [⟨(1, 0), task, [], [], ([4], [])⟩], [], false⟩
theorem held_facts : held.length = FP ∧ (∀ v ∈ held, v < 256) ∧ held.take 64 = nought ∧ cut held (FP - 12) 8 = le 8 1 ∧ held.drop (FP - 4) = [3, 1, 5, 0] ∧
    held.getD (FP - 1) 0 = 0 := by
  have a : held.drop (FP - 4) = [3, 1, 5, 0] := List.drop_left' (by simp only [List.length_append, List.length_replicate, length_le]; decide)
  refine ⟨by simp only [held, List.length_append, List.length_replicate, length_le, List.length_cons, List.length_nil]; decide,
    append_bytes (append_bytes (zeros_bytes _) (bytes_le _ _)) (by decide), ?_, ?_, a, ?_⟩
  · rw [held, List.append_assoc, List.take_append_of_le_length (by rw [List.length_replicate]; decide), List.take_replicate, Nat.min_eq_left (by decide), nought]
  · rw [held, cut, List.append_assoc, List.drop_left' List.length_replicate, List.take_left' length_le]
  · rw [List.getD_eq_getElem?_getD, show FP - 1 = FP - 4 + 3 from rfl, ← List.getElem?_drop, a]; rfl
theorem input_eq (p : Id) (i : Bytes) : world.input W p .batch 0 i = if nought = i.take 64 ∧ (1, 0) = p then some (held, List.replicate FS 0) else none := by
  simp only [World.input, world, List.filter_cons, List.filter_nil, held_facts.2.2.1]
  by_cases a : nought = i.take 64 <;> by_cases b : (1, 0) = p <;> simp only [a, b, decide_true, decide_false, if_true, if_false, and_self, and_false, false_and,
    List.find?_cons, List.find?_nil, Option.map_some, Option.map_none, Bool.false_eq_true]
theorem descr_world (h : d ∈ [1, 2]) : world.comDescr W (Fin.ofNat _ d) = some (descr d) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl

def headOf (e d o : Nat) : Bytes := e :: 0 :: le 8 d ++ le 8 o ++ List.replicate 8 0
/-- The frame with entry e for party 0 of committee d, with the other number o; the other naming is that of committee 3 - d. -/
structure Case where
  (e d o live : Nat) (inp msg : Bytes)
def Case.line (c : Case) : Bytes :=
  Named.line ⟨c.e, c.d, c.o, c.inp, (text c.d, descr c.d), (text (3 - c.d), descr (3 - c.d)), if c.e = 1 then List.replicate 64 0 else keyHashed⟩ blank
def Case.plan (c : Case) : Plan :=
  ⟨c.d, c.live, sha3 (text c.d), sha3 c.line, headOf c.e c.d c.o, text c.d, descr c.d, text (3 - c.d), descr (3 - c.d)⟩
structure Case.Ok (c : Case) : Prop where
  range : c.e < 256 ∧ c.d ∈ [1, 2] ∧ c.o < 256 ∧ c.live < 256 ∧ c.inp.length ≤ 2 ^ 20 ∧ c.msg.length ≤ 2 ^ 20
  bytes : (∀ v ∈ c.inp, v < 256) ∧ ∀ v ∈ c.msg, v < 256
  rules : (c.live = 1 → c.d = 1) ∧ (c.e ∈ [3, 4] → c.o = 3 - c.d ∧ c.inp.take 64 = nought)
def Case.frame (c : Case) : Frame :=
  ⟨(Fin.ofNat _ c.d, 0), 0, oct c.plan.pub, oct (sha3 (text c.d)), oct c.inp, oct c.msg, [], [], 0, 0, true, none, none⟩
theorem other_mem (h : d ∈ [1, 2]) : 3 - d ∈ [1, 2] := by simp at h ⊢; omega
variable {c : Case}
theorem Case.Ok.plan (h : c.Ok) : c.plan.Ok := by
  obtain ⟨a, b, o, l, -⟩ := h.range
  have r : ∀ d, (descr d).length ≤ DESC := fun d => by rw [length_descr]; decide +kernel
  refine ⟨⟨by simp [Case.plan] at b ⊢; omega, l, length_sha3, length_sha3, by simp [Case.plan, headOf, length_le], (naming_ok b).2.1, r _, (naming_ok (other_mem b)).2.1, r _⟩, ?_⟩
  simp only [Case.plan, List.forall_mem_cons, headOf]
  exact ⟨sha3_bytes _, sha3_bytes _, append_bytes (append_bytes (List.forall_mem_cons.2 ⟨a, List.forall_mem_cons.2 ⟨by decide, bytes_le _ _⟩⟩) (bytes_le _ _))
    (by decide), (naming_ok b).2.2, descr_bytes, (naming_ok (other_mem b)).2.2, descr_bytes, nofun⟩
/-- What the tests read on the sheet of a case. -/
structure Sees (c : Case) (x : Args) : Prop where
  size : x.pub.length = SHEET ∧ Small x.pub
  party : mark x = blank
  slot : x.byte fLive = c.live ∧ x.byte fKind = 2 ∧ x.byte fState = 4 ∧ x.at fPk = List.replicate PK 0
  head : x.entry = c.e ∧ x.own = c.d ∧ x.other = c.o ∧ cut (x.at fHead) 2 8 = le 8 c.d
  period : file x.pub oPeriod 72 = none
  yes : x.at fYes = sha3 c.line
  bound : file x.pub oBound 128 = some (sealed none (word (text c.d) (descr c.d))) ∧ file x.pub oBound2 128 = some (sealed none (word (text (3 - c.d)) (descr (3 - c.d))))
  files : x.text = some (text c.d) ∧ x.desc = some (descr c.d) ∧ x.text' = some (text (3 - c.d)) ∧ x.desc' = some (descr (3 - c.d))
theorem sees_of (h : c.Ok) {x : Args} (r : c.plan.Reads x.pub) : Sees c x := by
  obtain ⟨-, -, o, -⟩ := h.range
  have hd : x.at fHead = headOf c.e c.d c.o := r.head
  have c1 : ∀ e d o, cut (headOf e d o) 2 8 = le 8 d ∧ cut (headOf e d o) 10 8 = le 8 o := fun _ _ _ => ⟨rfl, rfl⟩
  refine ⟨r.small, r.mark, ⟨r.bytes.2.1, r.bytes.2.2.1, r.bytes.2.2.2, r.slot.2⟩, ?_, r.period, r.hashes.2, r.bound, r.files⟩
  simp only [Args.entry, Args.other, Args.own, hd, c1]
  exact ⟨rfl, num_le h.plan.size.1, num_le (by omega), trivial⟩
def secretFile (d : Nat) : Bytes := sealed none (key (first d) ++ List.replicate SK 0 ++ 0 :: sha3 (text d) ++ blank)
def keyFile (c : Case) : Bytes := if nought = c.inp.take 64 ∧ c.d = 1 then sealed none (held ++ List.replicate FS 0) else []
/-- The strings of the three tests on the frame of a case. -/
structure Strings (c : Case) (f : Frame) : Prop where
  who : f.who = (Fin.ofNat _ c.d, 0) ∧ f.who.1.val = c.d ∧ f.slot = 0 ∧ f.yes = true ∧ f.secret = none ∧ f.share = none ∧ f.key = [] ∧ f.tag.length = 64
  framed : Sees c f.framed
  asked : Sees c f.asked ∧ f.asked.msg = c.msg
  started : let x := f.started W world; Sees c x ∧ x.inp = c.inp ∧ x.msg = [] ∧ x.priv = secretFile c.d ∧ x.coins = keyFile c
theorem strings_of (h : c.Ok) {f : Frame} (r : c.plan.Reads f.sheet.nat) (t : f.tag.nat = sha3 (text c.d)) (i : f.inp.nat = c.inp) (m : f.msg.nat = c.msg)
    (w : f.who = (Fin.ofNat _ c.d, 0) ∧ f.slot = 0 ∧ f.yes = true ∧ f.secret = none ∧ f.share = none ∧ f.key = []) : Strings c f := by
  have v : (Fin.ofNat (2 ^ 64) c.d).val = c.d := Nat.mod_eq_of_lt (by have := h.range.2.1; simp at this; omega)
  have k := sees_of h (x := f.asked) r
  have l : f.tag.length = 64 := by rw [← length_sha3 (l := text c.d), ← t]; exact (List.length_map ..).symm
  refine ⟨⟨w.1, by rw [w.1]; exact v, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2, l⟩, sees_of h r, ⟨k, m⟩, sees_of h r, i, rfl, ?_, ?_⟩
  · simp only [Frame.started, w, k.party, t, Option.elim_none, world, Option.elim_some, v, Nat.add_zero, secretFile]
  · have : ((1, 0) : Id) = (Fin.ofNat _ c.d, 0) ↔ c.d = 1 := ⟨fun e => by rw [← v, ← (Prod.mk.inj e).1]; rfl, fun e => by rw [e]; rfl⟩
    simp only [Frame.started, w, i, input_eq, Option.elim_none, this, keyFile, elim_file]
theorem strings (h : c.Ok) : Strings c c.frame := by
  have r := Plan.reads h.plan
  have a : c.frame.sheet.nat = c.plan.pub := by simp only [Case.frame]; exact oct_nat r.small.2.2
  refine strings_of h (a ▸ r) ?_ ?_ ?_ ?_ <;> simp only [Case.frame, and_self]
  · exact oct_nat (sha3_bytes _)
  · exact oct_nat h.bytes.1
  · exact oct_nat h.bytes.2
end Threshold.Caller.Witness
