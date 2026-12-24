import Caller.Sheet
import Caller.Front
import CallerProg.Parts
/-! Witnesses: two committees of three, a stored share, and frames within the rules on which the tests order each start and calls of begin, assist and step. -/
namespace Threshold.Caller.Witness
open Lang Moulin CCode Classical

def blank : Bytes := List.replicate ML 0
def nought : Bytes := List.replicate 64 0
def keyHashed : Bytes := sha3 (List.replicate PK 0)
/-- Committee 1 has the keys 1, 2, 3 and makes the key; committee 2 has the keys 4, 5, 6 and takes it over. -/
def first (d : Nat) : Nat := if d = 1 then 1 else 4
def naming (d : Nat) : Naming := ⟨str "o", str "u", str "f", [⟨2, 1, 3, 2⟩], d, if d = 1 then str "-" else hex keyHashed, [str "a", str "b", str "c"]⟩
def text (d : Nat) : Bytes := (naming d).text
def descr (d : Nat) : Bytes := le 8 d ++ [2, 193, 3, 2] ++ ([first d, first d + 1, first d + 2].map key).flatten
def W : Num → Com := fun _ => ⟨2, 1, 3, 2, []⟩
theorem own_naming (d : Nat) : (naming d).own = ⟨2, 1, 3, 2⟩ := by simp [Naming.own, naming, Nat.mod_one]
theorem hexed : (hex keyHashed).length = 128 ∧ ∀ v ∈ hex keyHashed, 48 ≤ v ∧ v ≤ 102 :=
  ⟨by rw [length_hex, keyHashed, length_sha3], fun v m => by have := hex_digit _ (sha3_bytes _) v m; unfold HexDigit at this; omega⟩
theorem plain_key {h : Bytes} (l : h.length = 128) (b : ∀ v ∈ h, 48 ≤ v ∧ v ≤ 102) : Plain (str "key " ++ h) := fun i hi => by
  have g : ∀ j < 128, 48 ≤ h.getD j 0 ∧ h.getD j 0 ≤ 102 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact b _ (List.getElem_mem _)
  rw [show str "key " = [107, 101, 121, 32] by decide] at hi ⊢
  match i with
  | 0 | 1 | 2 => simp
  | 3 => have := g 0 (by decide); simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]; omega
  | j + 4 =>
    have := g j (by simp at hi; omega)
    simp only [List.cons_append, List.nil_append, List.getD_cons_succ]; omega
variable {d : Nat}
theorem naming_ok (h : d ∈ [1, 2]) : (naming d).Ok ∧ (text d).length ≤ 32768 ∧ ∀ v ∈ text d, v < 256 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨⟨by unfold Plain; decide +kernel, by unfold Plain; decide +kernel, by decide, by decide, by simp [naming, Sizes.Fit, Sizes.least], .inl rfl, by decide, rfl⟩,
      by decide +kernel, by decide +kernel⟩
  · obtain ⟨l, b⟩ := hexed
    have k : (naming 2).key = hex keyHashed := rfl
    have f : (naming 2).fixed = (naming 1).fixed := rfl
    have r : (naming 2).rows = (naming 1).rows := rfl
    refine ⟨⟨?_, by rw [r]; unfold Plain; decide +kernel, by decide, by decide, by simp [naming, Sizes.Fit, Sizes.least],
      .inr ⟨_, length_sha3, sha3_bytes _, k⟩, by decide, rfl⟩, ?_, ?_⟩ <;> simp only [text, Naming.text, Naming.top, k, f, r, show (naming 2).number = 2 from rfl] <;>
      generalize hex keyHashed = h at l b
    · simp only [List.forall_mem_append, List.forall_mem_cons]
      exact ⟨by unfold Plain; decide +kernel, by unfold Plain; decide +kernel, ⟨plain_key l b, by rw [List.length_append, l]; decide⟩, nofun⟩
    · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.length_append, l]; decide +kernel
    · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.forall_mem_append]
      refine ⟨⟨by decide +kernel, by decide +kernel, ⟨⟨by decide, fun v m => ?_⟩, by decide⟩, nofun⟩, by decide +kernel⟩
      have := b v m; omega
theorem named_ok (h : d ∈ [1, 2]) : named d (text d) = some (naming d) := named_some.2 ⟨(naming_ok h).1, rfl, rfl⟩
theorem length_descr : (descr d).length = 12 + EK * 3 := by simp only [descr, List.length_append, length_le, length_keys', List.length_cons, List.length_nil]
theorem keys_descr : keys ((descr d).drop 12) 3 = [first d, first d + 1, first d + 2].map key := by
  rw [descr, List.drop_left' (by simp [length_le])]; exact keys_flat (l := [first d, first d + 1, first d + 2])
theorem firsts (d : Nat) : first d = 1 ∨ first d = 4 := by unfold first; split <;> simp
theorem descr_bytes : ∀ v ∈ descr d, v < 256 :=
  append_bytes (append_bytes (bytes_le _ _) (by decide)) (keys_bytes (by rcases firsts d with e | e <;> rw [e] <;> decide))
theorem described_of {d t r n k} (h : named d t = some n) (e : keys (r.drop 12) n.own.N = k)
    (c : r = le 8 d ++ n.own.head ++ k.flatten ∧ r.length = 12 + EK * n.own.N ∧ (∀ e ∈ k, KeyOk e) ∧ k.Nodup) : described d t r = some n := by
  subst e; simp only [described, h, Option.bind_eq_bind, Option.bind_some]; rw [guard_pos c]; rfl
theorem described_ok (h : d ∈ [1, 2]) : described d (text d) (descr d) = some (naming d) :=
  have o := own_naming d
  described_of (named_ok h) (by rw [o]; exact keys_descr) ⟨by rw [o, show Sizes.head ⟨2, 1, 3, 2⟩ = [2, 193, 3, 2] from rfl, descr], by rw [o]; exact length_descr,
    fun e m => by obtain ⟨v, a, rfl⟩ := List.mem_map.1 m; exact key_ok (by rcases firsts d with e | e <;> rw [e] at a <;> simp at a ⊢ <;> omega),
    keys_apart (by rcases firsts d with e | e <;> rw [e] <;> decide)⟩

/-- The public part of the stored share of party 0 in committee 1, under the name of zeros. -/
def held : Bytes := List.replicate (FP - 13) 0 ++ le 8 1 ++ [2, 193, 3, 2, 0]
def task : Call := ⟨.batch, 0, [], List.replicate (EK + 64 + PK) 0, []⟩
def world : World Store :=
  ⟨fun p => some (key (first p.1 + p.2)), fun _ => List.replicate SK 0, [((1, 0), held, List.replicate FS 0)], [⟨(1, 0), task, [], [], ([4], [])⟩], [], false⟩
theorem held_facts : held.length = FP ∧ (∀ v ∈ held, v < 256) ∧ held.take 64 = nought ∧ cut held (FP - 13) 8 = le 8 1 ∧ held.drop (FP - 5) = [2, 193, 3, 2, 0] ∧
    held.getD (FP - 1) 0 = 0 := by
  have a : held.drop (FP - 5) = [2, 193, 3, 2, 0] := List.drop_left' (by simp only [List.length_append, List.length_replicate, length_le]; decide)
  refine ⟨by simp only [held, List.length_append, List.length_replicate, length_le, List.length_cons, List.length_nil]; decide,
    append_bytes (append_bytes (zeros_bytes _) (bytes_le _ _)) (by decide), ?_, ?_, a, ?_⟩
  · rw [held, List.append_assoc, List.take_append_of_le_length (by rw [List.length_replicate]; decide), List.take_replicate, Nat.min_eq_left (by decide), nought]
  · rw [held, cut, List.append_assoc, List.drop_left' List.length_replicate, List.take_left' length_le]
  · rw [List.getD_eq_getElem?_getD, show FP - 1 = FP - 5 + 4 from rfl, ← List.getElem?_drop, a]; rfl
theorem input_eq (p : Id) (i : Bytes) : world.input W p .batch 0 i = if nought = i.take 64 ∧ (1, 0) = p then some (held, List.replicate FS 0) else none := by
  simp only [World.input, world, List.filter_cons, List.filter_nil, held_facts.2.2.1]
  by_cases a : nought = i.take 64 <;> by_cases b : (1, 0) = p <;> simp only [a, b, decide_true, decide_false, if_true, if_false, and_self, and_false, false_and,
    List.find?_cons, List.find?_nil, Option.map_some, Option.map_none, Bool.false_eq_true]
theorem descr_world (h : d ∈ [1, 2]) : world.comDescr W (Fin.ofNat _ d) = some (descr d) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl

def headOf (e o n m : Nat) : Bytes := e :: 0 :: le 8 o ++ List.replicate 8 0 ++ le 4 n ++ le 4 m
/-- The frame with entry e for party 0 of committee d, with the other number o; the other naming is that of committee 3 - d. -/
structure Case where
  (e d o live : Nat) (inp msg : Bytes)
def Case.line (c : Case) : Bytes :=
  Named.line ⟨c.e, c.d, c.o, c.inp, (text c.d, descr c.d), (text (3 - c.d), descr (3 - c.d)), if c.e = 1 then List.replicate 64 0 else keyHashed⟩ blank
def Case.plan (c : Case) : Plan :=
  ⟨c.d, c.live, sha3 (text c.d), sha3 c.line, headOf c.e c.o c.inp.length c.msg.length, text c.d, descr c.d, text (3 - c.d), descr (3 - c.d)⟩
structure Case.Ok (c : Case) : Prop where
  range : c.e < 256 ∧ c.d ∈ [1, 2] ∧ c.o < 256 ∧ c.live < 256 ∧ c.inp.length ≤ 2 ^ 20 ∧ c.msg.length ≤ 2 ^ 20
  bytes : (∀ v ∈ c.inp, v < 256) ∧ ∀ v ∈ c.msg, v < 256
  rules : (c.live = 1 → c.d = 1) ∧ (c.e ∈ [3, 4] → c.o = 3 - c.d ∧ c.inp.take 64 = nought)
def Case.frame (c : Case) : Frame := ⟨(Fin.ofNat _ c.d, 0), 0, oct c.plan.pub, oct (frameTag ⟨c.plan.pub, [], c.inp ++ c.msg, nought, []⟩), oct c.inp, oct c.msg, oct nought,
  [], 0, 0, true, none, none⟩
theorem other_mem (h : d ∈ [1, 2]) : 3 - d ∈ [1, 2] := by simp at h ⊢; omega
variable {c : Case}
theorem Case.Ok.plan (h : c.Ok) : c.plan.Ok := by
  obtain ⟨a, b, o, l, -⟩ := h.range
  have r : ∀ d, (descr d).length ≤ DESC := fun d => by rw [length_descr]; decide +kernel
  refine ⟨⟨by simp [Case.plan] at b ⊢; omega, l, length_sha3, length_sha3, by simp [Case.plan, headOf, length_le], (naming_ok b).2.1, r _, (naming_ok (other_mem b)).2.1, r _⟩, ?_⟩
  simp only [Case.plan, List.forall_mem_cons, headOf]
  exact ⟨sha3_bytes _, sha3_bytes _, append_bytes (append_bytes (append_bytes (List.forall_mem_cons.2 ⟨a, List.forall_mem_cons.2 ⟨by decide, bytes_le _ _⟩⟩) (by decide))
    (bytes_le _ _)) (bytes_le _ _), (naming_ok b).2.2, descr_bytes, (naming_ok (other_mem b)).2.2, descr_bytes, nofun⟩
/-- What the tests read on the sheet of a case. -/
structure Sees (c : Case) (x : Args) : Prop where
  size : x.pub.length = SHEET ∧ Small x.pub
  party : mark x = blank ∧ x.number = c.d ∧ x.at fNumber = le 8 c.d ∧ x.byte fMe = 0 ∧ x.at fText = sha3 (text c.d)
  slot : x.byte fLive = c.live ∧ x.byte fKind = 2 ∧ x.byte fState = 4 ∧ x.at fPk = List.replicate PK 0 ∧ (c.o = 0 → x.at fTag = cut (x.at fHead) 2 16)
  head : x.entry = c.e ∧ x.other = c.o ∧ x.n = c.inp.length ∧ x.m = c.msg.length ∧ (x.at fHead).getD 1 0 = 0
  clock : num (x.at fNow) = 2 * 10 ^ 9 ∧ num (x.at fCount) = 1 ∧ file x.pub oPeriod 72 = none
  yes : x.at fYes = sha3 c.line
  bound : file x.pub oBound 128 = some (sealed none (word (text c.d) (descr c.d))) ∧ file x.pub oBound2 128 = some (sealed none (word (text (3 - c.d)) (descr (3 - c.d))))
  files : x.text = some (text c.d) ∧ x.desc = some (descr c.d) ∧ x.text' = some (text (3 - c.d)) ∧ x.desc' = some (descr (3 - c.d))
theorem sees_of (h : c.Ok) {x : Args} (r : c.plan.Reads x.pub) : Sees c x := by
  obtain ⟨-, -, o, -, n, m⟩ := h.range
  have hd : x.at fHead = headOf c.e c.o c.inp.length c.msg.length := r.head
  have c1 : ∀ e o n m, cut (headOf e o n m) 2 16 = le 8 o ++ List.replicate 8 0 ∧ cut (headOf e o n m) 2 8 = le 8 o ∧ cut (headOf e o n m) 18 4 = le 4 n ∧
      cut (headOf e o n m) 22 4 = le 4 m := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨r.small, ⟨r.mark, (congrArg num r.number).trans (num_le h.plan.size.1), r.number, r.bytes.1, r.hashes.1⟩,
    ⟨r.bytes.2.1, r.bytes.2.2.1, r.bytes.2.2.2, r.slot.2, fun z => ?_⟩, ?_, ⟨r.clock.1, r.clock.2, r.period⟩, r.hashes.2, r.bound, r.files⟩
  · rw [hd, (c1 ..).1, z]; exact r.slot.1
  · simp only [Args.entry, Args.other, Args.n, Args.m, hd, c1]
    exact ⟨rfl, num_le (by omega), num_le (by omega), num_le (by omega), rfl⟩
def secretFile (d : Nat) : Bytes := sealed none (key (first d) ++ List.replicate SK 0 ++ 0 :: sha3 (text d) ++ blank)
def keyFile (c : Case) : Bytes := if nought = c.inp.take 64 ∧ c.d = 1 then sealed (some blank) (held ++ List.replicate FS 0) else []
/-- The strings of the three tests on the frame of a case. -/
structure Strings (c : Case) (f : Frame) : Prop where
  who : f.who = (Fin.ofNat _ c.d, 0) ∧ f.who.1.val = c.d ∧ f.slot = 0 ∧ f.yes = true ∧ f.secret = none ∧ f.share = none
  inp : f.inp.nat = c.inp
  framed : Sees c f.framed ∧ f.framed.inp = frameTag f.framed ∧ f.framed.msg = c.inp ++ c.msg ∧ f.framed.priv = nought ∧ f.framed.coins = []
  asked : Sees c f.asked ∧ f.asked.msg = c.inp ++ c.msg
  started : let x := f.started W world; Sees c x ∧ x.inp = c.inp ∧ x.msg = c.msg ∧ x.priv = secretFile c.d ∧ x.coins = keyFile c
theorem strings_of (h : c.Ok) {f : Frame} (r : c.plan.Reads f.sheet.nat) (t : f.tag.nat = frameTag ⟨f.sheet.nat, [], c.inp ++ c.msg, nought, []⟩)
    (i : f.inp.nat = c.inp) (m : f.msg.nat = c.msg) (z : f.key.nat = nought)
    (w : f.who = (Fin.ofNat _ c.d, 0) ∧ f.slot = 0 ∧ f.yes = true ∧ f.secret = none ∧ f.share = none) : Strings c f := by
  have v : (Fin.ofNat (2 ^ 64) c.d).val = c.d := Nat.mod_eq_of_lt (by have := h.range.2.1; simp at this; omega)
  have k := sees_of h (x := f.asked) r
  refine ⟨⟨w.1, by rw [w.1]; exact v, w.2⟩, i, ⟨sees_of h r, ?_, ?_, z, rfl⟩, ⟨k, ?_⟩, sees_of h r, i, m, ?_, ?_⟩
  · simp only [Frame.framed, t, i, m, z, frameTag, mark, Args.at]
  · simp only [Frame.framed, i, m]
  · simp only [Frame.asked, i, m]
  · simp only [Frame.started, w, k.party.1, k.party.2.2.2.2, Option.elim_none, world, Option.elim_some, v, Nat.add_zero, secretFile]
  · have : ((1, 0) : Id) = (Fin.ofNat _ c.d, 0) ↔ c.d = 1 := ⟨fun e => by rw [← v, ← (Prod.mk.inj e).1]; rfl, fun e => by rw [e]; rfl⟩
    simp only [Frame.started, w, k.party.1, i, input_eq, Option.elim_none, this, keyFile, elim_file]
theorem strings (h : c.Ok) : Strings c c.frame := by
  have r := Plan.reads h.plan
  have a : c.frame.sheet.nat = c.plan.pub := by simp only [Case.frame]; exact oct_nat r.small.2.2
  refine strings_of h (a ▸ r) ?_ ?_ ?_ ?_ ?_ <;> (try rw [a]) <;> simp only [Case.frame, and_self]
  · exact oct_nat (by exact hmac_bytes _ _)
  · exact oct_nat h.bytes.1
  · exact oct_nat h.bytes.2
  · exact oct_nat (zeros_bytes _)
end Threshold.Caller.Witness
