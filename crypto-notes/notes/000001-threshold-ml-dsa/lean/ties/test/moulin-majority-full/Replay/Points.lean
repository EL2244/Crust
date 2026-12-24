import Common.Basic
import Common.MLDSA
import Refine.MoulinMajorityFull.Proof.AbsTables
import Refine.MoulinMajorityFull.Proof.AuditMath
import Refine.MoulinMajorityFull.Proof.ClaimBad
import Refine.MoulinMajorityFull.Proof.ClaimFollow
import Refine.MoulinMajorityFull.Proof.ClaimGame
import Refine.MoulinMajorityFull.Proof.Keccak.Spec
import Refine.MoulinMajorityFull.Proof.SpongeSpec
import Refine.MoulinMajorityFull.Proof.StreamKept
import Refine.MoulinMajorityFull.Proof.StreamXof
import Replay.Streams
import Moulin.Engine.Base
import Moulin.Model.IdealSigner
import Moulin.Statement.Field
import MoulinMajority.Model.Bytes.Encoding
import MoulinMajority.Model.Bytes.Wire
import MoulinMajority.Model.Task
/-! The check that no point which a run asked is a stop: deciders with their theorems, and a program over the file of points. -/
open MoulinMajority Refine.MoulinMajorityFull Replay.Sha3 Moulin
open Common Rust
open Refine.MoulinMajorityFull.Keccak.Spec (encodeString bytepad)
namespace Replay

/-! ## Words of a stream that lies in an array -/
def Holds (b : ByteArray) (t : Xof) : Prop := ∀ i < b.size, fin8 (b.get! i) = t i
theorem holds_bytes (c : Cur) (h : c.n ≠ 0) (k : ℕ) : Holds (c.bytes k) c.out ∧ (c.bytes k).size = k := by
  have e : view (c.bytes k) = Xof.first c.out k := by rw [← toBytes_eq, Cur.bytes_eq c h]
  have l : (c.bytes k).size = k := by rw [← view_length, e, first_length]
  refine ⟨fun i hi => ?_, l⟩
  rw [l] at hi
  rw [get_view, e, Xof.first, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
def wordAt (b : @& ByteArray) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => (b.get! i).toNat + 256 * wordAt b (i + 1) w
variable {b : ByteArray} {t : Xof} {g : MoulinMajority.Stream}
theorem wordAt_eq (h : Holds b t) : ∀ w i, i + w ≤ b.size → wordAt b i w = lead (t.past i) w
  | 0, _, _ => rfl
  | w + 1, i, hi => by
    rw [wordAt, lead_succ, wordAt_eq h w (i + 1) (by omega), past_past, show t.past i 0 = t i from rfl, ← h i (by omega)]; rfl

/-! ## No draw spends the stream -/
/-- Reads word n on, with k words kept so far, until 2^21 are kept. It fails if n passes 2 k + 1,024. -/
def scan (b : @& ByteArray) (m top w : ℕ) : (fuel n k : ℕ) → Bool
  | 0, _, k => 2097152 ≤ k
  | f + 1, n, k =>
    if 2097152 ≤ k then true else
    let k := if wordAt b (w * n) w % top < m then k + 1 else k
    if n + 1 ≤ 2 * k + 1024 then scan b m top w f (n + 1) k else false
theorem scan_spec (h : Holds b t) (m bits w : ℕ) : ∀ fuel n k, w * (n + fuel) ≤ b.size → k = (t.kept m bits w n).length →
    (∀ n' ≤ n, n' ≤ 2 * (t.kept m bits w n').length + 1024) → scan b m (2 ^ bits) w fuel n k = true →
    ∀ c < 2 ^ 21, c ≤ (t.kept m bits w (2 * c + 1024)).length := by
  have done (n k : ℕ) (hk : k = (t.kept m bits w n).length) (inv : ∀ n' ≤ n, n' ≤ 2 * (t.kept m bits w n').length + 1024)
      (big : 2097152 ≤ k) : ∀ c < 2 ^ 21, c ≤ (t.kept m bits w (2 * c + 1024)).length := fun c hc => by
    rcases Nat.le_total (2 * c + 1024) n with l | l
    · have := inv _ l; omega
    · have := (kept_prefix (t := t) (m := m) (bits := bits) (w := w) l).length_le; omega
  intro fuel
  induction fuel with
  | zero => exact fun n k _ hk inv s => done n k hk inv (by simpa [scan] using s)
  | succ f ih =>
    intro n k hs hk inv s
    rw [scan] at s
    split at s
    · next big => exact done n k hk inv big
    · have fit : w * n + w ≤ b.size := by
        have : w * (n + 1) ≤ w * (n + (f + 1)) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add_one] at this; omega
      have e : (if wordAt b (w * n) w % 2 ^ bits < m then k + 1 else k) = (t.kept m bits w (n + 1)).length := by
        rw [kept_succ, wordAt_eq h w _ fit, List.length_append, ← hk]
        show _ = k + (if lead (t.past (w * n)) w % 2 ^ bits < m then _ else _ : List (ℕ × ℕ)).length
        split <;> rfl
      dsimp only at s
      rw [e] at s
      split at s
      · next ok =>
        refine ih (n + 1) _ (by rw [Nat.add_assoc, Nat.add_comm 1 f]; exact hs) rfl (fun n' hn => ?_) s
        rcases Nat.lt_or_ge n' (n + 1) with l | l
        · exact inv _ (by omega)
        · obtain rfl : n' = n + 1 := by omega
          exact ok
      · cases s
theorem filter_lt {α : Type} (f : ℕ → α × ℕ) (hf : ∀ i, (f i).2 = i) (p : α × ℕ → Bool) (k d : ℕ) :
    (((List.range (k + d)).map f).filter p).filter (fun x => decide (x.2 < k)) = ((List.range k).map f).filter p := by
  rw [List.range_add, List.map_append, List.filter_append, List.filter_append]
  have h1 : (((List.range k).map f).filter p).filter (fun x => decide (x.2 < k)) = ((List.range k).map f).filter p := by
    apply List.filter_eq_self.2
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
    simp [hf, List.mem_range.1 hi]
  have h2 : ((((List.range d).map (k + ·)).map f).filter p).filter (fun x => decide (x.2 < k)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    simp [hf]
  rw [h1, h2, List.append_nil]
theorem kept_lt (s : MoulinMajority.Stream) (m k : ℕ) (hk : k ≤ 2 ^ 22 + 1024) : (s.kept m 0).filter (fun x => x.2 < k) = s.keptIn' m 0 k := by
  rw [Stream.kept_eq_in']
  unfold Stream.keptIn'
  dsimp only
  obtain ⟨d, hd⟩ : ∃ d, k + d = 2 ^ 22 + 1024 := ⟨2 ^ 22 + 1024 - k, by omega⟩
  rw [← hd]
  exact filter_lt _ (fun _ => rfl) _ k d
def unspent (b : ByteArray) (m bits w : ℕ) : Bool := scan b m (2 ^ bits) w (b.size / w) 0 0
theorem unspent_spec (h : Holds b t) (r : t.Reads g 0) {m bits w : ℕ} (hb : bits = m.log2 + 1) (hw : w = (bits + 7) / 8) (w6 : w ≤ 6)
    (s : unspent b m bits w = true) : ¬ Spends g m := by
  rintro ⟨c, hc, lt⟩
  have a := scan_spec h m bits w (b.size / w) 0 0 (by rw [Nat.zero_add]; exact Nat.mul_div_le ..) rfl (fun n hn => by omega) s c hc
  have : w * (2 * c + 1024) ≤ 6 * (2 * c + 1024) := Nat.mul_le_mul_right _ w6
  rw [r.kept hb hw (by omega)] at a
  rw [kept_lt g m _ (by omega)] at lt
  omega

/-! ## The audit's draws find their words -/
/-- The least i from the given one on, among fuel, at which the byte at start + i is kept. -/
def firstKept (b : @& ByteArray) (m top start : ℕ) : (fuel i : ℕ) → Option ℕ
  | 0, _ => none
  | f + 1, i => if wordAt b (start + i) 1 % top < m then some i else firstKept b m top start f (i + 1)
theorem firstKept_spec (m top start : ℕ) : ∀ fuel i j, firstKept b m top start fuel i = some j →
    i ≤ j ∧ j < i + fuel ∧ wordAt b (start + j) 1 % top < m ∧ ∀ l, i ≤ l → l < j → ¬ wordAt b (start + l) 1 % top < m
  | 0, _, _, e => by cases e
  | f + 1, i, j, e => by
    rw [firstKept] at e
    split at e
    · next ok => cases e; exact ⟨le_rfl, by omega, ok, fun l a c => by omega⟩
    · next no =>
      obtain ⟨a, c, d, x⟩ := firstKept_spec m top start f (i + 1) j e
      refine ⟨by omega, by omega, d, fun l p r => ?_⟩
      rcases Nat.eq_or_lt_of_le p with rfl | p
      · exact no
      · exact x l p r
def served (b : ByteArray) : (k m start : ℕ) → Bool
  | 0, _, _ => true
  | k + 1, m, start =>
    if (m.log2 + 8) / 8 = 1 ∧ start + 1026 ≤ b.size then
      match firstKept b m (2 ^ (m.log2 + 1)) start 1026 0 with
      | some i => served b k (m - 1) (start + i + 1)
      | none => false
    else false
theorem served_spec (h : Holds b t) (r : t.Reads g 0) (hb : b.size ≤ 2 ^ 25) : ∀ k m start, served b k m start = true → Audit.Served g k m start
  | 0, _, _, _ => trivial
  | k + 1, m, start, s => by
    rw [served] at s
    split at s
    · next c =>
      split at s
      · next i e =>
        obtain ⟨-, lt, ok, least⟩ := firstKept_spec _ _ _ _ _ _ e
        have r' : (t.past start).Reads g start := by simpa using r.past start
        have w (l : ℕ) (hl : l < 1026) : (t.past start).word (m.log2 + 1) 1 l = wordAt b (start + l) 1 % 2 ^ (m.log2 + 1) := by
          rw [Xof.word, past_past, Nat.one_mul, wordAt_eq h 1 _ (by omega)]
        have hw : 1 = (m.log2 + 1 + 7) / 8 := c.1.symm
        have ok' : (t.past start).word (m.log2 + 1) 1 i < m := by rw [w i (by omega)]; exact ok
        have u : g.Unspent' m start 1 := by
          show 1 ≤ (g.keptIn' m start 1026).length
          rw [← r'.kept rfl hw (by omega)]
          refine le_trans ?_ (kept_prefix (show i + 1 ≤ 1026 by omega)).length_le
          rw [kept_succ, if_pos ok', List.length_append]
          exact Nat.le_add_left ..
        obtain ⟨x, -, hd⟩ := r'.head rfl hw (by omega) u
        have f : Nat.find x = i := (Nat.find_eq_iff x).2 ⟨ok', fun l hl => by rw [w l (by omega)]; exact least l (Nat.zero_le _) hl⟩
        refine ⟨u, ?_⟩
        rw [hd, f]
        exact served_spec h r hb k _ _ s
      · cases s
    · cases s
def audits (b : ByteArray) : Bool := (List.range 32).all fun T => (List.range 33).all fun K => served b K (T + 1 + K) 0
theorem audits_spec (h : Holds b t) (r : t.Reads g 0) (hb : b.size ≤ 2 ^ 25) (s : audits b = true) : ¬ AuditSpent g := by
  rintro ⟨T, K, a, c, d, no⟩
  simp only [audits, List.all_eq_true, List.mem_range] at s
  have := served_spec h r hb _ _ _ (s (T - 1) (by omega) K (by omega))
  rw [show T - 1 + 1 = T by omega] at this
  exact no this

/-! ## Keys of draws, and SampleInBall -/
def filled (b : ByteArray) : Bool :=
  64 ≤ b.size && (List.range 32).any (fun i => fin8 (b.get! i) != 0) && (List.range 32).any fun i => fin8 (b.get! (32 + i)) != 0
theorem filled_spec (h : Holds b t) (r : t.Reads g 0) (s : filled b = true) : ¬ Blank g := by
  simp only [filled, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, bne_iff_ne] at s
  obtain ⟨⟨l, i, hi, x⟩, j, hj, y⟩ := s
  have e (k : ℕ) (hk : k < 64) : fin8 (b.get! k) = Engine.nth g k := by
    rw [h k (by omega), r k (by omega), Nat.zero_add]
  rintro (z | z)
  · exact x (by rw [e i (by omega), z i hi])
  · exact y (by rw [e _ (by omega), z j hj])
def balls (l : Bytes) : Bool := (l.drop 8).foldl (fun i j => if i < 256 ∧ j.val ≤ i then i + 1 else i) 207 = 256

/-! ## Points -/
structure Asked where (kind : ℕ) (key tag y : Bytes)
def Asked.point (p : Asked) : Point :=
  if p.kind = 1 then .inr (.hash p.y) else if p.kind = 2 then .inr (.g p.tag p.y)
  else if p.kind = 3 then .inr (.prf p.key p.tag p.y) else .inl (.h p.y)
def cshakeCur (N S y : Bytes) : Cur :=
  if N = [] ∧ S = [] then ⟨17, absorbed 17 0x1F (ofBytes y), 0⟩
  else ⟨17, absorbed 17 0x04 (pushAll y (ofBytes (Keccak.Spec.bytepad (Keccak.Spec.encodeString N ++ Keccak.Spec.encodeString S) 136))), 0⟩
theorem cshakeCur_out (N S y : Bytes) : (cshakeCur N S y).out = Keccak.cshake256 N S y ∧ (cshakeCur N S y).n ≠ 0 := by
  rw [← cshakeRun_is]
  unfold cshakeCur cshakeRun
  split <;> exact ⟨rfl, Nat.succ_ne_zero _⟩
/-- The bytes that the scans read. Words of six bytes are kept with a chance near 0.937, so 2^21 lie among them. -/
def room : ℕ := 13800000
def both (b : ByteArray) : Bool := unspent b P 44 6 && unspent b Common.q 23 3
def fineG (tag : Bytes) (b : ByteArray) : Bool :=
  both b && (tag != label "source" || filled b) && (tag != label "audit" || audits b)
def fine (p : Asked) : Bool :=
  if p.kind = 1 then true
  else if p.kind = 2 then p.tag == label "tie" || fineG p.tag ((cshakeCur [] p.tag p.y).bytes room)
  else if p.kind = 3 then both ((cshakeCur (text "KMAC") p.tag (Keccak.Spec.bytepad (Keccak.Spec.encodeString p.key) 136 ++ p.y ++ [0, 1])).bytes room)
  else p.y.length != 48 || balls (first (shake256Run p.y) 256)
theorem reads_cut (t : Xof) : t.Reads (fun i : Fin (2 ^ 25) => t i) 0 := fun i hi => by
  rw [Nat.zero_add] at hi ⊢; rw [Engine.nth, dif_pos hi]
theorem both_spec (h : Holds b t) (r : t.Reads g 0) (s : both b = true) : ¬ Spends g P ∧ ¬ Spends g Common.q := by
  rw [both, Bool.and_eq_true] at s
  exact ⟨unspent_spec h r (by decide +kernel) rfl (by decide) s.1, unspent_spec h r (by decide +kernel) rfl (by decide) s.2⟩
theorem fine_spec (p : Asked) (s : fine p = true) : ¬ Bad tables p.point := by
  unfold fine at s
  unfold Asked.point
  split
  · exact id
  · next h1 =>
    rw [if_neg h1] at s
    split
    · next h2 =>
      rw [if_pos h2, Bool.or_eq_true, beq_iff_eq] at s
      rintro ⟨off, bad⟩
      have s := s.resolve_left off
      obtain ⟨o, n⟩ := cshakeCur_out [] p.tag p.y
      obtain ⟨h, l⟩ := holds_bytes _ n room
      rw [o] at h
      have r : (Keccak.cshake256 [] p.tag p.y).Reads (tables.fn (.g p.tag p.y)) 0 := reads_cut _
      simp only [fineG, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at s
      obtain ⟨⟨a, c⟩, d⟩ := s
      obtain ⟨x, y⟩ := both_spec h r a
      rcases bad with z | z | ⟨e, z⟩ | ⟨e, z⟩
      · exact x z
      · exact y z
      · exact filled_spec h r (c.resolve_left fun k => k e) z
      · exact audits_spec h r (by rw [l]; decide) (d.resolve_left fun k => k e) z
    · next h2 =>
      rw [if_neg h2] at s
      split
      · next h3 =>
        rw [if_pos h3] at s
        obtain ⟨o, n⟩ := cshakeCur_out (text "KMAC") p.tag (Keccak.Spec.bytepad (Keccak.Spec.encodeString p.key) 136 ++ p.y ++ [0, 1])
        obtain ⟨h, -⟩ := holds_bytes _ n room
        rw [o] at h
        have r : (Keccak.kmacxof256 p.key p.y p.tag).Reads (tables.fn (.prf p.key p.tag p.y)) 0 := reads_cut _
        rw [Keccak.kmacxof256_form] at r
        obtain ⟨x, y⟩ := both_spec h r s
        rintro (z | z)
        · exact x z
        · exact y z
      · next h3 =>
        rw [if_neg h3, Bool.or_eq_true, bne_iff_ne] at s
        rintro ⟨len, short⟩
        have s := s.resolve_left fun k => k len
        have e : List.ofFn (tables.ora (.h p.y)) = first (shake256Run p.y) 256 := by
          rw [← first_eq, shake256Run_is]
          refine List.ext_getElem (by rw [List.length_ofFn, first_length]) fun i h1 h2 => ?_
          simp only [List.getElem_ofFn, Xof.first, List.getElem_map, List.getElem_range]; rfl
        exact short (by rw [e]; exact of_decide_eq_true s)

/-! ## No two points of Hash share a value -/
def keyOf (d : Dig) : ℕ := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 64)).foldr (fun i a => (d i).val + 256 * a) 0
def apart (ys : List Bytes) : Bool := decide (ys.map fun y => keyOf (hashRun y)).Nodup
theorem apart_spec (ys : List Bytes) (s : apart ys = true) (hist asked : List Point)
    (sub : ∀ y, (.inr (.hash y) : Point) ∈ hist ++ asked → y ∈ ys) : ¬ Collides tables hist asked := by
  rintro ⟨z, hz, z', hz', ne, some', e⟩
  have inj := List.inj_on_of_nodup_map (of_decide_eq_true s)
  have run (y : Bytes) : hashRun y = tables.fn (.hash y) := hashRun_eq y
  rcases z with _ | y | _ | _ <;> try cases some'
  rcases z' with _ | y' | _ | _ <;> try cases e
  refine ne (congrArg (fun y => (.inr (.hash y) : Point)) (inj (sub y (List.mem_append_right _ hz)) (sub y' hz') ?_))
  rw [run, run, Option.some.inj e]
/-- A message whose fresh values are not zero, and whose asked points, with those before, lie among points that pass, meets no stop. -/
theorem no_stop {G : Setup} (log : List Asked) (ok : log.all fine = true) (two : apart ((log.filter (·.kind = 1)).map (·.y)) = true)
    (x : Refine.MoulinMajorityFull.Move G) (u : Fin 3 → Sixty) (hu : ∀ i, u i ≠ 0) (hist asked : List Point)
    (sub : ∀ z ∈ hist ++ asked, ∃ p ∈ log, p.point = z) : ¬ Stop tables x u hist asked := by
  rintro ⟨-, ⟨i, z⟩ | ⟨z, hz, bad⟩ | c⟩
  · exact hu i z
  · obtain ⟨p, hp, rfl⟩ := sub z (List.mem_append_right _ hz)
    exact fine_spec p (List.all_eq_true.1 ok p hp) bad
  · refine apart_spec _ two hist asked (fun y hy => ?_) c
    obtain ⟨p, hp, e⟩ := sub _ hy
    unfold Asked.point at e
    split at e
    · next k => cases e; exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simpa using k⟩, rfl⟩
    · split at e
      · cases e
      · split at e <;> cases e

/-! ## The program. A file ends with the byte 9 and the count of its points, which a run writes as it ends. -/
partial def readPoints (b : ByteArray) (i : ℕ) (acc : Array Asked) : Option (Array Asked) :=
  if i + 5 = b.size ∧ b.get! i = 9 then (if wordAt b (i + 1) 4 = acc.size ∧ 0 < acc.size then some acc else none) else
  let part (i : ℕ) : Bytes × ℕ := let n := wordAt b i 4; (toBytes (b.extract (i + 4) (i + 4 + n)), i + 4 + n)
  let (k, j) := part (i + 1)
  let (s, j) := part j
  let (y, j) := part j
  let kind := (b.get! i).toNat
  if j > b.size ∨ kind = 0 ∨ kind > 4 then none else readPoints b j (acc.push ⟨kind, k, s, y⟩)
def Asked.title (p : Asked) : String :=
  let s := String.ofList (p.tag.map fun c => Char.ofNat c.val)
  if p.kind = 1 then "Hash" else if p.kind = 2 then "G " ++ s else if p.kind = 3 then "Prf " ++ s
  else if p.y.length = 48 then "H at 48 bytes" else "H at other lengths"
def repeated (x : UInt8) (n : ℕ) : ByteArray := ⟨Array.replicate n x⟩
/-- Controls, each true when the check behaves: a sound stream and one nearly spent under P pass, and the other cases are refused. -/
def controls (ys : List Bytes) : List (String × Bool) :=
  let good := (cshakeCur [] (label "pad") []).bytes room
  [("a sound stream passes", both good && filled good && audits good),
   ("spent under P", !unspent (repeated 255 6150 ++ good) P 44 6), ("spent under q", !unspent (repeated 255 3075 ++ good) Common.q 23 3),
   ("nearly spent under P passes", unspent (repeated 255 6144 ++ repeated 0 6 ++ good) P 44 6),
   ("a modulus that the stream spends", !unspent good (2 ^ 43 + 1) 44 6),
   ("blank", !filled (repeated 0 32 ++ good)), ("audit", !audits (repeated 255 1026 ++ good)),
   ("short", !balls (List.replicate 256 255)), ("repeated digest", !apart (ys ++ ys.take 1) || ys.isEmpty)]
end Replay

open Replay in
/-- points FILE: checks each point of the file on 8 tasks, and then the controls. -/
def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  let some log := readPoints (← IO.FS.readBinFile file) 0 #[] | IO.println "fail: the file does not read"; return 1
  let log := log.toList
  let tasks := (List.range 8).map fun k => Task.spawn (prio := .dedicated) fun _ =>
    (log.zipIdx.filter (·.2 % 8 = k)).map fun p => (p.1.title, fine p.1)
  let out := tasks.flatMap (·.get)
  let titles := (out.map (·.1)).eraseDups.mergeSort
  for s in titles do
    IO.println s!"{s}: {out.countP (·.1 = s)} points, {out.countP fun x => x.1 = s ∧ !x.2} not shown fine"
  let ys := (log.filter (·.kind = 1)).map (·.y)
  let two := Replay.apart ys
  IO.println s!"values of Hash apart: {two}"
  let cs := controls ys
  for (s, c) in cs do IO.println s!"control, {s}: {c}"
  let pass := out.all (·.2) && out.length = log.length && two && cs.all (·.2)
  IO.println (if pass then s!"pass: {log.length} points" else "fail")
  return if pass then 0 else 1
