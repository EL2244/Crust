import MoulinMajority.Counted.Proof.Programs.ByteRead
import MoulinMajority.Counted.Proof.Programs.Plan
import MoulinMajority.Counted.Proof.Programs.SafeBase
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Safe
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {E : Library} {v : Val} {c c' : Code} {m m' : ℕ} {s t : Stream}

theorem evBlock (j : ℕ) (h : Ev E v s heads c m) (e : j < 3 := by decide) :
    Ev E v (s.read (64 * j) 64) (sized 514) (ap .get c (.num j)) (m + 12) :=
  have l : j.size ≤ 2 := Nat.size_le.2 (by omega)
  (Ev.op .get (k := 6) (z := s.read (64 * j) 64) (r'' := sized 514) h (ev_num j 3 (by omega)) fun u _ p q => by
    obtain ⟨rfl, -⟩ := q
    have g : sized 514 (s.read (64 * j) 64) (code (s.read (64 * j) 64)) := sized_pack.2 ⟨rfl, by rw [Byte.read_length]⟩
    rw [← p.2 j e] at g
    exact ⟨g, by change 2 * (j.size + 1) ≤ 6; omega⟩).le (by omega)
scoped instance (priority := 1100) [h : Ev E v s heads c m] : Ev E v (s.read 0 64) (sized 514) (ap .get c (.num 0)) (m + 12) :=
  evBlock 0 h
theorem half_made : Made 200 fun g => ∀ E (s : Stream) w, heads s w → Ev E w (s.read 0 32) (sized 258) g (2 ^ 13) := by
  apply Exists.intro; refine ⟨fun E s w h => ?_, ?_⟩
  · have : Has heads s w := ⟨h⟩
    rw [show s.read 0 32 = (s.read 0 64).take 32 by simp only [Stream.read, ← List.map_take, List.take_range]; rfl]
    exact Ev.le evCode (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
scoped instance (priority := 1100) [h : Ev E v s heads c m] : Ev E v (s.read 0 32) (sized 258) (.comp half_made.code c) (m + 2 ^ 13 + 1) :=
  h.comp fun w => half_made.spec E s w
theorem three_made : Made 200 fun g => ∀ E (s : Stream) w, heads s w → Ev E w (s.read 0 192) (sized 1600) g (2 ^ 14) := by
  apply Exists.intro; refine ⟨fun E s w h => ?_, ?_⟩
  · have := evBlock (E := E) 0 (ev_id h); have := evBlock (E := E) 1 (ev_id h); have := evBlock (E := E) 2 (ev_id h)
    rw [show s.read 0 192 = s.read (64 * 0) 64 ++ (s.read (64 * 1) 64 ++ s.read (64 * 2) 64) by
      simp only [Stream.read, show 192 = 64 + (64 + 64) from rfl, List.range_add, List.map_append, List.map_map]
      congr 2]
    exact Ev.le evCode (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
scoped instance (priority := 1100) [h : Ev E v s heads c m] : Ev E v (s.read 0 192) (sized 1600) (.comp three_made.code c) (m + 2 ^ 14 + 1) :=
  h.comp fun w => three_made.spec E s w
theorem xor_made : Made 500 fun g => ∀ E (s t : Stream) u w, heads s u → heads t w → Ev E (pair u w) (xor64 s t) (sized 514) g (2 ^ 22) := by
  apply Exists.intro; refine ⟨fun E s t u w h h' => ?_, ?_⟩
  · have : Has heads s u := ⟨h⟩
    have : Has heads t w := ⟨h'⟩
    rw [Byte.xor_eq]
    exact Ev.le ((Ev.want (e := (integer (s.read 0 64), integer (t.read 0 64))) (r := _root_.Cost.both (sized 514) (sized 514))).once
      (f := fun z => le 64 (Byte.xorBits z.1 z.2)) fun z => by unfold Byte.xorBits; infer_instance) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
scoped instance (priority := 1100) [h : Ev E v s heads c m] [h' : Ev E v t heads c' m'] :
    Ev E v (xor64 s t) (sized 514) (.comp xor_made.code (.pair c c')) (m + m' + 1 + 2 ^ 22 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ xor_made.spec E s t u w g g'
end MoulinMajority.Counted.Programs.Safe
