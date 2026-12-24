import NistP.Small.Port.Sound
import NistP.Small.Step.Start
/-! # Constant time of the portable build of the crate -/
namespace NistP.Small.Port
open NistP.Edge
variable {C : Curve}

/-- Only the point of ecdh and whether a peer is of the curve's field are public. -/
def told (a o : ℕ) : Bool := a == 1 && 8 * 27 ≤ o && o < 8 * 45 || a == 5 && o / 8 == 63
/-- STATUS: if the checks are told to have passed (1) or failed (0), the premise is met. -/
theorem saying_machine (v) : Taint.Machine (Taint.Far.says v).outside "fastp_told" false := by
  suffices h : Taint.Machine (Taint.Far.says v).answer "fastp_told" false from ⟨h.frame, h.same⟩
  refine ⟨fun _ _ _ _ e => by cases e; exact ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun args m _ _ k _ _ e1 e2 => ?_⟩
  cases e1; cases e2
  refine ⟨rfl, fun h b o i => ?_, nofun⟩
  rcases i with ⟨q, e, rfl, c, d⟩ | ⟨q, e, rfl, c, d⟩ <;> exact h q (by
    simp only [Taint.places, List.mem_filterMap]
    obtain ⟨v, a, b⟩ := Option.bind_eq_some_iff.1 e
    exact ⟨v, List.mem_of_getElem? a, b⟩) o c d
/-- Small d and k, the point (x, y), and a peer that is valid or not. -/
def input (size x y : ℕ) (valid : UInt8) : List (ℕ × ℕ × UInt8) := [(5, 1, 3), (77, 1, 3), (504, 1, valid)] ++
  (List.range size).flatMap fun i => [(216 + i, 1, .ofNat (x / 256 ^ (size - 1 - i))), (288 + i, 1, .ofNat (y / 256 ^ (size - 1 - i)))]
/-- A call succeeds through its run on secrets, and one fails there; ecdh refuses a point off the curve and one with x or y above p, and ecdh_prepared a peer of another field. -/
def ways (size x y a : ℕ) : List (Taint.Far × List (ℕ × ℕ × UInt8) × ℕ) :=
  let top := 256 ^ size - 1
  [(.says 1, input size x y 1, 0), (.says 0, input size x y 1, 1)] ++ (if a = 1 then [(x, y + 1), (top, y), (x, top)].map fun q => (.says 1, input size q.1 q.2 1, 1) else []) ++
    if a = 5 then [(.says 1, input size x y 0, 1)] else []
/-- Two calls with the same status show the same branches, places, counts of shifts, comparisons, divisions and calls: one run is told whether its checks passed, and that is the status
(Port.tell, counting).  There are such calls. -/
def Steady (C : Curve) (P : Program) (D : Dump) (a n : ℕ) : Prop :=
  (∀ X, Taint.Machine X "fastp_told" false → Taint.Alike P X s!"fastp_call{a}_{n}" (Rust.steadyIn D a n) (Rust.steadyFirst D a) (Rust.steadyFirst D a) (told a)) ∧
    ∀ w ∈ ways D.form.size C.gx C.gy a, Taint.Goes P s!"fastp_call{a}_{n}" (Rust.steadyIn D a n) (Rust.steadyFirst D a) w.1 w.2.1 w.2.2
def look (P : Program) (D : Dump) (a n : ℕ) : Step.Job := Step.alike P "fastp_told" false s!"fastp_call{a}_{n}" (Rust.steadyIn D a n) (Rust.steadyFirst D a) (Rust.steadyFirst D a)
  (if a = 1 then [(8 * 27, 8 * 18)] else if a = 5 then [(8 * 63, 8)] else [])
def goings (P : Program) (D : Dump) (x y a n : ℕ) : List Step.Job := (ways D.form.size x y a).map (Step.going P s!"fastp_call{a}_{n}" (Rust.steadyIn D a n) (Rust.steadyFirst D a))
theorem steady {P D a n} (c : Step.Walks P [look P D a n]) (e : Step.Walks P (goings P D C.gx C.gy a n)) : Steady C P D a n := by
  refine ⟨fun _ => c.alike (.head _) fun r hr o h1 h2 _ => ?_, fun w hw => e.goes (List.mem_map_of_mem hw)⟩
  unfold told
  split at hr <;> [skip; split at hr] <;> [skip; skip; cases hr] <;> cases List.mem_singleton.1 hr <;> simp_all <;> omega
/-- For tests. -/
def steadyOk (P : Program) (D : Dump) (a n : ℕ) : Bool := Step.accepts P [look P D a n]
def ends (P : Program) (D : Dump) (x y a n : ℕ) : Bool := Step.accepts P (goings P D x y a n)

end NistP.Small.Port
