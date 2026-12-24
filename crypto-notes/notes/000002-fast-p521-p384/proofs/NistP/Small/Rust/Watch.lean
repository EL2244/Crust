import NistP.Small.Check.Watch
import NistP.Small.Rust.Build
import NistP.Small.Text.Across
import NistP.Edge.System
/-! # Secrets reach only the runs that are made for them, and stay nowhere in the work area: the crate, and the C as clang lowers it -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Text NistP.Small.Taint NistP.Small.Rust

variable (b : Build) (cpu a n : ℕ) (mode : Mode)
/-- By the target of the text -/
def arm (lowered : String) : Bool := (lowered.splitOn "target triple = \"aarch64").length > 1
def before (lowered : String) (tested := false) : String := watcher s!"fastp_run_{b.field}" (if a = 7 then [(9, (b.D cpu).run 9)] else runsFor (b.D cpu) a (min n (b.D cpu).form.size)) mode (a == 7) (!arm lowered) tested
def rust (lowered := b.lowered) (head := b.head cpu) : Program :=
  watched s!"fastp_run_{b.field}" (marked (clearing lowered) (b.crate (fun o => crate (b.D cpu) head.1 head.2 b.pad ((cpu + a) % 8) a n mode o (arm lowered && !b.field.startsWith "portable") ++ before b cpu a n mode lowered) (Llvm.carried lowered)))
def c (heads : List (String × String)) (head : ℕ → List ℕ) (lowered : String) (b : Build) (cpu a n : ℕ) (mode : Mode) : Program :=
  watched s!"fastp_run_{b.field}" (marked (clearing lowered) (program lowered b.field (heads ++ C.system) fun o => caller (b.D cpu) (head cpu) ((cpu + a) % 8) a n mode o (arm lowered) ++ before b cpu a n mode lowered true)) true
/-- From where on the results are compared: nothing if derived. -/
def first : ℕ := if mode = .derived then size (b.D cpu) a else results (b.D cpu) a
/-- Calls that succeed and that fail; if unfit or null, calls that fail, for each way to be unfit. -/
def endings : List (Far × List (ℕ × ℕ × UInt8) × ℕ) := if mode = .unfit ∨ mode = .null then (if mode = .null then [1] else [1, 3, 5, 7]).map (.blank, input · none, 1) else ways a
/-- Two calls that differ in d, k, the digest and the seed show the same, with what watcher shows, and unless derived leave the same on the stack, in the work area, the curve, the peer (but for its seed) and the point, and end cleared; they do nothing that watcher, guard and shown refuse; there are such calls. -/
def Watched (P : Program) : Prop :=
  (∀ X, Machine X "fastp_machine" (Build.opens a) → Alike P X (name a n) (inputs (b.D cpu) a n) (size (b.D cpu) a) (first b cpu a mode) (told (b.D cpu) a n mode)) ∧
    ∀ w ∈ endings a mode, Goes P (name a n) (inputs (b.D cpu) a n) (size (b.D cpu) a) w.1 w.2.1 w.2.2
/-- Those of Time and prepare_peer; ecdh with the seed as known; ecdh, ecdh_prepared and prepare_peer with all that comes of the seed as secret; a peer of too few words. -/
def cases (unfit := [(5, 0), (7, 0)]) (null : List ℕ := []) : List (ℕ × ℕ × ℕ × Mode) := b.cases.map (fun x : ℕ × ℕ × ℕ => (x.1, x.2.1, x.2.2, .kept)) ++
  b.cpus.flatMap fun u => [(u, 7, 0, .kept), (u, 1, 0, .known), (u, 1, 0, .derived), (u, 5, 0, .derived), (u, 7, 0, .derived)] ++ unfit.map (fun x : ℕ × ℕ => (u, x.1, x.2, .unfit)) ++ null.map (u, ·, 0, .null)
/-- For the C, of which there is no crate: a curve that is unfit, and no seed. -/
def inC (field : String) (dump : ℕ → Dump) (cpus : List ℕ) : Build := ⟨field, fun _ _ => ⟨[], []⟩, "", dump, fun _ => ([], []), 0, cpus⟩
def casesC := cases b [(0, 0), (1, 0), (2, 64), (5, 0), (7, 0)] [1, 7]

def look (P : Program) : Step.Job := Step.alike P "fastp_machine" (Build.opens a) (name a n) (inputs (b.D cpu) a n) (size (b.D cpu) a) (first b cpu a mode) (toldAt (b.D cpu) a n mode (inputs (b.D cpu) a n))
def calls (P : Program) : List Step.Job := (endings a mode).map (Step.going P (name a n) (inputs (b.D cpu) a n) (size (b.D cpu) a))
theorem sound {b cpu a n mode P} (h : Step.Walks P (look b cpu a n mode P :: calls b cpu a n mode P)) : Watched b cpu a n mode P := by
  refine ⟨fun _ => h.alike (.head _) fun r hr o h1 h2 _ => ?_, fun w hw => h.goes (.tail _ (List.mem_map_of_mem hw))⟩
  unfold toldAt at hr; unfold told
  split <;> [rw [if_pos ‹_›] at hr; (rw [if_neg ‹_›] at hr; split)] <;> [skip; rw [if_pos ‹_›] at hr; (rw [if_neg ‹_›] at hr; split)] <;> [skip; skip; rw [if_pos ‹_›] at hr; rw [if_neg ‹_›] at hr]
  · cases List.mem_singleton.1 hr; simp at h1 h2 ⊢; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp at h1 h2 ⊢ <;> omega
  · cases List.mem_singleton.1 hr; simp at h1 h2 ⊢; omega
  split at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  · subst hr; simp_all
  · rcases hr with rfl | rfl <;> simp at h1 h2 ⊢ <;> omega
abbrev jobs (x : ℕ × ℕ × ℕ × Mode) (P : Program) := look b x.1 x.2.1 x.2.2.1 x.2.2.2 P :: calls b x.1 x.2.1 x.2.2.1 x.2.2.2 P
theorem all {b : Build} {d u P} (hd : d = b.dump) (hu : u = b.cpus) (h : Step.All (cases (.bare d u)) P (jobs (.bare d u))) : ∀ x ∈ cases b, Watched b x.1 x.2.1 x.2.2.1 x.2.2.2 (P x) := by
  subst hd hu; exact fun x hx => sound (h x hx)
theorem allOf {b : Build} {l P} (h : Step.All l P (jobs b)) : ∀ x ∈ l, Watched b x.1 x.2.1 x.2.2.1 x.2.2.2 (P x) := fun x hx => sound (h x hx)
/-- For tests. -/
def passes (P : Program) : Bool := Step.accepts P [look b cpu a n mode P]
def ending (P : Program) : Bool := Step.accepts P (calls b cpu a n mode P)

end NistP.Small.Watch
