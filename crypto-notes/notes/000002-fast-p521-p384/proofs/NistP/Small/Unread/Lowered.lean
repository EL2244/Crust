import NistP.Small.Going.Goes
/-! # With secret words in the text that BASE loads: the C as clang lowers it, and the crate -/
namespace NistP.Small.Unread
open NistP.Edge NistP.Small.Text NistP.Small.Taint NistP.Small.Rust NistP.Small.Watch

/-- Addresses in the objects l become addresses in object n. -/
def moved (l : List ℕ) (n : ℕ) : Code → Code
  | .num x => .num (if x < 2 ^ 44 ∧ x / 2 ^ 32 ∈ l then n * 2 ^ 32 + x % 2 ^ 32 else x)
  | .set x a => .set x (moved l n a) | .cast s t a => .cast s t (moved l n a) | .span a => .span (moved l n a) | .toInt a => .toInt (moved l n a) | .toPtr a => .toPtr (moved l n a)
  | .load m a => .load m (moved l n a) | .probe m a => .probe m (moved l n a) | .alloca a => .alloca (moved l n a) | .ret a => .ret (moved l n a)
  | .bin o t a b => .bin o t (moved l n a) (moved l n b) | .step s t a b => .step s t (moved l n a) (moved l n b) | .narrow a b => .narrow (moved l n a) (moved l n b)
  | .store m a b => .store m (moved l n a) (moved l n b) | .seq a b => .seq (moved l n a) (moved l n b) | .loop a b => .loop (moved l n a) (moved l n b)
  | .call a b => .call (moved l n a) (moved l n b) | .arg a b => .arg (moved l n a) (moved l n b) | .scope x a k b => .scope x (moved l n a) k (moved l n b)
  | .ite a b c => .ite (moved l n a) (moved l n b) (moved l n c) | .copy v a b c => .copy v (moved l n a) (moved l n b) (moved l n c) | .fill a b c => .fill (moved l n a) (moved l n b) (moved l n c)
  | .apart a b c d => .apart (moved l n a) (moved l n b) (moved l n c) (moved l n d)
  | c => c
/-- The constants that bear the names of the texts are empty, and the functions of the IR find in their place object k of the driver. -/
def relaid (k : ℕ) (lowered : String) (build : String → Program) : Program :=
  let t := texted 0 lowered
  let (_, n, address) := Llvm.read (Llvm.carried t) 0 fun _ _ => none
  let l := (address.toList.filter fun x => x.1.endsWith "fastp_text384" || x.1.endsWith "fastp_text521").map (·.2 / 2 ^ 32)
  let P := build t
  if l.length != 2 then ⟨[], []⟩ else { P with funcs := P.funcs.map fun f => if f.1.front == '@' then (f.1, { f.2 with body := moved l (n + k) f.2.body }) else f }

/-- The words of the text: those that BASE loads, and at least 128 -/
def extent (D : Dump) : ℕ := max D.ahead 128
/-- That object is born last, before the line next, and holds the words behind the other inputs. -/
def giving (D : Dump) (a n number : ℕ) (next driver : String) : String :=
  edits driver [("uint64_t W[", s!"uint64_t W[{extent D} + "), (next, s!"  uint64_t text = fastp_born(W, B, {8 * extent D}, 0);\n  if (text >> 32 != {number}) __builtin_trap();\n  copy(fastp_at(W, B, text), in + {inputs D a n / 8}, {extent D});\n" ++ next)]
/-- The watcher does not show the tables of a run, and reads their last word. -/
def blind (b : Build) (cpu a : ℕ) (lowered : String) (tested : Bool) : String :=
  edits (anyBefore b cpu a .kept lowered tested) [("fastp_show_words(tables, (uint64_t)words);", "own[0] = tables[words - 1];")]

/-- As anyC and anyRust -/
def inC (heads : List (String × String)) (head : List ℕ) (lowered : String) (b : Build) (cpu skew a n : ℕ) : Program := relaid 8 lowered fun t =>
  watched s!"fastp_run_{b.field}" (opening a (Watch.marked (clearing t) (Watch.program t b.field (heads ++ C.system) fun o => giving (b.D cpu) a n (o + 8) "  uint64_t *work = " (anyCaller (b.D cpu) head skew a n .kept o (arm t)) ++ blind b cpu a t true))) true
def inRust (b : Build) (lowered : String) (cpu skew a n : ℕ) : Program := relaid 11 lowered fun t => let (D, head) := (b.D cpu, b.head cpu)
  watched s!"fastp_run_{b.field}" (Watch.marked (clearing t) (b.crate (fun o => giving D a n (o + 11) "  uint64_t *given = " (anyCrate D head.1 a n (crate D head.1 head.2 b.pad skew a n .kept o (arm t))) ++ blind b cpu a t false) (Llvm.carried t)))

variable (b : Build) (cpu a n : ℕ)
def wider : ℕ := inputs (b.D cpu) a n + 8 * extent (b.D cpu)
/-- As AnyWatched and AnyGoes, where the two calls may also differ in the words of the text. -/
def Blind (P : Program) : Prop := (∀ X, Machine X "fastp_machine" (Build.opens a) → Alike P X (name a n) (wider b cpu a n) (size (b.D cpu) a) (first b cpu a .kept)
    fun o => decide (o < inputs (b.D cpu) a n) && (told (b.D cpu) a n .kept o || within (anyAt (b.D cpu) a n) o)) ∧ Going b cpu a n (name a n) (wider b cpu a n) (size (b.D cpu) a) P

def below (top : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.map fun r => (r.1, min r.2 (top - r.1))
def look (P : Program) : Step.Job := Step.alike P "fastp_machine" (Build.opens a) (name a n) (wider b cpu a n) (size (b.D cpu) a) (first b cpu a .kept)
  (below (inputs (b.D cpu) a n) (toldAt (b.D cpu) a n .kept (inputs (b.D cpu) a n) ++ anyAt (b.D cpu) a n))
abbrev looks (x : ℕ × ℕ) (P : Program) : List Step.Job := [look b cpu x.1 x.2 P]
abbrev ends (x : ℕ × ℕ) (P : Program) : List Step.Job := (anyWays b cpu x.1 x.2).map (Step.going P (name x.1 x.2) (wider b cpu x.1 x.2) (size (b.D cpu) x.1))

theorem blinds {b cpu l P} (h : Step.All l P (looks b cpu)) (g : Step.All l P (ends b cpu)) : ∀ x ∈ l, Blind b cpu x.1 x.2 (P x) := fun x hx =>
  ⟨fun _ => (h x hx).alike (.head _) fun r hr o h1 h2 _ => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    dsimp only at h1 h2
    exact Bool.and_eq_true_iff.2 ⟨decide_eq_true (by omega), Bool.or_eq_true_iff.2 ((List.mem_append.1 hq).imp (told_of · h1 (by omega)) (within_of · h1 (by omega)))⟩, going (g x hx)⟩

/-- public_key, ecdh, ecdh_prepared, and sign for all lengths up to 72 -/
def cases (size : ℕ) : List (ℕ × ℕ) := [(0, 0), (1, 0), (5, 0)] ++ (anyLengths size).map (2, ·)

end NistP.Small.Unread
