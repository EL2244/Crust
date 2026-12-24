import OnProgram.Joined
import OnBinary.Refuse
import Lang.OverC
import Timing.Leaky
import Processor.JoinTime
import Params
import Runs.Before
/-! The printed trees: timing, refusals and names. -/
namespace MlDsa.OnProgram
open MlDsa.Signer MlDsa.Lang MlDsa.Lang.Kit

def overs : List Proc := entries.map (·.over)
theorem over_checked : overs.all (·.entryChecked) = true := by decide +kernel
theorem over_printable : (Program.check overs).isOk = true :=
  Kit.ok _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by kernel_rfl) (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem over_mem (e : Entry) : (entry e).over ∈ overs := List.mem_map.2 ⟨_, entry_mem e, rfl⟩
theorem over_same (O : Oracle) (e : Entry) (ins : List Bytes) : marks O (entry e).over ins = marks O (entry e) ins :=
  over_marks O _ (List.all_eq_true.1 linkable _ (entry_mem e)) ins
theorem over_calm (O : Oracle) {e : Entry} {ins : List Bytes} (h : Fit e ins) : Ev.fault ∉ trace O (entry e).over ins := fun c =>
  no_fault O h (over_same O e ins ▸ (List.mem_filter.2 ⟨c, rfl⟩ : Ev.fault ∈ marks O (entry e).over ins))
theorem fit_words {e : Entry} {ins : List Bytes} (h : Fit e ins) (hl : ∀ b ∈ ins, b.length < 2 ^ 64) :
    ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b := fun b hb => ⟨hl b hb, fit_bytes h b hb⟩
/-- **Under Keccak the added questions change nothing.** -/
theorem over_keccak (e : Entry) (ins : List Bytes) (h : Fit e ins) (hl : ∀ b ∈ ins, b.length < 2 ^ 64) :
    C.timed keccakOracle (entry e).link ins = C.timed keccakOracle (entry e).over ins :=
  C.timed_over over_printable (over_mem e) (fit_words h hl) (over_calm _ h)
open Processor.Ends in
theorem before_short {e : Ev} (h : e.isLeak = false) (t : Lang.Events) : ∀ (c : Lang.Events) k, k ≤ (noLeak c).length → before k (c ++ e :: t) = before k c
  | [], 0, _ => before_zero h
  | x :: c, k, n => by
    cases z : x.isLeak
    · rw [show noLeak (x :: c) = x :: noLeak c by simp [noLeak, z]] at n
      cases k with
      | zero => rw [List.cons_append, before_zero z, before_zero z]
      | succ k => rw [List.cons_append, before_mark z, before_mark z, before_short h t c k (Nat.le_of_succ_le_succ n)]
    · rw [show noLeak (x :: c) = noLeak c by simp [noLeak, z]] at n
      rw [List.cons_append, before_leak z, before_leak z, before_short h t c k n]
open Processor.Ends in
/-- Reveals and replies that differ come after the first k. -/
theorem before_split {u u' : Lang.Events} {k : Nat} (v : ((noLeak u).map outside).take k = ((noLeak u').map outside).take k)
    (s : u.map outside = u'.map outside ∨ C.Split outside u u') : before k (u.map outside) = before k (u'.map outside) := by
  rcases s with s | ⟨c, c', e, e', r, r', rfl, rfl, q, h, h', n⟩
  · rw [s]
  have o : ∀ e : Ev, (outside e).isLeak = e.isLeak := fun e => by cases e <;> rfl
  have m : ∀ t : Lang.Events, (noLeak t).map outside = noLeak (t.map outside) := fun t => by
    simp only [noLeak, List.filter_map, Function.comp_def, o]
  rw [m, m] at v
  simp only [List.map_append, List.map_cons] at v ⊢
  rw [← q] at v ⊢
  have le : k ≤ (noLeak (c.map outside)).length := Nat.le_of_not_lt fun lt => n (by
    have := congrArg (·[(noLeak (c.map outside)).length]?) v
    unfold noLeak at lt
    simpa [noLeak, List.filter_cons, o, h, h', List.getElem?_take, lt] using this)
  rw [before_short ((o e).trans h) _ _ _ le, before_short ((o e').trans h') _ _ _ le]
/-- **Constant time under every oracle**, with the reveals and replies of the specification. -/
theorem over_time (O : Oracle) (e : Entry) (M sk sk' r r' : Bytes) (l l' : Lang.Events) (k : Nat) :
    let ins := [[], M, sk, r]
    let ins' := [[], M, sk', r']
    Fit e ins → Fit e ins' → M.length < 2 ^ 64 → Gives O (Spec.exec e ins) l → Gives O (Spec.exec e ins') l' →
    (l.map outside).take k = (l'.map outside).take k →
    C.events O (entry e).over ins = l ∧ Processor.Ends.before k ((C.timed O (entry e).over ins).map outside) =
      Processor.Ends.before k ((C.timed O (entry e).over ins').map outside) := by
  intro ins ins' f f' hM g g' same
  have hl : (sk.length = sk'.length ∧ r.length = r'.length) ∧ sk.length < 2 ^ 64 ∧ r.length < 2 ^ 64 := by
    cases e with
    | keygen =>
      obtain ⟨_, x, y, -⟩ := f; obtain ⟨_, x', y', -⟩ := f'
      simp only [ins, ins', List.cons.injEq] at x x'
      rw [x.2.2.1, x'.2.2.1, x.2.2.2.1, x'.2.2.2.1, y, y']; decide
    | sign => rw [(fit_sign f).1, (fit_sign f').1, (fit_sign f).2.2, (fit_sign f').2.2]; decide
  have w := fit_words f (by simp [ins]; omega)
  have w' := fit_words f' (by simp [ins']; omega)
  have both : ∀ b ∈ ins ++ ins', b.length < 2 ^ 64 ∧ AllBelow 256 b := fun b m => (List.mem_append.1 m).elim (w b) (w' b)
  have c := List.all_eq_true.1 over_checked _ (over_mem e)
  rw [g.unique (fine.refines O e ins f), g'.unique (fine.refines O e ins' f'), ← over_same, ← over_same O e ins'] at same
  rw [g.unique (fine.refines O e ins f), ← over_same]
  have a := C.printed_sound over_printable (over_mem e) O w (over_calm O f)
  have a' := C.printed_sound over_printable (over_mem e) O w' (over_calm O f')
  exact ⟨a, before_split (by rw [← a, ← a'] at same; exact same)
    (C.entry_time over_printable (over_mem e) c O Lang.keeps_outside hl.1 rfl rfl both ⟨over_calm O f, over_calm O f'⟩)⟩
/-- A private key of another length gets the empty reply. -/
theorem refused (O : Oracle) (quick ext : Bool) (M sk rnd : Bytes) (h : sk.length ≠ Params.skBytes ∧ rnd.length = 32)
    (w : ∀ b ∈ [M, sk, rnd], b.length < 2 ^ 64 ∧ IsBytes b) :
    C.events O (entry (.sign quick ext)).link [[], M, sk, rnd] = [.reply [] []] := by
  have m : marks O (entry (.sign quick ext)).link [[], M, sk, rnd] = [.reply [] []] :=
    ((congrArg noLeak (linked O _ (entry_mem _) _)).trans (noLeak_expand _)).trans (OnBinary.marks_refused keccakOracle M sk rnd h.2 h.1 quick ext)
  have mem : (entry (.sign quick ext)).link ∈ shipped := List.mem_map.2 ⟨_, entry_mem _, rfl⟩
  have z : ([] : Bytes).length < 2 ^ 64 ∧ AllBelow 256 [] := ⟨by decide, nofun⟩
  have w : ∀ b ∈ [[], M, sk, rnd], b.length < 2 ^ 64 ∧ AllBelow 256 b :=
    List.forall_mem_cons.2 ⟨z, w⟩
  have n : Ev.fault ∉ trace O (entry (.sign quick ext)).link [[], M, sk, rnd] := fun c => by
    have : Ev.fault ∈ marks O _ _ := List.mem_filter.2 ⟨c, rfl⟩
    rw [m] at this; simp at this
  rw [printed O _ mem _ w n, m]
theorem named : ∃ P, Program.check shipped = .ok P ∧ C.Names P := by
  have := printable
  cases e : Program.check shipped with
  | error _ => rw [e] at this; cases this
  | ok P => exact ⟨P, rfl, names_match P e⟩
theorem told {O : Oracle} {e ins} (h : Fit e ins) {f : Orc (Bytes × Bytes)} {r} (g : Gives O f r) {l : List (List Nat)}
    (m : marks O (entry e) ins = l.map .reveal ++ [.reply r.1 r.2]) : Gives O (do
      let l ← Spec.exec e ins
      let r ← f
      pure (l.filter (· matches .reveal _) ++ [.reply r.1 r.2])) (marks O (entry e) ins) := by
  have k : (l.map Ev.reveal ++ [.reply r.1 r.2] : Lang.Events).filter (· matches .reveal _) = l.map .reveal := by
    clear m
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg (Ev.reveal x :: ·) ih
  exact (fine.refines _ e ins h).bind (g.bind (by rw [m, k]; rfl))

/-- An event as numbers. -/
def numbers : Ev → Nat × List Nat × List Nat
  | .leak l => (0, l, []) | .reveal l => (1, l, []) | .reply a b => (2, a, b) | _ => (3, [], [])
def back : Nat × List Nat × List Nat → Ev
  | (1, l, _) => .reveal l | (_, a, b) => .reply a b
def tells (t t' : Lang.Events) : Bool :=
  let m (t : Lang.Events) := ((noLeak t).map outside).map numbers
  m t == m t' && (m t).all (·.1 != 3) && (t.map outside).map numbers != (t'.map outside).map numbers
theorem of_tells {t t' : Lang.Events} (h : tells t t' = true) :
    .fault ∉ t ∧ (noLeak t).map outside = (noLeak t').map outside ∧ t.map outside ≠ t'.map outside := by
  simp only [tells, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at h
  have k : ∀ t : Lang.Events, (∀ x ∈ ((noLeak t).map outside).map numbers, x.1 ≠ 3) →
      (((noLeak t).map outside).map numbers).map back = (noLeak t).map outside := fun t a => by
    rw [List.map_map]
    refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
    have b := a _ (List.mem_map_of_mem he)
    obtain ⟨e, m, rfl⟩ := List.mem_map.1 he
    have := (List.mem_filter.1 m).2
    cases e <;> first | rfl | exact absurd rfl b | cases this
  exact ⟨fun m => h.1.2 _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨m, rfl⟩))) rfl,
    by rw [← k t h.1.2, h.1.1, k t' (h.1.1 ▸ h.1.2)], fun e => h.2 (congrArg _ e)⟩
theorem shows : ∀ c ∈ Timing.choice :: Timing.ways,
    tells (C.timed keccakOracle (Timing.leaky c) [[0], [], [], []]) (C.timed keccakOracle (Timing.leaky c) [[1], [], [], []]) = true := by
  decide +kernel
theorem faults : ∀ c ∈ Timing.clashes ++ Timing.wrongs,
    (C.events keccakOracle (Timing.leaky c) [[0], [], [], []]).any (·.isFault) = false ∧
      (C.events keccakOracle (Timing.leaky c) [[1], [], [], []]).any (·.isFault) = true := by decide +kernel
theorem any_fault {t : Lang.Events} : t.any (·.isFault) = true ↔ .fault ∈ t :=
  List.any_eq_true.trans ⟨fun ⟨e, m, f⟩ => by (cases e <;> first | exact m | cases f), fun m => ⟨_, m, rfl⟩⟩
end MlDsa.OnProgram
