import NistP.GoSmall.Trace.Link.Fine
import NistP.GoSmall.Trace.Passes
/-! # `fine` in a form that suits the kernel -/
namespace NistP.GoSmall.Trace.Link
open NistP.GoSmall.Words

/-- No number is below `b`, in the set `s` (counted from `b`) or there twice. -/
def fresh (b : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: r, s => Nat.ble b a && (!s.testBit (a - b) && forced (Nat.lor s (Nat.shiftLeft 1 (a - b))) (fresh b r))

theorem fresh_nodup {b} : ∀ {l s}, fresh b l s → l.Nodup ∧ ∀ a ∈ l, b ≤ a ∧ s.testBit (a - b) = false
  | [], _, _ => ⟨.nil, nofun⟩
  | a :: r, s, h => by
    simp only [fresh, forced_eq, forcedC, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at h
    obtain ⟨n, k⟩ := fresh_nodup h.2.2
    have k' (x) (hx : x ∈ r) : b ≤ x ∧ s.testBit (x - b) = false ∧ a - b ≠ x - b := by
      have := (k x hx).2
      rw [show Nat.lor s (Nat.shiftLeft 1 (a - b)) = s ||| 1 <<< (a - b) from rfl, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] at this
      exact ⟨(k x hx).1, by simpa using this⟩
    exact ⟨List.nodup_cons.2 ⟨fun c => (k' a c).2.2 rfl, n⟩, List.forall_mem_cons.2 ⟨⟨h.1, h.2.1⟩, fun x hx => ⟨(k' x hx).1, (k' x hx).2.1⟩⟩⟩

variable (c : Params) (F : Forms) (lanes : Bool)
def planOf (name : String) (args : List Arg) (count : ℕ) : Option Plan := opened% plan c F lanes sizes ⟨name, args, 0, count⟩
def plainOf (name : String) (args : List Arg) (count : ℕ) : Bool := opened% isPlain F lanes ⟨name, args, 0, count⟩
def assumed (name : String) : Bool := opened% isAssumed ⟨name, [], 0, 0⟩
def builtIn (name : String) (args : List Arg) : Bool := opened% isBuiltIn ⟨name, args, 0, 0⟩

def slow (name : String) (args : List Arg) (count : ℕ) : Bool :=
  match planOf c F lanes name args count with
  | some P => forced (P.cells.flatten.foldl Nat.min (P.cells.flatten.headD 0)) (fresh · P.cells.flatten 0) && (fits c F P count && (!plainOf F lanes name args count && (!assumed name && Tie.texted c F P)))
  | none => (builtIn name args || assumed name || plainOf F lanes name args count) && (!(plainOf F lanes name args count && assumed name) &&
      (!assumed name || name == "lent" && count == 0 || name != "lent" && args.all fun | .dat _ | .const _ | .int _ | .items _ => true | _ => false))

def fast : Call → Bool
  | ⟨name, args, _, count⟩ =>
    match args with
    | [.cell _, .cell _, .cell _] => Nat.beq count 0 && (Nat.blt 0 (F.opOf name) && Nat.blt (F.opOf name) 4)
    | [.cell _, .cell _] => Nat.beq count 0 && (Nat.beq (F.opOf name) 4 && F.heaviest != 1)
    | [.cells .., .cells ..] => name == "copy"
    | [.cells ..] => name == "make" || name == "clear" || name == "pooled"
    | _ => slow c F lanes name args count

variable {c F lanes}
theorem slow_fine {name args f count} (h : slow c F lanes name args count) : fine c F lanes ⟨name, args, f, count⟩ := by
  have p : plan c F lanes sizes ⟨name, args, f, count⟩ = planOf c F lanes name args count := rfl
  have a : isAssumed ⟨name, args, f, count⟩ = assumed name := rfl
  have b : isBuiltIn ⟨name, args, f, count⟩ = builtIn name args := rfl
  have q : isPlain F lanes ⟨name, args, f, count⟩ = plainOf F lanes name args count := rfl
  unfold slow at h
  simp only [fine, covered, sound, Tie.tied, p, a, b, q, good, apart]
  split at h <;> rename_i e <;> simp only [e, Bool.and_eq_true, forced_eq, forcedC] at h ⊢
  · exact ⟨⟨by simp, ⟨⟨decide_eq_true (fresh_nodup h.1).1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩
  · exact ⟨⟨by simp only [Option.isSome_none, Bool.or_false]; exact h.1, h.2⟩, rfl⟩

theorem fast_fine (h : ∃ C, Pair C F ∧ c = C.toParams) {k} (e : fast c F lanes k) : fine c F lanes k := by
  obtain ⟨name, args, f, count⟩ := k
  obtain ⟨C, h, rfl⟩ := h
  have no (n) (c : n ∈ reserved ∨ parts n ≠ [n]) : n ∉ F.vec.names := fun m => c.elim (h.fine.names n m).1 (· (h.fine.names n m).2.1)
  have n0 : ∀ n ∈ ["copy", "make", "clear", "pooled"] ++ ["element384.", "element521."].flatMap fun t => ["mul", "add", "sub", "sqr"].map (t ++ ·), n ∈ reserved ∨ parts n ≠ [n] := by decide +kernel
  replace n0 := fun n m => no n (n0 n m)
  simp only [List.flatMap_cons, List.flatMap_nil, List.map, List.cons_append, List.nil_append, List.append_nil, String.reduceAppend, List.forall_mem_cons] at n0
  have nd (a n) : (span a n).Nodup := List.nodup_range.map fun _ _ e => Nat.add_left_cancel e
  simp only [fast] at e
  split at e
  · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at e
    obtain ⟨rfl, e0, e4⟩ := e
    obtain ⟨m, rfl, hm⟩ := opOf_spec (F := F) (n := name) rfl e0
    rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> rcases hm with ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, rfl⟩ <;> simp only [forms384, forms521] at n0 <;> first | omega |
      simp [n0, wordUnits, fine, covered, sound, Tie.tied, Tie.texted, Tie.texts, plan, good, fits, apart, nd, isPlain, isAssumed, shape, length_span', Rel.out, Rel.fine, forms384, forms521]
  · simp only [Bool.and_eq_true, Nat.beq_eq] at e
    obtain ⟨rfl, e0, e4⟩ := e
    obtain ⟨m, rfl, hm⟩ := opOf_spec e0 (by decide)
    obtain rfl : m = ".sqr" := by simpa using hm
    rcases h with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩
    · cases e4
    · simp only [forms521] at n0; simp [n0, wordUnits, fine, covered, sound, Tie.tied, Tie.texted, Tie.texts, plan, good, fits, apart, nd, isPlain, isAssumed, shape, length_span', Rel.out, Rel.fine, forms521]
  · obtain rfl := beq_iff_eq.1 e
    simp [n0, wordUnits, fine, covered, sound, Tie.tied, plan, isBuiltIn, isAssumed]
  · simp only [Bool.or_eq_true, beq_iff_eq] at e
    rcases e with (rfl | rfl) | rfl <;> simp [n0, wordUnits, fine, covered, sound, Tie.tied, plan, isBuiltIn, isAssumed]
  · exact slow_fine e

theorem calls_ret {g : Call → Bool} {a v} (h : a.all g = true) : (Tree.ret a v).calls.all g = true := h
theorem calls_fork {g : Call → Bool} {a h y n} (x : a.all g = true) (p : y.calls.all g = true) (q : n.calls.all g = true) : (Tree.fork a h y n).calls.all g = true := by
  simp only [Tree.calls, List.all_append, x, p, q, Bool.and_self]
theorem calls_fine (h : ∃ C, Pair C F ∧ c = C.toParams) {l : List Call} (e : l.all (fast c F lanes) = true) : l.all (fine c F lanes) = true :=
  List.all_eq_true.2 fun k hk => fast_fine h (List.all_eq_true.1 e k hk)

end NistP.GoSmall.Trace.Link
