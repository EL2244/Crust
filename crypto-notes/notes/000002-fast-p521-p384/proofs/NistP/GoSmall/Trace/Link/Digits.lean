import NistP.GoSmall.Trace.Link.Timed
import NistP.GoSmall.Trace.Link.Forms
/-! # Secrets do not reach the digits of pick and entry, nor touch -/
namespace NistP.GoSmall.Trace.Link.Tie
open Isa NistP.GoSmall.Words
set_option maxRecDepth 100000

/-- The names of the forms in use. -/
def Usual (F : Forms) : Prop := F.name ∈ ["384", "521"] ∧ F.vec.format ∈ ["", "format", "pairing", "trioFormat"]

theorem usual : ∀ V ∈ [{}, planes false, planes true, Trace.pairs false, Trace.pairs true, trios384, trios521], Usual (forms384 V) ∧ Usual (forms521 V) := by
  simp only [List.forall_mem_cons, Usual]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> decide +kernel

theorem no_dat {n : String} {a : List Arg} {f k} (hn : n ∈ ["element384.pick", "element521.pick", ".entry", "format.entry", "pairing.entry", "trioFormat.entry", "touch"])
    (q : (Call.mk n a f k).quiet) : n ≠ "touch" ∧ ∀ h, .dat h ∉ a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Call.quiet, quietNames] at q <;>
    exact ⟨by decide, fun h m => by simpa using q _ m⟩

theorem mem_halves {l : List Arg} {a b t d} (e : halves l = [a, b, t, d]) : d ∈ l := by
  unfold halves at e; split at e
  · cases e; simp
  · subst e; simp

theorem plan_digit {c F lanes Z k P} (u : Usual F) (e : plan c F lanes Z k = some P) (t : P.rel matches .pick _ | .entry ..) :
    k.name ∈ ["element384.pick", "element521.pick", ".entry", "format.entry", "pairing.entry", "trioFormat.entry", "touch"] ∧ ∃ d ∈ k.args, small d ∧ P.ins.getLast? = some (.word d) := by
  obtain ⟨u1, u2⟩ := u
  simp only [List.mem_cons, List.not_mem_nil, or_false] at u1 u2
  unfold plan at e
  dsimp only at e
  split at e
  · simp only [vector] at e
    split at e; · cases e
    split at e
    · repeat' split at e
      all_goals first | (cases e; done) | (cases e; cases t; done)
    split at e
    · repeat' split at e
      all_goals first | (cases e; done) | (cases e; cases t; done)
    split at e
    · rename_i n
      split at e; swap; · cases e
      rename_i hh
      split at e; swap; · cases e
      rename_i g
      cases e
      refine ⟨by rw [n]; rcases u2 with v | v | v | v <;> rw [v] <;> decide, _, ?_, g.2.2.2.2.1, rfl⟩
      have := mem_halves hh
      split at this
      exacts [List.mem_of_mem_drop this, nomatch this]
    · repeat' split at e
      all_goals first | (cases e; done) | (cases e; cases t; done) | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; cases t)
  · repeat' split at e
    all_goals first | (cases e; done) | (cases e; cases t; done) | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e; casesm* ∃ _, _, _ ∧ _; subst_vars; cases t) | skip
    cases e
    rename_i a n
    exact ⟨by rw [n.1]; rcases u1 with v | v <;> rw [v] <;> decide, _, by rw [a]; simp, n.2.2.2.2.2, rfl⟩

/-- STATUS: in a quiet call of `pick` or `entry`, the digit, on which their time depends (`Time.entry`), is a number of the tree: it is the same word in all states. -/
theorem quiet_digit {c F lanes Z k P} (u : Usual F) (e : plan c F lanes Z k = some P) (t : P.rel matches .pick _ | .entry ..) (q : k.quiet) :
    ∃ i, P.ins.getLast? = some i ∧ ∀ m v m' v', i.read m v = i.read m' v' := by
  obtain ⟨n, d, hd, sm, l⟩ := plan_digit u e t
  refine ⟨_, l, fun m v m' v' => ?_⟩
  have := (no_dat (a := k.args) (f := k.first) (k := k.count) n q).2
  cases d <;> first | rfl | exact absurd hd (this _) | cases sm

/-- STATUS: a call that takes secret data and that the check on secrets lets pass is no call of `touch`, and no call of `pick` or `entry` whose digit is opaque. -/
theorem secret_stays {L : Layout} {T T' : Secrets} {k : Call} (s : T.step L k = some T') (g : k.takes T.data)
    (n : k.name ∈ ["element384.pick", "element521.pick", ".entry", "format.entry", "pairing.entry", "trioFormat.entry", "touch"]) : k.name ≠ "touch" ∧ ∀ h, .dat h ∉ k.args := by
  obtain ⟨name, args, f, c⟩ := k
  have p : (Call.mk name args f c).kind = .prim := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at n
    rcases n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Call.kind]
  have z : finishes.contains name = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at n
    rcases n with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine no_dat n (f := f) (k := c) ?_
  simp only [Secrets.step, p, g, z, Option.bind_eq_bind, Option.bind_eq_some_iff] at s
  obtain ⟨a, -, _, s, -⟩ := s
  simpa [guard] using s

/-- STATUS: in a steady tree, each call is quiet or compares with a number. -/
theorem steady_calls : ∀ {l t}, Tree.steady l t → ∀ k ∈ t.calls, k.quiet ∨ k.name = "==" ∨ k.name = "!="
  | [], .ret a _, h, k, m => .inl (List.all_eq_true.1 h k m)
  | f :: r, .fork a h (.ret b (.items 0 :: .int 1 :: _)) t, s, k, m => by
    simp only [Tree.steady, Bool.and_eq_true, List.all_eq_true] at s
    simp only [Tree.calls, List.mem_append] at m
    rcases m with (m | m) | m
    · rcases a.eq_nil_or_concat with rfl | ⟨a, x, rfl⟩
      · cases m
      · simp only [List.concat_eq_append, List.dropLast_concat, List.mem_append, List.mem_singleton] at m s
        rcases m with m | rfl
        · exact .inl (s.1.1.1 k m)
        · have := s.2
          simp only [asked, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at this
          split at this; swap; · cases this
          rename_i e; cases e
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
          exact .inr this.1.1
    · exact .inl (s.1.1.2 k m)
    · exact steady_calls s.1.2 k m

/-- STATUS: a steady tree has no call of `touch`, `readDER` or `writeDER`. -/
theorem steady_public {l t} (s : Tree.steady l t) : ∀ k ∈ t.calls, k.name ∉ ["touch", "readDER", "writeDER", "PublicKey.standardVerify", "cut", "byte"] := fun ⟨n, a, f, c⟩ m e => by
  have := steady_calls s _ m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at e
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Call.quiet, quietNames] at this

/-- STATUS: trees that give a secret digit to `pick`, at once or by way of operators or of cells, are refused; with a public digit the call passes. -/
theorem refused : let L := (forms384 {}).layout
    let pick (d : ℕ) : Call := ⟨"element384.pick", [.cell 0, .cell 6, .tab 9 0 48, .dat d], 20, 0⟩
    ¬ Tree.steady [] (.ret [pick 1] []) ∧ ¬ Tree.discreet L [1] [] (fun _ => false) (.ret [pick 1] []) ∧
    ¬ Tree.discreet L [1] [] (fun _ => false) (.ret [⟨"&", [.dat 1, .const 7], 2, 1⟩, pick 2] []) ∧
    ¬ Tree.discreet L [1] [] (fun _ => false) (.ret [⟨"element384.setWords", [.cell 12, .dat 1], 2, 0⟩, ⟨"copy", [.cells 18 6, .cells 12 6], 2, 0⟩, ⟨"element384.words", [.cell 18], 2, 1⟩, pick 2] []) ∧
    ¬ Tree.discreet L [9] [] (fun _ => false) (.ret [pick 1] []) ∧
    ¬ Tree.discreet L [1] [] (fun _ => false) (.ret [⟨"touch", [.tab 9 0 48, .items 1, .dat 1, .int 12], 2, 1⟩] []) ∧
    ¬ Tree.discreet L [1] [] (fun _ => false) (.ret [⟨"modulus.inverseGeneric", [.const params384.n, .dat 1, .int 1], 2, 1⟩] []) ∧
    Tree.discreet L [1] [] (fun _ => false) (.ret [pick 3] []) := by decide +kernel

end NistP.GoSmall.Trace.Link.Tie
