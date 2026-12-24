import NistP.Small.Rust.Taint
/-! # What the statements on time say of a machine whose status and output depend on secrets -/
namespace NistP.Small.Taint
open NistP.Edge

/-- The machine writes to its memory and its output only. -/
def Framed (X : Outside) (f : String) : Prop := ∀ args m v m', X f args m = some (v, m') → m'.size = m.size ∧ (∀ b, m.opened b = false → m'[b]? = m[b]?) ∧ (∀ b, m'.opened b = m.opened b) ∧
  ∀ b o, ¬ Inside (memory args) b o → ¬ Inside (output args) b o → m'.cell b o = m.cell b o
/-- What it writes depends on the objects of its arguments only. -/
def Local (X : Outside) (f : String) : Prop := ∀ args m v m' k w k', X f args m = some (v, m') → X f args k = some (w, k') →
  (∀ p ∈ places args, ∀ o, p.lo ≤ o → o < p.hi → m.cell p.blk o = k.cell p.blk o) → ∀ b o, Inside (memory args) b o ∨ Inside (output args) b o → m'.cell b o = k'.cell b o

/-- STATUS: a machine that accepts one secret and refuses another does not itself satisfy `Machine`. -/
theorem not_machine {X f opens args m k v w m' k'} (a : X f args m = some (v, m')) (b : X f args k = some (w, k')) (h : v ≠ w) : ¬ Machine X f opens :=
  fun M => h (M.same _ _ _ _ _ _ _ a b).1

/-- STATUS: made to give the status τ and, with opens, the output σ, it does. -/
theorem forced_machine {X far opens} (τ σ) (frame : Framed X far) (same : Local X far) : Machine (forced X opens τ σ) far opens := by
  have key {args m v m'} (e : forced X opens τ σ far args m = some (v, m')) : v = τ args ∧ ∃ u x, X far args m = some (u, x) ∧ m'.size = x.size ∧ (∀ b, x.opened b = false → m'[b]? = x[b]?) ∧
      ∀ b o, (opens = true → Inside (output args) b o → m'.cell b o = σ args b o) ∧ (opens = false ∨ ¬ Inside (output args) b o → m'.cell b o = x.cell b o) := by
    obtain ⟨⟨u, x⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    dsimp only at e
    split at e
    · rename_i y; cases e; exact ⟨rfl, u, _, e1, rfl, fun _ _ => rfl, fun b o => ⟨fun h => y h b o, fun _ => rfl⟩⟩
    rename_i no
    obtain ⟨p, ep, e⟩ := Option.bind_eq_some_iff.1 e
    split at e <;> cases e
    rename_i r _
    simp only [Mem.room_iff, Mem.ok_iff] at r
    refine ⟨rfl, u, x, e1, by simp, fun b c => by rw [Mem.getElem?_write]; simp [show b ≠ p.blk from fun e => by rw [e, r.2] at c; cases c], fun b o => ?_⟩
    simp only [Inside, ep, Option.some.injEq, exists_eq_left', Mem.cell_write, List.length_map, List.length_range']
    refine ⟨fun _ ⟨a, c, d⟩ => ?_, fun c => if_neg (c.elim (fun c => absurd (by simp [c]) no) (by omega))⟩
    subst a; rw [if_pos (by omega)]; simp [show o - p.lo < p.hi - p.lo by omega, c]
  refine ⟨fun _ _ _ _ e => ?_, fun args _ _ _ _ _ _ e1 e2 => ?_⟩
  · obtain ⟨-, _, _, e, a, b, c⟩ := key e
    obtain ⟨a', b', o', c'⟩ := frame _ _ _ _ e
    exact ⟨a.trans a', fun i h => (b i ((o' i).trans h)).trans (b' i h), fun i o h1 h2 => ((c i o).2 (.inr h2)).trans (c' i o h1 h2)⟩
  · obtain ⟨rfl, _, _, x1, -, -, c1⟩ := key e1
    obtain ⟨rfl, _, _, x2, -, -, c2⟩ := key e2
    have out (h : opens = true) b o i := ((c1 b o).1 h i).trans ((c2 b o).1 h i).symm
    refine ⟨rfl, fun h b o i => ?_, out⟩
    by_cases c : opens = false ∨ ¬ Inside (output args) b o
    · rw [(c1 b o).2 c, (c2 b o).2 c]; exact same _ _ _ _ _ _ _ x1 x2 h b o i
    · exact out (by simpa using (not_or.1 c).1) b o (by simpa using (not_or.1 c).2)

/-- STATUS: as `erased`, and the two calls leave the same bytes from first on: what a call leaves follows from the bytes seen and from the statuses and open outputs of its runs. -/
theorem erased_left {P X far f nIn nOut first seen opens} (τ σ) (A : ∀ Y, Machine Y far opens → Alike P Y f nIn nOut first seen) (frame : Framed X far) (same : Local X far)
    {m k v w m' k' s t} (lm : P.Loaded m) (lk : P.Loaded k) (sm : m.size = P.data.length + 2) (sk : k.size = P.data.length + 2)
    (agree : ∀ o < nIn, seen o = true → m.cell P.data.length o = k.cell P.data.length o)
    (real : Runs P (only X opens τ σ) f (arguments P nIn nOut) m v m' s) (made : Runs P (forced X opens τ σ) f (arguments P nIn nOut) k w k' t) :
    s = t ∧ ∀ o, first ≤ o → o < nOut → m'.cell (P.data.length + 1) o = k'.cell (P.data.length + 1) o :=
  A _ (forced_machine τ σ frame same) _ _ _ _ _ _ _ _ lm lk sm sk agree (wider (fun g a m r e => by
    simp only [only, Option.filter_eq_some_iff, decide_eq_true_eq] at e
    simp only [forced, e.1, Option.bind_some, if_pos e.2.2, ← e.2.1]) real) made

/-- STATUS: where the output counts as secret, two calls look alike under the machine itself if its runs give the statuses τ, whatever their outputs. -/
theorem by_status {P X far f nIn nOut first seen} (τ σ) (A : ∀ Y, Machine Y far false → Alike P Y f nIn nOut first seen) (frame : Framed X far) (same : Local X far) :
    Alike P (only X false τ σ) f nIn nOut first seen ∧ ∀ g args m m', X g args m = some (τ args, m') → only X false τ σ g args m = some (τ args, m') :=
  ⟨A _ (declassified false τ σ (fun a m v m' e => let h := frame a m v m' e; ⟨h.1, h.2.1, h.2.2.2⟩) same), fun g a m m' e => by simp [only, e]⟩

/-- A machine that refuses if the first byte of its first input is zero. -/
def picky : Outside := fun f args m => if (args[3]?.bind Val.place).any (fun p => m.cell p.blk p.off == .byte 0) then (blank f args m).map fun r => (.int 1, r.2) else blank f args m

/-- STATUS: the premises of `erased`, `erased_left` and `by_status` hold together for a machine whose status depends on a secret, which is no `Machine`. -/
theorem picky_meets (f opens) : Framed picky f ∧ Local picky f ∧ ¬ Machine picky f opens := by
  have key {args m v m'} (e : picky f args m = some (v, m')) : ∃ w, blank f args m = some (w, m') := by
    unfold picky at e
    split at e
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
      obtain ⟨r, e, -, rfl⟩ := e; exact ⟨r.1, e⟩
    · exact ⟨_, e⟩
  refine ⟨fun args m v m' e => ?_, fun args m _ _ k _ _ a b => ?_, ?_⟩
  · obtain ⟨w, z⟩ := key e
    have h := (blank_machine f false).frame _ _ _ _ z
    refine ⟨h.1, h.2.1, fun b => ?_, h.2.2⟩
    simp only [blank, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq] at z
    obtain ⟨_, ⟨k, e1, e2⟩, -, rfl⟩ := z
    exact ((zero_key e2).2.1 b).trans ((zero_key e1).2.1 b)
  · obtain ⟨_, y⟩ := key a
    obtain ⟨_, z⟩ := key b
    exact ((blank_machine f false).same _ _ _ _ _ _ _ y z).2.1
  · exact not_machine (args := [.int 0, .int 0, .int 0, .ptr ⟨0, 0, 1, 0⟩, .int 0, .int 0]) (m := #[⟨#[.byte 0], true, 8, none⟩]) (k := #[⟨#[.byte 1], true, 8, none⟩])
      (v := .int 1) (w := .int 0) (m' := #[⟨#[.byte 0], true, 8, none⟩]) (k' := #[⟨#[.byte 1], true, 8, none⟩]) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide)

end NistP.Small.Taint
