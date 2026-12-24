import Witness.Claims.Seeds
import Witness.Claims.Terms
import Witness.Claims.Consistent
import Proof.Twin.Sponge
/-!
# A leak that is a function of the allowed leakage under each round function

The contract shows the image of a secret bit under the permutation, and the function branches on the bit.
-/
namespace PQ.Tells
open NistP.Edge Spec Spec.Keccak PQ.Top
open Terms (constant)

def image [Perm] (b : Byte) : Byte := byte (permute (lanes [b])) 0

def imaged [Perm] (h : Option (List Hash)) : Meaning where
  sig := { a64 := false, params := [.input 1], status := true }
  pre i := (i = [[0]] ∨ i = [[1]]) ∧ image 0 ≠ image 1
  post _ o := little o.getLast! = 1
  shows i := [[image i[0]![0]!]]
  hashes _ := h

def only (μ : Perm → Meaning) (π : Perm) (f : String) (ν : Meaning) : Prop := f = "fastpq_f" ∧ ν = μ π
def one (body : Code) : Program := ⟨[("fastpq_f", ⟨1, 1, body⟩)], []⟩
def branching : Code := first 0 0 (.ret (.num 1)) (.ret (.num 1))

def trace (args : List Val) (b : Bool) : List Event :=
  .turn b :: (match args with | [.ptr p] => [.touch p.blk p.off 1] | _ => []) ++ [.call "fastpq_f" []]

variable {P : Program} {h : Option (List Hash)}

theorem serves [Perm] (e : P.funcs.lookup "fastpq_f" = some ⟨1, 1, branching⟩) {g} (like : Like (imaged h).sig g) (X Λ) :
    ServesWith P X Λ "fastpq_f" { imaged h with sig := g } fun _ a s l => l = trace a (s = [[image 1]]) := by
  obtain ⟨_, ps, _, _, _⟩ := g
  obtain ⟨rfl, len, same⟩ := like
  obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 len
  cases (same _ (.head _) : q = .input 1)
  rintro m args ins - ⟨len, l, ar, ok, -⟩ - cl pre
  match args, len, ar with
  | [.int _], _, ar | [.fn _], _, ar | [.unset], _, ar => cases ar
  | [.ptr p], _, ar =>
    cases ar
    obtain ⟨x, rfl, t⟩ : ∃ x : Byte, ins = [[x]] ∧ x.toNat.testBit 0 = decide ([[image x]] = [[image 1]]) := by
      rcases pre.1 with rfl | rfl
      · exact ⟨_, rfl, by simpa using pre.2⟩
      · exact ⟨_, rfl, by simp⟩
    have c : m.cell p.blk (p.off + 0) = .byte ⟨x⟩ := (List.cons.inj (List.cons.inj cl).1).1
    have back {v} : Ev P X Λ (.code (.ret (.num 1))) v m (.error (.ret (.int 1))) v m [] :=
      .op (e := .error _) (l1 := []) (l2 := []) rfl (.cons (l1 := []) (l2 := []) (.op (e := .ok _) (l1 := []) (l2 := []) rfl .nil rfl) .nil) rfl
    refine ⟨.int 1, m, _, ?_, rfl, .inl ⟨[word 1], (by decide : little (word 1) = 1), rfl, 1, by decide, rfl⟩, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩
    have run := Ev.inside (v := #[]) (args := [.ptr p]) e rfl (Nat.le_refl _)
      (.ite (bit_runs rfl (ok _ (.head _)).1 c) (truth_bit _) (by rw [ite_self]; exact back)) rfl
    rw [Mem.shrink_size] at run
    exact t ▸ run

/-- Under each round function the trace is a function of the leakage. -/
theorem steady [Perm] {g} (like : Like (imaged h).sig g) (X Λ) : Steady (one branching) X Λ "fastpq_f" { imaged h with sig := g } :=
  ⟨_, serves rfl like X Λ⟩

theorem linked : Port.Linked (one branching) (only (@imaged · h) real) := by
  rintro X Λ - _ _ ⟨rfl, rfl⟩ g like; exact @steady _ real g like X Λ

/-! ## Two round functions with the same listed hashes -/

def ones : Keccak.State := .replicate 25 1

@[reducible] def adding (c : Lane) : Perm :=
  rounds (fun a => if a.getD 16 0 = 0 then (a.getD 0 0 ^^^ c) :: .replicate 24 0 else ones) fun a => by split <;> rfl

theorem states_adding (c) : @Hash.states (adding c) (136, 6, []) = fun _ => ones := funext fun n => by
  induction n with
  | zero =>
    simp only [Hash.states, Nat.repeat, absorb, show (pad 136 6 []).length / 136 = 1 by decide +kernel, List.range_one, List.foldl, absorbBlock,
      permute_rounds]
    exact ite_eq_right (by decide +kernel)
  | succ n i => exact (congrArg (@permute (adding c)) i).trans ((permute_rounds ..).trans (ite_eq_right (by decide)))

theorem unclaimed (hh : h = some [] ∨ h = some [(136, 6, [])]) (t : Tells P "fastpq_f" 0 0) : ¬Claimed P (only (@imaged · h)) := fun c =>
  have s (k : Lane) (hk : @image (adding k) 0 ≠ @image (adding k) 1) {i} (hi : i = [[0]] ∨ i = [[1]]) : Succeeds (@imaged (adding k) h) i :=
    ⟨⟨hi, hk⟩, id, fun _ _ p _ z => nomatch p.symm.trans z⟩
  refuted (π := adding 0) (π' := adding 1) (b := [([0], false)]) (b' := [([1], false)]) c t ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl (like_refl _)
    (s 0 (by decide +kernel) (.inl rfl)) (s 1 (by decide +kernel) (.inr rfl))
    (show [[@image (adding 1) 1]] = [[@image (adding 0) 0]] by decide +kernel)
    (by rcases hh with rfl | rfl <;>
      simp only [Meaning.view, imaged, Option.elim, List.map, states_adding]) (by decide) (by decide) rfl (by decide)

/-- The two Keccak functions leave the program, and all others stay. -/
theorem kept {f} : (Port.withoutKeccak P).funcs.lookup f =
    if f = "fastpq_keccak_one136_portable" ∨ f = "fastpq_keccak_one168_portable" then none else P.funcs.lookup f := by
  obtain ⟨l, _⟩ := P
  induction l with
  | nil => simp [Port.withoutKeccak]
  | cons a l i =>
    obtain ⟨g, F⟩ := a
    simp only [Port.withoutKeccak, Port.keccak, List.filter_cons] at i ⊢
    by_cases e : f = g <;> split <;> simp_all [List.lookup_cons] <;> grind

theorem unproved (hh : h = some [] ∨ h = some [(136, 6, [])]) (e : P.funcs.lookup "fastpq_f" = some ⟨1, 1, branching⟩) (a64 asm) :
    ¬Build.Proved ⟨a64, asm, P⟩ (only (@imaged · h)) ∧ ¬Port.Proved P (only (@imaged · h)) :=
  ⟨fun k => unclaimed hh (first_tells ((lookup_linked (by decide +kernel)).trans e)) (claimed k),
    fun k => unclaimed hh (first_tells (kept.trans ((ite_eq_right (by decide)).trans e))) (claimed_portable k)⟩

/-! ## The same function under a contract that shows the round function -/

theorem blind (e : P.funcs.lookup "fastpq_f" = some ⟨1, 1, branching⟩) (R) : Blind P R (only (@imaged · none)) :=
  ⟨fun _ _ _ a s v => trace a (v.elim (fun π => s = [[@image π 1]]) fun _ => false), by
    rintro π X Λ - _ _ ⟨rfl, rfl⟩ g like; exact serves e like X Λ⟩

def comparing : Routines := ⟨Port.compares, fun _ _ _ _ => False, nofun⟩

theorem proved (a64) : Build.Proved ⟨a64, [], one branching⟩ (only (@imaged · none)) ∧ Port.Proved (one branching) (only (@imaged · none)) :=
  have e (π) : comparing.at π = Port.compares := by funext f μ; simp [Routines.at, comparing]
  ⟨⟨fun _ => True, fun _ _ => True, comparing, fun _ _ k => .inr (.inl (e _ ▸ k :)), fun _ m => (nomatch (by decide +kernel : Top.called (one branching) = []) ▸ m), fun _ => e _ ▸ Port.compared, blind (by rfl) _⟩,
    linked, comparing, rfl, nofun, fun _ => e _ ▸ Port.compared, blind (by rfl) _⟩

/-! ## Contracts that only some round functions allow -/

def zeroing (l : List Span) (p : List Bytes → Prop) : Meaning where
  sig := { a64 := false, params := [.buffer 8 1 [] l [] false] }
  pre _ := True
  post _ := p

/-- One word is a lane of the round of zero, and it is zero. -/
def twice : Routines where
  plain _ _ := False
  hashing _ μ n l := μ = zeroing [(0, 8), (0, 8)] (fun _ => True) ∧ n = 0 ∧ l = [(.round .zero 0, 0), (.zero, 0)]
  small := by rintro _ _ _ _ ⟨rfl, -, rfl⟩; exact ⟨by decide, nofun, by decide⟩

theorem fragile : Consistent (twice.at real) ∧ ¬Consistent (twice.at (constant 1)) := by
  refine ⟨⟨?_, ?_⟩, Choice.unmet (f := "") (.inr ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩) (c := [blank 8]) (ins := [])
    ⟨⟨by decide, rfl, plain_blank _⟩, trivial⟩ rfl (fun _ => trivial) fun m args v _ o ⟨_, e⟩ k => ?_⟩
  · rintro _ _ _ _ _ _ (⟨⟨⟩⟩ | ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩) (⟨⟨⟩⟩ | ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩) - -; rfl
  · obtain ⟨-, X, Λ, k⟩ := obeyed (R := fun _ μ => μ = zeroing [(0, 8)] (· = [zeros 8])) (fun _ _ e => e ▸ ⟨fun _ _ _ => ⟨_, rfl, rfl⟩, rfl⟩)
      fun _ _ _ _ _ _ a b _ _ => a.trans b.symm
    refine ⟨X, Λ, ?_⟩
    rintro f _ (⟨⟨⟩⟩ | ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩)
    have shape {m args} (h : (zeroing [(0, 8), (0, 8)] fun _ => True).sig.Fits m args true) : ∃ p, args = [.ptr p] :=
      match args, h with
      | [.ptr p], _ => ⟨p, rfl⟩
      | [.int _], ⟨_, _, e, _⟩ | [.fn _], ⟨_, _, e, _⟩ | [.unset], ⟨_, _, e, _⟩ => nomatch e
    refine ⟨fun m args fits i pre => ?_, fun m args s fits => ?_⟩ <;> obtain ⟨p, rfl⟩ := shape fits
    · obtain ⟨i, _, v, m', a, b, rfl, c, d, e, g, w⟩ := (k f _ rfl).1 m _ fits i pre
      refine ⟨i, [zeros 8, zeros 8], v, m', a, b, ⟨trivial, ?_⟩, congrArg (fun l => l ++ l) c, d, e, g, fun b o => (w b o).imp_right (.imp_left ?_)⟩
      · show _ = cut [8, 8] [(@Perm.round real zero 0).getD 0 0, zero.getD 0 0]
        rw [Twin.real_round]; decide +kernel
      · rintro ⟨_, _, _, _, _, _, _, s, x, y, r⟩
        cases List.mem_singleton.1 x; cases List.mem_singleton.1 y
        exact ⟨_, _, _, _, _, _, _, _, .head _, .head _, r⟩
    · exact (k f _ rfl).2 m _ s fits
  · obtain rfl : o = [word 1, word 0] := e.trans (show cut [8, 8] [1, 0] = _ by decide +kernel)
    match args, k with
    | .ptr _ :: _, k => exact absurd (cells_inj ((List.cons.inj k).1.symm.trans (List.cons.inj (List.cons.inj k).2).1)) (by decide)
    | [], k | .int _ :: _, k | .fn _ :: _, k | .unset :: _, k => cases k

/-! ## The linked program -/

theorem real_differ : @image real 0 ≠ @image real 1 := by rw [Twin.real_eq]; decide +kernel

theorem valid (P : Program) (x : Byte) : let (m, a, g) := (memory P [([x], false)], pointers P [([x], false)], (@imaged real h).sig)
    P.Loaded m ∧ g.Fits m a ∧ g.Plain m a ∧ g.inCells m a = [[x]].map cells := called rfl

/-- Without the image as leakage, the branch is refused. -/
theorem leaking : ¬Port.Linked (one branching) (only (fun π => { @imaged π none with shows := fun _ => [] }) real) := fun k => by
  obtain ⟨-, X, Λ, o⟩ := Port.compared
  obtain ⟨T, s⟩ := k X Λ o _ _ ⟨rfl, rfl⟩ _ (like_refl _)
  have run (x : Byte) (hx : [[x]] = [[0]] ∨ [[x]] = [[1]]) :
      T 1 (pointers (one branching) [([0], false)]) [] = trace (pointers (one branching) [([0], false)]) ([[@image real x]] = [[@image real 1]]) := by
    obtain ⟨a, b, c, d⟩ := valid (h := none) (one branching) x
    obtain ⟨_, _, _, r, rfl, -⟩ := s _ _ _ a b c d ⟨hx, real_differ⟩
    obtain ⟨_, _, _, r', rfl, -⟩ := @serves _ none real rfl _ (like_refl _) X Λ _ _ _ a b c d ⟨hx, real_differ⟩
    exact (r.det r').2.2.2
  exact real_differ <| by simpa [trace] using (run 0 (.inl rfl)).symm.trans (run 1 (.inr rfl))

/-- No function but `memcmp` is left outside. -/
theorem unresolved {g} (n : g ≠ "memcmp") (n' : g ≠ "fastpq_f") : ¬Port.Linked (one (calling g [])) (only (@imaged · h) real) := fun k => by
  obtain ⟨X, Λ, s, no⟩ := k.served
  obtain ⟨a, b, c, d⟩ := valid (h := h) (one (calling g [])) 0
  obtain ⟨_, _, _, r, -⟩ := s _ _ ⟨rfl, rfl⟩ _ (like_refl _) _ _ _ a b c d ⟨.inl rfl, real_differ⟩
  obtain ⟨_, _, _, _, _, -, -, r, -⟩ := inside_inv (by rfl) r
  have fn {v m} : Ev (one (calling g [])) X Λ (.code (.fn g)) v m (.ok [.fn g]) v m [] := Ev.op (e := .ok _) (l1 := []) (l2 := []) rfl .nil rfl
  cases r with
  | call p _ _ _ r =>
    cases (fn.det p).1
    cases r with
    | outside _ x => cases (no g n _ _).symm.trans x
    | inside x => simp [one, List.lookup, beq_false_of_ne n'] at x
  | callJump _ q => cases q
  | op o | opJump o => cases o
  | jump c p => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; cases (fn.det p).1

/-- The contracts under `Port.Proved` are those of `memcmp` and of the two Keccak functions, which satisfy them without failing. -/
theorem routines {api} (k : Port.Proved P api) : ∃ R : Routines, Blind (Port.withoutKeccak P) R.at api ∧ ∀ f μ, R.at real f μ →
    Port.compares f μ ∨ "fastpq_keccak_one".toList <+: f.toList ∧ (∀ i, ¬μ.fails i) ∧ ∀ X Λ, Steady P X Λ f μ :=
  let ⟨_, R, e, k, _, b⟩ := k
  ⟨R, b, fun f _ r => r.imp (e ▸ ·) fun ⟨μ, n, l, r, e⟩ =>
    e ▸ ⟨(by decide +kernel : ∀ f ∈ Port.keccak, _ <+: f.toList) f (k f μ n l r).1, (k f μ n l r).2⟩⟩

end PQ.Tells
