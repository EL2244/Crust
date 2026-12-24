import SigningProofs.AuthorityProofs
/-! Mutants of the authority object (T = 2, four places; keys 1, 2, 3 shut; 4, 5, 7 the thief's) and an all-on Run of three clauses. -/
namespace EitherOrderSigning.FreeLink
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List Toy REither
abbrev G0 := G []
variable (o : List REither)
def acc (th sp : Nat) (ks : List Nat) : Acc Term := ⟨th, sp, ks.map (pw E G0), .adv 9, (ks.filter (· ≤ 3)).map fun k => (ak E G0 k, E.uw k)⟩
def cel (a : Acc Term) (ax : Bool) (lo hi c : Nat) : Open Term :=
  ⟨.adv c, hs E (alC E G0 (.adv c) lo hi), .adv (50 + c), [1, 2].map fun b => hs E (owC (side E ax (a.au E G0 o)) (.adv b)), [.adv 1, .adv 2]⟩
/-- account, side, range and rows (key, place) of a cell -/
abbrev Sp := Acc Term × Bool × Nat × Nat × List (Nat × Nat)
def cels (l : List Sp) : List (Open Term) := l.zipIdx.map fun y => cel o y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 y.2
def kw0 (w : Lw E) : Lw E := { w with kw := h 199 (w.kds E G0) }
def wt (l : List Sp) (j : Nat) : Lw E := let d : Sp := (acc 0 0 [], false, 0, 0, []); let y := l.getD j d; let a := y.1
  let i := (if j = 0 then l.length else j) - 1; let c k := (cels o l).getD k (cel o a false 0 0 0); let ks n := y.2.2.2.2.getD n (7, 0)
  kw0 ⟨(c i).word E, (c j).word E, .nil, j, y.2.2.1, y.2.2.2.1, a.th, a.sp, c j, c i, AppendTrees.root (nd E.o TermJoins.pn) (z E) 2 a.ks, a.xw, .adv 1,
    if j = y.2.2.1 then a.au E G0 o else side E (l.getD i d).2.1 ((l.getD i d).1.au E G0 o), y.2.1, fun n => row [] ⟨0, a.ks, .nil⟩ (ks n), fun n => E.t (ks n).1⟩
def rw' (w : Lw E) : Rw E := ⟨w.kds E G0, w.vk, fun n => neg (w.vk n)⟩
def pr (l : List Sp) (a : Acc Term) (i lo hi j n : Nat) (ax : Bool) : RowPress E :=
  ⟨{ press [] i ⟨0, [], .nil⟩ 0 (cels o l) lo hi n with au := a.au E G0 o }, j, ax, (a.auC E G0 o).2⟩
/-- gL changes L's witnesses, gK the witness that the body's kw comes from, gR the one that R reads -/
def run (l : List Sp) (a : Acc Term) (hist : List (RowPress E) := []) (gL gK gR : Lw E → Lw E := id) (g : Rw E → Rw E := id) : RunEither E :=
  ⟨hist, [1, 2, 3], [a], head 0 (cels o l), fun j => (gK (wt o l j)).kw, fun j => gL (wt o l j),
    fun j => g (rw' (gR (wt o l j))), fun _ _ => some (), h 199⟩
def s1 := acc 1 0 [1]
def one : List Sp := [(s1, false, 0, 1, [(1, 0)])]
def k70 (w : Lw E) : Lw E := kw0 { w with vk := fun _ => 70 }
def two' (a : Acc Term) (r0 r1 : List (Nat × Nat)) : List Sp := [(a, true, 0, 2, r0), (a, false, 0, 2, r1)]
def runMut : REither → List REither → RunEither E
  | dl_kw, o => run o one s1 [] id k70 k70
  | kw, o => run o one s1 [] (fun w => { w with kw := (k70 w).kw }) k70 k70
  | r_kw, o => run o one s1 [] id id k70
  | r_kd, o => run o one s1 [] id id id fun r => { r with vk := fun _ => 70, r := fun _ => neg 70 }
  | au_tw, o => run o [(acc 1 2 [4, 2], false, 0, 1, [(4, 0)])] (acc 1 2 [4, 2]) [] fun w => { w with sp := 1 }
  | on_ax, o => run o [(acc 2 3 [4, 5, 3], false, 0, 1, [(4, 0), (5, 1)])] (acc 2 3 [4, 5, 3])
  | at_g, o => run o (two' (acc 2 3 [4, 5, 3]) [(4, 0), (5, 1)] [(4, 0)]) (acc 2 3 [4, 5, 3])
  | later, o => run o (two' (acc 2 3 [4, 5, 3]) [(4, 0), (5, 1)] []) (acc 2 3 [4, 5, 3])
  | p_ax, o => run o [(acc 1 0 [5], false, 0, 2, [(5, 0)]), (s1, false, 0, 2, [])] s1
  | d_au, o => let a := acc 2 3 [1, 4, 5]; let l := two' a [(1, 0), (4, 1)] [(5, 2)]; let p := pr o l a 1 0 2 0 0 false
      run o l a [{ p with y := { p.y with au := side E true p.y.au } }]
  | d_row, o => let l := [(s1, false, 0, 1, [(1, 0)]), (s1, false, 1, 2, [(1, 0)])]; run o l s1 [pr o l s1 1 0 1 0 0 false, pr o l s1 1 0 1 1 0 false]
  | base, o => let a := acc 2 3 [1, 2, 3]; let l := two' a [(1, 0), (2, 1)] [(3, 2)]
      run o l a [pr o l a 1 0 2 0 0 true, pr o l a 2 0 2 0 1 true, pr o l a 3 0 2 1 0 false]
variable (x : RunEither E)
instance : Decidable (x.Accept E G0 o) := inferInstanceAs (Decidable (∀ j < _, _))
instance (a m lo hi) : Decidable (x.Met E G0 o a m lo hi) := inferInstanceAs (Decidable (_ ≤ _))
def a0 : Acc Term := x.accts.headD s1
def last : Nat := x.c E - 1
def Ok0 : Prop := (0 < x.c E ∧ x.c E ≤ 9) ∧ (x.accts.length = 1 ∧ (a0 x).th < 9 ∧ (a0 x).sp < 9) ∧ (∀ y ∈ x.hist, y.y.hd.As = x.b.As) ∧
  x.b.As.getD (last x) (z E) = (x.l (last x)).cur.word E ∧ hs E (owC ((a0 x).au E G0 o) (.adv 1)) ∈ (x.l (last x)).cur.os
instance : Decidable (Ok0 o x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
theorem ok0 {o x} (h : Ok0 o x) (inj : ∀ {a b}, x.kt a = x.kt b → a = b) (D K) : x.Clean E G0 o D K ∧ x.Holds E G0 o (last x) (x.l (last x)).cur (a0 x) (.adv 1) := by
  obtain ⟨a, ⟨b, c⟩, d, e⟩ := h
  obtain ⟨u, q⟩ := length_eq_one_iff.1 b
  simp only [a0, q, headD_cons] at c e ⊢
  exact ⟨⟨⟨rfl, rfl⟩, num, enc, ⟨Nat.two_pos, Nat.two_pos⟩, ⟨by omega, fun v m => by rw [q, mem_singleton] at m; subst m; omega⟩, nc _, nk _,
    fun _ _ => inj⟩,
    by unfold last; omega, q ▸ .head _, e.1, e.2⟩
def Frg : Prop := ∃ j < x.c E, ∃ n < 2, ∃ i ∈ x.shut, (∀ y ∈ x.hist, y.y.i = i → y.called E G0 o → y.mu E G0 ≠ x.mu E G0 j n) ∧
  E.f (((x.r j).r n).2 - E.cX () (((x.l j).row n).x - E.low (E.t i))) - E.cY () (E.t i) = E.rep ((x.r j).r n).1
instance : Decidable (Frg o x) := inferInstanceAs (Decidable (∃ j < _, _))
def App : Prop := ({ x with hist := [] } : RunEither E).Met E G0 o (a0 x) x.b.m 0 0 ∨
  ∃ y ∈ x.hist, y.y.lo ≤ last x ∧ last x < y.y.lo + y.y.cells.length ∧ x.Met E G0 o (a0 x) x.b.m y.y.lo (y.y.lo + y.y.cells.length)
instance : Decidable (App o x) := inferInstanceAs (Decidable (_ ∨ _))
theorem app {o x} (f : x.Approved E G0 o (last x) (a0 x)) : App o x := by
  obtain ⟨lo, hi, p, q, m⟩ := f
  by_cases e : ∃ y ∈ x.hist, y.y.log E = ((a0 x).au E G0 o, x.b.m, lo, hi)
  · obtain ⟨y, my, e⟩ := e
    simp only [Pz.log, Prod.mk.injEq] at e
    exact .inr ⟨y, my, by rw [e.2.2.2, e.2.2.1]; exact ⟨p, q, m⟩⟩
  · refine .inl (Nat.le_trans m (Nat.le_of_eq (congrArg length (filter_congr fun k _ => ?_))))
    simp only [RunEither.good]; congr 1
    simp only [RunEither.pressed, any_nil, Bool.and_false, any_eq_false.2 fun _ _ => Bool.false_ne_true, any_eq_false, Bool.and_eq_true,
      any_eq_true, beq_iff_eq, not_and]
    exact fun _ _ _ ⟨y, my, _, g⟩ => e ⟨y, my, g⟩
theorem kt_inj (r o) {a b} (e : (runMut r o).kt a = (runMut r o).kt b) : a = b := by
  cases r <;> (injection e with _ e; exact ofList_inj e)
theorem authEither_mut : ∀ r ∈ [dl_kw, kw, r_kw, r_kd, au_tw, on_ax, at_g, later, p_ax, d_au, d_row], ¬ AuthEither [r] := fun r m A => by
  obtain ⟨a, b, c, d⟩ : Ok0 [r] (runMut r [r]) ∧ (runMut r [r]).Accept E G0 [r] ∧ ¬ Frg [r] (runMut r [r]) ∧ ¬ App [r] (runMut r [r]) := by
    clear A; revert r; decide +kernel
  exact (A _ E G0 _ _ _ _ _ (fun y m _ => a.2.2.1 y m) (ok0 a (kt_inj _ _) _ _).1 b (ok0 a (kt_inj _ _) [] []).2).elim (fun ⟨j, p, n, q, i, s, t, _, _, u, _⟩ => c ⟨j, p, n, q, i, s, t, u⟩) fun f => d (app f)
/-- all rules on: three clauses over two cells (ax, then au) pass, forge nothing and are approved -/
theorem satEither : Ok0 [] (runMut base []) ∧ (runMut base []).Accept E G0 [] ∧ ¬ Frg [] (runMut base []) ∧ App [] (runMut base []) := by decide +kernel
/-- and the recursive design's object: a 2-of-3 list (sp = 0, th <= T) over two cells -/
def lst : RunEither E := let a := acc 2 0 [1, 2, 3]; let l : List Sp := [(a, false, 0, 2, [(1, 0), (3, 2)]), (a, false, 0, 2, [])]
  run [] l a [pr [] l a 1 0 2 0 0 false, pr [] l a 3 0 2 0 1 false]
theorem sat_list : Ok0 [] lst ∧ lst.Accept E G0 [] ∧ ¬ Frg [] lst ∧ App [] lst := by decide +kernel
end EitherOrderSigning.FreeLink
#print axioms EitherOrderSigning.FreeLink.sat_list
#print axioms EitherOrderSigning.FreeLink.authEither_mut
#print axioms EitherOrderSigning.FreeLink.satEither
