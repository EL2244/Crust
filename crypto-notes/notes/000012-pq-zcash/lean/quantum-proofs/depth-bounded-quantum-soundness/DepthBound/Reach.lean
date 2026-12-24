import DepthBound.Game
/-! The predicates of Section A.4, what a walk depends on, and Lemma 7. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y Last Wit : Type} {h R : ℕ} [Fintype Pos] [Fintype X] [Fintype Y] [Nonempty Y]
  (F : Format Pos X Sym Dg Y h R) (B : ∀ r, F.Pre r → Finset Y) (N : X → Pos → Dg → Prop)
  (Φ : (X → Prop) → Prop)

/-- Two entries have one position and one digest. -/
def CL (Γ : DB X Y) : Prop :=
  ∃ x x' y y', x ≠ x' ∧ F.pos x = F.pos x' ∧ Γ x = some y ∧ Γ x' = some y' ∧ F.dig y = F.dig y'
/-- The input z at e r has a lucky challenge, and the inputs of its walk pass the filter Φ. -/
def lucky (r : Fin (R + 1)) (z : X) (Γ : DB X Y) : Prop := F.pos z = F.e r ∧ F.Complete N Γ z ∧
  Φ (F.Reach N Γ z) ∧ ∃ y, Γ z = some y ∧ y ∈ B r (F.pre r (F.syms N Γ z) (F.chals N Γ z (Classical.arbitrary Y)))
def G (r : Fin (R + 1)) (Γ : DB X Y) : Prop := ∃ z, lucky F B N Φ r z Γ
def Bad (Γ : DB X Y) : Prop := CL F Γ ∨ ∃ r, G F B N Φ r Γ
/-- The number of entries outside A, and of those at position a. -/
def ent (A : Finset X) (Γ : DB X Y) : ℕ := (univ.filter fun x => x ∉ A ∧ Γ x ≠ none).card
def entAt (a : Pos) (A : Finset X) (Γ : DB X Y) : ℕ := (univ.filter fun x => x ∉ A ∧ Γ x ≠ none ∧ F.pos x = a).card
/-- The number of positions of class j. -/
def Ncls (j : Fin h) : ℕ := (univ.filter fun b => F.cls b = j).card
/-- The walks from z in Γ and Γ' reach the same inputs, with the same values below z. -/
def Same (z : X) (Γ Γ' : DB X Y) : Prop :=
  (∀ x, F.Reach N Γ z x ↔ F.Reach N Γ' z x) ∧ ∀ x, F.Reach N Γ z x → x ≠ z → Γ x = Γ' x

/-- What the proofs use of the rule N. -/
structure Links : Prop where
  lt : ∀ {x b v}, N x b v → F.cls b < F.cls (F.pos x)
  fn : ∀ {x b v v'}, N x b v → N x b v' → v = v'
  one : ∀ {Γ z w w' b v v'}, F.Reach N Γ z w → F.Reach N Γ z w' → N w b v → N w' b v' →
    (∀ x x', F.cls b < F.cls (F.pos x) → F.Reach N Γ z x → F.Reach N Γ z x' → F.pos x = F.pos x' → x = x') →
    F.pos w = F.pos w'
  up : ∀ {x c v}, c ∈ F.chain → N x c v → F.pos x ∈ F.chain
  below : ∀ {x b v}, N x b v → ∀ r, F.Below b (F.e r) → b = F.e r ∨ F.Below (F.pos x) (F.e r)

variable {F B}
/-- What the proofs use of an accepting record. -/
structure Opens (P : Iop F Last Wit) (π : Record Pos X Y Last) : Prop where
  chal : ∀ r, F.e r ∈ π.I
  chain : ∀ a ∈ π.I, ∀ c ∈ F.chain, ∀ v, N (π.x a) c v → c ∈ π.I
  stmt : F.stmt ⊆ π.I
  tag : ∀ a ∈ π.I, F.pos (π.x a) = a
  link : ∀ b ∈ π.I, b ≠ F.root → ∃ a ∈ π.I, N (π.x a) b (F.dig (π.y b))
  acc : ∀ f, (∀ a ∈ π.I, f a = F.dat (π.x a)) → P.acc f (fun r => π.y (F.e r)) π.last

variable {N Φ}
section plain
omit [Fintype Pos] [Fintype X] [Fintype Y] [Nonempty Y]
variable {Γ Γ' : DB X Y} {z x x' : X}

theorem up_lt {a b : Pos} (k : Relation.TransGen (fun b a => b ≠ F.root ∧ F.par b = a) b a) : F.cls b < F.cls a := by
  induction k with
  | single k => exact k.2 ▸ F.cls_lt _ k.1
  | tail _ k ih => exact ih.trans (k.2 ▸ F.cls_lt _ k.1)
theorem e_cls_lt {r r' : Fin (R + 1)} (k : r < r') : F.cls (F.e r) < F.cls (F.e r') := up_lt (F.e_lt r r' k)
theorem zero_below (r : Fin (R + 1)) : F.Below (F.e 0) (F.e r) := (Fin.eq_zero_or_eq_succ r).elim (fun e => e ▸ .refl)
  fun ⟨j, e⟩ => (F.e_lt 0 r (e ▸ Fin.succ_pos j)).to_reflTransGen
theorem below_cases {a b : Pos} (k : F.Below b a) : b = a ∨ (b ≠ F.root ∧ F.Below (F.par b) a) := by
  rcases Relation.ReflTransGen.cases_head k with e | ⟨c, k1, k2⟩
  exacts [Or.inl e, Or.inr ⟨k1.1, k1.2 ▸ k2⟩]

theorem links_plain : Links F F.Names where
  lt k := k.2.1 ▸ F.cls_lt _ k.1
  fn k k' := k.2.2.symm.trans k'.2.2
  one _ _ k k' _ := k.2.1.symm.trans k'.2.1
  up c k := k.2.1 ▸ F.chain_up _ c k.1
  below k _ b := (below_cases b).imp_right fun o => k.2.1 ▸ o.2
theorem Iop.Accepting.opens {P : Iop F Last Wit} {π : Record Pos X Y Last} (a : P.Accepting π) : Opens F.Names P π where
  chal r := a.chain (F.e_chain r)
  chain _ _ _ hc _ _ := a.chain hc
  stmt := a.stmt
  tag := a.tag
  link b hb o := ⟨_, a.up b hb o, o, (a.tag _ (a.up b hb o)).symm, (a.dig b hb o).symm⟩
  acc := a.acc

theorem reach_cases (k : F.Reach N Γ z x) :
    x = z ∨ ∃ x' y, F.Reach N Γ z x' ∧ Γ x = some y ∧ N x' (F.pos x) (F.dig y) := by
  cases k with
  | top => exact Or.inl rfl
  | down a b c => exact Or.inr ⟨_, _, a, b, c⟩
theorem reach_lt (lk : Links F N) (k : F.Reach N Γ z x) : x = z ∨ F.cls (F.pos x) < F.cls (F.pos z) := by
  induction k with
  | top => exact Or.inl rfl
  | down _ _ c ih => exact Or.inr (ih.elim (fun e => e ▸ lk.lt c) (lk.lt c).trans)
theorem reach_trans (k : F.Reach N Γ z x) (l : F.Reach N Γ x x') : F.Reach N Γ z x' := by
  induction l with
  | top => exact k
  | down _ b c ih => exact ih.down b c
theorem reach_congr (a : ∀ x, F.Reach N Γ z x → x ≠ z → Γ x = Γ' x) (k : F.Reach N Γ z x) : F.Reach N Γ' z x := by
  induction k with
  | top => exact .top
  | @down x' x y k b c ih =>
    by_cases o : x = z
    exacts [o ▸ .top, ih.down (a x (k.down b c) o ▸ b) c]
theorem same_of (a : ∀ x, F.Reach N Γ z x ∨ F.Reach N Γ' z x → x ≠ z → Γ x = Γ' x) : Same F N z Γ Γ' :=
  ⟨fun _ => ⟨reach_congr fun x k => a x (Or.inl k), reach_congr fun x k o => (a x (Or.inr k) o).symm⟩,
    fun x k => a x (Or.inl k)⟩
/-- The walk reads only registers of class below that of z. -/
theorem same_of_lt (lk : Links F N) (a : ∀ x, F.cls (F.pos x) < F.cls (F.pos z) → Γ x = Γ' x) : Same F N z Γ Γ' :=
  same_of fun x k o => a x (k.elim (fun k => (reach_lt lk k).resolve_left o) fun k => (reach_lt lk k).resolve_left o)
/-- Whether x is reached depends on its own register and on those of higher class. -/
theorem reach_up (lk : Links F N) (k : F.Reach N Γ z x) (a : ∀ x', F.cls (F.pos x) < F.cls (F.pos x') → Γ x' = Γ' x')
    (o : Γ x = Γ' x) : F.Reach N Γ' z x := by
  induction k with
  | top => exact .top
  | @down x' x y k b c ih => exact (ih (fun w hw => a w ((lk.lt c).trans hw)) (a _ (lk.lt c))).down (o ▸ b) c

theorem complete_plain (hz : F.pos z ∈ F.chain) : F.Complete F.Names Γ z ↔
    (∀ x x', F.Reach F.Names Γ z x → F.Reach F.Names Γ z x' → F.pos x = F.pos x' → x = x') ∧
    ∀ c ∈ F.chain, F.Below c (F.pos z) → ∃ x, F.Reach F.Names Γ z x ∧ F.pos x = c := by
  refine and_congr_right fun _ => ⟨fun k c hc b => ?_, fun k c hc x' v r nm => k c hc ?_⟩
  · induction b using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨z, .top, rfl⟩
    | head s _ ih =>
      obtain ⟨x, r, e⟩ := ih (s.2 ▸ F.chain_up _ hc s.1)
      exact k _ hc x _ r ⟨s.1, s.2.trans e.symm, rfl⟩
  · have : F.Below (F.pos x') (F.pos z) := by
      clear nm
      induction r with
      | top => exact .refl
      | down _ _ c ih => exact .head ⟨c.1, c.2.1⟩ ih
    exact .head ⟨nm.1, nm.2.1⟩ this

theorem Same.symm (s : Same F N z Γ Γ') : Same F N z Γ' Γ :=
  ⟨fun x => (s.1 x).symm, fun x k o => (s.2 x ((s.1 x).2 k) o).symm⟩
theorem Same.reach (s : Same F N z Γ Γ') : F.Reach N Γ z = F.Reach N Γ' z := funext fun x => propext (s.1 x)
theorem Same.complete (s : Same F N z Γ Γ') (c : F.Complete N Γ z) : F.Complete N Γ' z := by
  simpa only [Format.Complete, ← s.1] using c
theorem Same.asg (s : Same F N z Γ Γ') : F.asg N Γ z = F.asg N Γ' z := by
  funext b; unfold Format.asg; rw [s.reach]
theorem asg_some {b : Pos} (k : F.asg N Γ z b = some x) : F.Reach N Γ z x ∧ F.pos x = b := by
  unfold Format.asg at k
  split_ifs at k with c
  exact Option.some.inj k ▸ c.choose_spec
theorem Same.syms (s : Same F N z Γ Γ') : F.syms N Γ z = F.syms N Γ' z := by
  funext b; unfold Format.syms; rw [s.asg]
theorem Same.chals (s : Same F N z Γ Γ') (y0 : Y) : F.chals N Γ z y0 = F.chals N Γ' z y0 := by
  funext r; unfold Format.chals; rw [← s.asg]
  split_ifs with c
  · rfl
  · cases k : F.asg N Γ z (F.e r) with
    | none => rfl
    | some x =>
      have := asg_some k
      simp only [Option.bind_some, s.2 x this.1 fun e => c (by rw [← this.2, e])]

variable (lk : Links F N) (n : ¬ CL F Γ)
include lk n
/-- Without a collision no walk is ambiguous. -/
theorem unamb (k : F.Reach N Γ z x) (x' : X) (k' : F.Reach N Γ z x') (e : F.pos x = F.pos x') : x = x' := by
  suffices ∀ i x x', h - F.cls (F.pos x) = i → F.Reach N Γ z x → F.Reach N Γ z x' → F.pos x = F.pos x' → x = x' from
    this _ x x' rfl k k' e
  intro i
  refine Nat.strong_induction_on i fun i ih x x' hi k k' e => ?_
  rcases reach_cases k with o | ⟨w, y, k1, d, c⟩
  · exact o.trans ((reach_lt lk k').resolve_right (by rw [← e, o]; exact lt_irrefl _)).symm
  rcases reach_cases k' with o | ⟨w', y', k1', d', c'⟩
  · exact ((reach_lt lk k).resolve_right (by rw [e, o]; exact lt_irrefl _)).trans o.symm
  have up : ∀ a a', F.cls (F.pos x) < F.cls (F.pos a) → F.Reach N Γ z a → F.Reach N Γ z a' → F.pos a = F.pos a' → a = a' :=
    fun a a' l => ih _ (by have := (F.cls (F.pos a)).2; have : (F.cls (F.pos x) : ℕ) < F.cls (F.pos a) := l; omega) a a' rfl
  rw [← e] at c'
  obtain rfl : w = w' := up _ _ (lk.lt c) k1 k1' (lk.one k1 k1' c c' up)
  by_contra ne
  exact n ⟨x, x', y, y', ne, e, d, d', lk.fn c c'⟩
theorem asg_eq (k : F.Reach N Γ z x) : F.asg N Γ z (F.pos x) = some x := by
  unfold Format.asg
  have c : ∃ w, F.Reach N Γ z w ∧ F.pos w = F.pos x := ⟨x, k, rfl⟩
  rw [dif_pos c, unamb lk n c.choose_spec.1 x k c.choose_spec.2]
/-- The walk from an input at a challenge position is the restriction of the walk that reaches it. -/
theorem reach_restrict {r} (k : F.Reach N Γ z x) (hx : F.pos x = F.e r) (k' : F.Reach N Γ z x')
    (b : F.Below (F.pos x') (F.e r)) : F.Reach N Γ x x' := by
  induction k' with
  | top =>
    rcases reach_lt lk k with e | l
    · exact e ▸ .top
    · rw [hx] at l
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 b with e | t
      exacts [absurd l (by rw [e]; exact lt_irrefl _), absurd (up_lt t) l.not_gt]
  | @down w x' y k1 d c ih =>
    rcases lk.below c r b with o | o
    · exact unamb lk n k x' (k1.down d c) (hx.trans o.symm) ▸ .top
    · exact (ih o).down d c
theorem asg_restrict {r} (k : F.Reach N Γ z x) (hx : F.pos x = F.e r) {b : Pos} (l : F.Below b (F.e r)) :
    F.asg N Γ x b = F.asg N Γ z b := by
  by_cases c : ∃ w, F.Reach N Γ z w ∧ F.pos w = b
  · obtain ⟨w, k', rfl⟩ := c
    rw [asg_eq lk n k', asg_eq lk n (reach_restrict lk n k hx k' l)]
  · unfold Format.asg
    rw [dif_neg c, dif_neg fun ⟨w, k', e⟩ => c ⟨w, reach_trans k k', e⟩]
end plain

omit [Fintype Pos] [Fintype X] in
theorem Same.lucky {Γ Γ' : DB X Y} {z : X} {r} (s : Same F N z Γ Γ') (e : Γ z = Γ' z) (l : lucky F B N Φ r z Γ) :
    lucky F B N Φ r z Γ' := ⟨l.1, s.complete l.2.1, by rw [← e, ← s.syms, ← s.chals, ← s.reach]; exact l.2.2⟩

omit [Fintype Pos] [Fintype X] [Fintype Y] [Nonempty Y] in
/-- Without a collision, the walk from the root of a record that is in the database reads the record. -/
theorem opens_read (lk : Links F N) {P : Iop F Last Wit} {π : Record Pos X Y Last} (a : Opens N P π) {Γ : DB X Y}
    (m : ∀ a ∈ π.I, Γ (π.x a) = some (π.y a)) (n : ¬ CL F Γ) :
    (∀ b ∈ π.I, F.Reach N Γ (π.x F.root) (π.x b)) ∧ (∀ b ∈ π.I, F.asg N Γ (π.x F.root) b = some (π.x b)) ∧
      F.chals N Γ (π.x F.root) (π.y F.root) = fun r => π.y (F.e r) := by
  have eI := a.chal
  have rI : F.root ∈ π.I := F.e_last ▸ eI _
  have re : ∀ b ∈ π.I, F.Reach N Γ (π.x F.root) (π.x b) := by
    suffices ∀ i b, h - F.cls b = i → b ∈ π.I → F.Reach N Γ (π.x F.root) (π.x b) from fun b => this _ b rfl
    intro i
    refine Nat.strong_induction_on i fun i ih b k hb => ?_
    by_cases o : b = F.root
    · exact o ▸ .top
    · obtain ⟨c, hc, nm⟩ := a.link b hb o
      have l : (F.cls b : ℕ) < F.cls c := by have := lk.lt nm; rwa [a.tag c hc] at this
      have := (F.cls c).2
      exact (ih _ (by omega) _ rfl hc).down (m b hb) (by rwa [a.tag b hb])
  have ag : ∀ b ∈ π.I, F.asg N Γ (π.x F.root) b = some (π.x b) := fun b hb => by
    have := asg_eq lk n (re b hb)
    rwa [a.tag b hb] at this
  have ch : F.chals N Γ (π.x F.root) (π.y F.root) = fun r => π.y (F.e r) := funext fun r => by
    unfold Format.chals
    rw [a.tag _ rI, ag _ (eI r)]
    split_ifs with c
    exacts [by rw [c], by simp [m _ (eI r)]]
  exact ⟨re, ag, ch⟩

omit [Fintype Pos] [Fintype X] in
/-- Lemma 7. -/
theorem fail_bad (lk : Links F N) {P : Iop F Last Wit} {ε : ℝ} (l : P.Lucky ε B) {π : Record Pos X Y Last}
    (a : Opens N P π) {Γ : DB X Y} (m : ∀ a ∈ π.I, Γ (π.x a) = some (π.y a)) (f : P.Fail N π Γ)
    (hΦ : ∀ S, (∀ a ∈ π.I, F.Below a (F.e 0) → S (π.x a)) → Φ S) : Bad F B N Φ Γ := by
  by_contra nb
  have n : ¬ CL F Γ := fun c => nb (Or.inl c)
  have eI := a.chal
  have rI : F.root ∈ π.I := F.e_last ▸ eI _
  obtain ⟨re, ag, ch⟩ := opens_read lk a m n
  have sy : ∀ b ∈ π.I, F.syms N Γ (π.x F.root) b = F.dat (π.x b) := fun b hb => by
    unfold Format.syms; rw [ag b hb]; rfl
  have co : ∀ b ∈ π.I, F.Complete N Γ (π.x b) := fun b hb => ⟨fun x x' k => unamb lk n k x', fun c hc x' v k nm => by
    have own : ∀ x, F.Reach N Γ (π.x F.root) x → F.pos x ∈ π.I → x = π.x (F.pos x) := fun x k i =>
      unamb lk n k _ (re _ i) (a.tag _ i).symm
    have inI : ∀ x, F.Reach N Γ (π.x F.root) x → F.pos x ∈ F.chain → F.pos x ∈ π.I := fun x k => by
      induction k with
      | top => exact fun _ => (a.tag _ rI).symm ▸ rI
      | @down w x y k _ nm ih => exact fun c => have i := ih (lk.up c nm); a.chain _ i _ c _ (own w k i ▸ nm)
    have k0 := reach_trans (re b hb) k
    have i := inI x' k0 (lk.up hc nm)
    have ci := a.chain _ i c hc v (own x' k0 i ▸ nm)
    have o : c ≠ F.root := fun e => by
      have l := lk.lt nm
      rcases reach_lt lk k0 with e' | l'
      · rw [e', a.tag _ rI, e] at l; exact lt_irrefl _ l
      · rw [a.tag _ rI, ← e] at l'; exact l.not_gt l'
    obtain ⟨a', ha', nm'⟩ := a.link c ci o
    have e := unamb lk n k0 _ (re a' ha') (lk.one k0 (re a' ha') nm nm' fun x w _ k => unamb lk n k w)
    exact ⟨π.x c, k.down (m c ci) (by rw [a.tag c ci, e]; exact nm'), a.tag c ci⟩⟩
  rcases f with f | f
  · exact f (co _ rI)
  refine f ?_
  have cl : F.claim π = fun b : F.stmt => F.syms N Γ (π.x F.root) b := funext fun b => (sy b (a.stmt b.2)).symm
  rw [cl, Iop.extract, ch]
  refine l.wit _ _ _ (a.acc _ sy) fun r hr => nb (Or.inr ⟨r, π.x (F.e r), a.tag _ (eI r), co _ (eI r),
    hΦ _ fun b hb k => reach_restrict lk n (re _ (eI r)) (a.tag _ (eI r)) (re b hb)
      (by rw [a.tag b hb]; exact k.trans (zero_below r)), _, m _ (eI r), ?_⟩)
  convert hr using 2
  refine Prod.ext (funext fun b => ?_) (funext fun r' => ?_)
  · show F.syms N Γ _ b = F.syms N Γ _ b
    unfold Format.syms
    rw [asg_restrict lk n (re _ (eI r)) (a.tag _ (eI r)) b.2]
  · show F.chals N Γ _ _ r' = π.y (F.e r')
    unfold Format.chals
    rw [a.tag _ (eI r), if_neg fun e => (e_cls_lt (F := F) r'.2).ne (by rw [e]),
      asg_restrict lk n (re _ (eI r)) (a.tag _ (eI r)) (F.e_lt _ _ r'.2).to_reflTransGen, ag _ (eI r')]
    simp [m _ (eI r')]

end DepthBound
