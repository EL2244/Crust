import MoulinCores.Proof.Wire.FirstBoard.Locks.Tools
import Common.Tools.Same

/-! # The last Answer, with the reads of cells in front -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Locks
open Common Common.KeyOnly MoulinCores.Wire.Locks Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party)

variable (R) in
abbrev Reply' := (p.Party → R.Λ .mask) × Hid R
variable (R) in
/-- The deposits, the first key, whether `e' + a'` is zero, and the second key. -/
abbrev Got := Products R × R.Λ .mask × Prop × R.Λ .pass
section
variable (M : Notes R) (j : p.Party) (a : Name) (v : View) (e : Twin R) (J : Job R)
def reads (b : Prop) : Run R (Got R) := do
  let x ← sums panel C C' J
  let opens := Opens panel C C' M J x a v e
  let k₁ : R.Λ .mask ← (if opens then cell (.key₁ a v e) else pure 0)
  let c₂ : Prop ← (if b ∨ opens then Shut panel C C' M J x a v e <$> cell (.blind₂ J.kit.1) else pure False)
  let k₂ : R.Λ .pass ← (if c₂ ∧ (b ∨ opens) then cell (.key₂ a v e) else pure 0)
  pure (x, k₁, c₂, k₂)
variable (ξ : p.Party → Twin R) (d : Got R) (u : Reply' R)
def aims : p.Party → Twin R := bare C d.1 (update ξ (apart C J.crew j) (d.2.1, d.2.2.2))
def firsts : p.Party → R.Λ .mask := if Opens panel C C' M J d.1 a v e then
  fun i => (aims C j J ξ d i).1 - (rest panel C C' M J (.answer a v e) (p.signers J.crew) {j}).1 i else u.1
def whole (r : Reply' R) : Hid R := (fun i => (aims C j J ξ d i).2 - r.2.1 i, response C J v - r.2.2)
/-- The last message where the hidden values `ι` of the signer apart stand. -/
def early (ι : Hid R) : Reply' R × (Notes R → Notes R) :=
  let l := Label.answer a v e; let S := p.signers J.crew; let j₀ := apart C J.crew j
  let h := whole C j v J ξ d (rest panel C C' M J l S {j, j₀}) - ι
  (pack J (firsts panel C C' M j a v e J ξ d u) (if d.2.2.1 then h.1 else u.2.1, h.2), fun M' => if Opens panel C C' M J d.1 a v e then
    setAt M' a v e j₀ d.2.1 (fun i => if i ∈ S then (M'.sent l j₀).2.1 i - ι.1 i else ι.1 i)
      (if d.2.2.1 then some (d.2.2.2, (M'.sent l j₀).2.2 - ι.2) else none) else M')
/-- The last message with uniform hidden values. -/
def late (w : p.Party → R.Λ .pass) : Reply' R × (Notes R → Notes R) :=
  let l := Label.answer a v e; let S := p.signers J.crew; let j₀ := apart C J.crew j
  (pack J (firsts panel C C' M j a v e J ξ d u) u.2, fun M' => let h := whole C j v J ξ d (rest panel C C' M' J l S {j₀})
    if Opens panel C C' M J d.1 a v e then setAt M' a v e j₀ d.2.1 (if d.2.2.1 then fun i => if i ∈ S then (M'.sent l j₀).2.1 i - h.1 i else w i else w)
      (if d.2.2.1 then some (d.2.2.2, (M'.sent l j₀).2.2 - h.2) else none) else M')
/-- Wrap and lock, and the notes. -/
def sends (y : Reply' R × (Notes R → Notes R)) : Run R (Reply' R × Notes R) := do
  let out ← (if j = apart C J.crew j then pure y.1 else cover J.crew (ξ j) j (.answer a v e) y.1)
  pure (out, y.2 (noted M j (.answer a v e) y.1))
/-- The last Answer after the keys of the table. -/
def last (b b' : Prop) : Run R (Reply' R × Notes R) := do
  let d ← reads panel C C' M a v e J b
  let u ← sample (unif (Reply' R))
  let w ← sample (unif (p.Party → R.Λ .pass))
  let y ← (if b' ∧ j ≠ apart C J.crew j then early panel C C' M j a v e J ξ d u <$> cell (.inner a v e) else pure (late panel C C' M j a v e J ξ d u w))
  sends C M j a v e J ξ y
/-- An Answer that is not the last. -/
def before : Run R (Reply' R × Notes R) := do
  let u ← sample (unif (Reply' R))
  sends C M j a v e J ξ (pack J u.1 u.2, id)
/-- An Answer in the forms 3 and 4. -/
def answer' (b b' : Prop) : Run R (Reply' R × Notes R) := do
  let ξ : p.Party → Twin R ← look (.keys a v e)
  if Done C M J j (.answer a v e) then last panel C C' M j a v e J ξ b b' else before C M j a v e J ξ

theorem comm_then {Z α β γ : Type} {V : Z → Type} {l : PMF α} {x : Prog Z V β} {f : α → β → Prog Z V γ} {g : β → Prog Z V γ}
    (h : ∀ b, (sample l >>= fun a => f a b).Same (g b)) : (sample l >>= fun a => x >>= fun b => f a b).Same (x >>= g) :=
  (Prog.Same.sample_comm l x f).trans (.right _ h)
theorem unif_inst {α : Type} (i i' : Fintype α) [Nonempty α] : @unif α i _ = @unif α i' _ := by rw [Subsingleton.elim i i']
theorem closing_same {ϑ : ℕ} (h : ϑ ≠ 5) {b : Prop} (hb : ϑ = 3 ↔ b) : (closing panel C C' ϑ M j a v e J ξ u).Same (do
    let d ← reads panel C C' M a v e J b
    let w ← sample (unif (p.Party → R.Λ .pass))
    if b ∧ j ≠ apart C J.crew j then early panel C C' M j a v e J ξ d u <$> cell (.inner a v e)
    else pure (late panel C C' M j a v e J ξ d u w)) := by
  simp only [closing, reads, if_neg h, bind_assoc, pure_bind, hb]
  refine .right _ fun x => ?_
  apply comm_then; intro k₁
  apply comm_then; intro c₂
  apply comm_then; intro k₂
  refine .right _ fun w => .of_eq ?_
  by_cases c : b ∧ j ≠ apart C J.crew j
  · rw [if_pos c, if_pos c, ← bind_pure_comp]; rfl
  · rw [if_neg c, if_neg c]; rfl
theorem answer_same {ϑ : ℕ} (h : ϑ = 3 ∨ ϑ = 4) {b : Prop} (hb : ϑ = 3 ↔ b) :
    (answer panel C C' ϑ M j a v e J).Same (answer' panel C C' M j a v e J b b) := by
  have h₂ : ¬ ϑ ≤ 2 := by omega
  simp only [answer, answer', if_neg h₂]
  refine .right _ fun ξ => ?_
  rw [unif_inst (α := Reply' R) _ inferInstance]
  by_cases c : Done C M J j (.answer a v e)
  · simp only [last, if_pos c]
    refine (Prog.Same.right _ fun u => (closing_same panel C C' M j a v e J ξ u (by omega) hb).left _).trans ?_
    simp only [bind_assoc]
    apply comm_then; intro d
    exact .refl _
  · simp only [if_neg c, before, pure_bind]; exact .refl _
end

/-- A board of form 3 in the tags, with its own rule for Answer. -/
def withAnswer (g : Notes R → p.Party → Name → View → Twin R → Job R → Run R (Reply' R × Notes R)) : Side R := side panel C fun
  | .fix .., B => pure ((), B.2)
  | .hash z, B => (·, B.2) <$> (B.2.1.set z).elim (look (.hash z)) pure
  | .give j y _, B => (fun d => (d j, B.2)) <$> deposit y
  | .test a j v reply, B => (·, B.2) <$> test panel C C' 3 B a j v reply
  | .send j (.top a msg) J, (_, M, kept) => (fun y => (y, noted M j (.top a msg) y, kept)) <$> sample (top panel C C' M j a msg J)
  | .send j (.stage a s v) J, (_, M, kept) => (fun y => ((Label.stage a s v).shown j y, noted M j _ y, keep kept j (.stage a s v) y)) <$>
      stage panel C C' 3 M j a s v J
  | .send j (.open a v) J, (_, M, kept) => (fun y => (y, noted M j (.open a v) y, kept)) <$> sample (unif (Twin R))
  | .send j (.answer a v e) J, (_, M, kept) => (fun y => (y.1, y.2, kept)) <$> g M j a v e J
theorem mid_eq {ϑ : ℕ} (h : ϑ ≠ 0) : mid (R := R) panel C C' 3 ϑ = withAnswer panel C C' (answer panel C C' ϑ) := by
  refine congrArg (side panel C) (funext fun x => funext fun B => ?_)
  rcases x with _ | _ | ⟨j, _ | _ | _ | _, J⟩ | _ | _ <;> try rfl
  simp only [«open», h, false_and, if_false, bind_pure]
theorem blur_of_same {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {x y : Prog Z V α} (h : x.Same y) : Blur ν x y :=
  fun _ k T => (h.left k).lazy_eq ν T
theorem blur_answer {g g' : Notes R → p.Party → Name → View → Twin R → Job R → Run R (Reply' R × Notes R)}
    (h : ∀ M j a v e J, Blur (ν R) (g M j a v e J) (g' M j a v e J)) (x B) :
    Blur (ν R) (withAnswer panel C C' g x B) (withAnswer panel C C' g' x B) := by
  rcases x with _ | _ | _ | ⟨j, _ | _ | _ | ⟨a, v, e⟩, J⟩ | _ | _ <;> try exact .refl _
  simp only [withAnswer, side]
  split_ifs
  · simp only [← bind_pure_comp]; exact Blur.left (Blur.left (h B.2.1 j a v e J) _) _
  · exact .refl _

variable {panel C C'}
theorem rest_congr {M M' : Notes R} {l : Label R} (h : M.sent l = M'.sent l) (J O X) : rest panel C C' M J l O X = rest panel C C' M' J l O X := by
  simp only [rest, h]
/-- A call that is no call of `Hash` and no Answer runs alike on two boards that differ in answers and in set values. -/
theorem plain_step {g g'} {B B' : Board R} (h₁ : B.1 = B'.1) (h₂ : B.2.2 = B'.2.2) (h₃ : B.2.1.who = B'.2.1.who)
    (h₄ : ∀ l, (∀ y, l ≠ ans y) → B.2.1.sent l = B'.2.1.sent l) (x : Bytes ⊕ Post R) (hz : ∀ z, x ≠ .inr (.hash z))
    (ha : ∀ j y J, x ≠ .inr (.send j (ans y) J)) :
    ∃ (α : Type) (q : Run R α) (r : α → Reply R x) (Rc : α → Record R) (K : α → Name → p.Party → Tag R) (n : α → Notes R → Notes R),
      Reads Plain q ∧ withAnswer panel C C' g x B = (fun y => (r y, Rc y, n y B.2.1, K y)) <$> q ∧
      withAnswer panel C C' g' x B' = (fun y => (r y, Rc y, n y B'.2.1, K y)) <$> q ∧ (∀ y l, (Rc y).jobs (ans l) = B.1.jobs (ans l)) ∧
      ∀ y, n y = id ∨ ∃ j l m, (∀ y, l ≠ ans y) ∧ n y = fun M => noted M j l m := by
  obtain ⟨Rc, M, kept⟩ := B
  obtain ⟨_, M', _⟩ := B'
  dsimp only at h₁ h₂ h₃ h₄
  subst h₁ h₂
  rcases x with z | x
  · exact ⟨_, call (R := V R) (.inl (.inl z)), id, fun _ => Rc, fun _ => kept, fun _ => id, reads_call trivial, rfl, rfl, fun _ _ => rfl,
      fun _ => .inl rfl⟩
  by_cases ok : Rc.Allows panel C M.who x
  swap
  · exact ⟨_, pure (), fun _ => x.refuse, fun _ => Rc, fun _ => kept, fun _ => id, trivial, side_no ok, side_no (h₃ ▸ ok), fun _ _ => rfl,
      fun _ => .inl rfl⟩
  have ok' : Rc.Allows panel C M'.who x := h₃ ▸ ok
  have nt (a m) (y : Lab R) : Label.top a m ≠ ans y := by rintro ⟨⟩
  have ns (a s v) (y : Lab R) : Label.stage a s v ≠ ans y := by rintro ⟨⟩
  have no (a v) (y : Lab R) : Label.open a v ≠ ans y := by rintro ⟨⟩
  have jb {j l J} (hl : ∀ y, l ≠ ans y) (r y) : (Rc.note (.send j l J) r).jobs (ans y) = Rc.jobs (ans y) := by
    rw [jobs_send, update_of_ne (hl y).symm]
  rw [withAnswer, withAnswer, side_yes (B := (Rc, M, kept)) ok, side_yes (B := (Rc, M', kept)) ok']
  rcases x with ⟨a, y⟩ | z | ⟨j, ⟨a, msg⟩ | ⟨a, s, v⟩ | ⟨a, v⟩ | ⟨a, v, e⟩, J⟩ | ⟨j, y, J⟩ | ⟨a, j, v, reply⟩
  · exact ⟨_, pure (), fun _ => (), fun _ => Rc.note (.fix a y) (), fun _ => kept, fun _ => id, trivial, rfl, rfl, fun _ _ => rfl, fun _ => .inl rfl⟩
  · exact absurd rfl (hz z)
  · have e : top panel C C' M' j a msg J = top panel C C' M j a msg J := by simp only [top, h₃, rest_congr (h₄ _ (nt a msg))]
    exact ⟨_, sample (top panel C C' M j a msg J), id, fun y => Rc.note (.send j (.top a msg) J) y, fun _ => kept,
      fun y M => noted M j (.top a msg) y, reads_sample _ _, Functor.map_map .., by simp only [e]; exact Functor.map_map ..,
      fun _ _ => jb (nt _ _) .., fun y => .inr ⟨j, _, y, nt _ _, rfl⟩⟩
  · have e : stage panel C C' 3 M' j a s v J = stage panel C C' 3 M j a s v J := by
      simp only [stage, toHonest, ite_self, h₃, rest_congr (h₄ _ (ns a s v))]
    refine ⟨_, stage panel C C' 3 M j a s v J, (Label.stage a s v).shown j, fun y => Rc.note (.send j (.stage a s v) J) ((Label.stage a s v).shown j y),
      keep kept j (.stage a s v), fun y M => noted M j (.stage a s v) y, ?_, Functor.map_map .., by simp only [e]; exact Functor.map_map ..,
      fun _ _ => jb (ns _ _ _) .., fun y => .inr ⟨j, _, y, ns _ _ _, rfl⟩⟩
    simp only [stage, toHonest, ite_self]
    exact (reads_sample _ _).bind fun _ => trivial
  · exact ⟨_, sample (unif (Twin R)), id, fun y => Rc.note (.send j (.open a v) J) y, fun _ => kept, fun y M => noted M j (.open a v) y,
      reads_sample _ _, Functor.map_map .., Functor.map_map .., fun _ _ => jb (no _ _) .., fun y => .inr ⟨j, _, y, no _ _, rfl⟩⟩
  · exact absurd rfl (ha j (a, v, e) J)
  · exact ⟨_, deposit y, (· j), fun d => Rc.note (.give j y J) (d j), fun _ => kept, fun _ => id, reads_deposit (fun _ => trivial) y,
      Functor.map_map .., Functor.map_map .., fun _ _ => rfl, fun _ => .inl rfl⟩
  · have e : test panel C C' 3 (Rc, M', kept) a j v reply = test panel C C' 3 (Rc, M, kept) a j v reply := by
      simp only [test, Closed, excess, h₃, fun v₀ => rest_congr (panel := panel) (C := C) (C' := C') (h₄ _ (ns a p.last v₀))]
    exact ⟨_, test panel C C' 3 (Rc, M, kept) a j v reply, id, fun y => Rc.note (.test a j v reply) y, fun _ => kept, fun _ => id, trivial,
      Functor.map_map .., by simp only [e]; exact Functor.map_map .., fun _ _ => rfl, fun _ => .inl rfl⟩
theorem answer_step {g} {B : Board R} {j y J} (ok : B.1.Allows panel C B.2.1.who (.send j (ans y) J)) :
    withAnswer panel C C' g (.inr (.send j (ans y) J)) B =
      (fun r => (r.1, B.1.note (.send j (ans y) J) r.1, r.2, B.2.2)) <$> g B.2.1 j y.1 y.2.1 y.2.2 J := by
  rw [withAnswer, side_yes ok]; exact Functor.map_map ..
theorem hash_step {g} {B : Board R} (z : Hash R) :
    withAnswer panel C C' g (.inr (.hash z)) B = (·, B) <$> (B.2.1.set z).elim (call (R := V R) (hashZ z)) pure := by
  rw [withAnswer, side_yes (x := .hash z) trivial]; exact Functor.map_map ..
theorem call_cases (x : Bytes ⊕ Post R) : (∃ z, x = .inr (.hash z)) ∨ (∃ j y J, x = .inr (.send j (ans y) J)) ∨
    (∀ z, x ≠ .inr (.hash z)) ∧ ∀ j y J, x ≠ .inr (.send j (ans y) J) := by
  by_cases a : ∃ z, x = .inr (.hash z)
  · exact .inl a
  by_cases b : ∃ j y J, x = .inr (.send j (ans y) J)
  · exact .inr (.inl b)
  exact .inr (.inr ⟨fun z e => a ⟨z, e⟩, fun j y J e => b ⟨j, y, J, e⟩⟩)
theorem reads_cover {A : Z R → Prop} {c ξ j a v e} (h₁ : A (hashZ (.wrap a v e j ξ.1))) (h₂ : A (hashZ (.lock a v e j ξ))) (m) :
    Reads A (cover c ξ j (.answer a v e) m : Run R _) := (reads_call h₁).bind fun _ => (reads_call h₂).bind fun _ => trivial

end MoulinCores.Wire.First.Mid.Locks
