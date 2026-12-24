import LargeFew.Proof.Wire.Coins.Tools

/-! # The true commitments get cells of their own -/
noncomputable section
namespace LargeFew.Wire.Coins'
open Common Finset Function Classical Toss
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Signer)

abbrev Cells (R : Rings p) := Tab (Table.Val (R := R))
abbrev hc (j : p.Signer) (n i : ℕ) (e : Word) : Table R := .hash (.commit j n i e)
def cell (z : Table R) : OnCells R z.Val := call (R := Table.Val) z
variable (R) in
/-- A cell, the true commitment of an honest signer, and a call on a commitment. -/
inductive Op | cell (z : Table R) | seal (j : p.Signer) (n i : ℕ) | ask (j : p.Signer) (n i : ℕ) (e : Word)
abbrev Op.Val : Op R → Type | cell z => z.Val | _ => Digest
def op (x : Op R) : Prog (Op R) Op.Val x.Val := call (R := Op.Val) x
def Plain : Table R → Prop | .seal .. => False | .hash (.commit j ..) => j ∈ Cs | _ => True
def Op.Proper : Op R → Prop | cell z => Plain Cs z | «seal» j .. => j ∉ Cs | ask .. => True
/-- The notes after the calls of a test. -/
def heard (M : Coins p) (l : Listing p) (e : Seeds p) (c : p.Signer → Digest) : Coins p :=
  l.signers.toList.foldl (fun M i => M.hear i (l.coin.1.salt i) l.coin.2 (e i) (c i)) M
def barOf (M : Coins p) (l : Listing p) (j : p.Signer) (c : p.Signer → Digest) : Option p.Signer :=
  {i ∈ l.signers \ Cs | c i ≠ l.root i}.min.or (if ∃ i ∈ l.signers ∩ Cs, M.found l i = none then some j else none)
def board : (x : Post R) → Coins p → Prog (Op R) Op.Val (x.Reply × Coins p)
  | .other z, M => (·, M) <$> op (.cell z)
  | .hash j n i e, M => (fun c => (c, M.hear j n i e c)) <$> op (.ask j n i e)
  | .draw j n coins, M => (·, M) <$> each p.most fun i => if i.val < coins then op (.seal j n i) else pure 0
  | .macs a x, M => (·, M) <$> each p.N' fun j => if j ∈ x.signers \ Cs ∧ p.self j ≠ some a then op (.cell (.mac x a j)) else pure 0
  | .take j x mac _, M => (fun g : p.Helper → Word => (mac = ∑ a, g a, M)) <$>
      each p.N fun a => if a ∈ x.helpers \ C ∧ p.self j ≠ some a then op (.cell (.mac x a j)) else pure 0
  | .list j l last, M => do
    let b ← if last then barOf Cs M l j <$> (each p.N' fun i => if i ∈ l.signers \ Cs then op (.seal i (l.coin.1.salt i) l.coin.2) else pure 0) else pure none
    (fun e => ((b, fun i => (M.found l i).getD 0, e), M)) <$> op (.cell (.seed j (l.coin.1.salt j) l.coin.2))
  | .test j l own e _, M => (fun c => (Gives j l own e c, heard M l e c)) <$>
      each p.N' fun i => if i ∈ l.signers then op (.ask i (l.coin.1.salt i) l.coin.2 (e i)) else pure 0
def first : (x : Op R) → OnCells R x.Val
  | .cell z => cell z
  | .seal j n i => do cell (hc j n i (← cell (.seed j n i)))
  | .ask j n i e => if j ∈ Cs then cell (hc j n i e) else do let _ ← cell (.seed j n i); cell (hc j n i e)
def second : (x : Op R) → OnCells R x.Val
  | .cell z => cell z
  | .seal j n i => do let _ ← cell (.seed j n i); cell (.seal j n i)
  | .ask j n i e => if j ∈ Cs then cell (hc j n i e) else do
      let s : Word ← cell (.seed j n i); if e = s then cell (.seal j n i) else cell (hc j n i e)
def onFirst (x : Post R) (M : Coins p) : OnCells R (x.Reply × Coins p) := (board C Cs x M).via (first Cs)
def onSecond (x : Post R) (M : Coins p) : OnCells R (x.Reply × Coins p) := (board C Cs x M).via (second Cs)

theorem proper {B : Rec p} {x : Post R} (h : B.Allows C Cs x) (M : Coins p) : Only (Op.Proper Cs) (board C Cs x M) := by
  cases x with
  | other z =>
    refine Only.map _ ⟨?_, fun _ => trivial⟩
    rcases z with (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | trivial | exact (h trivial).elim
  | hash => exact Only.map _ ⟨trivial, fun _ => trivial⟩
  | draw => exact Only.map _ (only_each fun _ => only_ite (fun _ => ⟨h.1, fun _ => trivial⟩) fun _ => trivial)
  | macs | take | test => exact Only.map _ (only_each fun _ => only_ite (fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial)
  | list =>
    simp only [board]
    split_ifs; swap; · exact ⟨trivial, fun _ => trivial⟩
    refine Only.bind (Only.map _ (only_each fun i => ?_)) fun _ => ?_
    · split_ifs with e
      exacts [⟨(mem_sdiff.1 e).2, fun _ => trivial⟩, trivial]
    · exact ⟨trivial, fun _ => trivial⟩

structure Rel (T T' : Cells R) : Prop where
  plain : ∀ z, Plain Cs z → T z = T' z
  unread : ∀ j ∉ Cs, ∀ n i, T (.seed j n i) = none → (∀ e, T (hc j n i e) = none ∧ T' (hc j n i e) = none) ∧ T' (.seal j n i) = none
  read : ∀ j ∉ Cs, ∀ n i s, T (.seed j n i) = some s → T (hc j n i s) = T' (.seal j n i) ∧ ∀ e ≠ s, T (hc j n i e) = T' (hc j n i e)
variable {Cs} {T T' : Cells R}
theorem Rel.plainCell (h : Rel Cs T T') {z} (pz : Plain Cs z) {v} (old : ∀ w, T z = some w → v = w) :
    Rel Cs (update T z (some v)) (update T' z (some v)) := by
  have off {j n i} (hj : j ∉ Cs) : (∀ e, hc j n i e ≠ z) ∧ .seal j n i ≠ z := ⟨fun e w => hj (by subst w; exact pz), fun w => by subst w; exact pz⟩
  refine ⟨fun y py => ?_, fun j hj n i e => ?_, fun j hj n i s e => ?_⟩
  · by_cases w : y = z
    · subst w; simp
    · simp only [update_of_ne w, h.plain y py]
  · simp only [update_of_ne ((off hj).1 _), update_of_ne (off hj).2]
    by_cases w : Table.seed j n i = z
    · subst w; simp at e
    · exact h.unread j hj n i (by rwa [update_of_ne w] at e)
  · simp only [update_of_ne ((off hj).1 _), update_of_ne (off hj).2]
    by_cases w : Table.seed j n i = z
    · subst w
      rw [update_self] at e; cases e
      rcases u : T (.seed j n i) with _ | s
      · obtain ⟨a, b⟩ := h.unread j hj n i u
        exact ⟨(a _).1.trans b.symm, fun e _ => (a e).1.trans (a e).2.symm⟩
      · exact old s u ▸ h.read j hj n i s u
    · exact h.read j hj n i s (by rwa [update_of_ne w] at e)
theorem Rel.cell (h : Rel Cs T T') {z} (pz : Plain Cs z) : Coupled (fun r r' => r.1 = r'.1 ∧ Rel Cs r.2 r'.2 ∧ r.2 z = some r.1) 1 0
    (lawWith (ro Table.law) (cell z) T) (lawWith (ro Table.law) (cell z) T') := by
  simp only [Coins'.cell, lawWith_call]
  refine (and_left (ro_same (h.plain z pz)) fun r hr => (mem_ro _ hr).2).mono (fun r r' ⟨⟨a, b, c⟩, d⟩ => ⟨a, ?_, by rw [b, update_self]⟩) le_rfl le_rfl
  rw [b, c]; exact h.plainCell pz d
theorem Rel.other (h : Rel Cs T T') {j n i s e} (hj : j ∉ Cs) (u : T (.seed j n i) = some s) (ne : e ≠ s) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel Cs r.2 r'.2) 1 0 (lawWith (ro Table.law) (Coins'.cell (hc j n i e)) T) (lawWith (ro Table.law) (Coins'.cell (hc j n i e)) T') := by
  simp only [Coins'.cell, lawWith_call]
  refine (ro_same ((h.read j hj n i s u).2 e ne)).mono (fun r r' ⟨a, b, c⟩ => ⟨a, ?_⟩) le_rfl le_rfl
  rw [b, c]
  refine ⟨fun y py => ?_, fun j' hj' n' i' w => ?_, fun j' hj' n' i' s' w => ?_⟩
  · have : y ≠ hc j n i e := fun w => hj (by subst w; exact py)
    simp only [update_of_ne this, h.plain y py]
  · rw [update_of_ne (by simp)] at w
    have d (e') : hc (R := R) j' n' i' e' ≠ hc j n i e := fun d => by cases d; simp [u] at w
    simp only [update_of_ne (d _), update_of_ne (show Table.seal (R := R) j' n' i' ≠ hc j n i e by simp)]
    exact h.unread j' hj' n' i' w
  · rw [update_of_ne (by simp)] at w
    have k := h.read j' hj' n' i' s' w
    refine ⟨?_, fun e' ne' => ?_⟩
    · rw [update_of_ne (fun d => by cases d; cases u.symm.trans w; exact ne rfl), update_of_ne (by simp)]; exact k.1
    · by_cases d : hc (R := R) j' n' i' e' = hc j n i e
      · cases d; simp
      · simp only [update_of_ne d, k.2 e' ne']
theorem Rel.true (h : Rel Cs T T') {j n i s} (hj : j ∉ Cs) (u : T (.seed j n i) = some s) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel Cs r.2 r'.2) 1 0 (lawWith (ro Table.law) (Coins'.cell (hc j n i s)) T) (lawWith (ro Table.law) (Coins'.cell (.seal j n i)) T') := by
  have e := (h.read j hj n i s u).1
  have next (v : Digest) : Rel Cs (update T (hc j n i s) (some v)) (update T' (.seal j n i) (some v)) := by
    refine ⟨fun y py => ?_, fun j' hj' n' i' w => ?_, fun j' hj' n' i' s' w => ?_⟩
    · rw [update_of_ne (fun w => hj (by subst w; exact py)), update_of_ne (fun w => by subst w; exact py), h.plain y py]
    · rw [update_of_ne (by simp)] at w
      have d (e') : hc (R := R) j' n' i' e' ≠ hc j n i s := fun d => by cases d; simp [u] at w
      have d' : Table.seal (R := R) j' n' i' ≠ .seal j n i := fun d => by cases d; simp [u] at w
      have d'' (e') : hc (R := R) j' n' i' e' ≠ .seal j n i := by simp
      simp only [update_of_ne (d _), update_of_ne d', update_of_ne (d'' _)]
      exact h.unread j' hj' n' i' w
    · rw [update_of_ne (by simp)] at w
      have k := h.read j' hj' n' i' s' w
      refine ⟨?_, fun e' ne' => ?_⟩
      · by_cases d : Table.seal (R := R) j' n' i' = .seal j n i
        · cases d; cases u.symm.trans w; simp
        · rw [update_of_ne (fun d' => by cases d'; exact d rfl), update_of_ne d]; exact k.1
      · rw [update_of_ne (fun d' => by cases d'; cases u.symm.trans w; exact ne' rfl), update_of_ne (by simp)]; exact k.2 e' ne'
  simp only [Coins'.cell, lawWith_call]
  rcases w : T (hc j n i s) with _ | v
  · rw [ro_none _ w, ro_none _ (e.symm.trans w)]
    exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => r ▸ ⟨rfl, next _⟩) le_rfl le_rfl)
  · rw [ro_some _ w, ro_some _ (e.symm.trans w)]
    exact .pure ⟨rfl, h⟩
theorem Rel.step (h : Rel Cs T T') {x : Op R} (px : x.Proper Cs) : Coupled (fun r r' => r.1 = r'.1 ∧ Rel Cs r.2 r'.2) 1 0
    (lawWith (ro Table.law) (first Cs x) T) (lawWith (ro Table.law) (second Cs x) T') := by
  cases x with
  | cell z => exact (h.cell px).mono (fun _ _ e => ⟨e.1, e.2.1⟩) le_rfl le_rfl
  | «seal» j n i =>
    simp only [first, second, lawWith_seq]
    exact bind_rel (h.cell (z := .seed j n i) trivial) fun r r' e => e.2.1.true px e.2.2
  | ask j n i e =>
    simp only [first, second]
    split_ifs with hj
    · exact (h.cell (z := hc j n i e) hj).mono (fun _ _ e => ⟨e.1, e.2.1⟩) le_rfl le_rfl
    · simp only [lawWith_seq]
      refine bind_rel (h.cell (z := .seed j n i) trivial) fun r r' ⟨a, b, c⟩ => ?_
      rw [← a]
      split_ifs with d
      · subst d; exact b.true hj c
      · exact b.other hj c d
theorem Rel.run {α : Type} {c : Prog (Op R) Op.Val α} (pc : Only (Op.Proper Cs) c) (h : Rel Cs T T') : Coupled (fun r r' => r.1 = r'.1 ∧ Rel Cs r.2 r'.2) 1 0
    (lawWith (ro Table.law) (c.via (first Cs)) T) (lawWith (ro Table.law) (c.via (second Cs)) T') := by
  induction c generalizing T T' with
  | ret a => exact .pure ⟨rfl, h⟩
  | draw l k ih => exact bind_rel (Coupled.refl l) fun a b r => by subst r; exact ih a (pc a) h
  | ask x k ih =>
    simp only [Prog.ask_eq, via_bind, via_call, lawWith_seq]
    exact bind_rel (h.step pc.1) fun r r' e => e.1 ▸ ih _ (pc.2 _) e.2
variable (Cs) in
theorem first_le {D : Prog (Post R) Post.Reply Prop} (f : Fair (Rec.Allows C Cs) (fun _ _ => True) (Rec.after Cs) D {}) :
    win (onFirst C Cs) {} D ≤ win (onSecond C Cs) {} D := by
  rw [win_eq, win_eq]
  refine fair_le (fun _ s t => s.1 = t.1 ∧ Rel Cs s.2 t.2) (fun B s t x a ⟨e, r⟩ => ?_) f ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ => ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩, nofun⟩
  refine Coupled.map ?_
  rw [← e]
  exact (r.run (proper C Cs a s.1)).mono (fun u u' w => ⟨by rw [w.1], by rw [w.1], w.2⟩) le_rfl le_rfl

end LargeFew.Wire.Coins'
