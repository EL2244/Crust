import LargeFew.Proof.Wire.Rules.Cells

/-! # The posts of the caller, counted -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly Finset Function Classical
variable {X σ α β : Type} {Y : X → Type} {o : X → Bool}

/-- A count of calls as rules on posts. -/
def counting (o : X → Bool) : Rules X Y ℕ := ⟨fun n x => (o x).toNat ≤ n, fun _ _ => True, fun n x _ => n - (o x).toNat⟩
theorem Wp.calls {Φ} {c : Prog X Y α} {n} (h : Wp (counting o) Φ c n) : Law.Calls o c n := by
  induction c generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r trivial)⟩
theorem spend {c : Prog X Y α} {m n} (h : Law.Calls o c m) (le : m ≤ n) : Wp (counting o) (fun _ n' => n - m ≤ n') c n := by
  induction c generalizing m n with
  | ret a => exact Nat.sub_le ..
  | draw l k ih => exact fun b e => ih b (h b e) le
  | ask x k ih => exact ⟨h.1.trans le, fun r _ => (ih r (h.2 r) (Nat.sub_le_sub_right le _)).mono fun _ _ e => by have := h.1; omega⟩
theorem Only.before {c : Prog X Y α} {f : α → Prog X Y β} {n} (h : Only (o · = false) (fun _ => True) c) (e : ∀ a, Law.Calls o (f a) n) : Law.Calls o (c >>= f) n := by
  induction c with
  | ret a => exact e a
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨by simp [show o x = false from h.1], fun r => by rw [show o x = false from h.1]; exact ih r (h.2 r)⟩
theorem once {x : X} {f : Y x → Prog X Y β} (e : ∀ a, Only (o · = false) (fun _ => True) (f a)) : Law.Calls o (call x >>= f) 1 :=
  ⟨Bool.toNat_le _, fun r => ((spend (e r).calls (Nat.zero_le _)).calls :)⟩
theorem Only.one {c : Prog X Y α} (h : Only (o · = false) (fun _ => True) c) : Law.Calls o c 1 := (spend h.calls (Nat.zero_le _)).calls
theorem Only.foldlM {P : X → Prop} {ι : Type} {f : σ → ι → Prog X Y σ} (h : ∀ s i, Only P (fun _ => True) (f s i)) (l : List ι) (s) :
    Only P (fun _ => True) (l.foldlM f s) := by
  induction l generalizing s with
  | nil => trivial
  | cons i l ih => rw [List.foldlM_cons]; exact (h s i).seq ih
theorem Only.weaken {P P' : X → Prop} {Φ} {c : Prog X Y α} (h : Only P Φ c) (e : ∀ x, P x → P' x) : Only P' Φ c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨e x h.1, fun r => ih r (h.2 r)⟩
theorem only_any (c : Prog X Y α) : Only (fun _ => True) (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩

variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key} {s : State R}
  {P : Toss.Post R ⊕ Sum.Post R → Prop}
theorem only_step {gate x e} : Only P (fun _ => True) (s.step g C Cs Q key gate x e) := fun _ => trivial
theorem only_void {l b} : Only P (fun _ => True) (s.void g C Cs Q key l b) := by cases b; exacts [trivial, .map only_step fun _ => trivial]
theorem only_asking {v} : Only P (fun _ => True) (s.asking g C Cs Q key v) := by
  refine .seq (.foldlM (fun u i => ?_) _ _) fun _ => .foldlM (fun u i => ?_) _ _
  · cases (v.picks[i.val]?.filter fun _ => decide (Masks v i)); exacts [trivial, .map only_step fun _ => trivial]
  · split_ifs; exacts [.map only_step fun _ => trivial, trivial]
/-- The posts of a move. -/
def Posts : Move R → Toss.Post R ⊕ Sum.Post R → Prop
  | .hash (.commit ..), .inl (.hash ..) | .hash _, .inr (.hash _) | .hand .., .inr (.hand ..) | .hand .., .inl (.macs ..) | .draw .., .inl (.draw ..)
  | .take .., .inl (.take ..) | .list .., .inl (.list ..) | .seeds .., .inl (.test ..) | .step .., .inr (.step ..) | .respond .., .inr (.respond ..)
  | .show .., .inr (.show ..) => True
  | _, _ => False
/-- A move makes its own posts only, and one at most beside the MACs. -/
theorem move_posts (x : Move R) {o : Toss.Post R ⊕ Sum.Post R → Bool} (macs : ∀ a y, o (.inl (.macs a y)) = false) :
    Only (Posts x) (fun _ => True) (s.move g C Cs Q key x) ∧ Law.Calls o (s.move g C Cs Q key x) 1 := by
  cases x with
  | hash z => cases z <;> exact ⟨⟨trivial, fun _ => trivial⟩, once fun _ => trivial⟩
  | call x => simp only [State.move]; split_ifs; exacts [⟨only_step, only_step.one⟩, ⟨trivial, trivial⟩]
  | hand a x ν =>
    refine ⟨only_step.seq fun (r, s) => .ite (fun _ => .seq (.foldlM (fun _ _ => .map only_step fun _ => trivial) _ _) fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩)
      fun _ => trivial, only_step.before fun (r, s) => ?_⟩
    dsimp only; split_ifs
    exacts [(Only.foldlM (fun _ _ => .map only_step fun _ => trivial) _ _).before fun _ => once fun _ => ⟨macs .., fun _ => trivial⟩, trivial]
  | draw j c =>
    refine ⟨only_step.seq fun (r, s) => ?_, only_step.before fun (r, s) => ?_⟩ <;> cases r
    exacts [trivial, ⟨trivial, fun _ => trivial⟩, trivial, once fun _ => trivial]
  | take j x w mac => simp only [State.move]; split_ifs; exacts [⟨⟨trivial, fun _ => only_step⟩, once fun _ => only_step⟩, ⟨trivial, trivial⟩]
  | list j n msg root pairs =>
    simp only [State.move]; split_ifs
    exacts [⟨⟨trivial, fun _ => only_void.seq fun _ => only_step⟩, once fun _ => only_void.seq fun _ => only_step⟩, ⟨trivial, trivial⟩]
  | seeds j n e =>
    simp only [State.move]; rcases s.book.lists j n with _ | v; · exact ⟨trivial, trivial⟩
    have rest {P} (ok : Prop) : Only P (fun _ => True) (do
        let s ← if ok then s.void g C Cs Q key v.list (s.absent Cs v.list) else pure s
        s.step g C Cs Q key ok (.seeds j n e) : Caller R _) := .ite (fun _ => only_void.seq fun _ => only_step) fun _ => only_step
    simp only [Option.elim]; split_ifs
    exacts [⟨⟨trivial, rest⟩, once rest⟩, ⟨rest False, (rest False).one⟩]
  | step j n y count =>
    simp only [State.move]; rcases s.book.lists j n with _ | v; · exact ⟨trivial, trivial⟩
    refine ⟨only_step.seq fun (r, s) => ?_, only_step.before fun (r, s) => ?_⟩ <;> dsimp only <;> cases ((s.book.lists j n).filter fun _ => decide r)
    · trivial
    · exact .ite (fun _ => .seq (.map only_asking fun _ => trivial) fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => ⟨trivial, fun _ => trivial⟩
    · trivial
    · simp only [Option.elim]; split_ifs
      exacts [(only_asking.map fun _ => trivial).before fun _ => once fun _ => trivial, once fun _ => trivial]
  | respond j n i =>
    refine ⟨only_step.seq fun (r, s) => ?_, only_step.before fun (r, s) => ?_⟩ <;> dsimp only <;> cases ((s.book.lists j n).filter fun _ => decide r)
    exacts [trivial, ⟨trivial, fun _ => trivial⟩, trivial, once fun _ => trivial]
  | «show» j n i k =>
    simp only [State.move]; rcases s.book.lists j n with _ | v; · exact ⟨trivial, trivial⟩
    simp only [Option.elim]; split_ifs
    exacts [⟨⟨trivial, fun _ => only_step⟩, once fun _ => only_step⟩, ⟨only_step, only_step.one⟩]
theorem outer_calls {o : Toss.Post R ⊕ Sum.Post R → Bool} {o' : Bytes ⊕ Move R → Bool} (macs : ∀ a y, o (.inl (.macs a y)) = false)
    (h : ∀ x y, Posts x y → o' (.inr x) = false → o y = false) {A : Player R (Bytes × Sig)} {n} (calls : Law.Calls o' A n) :
    Wp (counting o) (fun _ _ => True) (outer g C Cs Q A) n := by
  unfold outer
  refine Wp.bind (Wp.sample fun key _ => Wp.bind (Wp.mono (Wp.serve o' _ (fun _ m n => n ≤ m) (fun x s m n a b => ?_) calls le_rfl) fun _ _ _ => Wp.any _))
  rcases x with x | x
  · exact (Nat.sub_le ..).trans a
  have := move_posts (g := g) (C := C) (Cs := Cs) (Q := Q) (key := key) (s := s) x macs
  rcases e : o' (.inr x) with _ | _
  · exact (spend (this.1.weaken fun y z => h x y z e).calls (Nat.zero_le _)).mono fun _ _ u => a.trans u
  · rw [e] at b; exact (spend this.2 (b.trans a)).mono fun _ _ u => (Nat.sub_le_sub_right a _).trans u
theorem toss_calls {τ : Type} (b : SumBoard R τ) (t : τ) {o : Toss.Post R → Bool} (other : ∀ z, o (.other z) = false) {E : Caller R α} {n}
    (h : Wp (counting (Sum.elim o fun _ => false)) (fun _ _ => True) E n) : Law.Calls o (toToss b t E) n := by
  refine Wp.calls (Φ := fun _ _ => True) (Wp.map (Wp.behind _ (fun x M n a => ?_) h _))
  rcases x with x | x
  · exact Wp.map ⟨a, fun _ _ => ⟨trivial, rfl⟩⟩
  · refine Wp.mono (Only.wp (P := (o · = false)) (Only.via (only_any _) fun z _ => ?_) fun y e => ?_) fun _ _ e => ⟨trivial, e.2⟩
    exacts [⟨other z, fun _ => trivial⟩, by simp [counting, e]]
theorem sum_calls {τ : Type} (b : TossBoard R τ) (t : τ) {o : Sum.Post R → Bool} (other : ∀ z, o (.other z) = false) {E : Caller R α} {n}
    (h : Wp (counting (Sum.elim (fun _ => false) o)) (fun _ _ => True) E n) : Law.Calls o (toSum b t E) n := by
  refine Wp.calls (Φ := fun _ _ => True) (Wp.map (Wp.behind _ (fun x M n a => ?_) h _))
  rcases x with x | x
  · refine Wp.mono (Only.wp (P := (o · = false)) (Only.via (only_any _) fun z _ => ?_) fun y e => ?_) fun _ _ e => ⟨trivial, e.2⟩
    exacts [⟨other z, fun _ => trivial⟩, by simp [counting, e]]
  · exact Wp.map ⟨a, fun _ _ => ⟨trivial, rfl⟩⟩
variable {A : Player R (Bytes × Sig)} {h g' m u k : ℕ}
theorem Toss.calls (c : A.Calls h g' m u k) {τ : Type} (b : SumBoard R τ) (t : τ) : Toss.Calls (toToss b t (outer g C Cs Q A)) g' u := by
  refine ⟨toss_calls b t (fun _ => rfl) (outer_calls (fun _ _ => rfl) (fun x y z e => ?_) c.2.1),
    toss_calls b t (fun _ => rfl) (outer_calls (fun _ _ => rfl) (fun x y z e => ?_) c.2.2.2.1)⟩ <;>
  rcases y with y | y <;> cases y <;> first | rfl | (cases x <;> first | exact z.elim | (rename_i w; cases w <;> exact z.elim) | cases e)
theorem Sum.calls (c : A.Calls h g' m u k) {τ : Type} (b : TossBoard R τ) (t : τ) : Sum.Calls (toSum b t (outer g C Cs Q A)) g' u := by
  refine ⟨sum_calls b t (fun _ => rfl) (outer_calls (fun _ _ => rfl) (fun x y z e => ?_) c.2.1),
    sum_calls b t (fun _ => rfl) (outer_calls (fun _ _ => rfl) (fun x y z e => ?_) c.2.2.2.1)⟩ <;>
  rcases y with y | y <;> cases y <;> first | rfl | (cases x <;> first | exact z.elim | (rename_i w; cases w <;> exact z.elim) | cases e)

end LargeFew.Wire
