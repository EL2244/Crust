import OutsideTables.Proof.Wire.Pads.Masks
import OutsideTables.Proof.Wire.Pads.Values
import Common.KeyOnly.Proof.Whole

/-! # The real board, with its pads of signers and of `R₂` read as sums -/
noncomputable section
namespace OutsideTables.Wire.Pads
open Common Common.KeyOnly SeedEngine Finset Function Classical
open Common.LowBits (fixed_bind fixed_call fixed_pure fixed_map fixed_each fixed_sample)
open MoulinCores (coupled_maps coupled_seq coupled_right)
open MoulinCores.Wire.Pads (ro_eq coupled_of_law)
open MoulinTables (Name)
open scoped ENNReal
variable {p : Profile} (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) {α : Type}
attribute [-instance] instDecidableEqSum

/-- The labels of signers, and the attempts with their makers `R₂`. -/
@[reducible] def places : Places where
  Pl := Label R ⊕ Name
  H := fun | .inl _ => p.Holder | .inr _ => p.Helper
  M := fun | .inl l => l.Msg | .inr _ => Vec 6 Fq
  fin := fun | .inl _ => inferInstance | .inr _ => inferInstance
  order := fun | .inl _ => inferInstance | .inr _ => inferInstance
  group := fun | .inl _ => inferInstance | .inr _ => inferInstance
  vals := fun | .inl _ => inferInstance | .inr _ => inferInstance
  O := fun | .inl l => l.listing.signers \ Cs | .inr n => p.narrow n \ C
abbrev padCell (l : Label R) : Cell R := .inl (.inr (.pads l))
abbrev makerCell (n : Name) : Cell R := .inl (.inr (.makers n))
abbrev Pairs := Prog (Z' (places R C Cs) (Cell R)) (V' (places R C Cs) (Cell.Val R))
variable {R}
def split : (c : Cell R) → Pairs R C Cs (c.Val R)
  | .inl (.inr (.pads l)) => readList (S := places R C Cs) (.inl l) univ.toList
  | .inl (.inr (.makers n)) => do
    let w : Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq ← up (makerCell R n); let v ← readList (S := places R C Cs) (.inr n) univ.toList
    pure fun s => ((w s).1, v s)
  | c => up c
theorem split_other {c : Cell R} (h : ∀ l, c ≠ padCell R l) (h' : ∀ n, c ≠ makerCell R n) : split C Cs c = up c := by
  rcases c with (c | c) | c
  · rfl
  · cases c <;> first | rfl | exact (h _ rfl).elim | exact (h' _ rfl).elim
  · rfl
theorem law_pads (l : Label R) : Cell.law R (padCell R l) = unif (Sym2 p.Holder → l.Msg) :=
  congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _)
theorem law_makers (n : Name) : Cell.law R (makerCell R n) = unif (Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq) :=
  congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _)

structure Whole (T : Tab (Cell.Val R)) (T' : Tab (V' (places R C Cs) (Cell.Val R))) : Prop where
  other : ∀ c, (∀ l, c ≠ padCell R l) → (∀ n, c ≠ makerCell R n) → T' (.inl c) = T c
  pads : ∀ l s, T' (.inr ⟨.inl l, s⟩) = (T (padCell R l)).map (· s)
  first : ∀ n, (T' (.inl (makerCell R n))).map (fun w s => (w s).1) = (T (makerCell R n)).map fun w s => (w s).1
  second : ∀ n s, T' (.inr ⟨.inr n, s⟩) = (T (makerCell R n)).map fun w => (w s).2
theorem mixed (G : (Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq) → ℝ≥0∞) : mean (unif (Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq)) G =
    mean (unif ((Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq) × (Sym2 p.Helper → Vec 6 Fq))) fun x => G fun s => ((x.1 s).1, x.2 s) := by
  let e : Equiv.Perm ((Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq) × (Sym2 p.Helper → Vec 6 Fq)) :=
    Involutive.toPerm (fun x => (fun s => ((x.1 s).1, x.2 s), fun s => (x.1 s).2)) fun _ => rfl
  have := mean_unif_equiv e fun x => G x.1
  refine Eq.trans ?_ this.symm
  rw [mean_unif_prod]
  exact mean_congr _ fun _ _ => (mean_const _ _).symm
theorem whole_sim : MoulinCores.Sim (Whole C Cs) (ro (Cell.law R)) fun c T' => lawWith (ro (ν' _ _ (Cell.law R))) (split C Cs c) T' := fun c T T' h => by
  dsimp only
  by_cases a : ∃ l, c = padCell R l
  · obtain ⟨l, rfl⟩ := a
    rw [split, read_law, ro_eq]
    have rel (w ω : Sym2 p.Holder → l.Msg) (e : ∀ s, (T' (.inr ⟨.inl l, s⟩)).getD (ω s) = w s) :
        w = got (S := places R C Cs) (.inl l) ω univ.toList T' ∧
          Whole C Cs (update T (padCell R l) (some w)) (fill (S := places R C Cs) (.inl l) ω univ.toList T') := by
      refine ⟨funext fun s => by simp [got, e], fun y hy hy' => ?_, fun l' s => ?_, fun n => ?_, fun n s => ?_⟩
      · rw [fill_other _ _ _ _ (by simp), update_of_ne (hy l), h.other y hy hy']
      · by_cases k : l' = l
        · subst k; rw [fill_cell]; simp [e]
        · rw [fill_other _ _ _ _ (by simp [k]), update_of_ne (by simp [k]), h.pads]
      · rw [fill_other _ _ _ _ (by simp), update_of_ne (by simp), h.first]
      · rw [fill_other _ _ _ _ (by simp), update_of_ne (by simp), h.second]
    rcases k : T (padCell R l) with _ | w
    · rw [Option.elim_none, law_pads]
      exact coupled_maps _ fun ω _ => rel ω ω fun s => by rw [h.pads, k]; rfl
    · rw [Option.elim_some, PMF.pure_map]
      exact coupled_right _ fun ω _ => Coupled.pure (rel w ω fun s => by rw [h.pads, k]; rfl)
  by_cases b : ∃ n, c = makerCell R n
  · obtain ⟨n, rfl⟩ := b
    have rel (w w' : Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq) (ω : Sym2 p.Helper → Vec 6 Fq) (e₁ : ∀ s, (w s).1 = (w' s).1)
        (e : ∀ s, (T' (.inr ⟨.inr n, s⟩)).getD (ω s) = (w s).2) : let U := update T' (.inl (makerCell R n)) (some w')
        w = (fun s => ((w' s).1, got (S := places R C Cs) (.inr n) ω univ.toList U s)) ∧
          Whole C Cs (update T (makerCell R n) (some w)) (fill (S := places R C Cs) (.inr n) ω univ.toList U) := by
      refine ⟨funext fun s => Prod.ext (e₁ s) (by simp [got, e]), fun y hy hy' => ?_, fun l s => ?_, fun n' => ?_, fun n' s => ?_⟩
      · rw [fill_other _ _ _ _ (by simp), update_of_ne (hy' n), update_of_ne (by simpa using hy' n), h.other y hy hy']
      · rw [fill_other _ _ _ _ (by simp), update_of_ne (by simp), update_of_ne (by simp), h.pads]
      · rw [fill_other _ _ _ _ (by simp)]
        by_cases k : n' = n
        · subst k; simp [e₁]
        · rw [update_of_ne (by simp [k]), update_of_ne (by simp [k]), h.first]
      · by_cases k : n' = n
        · subst k; rw [fill_cell]; simp [e]
        · rw [fill_other _ _ _ _ (by simp [k]), update_of_ne (by simp), update_of_ne (by simp [k]), h.second]
    have f := h.first n
    have law : lawWith (ro (ν' _ _ (Cell.law R))) (split C Cs (makerCell R n)) T' =
        ((T' (.inl (makerCell R n))).elim (unif (Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq)) .pure).bind fun w' =>
          (unif (Sym2 p.Helper → Vec 6 Fq)).map fun ω => let U := update T' (.inl (makerCell R n)) (some w')
            (fun s => ((w' s).1, got (S := places R C Cs) (.inr n) ω univ.toList U s), fill (S := places R C Cs) (.inr n) ω univ.toList U) := by
      rw [split, lawWith_seq, up, lawWith_call, ro_eq, PMF.bind_map, ← law_makers n]
      refine congrArg _ (funext fun w' => ?_)
      refine (lawWith_seq _ _ _ _).trans ?_
      rw [read_law (S := places R C Cs), PMF.bind_map]
      rfl
    rw [law, ro_eq]
    rcases k : T (makerCell R n) with _ | w <;> rcases k' : T' (.inl (makerCell R n)) with _ | w' <;> rw [k, k'] at f
    · intro F F' _ hF
      rw [Option.elim_none, Option.elim_none, one_mul, add_zero, mean_map, mean_bind, law_makers, mixed, mean_unif_prod]
      refine mean_mono _ fun w' _ => ?_
      rw [mean_map]
      exact mean_mono _ fun ω _ => hF _ _ (rel (fun s => ((w' s).1, ω s)) w' ω (fun _ => rfl) fun s => by rw [h.second, k]; rfl)
    · cases f
    · cases f
    · rw [Option.elim_some, Option.elim_some, PMF.pure_map, PMF.pure_bind]
      exact coupled_right _ fun ω _ => Coupled.pure (rel w w' ω (fun s => (congrFun (Option.some.inj f) s).symm) fun s => by rw [h.second, k]; rfl)
  push Not at a b
  rw [split_other C Cs a b, up, lawWith_call, ro_eq, ro_eq, h.other c a b]
  refine coupled_maps _ fun v _ => ⟨rfl, fun y hy hy' => ?_, fun l s => ?_, fun n => ?_, fun n s => ?_⟩ <;> dsimp only
  · by_cases e : y = c
    · subst e; simp
    · rw [update_of_ne e, update_of_ne (by simpa using e), h.other y hy hy']
  · rw [update_of_ne (by simp), update_of_ne (a l).symm, h.pads]
  · rw [update_of_ne (by simpa using (b n).symm), update_of_ne (b n).symm, h.first]
  · rw [update_of_ne (by simp), update_of_ne (b n).symm, h.second]
theorem lazy_split (q : Work R Prop) :
    lazy (Cell.law R) q (fun _ => none) True ≤ lazy (ν' _ _ (Cell.law R)) (q.via (split C Cs)) (fun _ => none) True := by
  have := (whole_sim C Cs).under (s := fun _ => none) (t := fun _ => none) ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ Prop q ind ind_le_one
  rw [← lawWith_via] at this
  rw [← mean_ind_true, ← mean_ind_true, lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map]
  exact this

/-! ## The board that asks for sums of pads -/
variable (R) in
abbrev Asking := Prog (Masked (places R C Cs) (Cell R)) (Masked.Val (places R C Cs) (Cell.Val R))
def raise (q : Work R α) : Asking R C Cs α := q.via fun c => call (R := Masked.Val (places R C Cs) (Cell.Val R)) (.inl c)
def maskL (l : Label R) (j : p.Holder) : Asking R C Cs l.Msg := call (R := Masked.Val (places R C Cs) (Cell.Val R)) (.inr ⟨.inl l, j⟩)
def maskN (n : Name) (a : p.Helper) : Asking R C Cs (Vec 6 Fq) := call (R := Masked.Val (places R C Cs) (Cell.Val R)) (.inr ⟨.inr n, a⟩)
/-- The term of a signer. -/
def termW (j : p.Holder) (l : Label R) : Work R l.Msg := do
  let S := l.listing.signers; let x := l.position; let z := homes (R := R) S x
  let r ← each 3 fun g => tab (.rows (z g)); let π ← tab (.parts x.attempt); let e ← tab (.seeds l.listing.coin)
  pure (term (fun k => (k.grid R).weigh (R.senders (z k.group) k) C (r k.group k · j)) (honest C (.attempt x.attempt) (π · j))
    (honest C (.coin l.listing.coin) (e · j)) l)
theorem fixed_termW (g : Fix R) (j : p.Holder) (l : Label R) : fixed g (termW C j l) = .pure (termAt C (tabOf g) j l) := by
  simp only [termW, fixed_bind, fixed_each, fixed_tab, each_pure', PMF.pure_bind, fixed_pure]; rfl
/-- A hand-off with other terms `d_a`. -/
def withTerms (u : Handed R) (n : ℕ) (d : Fin p.most → Vec 6 Fq) : Handed R :=
  { u with attempts i := if i < n then ((u.attempts i).1, d i, (u.attempts i).2.2) else u.attempts i }
/-- The board after a hand-off. -/
def handedOff (a : p.Helper) (b : Name) (r : Handed R × Board R) : Option (Handed R) × Board R := (some r.1, { r.2 with
  handed := insert (a, b) r.2.handed, given := update r.2.given b (update (r.2.given b) a (some r.1.sealed)) })
def asking : (x : Post R) → Board R → Asking R C Cs (x.Reply × Board R)
  | .send j l, B => if B.Allows C Cs cap (.send j l) then do
      let t ← raise C Cs (termW C j l); let v ← maskL C Cs l j; pure (t + v, B.note j l (t + v))
    else pure (0, B)
  | .hand a b J, B => if B.Allows C Cs cap (.hand a b J) then do
      let P ← each p.most fun i => if i < J.order.attempts then maskN C Cs (nameOf b i) a else pure 0
      let r ← raise C Cs ((realForm C C' Cs).hand a b J (B.withJob b J))
      pure (handedOff a b (withTerms r.1 J.order.attempts fun i =>
        if a ∈ p.narrow (nameOf b i) then image (B.withJob b J).matrix (J.noise (nameOf b i) a) + P i else 0, r.2))
    else pure (none, B)
  | x, B => raise C Cs (board C Cs cap (realForm C C' Cs) x B)
theorem fixed_realHand (g : Fix R) (a b J) (B : Board R) : fixed g ((realForm C C' Cs).hand a b J B) =
    let m := pointsAt C' (tabOf g) B b a; let ν := B.desk.naming b
    .pure (handFrom Cs (tabOf g) m ν a b J.order (gifts C Cs (tabOf g) m ν a (J.noise · a) b J.order
      fun i => termD C (tabOf g) B.matrix a (nameOf b i) (J.noise (nameOf b i) a)), B) := by
  simp only [realForm, fixed_bind, fixed_points, PMF.pure_bind, fixed_map, fixed_lift]
  rw [fixed_hand, PMF.pure_map]
theorem withTerms_from (τ : Tables R) (m ν a b noise) (x : Order p) (d d' : Fin p.most → Vec 6 Fq) :
    withTerms (handFrom Cs τ m ν a b x (gifts C Cs τ m ν a noise b x d)) x.attempts d' = handFrom Cs τ m ν a b x (gifts C Cs τ m ν a noise b x d') := by
  have e : (fun i => (gifts C Cs τ m ν a noise b x d i).2) = fun i => (gifts C Cs τ m ν a noise b x d' i).2 := funext fun i => by
    unfold gifts; split_ifs
    · have := congrArg Prod.snd (giftAt_set C Cs τ m ν a x.signers (nameOf b i) (noise (nameOf b i)) (d i) (d' i))
      exact this
    · rfl
  have e' : (fun i : Fin p.most => if i.val < x.attempts then ((gifts C Cs τ m ν a noise b x d i).1.1, d' i, (gifts C Cs τ m ν a noise b x d i).1.2.2)
      else (gifts C Cs τ m ν a noise b x d i).1) = fun i => (gifts C Cs τ m ν a noise b x d' i).1 := funext fun i => by
    unfold gifts; split_ifs
    · have := congrArg Prod.fst (giftAt_set C Cs τ m ν a x.signers (nameOf b i) (noise (nameOf b i)) (d i) (d' i))
      exact this
    · rfl
  unfold withTerms handFrom
  dsimp only
  rw [e, e']

/-- The answers as `few` gives them. -/
def sums {S : Places} {Z : Type} {V : Z → Type} (g : (y : Z' S Z) → V' S V y) : (x : Masked S Z) → Masked.Val S V x
  | .inl c => g (.inl c)
  | .inr x => if x.2 ∈ S.O x.1 then pad (fun s => g (.inr ⟨x.1, s⟩)) x.2 else (0 : S.M x.1)
theorem fixed_few {S : Places} {Z : Type} {V : Z → Type} (g : (y : Z' S Z) → V' S V y) (x : Masked S Z) : fixed g (few x) = .pure (sums g x) := by
  rcases x with c | x
  · rfl
  · simp only [few, sums]
    split_ifs
    · rw [fixed_map, fixed_read, PMF.pure_map]; exact congrArg _ (pad_congr fun s m => if_pos (mem_pairs.2 m))
    · rfl
variable (g : (y : Z' (places R C Cs) (Cell R)) → V' (places R C Cs) (Cell.Val R) y)
/-- The cells as `split` reads them. -/
def whole : Fix R
  | .inl (.inr (.pads l)) => fun s => g (.inr ⟨.inl l, s⟩)
  | .inl (.inr (.makers n)) => fun s => (((g (.inl (makerCell R n)) : Sym2 p.Helper → Vec 5 Fq × Vec 6 Fq) s).1, g (.inr ⟨.inr n, s⟩))
  | c => g (.inl c)
theorem fixed_split (c : Cell R) : fixed g (split C Cs c) = .pure (whole C Cs g c) := by
  rcases c with (c | c) | c
  · rfl
  · cases c <;> first | rfl | skip
    · simp only [split, fixed_bind, up, fixed_call, PMF.pure_bind, fixed_pure]
      rw [fixed_read (S := places R C Cs), PMF.pure_bind]
      simp only [mem_toList, mem_univ, if_true]; rfl
    · rw [split, fixed_read (S := places R C Cs)]
      simp only [mem_toList, mem_univ, if_true]; rfl
  · rfl
theorem fixed_raise (q : Work R α) : fixed (sums g) (raise C Cs q) = fixed (fun c => g (.inl c)) q := fixed_via (fun _ => rfl) q
theorem fixed_asking (x : Post R) (B : Board R) :
    fixed (whole C Cs g) (board C Cs cap (realForm C C' Cs) x B) = fixed (sums g) (asking C C' Cs cap x B) := by
  cases x with
  | send j l =>
    simp only [board, asking]
    split_ifs with ok
    · simp only [realForm, fixed_map, fixed_lift, fixed_send, PMF.pure_map, fixed_bind, fixed_raise, fixed_termW, PMF.pure_bind, maskL, fixed_call,
        fixed_pure, sums]
      rw [if_pos (show j ∈ (places R C Cs).O (.inl l) from ok.1)]
      rfl
    · cases l <;> rfl
  | hand a b J =>
    simp only [board, asking]
    split_ifs with ok
    · simp only [fixed_map, fixed_realHand, PMF.pure_map, fixed_bind, fixed_raise, fixed_each, fixed_ite, maskN, fixed_call, fixed_pure, ite_pure,
        each_pure', PMF.pure_bind, withTerms_from, handedOff]
      have e : (gifts C Cs (tabOf (whole C Cs g)) (pointsAt C' (tabOf (whole C Cs g)) (B.withJob b J) b a) ((B.withJob b J).desk.naming b) a (J.noise · a) b J.order
          fun i => termD C (tabOf (whole C Cs g)) (B.withJob b J).matrix a (nameOf b i) (J.noise (nameOf b i) a)) =
          gifts C Cs (tabOf fun c => g (.inl c)) (pointsAt C' (tabOf fun c => g (.inl c)) (B.withJob b J) b a) ((B.withJob b J).desk.naming b) a (J.noise · a) b
            J.order fun i => if a ∈ p.narrow (nameOf b i) then image (B.withJob b J).matrix (J.noise (nameOf b i) a) +
              (if i.val < J.order.attempts then sums g (.inr ⟨.inr (nameOf b i), a⟩) else 0) else 0 := funext fun i => by
        unfold gifts
        split_ifs with h
        · refine congrArg (giftAt C Cs (tabOf fun c => g (.inl c)) _ _ a _ _ _) ?_
          simp only [termD, sums]
          split_ifs with k k'
          · rfl
          · exact (k' (mem_sdiff.2 ⟨k, ok.1⟩)).elim
          · rfl
        · rfl
      rw [e]; rfl
    · rfl
  | oracle z => simp only [board, asking, fixed_raise, fixed_ite, fixed_map, fixed_read', fixed_pure]; rfl
  | mac b a j s => simp only [board, asking, fixed_raise, fixed_ite, fixed_map, fixed_mine, fixed_pure]; rfl
  | key K => simp only [board, asking, fixed_raise, fixed_ite, fixed_pure]
  | enrol a S =>
    simp only [board, asking, fixed_raise, fixed_ite, fixed_map, realForm, fixed_bind, fixed_points, PMF.pure_bind, fixed_lift, enrol, fixed_look, fixed_pure]
    rfl
  | seeds j l e => simp only [board, asking, fixed_raise, fixed_ite, fixed_map, Notes.reads, fixed_each, fixed_read', fixed_pure]; rfl
  | «show» j l i b κ c => simp only [board, asking, fixed_raise, fixed_ite, fixed_map, fixed_each, fixed_read', fixed_pure]; rfl

end OutsideTables.Wire.Pads
