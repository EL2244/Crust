import Graupel.Outside.Proof.TrueEnd
/-! The game beside the book of vouchers, on fixed oracles -/
noncomputable section
namespace Graupel.Outside.Truth
open Classical Finset Function Common Common.Threshold Common.Hop Form
open scoped ENNReal
variable (Λ : Form) (D : Finset Member) (C : Finset Party) {α : Type}

abbrev Inner := Log (Λ.scheme D) × (Party → Λ.State) × List (In Λ)
variable {Λ} in
def below (k : Λ.W.Dealt) (c : Λ.W.Use ⊕ Oracle) (b : Λ.W.Book) :
    Prog (Oracle ⊕ G) Ans (Two Vouchers.Use.Ans Oracle.Ans c × Λ.W.Book) :=
  (beside (Λ.W.noting (Λ.W.answer k)) c b).via swap
def joint (k : Λ.W.Dealt) (x : Move (Λ.scheme D)) (u : Inner Λ D × Λ.W.Book) :
    Prog (Oracle ⊕ G) Ans (x.Reply × Inner Λ D × Λ.W.Book) := (fun r => (r.1.1, r.1.2, r.2)) <$>
  (Λ.hosting D (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) (Λ.W.shown (· ∈ D) (· ∈ C) k) x u.1).serve (below k) u.2
def config (k : Λ.W.Dealt) (u : Inner Λ D × Λ.W.Book) : Config (Λ.scheme D) := ⟨u.1.1, u.1.2.1, k, u.1.2.2⟩
variable {Λ D C} (g : (z : Oracle ⊕ G) → Ans z) (k : Λ.W.Dealt)
def left (z : Oracle) : z.Ans := g (.inl z)
def values (x : Λ.W.Entries) (keys : Party → Key) (c : Call Λ.E) : c.Ans := eval (left g) (primitives (Λ.named x) keys c)
def tests (i : Party) (c : Λ.Test) : Prop := Λ.W.test k.1 (k.2.2 i) c.1 i c.2.1 c.2.2
theorem below_ora (p : Prog Oracle Oracle.Ans α) (b : Λ.W.Book) :
    (p.via fun z => call (R := Two Vouchers.Use.Ans Oracle.Ans) (Sum.inr z)).serve (below k) b =
      (·, b) <$> p.via fun z => call (R := Ans) (Sum.inl z) := by
  rw [serve_via, ← serve_still]
  congr 1
theorem fixed_left (p : Prog Oracle Oracle.Ans α) : fixed g (p.via fun z => call (R := Ans) (Sum.inl z)) = fixed (left g) p :=
  fixed_via g (r := fun z => call (R := Ans) (Sum.inl z)) (fun _ => noDraw_call _) p
theorem noDraw_evaluate (γ : Group Λ.W.Entries) (q : Query) : NoDraw (Λ.evaluate γ q) := by
  refine noDraw_bind (fun _ _ _ => trivial) fun _ => noDraw_bind (noDraw_map _ (noDraw_each fun _ _ _ => trivial)) fun _ =>
    noDraw_bind ?_ fun _ => trivial
  cases q.step <;> first | trivial | exact fun _ => trivial
theorem step_joint (i : Party) (x keys) (p : Λ.Code α) (b : Λ.W.Book) :
    fixed g ((p.via (Λ.calls (fun z => call (R := Two Vouchers.Use.Ans Oracle.Ans) (Sum.inr z))
      (fun c => call (R := Two Vouchers.Use.Ans Oracle.Ans) (Sum.inl (.test c.1 i c.2.1 c.2.2))) x keys)).serve (below k) b) =
    booked (values g x keys) (tests k i) i p b := by
  rw [serve_via, fixed_serve', booked]
  congr 1; funext c b
  rcases c with (_ | _ | _) | c <;> rfl
variable (D) in
def ideal' (bad : Party → Prop) (c : Option Party) (x : Λ.Ask) (z : Λ.W.Dealt × List (In Λ)) :
    Prog (Oracle ⊕ G) Ans (x.Ans × Λ.W.Dealt × List (In Λ)) := (fun y => (y.1, z.1, y.2)) <$> Λ.serve D (fun o => call (Sum.inl o))
  (fun c => (Λ.W.answer z.1 c).via fun o => call (Sum.inr o)) (Λ.W.shown (· ∈ D) bad z.1) bad c x z.2
variable (D) in
def link' (bad : Party → Prop) (i : Party) : (x : (Oracle ⊕ G) ⊕ Λ.Ask) → Λ.W.Dealt × List (In Λ) →
    Prog (Oracle ⊕ G) Ans (Two Ans Ask.Ans x × Λ.W.Dealt × List (In Λ))
  | .inl x, z => (·, z) <$> call x
  | .inr x, z => ideal' D bad (some i) x z
theorem link_eq (bad i) : (Λ.scheme D).link bad i = link' D bad i := by funext x z; cases x <;> rfl
theorem step_real (i : Party) (x keys) (p : Λ.Code α) (bad : Party → Prop) (h : ¬ bad i) (l) :
    fixed g ((p.via (Λ.calls (fun z => call (R := Two Ans Ask.Ans) (Sum.inl (Sum.inl z)))
      (fun c => call (R := Two Ans Ask.Ans) (Sum.inr (Ask.test c))) x keys)).serve (link' D bad i) (k, l)) =
    (fixed (answers (values g x keys) (tests k i)) p).map (·, k, l) := by
  have one (c l) : fixed g ((Λ.calls (fun z => call (R := Two Ans Ask.Ans) (Sum.inl (Sum.inl z)))
      (fun c => call (R := Two Ans Ask.Ans) (Sum.inr (Ask.test c))) x keys c).serve (link' D bad i) (k, l)) =
      PMF.pure (answers (values g x keys) (tests k i) c, k, l) := by
    rcases c with (_ | _ | _) | c
    iterate 3 rfl
    refine (congrArg (fixed g) (serve_call (link' D bad i) (Sum.inr (Ask.test c)) (k, l))).trans ?_
    simp only [link', ideal', serve, Option.elim, if_neg h]; rfl
  rw [serve_via, fixed_serve', ← lawWith_still]
  refine lawWith_congr (Inv := (·.1 = k)) (fun c z e => ?_) (fun c z e r hr => ?_) p rfl
  · obtain ⟨_, l⟩ := z; obtain rfl : _ = k := e
    exact one c l
  · obtain ⟨_, l⟩ := z; obtain rfl : _ = k := e
    rw [one] at hr
    exact congrArg (·.2.1) ((PMF.mem_support_pure_iff _ _).1 hr)
variable (C) in
/-- The answers of the resource to the adversary. -/
def served (bad : Party → Prop) (c : Option Party) : (x : Λ.Ask) → List (In Λ) × Λ.W.Book → x.Ans × List (In Λ) × Λ.W.Book
  | .shown, z => (Λ.W.shown (· ∈ D) (· ∈ C) k, z)
  | .evaluate e γ q, z => if e ∈ Λ.lists.members ∧ e ∉ D then match eval (left g) (Λ.evaluate γ q) with
      | (_, none) => (none, z)
      | (h, some y) => (some (y.1, Λ.W.vouch (k.2.1 e) e y.2), h ++ z.1, (e, y.2) :: z.2.1, z.2.2)
    else (none, z)
  | .test _, z => (False, z)
theorem serve_joint {bad : Party → Prop} {c : Option Party} (h : ∀ i ∈ c, bad i) (x : Λ.Ask) (l b) :
    fixed g ((Λ.serve D (fun z => call (R := Two Vouchers.Use.Ans Oracle.Ans) (Sum.inr z))
      (fun c => call (R := Two Vouchers.Use.Ans Oracle.Ans) (Sum.inl c)) (Λ.W.shown (· ∈ D) (· ∈ C) k) bad c x l).serve (below k) b) =
    let y := served (D := D) C g k bad c x (l, b); PMF.pure ((y.1, y.2.1), y.2.2) := by
  rcases x with _ | ⟨e, γ, q⟩ | t
  · rfl
  · simp only [serve, served]
    split_ifs
    · rw [serve_seq, below_ora, bind_map_left, fixed_bind, fixed_left, fixed_eval _ (noDraw_evaluate γ q), PMF.pure_bind]
      rcases eval (left g) (Λ.evaluate γ q) with ⟨h, _ | y⟩ <;> rfl
    · rfl
  · rcases c with _ | i
    · rfl
    · simp only [serve, served, Option.elim, if_pos (h i rfl)]; rfl
theorem serve_real {bad : Party → Prop} {c : Option Party} (h : ∀ i ∈ c, bad i) (e : ∀ i, bad i ↔ i ∈ C) (x : Λ.Ask) (l b) :
    fixed g (ideal' D bad c x (k, l)) = let y := served (D := D) C g k bad c x (l, b); PMF.pure (y.1, k, y.2.1) := by
  obtain rfl : bad = (· ∈ C) := funext fun i => propext (e i)
  rcases x with _ | ⟨e, γ, q⟩ | t
  · rfl
  · simp only [ideal', serve, served]
    split_ifs
    · rw [_root_.map_bind, fixed_bind, fixed_left, fixed_eval _ (noDraw_evaluate γ q), PMF.pure_bind]
      rcases eval (left g) (Λ.evaluate γ q) with ⟨h, _ | y⟩ <;> rfl
    · rfl
  · rcases c with _ | i
    · rfl
    · simp only [ideal', serve, served, Option.elim, if_pos (h i rfl)]; rfl
/-- The steps that the game lets run. -/
def Runs (w : Log (Λ.scheme D)) (i : Party) (r : ℕ) (x : Command types ⊕ Input × Λ.Added) : Prop :=
  ¬ w.Corrupt i ∧ (Λ.model D).allows w i r x ∧ (x.isLeft → ∀ t, ¬ w.Started i r t)
theorem joint_step (i : Party) (r) (x : Command types ⊕ Input × Λ.Added) (u : Inner Λ D × Λ.W.Book) :
    fixed g (joint Λ D C k (.step i r x) u) = if Runs u.1.1 i r x then
    (booked (values g (u.1.2.1 i).entries (u.1.2.1 i).base.secrets.keys) (tests k i) i (Λ.move i r x (u.1.2.1 i)) u.2).map fun y =>
      (some (y.1.1, notes y.1.1), (u.1.1.add (.step i r x y.1.1 (notes y.1.1)), update u.1.2.1 i y.1.2, u.1.2.2), y.2)
    else PMF.pure (none, u) := by
  obtain ⟨⟨w, s, l⟩, b⟩ := u
  split_ifs with h
  · refine (congrArg (fun p => fixed g (_ <$> Prog.serve (below k) p b)) (if_pos h)).trans ?_
    rw [serve_map, Functor.map_map, fixed_map, step_joint]; rfl
  · exact congrArg (fun p => fixed g (_ <$> Prog.serve (below k) p b)) (if_neg h)
theorem joint_ideal (c : Option Party) (x : Λ.Ask) (u : Inner Λ D × Λ.W.Book) : fixed g (joint Λ D C k (.ideal c x) u) = PMF.pure
    (if ∀ i ∈ c, u.1.1.Corrupt i then let y := served (D := D) C g k u.1.1.Corrupt c x (u.1.2.2, u.2)
      (some y.1, (u.1.1, u.1.2.1, y.2.1), y.2.2) else (none, u)) := by
  obtain ⟨⟨w, s, l⟩, b⟩ := u
  split_ifs with h
  · refine (congrArg (fun p => fixed g (_ <$> Prog.serve (below k) p b)) (if_pos h)).trans ?_
    rw [serve_map, Functor.map_map, fixed_map, serve_joint g k h, PMF.pure_map]; rfl
  · exact congrArg (fun p => fixed g (_ <$> Prog.serve (below k) p b)) (if_neg h)
theorem real_step (i : Party) (r) (x : Command types ⊕ Input × Λ.Added) (w : Log (Λ.scheme D)) (s : Party → Λ.State) (l)
    (h : Runs w i r x) : fixed g ((Λ.model D).answer (.step i r x) ⟨w, s, k, l⟩) =
    (fixed (answers (values g (s i).entries (s i).base.secrets.keys) (tests k i)) (Λ.move i r x (s i))).map fun y =>
      (some (y.1, notes y.1), ⟨w.add (.step i r x y.1 (notes y.1)), update s i y.2, k, l⟩) := by
  refine (congrArg (fixed g) (if_pos h)).trans ((PMF.pure_bind () _).trans ((fixed_bind g _ _).trans ((PMF.pure_bind () _).trans ((fixed_bind g _ _).trans ?_))))
  have := step_real (D := D) g k i (s i).entries (s i).base.secrets.keys (Λ.move i r x (s i)) _ h.1 l
  refine (congrArg₂ PMF.bind (x' := ((fixed (answers (values g (s i).entries (s i).base.secrets.keys) (tests k i))
    (Λ.move i r x (s i))).map (·, k, l)).map fun r => (((r.1.1, notes r.1.1), r.1.2), r.2)) ?_ rfl).trans ?_
  · rw [← this, ← fixed_map, link_eq]
    exact congrArg (fixed g) (serve_map (link' D w.Corrupt i) _ (fun y : Output × Λ.State => ((y.1, notes y.1), y.2)) (k, l))
  · rw [PMF.map_comp]
    exact (PMF.bind_map _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => by
      show PMF.pure _ = PMF.pure _
      congr; exact Subsingleton.elim _ _))
theorem real_refused (i : Party) (r) (x : Command types ⊕ Input × Λ.Added) (w : Config (Λ.scheme D)) (h : ¬ Runs w.log i r x) :
    fixed g ((Λ.model D).answer (.step i r x) w) = PMF.pure (none, w) := congrArg (fixed g) (if_neg h)
theorem real_barred (c : Option Party) (x : Λ.Ask) (w : Config (Λ.scheme D)) (h : ¬ ∀ i ∈ c, w.log.Corrupt i) :
    fixed g ((Λ.model D).answer (.ideal c x) w) = PMF.pure (none, w) := congrArg (fixed g) (if_neg h)
theorem joint_abs (x : Move (Λ.scheme D)) (u : Inner Λ D × Λ.W.Book) (e : ∀ i, u.1.1.Corrupt i ↔ i ∈ C) :
    (fixed g (joint Λ D C k x u)).map (fun r => (r.1, config Λ D k r.2)) = fixed g ((Λ.model D).answer x (config Λ D k u)) := by
  rcases x with (z | z) | ⟨i, r, x⟩ | i | ⟨c, x⟩
  · exact PMF.pure_map _ _
  · exact PMF.pure_map _ _
  · refine (congrArg (PMF.map _) (joint_step g k i r x u)).trans ?_
    by_cases h : Runs u.1.1 i r x
    · rw [if_pos h]
      refine Eq.trans ?_ (real_step g k i r x _ _ _ h).symm
      rw [← lawWith_fst _ (notes' (tests k i) i) _ u.2, PMF.map_comp]
      exact PMF.map_comp _ _ _
    · rw [if_neg h]
      exact (PMF.pure_map _ _).trans (real_refused g i r x (config Λ D k u) h).symm
  · have : ¬ ((Λ.model D).corruptible (config Λ D k u).log i ∧ ¬ (config Λ D k u).log.Corrupt i) := fun h => h.1
    exact (PMF.pure_map _ _).trans (congrArg (fun y => fixed g (pure y)) (if_neg this)).symm
  · refine (congrArg (PMF.map _) (joint_ideal g k c x u)).trans ?_
    by_cases h : ∀ i ∈ c, u.1.1.Corrupt i
    · rw [if_pos h]
      refine (PMF.pure_map _ _).trans (Eq.trans ?_ ((congrArg (fixed g) (if_pos h)).trans (fixed_map g _ _)).symm)
      refine Eq.trans ?_ (congrArg (PMF.map _) (serve_real g k h e x u.1.2.2 u.2)).symm
      symm; exact PMF.pure_map _ _
    · rw [if_neg h]
      exact (PMF.pure_map _ _).trans (real_barred g c x (config Λ D k u) h).symm

/-! ## The invariant -/
variable (C) in
structure Inv (p : Party → Secrets) (u : Inner Λ D × Λ.W.Book) : Prop where
  corrupt : ∀ i, u.1.1.Corrupt i ↔ i ∈ C
  asked : ∀ y ∈ u.2.1, ∃ γ q out, (eval (left g) (Λ.evaluate γ q)).2 = some (out, y.2) ∧ (eval (left g) (Λ.evaluate γ q)).1 ⊆ u.1.2.2
  entries : ∀ i, (u.1.2.1 i).entries = k.1
  light : ∀ i ∈ Λ.light, Good (values g k.1 (p i).keys) D (p i) (u.1.2.1 i) u.2
  none : ∀ i, i ∉ Λ.light ∨ i ∈ C → (u.1.2.1 i).took = []
variable {g k}
theorem input_command {p : Secrets} {c : Command types} {x} (h : input p (.inl c) = some x) (o) : x ≠ .coinOpeners o := by
  rintro rfl
  rcases c with _ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _) <;> simp [input] at h
theorem move_heavy {f test} {i r x} {u : Λ.State} {b} (l : i ∉ Λ.light) :
    ∀ z ∈ (booked f test i (Λ.move i r x u) b).support, z.2 = b ∧ z.1.2.entries = u.entries ∧ z.1.2.took = u.took := fun z hz => by
  unfold Form.move at hz
  rcases e : input u.base.secrets (x.map id Prod.fst) with _ | x' <;> rw [e] at hz
  · rw [mem_pure hz]; exact ⟨rfl, rfl, rfl⟩
  rcases x with c | ⟨x, y⟩
  · obtain ⟨y, hy, rfl⟩ := mem_asBase hz; exact ⟨rfl, rfl, rfl⟩
  · dsimp only [Option.elim] at hz
    rw [if_neg l] at hz
    obtain ⟨y, hy, rfl⟩ := mem_asBase hz; exact ⟨rfl, rfl, rfl⟩
theorem move_light (few : Few D Λ) {f test} {i r x} {u : Λ.State} {b p} (l : i ∈ Λ.light) (h : Good f D p u b) (id' : p.id = i) :
    ∀ z ∈ (booked f test i (Λ.move i r x u) b).support, Grows b z.2 ∧ Good f D p z.1.2 z.2 ∧ z.1.2.entries = u.entries := fun z hz => by
  unfold Form.move at hz
  rcases e : input u.base.secrets (x.map id Prod.fst) with _ | x' <;> rw [e] at hz
  · rw [mem_pure hz]; exact ⟨.refl _, h, rfl⟩
  rcases x with c | ⟨x, y⟩
  · exact good_asBase h (fun _ _ _ _ _ o e' => input_command e o e'.2) z hz
  · dsimp only [Option.elim] at hz
    rw [if_pos l] at hz
    exact good_step few h id' _ _ z hz
theorem inv_step (few : Few D Λ) {p : Party → Secrets} (ids : ∀ i, (p i).id = i) (x : Move (Λ.scheme D)) (u : Inner Λ D × Λ.W.Book)
    (h : Inv C g k p u) : ∀ z ∈ (fixed g (joint Λ D C k x u)).support, Inv C g k p z.2 := fun z hz => by
  rcases x with (z' | z') | ⟨i, r, x⟩ | i | ⟨c, x⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz; exact h
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz; exact h
  · replace hz := (congrArg (z ∈ PMF.support ·) (joint_step g k i r x u)).mp hz
    by_cases run : Runs u.1.1 i r x
    swap; · rw [if_neg run] at hz; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz; exact h
    rw [if_pos run] at hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    have facts : Grows u.2 y.2 ∧ y.1.2.entries = k.1 ∧ (i ∈ Λ.light → Good (values g k.1 (p i).keys) D (p i) y.1.2 y.2) ∧
        (i ∉ Λ.light → y.1.2.took = []) := by
      by_cases l : i ∈ Λ.light
      · have good := h.light i l
        rw [h.entries i, good.secrets] at hy
        obtain ⟨a, b, c⟩ := move_light few l good (ids i) y hy
        exact ⟨a, c.trans (h.entries i), fun _ => b, fun l' => absurd l l'⟩
      · obtain ⟨a, b, c⟩ := move_heavy l y hy
        exact ⟨a ▸ .refl _, b.trans (h.entries i), fun l' => absurd l' l, fun _ => c.trans (h.none i (.inl l))⟩
    refine ⟨fun j => Iff.trans ?_ (h.corrupt j), fun s hs => h.asked s (facts.1.1 ▸ hs), fun j => ?_, fun j l => ?_, fun j l => ?_⟩
    · exact ⟨fun m => (List.mem_cons.1 m).resolve_left nofun, List.mem_cons_of_mem _⟩
    all_goals dsimp only; by_cases e : j = i
    · rw [e, update_self]; exact facts.2.1
    · rw [update_of_ne e]; exact h.entries j
    · subst e; rw [update_self]; exact facts.2.2.1 l
    · rw [update_of_ne e]; exact (h.light j l).mono facts.1.2
    · subst e; rw [update_self]; exact facts.2.2.2 (l.resolve_right fun c => run.1 ((h.corrupt j).2 c))
    · rw [update_of_ne e]; exact h.none j l
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz; exact h
  · replace hz := (PMF.mem_support_pure_iff _ _).1 ((congrArg (z ∈ PMF.support ·) (joint_ideal g k c x u)).mp hz)
    split_ifs at hz
    swap; · subst hz; exact h
    subst hz
    rcases x with _ | ⟨e, γ, q⟩ | t
    · exact h
    · simp only [served]
      split_ifs
      swap; · exact h
      rcases ev : eval (left g) (Λ.evaluate γ q) with ⟨l, _ | y⟩
      · exact h
      refine ⟨h.corrupt, fun s hs => ?_, h.entries, fun i l => (h.light i l).mono (List.Subset.refl _), h.none⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨γ, q, y.1, by rw [ev], by rw [ev]; exact List.subset_append_left _ _⟩
      · obtain ⟨γ', q', out, a, b⟩ := h.asked s hs
        exact ⟨γ', q', out, a, List.Subset.trans b (List.subset_append_right _ _)⟩
    · exact h
end Graupel.Outside.Truth
