import Ogive.Proof.Pairs.BareBox
/-! # The books are dropped -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {A : Mat} {s : Pair} (G : (terms slots Γ A s).Table)
theorem late_not_open (h : Hd slots Γ) (l : h.late) : ¬ h.Open := by cases h <;> simp_all [Hd.late, Hd.Open]
theorem late_own {h : Hd slots Γ} (l : h.late) : h.own = true := by cases h <;> simp_all [Hd.late, Hd.own]
theorem noDraw_use (l : List (Hd slots Γ)) : NoDraw (use A s l) := Terms.noDraw_makes (𝒯 := terms slots Γ A s) Hd.Open _
abbrev Made (τ τ' : (terms slots Γ A s).State) : Prop := Terms.Made (𝒯 := terms slots Γ A s) Hd.late τ τ'
theorem noDraw_route (x : Op slots Γ) : NoDraw (route A s x) := by
  cases x <;> first | exact noDraw_call _ | exact noDraw_use _ | exact noDraw_bind (noDraw_use _) fun _ => noDraw_call _ | trivial
theorem noDraw_worthOf (h : Hd slots Γ) : NoDraw (worthOf A s h) :=
  Terms.noDraw_worth Terms.noDraw_pub (fun h p m => by split_ifs at m <;> cases m; exact Terms.noDraw_cell _) _ _
theorem noDraw_bareHost (x : Op slots Γ) (T) : NoDraw (bareHost A s x T) := by
  cases x with
  | pub z => exact noDraw_map _ (noDraw_elim (Terms.noDraw_pub _) fun _ => trivial)
  | get h => exact noDraw_map _ (noDraw_worthOf h)
  | once h => exact noDraw_map _ (noDraw_worthOf h)
  | look b => exact noDraw_map _ (Terms.noDraw_values noDraw_worthOf _)
  | test t => exact noDraw_map _ (Terms.noDraw_values noDraw_worthOf _)
  | unlock l => exact noDraw_map _ (Terms.noDraw_values noDraw_worthOf _)
  | _ => trivial
theorem eval_worths {l : List (Hd slots Γ)} {d : Hd slots Γ} (m : d ∈ l) :
    eval G (Terms.values (𝒯 := terms slots Γ A s) (worthOf A s) l) d = Terms.val true G d := Terms.eval_values G m

/-- The written values agree, and a late handle that was made is shut until it is unlocked. -/
structure Bared (ℓ : Trace slots Γ) (τ : (terms slots Γ A s).State) (T : Tab (terms slots Γ A s).W) : Prop where
  written : τ.written = T
  calm : τ.Calm true G
  made : ∀ h, .make h ∈ ℓ → h ∈ τ.made
  shut : ∀ h : Hd slots Γ, h.late → h ∈ τ.made → (∀ l, .unlock l ∈ ℓ → h ∉ l) → h ∈ τ.shut
variable {G} {ℓ : Trace slots Γ} {τ : (terms slots Γ A s).State} {T : Tab (terms slots Γ A s).W}
theorem Bared.keep (b : Bared G ℓ τ T) {x : Op slots Γ} {τ' : (terms slots Γ A s).State} (m : Made τ τ') (c : τ'.Calm true G)
    (n : ∀ h, x = .make h → h ∈ τ'.made) : Bared G (x :: ℓ) τ' T :=
  ⟨m.written.trans b.written, c, fun h e => (List.mem_cons.1 e).elim (fun e => n h e.symm) fun e => m.made h (b.made h e),
    fun h l e u => (m.new h l e).elim (fun e => m.shut h (b.shut h l e fun L k => u L (List.mem_cons_of_mem _ k))) id⟩
theorem bared_step (b : Bared G ℓ τ T) (x : Op slots Γ) (f : Fine ℓ x) (n : ¬ τ.Stop) :
    (Terms.runs true G (route A s x) τ).1 = (eval G (bareHost A s x T)).1 ∧
      Bared G (x :: ℓ) (Terms.runs true G (route A s x) τ).2 (eval G (bareHost A s x T)).2 := by
  have c := b.calm.runs (route A s x)
  cases x with
  | pub z =>
    have e := Terms.made_ask (late := Hd.late) G τ z
    simp only [bareHost, eval_map]
    exact ⟨e.1.trans (b.written ▸ (Terms.eval_read G _ z).symm), b.keep e.2 c nofun⟩
  | make h =>
    have e := Terms.made_makes G late_not_open ([h].flatMap fun h => h.before ++ [h]) τ
    exact ⟨rfl, b.keep e.1 c fun _ k => by cases k; exact e.2 h (List.mem_flatMap.2 ⟨h, List.mem_singleton_self h, List.mem_append_right _ (List.mem_singleton_self h)⟩)⟩
  | get h =>
    have e := Terms.made_get G late_not_open ([h].flatMap fun h => h.before ++ [h]) τ h
    simp only [bareHost, eval_map]
    exact ⟨e.1, b.keep e.2 c nofun⟩
  | once h =>
    have e := Terms.made_get G late_not_open ([h].flatMap fun h => h.before ++ [h]) τ h
    simp only [bareHost, eval_map]
    exact ⟨e.1, b.keep e.2 c nofun⟩
  | look y =>
    have e := Terms.made_look G late_not_open (y.reads.flatMap fun h => h.before ++ [h]) τ y
    rw [show eval G (bareHost A s (.look y) T) = (_, T) from eval_map G _ _]
    exact ⟨e.1.trans ((terms slots Γ A s).view_local y _ _ fun d m => (eval_worths G m).symm), b.keep e.2 c nofun⟩
  | test t =>
    have e := Terms.made_test G late_not_open (t.uses.flatMap fun h => h.before ++ [h]) τ t
    rw [show eval G (bareHost A s (.test t) T) = (_, T) from eval_map G _ _]
    exact ⟨e.1.trans (decide_eq_decide.2 (Terms.holds_iff (𝒯 := terms slots Γ A s) fun d m => (eval_worths G m).symm)), b.keep e.2 c nofun⟩
  | unlock l =>
    have e := Terms.runs_unlock G (b.calm n) (l := l) (fun h m => ⟨b.shut h (f.2 h m).1 (b.made h (f.2 h m).2.1) (f.2 h m).2.2, late_own (f.2 h m).1⟩)
      fun d m => eval_worths G m
    rw [show eval G (bareHost A s (.unlock l) T) = ((), _) from eval_map G _ _]
    exact ⟨rfl, e.1.trans (b.written ▸ rfl), c, fun h m => e.2.1 ▸ b.made h ((List.mem_cons.1 m).resolve_left nofun),
      fun h k m u => e.2.2 h (b.shut h k (e.2.1 ▸ m) fun L e => u L (List.mem_cons_of_mem _ e)) (u l (List.mem_cons_self ..))⟩
  | note cm => exact ⟨rfl, b.keep (Terms.made_note G τ _) c nofun⟩
  | check p => exact ⟨rfl, b.keep (.refl τ) c nofun⟩
  | mark e => exact ⟨rfl, b.keep (.refl τ) c nofun⟩
theorem bare_le : Bare := by
  intro slots Γ a s B
  have e : ((terms slots Γ a.2 s).game true fun b τ => b ∧ ¬ τ.Stop).chance (boxed a s B) =
      (Game.on (Common.laws (terms slots Γ a.2 s).ν (terms slots Γ a.2 s).μ) (pure ((), Terms.State.start))
        (fun x τ => (route a.2 s x).serve (Terms.host true) τ) fun (b : Bool) τ => pure (decide (b ∧ ¬ τ.Stop))).chance fun _ => logged B := by
    rw [Terms.game, chance_on, chance_on]; simp only [play, boxed, serve_via]; congr!
  rw [e, bare, Hop.box, chance_logged, chance_logged]
  refine chance_le_fixed _ _ _ _ _ _ _ _ fun G => val_le_until (ok := fun _ => True) (fun u => u.2.Stop ∨ ¬ Sound u.1)
    (fun u t => u.1 = t.1 ∧ Bared G u.1 u.2 t.2) ?_ ?_ ?_ ?_ (tame_true B) _ _ ⟨rfl, rfl, Terms.State.calm_start, nofun, nofun⟩
  · intro x u l r m
    rw [fixed_map, Terms.fixed_runs G (noDraw_route x), PMF.pure_map, PMF.mem_support_pure_iff] at m
    subst m
    exact l.imp (fun l => Terms.runs_inv G (Inv := Terms.State.Stop) (fun x s k => (k.next _ _ _).1) _ l) fun l k => l k.2
  · intro b u l
    rw [fixed_pure, PMF.pure_apply, if_neg]
    simp only [true_eq_decide_iff, decide_eq_true_eq]; tauto
  · intro b u t r
    simp only [fixed_pure, PMF.pure_apply, ← r.1]
    split_ifs with c c'
    · exact le_rfl
    · simp only [true_eq_decide_iff, decide_eq_true_eq] at c; simp [c.1.1, c.1.2] at c'
    · exact zero_le
    · exact le_rfl
  · intro x u t _ r
    rw [fixed_map, fixed_map, Terms.fixed_runs G (noDraw_route x), fixed_eval G (noDraw_bareHost x _), PMF.pure_map, PMF.pure_map]
    by_cases c : u.2.Stop ∨ ¬ Fine u.1 x
    · refine .inl fun y m => ?_
      rw [PMF.mem_support_pure_iff] at m; subst m
      exact c.imp (fun l => Terms.runs_inv G (Inv := Terms.State.Stop) (fun x s k => (k.next _ _ _).1) _ l) fun l k => l k.1
    · rw [not_or, not_not] at c
      have := bared_step r.2 x c.2 c.1
      exact .inr (.pure ⟨this.1, by rw [r.1], this.2⟩)
end Ogive.Pairs.Sym
