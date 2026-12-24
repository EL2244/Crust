import RobustTables.Proof.Batches.Over.Basic

/-! # Runs that agree until a guess fails -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinCores (coupled_binds coupled_seq)

section General
variable {Q α β γ σ τ : Type} {R : Q → Type}
/-- A relation that holds on the whole support of the left law. -/
theorem coupled_dead {Rel : α → β → Prop} {μ : PMF α} (μ' : PMF β) (h : ∀ a ∈ μ.support, ∀ b, Rel a b) : Coupled Rel 1 0 μ μ' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  calc mean μ F ≤ mean μ (fun _ => mean μ' F') := mean_mono μ fun a ha =>
        (mean_const μ' (F a)).symm.le.trans (mean_mono μ' fun b _ => hF a b (h a ha b))
    _ = _ := mean_const ..
/-- Two hosts that agree on the unmarked calls until the left state is lost give runs that agree until then. -/
theorem run_until {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {D : σ → Prop} {Rel : σ → τ → Prop} {o : Q → Bool}
    (stays : ∀ x s, D s → ∀ a ∈ (h x s).support, D a.2)
    (step : ∀ x s t, o x = false → Rel s t → Coupled (fun a b => D a.2 ∨ (a.1 = b.1 ∧ Rel a.2 b.2)) 1 0 (h x s) (h' x t))
    (P : Prog Q R α) (hP : P.Calls o 0) {s t} (r : Rel s t) :
    Coupled (fun a b => D a.2 ∨ (a.1 = b.1 ∧ Rel a.2 b.2)) 1 0 (lawWith h P s) (lawWith h' P t) := by
  induction P generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, r⟩)
  | draw l k ih => exact coupled_binds l fun b _ => ih b (hP b) r
  | ask x k ih =>
    have hx : o x = false := by simpa using hP.1
    refine coupled_seq (step x s t hx r) ?_
    rintro ⟨a, s'⟩ ⟨b, t'⟩ (d | ⟨rfl, r'⟩)
    · exact coupled_dead _ fun y hy _ => .inl (lawWith_inv stays _ d y hy)
    · exact ih a (by simpa [hx] using hP.2 a) r'
theorem calls_none (P : Prog Q R α) : P.Calls (fun _ => false) 0 := by
  induction P with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
end General

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}
  {X : Rules F C C'} {N : ℕ} {c : Guess F} {f f₁ : (F.setting C C').Func}
theorem not_dead (f : (F.setting C C').Func) : ¬ Dead (guessOf f) f := by
  rintro ⟨-, rid, B, e, h⟩
  rcases h (decide B.spoiled) (by simp only [guessOf, e, Option.map_some]) with ⟨a, b⟩ | ⟨-, a, b⟩
  · exact of_decide_eq_false b a
  · exact a (of_decide_eq_true b)
/-- Records keep their requests, a spoil stands, and no spoil follows a pass. -/
theorem Dead.keep (d : Dead c f) (k : f₁.known = f.known) (r : ∀ rid B, f.records rid = some B → ∃ B₁, f₁.records rid = some B₁ ∧ B₁.req = B.req ∧
    (B.spoiled → B₁.spoiled) ∧ (B.first ≠ none → B₁.first ≠ none ∧ (B₁.spoiled → B.spoiled))) : Dead c f₁ := by
  obtain ⟨s, rid, B, e, h⟩ := d
  obtain ⟨B₁, e₁, q, sp, fi⟩ := r rid B e
  refine ⟨k ▸ s, rid, B₁, e₁, fun b hb => ?_⟩
  rw [q, knownAt, k] at hb
  exact (h b hb).imp (fun a => ⟨sp a.1, a.2⟩) fun a => ⟨(fi a.1).1, fun u => a.2.1 ((fi a.1).2 u), a.2.2⟩
theorem Dead.same (d : Dead c f) (k : f₁.known = f.known) (r : f₁.records = f.records) : Dead c f₁ :=
  d.keep k fun _ B e => ⟨B, r ▸ e, rfl, id, fun a => ⟨a, id⟩⟩
theorem Dead.note (d : Dead c f) {rid B₁} (k : f₁.known = f.known) (r : f₁.records = update f.records rid (some B₁))
    (h : ∀ B, f.records rid = some B → B₁.req = B.req ∧ (B.spoiled → B₁.spoiled) ∧ (B.first ≠ none → B₁.first ≠ none ∧ (B₁.spoiled → B.spoiled))) :
    Dead c f₁ := d.keep k fun rid' B e => by
  rw [r]
  by_cases a : rid' = rid
  · subst a; exact ⟨B₁, update_self .., h B e⟩
  · exact ⟨B, (update_of_ne a ..).trans e, rfl, id, fun a => ⟨a, id⟩⟩
theorem leaves_fixed {Z α : Type} {V : Z → Type} (v : (z : Z) → V z) {J : α → Prop} {x : Prog Z V α} (h : Leaves J x) : ∀ a ∈ (fixed v x).support, J a := by
  induction x with
  | ret a => intro b hb; cases (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw l k ih => intro b hb; obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih y (h y) b hy
  | ask z k ih => exact ih _ (h _)
theorem user_dead (d : Dead c f) (u) : Leaves (fun a => Dead c a.2) (user X.profile u f) := by
  cases u with
  | draw i =>
    simp only [user]; split_ifs
    · exact fun _ => d.same rfl rfl
    · exact d
  | start i x priv =>
    simp only [user]
    split
    · exact d
    · split_ifs
      · intro rid
        show Dead c (Prod.snd (ite _ _ _))
        split_ifs
        · exact d.note rfl rfl fun B e => by simp only [e, Option.getD_some]; exact ⟨trivial, id, fun a => ⟨a, id⟩⟩
        · exact d.same rfl rfl
      · exact d
  | _ => exact d.same rfl rfl
theorem adversary_dead (d : Dead c f) (z) : Leaves (fun a => Dead c a.2) (adversary matching z f) := by
  cases z with
  | hash z => exact fun _ => d
  | fix k =>
    obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 d.1
    exact d.same (by simp only [e, Option.getD_some]) rfl
  | points => exact d
  | «show» rid places => exact d
  | go i n =>
    show Dead c _
    dsimp only
    repeat' split
    all_goals exact d.same rfl rfl
  | name rid e =>
    show Dead c _
    dsimp only
    split
    · split_ifs
      · rename_i B a _
        exact d.note rfl rfl fun B' e => by cases a.symm.trans e; exact ⟨rfl, id, fun a => ⟨a, id⟩⟩
      · exact d
    · exact d
  | enter i n e offset =>
    simp only [adversary]
    repeat' split
    all_goals first | exact d | skip
    rename_i B a _ _ _ _
    exact fun _ => d.note rfl rfl fun B' e => by cases a.symm.trans e; exact ⟨rfl, id, fun a => ⟨a, id⟩⟩
  | spoil rid =>
    show Dead c (Prod.snd _)
    split
    · split_ifs with h
      · rename_i B a
        exact d.note rfl rfl fun B' e => by cases a.symm.trans e; exact ⟨rfl, fun _ => trivial, fun a => (a h.2.2).elim⟩
      · exact d
    · exact d
  | judge i n o =>
    show Dead c _
    dsimp only
    repeat' split
    all_goals first | exact d.same rfl rfl | skip
    rename_i B a _ _ _ _
    exact d.note rfl rfl fun B' e => by cases a.symm.trans e; exact ⟨rfl, id, fun _ => ⟨nofun, id⟩⟩
/-- **A guess that has failed stays so,** under each call of the functionality. -/
theorem dead_stays (h : Hashes E) (x : Lower E) (f : (F.setting C C').Func) (d : Dead c f) : ∀ a ∈ (funcHost X h x f).support, Dead c a.2 := by
  rcases x with (u | z) | z
  · exact leaves_fixed _ (user_dead d u)
  · exact leaves_fixed _ (adversary_dead d z)
  · intro a ha; cases (PMF.mem_support_pure_iff _ _).1 ha; exact d
theorem eng_dead (h : Hashes E) (z : E.Call) (e : Eng E) (d : Dead c e.2) : ∀ a ∈ (eng X h z e).support, Dead c a.2.2 := fun a ha => by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  exact lawWith_inv (dead_stays h) _ d r hr
theorem runL_dead {α : Type} (g : Fns Y E) (x : Code Y E.Call (Extra.Call.Ans E) α) (e : Eng E) (d : Dead c e.2) : ∀ a ∈ (runL X g x e).support, Dead c a.2.2 := by
  refine lawWith_inv (Inv := fun e : Eng E => Dead c e.2) (fun z e d => ?_) x d
  rcases z with z | z | z
  · exact eng_dead g.hash z e d
  all_goals intro a ha; cases (PMF.mem_support_pure_iff _ _).1 ha; exact d
theorem left_dead (g : Fns Y E) (key υ x) (l : Left Y E) (d : Dead c l.2.2) : ∀ a ∈ (left X N g key υ x l).support, Dead c a.2.2.2 := fun a ha => by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  exact runL_dead g _ _ d r hr

end RobustTables.Batch.Over
