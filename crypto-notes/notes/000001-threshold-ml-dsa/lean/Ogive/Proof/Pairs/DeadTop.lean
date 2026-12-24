import Ogive.Proof.Pairs.DeadMoves
/-! # Dead places are uniform -/
noncomputable section
namespace Ogive.Pairs.Sym
namespace Flat
open Classical Function Common Common.Hop
open Ogive.Front (Shadow AllListed)
open Ogive.Pairs.Front (InB)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {α β : Type} {K : Host slots Γ} (a : Rho × Mat) (s : Pair) {σ σ' : State slots Γ}
def Twin (σ σ' : State slots Γ) : Prop := σ' = { σ with keepers := fun i => (σ.keepers i).map After.flat } ∧ ∀ i, InB i → Ghost (σ.keepers i)
abbrev Twins (r r' : α × State slots Γ) : Prop := r.1 = r'.1 ∧ Twin r.2 r'.2
theorem Twin.like (h : Twin σ σ') (i) : Like (InB i) (σ.keepers i) (σ'.keepers i) := ⟨by rw [h.1], h.2 i⟩
theorem Twin.update (h : Twin σ σ') {i k k'} (l : Like (InB i) k k') :
    update σ'.keepers i k' = (fun j => (update σ.keepers i k j).map After.flat) ∧ ∀ j, InB j → Ghost (update σ.keepers i k j) := by
  refine ⟨funext fun j => ?_, fun j c => ?_⟩ <;> by_cases e : j = i
  · subst e; rw [update_self, update_self, l.1]
  · rw [update_of_ne e, update_of_ne e, h.1]
  · subst e; rw [update_self]; exact l.2 c
  · rw [update_of_ne e]; exact h.2 j c
theorem sim_at (h : Twin σ σ') (i) {p q : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)}
    (e : Sim K (p (σ.keepers i)) (q (σ'.keepers i)) (Alike (InB i))) : Sim K (σ.at i p) (σ'.at i q) Twins :=
  .map (e.mono fun r r' c => ⟨c.1, by rw [(h.update c.2).1, h.1], (h.update c.2).2⟩)
theorem Like.of {b b' : Prop} {k k' : Keeper slots Γ} (h : Like b k k') (i : b' → b) : Like b' k k' := ⟨h.1, fun c => h.2 (i c)⟩
theorem ite_bind' {c : Prop} [Decidable c] (p q : Code slots Γ α) (f : α → Code slots Γ β) :
    (if c then p else q) >>= f = if c then p >>= f else q >>= f := by split_ifs <;> rfl
theorem sim_listAt (h : Twin σ σ') (i r) : Sim K (listAt a s σ i r) (listAt a s σ' i r) Twins := by
  have l := h.like i
  have e₁ : σ'.key = σ.key := by rw [h.1]
  have e₂ : σ'.log = σ.log := by rw [h.1]
  have e₃ : σ'.live = σ.live := by rw [h.1]
  unfold listAt; rw [e₁, e₂, e₃, l.1]
  refine .orElse h <| Sim.osame ((Sim.oneed' _).mono fun _ _ r => by cases r; exacts [.some ‹_ ∧ _›.1, .none]) fun rest =>
    Sim.obind (R := fun y y' => y' = (y.1, y.2.1, y.2.2.map After.flat) ∧ (InB i → Ghost y.2.2)) ?_ fun ⟨d₁, P, k⟩ _ ⟨e, g⟩ => ?_
  · have := list_map After.flat (σ.keepers i) (.of a (sumOf a s rest)) r (·.string.isSome)
      fun _ => (⟨r.w, none, r.pid, r.S, none, fun _ => none, fun _ => none⟩ : After slots Γ)
    refine cast (congrArg (fun p => Sim K _ (run (OptionT.run p)) _) this.symm) ?_
    rw [OptionT.run_map, run_map]
    refine Sim.map_right ((Sim.run' (list_lists (σ.keepers i) _ r _ _)).mono fun y _ ⟨e, c⟩ => ?_)
    subst e
    rcases y with _ | y
    · exact .none
    obtain ⟨-, -, -, mu, l', -, e⟩ := c y rfl
    refine .some ⟨rfl, fun b d z m => ?_⟩
    rw [e] at m; dsimp only [Keeper.act, Keeper.setList] at m; rw [update_apply] at m; split_ifs at m
    · cases m; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact l.2 b d z m
  subst e
  refine Sim.olift <| (sim_seated ..).bind fun _ _ _ => (Sim.mark _).same fun _ => ?_
  have tail (live : Option (List Bool)) : Sim K _ _ Twins := (Sim.mark (.listed i d₁)).same fun _ => Sim.same
    (p := if groupOf P.p = hidden Γ then op (.get (.str r.pid P.S (.half d₁ (P.S P.p)))) else run (halfOf r.pid P.S d₁ (groupOf P.p) P.p))
    (.ite (fun _ => .op _) fun _ => .run _) fun half => (sim_via r.pid P.S P.p (P.more.string.getD 0) (.across d₁)).same fun y =>
      .pure (a := ((half, y), { σ with keepers := update σ.keepers i k, log := ⟨i, d₁, r⟩ :: σ.log, live := update σ.live d₁ live }))
        (b := ((half, y), { σ' with key := σ.key, keepers := update σ'.keepers i (k.map After.flat), log := ⟨i, d₁, r⟩ :: σ.log, live := update σ.live d₁ live }))
        ⟨rfl, by rw [(h.update ⟨rfl, g⟩).1, h.1], (h.update ⟨rfl, g⟩).2⟩
  simp only [ite_bind'] at tail
  dsimp only
  refine .ite (fun _ => Sim.same ?_ fun live => tail live) fun _ => (Sim.pure rfl).same fun live => tail live
  rw [Keeper.map_lists]
  cases k.lists d₁
  exacts [.pure rfl, .map ((sim_opening ..).mono fun _ _ e => by rw [e])]
theorem sim_answer (plain : K.Plain) (h : Twin σ σ') (m : Move slots Γ) : Sim K (answer false a s m σ) (answer true a s m σ') Twins := by
  have e₁ : σ'.key = σ.key := by rw [h.1]
  cases m with
  | deal rest => obtain ⟨rfl, g⟩ := h; refine .pure ?_; dsimp only; split_ifs <;> exact ⟨rfl, rfl, g⟩
  | toss i S J =>
    obtain ⟨rfl, g⟩ := h
    simp only [answer]; split_ifs
    exacts [.map ((Sim.sample _).mono fun _ _ e => e ▸ ⟨rfl, rfl, g⟩), .pure ⟨rfl, rfl, g⟩]
  | keep n r =>
    have h' : Twin { σ with runs := σ.runs.set n none } { σ' with runs := σ'.runs.set n none } := ⟨by rw [h.1], h.2⟩
    have e : σ'.runs = σ.runs := by rw [h.1]
    simp only [answer]; rw [e] at h' ⊢
    exact .elim (.pure ⟨rfl, h'⟩) fun x _ => sim_at h' _ (.map ((Sim.run _).mono fun _ _ e => e ▸ ⟨rfl, (h.like _).keep ..⟩))
  | commit i pid b N =>
    simp only [answer]
    refine sim_at h i (.ite (fun _ => sim_commitB i pid b N (h.like i)) fun _ => sim_run (h.like i) ?_ (fewer_commitA ..))
    rw [(h.like i).1, commitA_map]
  | «open» i pid b N cm sum link =>
    have e : σ'.attempts = σ.attempts := by rw [h.1]
    simp only [answer]; rw [e]
    refine .ite (fun _ => .map ((sim_at h i (sim_linked pid b (h.like i) link (.ite (fun _ => sim_openB a.2 i pid b N (h.like i) cm sum) fun _ =>
      sim_run (q := Ogive.open i (σ'.keepers i) pid b N cm sum) (h.like i) ?_ (fewer_open i pid b N cm sum)))).mono fun r r' c => ⟨c.1, ?_⟩)) fun _ => .pure ⟨rfl, h⟩
    · rw [(h.like i).1, open_map]
    rw [← c.1]; dsimp only; split_ifs
    exacts [⟨by rw [c.2.1], c.2.2⟩, c.2]
  | take i pid b N sd =>
    simp only [answer]
    refine sim_at h i (sim_run (h.like i) ?_ (fewer_take ..))
    rw [(h.like i).1, takeBlock_map]
  | list i r => exact sim_listAt a s h i r
  | flags i d₁ start n coin =>
    have e : σ'.live = σ.live := by rw [h.1]
    simp only [answer]; rw [e₁, e]
    exact .elim (.pure ⟨rfl, h⟩) fun rest _ => sim_at h i (.ite
      (fun c => (sim_flagsB _ _ rest i plain ((h.like i).of fun _ => c) ..).mono fun _ _ r => ⟨r.1, r.2.of fun _ => trivial⟩) fun c =>
        (sim_flagsA _ _ rest i ((h.like i).of False.elim) ..).mono fun _ _ r => ⟨r.1, r.2.of c⟩)
  | «call» i d₁ n value =>
    simp only [answer]; rw [e₁]
    refine .elim (.pure ⟨rfl, h⟩) fun rest _ => sim_at h i (.ite
      (fun c => (sim_callB plain ((h.like i).of fun _ => c) ..).mono fun _ _ r => ⟨r.1, r.2.of fun _ => trivial⟩) fun _ =>
        sim_run (h.like i) ?_ (fewer_callA ..))
    rw [(h.like i).1, callA_map _ _ _ _ _ _ _ fun _ _ => rfl]
theorem sim_verdict (h : Twin σ σ') (o) : Sim K (verdict a s o σ) (verdict a s o σ') Eq := by
  obtain ⟨rfl, -⟩ := h
  exact .elim (.pure rfl) fun _ _ => (Sim.run _).same fun _ => .ite (fun _ => (Sim.run _).same fun _ => (Sim.mark _).same fun _ => .pure rfl) fun _ => .pure rfl

/-! ## The whole run -/
def move (flat : Bool) : (x : Ora slots Γ ⊕ Move slots Γ) → State slots Γ → Code slots Γ (Reply slots Γ x × State slots Γ)
  | .inl z, σ => (·, σ) <$> run z.answer | .inr m, σ => answer flat a s m σ
def won (b : Bool) (u : Trace slots Γ × Written slots Γ) : ℝ≥0∞ := ind (b ∧ Sound u.1)
variable (K) in
def worth (flat : Bool) (B : Foe slots Γ) : Gain slots Γ (State slots Γ) := fun σ t ℓ T =>
  val (traced K) won (B.serve (reply flat a s) (σ, t) >>= fun r => Prod.fst <$> verdict a s r.1 r.2.1 r.2.2) (ℓ, T)
theorem worth_ask (flat x k σ t ℓ T) : worth K a s flat (.ask x k) σ t ℓ T = ex K (move a s flat x σ) t ℓ T fun r => worth K a s flat (k r.1) r.2 := by
  have : reply flat a s x (σ, t) = (fun y => (y.1.1, y.1.2, y.2)) <$> move a s flat x σ t := by
    cases x
    · exact (Law.bind_assoc (run _ t) (fun y => .ret ((y.1, σ), y.2)) fun y => .ret (y.1.1, y.1.2, y.2)).symm
    · rfl
  unfold worth ex
  rw [show (Prog.ask x k).serve (reply flat a s) (σ, t) = reply flat a s x (σ, t) >>= fun r => (k r.1).serve (reply flat a s) r.2 from rfl, this,
    LawfulMonad.bind_assoc, bind_map_left, val_bind']
theorem worth_le (plain : K.Plain) (B : Foe slots Γ) : ∀ σ σ' t t' ℓ ℓ' T, Twin σ σ' → Near t t' → Covers ℓ ℓ' →
    worth K a s false B σ t ℓ T ≤ worth K a s true B σ' t' ℓ' T := by
  induction B with
  | ret o =>
    intro σ σ' t t' ℓ ℓ' T h n c
    have e (flat σ t ℓ) : worth K a s flat (.ret o) σ t ℓ T = ex K (verdict a s o σ) t ℓ T fun b _ ℓ T => won b (ℓ, T) := by
      unfold worth ex
      rw [show ((Prog.ret o).serve (reply flat a s) (σ, t) >>= fun r => Prod.fst <$> verdict a s r.1 r.2.1 r.2.2) = Prod.fst <$> verdict a s o σ t from rfl,
        map_eq_pure_bind, val_bind']
      exact congrArg (val _ · _ _) (funext fun _ => funext fun _ => val_ret ..)
    rw [e, e]
    exact (sim_verdict a s h o).le n c (fun _ _ _ _ u => ind_neg fun x => u x.2) fun _ _ _ _ _ _ _ e _ c => ind_mono fun x => ⟨e ▸ x.1, c.sound x.2⟩
  | draw μ k ih => exact fun σ σ' t t' ℓ ℓ' T h n c => (val_draw ..).trans_le ((mean_mono _ fun b _ => ih b _ _ _ _ _ _ _ h n c).trans_eq (val_draw ..).symm)
  | ask x k ih =>
    intro σ σ' t t' ℓ ℓ' T h n c
    rw [worth_ask, worth_ask]
    have : Sim K (move a s false x σ) (move a s true x σ') Twins := by
      cases x
      exacts [.map ((Sim.run _).mono fun _ _ e => ⟨e, h⟩), sim_answer a s plain h _]
    exact this.le n c (fun _ _ ℓ T u => val_zero K (fun _ _ u => ind_neg fun x => u x.2) _ (ℓ, T) u)
      fun r r' _ _ _ _ _ e n c => by rw [← e.1]; exact ih _ _ _ _ _ _ _ _ e.2 n c
theorem val_logged (W : Below slots Γ Bool) (ℓ T) : val K (fun b _ => ind (b = true))
    ((fun r => decide (r.1 ∧ Sound r.2)) <$> W.serve (fun x ℓ => (·, x :: ℓ) <$> Common.call x) ℓ) T = val (traced K) won W (ℓ, T) := by
  induction W generalizing ℓ T with
  | ret b => exact (val_ret ..).trans ((ind_congr decide_eq_true_iff).trans (val_ret (traced K) won b (ℓ, T)).symm)
  | draw μ k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b ℓ T)).trans (val_draw ..).symm)
  | ask x k ih =>
    rw [val_ask (traced K), traced]
    refine (val_ask K _ x _ T).trans (Eq.trans ?_ (mean_map (K x T) _ _).symm)
    exact congrArg (mean (K x T)) (funext fun r => ih r.1 (x :: ℓ) r.2)
variable (A : Mat)
theorem noDraw_nonceOf (pid) (S : Seats slots Γ) (j) : NoDraw (nonceOf pid S j) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_ite trivial (noDraw_map _ (noDraw_call _))
theorem noDraw_valueOf (h : Hd slots Γ) : NoDraw (valueOf A s h) := by
  refine Terms.noDraw_worth (𝒯 := terms slots Γ A s) (pub := fun z => cell (.base z)) (mine := mine A) (fun _ => noDraw_call _) (fun h p m => ?_) _ _
  cases h
  case com =>
    cases m
    exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
      noDraw_bind (noDraw_each fun _ => noDraw_ite (noDraw_nonceOf _ _ _) trivial) fun _ => trivial
  all_goals simp only [mine] at m; split_ifs at m <;> cases m; exact noDraw_call _
theorem plain_cells (g : (c : Cell slots Γ) → c.Ans) : Host.Plain fun x T => fixed g (cellHost A s true x T) := by
  have key {γ δ : Type} {p : OnCells slots Γ γ} (h : NoDraw p) (f : γ → δ) : fixed g (f <$> p) = .pure (f (eval g p)) := by
    rw [fixed_eval g (noDraw_map f h), eval_map]
  have vals (l) := Terms.noDraw_values (𝒯 := terms slots Γ A s) (noDraw_valueOf s A) l
  refine ⟨fun x T c => ?_, fun h T => ?_⟩
  · cases x with
    | pub z => exact ⟨_, key (p := (T z).elim (cell (.base z)) pure) (noDraw_elim (noDraw_call _) noDraw_pure) (·, T)⟩
    | get h => exact ⟨_, key (noDraw_valueOf s A h) _⟩
    | look b =>
      refine ⟨_, key ?_ _⟩
      cases b
      exacts [noDraw_map _ (noDraw_call _), noDraw_call _, noDraw_map _ (noDraw_nonceOf _ _ _),
        noDraw_bind (noDraw_nonceOf _ _ _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial, noDraw_map _ (noDraw_nonceOf _ _ _),
        noDraw_map _ (vals _), noDraw_map _ (vals _)]
    | test t => exact ⟨_, key (vals _) _⟩
    | once h => exact c.elim
    | unlock l => exact c.elim
    | _ => exact ⟨(), rfl⟩
  · rfl
end Flat
open Common Common.Hop Flat in
theorem dead_le : Dead := fun slots Γ a s B => by
  have count : ∀ c : Cell slots Γ, Countable c.Ans := fun c => by
    cases c <;> first | infer_instance | exact Terms.countable_V (𝒯 := terms slots Γ a.2 s) _
  unfold cells Hop.box
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have key {p p' : OnCells slots Γ Bool} (h : ∀ g, fixed g p true ≤ fixed g p' true) :
      lazy (Cell.law a.2) p (fun _ => none) true ≤ lazy (Cell.law a.2) p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le (Cell.law a.2) p p' (pure false) 1 0 fun g => by rw [one_mul, add_zero]; exact (h g).trans le_self_add
  refine key fun g => ?_
  have e (W : Below slots Γ Bool) : fixed g (play (pure ((), fun _ => none)) (cellHost a.2 s true) 
      (fun b _ => pure (b && @decide True (Classical.propDecidable _))) fun _ => logged W) true =
      val (traced fun x T => fixed g (cellHost a.2 s true x T)) won W ([], fun _ => none) := by
    refine (fixed_run g (cellHost a.2 s true) (fun b _ => pure (b && @decide True (Classical.propDecidable _))) (logged W) _).trans
      (Eq.trans ?_ (val_logged W [] _))
    exact congrArg (val _ · _ _) (funext fun b => funext fun _ => by cases b <;> simp [fixed, pure])
  refine (e _).trans_le (le_of_le_of_eq ?_ (e _).symm)
  exact (worth_le a s (plain_cells s a.2 g) B .start .start .start .start [] [] _ ⟨rfl, fun _ _ _ _ e => nomatch e⟩ (.refl _)
    ⟨id, fun _ => id, fun _ m _ => m⟩)
end Ogive.Pairs.Sym
