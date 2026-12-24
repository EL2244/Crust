import Nilas.Proof.UHandsOffAbove
/-! # Step D, moves off run `u`: the right host's code is the left one's with run `u` put back -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ}

/-! ## The game's own steps -/
/-- The state with run `u`'s record `ro`. -/
def putU (u : ℕ) (ro : Option (Run I.PK P.b)) (g : State P I) : State P I := { g with runs := update g.runs u ro }
/-- The move does not concern run `u`, whose party in either record is `pu`. -/
def HostOff (u : ℕ) (pu : Option ℕ) (g : State P I) : Move P I → Prop
  | .offer .. => g.next ≠ u
  | .open ℓ .. => ℓ ≠ u
  | .commit ℓ => ℓ ≠ u
  | .finish ℓ _ => ℓ ≠ u
  | .reveal ℓ .. => ℓ ≠ u
  | .answer ℓ .. => ℓ ≠ u
  | .corrupt p => pu ≠ some p
  | _ => True
variable {u : ℕ} {ro : Option (Run I.PK P.b)} {g : State P I}
theorem onRun_putU {α : Type} {ℓ : ℕ} (ne : ℓ ≠ u) (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)) :
    onRun P I ℓ (putU u ro g) f = (fun y => (y.1, putU u ro y.2)) <$> onRun P I ℓ g f := by
  have e : (putU u ro g).runs ℓ = g.runs ℓ := update_of_ne ne ..
  have ec : (putU u ro g).corrupt = g.corrupt := rfl
  unfold onRun
  rw [e, ec]
  split
  · split_ifs
    · rfl
    · simp only [_root_.map_bind, map_pure]
      refine congrArg _ (funext fun x => congrArg pure (Prod.ext rfl ?_))
      simp only [putU]; congr 1; exact update_comm (Ne.symm ne) ..
  · rfl
/-- **The game's host leaves run `u` as it is.** -/
theorem host_putU (a : Rho × Mat) (x : Move P I) {pu : Option ℕ} (hx : HostOff u pu g x)
    (hro : ro.map (·.p) = pu) (hg : (g.runs u).map (·.p) = pu) :
    Nilas.host P I a x (putU u ro g) = (fun y => (y.1, putU u ro y.2)) <$> Nilas.host P I a x g := by
  cases x with
  | point x => simp only [Nilas.host, Functor.map_map]
  | offer p L i =>
    have hn : g.next ≠ u := hx
    simp only [Nilas.host, show (putU u ro g).keys = g.keys from rfl, show (putU u ro g).corrupt = g.corrupt from rfl,
      show (putU u ro g).next = g.next from rfl]
    cases hk : g.keys[p]? with
    | none => simp only [map_pure]
    | some k =>
      dsimp only
      by_cases c : p ∉ g.corrupt ∧ L.Ok ∧ L.t = P.T ∧ L.key i = some k.1
      · simp only [if_pos c, _root_.map_bind, map_pure]
        refine congrArg _ (funext fun s => congrArg _ (funext fun op => congrArg _ (funext fun y => congrArg pure ?_)))
        refine Prod.ext rfl ?_
        simp only [putU]
        congr 1
        exact update_comm (Ne.symm hn) ..
      · simp only [if_neg c, map_pure]
  | «open» ℓ S ds salt sum terms => exact onRun_putU hx _
  | commit ℓ =>
    simp only [Nilas.host, _root_.map_bind]
    exact congrArg _ (funext fun y => congrArg _ (funext fun op => onRun_putU hx _))
  | finish ℓ ops =>
    simp only [Nilas.host, _root_.map_bind, onRun_putU hx, bind_map_left]
    refine congrArg _ (funext fun x => ?_)
    have e : (putU u ro g).runs ℓ = g.runs ℓ := update_of_ne hx ..
    split
    · simp only [e, _root_.map_bind, map_pure]
    · simp only [map_pure]
  | reveal ℓ n salt ds sum ctx M =>
    simp only [Nilas.host, _root_.map_bind, onRun_putU hx, bind_map_left, map_pure]
    refine congrArg _ (funext fun x => congrArg pure (Prod.ext rfl ?_))
    have e : (putU u ro g).runs ℓ = g.runs ℓ := update_of_ne hx ..
    have e' : (putU u ro x.2).runs ℓ = x.2.runs ℓ := update_of_ne hx ..
    dsimp only
    rw [e, e']
    split <;> rfl
  | answer ℓ n ops => exact onRun_putU hx _
  | other p ctx M =>
    simp only [Nilas.host, show (putU u ro g).keys = g.keys from rfl, show (putU u ro g).corrupt = g.corrupt from rfl]
    cases hk : g.keys[p]? with
    | none => simp only [map_pure]
    | some k =>
      dsimp only
      split_ifs
      · simp only [Functor.map_map]
      · simp only [map_pure]
  | corrupt p =>
    simp only [Nilas.host, show (putU u ro g).keys = g.keys from rfl, show (putU u ro g).next = g.next from rfl]
    cases hk : g.keys[p]? with
    | none => simp only [map_pure]
    | some k =>
      simp only [map_pure]
      refine congrArg pure (Prod.ext ?_ rfl)
      dsimp only
      congr 2
      refine List.filterMap_congr fun ℓ _ => ?_
      by_cases c : ℓ = u
      · subst c
        simp only [putU, update_self]
        have hp : pu ≠ some p := hx
        have k1 : ∀ r ∈ ro, r.p ≠ p := fun r m e => by
          rw [Option.mem_def] at m; rw [m] at hro; exact hp (hro.symm.trans (by simp [e]))
        have k2 : ∀ r ∈ g.runs ℓ, r.p ≠ p := fun r m e => by
          rw [Option.mem_def] at m; rw [m] at hg; exact hp (hg.symm.trans (by simp [e]))
        rcases h1 : ro with _ | r1 <;> rcases h2 : g.runs ℓ with _ | r2
        · rfl
        · simp [Option.filter, k2 r2 h2]
        · simp [Option.filter, k1 r1 h1]
        · simp [Option.filter, k1 r1 h1, k2 r2 h2]
      · simp only [putU, update_of_ne c]

/-! ## The box's code of the game -/
/-- The held state with run `u`'s record `ro`. -/
def putUH (u : ℕ) (ro : Option (Run I.PK P.b)) (s : Held P I) : Held P I := (s.1, putU u ro s.2)
theorem put_putUH {s : Held P I} {ℓ : ℕ} (ne : ℓ ≠ u) (r : Run I.PK P.b) :
    (putUH u ro s).put ℓ r = putUH u ro (s.put ℓ r) := by
  simp only [putUH, putU, Held.put]
  congr 2
  exact update_comm (Ne.symm ne) ..
theorem showShareBox_putUH {s : Held P I} {ℓ : ℕ} (ne : ℓ ≠ u) (r : Run I.PK P.b) :
    showShareBox P I U ℓ r (putUH u ro s) = (fun y => (y.1, putUH u ro y.2)) <$> showShareBox P I U ℓ r s := by
  simp only [showShareBox, _root_.map_bind, map_pure, put_putUH ne]
theorem showNonceBox_putUH {s : Held P I} {ℓ : ℕ} (ne : ℓ ≠ u) (r : Run I.PK P.b) (k e) :
    showNonceBox P I U ℓ r k e (putUH u ro s) = (fun y => (y.1, putUH u ro y.2)) <$> showNonceBox P I U ℓ r k e s := by
  simp only [showNonceBox, _root_.map_bind, map_pure, put_putUH ne]
theorem fold_putUH {Q : Type} {R : Q → Type} {f : Held P I → ℕ → Prog Q R (Held P I)}
    (l : List ℕ) (hf : ∀ s k, f (putUH u ro s) k = putUH u ro <$> f s k) (s : Held P I) :
    l.foldlM f (putUH u ro s) = putUH u ro <$> l.foldlM f s := by
  induction l generalizing s with
  | nil => rfl
  | cons k l ih =>
    simp only [List.foldlM_cons, hf, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun t => ih t)
/-- One step of the fold that shows the nonces of run `ℓ`. -/
theorem step_putUH {ℓ : ℕ} (ne : ℓ ≠ u) (s : Held P I) (k : ℕ) :
    (match (putUH u ro s).2.runs ℓ with
      | some r => match r.nonces k with
        | some e => if e.bound.isSome then pure (putUH u ro s) else (·.2) <$> showNonceBox P I U ℓ r k e (putUH u ro s)
        | none => pure (putUH u ro s)
      | none => pure (putUH u ro s) : Steps.Boxed P I U (Held P I)) =
    putUH u ro <$> (match s.2.runs ℓ with
      | some r => match r.nonces k with
        | some e => if e.bound.isSome then pure s else (·.2) <$> showNonceBox P I U ℓ r k e s
        | none => pure s
      | none => pure s) := by
  have e : (putUH u ro s).2.runs ℓ = s.2.runs ℓ := update_of_ne ne ..
  rw [e]
  split
  · split
    · split_ifs
      · rfl
      · rw [showNonceBox_putUH ne, Functor.map_map, Functor.map_map]
    · rfl
  · rfl
theorem showRunBox_putUH {s : Held P I} {ℓ : ℕ} (ne : ℓ ≠ u) :
    showRunBox P I U (putUH u ro s) ℓ = putUH u ro <$> showRunBox P I U s ℓ := by
  have e : (putUH u ro s).2.runs ℓ = s.2.runs ℓ := update_of_ne ne ..
  unfold showRunBox
  rw [e]
  split
  · rfl
  · rename_i r _
    split
    · rw [showShareBox_putUH ne, Functor.map_map, Functor.map_map]
    · apply fold_putUH
      intro t k
      exact step_putUH ne t k

theorem fold_putUH_on {Q : Type} {R : Q → Type} {f : Held P I → ℕ → Prog Q R (Held P I)}
    (l : List ℕ) (hf : ∀ s, ∀ k ∈ l, f (putUH u ro s) k = putUH u ro <$> f s k) (s : Held P I) :
    l.foldlM f (putUH u ro s) = putUH u ro <$> l.foldlM f s := by
  induction l generalizing s with
  | nil => rfl
  | cons k l ih =>
    simp only [List.foldlM_cons, hf s k List.mem_cons_self, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun t => ih (fun s k m => hf s k (List.mem_cons_of_mem _ m)) t)
/-- Showing the commitments of run `ℓ` leaves run `u`. -/
theorem showRunBox_keep {ℓ : ℕ} (ne : ℓ ≠ u) (s : Held P I) :
    Leaves (fun y => y.2.runs u = s.2.runs u) (showRunBox P I U s ℓ) := by
  have put (t : Held P I) (r) : (t.put ℓ r).2.runs u = t.2.runs u := update_of_ne (Ne.symm ne) ..
  unfold showRunBox
  split
  · rfl
  · split
    · exact Leaves.map _ (leaves_seq _ fun _ => put _ _)
    · suffices h : ∀ l : List ℕ, ∀ t : Held P I, t.2.runs u = s.2.runs u → Leaves (fun y => y.2.runs u = s.2.runs u)
          (l.foldlM (fun d k => match d.2.runs ℓ with
            | some r => match r.nonces k with
              | some e => if e.bound.isSome then pure d else (·.2) <$> showNonceBox P I U ℓ r k e d
              | none => pure d
            | none => pure d) t) from h _ s rfl
      intro l
      induction l with
      | nil => exact fun t h => h
      | cons k l ih =>
        intro t h
        simp only [List.foldlM_cons]
        refine Leaves.bind (P := fun y => y.2.runs u = s.2.runs u) ?_ fun y hy => ih y hy
        split
        · split
          · split_ifs
            · exact h
            · exact Leaves.map _ (leaves_seq _ fun _ => (put _ _).trans h)
          · exact h
        · exact h

theorem step_putUH' (x : Move P I) {s : Held P I} {pu : Option ℕ} (hx : HostOff u pu s.2 x) (hro : ro.map (·.p) = pu)
    (hg : (s.2.runs u).map (·.p) = pu) :
    Plan.step P I x (putUH u ro s) = (fun y => (y.1, putUH u ro y.2)) <$> Plan.step P I x s := by
  simp only [Plan.step, putUH]
  rw [host_putU _ x hx hro hg, Hop.via_map, Functor.map_map, Functor.map_map]
theorem plain_putUH (x : Move P I) {s : Held P I} {pu : Option ℕ} (hx : HostOff u pu s.2 x) (hro : ro.map (·.p) = pu)
    (hg : (s.2.runs u).map (·.p) = pu) :
    Steps.plain P I U x (putUH u ro s) = (fun y => (y.1, putUH u ro y.2)) <$> Steps.plain P I U x s := by
  simp only [Steps.plain, step_putUH' x hx hro hg, Hop.via_map]
/-- **The box's code of the game leaves run `u` as it is.** -/
theorem boxHost_putUH (x : Move P I) {s : Held P I} {pu : Option ℕ} (hx : HostOff u pu s.2 x) (hro : ro.map (·.p) = pu)
    (hg : (s.2.runs u).map (·.p) = pu) :
    boxHost P I U x (putUH u ro s) = (fun y => (y.1, putUH u ro y.2)) <$> boxHost P I U x s := by
  have ek : (putUH u ro s).2.keys = s.2.keys := rfl
  have ec : (putUH u ro s).2.corrupt = s.2.corrupt := rfl
  have en : (putUH u ro s).2.next = s.2.next := rfl
  have ea : (putUH u ro s).1 = s.1 := rfl
  cases x with
  | point x => simp only [boxHost, Functor.map_map]
  | offer p L i =>
    have hn : s.2.next ≠ u := hx
    simp only [boxHost, ek, ec, en, ea]
    cases hk : s.2.keys[p]? with
    | none => simp only [map_pure]; try rfl
    | some k =>
      dsimp only
      by_cases c : p ∉ s.2.corrupt ∧ L.Ok ∧ L.t = P.T ∧ L.key i = some k.1
      · simp only [if_pos c, _root_.map_bind]
        refine congrArg _ (funext fun h => congrArg _ (funext fun v => ?_))
        split
        · simp only [map_pure]
          refine congrArg pure (Prod.ext rfl (Prod.ext rfl ?_))
          simp only [putUH, putU]
          congr 1
          exact update_comm (Ne.symm hn) ..
        · simp only [map_pure]; try rfl
      · simp only [if_neg c, map_pure]; try rfl
  | «open» ℓ S ds salt sum terms =>
    have ne : ℓ ≠ u := hx
    have er : (putUH u ro s).2.runs ℓ = s.2.runs ℓ := update_of_ne ne ..
    simp only [boxHost, er, ec]
    split
    · rename_i r _
      by_cases hc : r.p ∈ s.2.corrupt
      · simp only [if_pos hc, map_pure]; try rfl
      · simp only [if_neg hc, _root_.map_bind]
        refine congrArg _ (funext fun y => ?_)
        split
        · simp only [_root_.map_bind]
          refine congrArg _ (funext fun _ => ?_)
          rw [showShareBox_putUH ne, Functor.map_map, Functor.map_map]
        · simp only [map_pure, put_putUH ne]
    · simp only [map_pure]; try rfl
  | commit ℓ =>
    have ne : ℓ ≠ u := hx
    have er : (putUH u ro s).2.runs ℓ = s.2.runs ℓ := update_of_ne ne ..
    simp only [boxHost, er, ec, ea]
    split
    · rename_i r _
      by_cases hc : r.p ∈ s.2.corrupt
      · simp only [if_pos hc, map_pure]; try rfl
      · simp only [if_neg hc]
        split
        · by_cases hm : r.made < P.cap
          · simp only [if_pos hm, _root_.map_bind]
            refine congrArg _ (funext fun v => ?_)
            split
            · simp only [map_pure, put_putUH ne]
            · simp only [map_pure]; try rfl
          · simp only [if_neg hm, map_pure]; try rfl
        · simp only [map_pure]; try rfl
    · simp only [map_pure]; try rfl
  | reveal ℓ n salt ds sum ctx M =>
    have ne : ℓ ≠ u := hx
    have er : (putUH u ro s).2.runs ℓ = s.2.runs ℓ := update_of_ne ne ..
    simp only [boxHost, er, ea]
    split
    · rename_i r _
      by_cases hc : r.p ∈ s.2.corrupt
      · simp only [if_pos (show r.p ∈ (putUH u ro s).2.corrupt from hc), if_pos hc, map_pure]; try rfl
      · simp only [if_neg (show r.p ∉ (putUH u ro s).2.corrupt from hc), if_neg hc, _root_.map_bind]
        refine congrArg _ (funext fun y => ?_)
        split
        · simp only [_root_.map_bind]
          refine congrArg _ (funext fun _ => ?_)
          rw [show ∀ L, ((s.1, { (putUH u ro s).2 with log := L }) : Held P I) = putUH u ro (s.1, { s.2 with log := L })
            from fun _ => rfl, showNonceBox_putUH ne, Functor.map_map, Functor.map_map]
          rfl
        · simp only [map_pure, put_putUH ne]
    · simp only [map_pure]; try rfl
  | corrupt p =>
    have hp : pu ≠ some p := hx
    simp only [boxHost, en, ec]
    have ef : (List.range s.2.next).filter (fun ℓ => p ∉ s.2.corrupt ∧ ∃ r, (putUH u ro s).2.runs ℓ = some r ∧ r.p = p) =
        (List.range s.2.next).filter (fun ℓ => p ∉ s.2.corrupt ∧ ∃ r, s.2.runs ℓ = some r ∧ r.p = p) := by
      refine List.filter_congr fun ℓ _ => ?_
      by_cases c : ℓ = u
      · subst c
        have n1 : ¬ ∃ r, ro = some r ∧ r.p = p := fun ⟨r, m, e⟩ => hp (by rw [← hro, m]; simp [e])
        have n2 : ¬ ∃ r, s.2.runs ℓ = some r ∧ r.p = p := fun ⟨r, m, e⟩ => hp (by rw [← hg, m]; simp [e])
        simp only [putUH, putU, update_self]
        simp [n1, n2]
      · simp only [putUH, putU, update_of_ne c]
    have away : ∀ k ∈ (List.range s.2.next).filter (fun ℓ => p ∉ s.2.corrupt ∧ ∃ r, s.2.runs ℓ = some r ∧ r.p = p), k ≠ u := by
      intro k m e
      rw [e] at m
      have m' := (List.mem_filter.1 m).2
      simp only [decide_eq_true_eq] at m'
      obtain ⟨-, r, hr, hrp⟩ := m'
      exact hx (by rw [← hg, hr]; simp [hrp])
    have keeps : ∀ l : List ℕ, (∀ k ∈ l, k ≠ u) → ∀ t : Held P I,
        Leaves (fun y : Held P I => y.2.runs u = t.2.runs u) (l.foldlM (showRunBox P I U) t) := by
      intro l
      induction l with
      | nil => exact fun _ t => rfl
      | cons k l ih =>
        intro hl t
        simp only [List.foldlM_cons]
        exact Leaves.bind (showRunBox_keep (hl k List.mem_cons_self) t) fun y hy =>
          (ih (fun k m => hl k (List.mem_cons_of_mem _ m)) y).mono fun z hz => hz.trans hy
    rw [ef, fold_putUH_on _ (fun t k m => showRunBox_putUH (away k m)), bind_map_left, _root_.map_bind]
    refine bind_congr_leaves (keeps _ away s) fun t ht => ?_
    exact plain_putUH (.corrupt p) (show pu ≠ some p from hp) hro (by rw [ht]; exact hg)
  | finish ℓ ops => exact plain_putUH _ hx hro hg
  | answer ℓ n ops => exact plain_putUH _ hx hro hg
  | other p ctx M => exact plain_putUH _ hx hro hg

/-! ## The handles that the box's code commits to -/
/-- Every commitment of the code is under a handle of `A`. -/
def CommitsIn (A : Set (Handle P U)) {α : Type} : Steps.Boxed P I U α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, CommitsIn A (k b)
  | .ask (.inl c) k => (∀ h x p f, c = .commit h x p f → h ∈ A) ∧ ∀ r, CommitsIn A (k r)
  | .ask (.inr _) k => ∀ r, CommitsIn A (k r)
theorem CommitsIn.bind {A : Set (Handle P U)} {α β : Type} {p : Steps.Boxed P I U α} {f : α → Steps.Boxed P I U β}
    (hp : CommitsIn A p) (hf : ∀ a, CommitsIn A (f a)) : CommitsIn A (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    rcases x with c | z
    · exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    · exact fun r => ih r (hp r)
theorem CommitsIn.map {A : Set (Handle P U)} {α β : Type} {p : Steps.Boxed P I U α} (f : α → β) (hp : CommitsIn A p) :
    CommitsIn A (f <$> p) := hp.bind fun _ => trivial
theorem CommitsIn.pure {A : Set (Handle P U)} {α : Type} (a : α) : CommitsIn A (pure a : Steps.Boxed P I U α) := trivial
theorem CommitsIn.own {A : Set (Handle P U)} (x : Point I.PK P.b) : CommitsIn A (routeOwn P I U x) := by
  cases x with
  | share h i op => exact ⟨(by intro _ _ _ _ e; cases e), fun _ => trivial⟩
  | nonce h i op => exact ⟨(by intro _ _ _ _ e; cases e), fun _ => trivial⟩
  | _ => exact fun _ => trivial
theorem CommitsIn.via {A : Set (Handle P U)} {α : Type} (p : Code I.PK P.b α) : CommitsIn A (p.via (routeOwn P I U)) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact (CommitsIn.own x).bind fun r => ih r
theorem CommitsIn.showAt {A : Set (Handle P U)} (ℓ k : ℕ) : CommitsIn A (Steps.showAt P I U ℓ k) := by
  unfold Steps.showAt; split
  · exact ⟨(by intro _ _ _ _ e; cases e), fun _ => trivial⟩
  · trivial
theorem CommitsIn.notes {A : Set (Handle P U)} (label : ℕ → Label) (S : List ℕ) (ds : List Dig) :
    CommitsIn A (Steps.notes P I U label S ds) := by
  unfold Steps.notes
  induction S.zip ds with
  | nil => trivial
  | cons x l ih => exact CommitsIn.bind ⟨(by intro _ _ _ _ e; cases e), fun _ => trivial⟩ fun _ => ih
theorem CommitsIn.showRunBox {A : Set (Handle P U)} (s : Held P I) (ℓ : ℕ) : CommitsIn A (Steps.showRunBox P I U s ℓ) := by
  unfold Steps.showRunBox
  split
  · trivial
  · split
    · exact CommitsIn.map _ ((CommitsIn.showAt ℓ 0).bind fun _ => trivial)
    · suffices h : ∀ (l : List ℕ) (t : Held P I), CommitsIn A (l.foldlM (fun d k => match d.2.runs ℓ with
          | some r => match r.nonces k with
            | some e => if e.bound.isSome then Pure.pure d else (·.2) <$> showNonceBox P I U ℓ r k e d
            | none => Pure.pure d
          | none => Pure.pure d) t) from h _ s
      intro l
      induction l with
      | nil => exact fun _ => trivial
      | cons k l ih =>
        intro t
        simp only [List.foldlM_cons]
        refine CommitsIn.bind ?_ fun y => ih y
        split
        · split
          · split_ifs
            · trivial
            · exact CommitsIn.map _ ((CommitsIn.showAt ℓ _).bind fun _ => trivial)
          · trivial
        · trivial
theorem CommitsIn.commitAt {A : Set (Handle P U)} {ℓ k : ℕ} (hA : ∀ h, handle P U ℓ k = some h → h ∈ A) (x p f) :
    CommitsIn A (Steps.commitAt P I U ℓ k x p f) := by
  unfold Steps.commitAt
  split
  · rename_i h e
    exact ⟨fun h' _ _ _ c => by cases c; exact hA _ e, fun _ => trivial⟩
  · trivial
/-- A move off run `u` commits under handles of other runs. -/
theorem commits_boxHost (x : Move P I) {s : Held P I} {pu : Option ℕ} (hx : HostOff u pu s.2 x) :
    CommitsIn {h : Handle P U | h.1.val ≠ u} (boxHost P I U x s) := by
  have away {ℓ k : ℕ} (ne : ℓ ≠ u) : ∀ h, handle P U ℓ k = some h → h ∈ {h : Handle P U | h.1.val ≠ u} :=
    fun h e => by show h.1.val ≠ u; rw [(handle_eq.1 e).1]; exact ne
  cases x with
  | point x =>
    refine CommitsIn.map _ ?_
    cases x with
    | share h i op => exact ⟨(by intro _ _ _ _ e; cases e), fun _ => trivial⟩
    | nonce h i op => exact ⟨(by intro _ _ _ _ e; cases e), fun _ => trivial⟩
    | _ => exact fun _ => trivial
  | offer p L i =>
    simp only [boxHost]
    split
    · split_ifs
      · exact (CommitsIn.own _).bind fun _ => (CommitsIn.commitAt (away hx) _ _ _).bind fun v => by split <;> trivial
      · trivial
    · trivial
  | «open» ℓ S ds salt sum terms =>
    simp only [boxHost]
    split
    · split_ifs
      · trivial
      · refine (CommitsIn.via _).bind fun y => ?_
        split
        · exact (CommitsIn.notes _ _ _).bind fun _ => CommitsIn.map _ ((CommitsIn.showAt _ _).bind fun _ => trivial)
        · trivial
    · trivial
  | commit ℓ =>
    simp only [boxHost]
    split
    · rename_i r _
      by_cases hc : r.p ∈ s.2.corrupt
      · simp only [if_pos hc]; trivial
      · simp only [if_neg hc]
        split
        · by_cases hm : r.made < P.cap
          · simp only [if_pos hm]
            exact (CommitsIn.commitAt (away hx) _ _ _).bind fun v => by split <;> trivial
          · simp only [if_neg hm]; trivial
        · trivial
    · trivial
  | reveal ℓ n salt ds sum ctx M =>
    simp only [boxHost]
    split
    · split_ifs
      · trivial
      · refine (CommitsIn.via _).bind fun y => ?_
        split
        · exact (CommitsIn.notes _ _ _).bind fun _ => CommitsIn.map _ ((CommitsIn.showAt _ _).bind fun _ => trivial)
        · trivial
    · trivial
  | corrupt p =>
    simp only [boxHost]
    refine CommitsIn.bind ?_ fun t => CommitsIn.via _
    suffices h : ∀ (l : List ℕ) (t : Held P I), CommitsIn {h : Handle P U | h.1.val ≠ u} (l.foldlM (showRunBox P I U) t) from h _ s
    intro l
    induction l with
    | nil => exact fun _ => trivial
    | cons k l ih => exact fun t => (CommitsIn.showRunBox t k).bind fun y => ih y
  | finish ℓ ops => exact CommitsIn.via _
  | answer ℓ n ops => exact CommitsIn.via _
  | other p ctx M => exact CommitsIn.via _

/-- The deferred handles matter only at commitments. -/
theorem lateHost_agree {A : Set (Handle P U)} {J J' : Set (Handle P U)} (hJ : ∀ h ∈ A, (h ∈ J ↔ h ∈ J'))
    (c : BoxCall P U) (hc : ∀ h x p f, c = .commit h x p f → h ∈ A) (b : Box P U) :
    Veiled.lateHost J c b = Veiled.lateHost J' c b := by
  cases c with
  | commit h x p f =>
    have e := hJ h (hc h x p f rfl)
    simp only [Veiled.lateHost]
    by_cases hu : h ∈ b.used
    · simp only [if_pos hu]
    · simp only [if_neg hu]
      by_cases hj : h ∈ J
      · simp only [if_pos hj, if_pos (e.1 hj)]
      · simp only [if_neg hj, if_neg (fun c => hj (e.2 c))]
  | _ => rfl
theorem boxed_J {A : Set (Handle P U)} {J J' : Set (Handle P U)} (hJ : ∀ h ∈ A, (h ∈ J ↔ h ∈ J')) {α : Type}
    (p : Steps.Boxed P I U α) (hp : CommitsIn A p) (b : Box P U) : boxed P I U J p b = boxed P I U J' p b := by
  induction p generalizing b with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun x => ih x (hp x) b)
  | ask y k ih =>
    rcases y with c | x
    · show (Veiled.lateHost J c b).via (fun z => side P I (.inr z)) >>= (fun r => boxed P I U J (k r.1) r.2) =
        (Veiled.lateHost J' c b).via (fun z => side P I (.inr z)) >>= (fun r => boxed P I U J' (k r.1) r.2)
      rw [lateHost_agree hJ c hp.1 b]
      exact congrArg _ (funext fun r => ih r.1 (hp.2 r.1) r.2)
    · show ((·, b) <$> point P I x) >>= (fun r => boxed P I U J (k r.1) r.2) =
        ((·, b) <$> point P I x) >>= (fun r => boxed P I U J' (k r.1) r.2)
      exact congrArg _ (funext fun r => ih r.1 (hp r.1) r.2)
theorem boxed_map {J : Set (Handle P U)} {α β : Type} (f : α → β) (p : Steps.Boxed P I U α) (b : Box P U) :
    boxed P I U J (f <$> p) b = (fun y => (f y.1, y.2)) <$> boxed P I U J p b := by
  unfold boxed
  rw [← bind_pure_comp]
  exact (Law.serve_bind p _ b).trans (by rw [← bind_pure_comp]; rfl)
end Nilas.U.Hands
