import Graupel.Keygen.Quantum.Joins.Proof.Engine.Tracks
import Graupel.Keygen.Quantum.Joins.Proof.Plan
/-! # The table of the further oracles, in the state or among the oracles -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Function Common Whole Links _root_.Graupel.Keygen.Joins
open MoulinUnaided MoulinUnaided.EngineWire
open Links.Joins (face many)

section
variable {Z Z' β : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
/-- One table for two families is two tables. -/
theorem split_table (p : Prog (Z ⊕ Z') (Two V V') β) (T : Tab (Two V V')) :
    (lawWith (ro (laws ν ν')) p T).map (fun r => ((r.1, fun z => r.2 (.inr z)), fun z => r.2 (.inl z))) =
      lawWith (ro ν) (p.serve (keeps ν') fun z => T (.inr z)) fun z => T (.inl z) := by
  have := lawWith_abs (h := ro (laws ν ν')) (h' := under (ro ν) (keeps ν'))
    (fun T : Tab (Two V V') => ((fun z => T (.inr z) : Tab V'), (fun z => T (.inl z) : Tab V))) (fun x T => ?_) p T
  · rw [lawWith_serve]
    refine .trans ?_ (congrArg (PMF.map _) this)
    rw [PMF.map_comp]; rfl
  rcases x with z | z
  · have e : under (ro ν) (keeps ν') (.inl z) ((fun z => T (.inr z) : Tab V'), (fun z => T (.inl z) : Tab V)) =
        (ro ν z fun z => T (.inl z)).map fun r => (r.1, fun z => T (.inr z), r.2) := by
      simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    rw [e]
    rcases h : T (.inl z) with _ | v
    · rw [ro_none _ h, ro_none ν (T := fun z => T (.inl z)) h, PMF.map_comp, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (Prod.ext (funext fun y => ?_) (funext fun y => ?_))) <;> dsimp only [comp]
      · exact @update_of_ne _ _ (_) _ _ (by simp) _ _
      · rcases eq_or_ne y z with rfl | e
        exacts [(@update_self _ _ (_) ..).trans (by rw [update_self]),
          (@update_of_ne _ _ (_) _ _ (by simpa using e) _ _).trans (by rw [update_of_ne e])]
    · rw [ro_some _ h, ro_some ν (T := fun z => T (.inl z)) h, PMF.pure_map, PMF.pure_map]
  · rw [Early.keeps_cell]
    rcases h : T (.inr z) with _ | v
    · rw [ro_none _ h, ro_none ν' (T := fun z => T (.inr z)) h, PMF.map_comp, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (Prod.ext (funext fun y => ?_) (funext fun y => ?_))) <;> dsimp only [comp]
      · rcases eq_or_ne y z with rfl | e
        exacts [(@update_self _ _ (_) ..).trans (by rw [update_self]),
          (@update_of_ne _ _ (_) _ _ (by simpa using e) _ _).trans (by rw [update_of_ne e])]
      · exact @update_of_ne _ _ (_) _ _ (by simp) _ _
    · rw [ro_some _ h, ro_some ν' (T := fun z => T (.inr z)) h, PMF.pure_map, PMF.pure_map]
theorem map_ite {γ : Type} {c : Prop} {i i' : Decidable c} {f : β → γ} {a b : Prog Z V β} {a' b'} (ha : a' = f <$> a) (hb : b' = f <$> b) :
    @ite _ c i' a' b' = f <$> @ite _ c i a b := by split_ifs <;> assumption
theorem keeps_left (p : Prog Z V β) (T : Tab V') :
    (p.via fun z => (.ask (.inl z) .ret : Prog (Z ⊕ Z') (Two V V') _)).serve (keeps ν') T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
/-- Private oracles may be served before or after a change of names below. -/
theorem keeps_via {Y : Type} {W : Y → Type} (g : (y : Y) → Prog Z V (W y)) (p : Prog (Y ⊕ Z') (Two W V') β) (T : Tab V') :
    (p.via fun | .inl y => (g y).via fun z => (.ask (.inl z) .ret : Prog (Z ⊕ Z') (Two V V') _) | .inr z => .ask (.inr z) .ret).serve (keeps ν') T =
      (p.serve (keeps ν') T).via g := by
  rw [serve_via, via_serve]
  refine congrArg (p.serve · T) (funext fun x => funext fun T => ?_)
  rcases x with y | z
  · rw [keeps_left, keeps, via_map]; exact congrArg _ (bind_pure _).symm
  · rcases h : T z with _ | v <;> simp only [Prog.serve, keeps, h] <;> rfl
end

section
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {O α : Type} {RO : O → Type} {F : Later O RO Λ.Hist α} {ρ : Routing O RO} {Q : ℕ}
variable (Λ F ρ) in
abbrev All := (Λ.Name × Option Λ.Name × (F.over ρ).S) × List (Λ.Name × Links.Joins.Sitting Λ)
def set (u : All Λ F ρ) (t : Tab ρ.V) : All Λ F ρ := ((u.1.1, u.1.2.1, u.1.2.2.1, t), u.2)
theorem sit_put (x : Links.Joins.Call Λ (F.over ρ)) {s} (f : x.Fits s) (y) (g : F.S) (t t' : Tab ρ.V) :
    Links.Joins.sit Λ T N C loads (F.over ρ) x y (g, t) = (fun r => (r.1, r.2.1, r.2.2.1, t)) <$> Links.Joins.sit Λ T N C loads (F.over ρ) x y (g, t') := by
  have e : Links.Joins.front Λ T N C loads (F.over ρ) x (y.1.1, y.1.2, g, t) =
      (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, t)) <$> Links.Joins.front Λ T N C loads (F.over ρ) x (y.1.1, y.1.2, g, t') := by
    rcases x with x | z | x | ⟨i, o⟩
    · exact f.elim
    · rfl
    · rfl
    · simp only [Links.Joins.front]
      split_ifs
      · exact .trans (congrArg (· <$> _) (funext fun r => by rcases r with ⟨a, _ | p, b⟩ <;> rfl)) (Functor.map_map ..).symm
      · rfl
  simp only [Links.Joins.sit, Links.Joins.wire]
  erw [e, serve_map]
  simp only [Functor.map_map]
  rfl
theorem answer_set (x : Links.Joins.Among Λ (F.over ρ)) (hx : ∀ y, x ≠ .later y) (u : All Λ F ρ) (t) :
    (many Λ T N C loads (F.over ρ) Q).answer x (set u t) = (fun r => (r.1, set r.2 t)) <$> (many Λ T N C loads (F.over ρ) Q).answer x u := by
  obtain ⟨⟨s, o, g, t'⟩, l⟩ := u
  rcases x with z | n | ⟨n, x⟩ | y
  · rfl
  · rfl
  · dsimp only [set]
    split
    · split_ifs with f
      · rw [sit_put x f _ g t t']
        refine (Functor.map_map ..).trans (.trans ?_ (Functor.map_map ..).symm)
        refine congrArg (· <$> _) (funext fun r => ?_)
        dsimp only
        split_ifs <;> rfl
      · rfl
    · rfl
  · exact (hx y rfl).elim
theorem enter_set (x) (u : All Λ F ρ) (t) :
    (many Λ T N C loads (F.over ρ) Q).enter x (set u t) = (set · t) <$> (many Λ T N C loads (F.over ρ) Q).enter x u :=
  congrArg Prog.ret (apply_ite (fun v : All Λ F ρ => set v t) _ (u.1, u.2 ++ [(u.1.1, _)]) u).symm
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {O α : Type} {RO : O → Type}
  {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {Q : ℕ}
variable (J F ρ) in
abbrev St := All J.late F ρ × Moulin.Engine.Tossed (Program.setup T N C R)
/-- The state with the table t. -/
def put (w : St J F ρ) (t : Tab ρ.V) : St J F ρ := (set w.1 t, w.2)
/-- A step that passes the table by. -/
def Passing {β : Type} (p : St J F ρ → Base J.late (β × St J F ρ)) : Prop :=
  ∀ w t, p (put w t) = (fun r => (r.1, put r.2 t)) <$> p w
theorem answer_put (x : Links.Joins.Among J.late (F.over ρ)) (hx : ∀ y, x ≠ .later y) :
    Passing ((Closed J loads F ρ Q).answer (.inl x)) := fun w t => by
  show (fun r => (r.1, r.2, w.2)) <$> (many J.late T N C loads (F.over ρ) Q).answer x (set w.1 t) =
    _ <$> (fun r => (r.1, r.2, w.2)) <$> (many J.late T N C loads (F.over ρ) Q).answer x w.1
  rw [answer_set x hx, Functor.map_map, Functor.map_map]; rfl
theorem handOver_put (v e) : Passing ((Closed J loads F ρ Q).enter v e) := fun w t => by
  refine map_ite ?_ rfl
  show (fun r => (some r.1, r.2, w.2)) <$> ((), ·) <$> (many J.late T N C loads (F.over ρ) Q).enter _ (set w.1 t) =
    _ <$> (fun r => (some r.1, r.2, w.2)) <$> ((), ·) <$> (many J.late T N C loads (F.over ρ) Q).enter _ w.1
  rw [enter_set]; simp only [Functor.map_map]; rfl
/-- Each call but a move of the later game passes the table by. -/
def Blind (fn : (x : (face J loads (F.over ρ) Q).Q) → (Closed J loads F ρ Q).σ →
    Base J.late ((face J loads (F.over ρ) Q).R x × (Closed J loads F ρ Q).σ)) : Prop :=
  (∀ x, (∀ y, x ≠ .inl (.later y)) → Passing (fn x)) ∧ ∀ y, fn (.inl (.later y)) = (Closed J loads F ρ Q).answer (.inl (.later y))
theorem blind_closed : Blind (Closed J loads F ρ Q).answer := by
  refine ⟨fun x hx => ?_, fun _ => rfl⟩
  rcases x with x | ⟨_ | v, ⟨r, y⟩ | ⟨a, u, out⟩⟩
  · exact answer_put x fun y e => hx y (congrArg _ e)
  · exact fun _ _ => map_ite rfl rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun w t => map_ite (congrArg (Prog.draw _) (funext fun _ => handOver_put _ _ w t)) rfl
theorem blind_drawn : Blind ((Program.draw (many J.late T N C loads (F.over ρ) Q) T N C R).after Program.layout).answer := by
  refine ⟨fun x hx => ?_, fun _ => rfl⟩
  rcases x with x | ⟨_ | v, ⟨r, y⟩ | ⟨a, u, out⟩⟩
  iterate 4 exact blind_closed.1 _ hx
  refine fun w t => map_ite (congrArg (Prog.draw _) (funext fun d => ?_)) rfl
  show (fun r => (some r.1, r.2, w.2)) <$> ((many J.late T N C loads (F.over ρ) Q).enter _ (set w.1 t) >>= fun u => pure ((), u)) =
    _ <$> (fun r => (some r.1, r.2, w.2)) <$> ((many J.late T N C loads (F.over ρ) Q).enter _ w.1 >>= fun u => pure ((), u))
  rw [enter_set]; simp only [bind_map_left, _root_.map_bind, map_pure]; rfl
theorem routed_keeps {β : Type} (p : Prog O RO β) (t : Tab ρ.V) {g : (y : Oracle ⊕ ρ.Z) →
      Prog ((Closed J loads F ρ Q).Z ⊕ ρ.Z) (Two (Closed J loads F ρ Q).V ρ.V) (Two Oracle.Ans ρ.V y)}
    (e : ∀ z, g (.inl z) = .ask (.inl (.inl (.inl (.inl z)))) .ret) (e' : ∀ z, g (.inr z) = .ask (.inr z) .ret) :
    ((p.via ρ.route).via g).serve (keeps ρ.ν) t =
      ((p.via ρ.route).serve (keeps ρ.ν) t).via fun z => (.ask (.inl (.inl (.inl z))) .ret : Base J.late _) := by
  rw [← keeps_via]
  exact congrArg (fun g => (Prog.via g _).serve _ t) (funext fun | .inl _ => e _ | .inr _ => e' _)
/-- The closed game follows the open one. -/
theorem tracks {fn} (h : Blind (J := J) (loads := loads) (F := F) (ρ := ρ) (Q := Q) fn) :
    Tracks { Closed J loads F ρ Q with answer := fn } (opened J loads F ρ Q fn)
      fun u => (put u.1 fun z => u.2 (.inr z), fun z => u.2 (.inl z)) := by
  have step {β : Type} {p : Base J.late (β × St J F ρ)} {p' : Prog _ (Two (Closed J loads F ρ Q).V ρ.V) (β × St J F ρ)}
      (T : Tab (Two (Closed J loads F ρ Q).V ρ.V)) (e : p = (fun r => (r.1.1, put r.1.2 r.2)) <$> p'.serve (keeps ρ.ν) fun z => T (.inr z)) :
      (lawWith (ro (laws (Closed J loads F ρ Q).ν ρ.ν)) p' T).map (fun r => (r.1.1, put r.1.2 fun z => r.2 (.inr z), fun z => r.2 (.inl z))) =
        (lawWith (ro (Closed J loads F ρ Q).ν) p fun z => T (.inl z)).map fun r => (r.1.1, r.1.2, r.2) := by
    rw [e, lawWith_map]
    erw [← split_table]
    simp only [PMF.map_comp]; rfl
  have pass {β : Type} {p : St J F ρ → Base J.late (β × St J F ρ)} (e : Passing p) (w t) : p (put w t) =
      (fun r => (r.1.1, put r.1.2 r.2)) <$> ((p w).via fun z => (.ask (.inl z) .ret : Prog _ (Two (Closed J loads F ρ Q).V ρ.V) _)).serve (keeps ρ.ν) t := by
    erw [keeps_left]
    exact (e w t).trans (.symm ((Functor.map_map (fun x => (x, t)) _ (p w)).trans rfl))
  refine ⟨step (fun _ => none) rfl, fun x u => ?_, fun a u => ?_⟩
  · refine (PMF.map_comp ..).trans (step u.2 ?_)
    rcases x with x | ⟨exact, l⟩ | ⟨v, e⟩
    · by_cases c : ∃ y, x = .inl (.later y)
      · obtain ⟨y, rfl⟩ := c
        obtain ⟨⟨⟨⟨s, o, g, t⟩, l⟩, w⟩, T⟩ := u
        refine (congrFun (h.2 y) _).trans ?_
        refine Eq.trans ?_ (congrArg _ ((serve_map ..).trans (congrArg _ (routed_keeps _ _ (fun _ => rfl) fun _ => rfl))).symm)
        refine (congrArg (fun p => _ <$> _ <$> p) (via_map ..)).trans ?_
        exact (Functor.map_map ..).trans ((Functor.map_map ..).trans (.symm ((Functor.map_map ..).trans rfl)))
      · refine (pass (h.1 x fun y e => c ⟨y, e⟩) u.1 _).trans ?_
        rcases x with (_ | _ | _ | y) | _
        exacts [rfl, rfl, rfl, (c ⟨y, rfl⟩).elim, rfl]
    · rfl
    · exact pass (handOver_put v e) u.1 _
  · have := congrArg (PMF.map fun r => r.1.1) (split_table (Closed J loads F ρ Q).ν ρ.ν ((opened J loads F ρ Q fn).last a u.1) u.2)
    rw [PMF.map_comp] at this
    refine this.trans ?_
    refine (congrArg (fun p => PMF.map _ (lawWith _ p _)) ((serve_map ..).trans (congrArg _ (routed_keeps _ _ (fun _ => rfl) fun _ => rfl)))).trans ?_
    show _ = PMF.map _ (lawWith _ ((decide ·) <$> _ <$> Prog.via _ (Prod.fst <$> _)) _)
    erw [via_map, lawWith_map, lawWith_map, lawWith_map, lawWith_map]
    simp only [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun r => decide_eq_decide.2 Iff.rfl)
end Graupel.Keygen.Quantum.Joins
