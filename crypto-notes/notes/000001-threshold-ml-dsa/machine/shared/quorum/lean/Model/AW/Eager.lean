import Model.AW.Stmt
import Model.PE.LawGen
import Model.PF.Prod
/-! Draws at first use are reads of a table that was drawn at the start. -/
namespace E2E.AW.Ea
open MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local irreducible] unifT batchDraw pickSeed muProg shut tab form back keyOf
variable {N : Nat} {α β : Type}

theorem redraw {K V : Type} [FinT K] [FinT V] [Nonempty V] (p : K → Prop) [DecidablePred p] (h : ∀ a b, p a → p b → a = b) (F : (K → V) → Rat) :
    (unifT V).E (fun v => (unifT (K → V)).E fun t => F fun j => if p j then v else t j) = (unifT (K → V)).E F := by
  by_cases ex : ∃ k, p k
  · obtain ⟨k, hk⟩ := ex
    have a := PE.unifT_prod (α := K → V) (β := V) fun x => F x.1
    have b := PE.unifT_prod (α := K → V) (β := V) fun x => F fun j => if p j then x.2 else x.1 j
    have c := PF.unifT_inj (α := (K → V) × V) (fun x => (fun j => if p j then x.2 else x.1 j, x.1 k)) (fun x y e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      refine Prod.ext (funext fun j => ?_) ?_
      · by_cases q : p j
        · rw [h j k q hk]; exact e2
        · have := congrFun e1 j
          simp only [q, if_false] at this; exact this
      · have := congrFun e1 k
        simp only [hk, if_true] at this; exact this) fun x => F x.1
    simp only [PF.E_one PF.unifT_mass] at a
    rw [E_comm]
    exact b.symm.trans (c.trans a)
  · have z : ∀ j, ¬ p j := fun j q => ex ⟨j, q⟩
    simp only [z, if_false, PF.E_one PF.unifT_mass]
theorem redrawU (x : Bool × Nat) (F : Us N → Rat) : (unifT Raw).E (fun r => (unifT (Us N)).E fun U => F (setU U x r)) = (unifT (Us N)).E F :=
  redraw (fun y : Bool × Fin N => (y.1, y.2.val) = x) (fun a b p q => by
    have e := p.trans q.symm
    exact Prod.ext (congrArg Prod.fst e :) (Fin.ext (congrArg Prod.snd e))) F
theorem redrawT (b : Nat) (F : Lt N → Rat) : (unifT (Ix → FP)).E (fun t => (unifT (Lt N)).E fun T => F (setT T b t)) = (unifT (Lt N)).E F :=
  redraw (fun y : Fin N => y.val = b) (fun _ _ p q => Fin.ext (p.trans q.symm)) F

def Rets (P : α → Prop) : Prog Bytes Y α → Prop
  | .ret a => P a
  | .ask _ k => ∀ y, Rets P (k y)
  | .coin _ k => ∀ b, Rets P (k b)
theorem Rets.bind {P : α → Prop} {Q : β → Prop} {T : Prog Bytes Y α} (h : Rets P T) {f : α → Prog Bytes Y β} (e : ∀ a, P a → Rets Q (f a)) :
    Rets Q (T.bind f) := by
  induction T with
  | ret a => exact e a h
  | ask x k ih => exact fun y => ih y (h y)
  | coin d k ih => exact fun b => ih b (h b)
theorem Rets.imp {P Q : α → Prop} {T : Prog Bytes Y α} (h : Rets P T) (e : ∀ a, P a → Q a) : Rets Q T := by
  induction T with
  | ret a => exact e a h
  | ask x k ih => exact fun y => ih y (h y)
  | coin d k ih => exact fun b => ih b (h b)
theorem rets_any (T : Prog Bytes Y α) : Rets (fun _ => True) T := by
  induction T with
  | ret a => trivial
  | ask x k ih => exact ih
  | coin d k ih => exact ih
theorem rets_fail {P : α → Prop} : Rets P (Prog.fail : Prog Bytes Y α) := fun b => b.elim
theorem Rets.le {σ : Type} {P : α → Prop} {T : Prog Bytes Y α} (h : Rets P T) (st : Step σ Bytes Y) {f g : α × σ → Rat} (e : ∀ r, P r.1 → f r ≤ g r) :
    ∀ s, (T.run st s).E f ≤ (T.run st s).E g := by
  induction T with
  | ret a => intro s; simp only [run, E_pure]; exact e _ h
  | ask x k ih => intro s; simp only [run, E_bind]; exact E_mono _ fun r => ih _ (h _) _
  | coin d k ih => intro s; simp only [run, E_bind]; exact E_mono _ fun b => ih _ (h _) _
variable {E : Env} {k : FKey} {n : Nat}
theorem work_rets (sh) (s : StH) (b B V i w) : Rets (fun r => r.2.bats = s.bats) (work E k sh s b B V i w) := by
  cases w with
  | test I cs =>
    simp only [work]; split
    · refine (rets_any _).bind fun μ _ => (rets_any _).bind fun o _ => ?_
      split
      · exact rets_fail
      · exact rfl
    · exact rets_fail
  | _ => simp only [work]; repeat' split
         all_goals first | exact rets_fail | exact (rets_any _).bind fun _ _ => rfl | exact rfl
attribute [local irreducible] work

def Born (s : StS) (x : Bool × Nat) : Prop := if x.1 then s.rd x.2 ≠ none else x.2 < s.shs.length
noncomputable def mixU (s : StS) (u U : Us N) : Us N := fun y => if Born s (y.1, y.2) then u y else U y
def mixT (s : StS) (t T : Lt N) : Lt N := fun y => if y.val < s.h.bats.length then t y else T y
theorem raw_eq {u u' : Us N} {x : Bool × Nat} (h : ∀ y : Bool × Fin N, (y.1, y.2.val) = x → u y = u' y) : rawAt u x = rawAt u' x := funext fun r => by
  unfold rawAt; split
  · rw [h _ rfl]
  · rfl
theorem step_eq {s : StS} {u u' : Us N} {t t' : Lt N} (h : ∀ x, Born s x → rawAt u x = rawAt u' x) (q)
    (e : (∃ f H xk, q = .sample f H xk) → ltAt t s.h.bats.length = ltAt t' s.h.bats.length) : funS E k n u t s q = funS E k n u' t' s q := by
  have a : s.tru k u = s.tru k u' := funext fun m => funext fun j => by
    unfold StS.tru; split
    · next F c => simp only [Fam.vis, h (false, m) (List.getElem?_eq_some_iff.1 c).1]
    · rfl
  have b : ∀ {b x}, s.rd b = some x → ∀ f m d V, s.full k u f b m d V = s.full k u' f b m d V := fun {b x} c f m d V => by
    unfold StS.full Fam.vis; rw [a, h (true, b) (by show s.rd b ≠ none; rw [c]; nofun)]
  unfold funS
  cases q with
  | sample f H xk => simp only [funG, e ⟨_, _, _, rfl⟩]
  | lin c i w =>
    cases c <;> simp only [funG, a]
    split
    · next c => rw [b c]
    · rfl
  | job c i w =>
    simp only [funG]; split
    · next c _ => rw [b c]
    · rfl
  | corruption m i =>
    simp only [funG, a]; split
    · congr 4; funext c; split
      · next c => rw [b c]
      · rfl
    · rfl
  | _ => rfl
variable (E k n) (G : α → StS → Table Bytes Y → Rat)
noncomputable def valS (A : AdvS Job α) (s : StS) (τ : Table Bytes Y) (u : Us N) (t : Lt N) : Rat :=
  ((A.via (funS E k n u t) s).run (lazy (univ Y)) τ).E fun r => G r.1.1 r.1.2 r.2
noncomputable def valZ (A : AdvS Job α) (z : StS × Us N × Lt N) (τ : Table Bytes Y) : Rat :=
  ((A.via (funZ E k n) z).run (lazy (univ Y)) τ).E fun r => G r.1.1 r.1.2.1 r.2
variable {E k n G}
theorem go_le {q} {f : AS → AdvS Job α} (ih : ∀ a s (u : Us N) t τ, valZ E k n G (f a) (s, u, t) τ ≤
      (unifT (Us N)).E fun U => (unifT (Lt N)).E fun T => valS E k n G (f a) s τ (mixU s u U) (mixT s t T))
    {s : StS} {u : Us N} {t : Lt N} (M : Us N → Us N) (M' : Lt N → Lt N) (h : Rets (fun r => mixU r.2 u = M ∧ mixT r.2 t = M') (funS E k n u t s q))
    (e : ∀ U T, funS E k n (M U) (M' T) s q = funS E k n u t s q) (τ) :
    ((funS E k n u t s q).run (lazy (univ Y)) τ).E (fun r => valZ E k n G (f r.1.1) (r.1.2, u, t) r.2) ≤
      (unifT (Us N)).E fun U => (unifT (Lt N)).E fun T => valS E k n G (.ask q f) s τ (M U) (M' T) := by
  refine Rat.le_trans (h.le _ (g := fun r => (unifT (Us N)).E fun U => (unifT (Lt N)).E fun T => valS E k n G (f r.1.1) r.1.2 r.2 (M U) (M' T))
    (fun r p => by rw [← p.1, ← p.2]; exact ih ..) τ) (le_of_eq' ?_)
  rw [E_comm]
  refine E_congr _ fun U => ?_
  rw [E_comm]
  refine E_congr _ fun T => ?_
  simp only [valS, via, E_run_bind, e]
theorem raw_mix {s : StS} (u U : Us N) (x) (h : Born s x) : rawAt (mixU s u U) x = rawAt u x := raw_eq fun _ e => if_pos (e ▸ h)
theorem mix_set {s s' : StS} {x : Bool × Nat} (h : ¬ Born s x) (e : ∀ y, Born s' y ↔ y = x ∨ Born s y) (u : Us N) (r) :
    mixU s' (setU u x r) = fun U => mixU s u (setU U x r) := funext fun U => funext fun y => by
  unfold mixU setU
  by_cases c : (y.1, y.2.val) = x
  · rw [if_pos ((e _).2 (.inl c)), if_pos c, if_neg (c ▸ h), if_pos c]
  · simp only [e, c, false_or, if_false]
theorem lazy_le (A : AdvS Job α) : ∀ s (u : Us N) t τ, valZ E k n G A (s, u, t) τ ≤
    (unifT (Us N)).E fun U => (unifT (Lt N)).E fun T => valS E k n G A s τ (mixU s u U) (mixT s t T) := by
  induction A with
  | ret a => intro s u t τ; simp only [valZ, valS, via, run, E_pure, PF.E_one PF.unifT_mass]; exact Rat.le_refl
  | coin d f ih =>
    intro s u t τ
    have e : ∀ (U : Us N) T, valS E k n G (.coin d f) s τ U T = d.E fun b => valS E k n G (f b) s τ U T := fun U T => by
      simp only [valS, via, run, E_bind]
    simp only [e]
    rw [E_congr _ fun U => E_comm _ d _, E_comm _ d]
    simp only [valZ, via, run, E_bind]
    exact E_mono _ fun b => ih b s u t τ
  | ask q f ih =>
    intro s u t τ
    have same : (¬ ∃ f H xk, q = .sample f H xk) → Rets (fun r => r.2.shs = s.shs ∧ r.2.rd = s.rd ∧ r.2.h.bats = s.h.bats) (funS E k n u t s q) →
        ((funS E k n u t s q).run (lazy (univ Y)) τ).E (fun r => valZ E k n G (f r.1.1) (r.1.2, u, t) r.2) ≤ _ := fun c h =>
      go_le ih (mixU s u) (mixT s t) (h.imp fun r p => by
        have e : Born r.2 = Born s := by unfold Born; rw [p.1, p.2.1]
        unfold mixU mixT; rw [e, p.2.2]; exact ⟨rfl, rfl⟩) (fun U T => step_eq (raw_mix u U) q fun z => absurd z c) τ
    unfold valZ
    cases q with
    | share g C a =>
      simp only [via, funZ, E_run_bind, run, E_bind, E_run_map]
      rw [← redrawU (false, s.shs.length)]
      refine E_mono _ fun r => go_le ih (fun U => mixU s u (setU U _ r)) (mixT s t) ?_ (fun _ _ => rfl) τ
      simp only [funS, funG]; split
      · exact rets_fail
      · refine ⟨mix_set (Nat.lt_irrefl _) (fun ⟨y, m⟩ => ?_) u r, rfl⟩
        cases y <;> simp [Born]; omega
    | ready b m d V =>
      simp only [via, funZ, E_run_bind, run, E_bind, E_run_map]
      rw [← redrawU (true, b)]
      refine E_mono _ fun r => go_le ih (fun U => mixU s u (setU U _ r)) (mixT s t) ?_ (fun _ _ => rfl) τ
      simp only [funS, funG]; split
      · split
        · next c =>
          refine ⟨mix_set (s := s) (x := (true, b)) (fun z : s.rd b ≠ none => z c.1) (fun ⟨y, m⟩ => ?_) u r, rfl⟩
          cases y <;> simp [Born, E2E.upd]; split <;> simp [*]
        · exact rets_fail
      · exact rets_fail
    | sample g H xk =>
      simp only [via, funZ, E_run_bind, run, E_bind, E_run_map]
      rw [E_congr _ fun U => (redrawT s.h.bats.length _).symm, E_comm (unifT (Us N))]
      refine E_mono _ fun r => go_le ih (mixU s u) (fun T => mixT s t (setT T _ r)) ?_ (fun U T => step_eq (raw_mix u U) _ fun _ => ?_) τ
      · simp only [funS, funG]; split
        · exact rets_fail
        · refine fun d => ⟨rfl, funext fun T => funext fun y => ?_⟩
          simp only [mixT, setT, List.length_append, List.length_singleton]
          by_cases c : y.val = s.h.bats.length
          · rw [if_pos (by omega), if_pos c, if_neg (by omega), if_pos c]
          · rw [if_neg c, if_neg c]; exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
      · unfold ltAt ofFin mixT setT; split
        · simp only [Nat.lt_irrefl, if_false, if_true]
        · rfl
    | job b i w =>
      simp only [via, funZ, E_run_bind, E_run_map]
      refine same nofun ?_
      simp only [funS, funG]; split
      · split
        · refine Rets.bind (P := fun r : AS × StH => r.2.bats = s.h.bats) ?_ fun _ p => ⟨rfl, rfl, p⟩
          exact Rets.bind (work_rets ..) fun _ p => by exact p
        · exact rets_fail
      · exact rets_fail
    | lin b i w =>
      simp only [via, funZ, E_run_bind, E_run_map]
      refine same nofun ?_
      cases b <;> simp only [funS, funG] <;> repeat' split
      all_goals first | exact rets_fail | exact ⟨rfl, rfl, rfl⟩
    | corruption m i =>
      simp only [via, funZ, E_run_bind, E_run_map]
      refine same nofun ?_
      simp only [funS, funG]; split
      · split
        · exact rets_fail
        · exact ⟨rfl, rfl, rfl⟩
      · exact rets_fail
    | hash x => simp only [via, funZ, E_run_bind, E_run_map]; exact same nofun fun _ => ⟨rfl, rfl, rfl⟩
    | kg x => simp only [via, funZ, E_run_bind, E_run_map]; exact same nofun fun _ => ⟨rfl, rfl, rfl⟩
theorem _root_.E2E.AW.eager : StEager := fun N α E k n fin A => by
  have h := lazy_le (E := E) (k := k) (n := n) (G := fun a s τ => win (fin s.h.kr a s.h.msgs) τ) A {} (z0 N).2.1 (z0 N).2.2 []
  have a : ∀ U : Us N, mixU {} (z0 N).2.1 U = U := fun U => funext fun ⟨y, m⟩ => if_neg (by cases y <;> simp [Born])
  have b : ∀ T : Lt N, mixT {} (z0 N).2.2 T = T := fun T => funext fun y => if_neg (Nat.not_lt_zero _)
  simp only [a, b, valS, valZ, win] at h
  simp only [win, gameZ, gameS, E_run_bind]
  exact h

end E2E.AW.Ea
