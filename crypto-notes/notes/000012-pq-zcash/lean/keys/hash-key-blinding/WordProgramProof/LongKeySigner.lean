import WordProgramProof.RandomFunctionCalls
import TowerZeroKnowledge.SharedRandomFunction
/-! A signer with a long key, in the random-function model. No function of the attacker's output, its calls and the signer's public calls finds the key. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
set_option linter.unusedSectionVars false
namespace TowerProofs.SlotPrograms
open FamilyFormats CosetLeafHiding
abbrev Ent (π : Par) := FamilyFormats.St × Cell π
/-- the attacker: calls and signing requests -/
inductive Gm (π : Par) (Rq Rl α : Type) : Type
  | ret (a : α)
  | ask (z : FamilyFormats.St) (k : Ent π → Gm π Rq Rl α)
  | sign (r : Rq) (k : Rl → Gm π Rq Rl α)
variable {π : Par} {Key Tk Rq Rl Sd α β ι : Type} {IM J : Rq → Type}
/-- at most q calls and n requests on every branch -/
inductive Gm.Bd : Gm π Rq Rl α → ℕ → ℕ → Prop
  | ret {a q n} : Bd (.ret a) q n
  | ask {z k q n} : (∀ e, Bd (k e) q n) → Bd (.ask z k) (q + 1) n
  | sign {r k q n} : (∀ l, Bd (k l) q n) → Bd (.sign r k) q (n + 1)
/-- a program that asks no column (kind 2) and no mask (kind 5) -/
inductive Pub : OP FamilyFormats.St (Ent π) α → Prop
  | ret {a} : Pub (.ret a)
  | ask {z k} : ¬ (kind π z = 2 ∨ kind π z = 5) → (∀ e, Pub (k e)) → Pub (.ask z k)
noncomputable def askL (p : ι → FamilyFormats.St) : List ι → OP FamilyFormats.St (Ent π) (ι → Bn π)
  | [] => .ret 0
  | i :: l => .ask (p i) fun e => (askL p l).bind fun g => .ret (Function.update g i e.2.1)
/-- mask points from a fresh secret, column points from key and masks, then the public part; a refusal is a release like any other; the request may name the shape -/
structure Sgn (π : Par) (Key Rq Rl : Type) (IM J : Rq → Type) (Sd : Type) where
  mp : ∀ r, Sd → IM r → FamilyFormats.St
  cp : Key → ∀ r, (IM r → Bn π) → J r → FamilyFormats.St
  pub : Key → ∀ r, (IM r → Bn π) → (J r → Bn π) → OP FamilyFormats.St (Ent π) Rl
theorem run_bnd {A B : Type} (h : A → B) (p : OP A B α) (f : α → OP A B β) : (p.bind f).run h = (f (p.run h)).run h := by induction p <;> simp only [OP.bind, OP.run, *]
theorem askL_ok (ω) {p : ι → FamilyFormats.St} (k : ∀ i, kind π (p i) ≠ 4) : ∀ l, (∀ i ∈ l, (askL p l).run ((ro π).ans ω) i = ω (.inl (p i))) ∧ ∀ D, ∀ e ∈ (ro π).log ω (askL p l) D, e ∈ D ∨ ∃ i, e.1 = p i
  | [] => ⟨nofun, fun _ _ => .inl⟩
  | i :: l => by
    have o : ((ro π).ans ω (p i)).1 = p i := congrArg (·.1) (own_plain π (k i))
    refine ⟨fun j m => ?_, fun D e m => ?_⟩
    · rw [askL, OP.run, run_bnd, OP.run, Function.update_apply]; split
      · subst j; exact congrArg (ω <| .inl ·) o
      · exact (askL_ok ω k l).1 j ((List.mem_cons.1 m).resolve_left ‹_›)
    · rw [askL, Ideal.log, Ideal.log_bnd] at m
      exact ((askL_ok ω k l).2 _ e m).elim (fun x => (mem_insert.1 x).symm.imp_right fun y : e = _ => ⟨i, y ▸ o⟩) .inr
/-- columns and masks from f, the rest from f0 -/
noncomputable def mix (f0 f : (ro π).Ω) (x : FamilyFormats.St ⊕ FamilyFormats.St) : Bn π := if x.elim (fun z => kind π z = 2 ∨ kind π z = 5) fun _ => False then f x else f0 x
theorem ans_mix {f0 : (ro π).Ω} {f g : (ro π).Ω} {z} (h : f (.inl (own π z).1) = mix f0 g (.inl (own π z).1)) (k : ∀ x, ¬ x.elim (fun z => kind π z = 2 ∨ kind π z = 5) (fun _ => False) → f x = f0 x) : (ro π).ans f z = (ro π).ans (mix f0 g) z := by
  refine Prod.ext rfl (Prod.ext h ?_)
  show f (sq π (own π z).1 (f (.inl (own π z).1))) = mix f0 g (sq π (own π z).1 (mix f0 g (.inl (own π z).1)))
  rw [h]
  have n : ∀ u y, ¬ (sq π u y).elim (fun z => kind π z = 2 ∨ kind π z = 5) fun _ => False := fun u y => by unfold FamilyFormats.sq; split; exacts [by simp [(seed_spec π _ (show 0 < _ by norm_num)).1], id]
  exact (k _ (n _ _)).trans (if_neg (n _ _)).symm
theorem Pub.mix {f0 f} {p : OP FamilyFormats.St (Ent π) α} (h : Pub p) : p.run ((ro π).ans (mix f0 f)) = p.run ((ro π).ans f0) ∧ ∀ D, (ro π).log (mix f0 f) p D = (ro π).log f0 p D := by
  induction h with
  | ret => exact ⟨rfl, fun _ => rfl⟩
  | @ask z k n _ ih =>
    have : (ro π).ans f0 z = (ro π).ans (SlotPrograms.mix f0 f) z := ans_mix (if_neg (by unfold own; split; exacts [by simp [(setJ_spec π z (show 0 < _ by norm_num)).1, n], n])).symm fun _ _ => rfl
    exact ⟨by rw [OP.run, OP.run, ← this, (ih _).1], fun _ => by rw [Ideal.log, Ideal.log, ← this, (ih _).2]⟩
theorem Pub.bind {p : OP FamilyFormats.St (Ent π) α} {f : α → OP FamilyFormats.St (Ent π) β} (h : Pub p) (k : ∀ a, Pub (f a)) : Pub (p.bind f) := by
  induction h with
  | ret => exact k _
  | ask n _ ih => exact .ask n ih
theorem Pub.log {f} {p : OP FamilyFormats.St (Ent π) α} (h : Pub p) : ∀ D, ∀ e ∈ (ro π).log f p D, e ∈ D ∨ kind π e.1 ≠ 2 := by
  induction h with
  | ret => exact fun _ _ => .inl
  | @ask z k n _ ih =>
    refine fun D e m => (ih _ _ e m).elim (fun x => (mem_insert.1 x).symm.imp_right fun y : e = _ => y ▸ ?_) .inr
    show kind π (own π z).1 ≠ 2
    unfold own; split; exacts [fun x => n (.inl ((setJ_spec π z (show 0 < _ by norm_num)).1.symm.trans x)), fun x => n (.inl x)]
theorem av_mix (H : (ro π).Ω → ℝ) : av H = av fun f0 => av fun f => H (mix f0 f) := by
  let e : (ro π).Ω × (ro π).Ω ≃ (ro π).Ω × (ro π).Ω := Function.Involutive.toPerm (fun p => (mix p.1 p.2, mix p.2 p.1)) fun p => Prod.ext (funext fun x => by simp only [mix]; split <;> rfl) (funext fun x => by simp only [mix]; split <;> rfl)
  exact (((av_prod fun p : (ro π).Ω × (ro π).Ω => H p.1).trans (congrArg av (funext fun z => av_const (H z)))).symm.trans (av_equiv e _).symm).trans (av_prod _)
theorem pr_eq {X : Type} [Fintype X] (p : X → Prop) : pr p = av fun x => if p x then 1 else 0 := by simp [pr, av]
theorem av_fib {X O : Type} [Fintype X] {V : X → O} {E : X → Prop} {_ : DecidablePred E} {p : ℝ} (h : ∀ v, pr (fun x => V x = v ∧ E x) ≤ p * pr (V · = v)) {G : O → ℝ} (g : ∀ v, 0 ≤ G v) : (av fun x => if E x then G (V x) else 0) ≤ p * av fun x => G (V x) := by
  have k : ∀ (E : X → Prop) [DecidablePred E], (av fun x => if E x then G (V x) else 0) = ∑ v ∈ image V univ, pr (fun x => V x = v ∧ E x) * G v := fun E _ => by
    simp only [pr_eq, av, div_mul_eq_mul_div, ← sum_div, sum_mul]; rw [sum_comm]
    exact congrArg (· / _) (sum_congr rfl fun x _ => by by_cases e : E x <;> simp [e])
  have := k fun _ => True
  simp only [if_true, and_true] at this
  rw [k, this, mul_sum]; exact sum_le_sum fun v _ => (mul_le_mul_of_nonneg_right (h v) (g v)).trans_eq (mul_assoc ..)
theorem av_sum2 {IM J : Type} [DecidableEq IM] [DecidableEq J] [Fintype IM] [Fintype J] (H : (IM → Bn π) → (J → Bn π) → ℝ) : (av fun g : IM ⊕ J → Bn π => H (g ∘ .inl) (g ∘ .inr)) = av fun h => av fun g => H g h :=
  ((av_equiv (Equiv.sumArrowEquivProdArrow _ _ _) fun p => H p.1 p.2).trans (av_prod _)).trans (av_comm _)
namespace Sgn
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] (S : Sgn π Key Rq Rl IM J Sd)
noncomputable def run (a : Key) (r : Rq) (s : Sd) : OP FamilyFormats.St (Ent π) Rl := (askL (S.mp r s) univ.toList).bind fun g => (askL (S.cp a r g) univ.toList).bind (S.pub a r g)
/-- THE GAME as one program: attacker and signer, t = the signer's secrets -/
noncomputable def tot (a : Key) : Gm π Rq Rl α → List Sd → OP FamilyFormats.St (Ent π) Unit
  | .ask z k, t => .ask z fun e => tot a (k e) t
  | .sign r k, s :: t => (S.run a r s).bind fun l => tot a (k l) t
  | _, _ => .ret ()
/-- the release and the node calls of a run -/
noncomputable def vw (f : (ro π).Ω) (a : Key) (r : Rq) (g : IM r → Bn π) (h : J r → Bn π) : Rl × Finset (Ent π) := ((S.pub a r g h).run ((ro π).ans f), {e ∈ (ro π).log f (S.pub a r g h) ∅ | kind π e.1 = 3})
/-- output, requests, and the record: the attacker's calls and the signer's node calls -/
noncomputable def res (ω : (ro π).Ω) (a : Key) : Gm π Rq Rl α → List Sd → List Rq → Finset (Ent π) → Option (α × List Rq × Finset (Ent π))
  | .ret x, _, R, D => some (x, R, D)
  | .ask z k, t, R, D => res ω a (k ((ro π).ans ω z)) t R (insert ((ro π).ans ω z) D)
  | .sign r k, s :: t, R, D => let v := S.vw ω a r (fun i => ω (.inl (S.mp r s i))) fun j => ω (.inl (S.cp a r (fun i => ω (.inl (S.mp r s i))) j)); res ω a (k v.1) t (r :: R) (D ∪ v.2)
  | _, _, _, _ => none
variable (F : Key → Tk) (lab : Rq → Rows.D) (nm : ∀ r, FamilyFormats.St → IM r ⊕ J r) (opn : ∀ r, Rl → J r → Prop) (pt : ∀ r, Rl → J r → FamilyFormats.St) (p : ℝ) (l : ℕ)
/-- names and keys of the points; masks and shut columns are hidden; keys with one image give one law; l private calls a run -/
structure OK : Prop where
  len : ∀ r, Fintype.card (IM r) + Fintype.card (J r) ≤ l
  km : ∀ r s i, kind π (S.mp r s i) = 5 ∧ nm r (S.mp r s i) = .inl i
  kc : ∀ a r g j, (kind π (S.cp a r g j) = 2 ∧ d4 (S.cp a r g j) 0 = lab r) ∧ nm r (S.cp a r g j) = .inr j
  pub : ∀ a r g h, Pub (S.pub a r g h)
  ms : ∀ r i z, pr (S.mp r · i = z) ≤ p
  new : ∀ a r j z, pr (S.cp a r · j = z) ≤ p
  pt : ∀ f a r g h j, opn r (S.vw f a r g h).1 j → S.cp a r g j = pt r (S.vw f a r g h).1 j
  hid : ∀ f a r h v j z, ¬ opn r v.1 j → pr (fun g => S.vw f a r g h = v ∧ S.cp a r g j = z) ≤ p * pr (S.vw f a r · h = v)
  wi : ∀ f a a' r h, F a = F a' → ∀ G : _ → ℝ, (av fun g => G (S.vw f a r g h)) = av fun g => G (S.vw f a' r g h)
def Pv (R : List Rq) (z : FamilyFormats.St) : Prop := kind π z ≠ 2 ∧ kind π z ≠ 3 ∨ kind π z = 2 ∧ d4 z 0 ∈ R.map lab
variable (f0 : (ro π).Ω)
noncomputable def sch0 (r : Key × Rq) {Θ : Type} (m : Unit → Θ → (Rl × Finset (Ent π)) × (FamilyFormats.St ⊕ FamilyFormats.St → Option (Bn π))) : Sch (FamilyFormats.St ⊕ FamilyFormats.St) (Bn π) Unit (Rl × Finset (Ent π)) (IM r.2 ⊕ J r.2) Sd Θ :=
  { nm x := nm r.2 (x.elim id id), P _ s g i := .inl (i.elim (S.mp r.2 s) (S.cp r.1 r.2 (g ∘ .inl))), a _ s f := Sum.elim (fun i => f (.inl (S.mp r.2 s i))) fun j => f (.inl (S.cp r.1 r.2 (fun i => f (.inl (S.mp r.2 s i))) j))
    rel _ g := S.vw f0 r.1 r.2 (g ∘ .inl) (g ∘ .inr), op _ g i := ∃ j, i = .inr j ∧ opn r.2 (S.vw f0 r.1 r.2 (g ∘ .inl) (g ∘ .inr)).1 j, sim := m }
/-- the intermediate game: private points are answered from a private table; a release copies the opened columns -/
noncomputable def sch (r : Key × Rq) := S.sch0 nm opn f0 r fun _ (θ : Sd × (IM r.2 ⊕ J r.2 → Bn π)) => (S.sch0 nm opn f0 r fun _ => Empty.elim).out () θ.1 θ.2
noncomputable def hy (gs : α × List Rq × Finset (Ent π) → List Key) (a b : Key) : Gm π Rq Rl α → List Rq → Finset (Ent π) → Adv (FamilyFormats.St ⊕ FamilyFormats.St) (Bn π) (Key × Rq) (Rl × Finset (Ent π))
  | .ret x, R, D => .ret (b ∈ gs (x, R, D))
  | .ask z k, R, D => .ask (.inl (own π z).1) fun y => let e := (ro π).ans (mix f0 fun _ => y) z; hy gs a b (k e) R (insert e D)
  | .sign r k, R, D => .prove (a, r) fun v => hy gs a b (k v.1) (r :: R) (D ∪ v.2)
noncomputable def tbl (r : Rq) (h : J r → Bn π) (l : Rl) (x : FamilyFormats.St ⊕ FamilyFormats.St) : Option (Bn π) := (nm r (x.elim id id)).elim (fun _ => none) fun j => if .inl (pt r l j) = x ∧ opn r l j then some (h j) else none
variable {S F lab nm opn pt p l f0} {gs : α × List Rq × Finset (Ent π) → List Key}
theorem hy_bd {a b A q n} (h : Gm.Bd A q n) : ∀ R D, Bd (hy (Rl := Rl) f0 gs a b A R D) q n := by
  induction h with
  | ret => exact fun _ _ => .ret
  | ask _ ih => exact fun _ _ => .ask fun _ => ih _ _ _
  | sign _ ih => exact fun _ _ => .prove fun _ => ih _ _ _
theorem hy_sum {G : ℕ} (g : ∀ y, (gs y).length ≤ G) (a) (A : Gm π Rq Rl α) : ∀ R D f, ∑ b, ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a b A R D) f ≤ G := by
  induction A with
  | ret x => intro R D _; simpa [hy, ShapeFamily.VS] using (card_le_card (t := (gs (x, R, D)).toFinset) fun _ => by simp).trans ((List.toFinset_card_le _).trans (g _))
  | ask _ _ ih => exact fun _ _ _ => ih _ _ _ _
  | sign r _ ih =>
    intro R D f; simp only [hy, ShapeFamily.VS, ← av_sum]
    exact (av_le fun θ => ih _ _ _ _).trans (av_const _).le
variable (o : S.OK F lab nm opn pt p l)
include o
theorem OK.le {l'} (h : l ≤ l') : S.OK F lab nm opn pt p l' := { o with len := fun r => (o.len r).trans h }
theorem run_ok (ω a r s) : let v := S.vw ω a r (fun i => ω (.inl (S.mp r s i))) fun j => ω (.inl (S.cp a r (fun i => ω (.inl (S.mp r s i))) j))
    (S.run a r s).run ((ro π).ans ω) = v.1 ∧ ∀ D, v.2 ⊆ (ro π).log ω (S.run a r s) D ∧ ∀ e ∈ (ro π).log ω (S.run a r s) D, e ∈ D ∪ v.2 ∨ Pv (π := π) lab [r] e.1 := by
  have a1 := askL_ok ω (p := S.mp r s) (fun i => by rw [(o.km ..).1]; omega) univ.toList
  have a2 := fun g => askL_ok ω (p := S.cp a r g) (fun i => by rw [(o.kc ..).1.1]; omega) univ.toList
  have e1 := funext fun i => a1.1 i (by simp); have e2 := funext fun i => (a2 fun i => ω (.inl (S.mp r s i))).1 i (by simp)
  refine ⟨by rw [run, run_bnd, run_bnd, e1, e2]; rfl, fun D => ?_⟩
  rw [run, Ideal.log_bnd, Ideal.log_bnd, e1, e2, Ideal.log_cup _ _ (S.pub ..)]
  refine ⟨(filter_subset ..).trans subset_union_right, fun e m => (mem_union.1 m).elim (fun m => ?_) fun m => ?_⟩
  · obtain m | ⟨j, m⟩ := (a2 _).2 _ _ m
    · obtain m | ⟨i, m⟩ := a1.2 _ _ m
      exacts [.inl (mem_union_left _ m), .inr (.inl (by rw [m, (o.km ..).1]; omega))]
    · exact .inr (.inr (m ▸ ⟨(o.kc ..).1.1, (o.kc ..).1.2 ▸ .head _⟩))
  · exact (Classical.em _).imp (fun x => mem_union_right _ (mf.2 ⟨m, x⟩)) fun x => .inl ⟨((o.pub ..).log _ e m).resolve_left (notMem_empty _), x⟩
theorem res_log {ω a y} (A : Gm π Rq Rl α) : ∀ t R D D', S.res ω a A t R D' = some y → D' ⊆ D → (∀ e ∈ D, e ∈ D' ∨ Pv (π := π) lab R e.1) →
    y.2.2 ⊆ (ro π).log ω (S.tot a A t) D ∧ ∀ e ∈ (ro π).log ω (S.tot a A t) D, e ∈ y.2.2 ∨ Pv (π := π) lab y.2.1 e.1 := by
  induction A with
  | ret => rintro t R D D' ⟨⟩ u v; exact ⟨u, v⟩
  | ask z k ih => exact fun t R D D' e u v => ih _ t R _ _ e (insert_subset_insert _ u) ((forall_mem_insert ..).2 ⟨.inl (mem_insert_self ..), fun e m => (v e m).imp_left mem_insert_of_mem⟩)
  | sign r k ih =>
    rintro (_ | ⟨s, t⟩) R D D' e u v; cases e
    have x := run_ok o ω a r s
    rw [tot, Ideal.log_bnd, x.1]
    refine ih _ t _ _ _ e (union_subset (u.trans (Ideal.sub_log ..)) (x.2 D).1) fun e m => ((x.2 D).2 e m).elim (fun m => (mem_union.1 m).elim (fun m => ?_) fun m => .inl (mem_union_right _ m)) fun m => .inr ?_
    exacts [(v e m).imp (mem_union_left _) (.imp_right (.imp_right (.tail _))), m.imp_right (.imp_right fun z => List.mem_cons.2 (.inl (List.mem_singleton.1 z)))]
theorem out_eq (r : Key × Rq) (s) (g : IM r.2 ⊕ J r.2 → Bn π) : let v := S.vw f0 r.1 r.2 (g ∘ .inl) (g ∘ .inr); (S.sch nm opn f0 r).out () s g = (v, tbl nm opn pt r.2 (g ∘ .inr) v.1) := by
  refine Prod.ext rfl (funext fun x => ?_)
  simp only [Sch.out, tb, tbl, sch, sch0]
  cases nm r.2 (x.elim id id) with
  | inl => simp
  | inr j => by_cases c : opn r.2 (S.vw f0 r.1 r.2 (g ∘ .inl) (g ∘ .inr)).1 j <;> simp [c]; rw [o.pt _ _ _ _ _ _ c]
theorem sch_ok (r) : (S.sch nm opn f0 r).OK p := by
  refine ⟨fun _ _ _ i => by cases i; exacts [(o.km ..).2, (o.kc ..).2], fun _ s f g => ⟨by rintro rfl (_ | _) <;> rfl, fun h => ?_⟩, fun _ z => ?_, fun () z G g0 => ?_, fun _ G => (av_prod fun θ => G ((S.sch nm opn f0 r).sim () θ)).symm⟩
  · have : (fun i => f (.inl (S.mp r.2 s i))) = g ∘ .inl := funext fun i => h (.inl i)
    exact funext fun | .inl i => h (.inl i) | .inr j => (congrArg (fun u => f (.inl (S.cp r.1 r.2 u j))) this).trans (h (.inr j))
  · generalize (S.sch nm opn f0 r).nm z = i; cases i with
    | inl i => exact (av_comm _).le.trans ((av_le fun _ => (pr_eq _).ge.trans ((pr_mono fun s e => congrArg (·.elim id id) e).trans (o.ms r.2 i _))).trans (av_const p).le)
    | inr j => exact (av_le fun s => (av_sum2 fun g _ => if Sum.inl (S.cp r.1 r.2 g j) = z then 1 else 0).le.trans ((av_const _).le.trans ((pr_eq _).ge.trans ((pr_mono fun s e => congrArg (·.elim id id) e).trans (o.new r.1 r.2 j _))))).trans (av_const p).le
  have p0 : 0 ≤ p := by cases nm r.2 0; exacts [(pr_nonneg _).trans (o.ms r.2 ‹_› 0), (pr_nonneg _).trans (o.new r.1 r.2 ‹_› 0)]
  simp only [out_eq o, av_const]
  generalize (S.sch nm opn f0 r).nm z = i; cases i with
  | inl i =>
    refine (av_comm _).le.trans ((av_le fun g => ?_).trans (av_mul ..).le)
    refine (av_le fun s => ?_).trans ((av_mul ..).le.trans ((mul_le_mul_of_nonneg_left ((pr_eq _).ge.trans (o.ms r.2 i (z.elim id id))) (g0 _)).trans_eq (mul_comm ..)))
    split
    · next x => rw [if_pos (show S.mp r.2 s i = _ from congrArg (·.elim id id) x.1), mul_one]
    · exact mul_nonneg (g0 _) (by split <;> norm_num)
  | inr j =>
    rw [av_sum2 fun g h => G (S.vw f0 r.1 r.2 g h, tbl nm opn pt r.2 h (S.vw f0 r.1 r.2 g h).1), ← av_mul]
    refine (av_le fun s => (av_le fun g => ?_).trans ((av_sum2 fun g h => if S.cp r.1 r.2 g j = z.elim id id ∧ ¬ opn r.2 (S.vw f0 r.1 r.2 g h).1 j then G (S.vw f0 r.1 r.2 g h, tbl nm opn pt r.2 h (S.vw f0 r.1 r.2 g h).1) else 0).le.trans
      (av_le fun h => av_fib (p := p) (G := fun v => G (v, tbl nm opn pt r.2 h v.1)) (fun u => ?_) fun _ => g0 _))).trans (av_const _).le
    · split
      · next x => rw [if_pos ⟨congrArg (·.elim id id) x.1, fun c => x.2 ⟨j, rfl, c⟩⟩]
      · split; exacts [g0 _, le_rfl]
    · by_cases c : opn r.2 u.1 j
      · refine (pr_false ?_).trans_le (mul_nonneg p0 (pr_nonneg _)); exact fun g x => x.2.2 (x.1 ▸ c)
      · exact (pr_mono fun g x => ⟨x.1, x.2.1⟩).trans (o.hid _ _ _ _ _ _ _ c)
theorem hy_wi {a a' b} (e : F a = F a') (A : Gm π Rq Rl α) : ∀ R D f, ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a b A R D) f = ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a' b A R D) f := by
  induction A with
  | ret => exact fun _ _ _ => rfl
  | ask _ _ ih => exact fun _ _ _ => ih _ _ _ _
  | sign r k ih =>
    intro R D f
    have : ∀ a, ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a b (.sign r k) R D) f = av fun h => av fun g => let v := S.vw f0 a r g h; ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a b (k v.1) (r :: R) (D ∪ v.2)) (ov f (tbl nm opn pt r h v.1)) := fun a => by
      rw [← av_sum2]; refine (av_prod _).trans ((av_const (X := Sd) _).symm.trans (congrArg av (funext fun s => congrArg av (funext fun g => ?_)))).symm
      rw [show (S.sch nm opn f0 (a, r)).sim () (s, g) = _ from out_eq o (a, r) s g]
    simp only [this, ih]
    exact congrArg av (funext fun h => o.wi _ _ _ _ _ e fun v => ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs a' b (k v.1) (r :: R) (D ∪ v.2)) (ov f (tbl nm opn pt r h v.1)))
theorem hy_real {a f A q n} (h : Gm.Bd A q n) : ∀ R D, pr (fun t : Fin n → Sd => ∃ y, S.res (mix f0 f) a A (List.ofFn t) R D = some y ∧ a ∈ gs y) = ShapeFamily.VR (S.sch nm opn f0) f (hy f0 gs a a A R D) := by
  induction h with
  | ret => intro R D; simp [res, hy, ShapeFamily.VR, pr_eq, av_const]
  | @ask z _ _ _ _ ih => intro R D; rw [hy, ShapeFamily.VR, ← show (ro π).ans (mix f0 f) z = _ from ans_mix (g := fun _ => f (.inl (own π z).1)) rfl fun _ x => if_neg x]; exact ih _ _ _
  | @sign r k _ n _ ih =>
    intro R D
    rw [← pr_equiv (Fin.consEquiv fun _ => Sd), pr_avg]
    refine congrArg av (funext fun s => ?_)
    have m : ∀ {z}, kind π z = 2 ∨ kind π z = 5 → mix f0 f (.inl z) = f (.inl z) := fun x => if_pos x
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, res, m (.inr (o.km ..).1), m (.inl (o.kc ..).1.1), vw, (o.pub ..).mix.1, (o.pub ..).mix.2]
    exact ih _ _ _
/-- THE KEY STAYS HIDDEN, for ANY function f0 off columns and masks: A sees F a, makes q calls and n requests; gs = any G guesses made from its output, the requests and the record -/
theorem same (p0 : 0 ≤ p) {G : ℕ} (g : ∀ y, (gs y).length ≤ G) {A : Tk → Gm π Rq Rl α} {q n} (h : ∀ e, (A e).Bd q n) (f0) :
    pr (fun x : (Key × (Fin n → Sd)) × (ro π).Ω => ∃ y, S.res (mix f0 x.2) x.1.1 (A (F x.1.1)) (List.ofFn x.1.2) [] ∅ = some y ∧ x.1.1 ∈ gs y) ≤
    n * (2 * q + n * l) * p + Fintype.card Tk * G / Fintype.card Key := by
  let W := fun e b => av (ShapeFamily.VS (S.sch nm opn f0) (hy f0 gs (Function.invFun F e) b (A e) [] ∅))
  rw [← pr_equiv (Equiv.prodAssoc ..).symm, pr_avg]
  refine (av_le (g := fun a => _ + W (F a) a) fun a => ?_).trans ((av_add ..).le.trans (add_le_add (av_const _).le (div_le_div_of_nonneg_right ?_ (by positivity))))
  · rw [pr_swap, pr_avg]
    have := (abs_le.1 (ShapeFamily.zk (sch_ok (f0 := f0) o) (fun r => Fintype.card_sum.trans_le (o.len r.2)) p0 (hy_bd (f0 := f0) (gs := gs) (a := a) (b := a) (h (F a)) [] ∅))).2
    rw [funext (hy_wi o (Function.invFun_eq ⟨a, rfl⟩).symm _ _ _)] at this
    simp only [Equiv.prodAssoc_symm_apply, hy_real o (h _)]; exact sub_le_iff_le_add.1 this
  · have w0 : ∀ e b, 0 ≤ W e b := fun _ _ => av_nn fun _ => (ShapeFamily.VS01 ..).1
    refine (sum_le_sum fun a _ => single_le_sum (f := (W · a)) (fun e _ => w0 e a) (mem_univ (F a))).trans (sum_comm.le.trans ((sum_le_card_nsmul _ _ (G : ℝ) fun e _ => ?_).trans (by simp)))
    simp only [W, av, ← sum_div]; rw [sum_comm]
    exact (av_le fun _ => hy_sum g ..).trans (av_const _).le
omit o
variable {B : Type} {Rq Rl : B → Type} {IM J : ∀ b, Rq b → Type} (S : ∀ b, Sgn π Key (Rq b) (Rl b) (IM b) (J b) Sd)
/-- one key under several signers (shapes): the request names one -/
def sum : Sgn π Key (Σ b, Rq b) (Σ b, Rl b) (fun r => IM r.1 r.2) (fun r => J r.1 r.2) Sd := ⟨fun r => (S r.1).mp r.2, fun a r => (S r.1).cp a r.2, fun a r g h => ((S r.1).pub a r.2 g h).bind fun v => .ret ⟨_, v⟩⟩
theorem sum_vw (f a r g h) : (sum S).vw f a r g h = let v := (S r.1).vw f a r.2 g h; (⟨_, v.1⟩, v.2) := by rw [vw, sum]; dsimp only; rw [run_bnd, Ideal.log_bnd]; rfl
theorem sum_ok [∀ b r, DecidableEq (IM b r)] [∀ b r, DecidableEq (J b r)] [∀ b r, Fintype (IM b r)] [∀ b r, Fintype (J b r)] {lab : ∀ b, Rq b → Rows.D} (p0 : 0 ≤ p) (o : ∀ b, ∃ nm opn pt, (S b).OK F (lab b) nm opn pt p l) :
    ∃ nm opn pt, (sum S).OK F (fun r => lab r.1 r.2) nm opn pt p l := by
  choose nm opn pt o using o
  refine ⟨fun r => nm _ r.2, fun r v j => ∃ u, v = ⟨_, u⟩ ∧ opn _ r.2 u j, fun r v => if e : ∃ u, v = ⟨r.1, u⟩ then pt _ r.2 e.choose else 0, fun r => (o _).len _, fun r => (o _).km _, fun a r => (o _).kc a _,
    fun a r g h => ((o _).pub ..).bind fun _ => .ret, fun r => (o _).ms _, fun a r => (o _).new a _, fun f a r g h j => ?_, fun f a r h v j z n => ?_, fun f a a' r h e G => ?_⟩ <;> simp only [sum_vw]
  · rintro ⟨_, ⟨⟩, x⟩; rw [dif_pos ⟨_, rfl⟩]; generalize_proofs e; exact sigma_mk_injective e.choose_spec ▸ (o _).pt _ _ _ _ _ _ x
  · by_cases c : ∃ u, v.1 = ⟨r.1, u⟩
    · obtain ⟨⟨_, L⟩, u, ⟨⟩⟩ := v, c
      exact (pr_mono fun g x => And.intro (by cases x.1; rfl) x.2).trans (((o _).hid f a r.2 h (u, L) j z fun x => n ⟨u, rfl, x⟩).trans (mul_le_mul_of_nonneg_left (pr_mono fun g x => by rw [x]) p0))
    · refine (pr_false ?_).trans_le (mul_nonneg p0 (pr_nonneg _)); exact fun g x => c ⟨_, (congrArg (·.1) x.1).symm⟩
  · exact (o _).wi f a a' r.2 h e fun v => G (⟨_, v.1⟩, v.2)
#print axioms same
#print axioms sum_ok
end Sgn
end TowerProofs.SlotPrograms
