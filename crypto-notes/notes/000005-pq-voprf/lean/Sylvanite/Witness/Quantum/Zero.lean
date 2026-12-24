import Sylvanite.Witness.Misses
import Sylvanite.Witness.Quantum.Sanity
import Sylvanite.Spec.Final.QClaimsRedPrf
/-!
The reductions on lists gain nothing by themselves: if the experiment never returns `true`, all assumption terms are zero,
and at one key this is so for every quantum forger whose list never has the winning length. Classical attacks keep their
advantage in the QROM.
-/
open ENNReal Function
namespace Sylvanite.Witness.QZero
open Final Final.Model Final.Scheme Suite Seeding Bridge Quantum Cost QPrf
open Sylvanite.Comp hiding pure

section tools
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ : Type} {P : α → Prop}

theorem any (c : Comp Q R α) : Always (fun _ => True) c := .of_forall (fun _ => trivial) c

theorem always_sim {c : Comp Q R α} (h : Always P c) (g : ∀ q, σ → Comp Q' R' (R q × σ)) (s) :
    Always (fun o => P o.1) (c.sim g s) := by
  induction c generalizing s with
  | pure a => exact h
  | query q k ih => exact (any _).bind fun o _ => ih _ (h _) _
  | sample p k ih => exact fun b m => ih b (h b m) s

theorem always_simE {c : Comp Q R α} (h : Always P c) (g : ∀ q, σ → Comp Q' R' (Option (R q × σ))) (s) :
    Always (fun o => ∀ a ∈ o, P a.1) (c.simE g s) := by
  induction c generalizing s with
  | pure a => rintro _ ⟨⟩; exact h
  | query q k ih =>
    refine (any _).bind fun o _ => ?_
    cases o; exacts [nofun, ih _ (h _) _]
  | sample p k ih => exact fun b m => ih b (h b m) s
end tools

section lists
variable {Q Y : Type} {R : Q → Type} {RY : Y → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]

theorem free_false {M : Reg Q} (κ : M.D ↪ K₂) (n) {c : Prog R M (Q ⊕ Y) (SumR R RY) Bool}
    (h : Always (· = false) c) (L) : Always (· = false) (Algo.den (freeS κ n c L false)) := by
  refine (always_sim (P := (· = false)) ?_ _ _).map fun _ e => e
  refine (Always.subst (P := fun o => ∀ a ∈ o, a = false) ?_ _).map fun o e => by
    cases o; exacts [rfl, e _ rfl]
  refine (always_simE (h.subst _) _ _).map fun o e => ?_
  rintro a m
  rcases o with _ | ⟨b, L⟩ <;> cases m
  exact e _ rfl

theorem algo_false {T D β : Type} [DecidableEq T] [Fintype D] [Nonempty D] {M : Reg Q} {DT} (S : Carve R T D)
    (hD : S.Dom M DT) (κ₁ : DT ↪ K₁) (κ₂ : M.D ↪ K₂) (n₁ n₂) {c : TProg R M T D β Y RY Bool}
    (h : Always (· = false) c) (L) : Always (· = false) (Algo.den (S.algo hD κ₁ κ₂ n₁ n₂ c L)) :=
  free_false _ _ (Always.subst ((always_simE h _ _).map fun o e => by cases o; exacts [rfl, e _ rfl]) _) L

theorem multi_false {Q₁ β : Type} {R₁ : Q₁ → Type} [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
    {M : Reg Q₁} {D : Finset Q} {k} (κ₁ : M.D ↪ K₁) (κ₂ : D ↪ K₂) (n₁ n₂)
    {c : MProg β R₁ R M D k (Q ⊕ Y) (SumR R RY) Bool} (h : Always (· = false) c) (L) :
    Always (· = false) (Algo.den (c.algo κ₁ κ₂ n₁ n₂ L)) :=
  free_false _ _ ((Always.subst (always_simE h _ _) _).map fun o e => by cases o; exacts [rfl, e _ rfl]) L
end lists

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

theorem hardSum_zero {play : Cost.Play P} (h : ∀ k A mat, Always (· = false) (play k A mat)) :
    hardSum P play = 0 := by
  have key : ∀ k A mat, ∀ b ∈ (play.key k A mat).support, b = false := fun k A mat => (h ..).eval _
  have col : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι (Fin P.n) P.Rq → (ι → P.Rq) → PMF Bool),
      (∀ A y, ∀ b ∈ (B A y).support, b = false) → mlweAdv P (Consts.cbdElt P) ι B = 0 :=
    fun B hB => adv_eq_zero
      (by simp only [PMF.mem_support_bind_iff]; rintro b ⟨_, -, _, -, _, -, e⟩; exact hB _ _ b e)
      (by simp only [PMF.mem_support_bind_iff]; rintro b ⟨_, -, _, -, e⟩; exact hB _ _ b e)
  have prf : Always (· = false) (redPrf play) := (any _).bind fun _ _ => h ..
  rw [hardSum, Finset.sum_eq_zero fun i _ => col _ fun A y b hb => ?_,
    Finset.sum_eq_zero fun i _ => col _ fun A y b hb => ?_, prfAdv,
    adv_eq_zero (fun b hb => ?_) fun b hb => ?_]
  · simp
  all_goals obtain ⟨_, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
  exacts [prf.eval _ b hb, prf.eval _ b hb, key _ _ _ b hb, key _ _ _ b hb]

variable (U : Thin C N) {M : Reg Bytes} {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]

theorem playWith_zero {run : Run C N} (h : ∀ k L, Always (· = false) (run k L)) :
    hardSum P (U.playWith run) = 0 :=
  hardSum_zero fun _ _ _ => (any _).bind fun ⟨o, _⟩ _ => by
    cases o; exacts [rfl, (h ..).subst _]

theorem assumed_zero (κ₁) (κ₂ : M.D ↪ K₂) (T) {c : U.Body M} (h : ∀ k, Always (· = false) (c k)) :
    U.assumed (K₁ := K₁) κ₁ κ₂ T c = 0 :=
  playWith_zero U fun k L => algo_false _ _ _ _ _ _ (h k) L

theorem play_zero (κ₁) (κ₂ : M.D ↪ K₂) (T) {B : U.Forger M} (h : ∀ k, Always (· = false) (U.body B k)) :
    hardSum P (U.play (K₁ := K₁) κ₁ κ₂ T B) = 0 := assumed_zero U κ₁ κ₂ T (c := U.body B) h

/-- The server of the reduction counts as the typed game does. -/
theorem always_serveS {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R) (E : S.cl.Thin) (ρ k) {α}
    {P : α → (S.H.Tag → ℕ) → Prop} {c : Comp _ _ α} (s : S.WState) (h : Tr₀ (stepR typedStep) P c s.cnt) :
    Always (fun o => ∀ a ∈ o, P a.1 a.2.cnt) (c.simE (serveS β E (M := M) ρ k) s) := by
  induction c generalizing s with
  | pure a => rintro _ ⟨⟩; exact h
  | sample p c ih => exact fun b m => ih b s (h b m)
  | query q c ih =>
    refine Always.bind (P := fun o => ∀ a ∈ o, stepR typedStep q a.1 s.cnt a.2.cnt) ?_ fun o e => by
      cases o; exacts [nofun, ih _ _ (h.2 _ _ (e _ rfl))]
    rcases q with (o | q) | q
    · exact (any _).map fun _ _ => by rintro _ ⟨⟩; rfl
    · exact (any _).map fun _ _ => by rintro _ ⟨⟩; rfl
    cases q with
    | hash q => exact (any _).map fun _ _ => by rintro _ ⟨⟩; rfl
    | check t x y =>
      exact (Always.subst (P := fun o => o.2 = s) ((any _).map fun _ _ => rfl) _).map fun o e => by
        rintro _ ⟨⟩; exact congrArg _ e
    | eval t r =>
      refine (any _).bind fun raw _ => ?_
      split; swap
      · rintro _ ⟨⟩; rfl
      refine (any _).bind fun o _ => ?_
      rcases o with _ | _ | w
      · exact nofun
      · rintro _ ⟨⟩; rfl
      refine (Always.subst (P := fun o => typedStep (.eval t r) o.1 s.cnt o.2.cnt) ?_ _).map fun o e => by
        rintro _ ⟨⟩; exact e
      refine (any _).bind fun raw _ => ?_
      split; swap
      · exact rfl
      split
      · exact rfl
      · exact (any _).bind fun _ _ => (any _).bind fun _ _ => rfl

theorem misses_seeing {Q R} {M : Model Q R} {Leak Leak' ok n} (f : Leak → Leak') {A : M.Adv Srv (Srv.Ans Leak') Forgery}
    (h : Misses ok n A) : Misses ok n (seeing (Srv.relabel f) A) := by
  refine (Tr.subst (I := fun g g' => g' = g) ?_ h rfl).mono fun _ _ ⟨_, a, e⟩ => e ▸ a
  rintro (q | q) g _ - rfl
  · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
  · cases q <;> exact And.intro trivial fun _ _ e => Exists.intro _ ⟨e, rfl⟩

theorem misses_upA {Q R Q'} {R' : Q' → Type} {M : Model Q R} {Leak ok n} (ι : ∀ q, Comp Q R (R' q)) (j : ∀ q, Comp Q' R' (R q))
    {A : M.Adv Srv (Srv.Ans Leak) Forgery} (h : Misses ok n A) : Misses ok n (upA ι j A) := by
  refine (Tr.subst (I := fun g g' => g' = g) ?_ h rfl).mono fun _ _ ⟨_, a, e⟩ => e ▸ a
  rintro ((q | q) | q) g g₁ - e <;> subst g₁
  · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
  · refine Tr.mono (P := fun _ g' => g' = g) ?_ fun _ _ e => ⟨_, rfl, e⟩
    unfold alone
    exact Tr.still (fun _ => by exact And.intro trivial fun _ _ e => e) _
  · cases q <;> exact And.intro trivial fun _ _ e => Exists.intro _ ⟨e, rfl⟩

/-- **The assumption terms of the first bound of `qomu` are zero** at one key, for a forger, quantum or not, whose list
never has the winning length. -/
theorem forger_zero {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F] {c : Nizk.ClientCfg P F} {k : Nizk.KeyCfg P}
    (D : Data C (proofs C.hashes c k)) (hW : Injective D.W.tag) (pk g b a) {Leak} (f : ℕ → Leak) (κ₁) (κ₂ : M.D ↪ K₂) (T)
    {A : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery} (h : Misses (Parses D) P.nMain A) :
    hardSum P ((D.thin pk g b a).play (K₁ := K₁) κ₁ κ₂ T (D.forger f 1 A)) = 0 := by
  refine play_zero _ _ _ _ fun key => ?_
  refine (always_serveS _ _ _ _ (P := fun f g => ¬ (C.suite _).OneMore g f) _ ?_).bind fun o e => ?_
  · refine (still_alone (M := (Qrom M).via D.β.lower) _ _).bind ?_
    rintro ck _ rfl
    refine (tr_cached D hW (P' := fun f g => f.2.length ≠ g f.1 * P.nMain + 1) ?_ _ _).map
      fun o _ ⟨_, a, b⟩ => not_oneMore D a b _ fun y => (partialInv encD y).getD (default : Digest)
    refine fun i _ => ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (tr_others _ (misses_upA _ _ (misses_seeing f h)) _).map fun _ _ a => a
  · rcases o with _ | ⟨fg, s⟩
    · exact rfl
    · dsimp only; rw [if_neg (e _ rfl)]; exact rfl

/-! ### Classical attacks -/

section lift
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (M : Reg Q)
  {G G' α σ Leak : Type} {RG : G → Type} {RG' : G' → Type}

theorem wrap_ofRomAdv (k : ∀ q, σ → (rom Q R).Adv G' RG' (RG q × σ)) (k' : ∀ q, σ → (qrom R M).Adv G' RG' (RG q × σ))
    (e : ∀ q s, k' q s = ofRomAdv M (k q s)) (A : (rom Q R).Adv G RG α) (s) :
    wrap k' (ofRomAdv M A) s = ofRomAdv M (wrap k A s) := by
  simp only [wrap, ofRomAdv, Comp.sim_subst, Comp.subst_sim]
  congr 1
  funext q s
  rcases q with (x | q) | g
  · exact x.elim
  · rfl
  · exact (sim_ask _ _ _).trans (e g s)

variable (S : Scheme Q R Leak)

theorem real_ofRomAdv (A : (rom Q R).Adv Srv (Srv.Ans Leak) α) : S.real (ofRomAdv M A) = S.real A := by
  rw [real, real, serve_ofRomAdv, ← run_ofRom M, ofRom, ofRom, subst_map]

theorem omuAdv_ofRomAdv (A : (rom Q R).Adv Srv (Srv.Ans Leak) Forgery) : S.omuAdv (ofRomAdv M A) = S.omuAdv A := by
  rw [Scheme.omuAdv, Scheme.omuAdv, ← real_ofRomAdv M S (S.omu A)]
  congr 2
  rw [omu, omu, wrap_ofRomAdv M S.noted S.noted fun _ _ => rfl, ofRomAdv, ofRomAdv, subst_bind]
  congr 1; funext ⟨f, b⟩
  dsimp only; split_ifs; swap; · rfl
  induction f.2.2 with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, every, subst_bind, ← ih]; rfl

/-- A simulator for quantum adversaries, asked by a classical one. -/
def restrict {Q' R'} {M' : Model Q' R'} (Y : Simulator (qrom R M) M' Leak) : Simulator (rom Q R) M' Leak where
  σ := Y.σ
  init := Y.init
  step
    | .inl (.inl e), _ => e.elim
    | .inl (.inr q), s => Y.step (.inl (.inr q)) s
    | .inr q, s => Y.step (.inr q) s

theorem poprfAdv_ofRomAdv {Q' R'} {M' : Model Q' R'} (Y : Simulator (qrom R M) M' Leak)
    (A : (rom Q R).Adv Srv (Srv.Ans Leak) Bool) : S.poprfAdv Y (ofRomAdv M A) = S.poprfAdv (restrict M Y) A := by
  rw [poprfAdv, poprfAdv, real_ofRomAdv, Scheme.ideal, Scheme.ideal, ofRomAdv, Comp.sim_subst]
  congr 4
  funext q s
  rcases q with (x | q) | g
  · exact x.elim
  · exact sim_ask _ _ _
  · refine (sim_ask _ _ _).trans ?_
    cases g <;> rfl

theorem misses_ofRomAdv {ok n} {A : (rom Q R).Adv Srv (Srv.Ans Leak) Forgery} (h : Misses ok n A) :
    Misses ok n (ofRomAdv M A) := by
  refine (Tr.subst (I := fun g g' => g' = g) ?_ h rfl).mono fun _ _ ⟨_, a, e⟩ => e ▸ a
  rintro ((q | q) | q) g _ - rfl
  · exact q.elim
  · exact And.intro trivial fun _ _ e => Exists.intro _ ⟨rfl, e⟩
  · cases q <;> exact And.intro trivial fun _ _ e => Exists.intro _ ⟨e, rfl⟩
end lift

theorem within_ofRomAdv (M : Reg Bytes) {G RG α s c n} {A : Rom.Adv G RG α} (h : Within A s c n) :
    Within (ofRomAdv M A : (Qrom M).Adv G RG α) s c n :=
  have e := classical_embeds (σ := Unit) M A
  ⟨e.2.1 _ h.1, e.2.2 _ _ h.2, e.2.2 _ _ h.3, e.2.2 _ _ h.4, e.2.2 _ _ h.5, e.2.2 _ _ h.6, e.2.2 _ _ h.7,
    e.2.2 _ _ h.8, e.2.2 _ _ h.9, e.2.2 _ _ h.10, e.2.2 _ _ h.11⟩

end Sylvanite.Witness.QZero
