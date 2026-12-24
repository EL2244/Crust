import Model.Skel.FSModel
namespace Skel
open Dist Prog
set_option linter.unusedSectionVars false

variable {Msg X Y W1 J I O KQ B F σ : Type}
  [DecidableEq X] [DecidableEq Y] [DecidableEq Msg] [DecidableEq J]

theorem look_mem_values {τ : Table X Y} {x : X} {y : Y} (h : look τ x = some y) :
    y ∈ τ.map Prod.snd := by
  induction τ with
  | nil => simp [look] at h
  | cons e τ ih =>
    obtain ⟨x', y'⟩ := e
    simp only [look] at h
    split at h
    · cases h; simp
    · simp only [List.map_cons, List.mem_cons]; exact Or.inr (ih h)

theorem E_lazy_fst_congr (uY : List Y) {τ τ' : Table X Y} {x : X} (h : look τ x = look τ' x)
    (f : Y → Rat) : (lazy uY τ x).E (fun r => f r.1) = (lazy uY τ' x).E (fun r => f r.1) := by
  cases hx : look τ x with
  | some y => rw [E_lazy_some hx, E_lazy_some (h ▸ hx)]
  | none => rw [E_lazy_none hx, E_lazy_none (h ▸ hx)]

namespace Pubs
variable (P : Pubs Msg X Y W1 I B F)

/-- What FIPS 204's encodings give: μ is the first 64 bytes of μ‖w1Encode(w1), M' follows tr,
and tr‖M' = μ‖w1Encode(w1) forces μ = tr.  The entries fixed with the key hold no tr‖M'. -/
structure Enc : Prop where
  ch_inj : ∀ μ w μ' w', P.chPt μ w = P.chPt μ' w' → μ = μ'
  mu_inj : ∀ m m', P.muPt m = P.muPt m' → m = m'
  sep : ∀ m μ w, P.muPt m = P.chPt μ w → μ = P.tr
  tbl0_mu : ∀ m, look P.tbl0 (P.muPt m) = none

structure Inv (τ ov τ₀ : Table X Y) (sg : List Msg) : Prop where
  sum : ∀ x, look τ x = (look ov x).or (look τ₀ x)
  prog : ∀ e ∈ ov, ∃ m ∈ sg, ∃ μ w, e.1 = P.chPt μ w ∧ look τ₀ (P.muPt m) = some μ
  inj : ∀ m m' y, look τ₀ (P.muPt m) = some y → look τ₀ (P.muPt m') = some y → m = m'
  ntr : ∀ m, look τ₀ (P.muPt m) ≠ some P.tr

variable {P}

theorem Inv.ov_mu (hE : P.Enc) {τ ov τ₀ : Table X Y} {sg} (h : P.Inv τ ov τ₀ sg) (m : Msg) :
    look ov (P.muPt m) = none := by
  apply Classical.byContradiction; intro hn
  obtain ⟨e, he, hx⟩ := look_ne_none hn
  obtain ⟨m', _, μ, w, h1, h2⟩ := h.prog e he
  have := hE.sep m μ w (hx.symm.trans h1)
  exact h.ntr m' (this ▸ h2)

theorem Inv.fresh (hE : P.Enc) {τ ov τ₀ : Table X Y} {sg} (h : P.Inv τ ov τ₀ sg) {x : X} {y : Y}
    (h1 : look ov x = none) (h2 : look τ₀ x = none) (hy : y ∉ P.tr :: τ.map Prod.snd) :
    P.Inv ((x, y) :: τ) ov ((x, y) :: τ₀) sg := by
  have hy1 : y ≠ P.tr := fun e => hy (by simp [e])
  have hy2 : ∀ m, look τ₀ (P.muPt m) ≠ some y := fun m e => hy (by
    have : look τ (P.muPt m) = some y := by rw [h.sum, h.ov_mu hE, e]; rfl
    exact List.mem_cons_of_mem _ (look_mem_values this))
  refine ⟨fun z => ?_, fun e he => ?_, fun m m' y' a b => ?_, fun m => ?_⟩
  · simp only [look]; split
    · rename_i e; subst e; rw [h1]; rfl
    · exact h.sum z
  · obtain ⟨m, hm, μ, w, a, b⟩ := h.prog e he
    refine ⟨m, hm, μ, w, a, ?_⟩
    have : ¬ x = P.muPt m := fun e => by rw [e, b] at h2; cases h2
    simp only [look, this, if_false]; exact b
  · simp only [look] at a b
    split at a <;> split at b
    · rename_i e e'; exact hE.mu_inj _ _ (e.symm.trans e')
    · cases a; exact absurd b (hy2 m')
    · cases b; exact absurd a (hy2 m)
    · exact h.inj m m' y' a b
  · simp only [look]; split
    · intro e; cases e; exact hy1 rfl
    · exact h.ntr m

theorem E_askH {γ : Type} (uY : List Y) (ov τ₀ : Table X Y) (x : X) (k : Y → Prog X Y γ) (G) :
    ((askH ov x k).run (lazy uY) τ₀).E G = match look ov x with
      | some y => ((k y).run (lazy uY) τ₀).E G
      | none => (lazy uY τ₀ x).E (fun r => ((k r.1).run (lazy uY) r.2).E G) := by
  unfold askH; cases look ov x <;> simp [run]

theorem hash_sim (hE : P.Enc) {τ ov τ₀ : Table X Y} {sg} (h : P.Inv τ ov τ₀ sg) (x : X)
    (f f' : Y × Table X Y → Rat) (hf' : ∀ r, 0 ≤ f' r)
    (hf : ∀ y τ' τ₀', P.Inv τ' ov τ₀' sg → (look ov x = none → look τ₀' x = some y) →
      f (y, τ') ≤ f' (y, τ₀')) :
    (P.lazyG τ x).E f ≤ match look ov x with
      | some y => f' (y, τ₀)
      | none => (lazy P.uY τ₀ x).E f' := by
  have hs := h.sum x
  cases h1 : look ov x with
  | some y =>
    rw [h1] at hs
    simp only [lazyG, hs, Option.some_or, E_pure]
    exact hf y τ τ₀ h (fun e => by rw [h1] at e; cases e)
  | none =>
    rw [h1, Option.none_or] at hs
    cases h2 : look τ₀ x with
    | some y =>
      simp only [lazyG, hs, h2, E_pure, E_lazy_some h2]
      exact hf y τ τ₀ h (fun _ => h2)
    | none =>
      simp only [lazyG, hs, h2, E_bind, E_lazy_none h2]
      apply E_mono; intro y
      split
      · rw [E_zero_dist]; exact hf' _
      · rename_i hy
        rw [E_pure]
        exact hf y _ _ (h.fresh hE h1 h2 hy) (fun _ => by simp [look])

theorem open_sim {τ ov τ₀ : Table X Y} {sg} (h : P.Inv τ ov τ₀ sg) {ρ : Type}
    (st : Step ρ (LQ J I O KQ) (B × Y)) (ls : ρ) (i : Nat) (j : J) (m : Msg) (inp : I) (μ : Y)
    (hμ : look τ₀ (P.muPt m) = some μ) (G G' : ((Y ⊕ B) × Top Msg X Y) × ρ → Rat)
    (hG : ∀ a τ' ov' sg' ls', P.Inv τ' ov' τ₀ sg' →
      G ((a, (τ', sg')), ls') ≤ G' ((a, (ov', sg')), ls')) :
    ((P.implOpen τ sg i j m inp μ).run st ls).E G ≤ ((P.implOpen ov sg i j m inp μ).run st ls).E G' := by
  simp only [implOpen, run, E_bind]
  apply E_mono; intro w
  cases ho : P.opened w.1.1 with
  | false => simp only [Bool.false_eq_true, if_false, run, E_pure]; exact hG _ _ _ _ _ h
  | true =>
    simp only [if_true, run, E_bind]
    apply E_mono_supp; intro u hu
    have hk := pickSim_keys P.uY P.pass w.1.2 (fun x => ∃ w, x = P.chPt μ w) _ (fun x hx => by
      simp only [pts, ho, if_true] at hx
      obtain ⟨w, _, e⟩ := List.mem_map.mp hx; exact ⟨w, e.symm⟩) [] (by simp) hu
    have hI : P.Inv (u.2 ++ τ) (u.2 ++ ov) τ₀ (m :: sg) := by
      refine ⟨fun x => ?_, fun e he => ?_, h.inj, h.ntr⟩
      · rw [look_append, look_append, h.sum, Option.or_assoc]
      · rcases List.mem_append.mp he with he | he
        · obtain ⟨w, e'⟩ := hk e he; exact ⟨m, by simp, μ, w, e', hμ⟩
        · obtain ⟨m', hm, r⟩ := h.prog e he; exact ⟨m', by simp [hm], r⟩
    cases u.1 with
    | true => simp only [if_true, run, E_pure]; exact hG _ _ _ _ _ hI
    | false =>
      simp only [Bool.false_eq_true, if_false, run, E_bind, E_pure]
      exact E_mono _ (fun r => hG _ _ _ _ _ hI)

def Rel (P : Pubs Msg X Y W1 I B F) {ρ : Type} (s : Top Msg X Y × ρ)
    (s' : (Top Msg X Y × ρ) × Table X Y) : Prop :=
  s'.1.1.2 = s.1.2 ∧ s'.1.2 = s.2 ∧ P.Inv s.1.1 s'.1.1.1 s'.2 s.1.2

theorem step_sim (hE : P.Enc) (S : Sys (LQ J I O KQ) (B × Y)) (s s') (q : AQ Msg X J I O KQ)
    (h : Rel P s s') (f f') (hf : ∀ a t t', Rel P t t' → f (a, t) ≤ f' (a, t'))
    (hf' : ∀ r, 0 ≤ f' r) :
    (wrap P.impl S.step s q).E f ≤ (wrap (P.implKO S) (lazy P.uY) s' q).E f' := by
  obtain ⟨⟨τ, sg⟩, ls⟩ := s
  obtain ⟨⟨⟨ov, sg'⟩, ls'⟩, τ₀⟩ := s'
  obtain ⟨e1, e2, hI⟩ := h
  simp only at e1 e2 hI
  subst e1 e2
  cases q with
  | kg q =>
    simp only [wrap, impl, implKO, run, E_map, E_bind, E_pure]
    exact E_mono _ (fun r => hf _ _ _ ⟨rfl, rfl, hI⟩)
  | oth i o =>
    simp only [wrap, impl, implKO, run, E_map, E_bind, E_pure]
    exact E_mono _ (fun r => hf _ _ _ ⟨rfl, rfl, hI⟩)
  | hash x =>
    simp only [wrap, impl, implKO, run, E_map, E_bind, E_pure, E_askH]
    exact hash_sim hE hI x _ (fun r => f' (.inl r.1, (((ov, sg'), ls'), r.2))) (fun _ => hf' _)
      (fun y τ' τ₀' hI' _ => hf _ _ _ ⟨rfl, rfl, hI'⟩)
  | opn i j m inp =>
    simp only [wrap, impl, implKO, run, E_map, E_bind, E_pure, E_askH]
    exact hash_sim hE hI (P.muPt m) _
      (fun r => ((P.implOpen ov sg' i j m inp r.1).run S.step ls').E
        (fun z => f' (z.1.1, ((z.1.2, z.2), r.2))))
      (fun _ => E_nonneg _ (fun _ => hf' _))
      (fun y τ' τ₀' hI' hy => open_sim hI' S.step ls' i j m inp y (hy (hI.ov_mu hE m)) _ _
        (fun a τ'' ov' sg'' ls'' hI'' => hf _ _ _ ⟨rfl, rfl, hI''⟩))

theorem final_sim (hE : P.Enc) {τ ov τ₀ : Table X Y} {sg} (h : P.Inv τ ov τ₀ sg) (f : F) :
    (P.lazyG τ (P.muPt (P.msg f))).E
        (fun r => P.lateWin (B := B) ((f, .inl r.1), (r.2, sg))) ≤ P.verify τ₀ f := by
  have := hash_sim hE h (P.muPt (P.msg f))
    (fun r => P.lateWin (B := B) ((f, .inl r.1), (r.2, sg)))
    (fun r => (lazy P.uY r.2 (P.chPt r.1 (P.w1 f))).E (fun r' => ind (P.ok f r'.1)))
    (fun _ => E_nonneg _ (fun _ => ind_nonneg _)) (fun y τ' τ₀' hI hy => by
      have hy := hy (h.ov_mu hE _)
      simp only [lateWin]
      split
      · exact E_nonneg _ (fun _ => ind_nonneg _)
      · rename_i hm
        have hov : look ov (P.chPt y (P.w1 f)) = none := by
          apply Classical.byContradiction; intro hn
          obtain ⟨e, he, hx⟩ := look_ne_none hn
          obtain ⟨m', hm', μ, w, h1, h2⟩ := hI.prog e he
          have e' := hE.ch_inj _ _ _ _ (hx.symm.trans h1)
          subst e'
          exact hm (hI.inj _ _ _ hy h2 ▸ hm')
        apply le_of_eq'
        exact E_lazy_fst_congr P.uY (by rw [hI.sum, hov]; rfl) (fun y => ind (P.ok f y)))
  rw [h.ov_mu hE] at this
  exact this

theorem hop3 (hE : P.Enc) (S : Sys (LQ J I O KQ) (B × Y)) (A : Prog (AQ Msg X J I O KQ) (Y ⊕ B) F) :
    ((P.outer A).out S).E P.lateWin ≤ P.koWin (P.forgerKO S A) := by
  simp only [Prog.out, outer, koWin, forgerKO, run, E_map, E_bind, E_run_map]
  apply E_mono; intro ls
  have l := E_run_via P.impl S.step (P.withMu A) (P.tbl0, []) ls (fun z => P.lateWin (z.1, z.2.1))
  have r := E_run_via (P.implKO S) (lazy P.uY) A (([], []), ls) P.tbl0
    (fun z => P.verify z.2.2 z.1)
  simp only at l r
  rw [l, r, withMu, E_run_bind]
  have h0 : P.Inv P.tbl0 [] P.tbl0 [] := by
    refine ⟨fun x => by simp [look], by simp, fun m m' y a => ?_, fun m a => ?_⟩
    · rw [hE.tbl0_mu] at a; cases a
    · rw [hE.tbl0_mu] at a; cases a
  refine run_sim (Rel P) (fun s s' q h f f' a b => step_sim hE S s s' q h f f' a b) A
    ((P.tbl0, []), ls) ((([], []), ls), P.tbl0) ⟨rfl, rfl, h0⟩ _ _
    (fun f t t' ht => ?_) (fun z => P.verify_nonneg _ _)
  simp only [run, wrap, impl, E_bind, E_map, E_pure]
  exact final_sim hE ht.2.2 f

end Pubs
end Skel
