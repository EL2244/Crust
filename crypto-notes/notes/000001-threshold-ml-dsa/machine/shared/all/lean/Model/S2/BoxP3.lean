import Model.S2.BoxP2
namespace E2E.S2.Bx.Pl
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {cd : Codec} {nk cm : Nat}
variable {q : BQ K} {f : BA K → TT R} {h : BH K} {Ψ : Fam R} {r : RS K}

noncomputable def treeP {α : Type} (ok : Call K → Prop) (Tr : α → QP R (Call K) Big Bool) : OP K α → QP R (Call K) Big Bool
  | .ret a => Tr a
  | .ask c κ => if ok c then .ask c fun b => treeP ok Tr (κ b) else .coin Dist.zero fun b : Empty => b.elim
  | .coin d κ => .coin d fun b => treeP ok Tr (κ b)
theorem ev_treeP {α : Type} (ok : Call K → Prop) (Tr : α → QP R (Call K) Big Bool) (g : Call K → Big) (v : R.V) (P : OP K α) :
    ev g ind (treeP ok Tr P) v = evalD ok g (fun a => ev g ind (Tr a) v) P := by
  induction P with
  | ret a => rfl
  | coin d κ ih => exact E_congr _ ih
  | ask c κ ih =>
    simp only [treeP, evalD]
    split
    · exact ih _
    · exact E_zero_dist _
noncomputable def after (zs : List (Call K)) (cd : Codec) (nk cm : Nat) (q : BQ K) (f : BA K → TT R) (h : BH K) (r : RS K) (x : Res K) :
    QP R (Call K) Big Bool :=
  .coin (fin cd nk cm (setRo r []) q x) fun y => plainT cd nk cm (f y.1) false (· ∈ zs) ((q, y.1) :: h) (setRo y.2 [])
theorem FR_tree (hf : Fair cd h q) : FR zs cd nk cm (.ask q f) h Ψ r =
    Wf (univ Big) zs (treeP (· ∈ zs) (after zs cd nk cm q f h r) (reads cd r.1.names q)) Ψ r.1.ro :=
  E_congr _ fun g => (PV_step (· ∈ zs) hf).trans (ev_treeP (· ∈ zs) (after zs cd nk cm q f h r) _ (Ψ g) _).symm
theorem stepF_eq : stepF zs cd nk cm q f h Ψ r =
    evalL (fun x t => Wf (univ Big) zs (after zs cd nk cm q f h r x) Ψ t) (reads cd r.1.names q) r.1.ro := by
  unfold stepF
  rw [lazy_step]
  exact congrArg (fun G => evalL G _ _) (funext fun x => funext fun t => (Wf_coin _ _ Ψ t).symm)
theorem evalL_nn {α : Type} {G : α → Tab K → Rat} (hG : ∀ a t, 0 ≤ G a t) (P : OP K α) (t : Tab K) : 0 ≤ evalL G P t := by
  induction P generalizing t with
  | ret a => exact hG a t
  | coin d κ ih => exact E_nonneg _ fun b => ih b t
  | ask c κ ih => exact E_nonneg _ fun x => ih x.1 x.2
theorem Wf_ask {x : Call K} {b : Big} {t : Tab K} (κ : Big → QP R (Call K) Big Bool) (hx : look t x = some b) :
    Wf (univ Big) zs (.ask x κ) Ψ t = Wf (univ Big) zs (κ b) Ψ t := E_congr _ fun g => by
  show ev _ ind (κ (Q.over t g x)) _ = _
  rw [show Q.over t g x = b by unfold Q.over; rw [hx]; rfl]
theorem ar_fill {w a p L S D e c : Rat} (h : w ≤ (1 + e) * a + c * D) (ha : a ≤ p * (L + c * S)) (he : 0 ≤ e) (hp : 1 ≤ p) (hc : 0 ≤ c)
    (hD : 0 ≤ D) : w ≤ p * (1 + e) * (L + c * (D + S)) := by
  have a1 := Rat.mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + e by grind)
  have cD := Rat.mul_nonneg hc hD
  have a2 := Rat.mul_le_mul_of_nonneg_right hp cD
  have a3 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ p by grind) he) cD
  grind
def Asks {α : Type} : OP K α → List (Call K) → Prop
  | .ret _, l => l = []
  | .ask c κ, l => ∃ l', l = c :: l' ∧ ∀ b, Asks (κ b) l'
  | .coin .., _ => False
noncomputable def miss (zs : List (Call K)) (Ψ : Fam R) (t : Tab K) (x : Call K) : Rat :=
  if look t x = none ∧ x ∈ zs then Dx (univ Big) zs x Ψ else 0
theorem miss_nn (t : Tab K) (x : Call K) : 0 ≤ miss zs Ψ t x := by
  unfold miss; split
  · exact Dx_nonneg _ _
  · exact Rat.le_refl
theorem miss_cons (t : Tab K) (c : Call K) (b : Big) (x : Call K) : miss zs Ψ ((c, b) :: t) x ≤ miss zs Ψ t x := by
  by_cases a : look ((c, b) :: t) x = none ∧ x ∈ zs
  · have : look t x = none := by
      have := a.1
      rw [look_cons] at this; split at this
      · cases this
      · exact this
    unfold miss; rw [if_pos a, if_pos ⟨this, a.2⟩]; exact Rat.le_refl
  · rw [show miss zs Ψ ((c, b) :: t) x = 0 from if_neg a]; exact miss_nn t x
theorem ar_skip {w p L S D e c : Rat} (h : w ≤ p * (L + c * S)) (he : 0 ≤ e) (hp : 1 ≤ p) (hc : 0 ≤ c) (hD : 0 ≤ D) (hL : 0 ≤ L + c * S) :
    w ≤ p * (1 + e) * (L + c * (D + S)) := by
  have p0 : 0 ≤ p := by grind
  have a1 := Rat.mul_nonneg (Rat.mul_nonneg p0 he) hL
  have a2 := Rat.mul_nonneg (Rat.mul_nonneg p0 (show 0 ≤ 1 + e by grind)) (Rat.mul_nonneg hc hD)
  grind
theorem fill (hn : zs.Nodup) {e : Rat} (he : 0 < e) {α : Type} (Tr : α → QP R (Call K) Big Bool) (P : OP K α) : ∀ (l : List (Call K)) (t : Tab K),
    Asks P l → Wf (univ Big) zs (treeP (· ∈ zs) Tr P) Ψ t ≤ (1 + e) ^ l.length * (evalL (fun a t => Wf (univ Big) zs (Tr a) Ψ t) P t +
      (1 + e⁻¹) * Skel.lsum l (miss zs Ψ t)) := by
  have e0 := Rat.le_of_lt he
  have g1 : (1 : Rat) ≤ 1 + e := by grind
  have c0 : 0 ≤ 1 + e⁻¹ := Rat.add_nonneg (by decide) (inv_nonneg' e0)
  have p1 : ∀ j : Nat, 1 ≤ (1 + e) ^ j := fun j => by have := pow_le_pow_right g1 (Nat.zero_le j); rwa [Rat.pow_zero] at this
  have nn : ∀ (P : OP K α) l t, 0 ≤ evalL (fun a t => Wf (univ Big) zs (Tr a) Ψ t) P t + (1 + e⁻¹) * Skel.lsum l (miss zs Ψ t) := fun P l t =>
    Rat.add_nonneg (evalL_nn (fun _ _ => Wf_nonneg _ _ _) P t) (Rat.mul_nonneg c0 (lsum_nonneg fun x _ => miss_nn t x))
  induction P with
  | coin _ _ _ => exact fun _ _ h => h.elim
  | ret a =>
    intro l t hl
    cases hl
    rw [List.length_nil, Rat.pow_zero, Rat.one_mul, Skel.lsum_nil, Rat.mul_zero, Rat.add_zero]; exact Rat.le_refl
  | ask c κ ih =>
    intro l0 t ⟨l, h1, h3⟩
    subst h1
    by_cases o : c ∈ zs
    case neg =>
      refine Rat.le_trans (le_of_eq' ?_) (Rat.mul_nonneg (Rat.le_trans (by decide) (p1 _)) (nn _ _ t))
      simp only [treeP, if_neg o]
      rw [Wf_coin]; exact E_zero_dist _
    simp only [treeP, if_pos o, evalL]
    rw [List.length_cons, Rat.pow_succ, Skel.lsum_cons]
    cases lk : look t c with
    | some b =>
      rw [Wf_ask _ lk, E_lazy_some lk]
      exact ar_skip (ih b l t (h3 b)) e0 (p1 _) c0 (miss_nn t c) (nn _ _ _)
    | none =>
      have a := Wf_fresh (Ψ := Ψ) full_big hn he (.ask c fun b => treeP (· ∈ zs) Tr (κ b)) o (t := t) lk
      have b : (unif (univ Big)).E (fun b => Wf (univ Big) zs (.ask c fun b => treeP (· ∈ zs) Tr (κ b)) Ψ ((c, b) :: t)) ≤
          (unif (univ Big)).E fun b => (1 + e) ^ l.length * (evalL (fun a t => Wf (univ Big) zs (Tr a) Ψ t) (κ b) ((c, b) :: t) +
            (1 + e⁻¹) * Skel.lsum l (miss zs Ψ t)) := E_mono _ fun b => by
        rw [Wf_ask (b := b) _ (by rw [look_cons, if_pos rfl])]
        exact Rat.le_trans (ih b l ((c, b) :: t) (h3 b)) (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2
          (Rat.mul_le_mul_of_nonneg_left (lsum_le fun x _ => miss_cons t c b x) c0)) (Rat.le_trans (by decide) (p1 _)))
      rw [E_mul_left, E_add, E_const, mass_unif PF.univ_ne, Rat.one_mul] at b
      rw [E_lazy_none lk, show miss zs Ψ t c = Dx (univ Big) zs c Ψ from if_pos ⟨lk, o⟩]
      exact ar_fill a b e0 (p1 _) c0 (Dx_nonneg _ _)
theorem tags_asks {α : Type} (v th i w) (l : List (Id × Nat)) (f' : List Bytes → OP K α) (h : ∀ u, Asks (f' u) []) :
    Asks (tagsG v th i w l f') (l.map fun x => .key (v x.2) (.vtag x.1 i th w)) := by
  induction l generalizing f' with
  | nil => exact h []
  | cons x l ih => exact ⟨_, rfl, fun a => ih _ fun u => h _⟩
theorem reads_asks (s : ISt K) (q : BQ K) : Asks (reads cd s.names q) (rds s q) := by
  cases q with
  | ro c => exact ⟨_, rfl, fun _ => rfl⟩
  | check a c n tag => exact ⟨_, rfl, fun _ => rfl⟩
  | pair a b i j cx lo hi => exact ⟨_, rfl, fun _ => ⟨_, rfl, fun _ => rfl⟩⟩
  | «seal» a th i w m hs => exact ⟨_, rfl, fun _ => rfl⟩
  | vkey th i w u => exact tags_asks _ th i w u _ fun _ => rfl
  | derive a c =>
    simp only [reads, rds, ISt.name]
    cases s.names.getD a (.val []) <;> first | exact ⟨_, rfl, fun _ => rfl⟩ | exact rfl
  | eval a c =>
    simp only [reads, rds, ISt.name]
    cases s.names.getD a (.val []) <;> first | exact ⟨_, rfl, fun _ => rfl⟩ | exact rfl
  | _ => exact rfl
theorem asks_out {α : Type} (ok : Call K → Prop) (g : Call K → Big) (G : α → Rat) (P : OP K α) :
    ∀ l, Asks P l → ∀ x ∈ l, ¬ ok x → evalD ok g G P = 0 := by
  induction P with
  | ret a => intro l hl x hx; cases hl; cases hx
  | coin _ _ _ => exact fun _ h => h.elim
  | ask c κ ih =>
    intro l0 ⟨l, h1, h3⟩ x hx hz
    subst h1
    simp only [evalD]
    split
    · rename_i o
      exact ih _ l (h3 _) x ((List.mem_cons.1 hx).resolve_left fun e => hz (e ▸ o)) hz
    · rfl
theorem stepF_nn : 0 ≤ stepF zs cd nk cm q f h Ψ r := E_nonneg _ fun _ => Wf_nonneg _ _ _
theorem FR_unfair (hf : ¬ Fair cd h q) : FR zs cd nk cm (.ask q f) h Ψ r = 0 :=
  (E_congr _ fun _ => (PV_ask (· ∈ zs)).trans (if_neg hf)).trans (E_zero _)
theorem FR_fill (hn : zs.Nodup) {e : Rat} (he : 0 < e) : FR zs cd nk cm (.ask q f) h Ψ r ≤ (1 + e) ^ (rds r.1 q).length *
    (stepF zs cd nk cm q f h Ψ r + (1 + e⁻¹) * Skel.lsum (rds r.1 q) (miss zs Ψ r.1.ro)) := by
  by_cases hf : Fair cd h q
  · rw [FR_tree hf, stepF_eq]
    exact fill hn he _ _ _ _ (reads_asks r.1 q)
  · rw [FR_unfair hf]
    exact Rat.mul_nonneg (Rat.pow_nonneg (by grind)) (Rat.add_nonneg stepF_nn (Rat.mul_nonneg
      (Rat.add_nonneg (by decide) (inv_nonneg' (Rat.le_of_lt he))) (lsum_nonneg fun x _ => miss_nn _ x)))
theorem PV_ro (g : Call K → Big) (v : R.V) (x : Call K) : PV (· ∈ zs) cd nk cm g (.ask (.ro x) f) h (setRo r []) v ≤
    PV (· ∈ zs) cd nk cm g (f (.big (g x))) ((.ro x, .big (g x)) :: h) (setRo r []) v := by
  rw [PV_step (· ∈ zs) (show Fair cd h (.ro x) from trivial)]
  simp only [reads, evalD, fin, E_pure]
  split
  · exact Rat.le_refl
  · exact PV_nn _ _

end E2E.S2.Bx.Pl
