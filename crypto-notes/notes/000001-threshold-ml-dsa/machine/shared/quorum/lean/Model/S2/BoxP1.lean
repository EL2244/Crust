import Model.S2.BoxD
namespace E2E.S2.Bx.Pl
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
attribute [local irreducible] unifT
variable {K : Kem1} {cd : Codec} {nk cm : Nat}

section sem
variable {α : Type} (ok : Call K → Prop) (st : KStep K)
/-- The value of a program over oracle and KEM, read through a table. -/
noncomputable def pr (g : Call K → Big) (F : α → Tab K → S2.KS K → Rat) : OK K α → Tab K → S2.KS K → Rat
  | .ret a, t, k => F a t k
  | .ask (.inl c) κ, t, k => if ok c then (match look t c with
      | some b => pr g F (κ (.inl b)) t k
      | none => pr g F (κ (.inl (g c))) ((c, g c) :: t) k) else 0
  | .ask (.inr q) κ, t, k => (st k q).E fun r => pr g F (κ (.inr r.1)) t r.2
  | .coin d κ, t, k => d.E fun b => pr g F (κ b) t k
noncomputable def pd (tb : Call K → Big) (F : α → S2.KS K → Rat) : OK K α → S2.KS K → Rat
  | .ret a, k => F a k
  | .ask (.inl c) κ, k => if ok c then pd tb F (κ (.inl (tb c))) k else 0
  | .ask (.inr q) κ, k => (st k q).E fun r => pd tb F (κ (.inr r.1)) r.2
  | .coin d κ, k => d.E fun b => pd tb F (κ b) k
theorem pr_eq (g : Call K → Big) (F : α → Tab K → S2.KS K → Rat) (P : OK K α) (t : Tab K) (k : S2.KS K) :
    Skel.Q.pv g (fun y => F y.1.1 y.1.2 y.2) ((P.via (recT ok) t).via (kemIn st) k) = pr ok st g F P t k := by
  induction P generalizing t k with
  | ret a => rfl
  | coin d κ ih => exact E_congr _ fun b => ih b t k
  | ask q κ ih =>
    cases q with
    | inr q => exact E_congr _ fun r => ih (.inr r.1) t r.2
    | inl c =>
      simp only [Prog.via, recT, pr]
      by_cases o : ok c
      · rw [if_neg (not_not_intro o), if_pos o]
        cases look t c with
        | some b => exact ih (.inl b) t k
        | none => exact ih (.inl (g c)) ((c, g c) :: t) k
      · rw [if_pos o, if_neg o]; exact E_zero_dist _
theorem over_rec (g : Call K → Big) {t : Tab K} {c : Call K} (h : look t c = none) : Q.over ((c, g c) :: t) g = Q.over t g := by
  funext z
  rw [over_cons]
  by_cases e : z = c
  · subst e; rw [setAt_self]; unfold Q.over; rw [h]; rfl
  · rw [setAt_ne _ _ e]
theorem pr_pd (g tb : Call K → Big) {F : α → Tab K → S2.KS K → Rat} {F0 : α → S2.KS K → Rat}
    (hF : ∀ a t k, Q.over t g = tb → F a t k = F0 a k) (P : OK K α) (t : Tab K) (k : S2.KS K) (ht : Q.over t g = tb) :
    pr ok st g F P t k = pd ok st tb F0 P k := by
  induction P generalizing t k with
  | ret a => exact hF a t k ht
  | coin d κ ih => exact E_congr _ fun b => ih b t k ht
  | ask q κ ih =>
    cases q with
    | inr q => exact E_congr _ fun r => ih _ t r.2 ht
    | inl c =>
      simp only [pr, pd]
      split
      · have e : tb c = (look t c).getD (g c) := by rw [← ht]; rfl
        cases l : look t c with
        | some b => rw [l] at e; rw [e]; exact ih _ t k ht
        | none => rw [l] at e; rw [e]; exact ih _ _ k ((over_rec g l).trans ht)
      · rfl
theorem pd_upK (tb : Call K → Big) (F : α → S2.KS K → Rat) (P : KP K α) (k : S2.KS K) :
    pd ok st tb F (upK P) k = (P.run st k).E fun y => F y.1 y.2 := by
  induction P generalizing k with
  | ret a => exact (E_pure (a, k) fun y => F y.1 y.2).symm
  | ask q κ ih => simp only [Prog.run, E_bind, upK, pd]; exact E_congr _ fun r => ih r.1 r.2
  | coin d κ ih => simp only [Prog.run, E_bind]; exact E_congr _ fun b => ih b k
noncomputable def evalD (tb : Call K → Big) (G : α → Rat) : OP K α → Rat
  | .ret a => G a
  | .ask c κ => if ok c then evalD tb G (κ (tb c)) else 0
  | .coin d κ => d.E fun b => evalD tb G (κ b)
noncomputable def evalL (G : α → Tab K → Rat) : OP K α → Tab K → Rat
  | .ret a, t => G a t
  | .ask c κ, t => (lazy (univ Big) t c).E fun x => evalL G (κ x.1) x.2
  | .coin d κ, t => d.E fun b => evalL G (κ b) t
end sem

abbrev Res (K : Kem1) := Option (BA K × Option (KN K))
def jv (l : List (KN K)) (h : Nat) : Bytes := match l.getD h (.val []) with | .val v => v | _ => []
def tagsG {α : Type} (v : Nat → Bytes) (th : Y) (i : Id) (w : Wt) : List (Id × Nat) → (List Bytes → OP K α) → OP K α
  | [], f => f []
  | x :: l, f => .ask (.key (v x.2) (.vtag x.1 i th w)) fun a => tagsG v th i w l fun r => f (a.take 64 :: r)
noncomputable def reads (cd : Codec) (l : List (KN K)) : BQ K → OP K (Res K)
  | .ro c => .ask c fun b => .ret (some (.big b, none))
  | .derive h c => match l.getD h (.val []) with
      | .val v => .ask (.key v c) fun x => .ret (some (.h l.length, some (.val (x.take c.len))))
      | _ => .ret none
  | .pair a b i j cx lo hi => .ask (.key (jv l a) (.pair i j cx lo hi)) fun x => .ask (.key (jv l b) (.pair j i cx lo hi)) fun y =>
      .ret (some (.h l.length, some (.val (xorB (x.take 64) (y.take 64)))))
  | .eval h c => match l.getD h (.val []) with | .val v => .ask (.key v c) fun x => .ret (some (.big x, none)) | _ => .ret none
  | .check h c n tag => .ask (.key (jv l h) c) fun x => .ret (some (.bit (decide (tag = x.take n)), none))
  | .vkey th i w u => tagsG (jv l) th i w u fun tg => .ret (some (.h l.length, some (.val (sumOf tg))))
  | .seal sk th i w m hs => .ask (.key (jv l sk) (.stream th i w)) fun z =>
      .ret (some (.bytes (xorB (cd.plain m (hs.map (jv l))) (z.take (cd.plain m (hs.map (jv l))).length)), none))
  | _ => .ret none
noncomputable def fin (cd : Codec) (nk cm : Nat) (r : RS K) (q : BQ K) : Res K → Dist (BA K × RS K)
  | none => rstep cd nk cm r q
  | some (a, none) => .pure (a, r)
  | some (a, some n) => .pure (a, pushN r n)

variable {r r' : RS K} {q : BQ K}
theorem not_val {n : KN K} (h : ∀ v, n = .val v → False) : ¬ isVal n := by cases n <;> first | exact fun _ => h _ rfl | exact id
theorem noread (h : reads cd r.1.names q = .ret none) (Φ : BA K × RS K → Rat) :
    (rstep cd nk cm r q).E Φ = (rstep cd nk cm (setRo r []) q).E fun y => Φ (y.1, setRo y.2 r.1.ro) := by
  cases q with
  | hash x => rw [R_hash, R_hash]; rfl
  | ek p => rw [R_ek, R_ek]; rfl
  | hedge p => rw [R_hedge, R_hedge]; rfl
  | mention y => rw [R_mention, R_mention]; rfl
  | dec p ct => rw [R_dec, R_dec]; rfl
  | enc cv tk i j p => rw [R_enc, R_enc]; rfl
  | encTo cv tk i j e => rw [R_encTo, R_encTo]; rfl
  | sum a b => rw [R_sum, R_sum]; rfl
  | tell a => rw [R_tell, R_tell]; rfl
  | derive a c =>
    have n : ¬ isVal (r.1.name a) := not_val fun v e => by simp only [reads] at h; rw [show r.1.names.getD a _ = _ from e] at h; cases h
    by_cases sc : seedCall c
    · rw [R_derive_seed r _ c n sc, R_derive_seed (setRo r []) _ c n sc]; rfl
    · rw [R_derive_tree r _ c n sc, R_derive_tree (setRo r []) _ c n sc]; rfl
  | eval a c =>
    have n : ¬ isVal (r.1.name a) := not_val fun v e => by simp only [reads] at h; rw [show r.1.names.getD a _ = _ from e] at h; cases h
    rw [R_eval_tree r _ c n, R_eval_tree (setRo r []) _ c n]; rfl
  | vkey th i w l => cases l <;> cases h
  | _ => cases h
theorem pd_tags {α β : Type} (ok : Call K → Prop) (st : KStep K) (tb : Call K → Big) (F : α → S2.KS K → Rat) (G : β → Rat) (v th i w)
    (k : S2.KS K) (l : List (Id × Nat)) (f : List Bytes → OK K α) (f' : List Bytes → OP K β)
    (h : ∀ t, pd ok st tb F (f t) k = evalD ok tb G (f' t)) : pd ok st tb F (tagsP v th i w l f) k = evalD ok tb G (tagsG v th i w l f') := by
  induction l generalizing f f' with
  | nil => exact h []
  | cons x l ih => exact congrArg (fun z => if ok _ then z else 0) (ih _ _ fun t => h _)
theorem pd_step (ok : Call K → Prop) (tb : Call K → Big) (F0 : BA K → RS K → Rat) (r : RS K) (q : BQ K) :
    pd ok (kst K nk cm) tb (fun a k => F0 a.1 (setRo (a.2, k) [])) (boxJP cd r.1 q) r.2 =
      evalD ok tb (fun x => (fin cd nk cm (setRo r []) q x).E fun y => F0 y.1 (setRo y.2 [])) (reads cd r.1.names q) := by
  have other : boxJP cd r.1 q = upK (boxJ cd r.1 q) → reads cd r.1.names q = .ret none →
      pd ok (kst K nk cm) tb (fun a k => F0 a.1 (setRo (a.2, k) [])) (boxJP cd r.1 q) r.2 =
      evalD ok tb (fun x => (fin cd nk cm (setRo r []) q x).E fun y => F0 y.1 (setRo y.2 [])) (reads cd r.1.names q) := fun e1 e2 => by
    rw [e1, e2, pd_upK]
    exact (R_def r (fun y => F0 y.1 (setRo y.2 [])) q).symm.trans (noread e2 _)
  have pu0 : ∀ {x : Rat} {a : BA K × RS K}, x = F0 a.1 (setRo a.2 []) → x = (Dist.pure a).E (fun y => F0 y.1 (setRo y.2 [])) :=
    fun h => by rw [E_pure, h]
  have pu : ∀ {c : Prop} [Decidable c] {x : Rat} {a : BA K × RS K}, x = F0 a.1 (setRo a.2 []) →
      (if c then x else 0) = if c then (Dist.pure a).E (fun y => F0 y.1 (setRo y.2 [])) else 0 := fun h => by rw [E_pure, h]
  cases q with
  | ro c => exact pu rfl
  | check a c n tag => exact pu rfl
  | pair a b i j cx lo hi => exact congrArg (fun z => if ok _ then z else 0) (pu rfl)
  | «seal» a th i w m hs => exact pu rfl
  | vkey th i w l => exact pd_tags ok _ tb _ _ _ th i w r.2 l _ _ fun t => pu0 rfl
  | derive a c =>
    cases e : r.1.name a with
    | val v => simp only [boxJP, reads, e, show r.1.names.getD a (.val []) = _ from e]; exact pu rfl
    | _ => exact other (by simp only [boxJP, e]) (by simp only [reads, show r.1.names.getD a (.val []) = _ from e])
  | eval a c =>
    cases e : r.1.name a with
    | val v => simp only [boxJP, reads, e, show r.1.names.getD a (.val []) = _ from e]; exact pu rfl
    | _ => exact other (by simp only [boxJP, e]) (by simp only [reads, show r.1.names.getD a (.val []) = _ from e])
  | _ => exact other rfl rfl
theorem accT_eval {β : Type} (G : β → Tab K → Rat) (th i w) (l : List (Id × Nat)) (r : RS K) (t : Tab K) (F : List Bytes → RS K → Rat)
    (f' : List Bytes → OP K β) (h : ∀ u t, F u (setRo r t) = evalL G (f' u) t) :
    accT th i w l F (setRo r t) = evalL G (tagsG (jv r.1.names) th i w l f') t := by
  induction l generalizing F f' t with
  | nil => exact h [] t
  | cons x l ih =>
    show (lazy (univ Big) t (.key (jv r.1.names x.2) (.vtag x.1 i th w))).E
        (fun y => accT th i w l (fun u => F (y.1.take 64 :: u)) (setRo r y.2)) =
      (lazy (univ Big) t (.key (jv r.1.names x.2) (.vtag x.1 i th w))).E
        fun y => evalL G (tagsG (jv r.1.names) th i w l fun u => f' (y.1.take 64 :: u)) y.2
    exact E_congr _ fun y => ih y.2 _ _ fun u t => h _ t
theorem lazy_step (Φ : BA K × RS K → Rat) (r : RS K) (q : BQ K) : (rstep cd nk cm r q).E Φ =
    evalL (fun x t => (fin cd nk cm (setRo r []) q x).E fun y => Φ (y.1, setRo y.2 t)) (reads cd r.1.names q) r.1.ro := by
  have other : reads cd r.1.names q = .ret none → (rstep cd nk cm r q).E Φ =
      evalL (fun x t => (fin cd nk cm (setRo r []) q x).E fun y => Φ (y.1, setRo y.2 t)) (reads cd r.1.names q) r.1.ro := fun e => by
    rw [e]; exact noread e Φ
  have pu : ∀ (t : Tab K) {x : Rat} {a : BA K × RS K}, x = Φ (a.1, setRo a.2 t) →
      x = (Dist.pure a).E (fun y => Φ (y.1, setRo y.2 t)) := fun t _ _ h => by rw [E_pure, h]
  cases q with
  | ro c => rw [R_ro]; exact E_congr _ fun y => pu y.2 rfl
  | check a c n tag => rw [R_check]; exact E_congr _ fun y => pu y.2 rfl
  | pair a b i j cx lo hi => rw [R_pair]; exact E_congr _ fun y => E_congr _ fun z => pu z.2 rfl
  | «seal» a th i w m hs => rw [R_seal]; unfold accSeal acc; simp only [reads, evalL]; exact E_congr _ fun y => pu y.2 rfl
  | vkey th i w l => rw [R_vkey]; exact accT_eval _ th i w l r r.1.ro _ _ fun u t => pu t rfl
  | derive a c =>
    cases e : r.1.name a with
    | val v =>
      have j : jval r.1 a = v := by simp only [jval, e]
      rw [R_derive_val r _ c e]; simp only [reads, show r.1.names.getD a (.val []) = _ from e, acc, j]
      exact E_congr _ fun y => pu y.2 rfl
    | _ => exact other (by simp only [reads, show r.1.names.getD a (.val []) = _ from e])
  | eval a c =>
    cases e : r.1.name a with
    | val v =>
      have j : jval r.1 a = v := by simp only [jval, e]
      rw [R_eval_val r _ c e]; simp only [reads, show r.1.names.getD a (.val []) = _ from e, acc, j]
      exact E_congr _ fun y => pu y.2 rfl
    | _ => exact other (by simp only [reads, show r.1.names.getD a (.val []) = _ from e])
  | _ => exact other rfl

end E2E.S2.Bx.Pl
