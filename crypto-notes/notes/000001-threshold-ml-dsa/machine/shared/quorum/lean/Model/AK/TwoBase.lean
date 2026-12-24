import Model.AK.Rel2
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {α β : Type} {nk cm : Nat} {cd : Codec}
  {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat} {G : β × XS K → Rat} {l : LSt K} {x : XH K} {b : ISt K} {k : KX K} {g y : BH K}

theorem W_ret (a : α) : W nk cm F (.ret a) t u o = F a t u o := by simp only [W, von]
theorem W_coin {γ : Type} (d : Dist γ) (f : γ → NP K α) : W nk cm F (.coin d f) t u o = d.E fun a => W nk cm F (f a) t u o := by simp only [W, von]
theorem W_fail : W nk cm F Prog.fail t u o = 0 := by unfold Prog.fail; rw [W_coin]; exact E_zero_dist _
theorem W_show_some {j z} (h : t j = some z) (f : Big → NP K α) : W nk cm F (sask (.show j) f) t u o = W nk cm F (f z) t (u.filter (· ≠ j)) o := by
  simp only [W, sask, von, h]
theorem W_show_none {j} (h : t j = none) (f : Big → NP K α) :
    W nk cm F (sask (.show j) f) t u o = (unifT Big).E fun z => W nk cm F (f z) (setAt t j (some z)) u o := by simp only [W, sask, von, h]
theorem W_pt (p) (f : Big → NP K α) : W nk cm F (sask (.probe true p) f) t u o = W nk cm F (f big0) t u o := by simp [W, sask, von]
theorem W_dt (j) (f : Big → NP K α) : W nk cm F (sask (.draw true j) f) t u o = W nk cm F (f big0) t u o := by simp [W, sask, von]
theorem W_probe (p) (f : Big → NP K α) {z : Rat} (h0 : 0 ≤ z) (h : (∀ e ∈ p, ¬ e.Hit t u) → W nk cm F (f big0) t u o ≤ z) :
    W nk cm F (sask (.probe false p) f) t u o ≤ z := by
  simp only [W, sask, von]; split
  · exact h0
  · rename_i c; exact h fun e he z => c ⟨trivial, e, he, z⟩
theorem W_draw_some {j} (h : t j ≠ none) (f : Big → NP K α) : W nk cm F (sask (.draw false j) f) t u o = W nk cm F (f big0) t u o := by
  simp only [W, sask, von]; rw [if_neg fun z => h z.2]
theorem W_draw_none {j} (h : t j = none) (f : Big → NP K α) :
    W nk cm F (sask (.draw false j) f) t u o = (unifT Big).E fun z => W nk cm F (f big0) (setAt t j (some z)) (j :: u) o := by
  simp only [W, sask, von]; rw [if_pos ⟨trivial, h⟩]
theorem W_kask (q) (f : OA K → NP K α) : W nk cm F (kask q f) t u o = (ko K nk cm o q).E fun r => W nk cm F (f r.1) t u r.2 := by
  simp only [W, kask, von]
theorem W_born {n : KN K} (f : NSt K → NP K α) {z : Rat} (h0 : 0 ≤ z) (h : W nk cm F (f s) t u o ≤ z) : W nk cm F (born s n f) t u o ≤ z := by
  unfold born; rw [W_pt]; exact W_probe _ _ h0 fun _ => h

theorem X_nn (h : ∀ r, 0 ≤ G r) (T : XP K β) (x b k) : 0 ≤ X cd nk cm G T x b k := E_nonneg _ h
theorem X_ret (a : β) : X cd nk cm G (.ret a) x b k = G (a, x, b, k) := by simp only [X, Prog.run, E_pure]
theorem X_coin {γ : Type} (d : Dist γ) (f : γ → XP K β) : X cd nk cm G (.coin d f) x b k = d.E fun a => X cd nk cm G (f a) x b k := by
  simp only [X, Prog.run, E_bind]
theorem X_ask {q} (h : FairX cd x q) (f : BAX K → XP K β) :
    X cd nk cm G (.ask q f) x b k = (xb cd nk cm (b, k) q).E fun r => X cd nk cm G (f r.1) ((q, r.1) :: x) r.2.1 r.2.2 := by
  simp only [X, Prog.run, E_bind, xst, if_pos h, E_map]
/-- A static call; the lemmas SB.R_* read the step. -/
theorem X_q {q : BQ K} (h : Fair cd (baseX x) q) (h1 : ∀ a, q ≠ .tell a) (h2 : ∀ sv tk i j e, q ≠ .encTo sv tk i j e)
    (h3 : ∀ sv tk i j p, q ≠ .enc sv tk i j p) (f : BA K → XP K β) : X cd nk cm G (low (.q q) f) x b k =
    (SB.rstep cd nk cm (b, k.1) q).E fun r => X cd nk cm G (f r.1) ((.q q, .a r.1) :: x) r.2.1 (r.2.2, k.2) := by
  unfold low; rw [X_ask (q := .q q) ⟨h, h1, h2⟩]
  cases q <;> first | exact absurd rfl (h3 _ _ _ _ _) | (simp only [xb, boxX, SB.rstep, Prog.wrap, E_map]; rfl)
theorem X_pad (f : Nat → XP K β) : X cd nk cm G (lowH .pad f) x b k =
    X cd nk cm G (f b.names.length) ((.pad, .a (.h b.names.length)) :: x) (b.push (.val [])) k := by
  unfold lowH low; rw [X_ask (q := .pad) trivial]; simp only [xb, boxX, ISt.give, Prog.run, E_map, E_pure]
theorem X_give (v) (f : Nat → XP K β) : X cd nk cm G (lowH (.give v) f) x b k =
    X cd nk cm G (f b.names.length) ((.give v, .a (.h b.names.length)) :: x) (b.push (.val v)) k := by
  unfold lowH low; rw [X_ask (q := .give v) trivial]; simp only [xb, boxX, ISt.give, Prog.run, E_map, E_pure]
theorem X_dup {a} (h : kindAt (baseX x) a = some .pair) (f : Nat → XP K β) : X cd nk cm G (lowH (.dup a) f) x b k =
    X cd nk cm G (f b.names.length) ((.dup a, .a (.h b.names.length)) :: x) (b.push (b.name a)) k := by
  unfold lowH low; rw [X_ask (q := .dup a) h]; simp only [xb, boxX, ISt.give, Prog.run, E_map, E_pure]
theorem X_log (f : BAX K → XP K β) : X cd nk cm G (.ask .log f) x b k = X cd nk cm G (f (.log k.2)) ((.log, .log k.2) :: x) b k := by
  rw [X_ask (q := .log) trivial]; simp only [xb, boxX, E_pure]
theorem X_key (p) (f : BAX K → XP K β) : X cd nk cm G (.ask (.key p) f) x b k =
    (SB.wk nk k.1 p).E fun r => X cd nk cm G (f (.key r.2.1 r.2.2)) ((.key p, .key r.2.1 r.2.2) :: x) b (r.1, k.2) := by
  rw [X_ask (q := .key p) trivial]; simp only [xb, boxX]; rw [SB.E_withKey]; simp only [E_pure]
/-- The names that the layer sees. -/
noncomputable def nl (l : LSt K) (bn : List (KN K)) : List (KN K) :=
  (bn.map fun n => if isTree n then n else .val []).zipIdx.map fun x => (look l.mk' x.2).getD x.1
theorem X_named (f : List (KN K) → XP K β) : ∃ x', baseX x' = baseX x ∧ X cd nk cm G (named l f) x b k = X cd nk cm G (f (nl l b.names)) x' b k :=
  ⟨(.trees, .names (b.names.map fun n => if isTree n then n else .val [])) :: x, rfl, by
    unfold named; rw [X_ask (q := .trees) trivial]; simp only [xb, boxX, E_pure]; rfl⟩
theorem X_own (j) (f : LSt K → Big → XP K β) : X cd nk cm G (own l j f) x b k =
    (lazy (univ Big) l.t j).E fun r => X cd nk cm G (f { l with t := r.2 } r.1) x b k := X_coin ..

def Grows (t t' : Tab (Slot K)) : Prop := ∀ j, t j ≠ none → t' j = t j
theorem Grows.rfl' (t : Tab (Slot K)) : Grows t t := fun _ _ => rfl
theorem Grows.nn {t' j} (h : Grows t t') (a : t j ≠ none) : t' j ≠ none := by rwa [h j a]
theorem Grows.trans {t' t''} (h : Grows t t') (h' : Grows t' t'') : Grows t t'' := fun j a => (h' j (h.nn a)).trans (h j a)
theorem Grows.set {j} (h : t j = none) (z) : Grows t (setAt t j z) := fun _ => keep h
theorem iv_set {j} (h : ¬ Deep j) (z) : iv (setAt t j z) = iv t := funext fun n => by
  have e : ∀ i, Deep i → setAt t j z i = t i := fun i y => setAt_ne _ _ fun w => h (w ▸ y)
  cases n <;> first | rfl | skip
  · exact congrArg (tk 32) (e _ trivial)
  · simp only [iv, NSt.iparts, sumT, List.foldr_cons, List.foldr_nil]; rw [e (.irow ..) trivial, e (.irow ..) trivial]
theorem Read.grow {t' e} (h : Read s t g e) (e' : Grows t t') : Read s t' g e := ⟨h.1, h.2.1, e'.nn h.2.2⟩

end E2E.AK
