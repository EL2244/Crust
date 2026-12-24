import KeyMoves.Proof.EngineLaidAsks

/-! # Entries under drawn labels take their values from the oracle of the working key -/
noncomputable section
namespace KeyMoves.OnEngine.Plan
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_maps coupled_binds coupled_seq)
variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {k most : ℕ} {ε : ℝ} {α : Type}
  {z z' : State T × Named T} {S : Set (Serving D g)} {U U' : Common.Tab π.ZV}

instance (t : Team) (m : t.Mark) : Finite m.Val := by rcases m with u | _ | ⟨_ | _ | _, _⟩ | _ <;> infer_instance
instance (t : Team) (m : t.Mark) : Nonempty m.Val := by rcases m with u | _ | ⟨_ | _ | _, _⟩ | _ <;> infer_instance
theorem law_unif {t : Team} (m : t.Mark) [Fintype m.Val] : m.law = unif m.Val := by
  have e {X : Type} (i i' : Fintype X) [n : Nonempty X] : @unif X i n = @unif X i' n := by cases Subsingleton.elim i i'; rfl
  rcases m with u | _ | ⟨_ | _ | _, _⟩ | _ <;> exact e ..
/-- A uniform entry with uniform values for its label is a uniform entry. -/
theorem mend_law (w : Serving D g) (m : (π.at' w).Mark) :
    unif (Val T) = ((unif (Val T)).bind fun v => m.law.map (v, ·)).map fun y => π.mend w m y.2 y.1 := ext_mean fun φ => by
  have := Fintype.ofFinite m.Val
  let f (y : Val T × m.Val) : Val T × m.Val := (π.mend w m y.2 y.1, (π.split w m y.1.2).1)
  have inv : Involutive f := fun y => by simp [f, mend]
  have e := mean_unif_equiv inv.toPerm fun y => φ y.1
  simp only [mean_map, mean_bind, law_unif]
  refine Eq.trans ?_ (e.symm.trans (mean_unif_prod (fun y : Val T × m.Val => φ (π.mend w m y.2 y.1))))
  exact ((mean_unif_prod fun y : Val T × m.Val => φ y.1).trans (by simp only [mean_const])).symm

section Put
variable {Y : Type} {V : Y → Type}
/-- The table with one more entry. -/
def put (U : Common.Tab V) (q : Y) (v : V q) : Common.Tab V := update U q (some v)
theorem put_self (U : Common.Tab V) (q : Y) (v : V q) : put U q v q = some v := update_self ..
theorem put_ne {U : Common.Tab V} {q y : Y} {v : V q} (h : y ≠ q) : put U q v y = U y := update_of_ne h ..
theorem ro_put (ν : (y : Y) → PMF (V y)) {U : Common.Tab V} {q : Y} (h : U q = none) : ro ν q U = (ν q).map fun v => (v, put U q v) := ro_none ν h
end Put
variable (π) in
/-- The position may come to lie under the drawn label `c`. -/
def Reserved (c : π.Spot) (y : Pos T) : Prop := y.2 = D.H (π.word c.1 c.2) ∧ (y.1 = none ∨ ∃ rid X, c.2 = .round rid X)
variable (π) in
/-- A call that reads no drawn label of the oracles, and no position that a working key outside `S` may need. -/
def Clear (S : Set (Serving D g)) : π.Z → Prop
  | .inl y => ∀ c : π.Spot, c.1 ∉ S → π.Drawn c.1 c.2 → ¬ π.Reserved c y
  | .inr o => ∀ m, o.2 = .inr m → ¬ π.Drawn o.1 m
variable (π) in
def route (z : State T × Named T) (S : Set (Serving D g)) : (q : π.Z) → π.O (π.ZV q)
  | .inl y => π.laid z S y
  | .inr o => call (R := π.ZV) (.inr o)
variable (π) in
/-- The table of plain reads against the tables of laid reads. -/
structure Tabs (z : State T × Named T) (S : Set (Serving D g)) (U U' : Common.Tab π.ZV) : Prop where
  off : ∀ y, (¬ ∃ c : π.Spot, c.1 ∈ S ∧ π.Drawn c.1 c.2 ∧ y = π.cell z c.1 c.2) → U (.inl y) = U' (.inl y)
  own : ∀ o : π.Own, (∀ m, o.2 = .inr m → ¬ π.Drawn o.1 m) → U (.inr o) = U' (.inr o)
  held : ∀ c : π.Spot, c.1 ∈ S → π.Drawn c.1 c.2 →
    (U (.inl (π.cell z c.1 c.2)) = none ∧ U' (.inl (π.cell z c.1 c.2)) = none ∧ U' (.inr ⟨c.1, .inr c.2⟩) = none) ∨
    ∃ v x, U' (.inl (π.cell z c.1 c.2)) = some v ∧ U' (.inr ⟨c.1, .inr c.2⟩) = some x ∧ U (.inl (π.cell z c.1 c.2)) = some (π.mend c.1 c.2 x v)
  wait : ∀ c : π.Spot, c.1 ∉ S → π.Drawn c.1 c.2 → U' (.inr ⟨c.1, .inr c.2⟩) = none ∧ ∀ y, π.Reserved c y → U (.inl y) = none
theorem own_inj {c c' : π.Spot} (e : (.inr ⟨c.1, .inr c.2⟩ : π.Z) = .inr ⟨c'.1, .inr c'.2⟩) : c = c' := by
  obtain ⟨w, m⟩ := c; obtain ⟨w', m'⟩ := c'
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj e)
  cases eq_of_heq e; rfl
/-- Both tables change alike at a call that lies under no drawn label. -/
theorem Tabs.both (t : π.Tabs z S U U') {q : π.Z} (hq : π.Clear S q) (free : ∀ y, q = .inl y → ¬ ∃ c : π.Spot, c.1 ∈ S ∧ π.Drawn c.1 c.2 ∧ y = π.cell z c.1 c.2)
    {V V' : Common.Tab π.ZV} (a : ∀ y, y ≠ q → V y = U y) (a' : ∀ y, y ≠ q → V' y = U' y) (e : V q = V' q) : π.Tabs z S V V' := by
  have same {y} (h : U y = U' y) : V y = V' y := by
    by_cases c : y = q
    · subst c; exact e
    · rw [a y c, a' y c, h]
  have mark (c : π.Spot) (d : π.Drawn c.1 c.2) : (.inr ⟨c.1, .inr c.2⟩ : π.Z) ≠ q := by rintro rfl; exact hq _ rfl d
  refine ⟨fun y h => same (t.off y h), fun o h => same (t.own o h), fun c s d => ?_, fun c s d => ⟨(a' _ (mark c d)).trans (t.wait c s d).1, fun y r => ?_⟩⟩
  · have ne : (.inl (π.cell z c.1 c.2) : π.Z) ≠ q := fun h => free _ h.symm ⟨c, s, d, rfl⟩
    rw [a _ ne, a' _ ne, a' _ (mark c d)]
    exact t.held c s d
  · exact (a _ (by rintro rfl; exact hq c s d r)).trans ((t.wait c s d).2 y r)
variable (hH : Injective D.H) (ok : π.Ok C k most ε)
include hH ok
theorem Tabs.one (t : π.Tabs z S U U') {q : π.Z} (hq : π.Clear S q) :
    Coupled (fun r r' => r.1 = r'.1 ∧ π.Tabs z S r.2 r'.2) 1 0 (ro π.ν q U) (lawWith (ro π.ν) (π.route z S q) U') := by
  have plain (e : U q = U' q) (free : ∀ y, q = .inl y → ¬ ∃ c : π.Spot, c.1 ∈ S ∧ π.Drawn c.1 c.2 ∧ y = π.cell z c.1 c.2) :
      Coupled (fun r r' => r.1 = r'.1 ∧ π.Tabs z S r.2 r'.2) 1 0 (ro π.ν q U) (ro π.ν q U') := by
    rcases h : U q with _ | v
    · rw [ro_put _ h, ro_put _ (e ▸ h)]
      exact coupled_maps _ fun v _ => ⟨rfl, t.both hq free (fun y c => put_ne c) (fun y c => put_ne c)
        ((put_self ..).trans (put_self ..).symm)⟩
    · rw [ro_some _ h, ro_some _ (e ▸ h)]; exact .pure ⟨rfl, t⟩
  rcases q with y | o
  swap
  · rw [route, lawWith_call]; exact plain (t.own o hq) nofun
  rw [route, laid]
  split_ifs with h
  swap
  · rw [atPos, lawWith_call]; exact plain (t.off y h) (by rintro _ ⟨⟩; exact h)
  obtain ⟨s, d, e⟩ := h.choose_spec
  generalize h.choose = c at s d e
  subst e
  simp only [atPos, atOwn, lawWith_call_seq, lawWith_pure]
  rcases t.held c s d with ⟨a, b, o⟩ | ⟨v, x, a, b, o⟩
  swap
  · rw [ro_some _ o, ro_some _ a, PMF.pure_bind, ro_some _ b, PMF.pure_bind]; exact .pure ⟨rfl, t⟩
  rw [ro_put _ a, ro_put _ b, PMF.bind_map]
  have e (v : Val T) : ro π.ν (.inr ⟨c.1, .inr c.2⟩) (put U' (.inl (π.cell z c.1 c.2)) v) =
      c.2.law.map fun x => (x, put (put U' (.inl (π.cell z c.1 c.2)) v) (.inr ⟨c.1, .inr c.2⟩) x) :=
    ro_put _ ((put_ne (by simp)).trans o)
  simp only [comp_def, e, PMF.bind_map]
  have l : π.ν (.inl (π.cell z c.1 c.2)) = _ := mend_law c.1 c.2
  nth_rw 1 [l]
  rw [PMF.map_comp, PMF.map_bind]
  refine coupled_binds _ fun v _ => ?_
  rw [PMF.map_comp]
  refine coupled_maps _ fun x _ => ⟨rfl, fun y h => ?_, fun o' h => ?_, fun c' s' d' => ?_, fun c' s' d' => ⟨?_, fun y r => ?_⟩⟩
  · have ne : (.inl y : π.Z) ≠ .inl (π.cell z c.1 c.2) := fun e => h ⟨c, s, d, Sum.inl.inj e⟩
    exact (put_ne ne).trans ((t.off y h).trans ((put_ne (by simp)).trans (put_ne ne)).symm)
  · have ne : (.inr o' : π.Z) ≠ .inr ⟨c.1, .inr c.2⟩ := fun e => by cases e; exact h _ rfl d
    exact (put_ne (by simp)).trans ((t.own o' h).trans ((put_ne ne).trans (put_ne (by simp))).symm)
  · by_cases e : c' = c
    · subst e
      exact .inr ⟨v, x, (put_ne (by simp)).trans (put_self ..), put_self .., put_self ..⟩
    · have n₁ : (.inl (π.cell z c'.1 c'.2) : π.Z) ≠ .inl (π.cell z c.1 c.2) := fun f => e (ok.cell_inj hH d' d (congrArg Prod.snd (Sum.inl.inj f)))
      have n₂ : (.inr ⟨c'.1, .inr c'.2⟩ : π.Z) ≠ .inr ⟨c.1, .inr c.2⟩ := fun f => e (own_inj f)
      simp only [comp_apply]
      simp only [put_ne n₁, put_ne n₂, put_ne Sum.inl_ne_inr, put_ne Sum.inr_ne_inl]
      exact t.held c' s' d'
  · have n₂ : (.inr ⟨c'.1, .inr c'.2⟩ : π.Z) ≠ .inr ⟨c.1, .inr c.2⟩ := fun f => s' (own_inj f ▸ s)
    exact (put_ne n₂).trans ((put_ne (by simp)).trans (t.wait c' s' d').1)
  · exact (put_ne fun e => by cases e; exact hq c' s' d' r).trans ((t.wait c' s' d').2 y r)
theorem Tabs.run {L : α → Prop} {p : π.O α} (h : Asks (π.Clear S) p) (l : Leaves L p) (t : π.Tabs z S U U') :
    Coupled (fun r r' => r.1 = r'.1 ∧ L r.1 ∧ π.Tabs z S r.2 r'.2) 1 0 (lawWith (ro π.ν) p U) (lawWith (ro π.ν) (p.via (π.route z S)) U') := by
  induction p generalizing U U' with
  | ret a => exact .pure ⟨rfl, l, t⟩
  | draw d k ih => exact coupled_binds d fun b _ => ih b (h b) (l b) t
  | ask q k ih =>
    show Coupled _ _ _ (PMF.bind _ _) (lawWith _ (_ >>= _) U')
    rw [lawWith_seq]
    refine coupled_seq (t.one hH ok h.1) ?_
    rintro ⟨r, V⟩ ⟨_, V'⟩ ⟨rfl, t'⟩
    exact ih r (h.2 r) (l r) t'
omit hH in
theorem Tabs.next (hC : C.Ok D) (t : π.Tabs z S U U') (n : Next D C z z') (s : ∀ w ∈ S, (z.2.seeds (w.1.su D)).isSome) : π.Tabs z' S U U' := by
  have e (c : π.Spot) (a : c.1 ∈ S) (d : π.Drawn c.1 c.2) := ok.cell_keeps hC d n (s _ a)
  refine ⟨fun y h => t.off y fun ⟨c, a, d, f⟩ => h ⟨c, a, d, f.trans (e c a d).symm⟩, t.own, fun c a d => ?_, t.wait⟩
  rw [e c a d]; exact t.held c a d
theorem Tabs.insert (hC : C.Ok D) (t : π.Tabs z S U U') (w : Serving D g) : π.Tabs z (insert w S) U U' := by
  refine ⟨fun y h => t.off y fun ⟨c, a, d⟩ => h ⟨c, .inr a, d⟩, t.own, fun c _ d => ?_, fun c a => t.wait c fun b => a (.inr b)⟩
  by_cases a : c.1 ∈ S
  · exact t.held c a d
  have r : π.Reserved c (π.cell z c.1 c.2) := ⟨rfl, by
    by_cases m : ∀ rid X, c.2 ≠ .round rid X
    · exact .inl (ok.cell_none hC d m z)
    · exact .inr (by simpa only [not_forall, not_not] using m)⟩
  have n := (t.wait c a d).2 _ r
  exact .inl ⟨n, (t.off _ fun ⟨c', a', d', f⟩ => a (ok.cell_inj hH d d' (congrArg Prod.snd f) ▸ a')).symm.trans n, (t.wait c a d).1⟩

end KeyMoves.OnEngine.Plan
