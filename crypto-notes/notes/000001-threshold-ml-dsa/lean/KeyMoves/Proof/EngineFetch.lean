import KeyMoves.Proof.EngineLaidAsks
import KeyMoves.Proof.EngineTurn
import KeyMoves.Proof.Noting

/-! # What a party reads under fixed oracles -/
noncomputable section
namespace KeyMoves.OnEngine.Plan
open Common Common.KeyOnly Finset Function Classical
open SeedEngine.Setting (Has hiddenKeys)
variable {T : Sorts} {D : Design T} {C : Picks T} {g : ℕ} {π : Plan D g} {k most : ℕ} {ε : ℝ} {α : Type} (o : (z : π.Z) → π.ZV z)
  {z : State T × Named T} {S : Set (Serving D g)}

def tab (y : Pos T) : Val T := o (.inl y)
def drawn (w : Serving D g) (m : (π.at' w).Mark) : m.Val := o (.inr ⟨w, .inr m⟩)
/-- The entry that `laid` gives. -/
def seen (z : State T × Named T) (S : Set (Serving D g)) (y : Pos T) : Val T :=
  if h : ∃ c : π.Spot, c.1 ∈ S ∧ π.Drawn c.1 c.2 ∧ y = π.cell z c.1 c.2 then π.mend h.choose.1 h.choose.2 (drawn o _ _) (tab o y) else tab o y
theorem fixed_laid (y) : fixed o (π.laid z S y) = .pure (seen o z S y) := by
  unfold laid seen; split_ifs <;> rfl
theorem fixed_tab {Y : Type} {A : Y → Type} (f : (y : Y) → A y) {rd : Pos T → Prog Y A (Val T)} {t} (h : ∀ y, fixed f (rd y) = .pure (t y)) {p : Tab T α} {a}
    (e : tabVal t p = some a) : fixed f (p.via rd) = .pure a := by
  induction p with
  | ret b => cases e; rfl
  | draw => cases e
  | ask y q ih => exact (fixed_bind ..).trans (by rw [h, PMF.pure_bind]; exact ih _ e)
theorem fixed_act {Y : Type} {A : Y → Type} (f : (y : Y) → A y) {rd : Pos T → Prog Y A (Val T)} {t} (h : ∀ y, fixed f (rd y) = .pure (t y)) (x) (s : Moves T) :
    fixed f ((keyed (ideal D C) x s).via rd) = .pure (outcome x s (val t (idealStep D C (x.handed s.2) x s.1))) :=
  fixed_tab f h (by rw [keyed_ideal, tabVal_map, (plain_idealStep ..).tabVal_run]; rfl)
theorem seen_other {y} (h : ∀ c : π.Spot, c.1 ∈ S → π.Drawn c.1 c.2 → y ≠ π.cell z c.1 c.2) : seen o z S y = tab o y :=
  dif_neg fun ⟨c, a, b, e⟩ => h c a b e
theorem seen_inner (hH : Injective D.H) (ok : π.Ok C k most ε) {y : Pos T} {x : Word T} (e : y.2 = D.H x) (h : ∀ c : π.Spot, π.Drawn c.1 c.2 → number x ≠ some (π.label c.1 c.2)) :
    seen o z S y = tab o y := seen_other o fun c _ d a => h c d (by rw [← ok.number d, ← hH ((congrArg Prod.snd a).symm.trans e)])
theorem seen_drawn (hH : Injective D.H) (ok : π.Ok C k most ε) {w m} (a : w ∈ S) (d : π.Drawn w m) :
    seen o z S (π.cell z w m) = π.mend w m (drawn o w m) (tab o (π.cell z w m)) := by
  have h : ∃ c : π.Spot, c.1 ∈ S ∧ π.Drawn c.1 c.2 ∧ π.cell z w m = π.cell z c.1 c.2 := ⟨⟨w, m⟩, a, d, rfl⟩
  have e : h.choose = ⟨w, m⟩ := ok.cell_inj hH h.choose_spec.2.1 d (congrArg Prod.snd h.choose_spec.2.2).symm
  rw [seen, dif_pos h]
  generalize h.choose = c at e
  subst e; rfl
/-- The label names a key that the party reads from the set-up. -/
def Inside (w : Serving D g) (j : (π.at' w).p.Party) : (π.at' w).G.KeyName → Prop
  | .inl U => j ∉ U.1
  | .inr (.inl a) => ∃ l, a = s(j, l) ∧ l ≠ j ∧ l.val + 1 ∈ w.1.L
  | _ => False
/-- The values that a label has in the table. -/
def listed (z : State T × Named T) (w : Serving D g) (m : (π.at' w).Mark) : m.Val := (π.split w m (tab o (π.cell z w m)).2).1
def fetched (z : State T × Named T) (w : Serving D g) (j : (π.at' w).p.Party) (m : (π.at' w).Mark) : m.Val :=
  if π.Drawn w m ∨ ¬ Inside w j m.key then drawn o w m else listed o z w m
variable (C) (H : Bytes → Out)
def lowAt (z : State T × Named T) (S : Set (Serving D g)) := fun c s => fixed o (π.low C H (π.laid z S) c s)
variable {C}
theorem law_own (w) (y : (π.at' w).Own) (s) : lawWith (lowAt C o H z S) (π.own w y) s = .pure (o (.inr ⟨w, y⟩), s) := lawWith_call ..
theorem law_fetch (hH : Injective D.H) (ok : π.Ok C k most ε) (r : Reach D C z.1) {w : Serving D g} {j x} (a : w ∈ S)
    (adm : z.1.Admits D (π.place w j) (w.1.su D) x (j.val + 1)) (sd : (z.2.seeds (w.1.su D)).isSome) (m) (hm : ∀ U, m.key = .inl U → j ∉ U.1) (κ) :
    lawWith (lowAt C o H z S) (π.fetch w j m) (z, κ) = .pure (fetched o z w j m, z, κ) := by
  obtain ⟨xK, xk, xL, hj, -, acc⟩ := admits_of hH r w adm
  obtain ⟨K, sits⟩ := adm.sits
  obtain ⟨σ, sd⟩ := Option.isSome_iff_exists.1 sd
  have ad (t) : val t (z.1.admitted D (π.place w j) (w.1.su D)) = some (x, j.val + 1, D.forest x.K x.kind x.L) := by
    simp [State.admitted, State.seat, sits.named, sits.gone, sits.seat, adm.setup, adm.admitted]
  have fin {y : Act T} (i : Inside w j m.key) (hy : y.handed κ = κ)
      (e : val (seen o z S) (idealStep D C κ y z) = some ([seen o z S (π.cell z w m)], z)) :
      lawWith (lowAt C o H z S) ((fun r : Reply T => (π.split w m (r.elim 0 fun r => (r.1.headD 0).2)).1) <$> π.pass (.inr y)) (z, κ) =
        .pure (fetched o z w j m, z, κ) := by
    rw [lawWith_map, pass, lawWith_call, lowAt, low, fixed_act o (fixed_laid o), hy, e, PMF.pure_map]
    simp only [outcome, Option.elim, List.headD, hy, fetched, i, not_true, or_false]
    split_ifs with d
    · rw [seen_drawn o hH ok a d, mend, Equiv.apply_symm_apply]
    · rw [seen_inner o hH ok (x := π.word w m) rfl fun c b e => d ?_]; · rfl
      have key (B) : m.key ≠ .inr (.inr B) := fun e => by rw [e] at i; exact i
      cases ok.labels (a₁ := ⟨w, m⟩) (Option.some.inj ((number_word key).symm.trans e)); exact b
  unfold fetch
  dsimp only
  split
  · rename_i U e
    refine fin (by rw [e]; exact hm U e) rfl ?_
    have : (π.at' w).lines U ∈ (D.forest x.K x.kind x.L).family ∧ j.val + 1 ∉ (π.at' w).lines U := by
      rw [xK, xk, xL, mem_lines]; exact ⟨(ok.family w _).2 ⟨U, rfl⟩, hm U e⟩
    have up : update z.2.seeds (w.1.su D) (some σ) = z.2.seeds := by rw [← sd, update_eq_self]
    have sv (t) : val t (z.1.seed D (π.place w j) (w.1.su D) ((π.at' w).lines U)) = some (x, D.forest x.K x.kind x.L) := by simp [State.seed, ad, this]
    simp only [idealStep, val_bind, sv, Option.bind_some, val_guard, if_true, val_pure, Readable, val_ite, sd,
      Option.getD_some, val_readOwn, val_read, xK, xL, cell, word, e, Option.map_some, up]
    split_ifs <;> rfl
  · rename_i b e
    split_ifs with c
    · have sp := c.choose_spec
      refine fin (by rw [e]; exact c) rfl ?_
      generalize c.choose = l at sp
      obtain ⟨rfl, ne, hl⟩ := sp
      have C' (i) := (ok.teams w).2.2.2.2.2.2.2.1 i
      have hj' : j ∉ (π.at' w).C := fun d => (mem_sdiff.1 hj).2 (mem_inter.1 ((C' j).1 d)).1
      have m₁ : l.val + 1 ∈ x.L.erase (j.val + 1) := mem_erase.2 ⟨fun d => ne (Fin.ext (Nat.succ_injective d)), xL ▸ hl⟩
      have m₂ : (s(j, l).inf.val + 1 = min (j.val + 1) (l.val + 1)) ∧ s(j, l).sup.val + 1 = max (j.val + 1) (l.val + 1) := by
        simp only [Sym2.inf_mk, Sym2.sup_mk, Fin.coe_min, Fin.coe_max]; omega
      simp only [idealStep, val_bind, ad, Option.bind_some, val_guard, m₁, if_true, val_pure, val_ite, val_readOwn, val_read, xK, cell, word, e, m₂]
      by_cases d : l ∈ (π.at' w).C
      · have h : ∃ y : (π.at' w).p.Party × (π.at' w).p.Party, s(j, l) = s(y.1, y.2) ∧ y.1 ∉ (π.at' w).C ∧ y.2 ∈ (π.at' w).C := ⟨(j, l), rfl, hj', d⟩
        obtain ⟨p₁, p₂, p₃⟩ := h.choose_spec
        rw [if_pos (mem_inter.1 ((C' l).1 d)).1, dif_pos h]
        rcases Sym2.eq_iff.1 p₁ with ⟨q₁, q₂⟩ | ⟨q₁, q₂⟩
        · rw [← q₁, ← q₂, acc]; rfl
        · exact (p₂ (q₂ ▸ d)).elim
      · rw [if_neg fun b => d ((C' l).2 (mem_inter.2 ⟨b, hl⟩)), dif_neg]
        rintro ⟨y, p₁, -, p₃⟩
        rcases Sym2.eq_iff.1 p₁ with ⟨-, q⟩ | ⟨q, -⟩
        exacts [d (q ▸ p₃), hj' (q ▸ p₃)]
    · rw [law_own, fetched, if_pos (.inr (by rw [e]; exact c))]; rfl
  · rename_i e e'
    have hn : ¬ Inside w j m.key := by
      rcases c : m.key with U | b | B
      exacts [(e U c).elim, (e' b c).elim, id]
    rw [law_own, fetched, if_pos (.inr hn)]; rfl

end KeyMoves.OnEngine.Plan
