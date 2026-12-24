import SeedEngine.Specified.Witness.RichRules
import SeedEngine.Specified.Witness.PassesBatch

/-! # A second instance at the sizes of the specification: the honest plan and what its results hold -/
noncomputable section
namespace SeedEngine.Specified.Witness.Rich
open Finset Function Classical Setting SeedEngine.Witness SeedEngine.Proof.Plain

variable (Z : Terms) (cs : ℕ → (G Z).Coins × (G Z).Tail → (G Z).Coins) (ex : Bool → (G Z).Expansion × (G Z).Tail → (G Z).Expansion)
  (x : Fin Z.N → Priv Z) (v : Res true)

/-- The points `y` share the value `a` in slot `s` with degree `f`. -/
abbrev Shared (k : Row) (s : Fin Z.κ) (y : Fin Z.N → (kind Z k).P) (a : (kind Z k).P) : Prop :=
  (kind Z k).pts.Shares ((kind Z k).slot s) Set.univ Z.f y a

/-- The product of the two inputs in a slot. -/
def times (s : Fin Z.κ) : Res true := (x (owner Z false)).1 s * (x (owner Z true)).1 s

/-- The result holds the point `y` and an address of the output. -/
def Has (o : (G Z).Result) (k : Row) (i : Fin Z.κ ⊕ Bool) (y : (kind Z k).P) : Prop := ∃ w ∈ o.held k i, w.point = y ∧ w.address.isSome

/-- What the honest holders keep, for the private values `x` and the lasting value `v`. Each holds a point and an address of each output. In each slot
the points share the product of the two inputs. The sum of the entries is the sum in the tie modulo `q`. An honest holder 1 knows the key `k`, and its private
reply plus the shared mask `μ` is `k` times the sum of the first product and `v`. -/
def Yields (out : Fin Z.N → Option (G Z).Result) : Prop :=
  ∃ (y : Fin Z.κ → Fin Z.N → Res true) (w : Bool → Fin Z.N → Over true) (k μ : Over true),
    (∀ s, Shared Z .res s (y s) (times Z x s)) ∧ Shared Z .whole 0 (w false) μ ∧ Shared Z .whole 0 (w true) k ∧
    ∀ j ∉ Z.corrupt, ∃ o ∈ out j, (∀ s, Has Z o .res (.inl s) (y s j)) ∧ (∀ b, Has Z o .whole (.inr b) (w b j)) ∧ o.shown .entered = o.shown .sum ∧
      (j = owner Z true → (∃ u ∈ o.held .whole (.inr true), u.value = some k) ∧
        o.shown .tag + μ = k * (lift Z true).map (times Z x 0 + v))

theorem joined_one {E : Setting} {P : E.Program} {p b} (e : P.bundle p = some b)
    (k : ∀ p', P.bundle p' = some b → P.maskSlot p' = P.maskSlot p → p' = p) (w) : P.joined b w (P.maskSlot p) = (P.pack p b).map (w p) :=
  sum_eq_single_of_mem p (mem_filter.2 ⟨mem_univ _, e, rfl⟩) fun p' c ne => absurd (k p' (mem_filter.1 c).2.1 (mem_filter.1 c).2.2) ne

theorem showing_loose {E : Setting} {P : E.Program} {p S φ j} (h : P.role p = .loose S φ (some j)) (e got) :
    P.showing j e got p = (got p).getD 0 := by simp only [Program.showing, h, if_true]

theorem truth_kept {E : Setting} {P : E.Program} {p S φ} (k : P.role p = .kept S φ) (h x e) :
    P.truth h x e p = (E.kind _).pr (P.form φ 1 none h (P.before (P.round p) e) - P.masked p none h) := by simp only [Program.truth, k]

theorem truth_loose {E : Setting} {P : E.Program} {p S φ j} (k : P.role p = .loose S φ j) (h x e) :
    P.truth h x e p = (E.kind _).pr (P.form φ 1 none h (P.before (P.round p) e) - P.masked p none h) := by simp only [Program.truth, k]

theorem known_still {E : Setting} (P : E.Program) (h e e') {k : Kind E.H E.σ} (s j) (g : E.Stream → k.W) :
    P.wire (.known s j g) none h e = P.wire (.known s j g) none h e' := (wire_known_none ..).trans (wire_known_none ..).symm

variable (y : Fin Z.N → Res true) (known : (G Z).Table) (j₀ : Fin Z.N)

theorem plan_fits (h : Sound Z x v y) : (planOf Z cs ex x v y known j₀).Fits (rules Z cs ex) where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed := fun _ _ k => k ▸ h.1
  needs := by rintro (_ | _ | _) _ ⟨⟩; rfl
  shared := by
    rintro (_ | _ | _) _ v' y' e
    · cases e
    · obtain ⟨a, b⟩ : v = v' ∧ y = y' := Prod.mk.inj (Option.some.inj e)
      exact ⟨trivial, a ▸ b ▸ h.2⟩
    · cases e
  read r m _ _ _ := (dif_pos (Fintype.equivFin _ m).2).trans (congrArg some ((Fintype.equivFin _).symm_apply_apply m))
  back p b e τ := by
    have one (p') (a : (packed Z cs ex).bundle p' = some b) : lanes Z p' = some b := ((bundle_iff Z).1 a).2
    have k := joined_one (P := packed Z cs ex) e (fun p' a c => by
      have := (one _ a).trans (one _ e).symm
      have := one _ e
      cases p <;> cases this <;> cases p' <;> cases this <;> cases c <;> rfl) fun p' => ((G Z).kind _).up (τ p')
    have := one _ e
    cases p <;> cases this <;> exact k

variable {Z cs ex x v y known j₀} {t : (G Z).Sets → (G Z).Stream} {a : (G Z).Replies} {r : ℕ}

theorem follows_sum (h : (planOf Z cs ex x v y known j₀).Follows t a r) (hr : 1 ≤ r) :
    a .sum = ∑ j, (worth (bitsOf Z j (Program.held j t)) : Res true) ∧ a .entered = ∑ j, (worth (bitsOf Z j (Program.held j t)) : Res true) := by
  obtain ⟨d, -, hd⟩ := h
  have one (z : Res true) : z + (res Z true).pr 0 = z := (congrArg _ (map_zero (res Z true).pr)).trans (add_zero _)
  constructor
  · obtain ⟨h₁, h₂⟩ := hd .sum hr
    exact h₂.trans ((sum_congr rfl fun j _ => if_pos (mem_univ j)).trans (h₁.trans (one _)))
  · obtain ⟨h₁, h₂⟩ := hd .entered hr
    exact h₂.trans ((sum_congr rfl fun j _ => if_pos (mem_univ j)).trans (h₁.trans (one _)))

/-- No replies of honest code are refused. -/
theorem never (t a) : ¬ (planOf Z cs ex x v y known j₀).Refused t a := by
  rintro (⟨r, -, -, -, no⟩ | ⟨h, -, no⟩)
  · exact no trivial
  refine no (funext ?_)
  rintro ⟨_ | _, ⟨⟩⟩
  · obtain ⟨d, -, hd⟩ := h
    exact short_zero Z cs ex (bundle Z) (pack Z) _ _ x (e' := (packed Z cs ex).inView a) fun i => hd (.digit i) (by decide : 1 ≤ 5)
  · refine (gap_large Z cs ex (bundle Z) (pack Z) _ _).trans (sub_eq_zero.2 (Eq.trans ?_ (follows_sum h (by decide : 1 ≤ 5)).1.symm))
    exact sum_congr rfl fun j _ => congrArg (fun b => (worth b : Res true)) (funext fun i => (pieces_held Z (·.1.1 j i) j t).symm)

section Values
variable (h : (planOf Z cs ex x v y known j₀).Follows t a 6)
include h

theorem kept_value (s) {e : (G Z).Replies} (k : e (.kept s) = a (.kept s)) :
    (packed Z cs ex).wire (product Z s) none ((planOf Z cs ex x v y known j₀).hand t) e = times Z x s := by
  obtain ⟨d, -, hd⟩ := h
  have input (b) := given_value Z cs ex (bundle Z) (pack Z) _ ((packed Z cs ex).before 2 ((packed Z cs ex).inView a)) x b s
    (hd (.input b s) (by decide : 1 ≤ 6))
  refine (value_kept (packed Z cs ex) _ e (p := .kept s) rfl).trans ?_
  rw [k, (hd (.kept s) (by decide : 2 ≤ 6)).trans (truth_kept (P := packed Z cs ex) (p := .kept s) rfl _ _ _)]
  exact (add_sub_cancel _ _).trans ((form_mul ..).trans (congrArg₂ (· * ·) (input false) (input true)))

theorem tag_value (e : (G Z).Replies) : a .tag + (packed Z cs ex).masked .tag none ((planOf Z cs ex x v y known j₀).hand t) =
    (packed Z cs ex).wire (key Z) none ((planOf Z cs ex x v y known j₀).hand t) e * (lift Z true).map (times Z x 0 + v) := by
  have k := kept_value h 0 (e := (packed Z cs ex).before 6 ((packed Z cs ex).inView a)) rfl
  obtain ⟨d, -, hd⟩ := h
  rw [(hd .tag le_rfl).trans (truth_loose (P := packed Z cs ex) (p := .tag) rfl _ _ _)]
  refine (sub_add_cancel _ _).trans ((form_mul ..).trans (congrArg₂ (· * ·) (known_still _ _ _ _ _ _ _) ?_))
  exact (wire_map ..).trans (congrArg (lift Z true).map ((wire_add_none ..).trans (congrArg₂ (· + ·) k (wire_last ..))))
end Values

/-- **At a pass the results hold the values of the program.** -/
theorem done_yields {o : Outcome (G Z)} (h : Done (planOf Z cs ex x v y known j₀) o) : Yields Z x v o.2.2 := by
  obtain ⟨rid, a, out⟩ := o
  obtain ⟨t, fol, run, g, w, sh, got⟩ := h
  have sums := follows_sum fol (by decide : 1 ≤ 6)
  rw [← run] at sh got
  have a₁ (s) : Shared Z .res s (w .res (.inl s)) (times Z x s) := (sh .res (.inl s) _ rfl).congr (fun _ _ => rfl) (kept_value fol s rfl)
  have a₂ := (sh .whole (.inr false) _ rfl).congr (fun _ _ => rfl) (value_loose (packed Z cs ex) _ _ (p := .tag) rfl)
  have a₃ := sh .whole (.inr true) _ rfl
  have a₄ := tag_value fol ((packed Z cs ex).inView a)
  refine ⟨fun s => w .res (.inl s), fun b => w .whole (.inr b), _, _, a₁, a₂, a₃, fun j hj => ⟨_, got j ⟨mem_univ _, hj⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact fun _ => ⟨_, rfl, rfl, rfl⟩
  · rintro (_ | _) <;> exact ⟨_, rfl, rfl, rfl⟩
  · exact sums.2.trans sums.1.symm
  · intro e
    refine ⟨⟨_, rfl, ?_⟩, ?_⟩
    · dsimp only
      exact if_pos (mem_singleton.2 e)
    · have k : (packed Z cs ex).showing j ((packed Z cs ex).inView a) (fun p => some (a p)) .tag = a .tag :=
        showing_loose (P := packed Z cs ex) (p := .tag) (j := j) (by rw [e]; rfl) _ _
      exact (congrArg₂ (· + ·) k rfl).trans a₄

/-- **The results fix the products.** So two plans whose inputs have different products in a slot have no list of results in common. -/
theorem yields_apart {x' v'} {out} (h : Yields Z x v out) (h' : Yields Z x' v' out) (s) : times Z x s = times Z x' s := by
  obtain ⟨y, _, _, _, a, -, -, b⟩ := h
  obtain ⟨y', _, _, _, a', -, -, b'⟩ := h'
  refine (a s).unique (P := univ \ Z.corrupt) (a' s) (Set.subset_univ _) (Set.subset_univ _) ?_ fun j hj => ?_
  · have := Z.many
    have c := (card_le_card Z.within).trans_eq Z.plus.2
    rw [card_univ_diff, Fintype.card_fin]
    omega
  · obtain ⟨o, ho, k, -⟩ := b j (mem_sdiff.1 hj).2
    obtain ⟨o', ho', k', -⟩ := b' j (mem_sdiff.1 hj).2
    obtain rfl := Option.mem_unique ho ho'
    obtain ⟨w, hw, e, -⟩ := k s
    obtain ⟨w', hw', e', -⟩ := k' s
    obtain rfl := Option.mem_unique hw hw'
    exact e.symm.trans e'

variable (Z) in
/-- Sound plans exist for all inputs of residues and each lasting value. -/
theorem sound (c : Fin Z.N → Fin Z.κ → Res true) (v : Res true) : Sound Z (fun j => (c j, fun b => b.toNat)) v fun _ => v :=
  ⟨zero_mul _, .const ..⟩

end SeedEngine.Specified.Witness.Rich
