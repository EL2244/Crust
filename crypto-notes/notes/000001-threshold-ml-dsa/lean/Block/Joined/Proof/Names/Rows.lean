import Block.Joined.Proof.Names.Eval
/-! # MAC rows, the masks of the key and share conversion -/
open Moulin Moulin.Proof
noncomputable section
namespace Block.Joined.Names
open Classical Finset Function MoulinUnaided.Box Block.Joined.Layout Shared.Games
open MoulinUnaided.Layout.Trail (nil takes shows)
open MoulinUnaided.Proof.Names (app_nil app_assoc)
variable {Ω ι κ : Type} {Z : States Ω} {V : View} {pre : Set Ω} {ω : Ω}

theorem key_uses {k : Kind} {r : RowId} (hu : r.Uses k) (i : Fin r.size) (l) : (Mask.key r (k.place i) l).Uses k :=
  ⟨hu, (Nat.mul_div_le _ _).trans_lt i.2⟩
theorem first_uses {k : Kind} {r : RowId} (hu : r.Uses k) (l) : (Mask.key r r.first l).Uses k := ⟨hu, r.first.2⟩
theorem rowProd_eq (hω : ω ∈ Aux Z V) {r : RowId} (hu : r.Uses V.k) (l i) :
    Z.φ V.k ω (V.rowProd r l i) = Z.φ V.k ω (alpha r l) * Z.φ V.k ω (cell (.mask r i)) := by
  have e : Z.φ V.k ω (prod (.row r l i)) = Z.φ V.k ω (cell (.key r (V.k.place i) l)) * Z.φ V.k ω (cell (.mask r i)) :=
    φ_prod Z (p := .row r l i) ⟨key_uses hu i l, hu⟩ ω
  rw [View.rowProd, map_add, map_smul, e, smul_eq_mul]
  split_ifs with h0
  · rw [show V.k.place i = r.first from Fin.ext h0, zero_mul, add_zero, alpha]
  · have e' : Z.φ V.k ω (alpha r l) = _ := tied_eq (m := .key r (V.k.place i) l) hω ⟨key_uses hu i l, by
      simp only [Mask.round, if_neg h0]; exact nofun, fun _ _ h => by rcases h with ⟨h, -⟩ | ⟨_, h⟩ <;> cases h⟩
    rw [e']; ring
theorem shows_mask {r : RowId} (hu : r.Uses V.k) {i : Fin r.size} (hf : (r.at V.k i).1 ≠ 0)
    (hv : ∀ t, r = .gate t ∧ i.val = 3200 ∨ r = .cell t → (V.taken t).isSome) : V.Shows (.tie (.mask r i)) :=
  ⟨hu, hf, fun t j h => hv t (by
    rcases h with ⟨h, h'⟩ | ⟨_, h⟩
    · cases h; exact .inl ⟨rfl, h'⟩
    · cases h; exact .inr rfl)⟩
theorem shows_other {m : Mask} (hu : m.Uses V.k) (hf : m.round V.k ≠ 0) (hm : ∀ r i, m ≠ .mask r i) : V.Shows (.tie m) :=
  ⟨hu, hf, fun _ _ h => by rcases h with ⟨h, -⟩ | ⟨_, h⟩ <;> exact absurd h (hm _ _)⟩
theorem twins_eq (hω : ω ∈ Aux Z V) {r r' : Mask} {p : Pr} (hr : V.Shows (.tie r)) (hr' : V.Shows (.tie r'))
    (hp : p.sides V.k = (.mask r, .mask r')) :
    Z.φ V.k ω (V.twins r r' p) = Z.φ V.k ω (V.tiedTo r) * Z.φ V.k ω (V.tiedTo r') := by
  have e := φ_prod Z (p := p) (k := V.k) (by rw [Pr.Uses, hp]; exact ⟨hr.1, hr'.1⟩) ω
  rw [hp] at e
  simp only [View.twins, map_add, map_smul, φ_one, smul_eq_mul, tied_eq hω hr, tied_eq hω hr', e, cell]
  ring
def kN (ρ : κ → RowId) : Set Key := .range fun x : κ × Fin 3 => .inl (.mask (.key (ρ x.1) (ρ x.1).first x.2))
def mN (m : κ → Mask) : Set Key := .range fun x => .inl (.mask (m x))
def rowOf (V : View) (r : RowId) (ix : ι → Fin r.size) (tie : ι → Fp) : MoulinUnaided.Box.Row ι Lin :=
  ⟨tie, fun i => cell (.mask r (ix i)), alpha r, fun l i => V.rowProd r l (ix i)⟩
theorem rowOf_eq {r : RowId} (hr : r ≠ .tag) (ix : ι → Fin r.size) (tie) : rowOf V r ix tie = rowFrom V.held r ix tie := by
  simp only [rowOf, rowFrom, View.held, if_neg hr]
theorem at_eq (v : KeyVec Lin) (b : Fin 982) (a : Fin 3) : v.at (3 * b + a) = v b a := by
  have h : (3 * b.val + a.val) / 3 < 982 := by omega
  rw [KeyVec.«at», nth, dif_pos h, show (⟨_, h⟩ : Fin 982) = b from Fin.ext (by simp; omega),
    show Fin.ofNat 3 (3 * b.val + a.val) = a from Fin.ext (by simp [Fin.ofNat])]
theorem base_inj (k : Kind) : Injective k.base := by
  intro p q e
  cases k <;> rcases p with (⟨_, _⟩ | _ | _) | _ <;> rcases q with (⟨_, _⟩ | _ | _) | _ <;>
    simp_all [Kind.base, Fin.ext_iff]
  omega
theorem kap_eq (hk : V.k ≠ .keygen) : (fun p : Spot => V.base (.inl p)) =
    Auth.of masks (alpha .tag) fun b a => plain (.inl (.inr (.inr (b, a)))) := funext fun p => by
  unfold View.base
  generalize V.k = k at hk
  cases k <;> first | exact absurd rfl hk | rcases p with _ | _ | _ <;> rfl
variable [Fintype ι] [Fintype κ] (hp : pre ⊆ Aux Z V) (ρ : κ → RowId) (hρ : Injective ρ) (hu : ∀ b, (ρ b).Uses V.k)
include hp hρ hu
theorem plays_rows (ix : ∀ b, ι → Fin (ρ b).size) (tie : κ → ι → Fp) {mask : κ → ι → Lin}
    (hm : ∀ b i, mask b i = cell (.mask (ρ b) (ix b i))) :
    Plays Z V pre (rows tie mask) (kN ρ) ∅ (fun b => rowOf V (ρ b) (ix b) (tie b)) (Trail.rows V ρ ix) := by
  obtain rfl : mask = fun b i => cell (.mask (ρ b) (ix b i)) := funext₂ hm
  refine .of (by rfl) <| (plays_fresh (fun x : κ × Fin 3 => .inl (.mask (.key (ρ x.1) (ρ x.1).first x.2))) fun x y e => ?_).last
    ((plays_mul (fun p : κ × Fin 3 × ι => V.rowProd (ρ p.1) p.2.1 (ix p.1 p.2.2)) fun ω hω p =>
      rowProd_eq (hp hω.1) (hu _) _ _).then (plays_pure _))
  simp only [Sum.inl.injEq, Name.mask.injEq, Mask.key.injEq] at e
  exact Prod.ext (hρ e.1) e.2.2
theorem plays_tied (ix : ∀ b, ι → Fin (ρ b).size) {v : κ → ι → Lin} (hs : ∀ b i, V.Shows (.tie (.mask (ρ b) (ix b i))))
    (hv : ∀ ω ∈ pre, ∀ b i, Z.φ V.k ω (v b i) = Z.φ V.k ω (V.masked (ρ b) (ix b i))) :
    Plays Z V pre (tied v) (kN ρ) ∅ (fun b => rowOf V (ρ b) (ix b) (tiesOf V.sh (ρ b) (ix b))) (Trail.tied V ρ ix) :=
  .of (by simp only [Trail.tied, all_cons, all_nil, app_nil, app_assoc]) <|
  (plays_ties (fun b i => .mask (ρ b) (ix b i)) hp hs hv).then (plays_rows hp ρ hρ hu ix _ fun _ _ => rfl)
theorem plays_tiedBeside (ix : ∀ b, ι ⊕ Fin 3 → Fin (ρ b).size) {v : κ → ι → Lin} {a : κ → Fin 3 → Lin}
    (hs : ∀ b i, V.Shows (.tie (.mask (ρ b) (ix b (.inl i)))))
    (hv : ∀ ω ∈ pre, ∀ b i, Z.φ V.k ω (v b i) = Z.φ V.k ω (V.masked (ρ b) (ix b (.inl i))))
    (ha : ∀ b l, a b l = cell (.mask (ρ b) (ix b (.inr l)))) :
    Plays Z V pre (tiedBeside v a) (kN ρ) ∅ (fun b => rowOf V (ρ b) (ix b) (Sum.elim (tiesOf V.sh (ρ b) (ix b ∘ .inl)) 0))
      (Trail.tiedBeside V ρ ix) := .of (by simp only [Trail.tiedBeside, all_cons, all_nil, app_nil, app_assoc]) <|
  (plays_ties (fun b i => .mask (ρ b) (ix b (.inl i))) hp hs hv).then (plays_rows hp ρ hρ hu ix _ fun b i => by
    cases i; exacts [rfl, ha _ _])
theorem plays_untied (ix : ∀ b, ι → Fin (ρ b).size) (hi : ∀ b, Injective (ix b)) :
    Plays Z V pre (untied κ ι) (mN (fun x : κ × ι => .mask (ρ x.1) (ix x.1 x.2)) ∪ kN ρ) ∅ (fun b => rowOf V (ρ b) (ix b) 0)
      (Trail.untied V ρ ix) := by
  simp only [Trail.untied, all_cons, all_nil, app_nil]
  refine ((plays_fresh (fun x : κ × ι => .inl (.mask (.mask (ρ x.1) (ix x.1 x.2)))) ?_).bind
    (plays_rows (fun _ h => hp h.1) ρ hρ hu ix _ fun _ _ => rfl) ?_).mono le_rfl (Set.empty_union _)
  · rintro ⟨b, i⟩ ⟨b', i'⟩ e
    simp only [Sum.inl.injEq, Name.mask.injEq, Mask.mask.injEq] at e
    obtain rfl := hρ e.1
    rw [hi b (eq_of_heq e.2)]
  · exact Set.disjoint_left.2 fun _ ⟨_, e⟩ ⟨_, e'⟩ => nomatch e.trans e'.symm
omit hρ hu
omit [Fintype ι] [Fintype κ]
theorem plays_tags : Plays Z V pre (tags (alpha .tag) V.v) ∅ ∅ V.tags (Trail.tags V) := by
  refine .of (app_nil _) <| (plays_mul (fun x : Fin 3 × Fin 982 × Fin 3 => let i : Fin 2946 := ⟨3 * x.2.1 + x.2.2, by omega⟩
    V.tie (.mask .tag i) • alpha .tag x.1 + V.rowProd .tag x.1 i) fun ω hω x => ?_).then (plays_pure _)
  have e := tied_eq (hp hω) (shows_mask (r := .tag) (i := (⟨3 * x.2.1 + x.2.2, by omega⟩ : Fin 2946)) trivial
    (by simp only [RowId.at]; split_ifs <;> exact nofun) fun _ h => by rcases h with ⟨h, -⟩ | h <;> cases h)
  rw [View.tiedTo, View.masked, at_eq] at e
  rw [map_add, map_smul, rowProd_eq (r := .tag) (hp hω) trivial, e, smul_eq_mul]
  ring
omit hp in
theorem plays_pairing (a b : Fp) {x y : Both Lin} (p : ℕ → Lin)
    (h1 : ∀ ω ∈ pre, ∀ c : Fin (5 * 256), Z.φ V.k ω (p c) = Z.φ V.k ω (ntts x.1 c) * Z.φ V.k ω (turned (ntts y.1) c))
    (h2 : ∀ ω ∈ pre, ∀ c : Fin (6 * 256), Z.φ V.k ω (p (1280 + c)) = Z.φ V.k ω (ntts x.2 c) * Z.φ V.k ω (turned (ntts y.2) c)) :
    Plays Z V pre (pairing a b x y) ∅ ∅ (Layout.paired a b p) (Trail.pairing p) :=
  .of (by rfl) <| (plays_mul (fun c : Fin (5 * 256) => p c) h1).then ((plays_mul (fun c : Fin (6 * 256) => p (1280 + c)) h2).then (plays_pure _))
def entryN (k : Kind) : Set Key := (.range fun p : Spot => .inl (k.base (.inl p))) ∪ kN .key
theorem plays_entering (hk : V.k ≠ .keygen) : Plays Z V pre loading (entryN V.k) ∅ (entryFrom V.sh V.held) (Trail.entering V) := by
  simp only [Trail.entering, all_cons, all_nil]
  have hv : V.v = masks := if_neg hk
  have e := kap_eq hk
  refine (((plays_fresh (fun p : Spot => .inl (V.k.base (.inl p))) fun _ _ h =>
    Sum.inl_injective (base_inj _ (Sum.inl_injective h))).eq e).bind (R' := kN .key) (T' := ∅) ?_ ?_).mono le_rfl (by simp)
  · have hp' : pre ∩ Tr Z V ∅ ⊆ Aux Z V := fun _ h => hp h.1
    refine (hv ▸ plays_tags hp').then ((plays_tiedBeside hp' .key (fun _ _ h => RowId.key.inj h) (fun _ => hk)
      (fun _ => keyIx) (fun b i => ?_) (fun ω _ b i => ?_) fun _ _ => rfl).done ?_)
    · refine shows_mask (r := .key b) hk ?_ fun _ h => by rcases h with ⟨h, -⟩ | h <;> cases h
      rcases i with a | a <;> fin_cases a <;> exact nofun
    · rcases i with a | a <;> fin_cases a <;> rfl
    · simp only [entryFrom, rowFrom, rowOf, View.held, reduceCtorEq, if_false]; rfl
  · refine Set.disjoint_left.2 fun _ ⟨p, e⟩ ⟨_, e'⟩ => ?_
    have := e.trans e'.symm
    generalize V.k = k at this
    cases k <;> rcases p with _ | _ | _ <;> simp [Kind.base] at this
def moveN : Set Key := mN (fun x : Fin 7 × Fin 3 => .mask (.tie x.1) (tieIx (.inr x.2))) ∪ (kN .tie ∪
  (mN (fun x : Fin 4 × Fin 3 => .mask (.omega x.1) x.2) ∪ kN .omega))
theorem plays_moving (hk : V.k.Deals) :
    Plays Z V pre (conversion (if V.k = .keygen then V.s.1 else masks.s.1)) moveN ∅ (moveFrom V.sh V.held) (Trail.moving V) := by
  simp only [Trail.moving, all_cons, all_nil]
  have hp' {T} : pre ∩ T ⊆ Aux Z V := fun _ h => hp h.1
  refine ((plays_fresh (fun x : Fin 7 × Fin 3 => .inl (.mask (.mask (.tie x.1) (tieIx (.inr x.2))))) ?_).bind
    ((plays_tiedBeside hp' .tie (fun _ _ h => RowId.tie.inj h) (fun _ => hk) (fun _ => tieIx) (fun b i => ?_)
      (fun ω _ b i => ?_) fun _ _ => rfl).bind ((plays_untied (ι := Fin 3) (Set.inter_subset_left.trans hp') .omega (fun _ _ h => RowId.omega.inj h)
      (fun _ => hk) (fun _ i => i) fun _ => injective_id).done ?_) ?_) ?_).mono le_rfl (by simp)
  · rintro ⟨g, a⟩ ⟨g', a'⟩ e
    simp only [Sum.inl.injEq, Name.mask.injEq, Mask.mask.injEq, RowId.tie.injEq] at e
    obtain ⟨rfl, e⟩ := e
    have := congrArg Fin.val (eq_of_heq e)
    simp only [tieIx] at this
    rw [show a = a' from Fin.ext (by omega)]
  · refine shows_mask (r := .tie b) hk ?_ fun _ h => by rcases h with ⟨h, -⟩ | h <;> cases h
    exact (congrArg Prod.fst (if_pos i.2)).trans_ne (by dsimp only; split_ifs <;> exact nofun)
  · rw [View.masked, tieIx, nth, dif_pos i.2]
  · simp only [moveFrom, rowFrom, rowOf, View.held, reduceCtorEq, if_false]; rfl
  · simp [kN, mN, Set.disjoint_range_iff]
  · simp [kN, mN, Set.disjoint_range_iff]
end Block.Joined.Names
