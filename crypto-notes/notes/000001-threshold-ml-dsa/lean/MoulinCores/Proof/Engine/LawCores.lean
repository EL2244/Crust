import MoulinCores.Proof.Engine.Spec
import MoulinCores.Proof.Lift.Block
import MoulinCores.Proof.Circuits.Bits

/-! # New blocks and dithers: a uniform hidden stream gives the draws of the vault beside a uniform stream of the copy -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Circuits Frame Over
namespace CoreLaw
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f}

theorem each_unif {β γ : Type} [Fintype β] [Nonempty β] {n : ℕ} {μ : Fin n → PMF γ} (g : Fin n → β → γ) (h : ∀ i, μ i = (unif β).map (g i)) :
    each n μ = (unif (Fin n → β)).map fun w i => g i (w i) := by
  rw [show μ = fun i => (unif β).map (g i) from funext h, unif_pi]
  exact Ladder.each_map n (fun _ => unif _) g
theorem pure_unif {β γ : Type} [Fintype β] [Nonempty β] (c : γ) : (pure c : PMF γ) = (unif β).map fun _ => c := (PMF.map_const _ _).symm
/-- Four bits are a value modulo 16. -/
def nibble : (Fin 4 → Bit) ≃ ZMod 16 := Equiv.ofBijective (fun b => (number b : ℕ)) <| (Fintype.bijective_iff_injective_and_card _).2
  ⟨fun b b' e => funext fun i => by
    have := congrArg ZMod.val e
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (b := 16) (number_lt b), Nat.mod_eq_of_lt (b := 16) (number_lt b')] at this
    rw [← bitAt_number b, this, bitAt_number], by simp⟩

/-- The values of the dealers for each slot, and the bits of a dither. -/
abbrev Extra (F : Frame p) := (p.Slot → Fin F.e.groups → Fin F.e.dealers → Fq) × (Place → Fin 4 → Bit)
def coreOf (v : F.e.Dealt) (z : Fin F.e.groups → Fin F.e.dealers → Fq) : Core p := ⟨F.named v, F.e.residues (v.enter z), F.coins (v.enter z)⟩
theorem coreDraw_eq (ok : F.Ok) (v : F.e.Dealt) : coreDraw (F.named v) = (unif _).map (coreOf v) := by
  have e : coreDraw (F.named v) = (F.e.block v).map fun r => (⟨F.named v, r.1, F.coins r.2⟩ : Core p) := by
    rw [newBlock _ _ _ v ok.engine.1]
    simp only [coreDraw, ok.coins, bind, pure, PMF.map_bind, PMF.pure_map, PMF.monad_map_eq_map, PMF.bind_map, comp_def]
  rw [e, Engine.block, PMF.monad_map_eq_map, PMF.map_comp]; rfl

variable (o : F.Order) (k : F.Streams)
/-- What the vault holds for one attempt. -/
def holding (i : F.Index) (w : Extra F) : (p.Slot → Core p) × Dither := if i.val < o.size then
  (fun b => if o.New i b then coreOf (o.dealt (C' := C') k i none) (w.1 b) else ⟨default, 0, default⟩, fun l => nibble (w.2 l))
  else (fun _ => ⟨default, 0, default⟩, 0)
theorem one_eq (ok : F.Ok) (i : F.Index) : (if i.val < o.size then (do
      let c ← each p.slots fun b => if o.New i b then coreDraw (F.named (o.dealt (C' := C') k i none)) else pure ⟨default, 0, default⟩
      pure (c, ← unif Dither)) else pure (fun _ => ⟨default, 0, default⟩, 0) : PMF _) = (unif (Extra F)).map (holding (C' := C') o k i) := by
  unfold holding
  split_ifs with h
  · rw [each_unif (fun b z => if o.New i b then coreOf (o.dealt (C' := C') k i none) z else ⟨default, 0, default⟩) fun b => by
      split_ifs; exacts [coreDraw_eq ok _, pure_unif _], ← unif_map_equiv (Equiv.piCongrRight fun _ : Place => nibble), unif_prod]
    simp only [bind, pure, PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def]
    rfl
  · exact pure_unif _

/-- The known pieces of a value that `j` knows. -/
def rest {β : Type} [AddCommMonoid β] (j : p.Party) (g : F.Sources × F.Values → β) : β :=
  ∑ U : Sets p.Party p.f with j ∉ U.1 ∧ U ≠ C', g (k U)
variable {C : Finset p.Party}
theorem pick_ne (a : F.Sources × F.Values) {U : Sets p.Party p.f} (h : U ≠ C') : pick (G := F.setting C C') a k U = k U := if_neg h
theorem sum_pick {β : Type} [AddCommMonoid β] (j : p.Party) (g : F.Sources × F.Values → β) (a : F.Sources × F.Values) :
    ∑ U : Sets p.Party p.f with j ∉ U.1, g (pick (G := F.setting C C') a k U) = (if j ∈ C'.1 then 0 else g a) + rest (C' := C') k j g := by
  rw [← sum_filter_add_sum_filter_not _ (· = C'), filter_filter, filter_filter, rest]
  congr 1
  · split_ifs with h
    · exact sum_eq_zero fun U hU => by simp only [mem_filter] at hU; exact absurd (hU.2.2 ▸ h) hU.2.1
    · rw [sum_eq_single C' (fun U hU e => absurd (mem_filter.1 hU).2.2 e) fun e => absurd (by simpa using h) e]
      exact congrArg g (if_pos rfl)
  · exact sum_congr rfl fun U hU => congrArg g (pick_ne k a (mem_filter.1 hU).2.2)
theorem sum_known {β : Type} [AddCommMonoid β] {j : p.Party} (h : j ∈ C'.1) (g : F.Sources × F.Values → β) (a : F.Sources × F.Values) :
    ∑ U : Sets p.Party p.f with j ∉ U.1, g (pick (G := F.setting C C') a k U) = ∑ U : Sets p.Party p.f with j ∉ U.1, g (k U) :=
  sum_congr rfl fun U hU => congrArg g (pick_ne k a fun e => (mem_filter.1 hU).2 (e ▸ h))

variable (h₀ : Place → Fin F.core.holders)
/-- The hidden pieces trade places with the values that the vault draws. -/
def trade (x : (F.Sources × F.Values) × (F.Index → Extra F)) : (F.Sources × F.Values) × (F.Index → Extra F) :=
  let K (c : F.Column) := rest (C' := C') k (o.dealer c) (·.1.xi c)
  let D (i : F.Index) : Place → Fin 4 → Bit := fun l b => rest (C' := C') k (F.holder o.crew l (h₀ l)) (·.1.dither i (h₀ l) l b)
  (({ x.1.1 with
      xi := fun c => (x.2 c.1).1 (F.home c.2.1) c.2.1 c.2.2 - K c
      dither := fun i h l => if h = h₀ l then (x.2 i).2 l - D i l else x.1.1.dither i h l }, x.1.2),
    fun i => (fun b g d => if F.home g = b then x.1.1.xi (i, g, d) + K (i, g, d) else (x.2 i).1 b g d, fun l => x.1.1.dither i (h₀ l) l + D i l))
theorem trade_trade : Involutive (trade (C' := C') o k h₀) := by
  rintro ⟨⟨a, m⟩, w⟩
  refine Prod.ext (Prod.ext ?_ rfl) (funext fun i => Prod.ext (funext fun b => funext fun g => funext fun d => ?_) ?_)
  · cases a
    simp only [trade, if_true, add_sub_cancel_right, Sources.mk.injEq, and_true, true_and]
    funext i h l
    split_ifs with e
    · rw [e]
    · rfl
  · simp only [trade]
    split_ifs with e
    · rw [e, sub_add_cancel]
    · rfl
  · simp only [trade, if_true, sub_add_cancel]

theorem exists_hidden (ok : F.Ok) (i : Place) : ∃ h₀, ∀ h, o.Hidden (C' := C') i h ↔ h = h₀ := by
  have : ({h | F.holder o.crew i h ∉ C'.1} : Finset _).Nonempty := by
    by_contra e
    have := card_le_card_of_injOn (s := univ) (t := C'.1) (F.holder o.crew i) (fun h _ => by
      by_contra n; exact e ⟨h, by simpa using n⟩) (F.holder o.crew i).injective.injOn
    have := ok.holders; have := C'.2
    simp only [card_univ, Fintype.card_fin] at *; omega
  have m := (mem_filter.1 (min'_mem _ this)).2
  refine ⟨min' _ this, fun h => ⟨fun ⟨a, b⟩ => le_antisymm (not_lt.1 fun l => m (b _ l)) (min'_le _ _ (by simpa using a)), ?_⟩⟩
  rintro rfl
  exact ⟨m, fun h l => by_contra fun n => not_le.2 l (min'_le _ _ (by simpa using n))⟩

theorem words_eq (ok : F.Ok) (a a' : F.Sources × F.Values) (i : F.Index) (z : Fin F.e.groups → Fin F.e.dealers → Fq) (g : Fin F.e.groups)
    (hz : ∀ d, z g d = a.1.xi (i, g, d) + rest (C' := C') k (o.dealer (i, g, d)) (·.1.xi (i, g, d))) :
    (o.dealt (C' := C') (pick (G := F.setting C C') a' k) i none).enter z g = firstWords C' o (pick (G := F.setting C C') a k) i g := by
  have few (g : Fin F.e.groups) : #{d | o.dealer (i, g, d) ∈ C'.1} ≤ F.e.f :=
    (card_le_card_of_injOn (F.dealer o.crew o.turn i g) (fun d hd => (mem_filter.1 hd).2)
      (F.dealer o.crew o.turn i g).injective.injOn).trans (C'.2.le.trans ok.engine.2.1)
  funext d
  simp only [firstWords, Order.dealt, Option.elim_none, ite_self, dif_pos few, Engine.Dealt.enter, mem_filter, mem_univ, true_and]
  by_cases h : o.dealer (i, g, d) ∈ C'.1
  · have e₁ (a) := sum_known (C := C) k h (·.1.xi (i, g, d)) a
    simp only [if_pos h, e₁]
  · have e₁ := sum_pick (C := C) (C' := C') k (o.dealer (i, g, d)) (·.1.xi (i, g, d)) a
    simp only [if_neg h, hz, tot] at e₁ ⊢
    rw [e₁]
end CoreLaw
open CoreLaw

theorem lawCores : LawCores := by
  intro p F C C' o s₁ k _ ok ht t
  choose h₀ hid using exists_hidden (C' := C') o ok
  have out (l) : F.holder o.crew l (h₀ l) ∉ C'.1 := ((hid l _).2 rfl).1
  simp only [fun a => each_unif _ (one_eq (C' := C') o (t a) ok)]
  let G (x : (F.Sources × F.Values) × (F.Index → Extra F)) := (x.1, fun i => holding (C' := C') o (t x.1) i (x.2 i))
  have left : unif (F.Sources × F.Values) = (unif ((F.Sources × F.Values) × (F.Index → Extra F))).map Prod.fst := by
    rw [unif_prod (β := F.Index → Extra F)]; simp only [PMF.map_bind, PMF.map_comp, comp_def]
    exact ((congrArg _ (funext fun a => PMF.map_const _ a)).trans (PMF.bind_pure _)).symm
  have right : ((unif (F.Sources × F.Values)).bind fun a => ((unif (F.Index → Extra F)).map fun w i => holding (C' := C') o (t a) i (w i)).bind
      fun r => PMF.pure (a, r)) = (unif _).map (G ∘ trade (C' := C') o k h₀) := by
    rw [← PMF.map_comp]
    erw [unif_map_equiv (trade_trade (C' := C') o k h₀).toPerm]
    rw [unif_prod (β := F.Index → Extra F)]
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, comp_def]
    rfl
  refine fun φ φ' h1 h2 => ((congrArg (mean · φ) left).trans_le (coupled_maps _ ?_ φ φ' h1 h2)).trans_eq
    (congrArg (fun μ => 1 * mean μ φ' + 0) (right.symm.trans (by congr!)))
  rintro ⟨a, w⟩ -
  refine ⟨⟨fun U hU => (pick_ne k _ hU).trans (pick_ne k _ hU).symm, funext fun x => ?_, fun i h l _ hh => ?_⟩, fun i hi => ⟨?_, fun b hb => ?_⟩⟩
  · cases x <;> simp [Over.shown, Order.Has, ht]
  · funext b
    have e (a) := sum_pick (C := C) (C' := C') k (F.holder o.crew l h) (·.1.dither i h l b) a
    simp only [tot, t, e, G, trade, comp_apply, if_neg (mt (hid l h).2 hh)]
  · funext l
    have : ({h | o.Hidden (C' := C') l h} : Finset _) = {h₀ l} := by ext h; simp [hid]
    simp only [G, comp_apply, holding, if_pos hi.2, hiddenDither, this, sum_singleton, trade]
    refine congrArg (fun b : Fin 4 → Bit => ((number b : ℕ) : ZMod 16)) (funext fun b => ?_)
    have e := sum_pick (C := C) (C' := C') k (F.holder o.crew l (h₀ l)) (·.1.dither i (h₀ l) l b) a
    simp only [tot, t, e, if_neg (out l), Pi.add_apply]
  · refine ⟨(o.dealt (C' := C') (t (trade (C' := C') o k h₀ (a, w)).1) i none).enter (((trade (C' := C') o k h₀ (a, w)).2 i).1 b), ?_,
      fun g hg => words_eq o k ok a _ i _ g fun d => ?_⟩
    · simp only [G, comp_apply, holding, if_pos hi.2, if_pos hb]
      exact ⟨rfl, rfl⟩
    · exact if_pos hg

end MoulinCores.Run
