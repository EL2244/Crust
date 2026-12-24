import MoulinTables.Witness.Two.Engine.Honest.Batch
import MoulinTables.Proof.Two.Honest.Reach

/-! # What a party holds after the batch, and streams that give wanted secrets -/
noncomputable section
namespace MoulinTables.Two.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Over
open MoulinCores (Chal bits)
open MoulinCores.Run.Honest (resultOf)
open MoulinCores.Run.Wired (wire_draw_none)
open SeedEngine.Proof.Plain (wire_known_none)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f}

/-- An exact coupling reaches each value on the right. -/
theorem coupled_right {α β : Type} {R : α → β → Prop} {l : PMF α} {r : PMF β} (c : Coupled R 1 0 l r) {b} (hb : b ∈ r.support) : ∃ a, R a b := by
  by_contra! z
  have := c (fun _ => 1) (fun b' => ind (b' ≠ b)) (fun _ => le_rfl) fun a b' h => (ind_pos fun e : b' = b => z a (e ▸ h)).ge
  rw [mean_const, one_mul, add_zero] at this
  have s : mean r (fun b' => ind (b' ≠ b)) + mean r (fun b' => ind (b' = b)) = 1 := by
    rw [← mean_add, mean_congr (g' := fun _ => 1) _ fun b' _ => by by_cases e : b' = b <;> simp [ind, e], mean_const]
  have : mean r (fun b' => ind (b' = b)) = 0 := by
    by_contra ne
    exact absurd ((ENNReal.lt_add_right (mean_ind_ne_top _ _) ne).trans_eq s) (not_lt.2 this)
  exact (mean_ind_eq_zero _ _).1 this b hb rfl
theorem map_fill {ι R R' : Type} [CommRing R] [CommRing R'] {π : Points ι R} {π' : Points ι R'} (φ : R →+* R')
    (h : ∀ j, φ (π.x j) = π'.x j) {s s'} (z : π.Slot s) (hs : φ s = s') (B : Finset ι) (v j) : φ (π.fill s B v 0 j) = π'.fill s' B (φ v) 0 j := by
  subst hs
  simp only [Points.fill, Points.phi, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, map_mul, map_prod, map_sub, h]
  refine congrArg _ (prod_congr rfl fun u _ => congrArg _ ?_)
  obtain ⟨a, ha⟩ := z u
  rw [← h, ← map_sub, ← ha, Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map φ.toMonoidHom a)).symm


theorem gives (out : ValuesOut) : Gives := by
  intro p F C' L salt key h named rid d j a g t υ sh ok fair ha sl str P n V m
  have zero (U) (u : U ≠ C') : (h.t U).1.seed = 0 ∧ (h.t U).1.label = 0 ∧ (h.t U).1.delta = 0 ∧ (h.t U).1.toss = 0 := by
    rw [str, streamsOf, show Setting.pick (G := F.setting ∅ C') t (withRounds _ υ) U = _ from if_neg u]; exact ⟨rfl, rfl, rfl, rfl⟩
  set k := keysOf g h.t a n with hk
  have vn : V.attempts n = attemptOf C' h.t key.2 a := update_self ..
  have vc : F.R.enc (V.coins n) = tossOf h.t a := by
    rw [show V.coins n = invFun F.R.enc (tossOf h.t a) from update_self ..]; exact rightInverse_invFun ok.coin.2 _
  have keys : Keyed C' h.t a (k (.coinKeys n)) (k (.keys n)) (k (.deltas (F.R.batch n))) := fun l => by
    simp only [hk, keysOf, if_pos, and_self, implies_true]
  have card : p.seeds + 1 = Fintype.card (Sets p.Party p.f) := by rw [ok.seeds, Fintype.card_finset_len, Fintype.card_fin]
  have one : a.val < 1 := by omega
  obtain ⟨x₁, x₂, se, gr, ma, bi⟩ := out p F ∅ C' L (order salt) key.2 h (fun _ => ()) named P.depth ok card (fun _ => fair) le_rfl a one
  have ex : ∃ b, n = F.name rid b := ⟨a, rfl⟩
  have ch : ex.choose = a := Fin.ext (Nat.add_left_cancel ex.choose_spec).symm
  set e := P.run h (fun _ => ()) named P.depth
  have pt (k' : Sort' p) (o : F.Made k') (u) (hu : (order salt).out (C := ∅) (C' := C') k' o = some u) :
      (((resultOf P rid h e d j).held k' o).map (·.point)).getD 0 = (F.kind k').pts.fill ((F.kind k').slot u.wire.slot) C'.1 (P.wire u.wire none h e) 0 j := by
    simp only [resultOf, P, Order.program, hu]; rfl
  have ow (k' : Sort' p) (o : F.Made k') (u) (hu : (order salt).out (C := ∅) (C' := C') k' o = some u) :
      (((resultOf P rid h e d j).held k' o).bind (·.value)).getD 0 = if j ∈ u.knows then P.wire u.wire none h e else 0 := by
    simp only [resultOf, P, Order.program, hu, Option.map_some, Option.bind_some]; split_ifs <;> rfl
  have own {k' : Sort' p} (s l) (f : F.Sources → (F.kind k').V) : P.wire (owned s k' l f) none h e = ownOf h.t l fun t => (F.kind k').up (f t) := by
    rw [owned, wire_known_none, ownOf, sum_filter]; exact sum_congr rfl fun U _ => by split_ifs <;> simp_all [MoulinCores.Run.val]
  have dr {k' : Sort' p} (s) (f : F.Sources → (F.kind k').V) : P.wire (draw s k' f) none h e = ∑ U, (F.kind k').up (f (h.t U).1) := wire_draw_none ..
  have nil {β : Type} [AddCommMonoid β] {l} (hl : l ∈ C'.1) (f : F.Sources → β) (z : ∀ U, U ≠ C' → f (h.t U).1 = 0) : ownOf h.t l f = 0 :=
    sum_eq_zero fun U hU => z U fun x => (mem_filter.1 hU).2 (x ▸ hl)
  let s : Hidden F.R := Clerk.hiddenAt k n; let c : CoinKeys F.R := k (.coinKeys n)
  have σ (l) : ownOf h.t l (·.seed a l false) = (Named.seeds C'.1 {} s l).1 ∧ ownOf h.t l (·.seed a l true) = (Named.seeds C'.1 {} s l).2 ∧
      ownOf h.t l (·.label a l) = (Named.labels C'.1 {} s l).1 ∧ ownOf h.t l (·.delta l) = (Named.labels C'.1 {} s l).2 ∧
      ownOf h.t l (·.toss a (.inr (l, 0))) = Named.gateKey C'.1 {} c l := by
    by_cases z : l ∈ C'.1
    · simp only [Named.seeds, Named.labels, Named.gateKey, if_pos z]
      exact ⟨nil z _ fun U u => by rw [(zero U u).1]; rfl, nil z _ fun U u => by rw [(zero U u).1]; rfl, nil z _ fun U u => by rw [(zero U u).2.1]; rfl,
        nil z _ fun U u => by rw [(zero U u).2.2.1]; rfl, nil z _ fun U u => by rw [(zero U u).2.2.2]; rfl⟩
    · simp only [Named.seeds, Named.labels, Named.gateKey, if_neg z]; exact (keys l).1 z
  have lab (l i x) : P.wire (owned default (.small i) l (·.label a l i x)) none h e = (Named.labels C'.1 {} s l).1 i x := by
    rw [own, ← (σ l).2.2.1]; simp only [ownOf, Finset.sum_apply]; rfl
  have del (l i x) : P.wire (owned default (.small i) l (·.delta l i x)) none h e = (Named.labels C'.1 {} s l).2 i x := by
    rw [own, ← (σ l).2.2.2.1]; simp only [ownOf, Finset.sum_apply]; rfl
  have dl (l i x) : (order salt).out (C := ∅) (C' := C') (.small i) (.delta l x) = some ⟨owned default (.small i) l (·.delta l i x), none, {l}⟩ := rfl
  have a0 : (a : ℕ) = 0 := ha
  refine ⟨⟨?_, rfl, ⟨funext fun i => ?_, fun i t ht => ?_⟩, ⟨funext₂ fun x i => ?_, funext₂ fun x i => ?_, funext fun i => ?_⟩, funext fun b => ?_,
    ⟨funext fun l => ?_, funext fun l => ?_, ?_, ?_⟩, ?_, funext fun l => ?_, ?_⟩, funext fun i => ?_, funext fun i => ?_⟩ <;>
    simp only [m, learn, dif_pos ex, ch]
  · rw [a0]; exact sl
  · rw [pt .zero (a, i) _ (if_pos one), dr, vn]; exact congrArg (F.R.ptsQ.fill 0 C'.1 · 0 j) (Finset.sum_apply ..).symm
  · rw [sum_eq_single t (fun t' _ ne => ?_) fun z => absurd (mem_univ _) z, pt (.lane t) (a, i) _ (if_pos ⟨one, ht⟩), dr, vn]
    · exact congrArg (F.R.ptsQ.fill (F.R.lanes.x t) C'.1 · 0 j) (Finset.sum_apply ..).symm
    · have : (order salt).out (C := ∅) (C' := C') (.lane t') (a, i) = none := if_neg fun z => ne (Fin.ext (z.2.symm.trans ht))
      simp only [resultOf, P, Order.program, this]; rfl
  · rw [pt (.small i) (.second a x) _ (if_pos one), vn]; exact congrArg ((F.R.pts i).fill 0 C'.1 · 0 j) (se i x _ (if_pos one))
  · rw [pt (.small i) (.gram a x) _ (if_pos one), vn]; exact congrArg ((F.R.pts i).fill 0 C'.1 · 0 j) (gr i x _ (if_pos one))
  · rw [pt (.small i) (.mask a) _ (if_pos one), vn]; exact congrArg ((F.R.pts i).fill 0 C'.1 · 0 j) (ma i _ (if_pos one))
  · rw [pt .bit (a, b) _ (if_pos one)]
    refine (map_fill F.embE F.pointsE.1 (F.isSlotE _) ((F.pointsE.2 _).trans (congrArg _ (a0 ▸ sl))) ..).trans ?_
    rw [bi b _ (if_pos one), ← vn]; rfl
  · rw [pt .key (a, l, false) _ (if_pos one), pt .key (a, l, true) _ (if_pos one), own, own, ← (σ l).1, ← (σ l).2.1, ← sl, ← a0]; rfl
  · refine Prod.ext (funext₂ fun i x => ?_) (funext₂ fun i x => ?_) <;> dsimp only
    · rw [pt (.small i) (.label a l x) _ (if_pos one)]; exact congrArg ((F.R.pts i).fill 0 C'.1 · 0 j) (lab l i x)
    · rw [pt (.small i) (.delta l x) _ (dl l i x)]; exact congrArg ((F.R.pts i).fill 0 C'.1 · 0 j) (del l i x)
  · refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [← (σ j).1, sum_eq_single j (fun l _ ne => by rw [ow .key (a, l, false) _ (if_pos one), if_neg (by simpa using ne.symm)]) fun z => absurd (mem_univ _) z,
        ow .key (a, j, false) _ (if_pos one), if_pos (mem_singleton_self _), own]; rfl
    · rw [← (σ j).2.1, sum_eq_single j (fun l _ ne => by rw [ow .key (a, l, true) _ (if_pos one), if_neg (by simpa using ne.symm)]) fun z => absurd (mem_univ _) z,
        ow .key (a, j, true) _ (if_pos one), if_pos (mem_singleton_self _), own]; rfl
  · refine Prod.ext (funext₂ fun i x => ?_) (funext₂ fun i x => ?_) <;> dsimp only
    · rw [sum_eq_single j (fun l _ ne => by rw [ow (.small i) (.label a l x) _ (if_pos one), if_neg (by simpa using ne.symm)]) fun z => absurd (mem_univ _) z,
        ow (.small i) (.label a j x) _ (if_pos one), if_pos (mem_singleton_self _)]
      exact lab j i x
    · rw [sum_eq_single j (fun l _ ne => by rw [ow (.small i) (.delta l x) _ (dl l i x), if_neg (by simpa using ne.symm)]) fun z => absurd (mem_univ _) z,
        ow (.small i) (.delta j x) _ (dl j i x), if_pos (mem_singleton_self _)]
      exact del j i x
  · rw [pt .toss (a, .inl false) _ (if_pos one), pt .toss (a, .inl true) _ (if_pos one), vc]
    exact congrArg₂ _ (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (dr ..)) (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (dr ..))
  · rw [pt .toss (a, .inr (l, 0)) _ (if_pos one), pt .toss (a, .inr (l, 1)) _ (if_pos one), pt .toss (a, .inr (l, 2)) _ (if_pos one), ← (σ l).2.2.2.2,
      ← (keys l).2.1, ← (keys l).2.2]
    exact congrArg₂ _ (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (own ..))
      (congrArg₂ _ (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (dr ..)) (congrArg (F.R.ptsK.fill 0 C'.1 · 0 j) (dr ..)))
  · rw [← (σ j).2.2.2.2, sum_eq_single j (fun l _ ne => by rw [ow .toss (a, .inr (l, 0)) _ (if_pos one)]; exact if_neg (by simpa using ne.symm))
      fun z => absurd (mem_univ _) z, ow .toss (a, .inr (j, 0)) _ (if_pos one)]
    exact (if_pos (mem_singleton_self _)).trans (own ..)
  · rw [pt (.ring p.row.wideTop) (a, .inl i) _ (if_pos ⟨one, rfl⟩), vn]
    exact (map_fill F.down₁ ok.down₁.1 (F.words.isSlot _) ((ok.down₁.2.1 _).trans (congrArg _ (a0 ▸ sl))) ..).trans (by rw [x₁]; rfl)
  · rw [pt (.ring p.row.narrowTop) (a, .inr i) _ (if_pos ⟨one, rfl⟩), vn]
    exact (map_fill F.down₂ ok.down₂.1 (F.words.isSlot _) ((ok.down₂.2.1 _).trans (congrArg _ (a0 ▸ sl))) ..).trans (by rw [x₂]; rfl)

/-! ## Streams that give wanted secrets -/
open _root_.MoulinTables.Two.Honest in
/-- On zero pieces, a new attempt with a zero nonce, a zero mask and zero replies may pass and may refuse. -/
theorem quiet_attempt (hv : Two.Verdict) (hk : Two.KnownErrors) (ok : p.Ok) (s : Pair) {c : Chal} (hc : MoulinTables.Fit c) (hs : ShortShift (shift c s))
    (pass : Prop) : ∃ t ∈ (attemptDraw (p := p) s 0).support, t.x = 0 ∧ t.mask = 0 ∧ t.reply = 0 ∧ (t.Passes (arc p.row p.digit (t.value c)) ↔ pass) := by
  obtain ⟨υ, hυ⟩ := exists_small (r := p.row) (m := p.seeds) hk hc 0
  set t := made s 0 0 υ (0, gainOf p s, 0) 0 0 with ht
  obtain ⟨wide, ⟨-, top⟩, rest⟩ := hv p.row p.seeds p.digit s c t 0 ok.sizes.2.1 hc hs (hυ _) (made_true ..)
  obtain ⟨i0, i1⟩ := zero_inside p.row hs wide
  obtain ⟨up, lo, -⟩ := rest i0
  replace lo := lo i1
  obtain ⟨e0, e1⟩ := test_small p.row
  set μ : PMF (Piece p.row p.seeds × ℕ × ℕ) := (do pure (← unif (Piece p.row p.seeds), ← p.row.coin)) with hμ
  set G : Set (Piece p.row p.seeds × ℕ × ℕ) := {y | (t.at c 0 y.1 y.2).Passes (arc p.row p.digit (0 : Fm p.seeds))} with hG
  obtain ⟨y, hy, e⟩ : ∃ y ∈ μ.support, (y ∈ G ↔ pass) := by
    by_contra none
    by_cases h : pass
    · rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun y a g => none ⟨y, a, iff_of_true g h⟩)] at lo
      exact absurd lo (not_le.2 (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (by linarith)))
    · rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun y a => by_contra fun g => none ⟨y, a, iff_of_false g h⟩] at up
      have l := (level_mem p.row).1
      have e2 : Real.exp (-p.row.level) ≤ 0.7 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.add_one_le_exp p.row.level]
      have e3 := Real.exp_le_one_iff.2 (zero_ratio p.row hs).2
      have e4 := mul_le_mul (mul_le_mul (top.trans e2) e3 (Real.exp_pos _).le (by norm_num)) (add_le_add_right e1 1) (by linarith) (by norm_num)
      simp only [ENNReal.toReal_one] at up
      exact absurd (up.trans e4) (by norm_num)
  obtain ⟨d, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain ⟨E, hE, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
  have z {m : ℕ} (l : Fin m) (b) : Negacyclic.mul (Negacyclic.elt (0 : Vec m ℤ) l) b = 0 := funext fun i => by simp [Negacyclic.mul, Negacyclic.elt]
  refine ⟨t.at c 0 d E, ?_, rfl, rfl, Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (by simp [ht, made, Attempt.at])), by rw [at_value]; exact e⟩
  · have u {α : Type} [Fintype α] [Nonempty α] (x : α) : x ∈ (unif α).support := PMF.mem_support_uniformOfFintype _
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨0, zero_table _, (PMF.mem_support_bind_iff _ _ _).2 ⟨υ, u _, (PMF.mem_support_bind_iff _ _ _).2
      ⟨(t.at c 0 d E).hidden, u _, (PMF.mem_support_bind_iff _ _ _).2 ⟨d, u _, (PMF.mem_support_bind_iff _ _ _).2 ⟨E, hE,
        (PMF.mem_support_bind_iff _ _ _).2 ⟨E.1 + (∑ U, ((0 : Fin p.seeds → Piece p.row p.seeds) U).turn (υ U) + (t.at c 0 d E).hidden.turn d), u _,
          (PMF.mem_support_bind_iff _ _ _).2 ⟨0, u _, (PMF.mem_support_pure_iff _ _).2 ?_⟩⟩⟩⟩⟩⟩⟩
    simp only [add_sub_cancel_left, sub_self]
    rfl
  · simp [ht, made, Attempt.at, product, cross, z]
  · simp [ht, made, Attempt.at, gainOf]

theorem wanted (law : LawTouch) (hv : Two.Verdict) (hk : Two.KnownErrors) : Wanted := by
  intro p F C' key c a ck kk dd pass hp ok hc hs
  obtain ⟨x, hx, -, x₁, x₂, x₃⟩ := quiet_attempt hv hk hp key.2 hc hs pass
  have sp {β : Type} [Zero β] : spread (C' := C') (fun _ => (0 : β)) = 0 := funext fun i => by simp [spread]
  obtain ⟨l, -, -, r⟩ := coupled_right (law p F ∅ C' key.2 (fun _ => (default, 0)) (fun _ => ck) (fun _ => kk) dd ok)
    (b := (fun _ => x, fun _ => 0, (default, 0), 0)) (by
    simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨_, MoulinCores.Run.Honest.mem_each fun _ => ?_, _, MoulinCores.Run.Honest.mem_each fun _ => PMF.mem_support_uniformOfFintype _, _,
      PMF.mem_support_uniformOfFintype _, _, PMF.mem_support_uniformOfFintype _, rfl⟩
    erw [sp]; exact hx)
  have e : x = _ := (r a).1
  exact ⟨_, l.2, by erw [← e]; exact x₁, by erw [← e]; exact x₂, by erw [← e]; exact x₃, (r a).2.2⟩

end MoulinTables.Two.Run.Honest
