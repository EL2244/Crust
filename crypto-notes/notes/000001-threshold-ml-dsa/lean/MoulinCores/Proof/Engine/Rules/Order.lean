import MoulinCores.Proof.Engine.Rules.Shape
import MoulinCores.Proof.Circuits.Kit
import SeedEngine.Proof.PlainCovered

/-! # The matched pieces: the hidden stream splits, and each reply is one to one in its piece -/
noncomputable section
namespace MoulinCores.Run.Wired
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits Frame Frame.Order
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}
  {t t' : Sets p.Party p.f → F.Sources × F.Values}

/-! ## Sums over streams that differ in the hidden one alone -/
section Sums
variable (hk : ∀ U, U ≠ C' → t U = t' U) {β : Type} [AddCommGroup β] (g : F.Sources × F.Values → β)
include hk
theorem tot_sub : tot t g - tot t' g = g (t C') - g (t' C') := by
  rw [tot, tot, ← sum_sub_distrib]
  exact sum_eq_single C' (fun U _ hU => by rw [hk U hU, sub_self]) (fun z => (z (mem_univ _)).elim)
theorem tot_iff : tot t g = tot t' g ↔ g (t C') = g (t' C') := by rw [← sub_eq_zero, tot_sub hk, sub_eq_zero]
theorem part_iff {j} (hj : j ∉ C'.1) : part t j g = part t' j g ↔ g (t C') = g (t' C') := by
  rw [← sub_eq_zero, part, part, ← sum_sub_distrib, sum_eq_single C' (fun U _ hU => by rw [hk U hU, sub_self])
    (fun z => (z (mem_filter.2 ⟨mem_univ _, hj⟩)).elim), sub_eq_zero]
theorem part_mem {j} (hj : j ∈ C'.1) : part t j g = part t' j g :=
  sum_congr rfl fun U hU => by rw [hk U fun e => (mem_filter.1 hU).2 (e ▸ hj)]
theorem part_eq (j) (e : g (t C') = g (t' C')) : part t j g = part t' j g :=
  if hj : j ∈ C'.1 then part_mem hk g hj else (part_iff hk g hj).2 e
end Sums
theorem pick_ne (a) (U) (hU : U ≠ C') : pick (G := F.setting C C') a t U = t U := if_neg hU

variable (o L t t') in
/-- The two families of streams have the same rest. -/
structure SameRest : Prop where
  xi : (t C').1.xi = (t' C').1.xi
  dither : (t C').1.dither = (t' C').1.dither
  bits : (t C').1.bits = (t' C').1.bits
  sign : (t C').1.sign = (t' C').1.sign
  coin : (t C').1.coin = (t' C').1.coin
  mask : (t C').1.mask = (t' C').1.mask
  pool : (t C').1.pool = (t' C').1.pool
  roots : ∀ a i b, (o.Has .nonces a → square (tot t (·.1.roots a i b)) = square (tot t' (·.1.roots a i b))) ∧
    (¬ o.Has .nonces a → (t C').1.roots a i b = (t' C').1.roots a i b)
  r : ∀ a, ¬ o.Has .nonces a → (t C').1.r a = (t' C').1.r a
  beta : ∀ a b, (o.Has .kits a → square (tot t (·.1.beta a b)) = square (tot t' (·.1.beta a b))) ∧
    (¬ o.Has .kits a → (t C').1.beta a b = (t' C').1.beta a b)
  masks : ∀ x, ¬ ((o.program' L).Matched x ∧ ¬ (o.program' L).Opens x .covered) → (t C').2 x = (t' C').2 x
theorem opens_lifted {a i b} : (o.program' L).Opens (.lifted a i b) .covered ↔ o.Has .nonces a := opens_covered.trans (and_iff_left rfl)
theorem opens_cover {a c} : (o.program' L).Opens (.cover a c) .covered ↔ o.Has .nonces a := opens_covered.trans (and_iff_left rfl)
theorem opens_difference {a} : (o.program' L).Opens (.difference a) .covered ↔ o.Has .kits a := opens_covered.trans (and_iff_left rfl)
theorem rest_iff : (Frame.matching (o.program' L)).rest t = (Frame.matching (o.program' L)).rest t' ↔ SameRest o L t t' := by
  have split {α : Type} {c d : Prop} [Decidable c] (i : c ↔ d) {x y x' y' : α} (e : ite c x y = ite c x' y') : (d → x = x') ∧ (¬ d → y = y') :=
    ⟨fun h => (if_pos (i.2 h)).symm.trans (e.trans (if_pos (i.2 h))), fun h => (if_neg (mt i.1 h)).symm.trans (e.trans (if_neg (mt i.1 h)))⟩
  refine ⟨fun e => ?_, fun s => Prod.ext (Prod.ext ?_ (funext fun x => ?_)) rfl⟩
  · have s := congrArg (fun y : (F.Sources × F.Values) × F.Values => y.1.1) e
    exact ⟨(congrArg Sources.xi s :), (congrArg Sources.dither s :), (congrArg Sources.bits s :), (congrArg Sources.sign s :),
      (congrArg Sources.coin s :), (congrArg Sources.mask s :), (congrArg Sources.pool s :),
      fun a i b => split opens_lifted (congrArg (fun y : F.Sources => y.roots a i b) s :),
      fun a h => funext fun c => (split opens_cover (congrArg (fun y : F.Sources => y.r a c) s :)).2 h,
      fun a b => split opens_difference (congrArg (fun y : F.Sources => y.beta a b) s :),
      fun x => (split Iff.rfl (congrArg (fun y : (F.Sources × F.Values) × F.Values => y.1.2 x) e :)).2⟩
  · change Sources.mk _ _ _ _ _ _ _ _ _ _ = Sources.mk _ _ _ _ _ _ _ _ _ _
    rw [s.xi, s.dither, s.bits, s.sign, s.coin, s.mask, s.pool]
    congr 1
    · exact funext fun a => funext fun i => funext fun b => ite_congr rfl (fun h => (s.roots a i b).1 (opens_lifted.1 h))
        fun h => (s.roots a i b).2 (mt opens_lifted.2 h)
    · exact funext fun a => funext fun c => ite_congr rfl (fun _ => rfl) fun h => congrFun (s.r a (mt opens_cover.2 h)) c
    · exact funext fun a => funext fun b => ite_congr rfl (fun h => (s.beta a b).1 (opens_difference.1 h))
        fun h => (s.beta a b).2 (mt opens_difference.2 h)
  · exact ite_congr rfl (fun _ => rfl) (s.masks x)
theorem piece_mask {x} (hx : cls x ≠ .covered) : piece (C' := C') t x = (t C').2 x := by
  cases x <;> first | exact absurd rfl hx | rfl
theorem number_inj {b b' : Fin 41 → Bit} (e : ((number b : ℕ) : ZMod (2 ^ 41)) = (number b' : ℕ)) : b = b' := funext fun i => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (number_lt b), ZMod.val_cast_of_lt (number_lt b')] at this
  rw [← bitAt_number b, this, bitAt_number]
theorem matched_lifted {a i b} : (o.program' L).Matched (.lifted a i b) ↔ o.Has .nonces a :=
  (matched_iff (x := .lifted a i b) nofun).trans (and_iff_left (.inr (.inl rfl)))
theorem matched_cover {a c} : (o.program' L).Matched (.cover a c) ↔ o.Has .nonces a :=
  (matched_iff (x := .cover a c) nofun).trans (and_iff_left (.inr (.inl rfl)))
theorem matched_difference {a} : (o.program' L).Matched (.difference a) ↔ o.Has .kits a :=
  (matched_iff (x := .difference a) nofun).trans (and_iff_left (.inr (.inl rfl)))

variable (o L t t') in
/-- The streams differ at most in matched pieces of the rounds from `ρ` on. -/
structure Near (ρ : ℕ) : Prop extends SameRest o L t t' where
  known : ∀ U, U ≠ C' → t U = t' U
  low : ∀ y, (o.program' L).Matched y → o.round y < ρ → piece (C' := C') t y = piece (C' := C') t' y
namespace Near
variable {ρ : ℕ} (n : Near o L t t' ρ) (e : F.Values)
include n
theorem keptAt {y} (hy : Uses o y) (hc : cls y = .kept) (hr : o.round y < ρ) : keptAt t e y = keptAt t' e y := by
  have := n.low y ((matched_iff (by rw [hc]; nofun)).2 ⟨hy, .inl hc⟩) hr
  rw [piece_mask (by rw [hc]; nofun), piece_mask (by rw [hc]; nofun)] at this
  exact congrArg (· + e y) ((tot_iff n.known _).2 this)
theorem inputBit {c} (hc : o.New c.1 (F.home c.2.1)) (hr : 1 < ρ) (i) : inputBit o t e c i = inputBit o t' e c i :=
  congrArg (· + e (.input c i)) (if hj : o.dealer c ∈ C'.1 then part_mem n.known _ hj
    else (part_iff n.known _ hj).2 (n.low (.input c i) (matched_input.2 ⟨hc, hj⟩) hr))
theorem totRoots {a} (ha : o.Has .nonces a) (hr : F.nonce.gates.depth + 1 < ρ) (i b) : tot t (·.1.roots a i b) = tot t' (·.1.roots a i b) :=
  Proof.eq_of_square ((n.roots a i b).1 ha) (n.low (.lifted a i b) (matched_lifted.2 ha) hr)
theorem totBeta {a} (ha : o.Has .kits a) (hr : 2 < ρ) (b) : tot t (·.1.beta a b) = tot t' (·.1.beta a b) :=
  Proof.eq_of_square ((n.beta a b).1 ha) (congrFun (number_inj (n.low (.difference a) (matched_difference.2 ha) hr)) b)
theorem makeBits {a g} (hx : o.New a (F.home g)) (hr : 1 < ρ) (v) (hv : ∀ x, v = .inr x → 1 + F.core.make.layer x < ρ) :
    makeBits o t e a g v = makeBits o t' e a g v := by
  rcases v with y | x
  exacts [n.inputBit e (c := (a, g, y.1)) hx hr _, n.keptAt e (y := .make a g x) hx rfl (hv x rfl)]
theorem gateBits {a} (hx : o.Has .nonces a) (i v) (hv : ∀ x, v = .inr x → F.nonce.gates.layer x < ρ) : gateBits t e a i v = gateBits t' e a i v := by
  rcases v with (_ | b) | x
  exacts [congrArg parity ((tot_iff n.known (·.1.sign a i)).2 (congrArg (· a i) n.sign :)), (tot_iff n.known (·.1.bits a i b)).2 (congrArg (· a i b) n.bits :),
    n.keptAt e (y := .gate a i x) hx rfl (hv x rfl)]
theorem tossBits {a} (hx : o.Has .kits a) (v) (hv : ∀ x, v = .inr x → F.kit.toss.layer x < ρ) : tossBits t e a v = tossBits t' e a v := by
  rcases v with b | x
  exacts [(tot_iff n.known (·.1.coin a b)).2 (congrArg (· a b) n.coin :), n.keptAt e (y := .toss a x) hx rfl (hv x rfl)]
theorem carryBits (hF : F.Ok) {a} (hx : o.Has .attempts a) (hr : o.ready < ρ) (car : (F.setting C C').Cars) (i v) (hv : ∀ x, v = .inr x → o.ready + F.core.carry.layer x < ρ) :
    carryBits o t e car a i v = carryBits o t' e car a i v := by
  rcases v with (k | z) | z
  · exact ite_congr rfl (fun hn => Lin.value_congr (Lin.reads_all _) _ fun v _ => n.makeBits _ (new_home hF hn)
      (by have := make_le_ready hn; omega) v fun z _ => by
        have := (hF.circuits.1.layered.1 z).2.1; have := make_le_ready hn; omega) fun _ => rfl
  · exact part_eq n.known (·.1.dither a z.1 i z.2) _ (congrArg (· a z.1 i z.2) n.dither :)
  · exact n.keptAt _ (y := .carry a i z) hx rfl (hv z rfl)
theorem coreValue (car : (F.setting C C').Cars) (a i) : coreValue o t car a i = coreValue o t' car a i :=
  ite_congr rfl (fun _ => sum_congr rfl fun d _ => congrArg _ (part_eq n.known (·.1.xi _) _ (congrFun n.xi _))) fun _ => rfl
end Near

theorem splits : (o.program' L).Splits (Frame.matching (o.program' L)) := fun t => by
  refine ⟨fun a hr hp => ?_, fun m => ?_⟩
  · have ρ (k) : Near o L (pick (G := F.setting C C') a t) t k := ⟨rest_iff.1 hr, pick_ne a, fun y hy _ => hp y hy⟩
    have n := ρ (F.nonce.gates.depth + 3)
    rw [← pick_plus (G := F.setting C C') a t]
    refine Prod.ext ?_ (funext fun x => ?_)
    · change Sources.mk _ _ _ _ _ _ _ _ _ _ = Sources.mk _ _ _ _ _ _ _ _ _ _
      congr 1
      exacts [n.xi, n.dither, n.bits, funext fun a => funext fun i => funext fun b => if h : o.Has .nonces a then
          (tot_iff n.known _).1 (n.totRoots h (by omega) i b) else (n.roots a i b).2 h, n.sign,
        funext fun a => if h : o.Has .nonces a then funext fun c => hp (.cover a c) (matched_cover.2 h) else n.r a h, n.coin,
        funext fun a => funext fun b => if h : o.Has .kits a then (tot_iff n.known _).1 (n.totBeta h (by omega) b) else (n.beta a b).2 h, n.mask, n.pool]
    · by_cases h : (o.program' L).Matched x ∧ ¬ (o.program' L).Opens x .covered
      · have c : cls x ≠ .covered := fun c => h.2 (opens_covered.2 ⟨uses_of_role (matched_ne_idle _ h.1), c⟩)
        exact (piece_mask c).symm.trans ((hp x h.1).trans (piece_mask c))
      · exact n.masks x h
  · let ϱ (a i) (b : Fin 5) := tot t (·.1.roots a i b)
    let β (a) (b : Fin 41) := tot t (·.1.beta a b)
    let s : F.Sources × F.Values := ({ (t C').1 with
        roots a i b := if o.Has .nonces a then (t C').1.roots a i b + (turn (m (.lifted a i b) - parity (ϱ a i b)) (ϱ a i b) - ϱ a i b)
          else (t C').1.roots a i b
        r a := if o.Has .nonces a then fun c => m (.cover a c) else (t C').1.r a
        beta a b := if o.Has .kits a then (t C').1.beta a b +
          (turn (bitAt (ZMod.val (n := 2 ^ 41) (m (.difference a))) b - parity (β a b)) (β a b) - β a b) else (t C').1.beta a b },
      fun x => if (o.program' L).Matched x ∧ ¬ (o.program' L).Opens x .covered then m x else (t C').2 x)
    have s0 : pick (G := F.setting C C') s t C' = s := pick_plus (G := F.setting C C') s t
    have move {γ : Type} [AddCommGroup γ] (g : F.Sources × F.Values → γ) (y) (h : g s = g (t C') + (y - tot t g)) :
        tot (pick (G := F.setting C C') s t) g = y := by
      have := tot_sub (pick_ne (C := C) (C' := C') (t := t) s) g
      rw [s0, h, add_sub_cancel_left] at this
      exact sub_left_injective this
    have r1 {a} (h : o.Has .nonces a) (i b) := move (·.1.roots a i b) _ (if_pos h)
    have r2 {a} (h : o.Has .kits a) (b) := move (·.1.beta a b) _ (if_pos h)
    refine ⟨s, rest_iff.2 ?_, fun x hx => ?_⟩
    · constructor <;> try rw [s0]
      · exact fun a i b => ⟨fun h => by rw [r1 h, square_turn], fun h => if_neg h⟩
      · exact fun a h => if_neg h
      · exact fun a b => ⟨fun h => by rw [r2 h, square_turn], fun h => if_neg h⟩
      · exact fun x h => if_neg h
    · change piece _ x = m x
      by_cases c : cls x = .covered
      · cases x <;> try cases c
        · exact (congrArg parity (r1 (matched_lifted.1 hx) _ _)).trans ((parity_turn _ _).trans (add_sub_cancel _ _))
        · rename_i a k
          exact (congrArg (fun y : F.Sources × F.Values => y.1.r a k) s0).trans (congrFun (if_pos (matched_cover.1 hx)) k)
        · rename_i a
          have e : (fun b : Fin 41 => parity (tot (pick (G := F.setting C C') s t) (·.1.beta a b))) =
              fun b : Fin 41 => bitAt (ZMod.val (n := 2 ^ 41) (m (.difference a))) b := funext fun b =>
            (congrArg parity (r2 (matched_difference.1 hx) b)).trans ((parity_turn _ _).trans (add_sub_cancel _ _))
          exact (congrArg (fun y => ((number y : ℕ) : ZMod (2 ^ 41))) e).trans (by rw [number_bitAt (ZMod.val_lt _), ZMod.natCast_zmod_val])
      · rw [piece_mask c, s0]; exact if_pos ⟨hx, fun z => c (opens_covered.1 z).2⟩

variable {h h' : (F.setting C C').Hand}
theorem values_alike (hV : (o.program' L).Values h) (ha : (Frame.matching (o.program' L)).Alike h h') (hl : ∀ s l, h'.las s l ∈ (F.kind s).W) :
    (o.program' L).Values h' := ⟨fun s c => by rw [← ha.2.2.1, ← ha.2.2.2]; exact hV.1 s c, hl⟩
theorem near_of (ha : (Frame.matching (o.program' L)).Alike h h') {ρ} (hp : ∀ y, (o.program' L).Matched y → o.round y < ρ →
    piece (C' := C') h.t y = piece (C' := C') h'.t y) : Near o L h.t h'.t ρ := ⟨rest_iff.1 ha.2.1, fun _ hU => known_eq ha.1 hU, hp⟩
theorem difference_iff {ϱ} {β β' θ : Roots 40 41} (sq : ∀ j, square (β j) = square (β' j)) :
    Circuits.difference ϱ β θ = Circuits.difference ϱ β' θ ↔ (fun j => parity (β j)) = fun j => parity (β' j) := by
  refine ⟨fun e => funext fun i => ?_, fun e => by rw [funext fun j => Proof.eq_of_square (sq j) (congrFun e j)]⟩
  induction i using WellFoundedLT.induction with
  | ind i ih => exact (flips ϱ β β' θ i sq ih).1 (by rw [e])

theorem ordered (hF : F.Ok) : (o.program' L).Ordered (Frame.matching (o.program' L)) := fun h h' x e y hV ha hl hm hp => by
  have hy := uses_of_role (matched_ne_idle _ hm)
  have n := near_of ha (ρ := o.round y) fun z hz hr => hp z hz (lt_round (uses_of_role (matched_ne_idle _ hz)) hy hr)
  have hV' := values_alike hV ha (hl ▸ hV.2)
  have c := hF.circuits
  have kept {u u' : (F.kind y.sort).V} (k : cls y ≠ .covered) (hu : u = u') : u - tot h.t (·.2 y) = u' - tot h'.t (·.2 y) ↔
      piece (C' := C') h.t y = piece (C' := C') h'.t y := by
    rw [hu, sub_right_inj, tot_iff n.known, piece_mask k, piece_mask k]
  change _ ↔ piece h.t y = piece h'.t y
  cases y with
  | input c i =>
    rw [truth_inputAt h x e hy, truth_inputAt h' x e hy, part_eq n.known (·.1.xi c) _ (congrFun n.xi c)]
    exact (sub_right_inj).trans (part_iff n.known _ (matched_input.1 hm).2)
  | make a g y =>
    have l := c.1.layered.1 y
    rw [truth_make h x e hy, truth_make h' x e hy]
    exact kept nofun (Quad.value_congr l.2.2 _ fun v hv => n.makeBits _ hy (Nat.lt_add_of_pos_right l.1) v fun z e =>
      Nat.add_lt_add_left (by subst e; exact hv) 1)
  | carry a i y =>
    have l := c.1.layered.2 y
    rw [truth_carry h x e (fun c => (hV.1 .bit c).1) hy, truth_carry h' x e (fun c => (hV'.1 .bit c).1) hy, ← ha.2.2.1]
    refine kept nofun (Quad.value_congr l.2.2 _ fun v hv => ?_)
    exact n.carryBits _ hF hy (Nat.lt_add_of_pos_right l.1) _ i v fun z e => by subst e; exact Nat.add_lt_add_left hv _
  | gate a i y =>
    rw [truth_gate h x e hy, truth_gate h' x e hy]
    exact kept nofun (Quad.value_congr (c.2.1.1 y).2.2 _ fun v hv => n.gateBits _ hy i v fun z e => by subst e; exact hv)
  | toss a y =>
    rw [truth_toss h x e hy, truth_toss h' x e hy]
    exact kept nofun (Quad.value_congr (c.2.2.1 y).2.2 _ fun v hv => n.tossBits _ hy v fun z e => by subst e; exact hv)
  | add a y =>
    have l := c.2.2.2.1 y
    rw [truth_add h x e hy, truth_add h' x e hy]
    refine kept nofun (Quad.value_congr l.2.2 _ fun v hv => ?_)
    rcases v with (b | b) | z
    · exact congrArg parity (n.totBeta hy (by simp only [Order.round]; omega) b)
    · exact Lin.value_congr (Lin.reads_all _) _ fun v _ => n.tossBits _ hy v fun z _ => by
        have := (c.2.2.1 z).2.1; simp only [Order.round]; omega
    · exact n.keptAt _ (y := .add a z) hy rfl (Nat.add_lt_add_left hv _)
  | lifted a i b =>
    rw [truth_lifted h x e hy, truth_lifted h' x e hy, Quad.value_congr (Quad.reads_all _) _ fun v _ => n.gateBits _ hy i v fun z _ =>
      Nat.lt_succ_of_le (c.2.1.1 z).2.1]
    exact add_right_inj _
  | cover a k =>
    have v : nonceValue h.t (prior o L (.cover a k) e) a = nonceValue h'.t (prior o L (.cover a k) e) a := funext fun i => by
      simp only [nonceValue, n.totRoots hy (Nat.lt_succ_self _), (tot_iff n.known (·.1.sign a i)).2 (congrArg (· a i) n.sign :)]
    rw [truth_cover x e hV hy, truth_cover x e hV' hy, v, show keyAt h = keyAt h' from funext₂ fun s i => by rw [keyAt, keyAt, hl]]
    exact (sub_right_inj).trans (tot_iff n.known _)
  | difference a =>
    rw [truth_difference x e hV hy, truth_difference x e hV' hy, (tot_iff n.known fun y => (down (y.1.mask a) : ZMod (2 ^ 41))).2
      (congrArg (fun y => (down (y a) : ZMod (2 ^ 41))) n.mask :)]
    exact (difference_iff fun b => (n.beta a b).1 hy).trans ⟨congrArg fun y => ((number y : ℕ) : ZMod (2 ^ 41)), number_inj⟩
  | tagLow a v =>
    rw [truth_tagLow x e h hy, truth_tagLow x e h' hy, ← ha.2.2.1, ← hl]
    exact kept nofun (by simp only [n.coreValue])
  | tagTop a v =>
    rw [truth_tagTop x e h hy, truth_tagTop x e h' hy, ← hl]
    refine kept nofun (sum_congr rfl fun s _ => sum_congr rfl fun m _ => congrArg _ (sum_congr rfl fun z _ => congrArg (fun y => _ * F.embE y) ?_))
    rw [wire_top _ _ h (fun c => (hV.1 .bit c).1), wire_top _ _ h' (fun c => (hV'.1 .bit c).1), ← ha.2.2.1]
    exact congrArg _ (congrArg _ (funext fun y => n.carryBits _ hF hy.2.1 (by simp only [Order.round]; omega) _ _ y fun w _ => by
      have := (c.1.layered.2 w).2.1; simp only [Order.round]; omega))
  | terms | void | square | sign | root => exact ((class_matched (class_role hy) nofun).1 hm).elim nofun (·.elim nofun nofun)

end MoulinCores.Run.Wired
