import MoulinTables.Proof.Engine.Rules.Shape
import SeedEngine.Proof.PlainCovered

/-! # The matched pieces: the hidden stream splits, each reply is one to one in its piece, and masks cancel -/
noncomputable section
namespace MoulinTables.Run.Wired
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Frame Frame.Order
open MoulinCores.Run (Lin Quad Circuit val total drawn const times lin quad squared)
open MoulinCores.Circuits (Bit number square root lifted Roots weighed bitAt lifted_sub number_lt bitAt_number number_bitAt square_turn parity_turn)
open MoulinCores.Run.Wired (Closed In wire_plus wire_draw_none rd)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}
  {t t' : Sets p.Party p.f → F.Sources × F.Values}

/-- Lifted bits at their weights fix their parities. -/
theorem weighed_inj {n m : ℕ} (hm : m ≤ n + 1) {β β' θ : Roots n m} (sq : ∀ j, square (β j) = square (β' j))
    (e : weighed (fun j => lifted (β j) (θ j)) = weighed fun j => lifted (β' j) (θ j)) (i : Fin m) : parity (β i) = parity (β' i) := by
  induction i using WellFoundedLT.induction with
  | ind i lo =>
    by_contra ne
    set d : Fin m → ℤ := fun j => ((lifted (β j) (θ j)).val : ℤ) - (lifted (β' j) (θ j)).val
    have split : ∑ j : Fin m, 2 ^ j.val * d j = 2 ^ i.val * ∑ j : Fin m, if i ≤ j then 2 ^ (j.val - i.val) * d j else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
      · simp [d, (lifted_sub (θ j) (sq j)).1 (lo j (not_le.1 h))]
    have z : ((∑ j : Fin m, 2 ^ j.val * d j : ℤ) : ZMod (2 ^ (n + 1))) = 0 := by
      rw [← sub_eq_zero] at e
      rw [← e]; simp only [weighed, d, ← sum_sub_distrib, ← mul_sub]; push_cast; rfl
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, split] at z
    have two : (2 : ℤ) ∣ ∑ j : Fin m, if i ≤ j then 2 ^ (j.val - i.val) * d j else 0 := by
      refine (mul_dvd_mul_iff_left (a := (2 : ℤ) ^ i.val) (by positivity)).1 (.trans ?_ z)
      rw [← pow_succ]; push_cast; exact pow_dvd_pow _ (by omega)
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 two
    rw [Int.cast_sum, sum_eq_single i (fun j _ ne => ?_) (by simp), if_pos le_rfl, Nat.sub_self, pow_zero, one_mul] at this
    · simp only [d, Int.cast_sub, Int.cast_natCast, sub_eq_zero] at this
      exact (lifted_sub (θ i) (sq i)).2 ne this
    · split_ifs with h
      · have : j.val - i.val ≠ 0 := by have : i.val ≠ j.val := fun e => ne (Fin.ext e.symm); have : i.val ≤ j.val := h; omega
        simp [show (2 : ZMod 2) = 0 from rfl, this]
      · rfl
theorem number_inj {b b' : Fin 22 → Bit} (e : ((number b : ℕ) : Dial) = (number b' : ℕ)) : b = b' := funext fun i => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (number_lt b), ZMod.val_cast_of_lt (number_lt b')] at this
  rw [← bitAt_number b, this, bitAt_number]

/-! ## Sums over streams that differ in the hidden one alone -/
section Sums
variable (hk : ∀ U, U ≠ C' → t U = t' U) {β : Type} [AddCommGroup β] (g : F.Sources × F.Values → β)
include hk
theorem tot_sub : tot t g - tot t' g = g (t C') - g (t' C') := by
  rw [tot, tot, ← sum_sub_distrib]
  exact sum_eq_single C' (fun U _ hU => by rw [hk U hU, sub_self]) (fun z => (z (mem_univ _)).elim)
theorem tot_iff : tot t g = tot t' g ↔ g (t C') = g (t' C') := by rw [← sub_eq_zero, tot_sub hk, sub_eq_zero]
end Sums
theorem pick_ne (a) (U) (hU : U ≠ C') : Setting.pick (G := F.setting C C') a t U = t U := if_neg hU

/-- The value under a square is matched to a place. -/
def Root.Free : F.Root → Prop | .sign .. => False | _ => True
variable (o L t t') in
/-- The two families of streams have the same rest. -/
structure SameRest : Prop where
  wide : (t C').1.wide = (t' C').1.wide
  narrow : (t C').1.narrow = (t' C').1.narrow
  coin : (t C').1.coin = (t' C').1.coin
  μ : (t C').1.μ = (t' C').1.μ
  mask : (t C').1.mask = (t' C').1.mask
  round : (t C').1.round = (t' C').1.round
  seed : (t C').1.seed = (t' C').1.seed
  guard : (t C').1.guard = (t' C').1.guard
  toss : (t C').1.toss = (t' C').1.toss
  squares : ∀ r : F.Root, o.Has r.item ∧ Root.Free r → square (rootAt t r) = square (rootAt t' r)
  roots : ∀ r : F.Root, ¬ (o.Has r.item ∧ Root.Free r) → (t C').1.root r = (t' C').1.root r
  r : ∀ a, ¬ o.Has (true, a) → (t C').1.r a = (t' C').1.r a
  masks : ∀ x, ¬ ((o.program L).Matched x ∧ ¬ (o.program L).Opens x .covered) → (t C').2 x = (t' C').2 x
theorem opens_lifted {l} : (o.program L).Opens (.lifted l) .covered ↔ o.Has (Lifted.item l) := opens_covered.trans (and_iff_left rfl)
theorem opens_cover {a c} : (o.program L).Opens (.cover a c) .covered ↔ o.Has (true, a) := opens_covered.trans (and_iff_left rfl)
theorem opens_difference {a} : (o.program L).Opens (.difference a) .covered ↔ o.Has (false, a) := opens_covered.trans (and_iff_left rfl)
theorem rest_root (r : F.Root) : ((Frame.matching (o.program L)).rest t).1.root r =
    if o.Has r.item ∧ Root.Free r then square (rootAt t r) else (t C').1.root r := by
  rcases r with l | ⟨a, i⟩ | ⟨a, b⟩
  · exact if_congr (opens_lifted.trans (and_iff_left trivial).symm) rfl rfl
  · exact (if_neg fun h => h.2).symm
  · exact if_congr (opens_difference.trans (and_iff_left trivial).symm) rfl rfl
theorem rest_iff : (Frame.matching (o.program L)).rest t = (Frame.matching (o.program L)).rest t' ↔ SameRest o L t t' := by
  have split {α : Type} {c d : Prop} [Decidable c] (i : c ↔ d) {x y x' y' : α} (e : ite c x y = ite c x' y') : (d → x = x') ∧ (¬ d → y = y') :=
    ⟨fun h => (if_pos (i.2 h)).symm.trans (e.trans (if_pos (i.2 h))), fun h => (if_neg (mt i.1 h)).symm.trans (e.trans (if_neg (mt i.1 h)))⟩
  refine ⟨fun e => ?_, fun s => Prod.ext ?_ (funext fun x => ?_)⟩
  · have s := congrArg (fun y : F.Sources × F.Values => y.1) e
    have k (r) := split Iff.rfl ((rest_root r).symm.trans ((congrArg (fun y : F.Sources => y.root r) s).trans (rest_root r)))
    exact ⟨(congrArg Sources.wide s :), (congrArg Sources.narrow s :), (congrArg Sources.coin s :), (congrArg Sources.μ s :),
      (congrArg Sources.mask s :), (congrArg Sources.round s :), (congrArg Sources.seed s :), (congrArg Sources.guard s :),
      (congrArg Sources.toss s :), fun r => (k r).1, fun r => (k r).2,
      fun a h => funext fun c => (split opens_cover (congrArg (fun y : F.Sources => y.r a c) s :)).2 h,
      fun x => (split Iff.rfl (congrArg (fun y : F.Sources × F.Values => y.2 x) e :)).2⟩
  · change Sources.mk _ _ _ _ _ _ _ _ _ _ _ = Sources.mk _ _ _ _ _ _ _ _ _ _ _
    rw [s.wide, s.narrow, s.coin, s.μ, s.mask, s.round, s.seed, s.guard, s.toss]
    congr 1
    · exact funext fun r => (rest_root r).trans ((ite_congr rfl (s.squares r) (s.roots r)).trans (rest_root r).symm)
    · exact funext fun a => funext fun c => ite_congr rfl (fun _ => rfl) fun h => congrFun (s.r a (mt opens_cover.2 h)) c
  · exact ite_congr rfl (fun _ => rfl) (s.masks x)
/-- The matched pieces and the order, which read no layout. -/
abbrev piece (o : F.Order) (L : F.Layout C C') (t : Sets p.Party p.f → F.Sources × F.Values) : F.Values := (Frame.matching (o.program L)).piece t
theorem piece_mask {x} (hx : cls x ≠ .covered) : piece o L t x = (t C').2 x := by
  cases x <;> first | exact absurd rfl hx | rfl
theorem matched_covered {x} (hc : cls x = .covered) : (o.program L).Matched x ↔ o.Has x.item := matched_iff.trans (and_iff_left (.inr hc))
/-- The rank of a place in use. -/
def rank : F.Spot → ℕ | .cells a x => F.depth + (Spot.cells a x).round | x => x.round
theorem rank_has {x} (hx : o.Has x.item) : (Frame.matching (o.program L)).rank x = rank x := by
  cases x <;> first | exact round_has (L := L) hx | exact congrArg (F.depth + ·) (round_has (L := L) hx)

variable (o L t t') in
/-- The streams differ at most in matched pieces of the ranks from `ρ` on. -/
structure Near (ρ : ℕ) : Prop extends SameRest o L t t' where
  known : ∀ U, U ≠ C' → t U = t' U
  low : ∀ y, (o.program L).Matched y → rank y < ρ → piece o L t y = piece o L t' y
namespace Near
variable {ρ : ℕ} (n : Near o L t t' ρ) (e : F.Values)
include n
theorem keptAt {y} (hy : o.Has y.item) (hc : cls y = .kept) (hr : rank y < ρ) : keptAt t e y = keptAt t' e y := by
  have := n.low y (matched_iff.2 ⟨hy, .inl hc⟩) hr
  rw [piece_mask (by rw [hc]; nofun), piece_mask (by rw [hc]; nofun)] at this
  exact congrArg (· + e y) ((tot_iff n.known _).2 this)
theorem sign (a i) : rootAt t (.sign a i) = rootAt t' (.sign a i) := (tot_iff n.known _).2 (n.roots _ fun h => h.2)
theorem maskRoot {l} (hl : o.Has (Lifted.item l)) (hr : (Spot.lifted l).round < ρ) : rootAt t (.mask l) = rootAt t' (.mask l) :=
  Proof.eq_of_square (n.squares _ ⟨hl, trivial⟩) (n.low (.lifted l) ((matched_covered rfl).2 hl) hr)
theorem cellRoot {a} (ha : o.Has (false, a)) (hr : F.kit.toss.depth + 2 < ρ) (b) : rootAt t (.cell a b) = rootAt t' (.cell a b) :=
  Proof.eq_of_square (n.squares _ ⟨ha, trivial⟩) (congrFun (number_inj (n.low (.difference a) ((matched_covered rfl).2 ha) hr)) b)
theorem wideBits {a} (hx : o.Has (true, a)) (i v) (hv : ∀ x, v = .inr x → F.wide.gates.layer x < ρ) : wideBits t e a i v = wideBits t' e a i v := by
  rcases v with (_ | b) | x
  exacts [congrArg parity (n.sign _ _), (tot_iff n.known (·.1.wide a i b)).2 (congrArg (· a i b) n.wide :),
    n.keptAt e (y := .wide a i x) hx rfl (hv x rfl)]
theorem narrowBits {a} (hx : o.Has (true, a)) (i v) (hv : ∀ x, v = .inr x → F.narrow.gates.layer x < ρ) :
    narrowBits t e a i v = narrowBits t' e a i v := by
  rcases v with (_ | b) | x
  exacts [congrArg parity (n.sign _ _), (tot_iff n.known (·.1.narrow a i b)).2 (congrArg (· a i b) n.narrow :),
    n.keptAt e (y := .narrow a i x) hx rfl (hv x rfl)]
theorem tossBits {a} (hx : o.Has (false, a)) (v) (hv : ∀ x, v = .inr x → F.kit.toss.layer x < ρ) : tossBits t e a v = tossBits t' e a v := by
  rcases v with b | x
  exacts [(tot_iff n.known (·.1.coin a b)).2 (congrArg (· a b) n.coin :), n.keptAt e (y := .toss a x) hx rfl (hv x rfl)]
end Near

theorem sources_eq {a b : F.Sources} (s : a.wide = b.wide ∧ a.narrow = b.narrow ∧ a.coin = b.coin ∧ a.μ = b.μ ∧ a.mask = b.mask ∧
    a.round = b.round ∧ a.seed = b.seed ∧ a.guard = b.guard ∧ a.toss = b.toss) (h : a.root = b.root) (r : a.r = b.r) : a = b := by
  cases a; cases b; simp_all
/-- If the values under squares and the pieces of `r` agree for the items in use, all hidden sources agree. -/
theorem SameRest.sources (s : SameRest o L t t') (hk : ∀ U, U ≠ C' → t U = t' U)
    (h : ∀ r : F.Root, o.Has r.item ∧ Root.Free r → rootAt t r = rootAt t' r) (r : ∀ a, o.Has (true, a) → (t C').1.r a = (t' C').1.r a) :
    (t C').1 = (t' C').1 :=
  sources_eq ⟨s.wide, s.narrow, s.coin, s.μ, s.mask, s.round, s.seed, s.guard, s.toss⟩
    (funext fun y => if hy : o.Has y.item ∧ Root.Free y then (tot_iff hk (·.1.root y)).1 (h y hy) else s.roots y hy)
    (funext fun a => if ha : o.Has (true, a) then r a ha else s.r a ha)

theorem splits : (o.program L).Splits (Frame.matching (o.program L)) := fun t => by
  refine ⟨fun a hr hp => ?_, fun m => ?_⟩
  · have n (k) : Near o L (Setting.pick (G := F.setting C C') a t) t k := ⟨rest_iff.1 hr, pick_ne a, fun y hy _ => hp y hy⟩
    rw [← pick_plus (G := F.setting C C') a t]
    refine Prod.ext ((n 0).toSameRest.sources (n 0).known (fun r h => ?_) fun b h => funext fun c => hp (.cover b c) ((matched_covered rfl).2 h))
      (funext fun x => ?_)
    · rcases r with l | _ | ⟨b, i⟩
      exacts [(n _).maskRoot h.1 (Nat.lt_succ_self _), h.2.elim, (n _).cellRoot h.1 (Nat.lt_succ_self _) i]
    · by_cases h : (o.program L).Matched x ∧ ¬ (o.program L).Opens x .covered
      · have c : cls x ≠ .covered := fun c => h.2 (opens_covered.2 ⟨(matched_iff.1 h.1).1, c⟩)
        exact (piece_mask c).symm.trans ((hp x h.1).trans (piece_mask c))
      · exact (n 0).masks x h
  · let want : F.Root → Bit := fun | .mask l => m (.lifted l) | .cell a b => bitAt (ZMod.val (n := 2 ^ 22) (m (.difference a))) b | _ => 0
    let s : F.Sources × F.Values := ({ (t C').1 with
        root r := if o.Has r.item ∧ Root.Free r then (t C').1.root r +
          (MoulinCores.Circuits.turn (want r - parity (rootAt t r)) (rootAt t r) - rootAt t r) else (t C').1.root r
        r a := if o.Has (true, a) then fun c => m (.cover a c) else (t C').1.r a },
      fun x => if (o.program L).Matched x ∧ ¬ (o.program L).Opens x .covered then m x else (t C').2 x)
    have s0 : Setting.pick (G := F.setting C C') s t C' = s := pick_plus (G := F.setting C C') s t
    have move {γ : Type} [AddCommGroup γ] (g : F.Sources × F.Values → γ) (y) (h : g s = g (t C') + (y - tot t g)) :
        tot (Setting.pick (G := F.setting C C') s t) g = y := by
      have := tot_sub (pick_ne (C := C) (C' := C') (t := t) s) g
      rw [s0, h, add_sub_cancel_left] at this
      exact sub_left_injective this
    have r1 (r : F.Root) (h : o.Has r.item ∧ Root.Free r) : rootAt (Setting.pick (G := F.setting C C') s t) r = _ := move (·.1.root r) _ (if_pos h)
    have r2 (r : F.Root) (h : o.Has r.item ∧ Root.Free r) : parity (rootAt (Setting.pick (G := F.setting C C') s t) r) = want r :=
      (congrArg parity (r1 r h)).trans ((parity_turn _ _).trans (add_sub_cancel _ _))
    refine ⟨s, rest_iff.2 ?_, fun x hx => ?_⟩
    · constructor <;> try rw [s0]
      · exact fun r h => by rw [r1 r h, square_turn]
      · exact fun r h => if_neg h
      · exact fun a h => if_neg h
      · exact fun x h => if_neg h
    · change piece o L _ x = m x
      have hh := (matched_iff.1 hx).1
      by_cases c : cls x = .covered
      · cases x <;> try cases c
        · exact r2 (.mask _) ⟨hh, trivial⟩
        · rename_i a k
          exact (congrArg (fun y : F.Sources × F.Values => y.1.r a k) s0).trans (congrFun (if_pos hh) k)
        · rename_i a
          have e : (fun b : Fin 22 => parity (rootAt (Setting.pick (G := F.setting C C') s t) (.cell a b))) =
              fun b : Fin 22 => bitAt (ZMod.val (n := 2 ^ 22) (m (.difference a))) b := funext fun b => r2 (.cell a b) ⟨hh, trivial⟩
          exact (congrArg (fun y => ((number y : ℕ) : Dial)) e).trans (by rw [number_bitAt (ZMod.val_lt _), ZMod.natCast_zmod_val])
      · rw [piece_mask c, s0]; exact if_pos ⟨hx, fun z => c (opens_covered.1 z).2⟩

variable {h h' : (F.setting C C').Hand}
theorem values_alike (hV : (o.program L).Values h) (hl : h.las = h'.las) : (o.program L).Values h' := ⟨fun _ c => c.elim, hl ▸ hV.2⟩
theorem near_of (ha : (Frame.matching (o.program L)).Alike h h') {ρ} (hp : ∀ y, (o.program L).Matched y → rank y < ρ →
    piece o L h.t y = piece o L h'.t y) : Near o L h.t h'.t ρ := ⟨rest_iff.1 ha.2.1, fun _ hU => known_eq ha.1 hU, hp⟩

/-! ## Wires with one value in two hands -/
variable (o L h h') in
/-- The wire has one value in both hands. -/
def Same (e e' : F.Values) {k : Kind p.Party F.R.Slot} (w : (F.setting C C').Wire k) : Prop :=
  (o.program L).wire w none h e = (o.program L).wire w none h' e'
section Same
variable {e e' : F.Values}
theorem closed_same {view : F.Values → F.Values} (hv : view e = view e') : Closed (G := F.setting C C') view (Same o L h h' e e') :=
  ⟨fun _ _ => by rw [Same, wire_public, wire_public, hv], fun a b _ => by rw [Same, wire_plus, wire_plus, a, b],
    fun _ _ a => by rw [Same, wire_map, wire_map, hv, a]⟩
theorem same_map {k k' : Kind p.Party F.R.Slot} {w : (F.setting C C').Wire k} (m : k.Map k') (a : Same o L h h' e e' w) :
    Same o L h h' e e' (w.map fun _ => m) := by rw [Same, wire_map, wire_map, a]
theorem same_root (hk : ∀ U, U ≠ C' → h.t U = h'.t U) {r : F.Root} (a : rootAt h.t r = rootAt h'.t r) : Same o L h h' e e' (rootWire r) := by
  rw [Same, rootWire, draw, wire_draw_none, wire_draw_none]
  refine sum_congr rfl fun U _ => ?_
  by_cases hU : U = C'
  · rw [hU]; exact congrArg _ ((tot_iff hk (·.1.root r)).1 a)
  · rw [hk U hU]
theorem same_family (hs : ∀ U, (h.t U).1 = (h'.t U).1) {k : Kind p.Party F.R.Slot} (s S) (g : F.Sources → k.W) :
    Same o L h h' e e' (Wire.family (G := F.setting C C') s S fun t => g t.1) := by
  rw [Same, wire_family_none, wire_family_none]; simp only [hs]
theorem cover_prods (hk : ∀ U, U ≠ C' → h.t U = h'.t U) (hl : h.las = h'.las) {a c} (hr : ∀ r : F.Root, r.item = (true, a) → rootAt h.t r = rootAt h'.t r)
    {view : F.Values → F.Values} (hv : view e = view e') (hw : ∀ e, (∀ r : F.Root, r.item = (true, a) → view e (.square r) = e (.square r)) ∧
      ∀ l : F.Lifted, l.item = (true, a) → view e (.lifted l) = e (.lifted l)) :
    ((coverForm a c).prods.map fun t => (o.program L).wire t.1 none h e * (o.program L).wire t.2 none h e) =
      (coverForm a c).prods.map fun t => (o.program L).wire t.1 none h' e' * (o.program L).wire t.2 none h' e' :=
  List.map_congr_left fun t ht =>
    have := all_coverProds (closed_same hv) same_map (fun r z => same_root hk (hr r z)) hw (fun l => by rw [Same, wire_last, wire_last, hl]) c t ht
    congrArg₂ (· * ·) this.1.1 this.2.1
theorem low_sum (hk : ∀ U, U ≠ C' → h.t U = h'.t U) {a} (hr : ∀ b, rootAt h.t (.mask (.low a b)) = rootAt h'.t (.mask (.low a b)))
    {view : F.Values → F.Values} (hv : view e = view e') (hw : ∀ e b, view e (.square (.mask (.low a b))) = e (.square (.mask (.low a b))) ∧
      view e (.lifted (.low a b)) = e (.lifted (.low a b))) :
    ((List.finRange 15).map fun b => (o.program L).wire (scaleTo 21 (-2 ^ b.val) (bitWire (.low a b))) none h e) =
      (List.finRange 15).map fun b => (o.program L).wire (scaleTo 21 (-2 ^ b.val) (bitWire (.low a b))) none h' e' :=
  List.map_congr_left fun b _ =>
    (all_scaleTo same_map _ _ (all_bitWire (closed_same hv) (same_root hk (hr b)) (fun e => (hw e b).1) fun e => (hw e b).2)).1
end Same

theorem ordered (hF : F.Ok) : (o.program L).Ordered (Frame.matching (o.program L)) := fun h h' x e y hV ha hl hm hp => by
  have hy := (matched_iff.1 hm).1
  have n := near_of ha (ρ := rank y) fun z hz hr => hp z hz (by rwa [rank_has (matched_iff.1 hz).1, rank_has hy])
  have hV' := values_alike hV hl
  have c := hF.circuits
  have kept {u u' : (F.kind y.sort).V} (k : cls y = .kept) (hu : u = u') : u - tot h.t (·.2 y) = u' - tot h'.t (·.2 y) ↔
      piece o L h.t y = piece o L h'.t y := by
    rw [hu, sub_right_inj, tot_iff n.known, piece_mask (by rw [k]; nofun), piece_mask (by rw [k]; nofun)]
  change _ ↔ piece o L h.t y = piece o L h'.t y
  cases y with
  | square r => exact (matched_iff.1 hm).2.elim nofun nofun
  | wide a i y =>
    rw [truth_wide h x e hy, truth_wide h' x e hy]
    exact kept rfl (Quad.value_congr (c.1.1 y).2.2 _ fun v hv => n.wideBits _ hy i v fun z e => by subst e; exact hv)
  | narrow a i y =>
    rw [truth_narrow h x e hy, truth_narrow h' x e hy]
    exact kept rfl (Quad.value_congr (c.2.1.1 y).2.2 _ fun v hv => n.narrowBits _ hy i v fun z e => by subst e; exact hv)
  | toss a y =>
    rw [truth_toss h x e hy, truth_toss h' x e hy]
    exact kept rfl (Quad.value_congr (c.2.2.layered.1 y).2.2 _ fun v hv => n.tossBits _ hy v fun z e => by subst e; exact hv)
  | cells a y =>
    have l := c.2.2.layered.2 y
    have d : F.kit.toss.depth + 2 < rank (.cells a y) := by simp only [rank, Spot.round, Frame.depth]; omega
    rw [truth_cells h x e hy, truth_cells h' x e hy]
    refine kept rfl (Quad.value_congr l.2.2 _ fun v hv => ?_)
    rcases v with (b | b) | z
    · exact congrArg parity (n.cellRoot hy d _)
    · exact Lin.value_congr (Lin.reads_all _) _ fun v _ => n.tossBits _ hy v fun z _ => by have := (c.2.2.layered.1 z).2.1; omega
    · exact n.keptAt _ (y := .cells a z) hy rfl (Nat.add_lt_add_left (Nat.add_lt_add_left hv _) _)
  | lifted l =>
    have v : liftedBit h.t (prior o L (.lifted l) e) l = liftedBit h'.t (prior o L (.lifted l) e) l := by
      rcases l with ⟨a, i, b⟩ | ⟨a, i, b⟩ | ⟨a, b⟩
      exacts [Quad.value_congr (Quad.reads_all _) _ fun v _ => n.wideBits _ hy i v fun z _ => Nat.lt_succ_of_le (c.1.1 z).2.1,
        Quad.value_congr (Quad.reads_all _) _ fun v _ => n.narrowBits _ hy i v fun z _ => Nat.lt_succ_of_le (c.2.1.1 z).2.1,
        Quad.value_congr (Quad.reads_all _) _ fun v _ => n.tossBits _ hy v fun z _ => Nat.lt_succ_of_le (c.2.2.layered.1 z).2.1]
    rw [truth_lifted h x e hy, truth_lifted h' x e hy, v]
    exact add_right_inj _
  | cover a k =>
    rw [truth_cover x e hV hy, truth_cover x e hV' hy, cover_prods (view := id) n.known hl (fun r hr => ?_) rfl
      fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩]
    · exact (sub_right_inj).trans (tot_iff n.known _)
    · rcases r with (_ | _ | _) | _ | _ <;> cases hr
      exacts [n.maskRoot hy (by simp only [rank, Spot.round]; omega), n.maskRoot hy (by simp only [rank, Spot.round]; omega), n.sign _ _]
  | difference a =>
    rw [truth_difference x e hV hy, truth_difference x e hV' hy, low_sum (view := id) n.known (fun b => n.maskRoot hy (Nat.lt_succ_self _)) rfl
      (fun _ _ => ⟨rfl, rfl⟩), (tot_iff n.known fun t => (-(scaled (t.1.mask a, t.1.round a) : ℕ) : Dial)).2 (by rw [n.mask, n.round]),
      add_right_inj, add_left_inj]
    have sq (b : Fin 22) := n.squares (.cell a b) ⟨hy, trivial⟩
    exact ⟨fun z => congrArg (fun y => ((number y : ℕ) : Dial)) (funext (weighed_inj (n := 21) le_rfl sq z)),
      fun z => by simp only [fun b => Proof.eq_of_square (sq b) (congrFun (number_inj z) b)]⟩

theorem unread : (o.program L).Unread (Frame.matching (o.program L)) := by
  refine ⟨fun h h' _ ha => ⟨fun x x' e e' y hy => ?_, fun _ _ _ _ _ _ _ hy => (not_sum hy).elim, fun j x e u y => ?_,
    fun _ _ _ _ _ _ hy => (not_note hy).elim, fun _ => rfl⟩, fun _ _ => sealed⟩
  · have n := near_of (ρ := 0) ha nofun
    replace hy := opens_fixed.1 hy
    obtain ⟨hy, k⟩ := hy
    rcases y with r | _ | _ | _ | _ | _ | _ | _ <;> try cases k
    rw [truth_square h x e hy, truth_square h' x' e' hy]
    by_cases f : Root.Free r
    exacts [n.squares r ⟨hy, f⟩, congrArg MoulinCores.Circuits.square ((tot_iff n.known (·.1.root r)).2 (n.roots r fun z => f z.2))]
  · unfold Program.privately
    split
    exacts [(not_sum ‹_›).elim, rfl]

end MoulinTables.Run.Wired
