import NistP.GoSmall.Asm.Twos
/-! # products384 and products521 -/
namespace NistP.GoSmall.Asm.Arm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Trace Trace.Trios
set_option maxHeartbeats 800000

variable {env : Env} {p : Program} {m : ℕ} {K : Kind} {table : Trie Fn} {c : String} {width : ℕ} {range : ℕ → List (ℤ × ℤ)}

theorem near_mem {r i n d y l} (r1 : 1 ≤ r ∧ r ≤ 4) (a : i + r ≤ n) (b : r < 3 → i + r = n) (h : y = d + i ∨ d + n ≤ y ∨ y + r ≤ d) :
    sideOf (Kind.mulPass r l) (d + i) y ∈ Kind.near r ∧ (sideOf (Kind.mulPass r l) (d + i) y ≠ none → d + i ≤ y + (Kind.mulPass r l).lo ∧ d + i ≤ y + 2) := by
  simp only [sideOf, Kind.mulPass, Kind.near]
  split_ifs <;> simp <;> omega
theorem mod_less {i P j : ℕ} (h : i % P + j < P) : (i + j) % P = i % P + j := by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
theorem mod_full {i P j : ℕ} (h : i % P + j = P) : (i + j) % P = 0 := by rw [← Nat.mod_add_mod, h, Nat.mod_self]
theorem addr_back (w : W) (y : ℕ) : w + .ofNat 64 (8 * (190 + y)) + 0 = addr w y - 16 := by
  rw [addr_plus (a := 190 + y) (b := 16) w (by omega)]; exact (BitVec.add_zero _).trans (BitVec.add_sub_cancel _ 16).symm
theorem wrap_eval (w : W) {k t b P : ℕ} (n : W) (h : t + k ≤ P) (s : b + P < 1000) :
    (total ⟨4, [Kind.o .add (.n 1) (.c (.ofNat 64 (8 * k))), Kind.o .sub (.n 4) (.n 3), .op .mux (.n 5) (.n 4) (.n 2)], [.n 6]⟩).fn 0 [n, addr w (b + t), addr w b, addr w (b + P)] =
      [addr w (b + if t + k = P then 0 else t + k)] := by
  have e : addr w (b + t) + .ofNat 64 (8 * k) = addr w (b + (t + k)) := (plus ..).trans (congrArg (w + .ofNat 64 ·) (by omega))
  show [Op.eval .mux (addr w (b + t) + .ofNat 64 (8 * k) - addr w (b + P)) (addr w (b + t) + .ofNat 64 (8 * k)) (addr w b)] = _
  rw [e]
  split
  · subst P; simp [Op.eval]
  · have : addr w (b + (t + k)) - addr w (b + P) ≠ 0 := fun z => by
      have := congrArg BitVec.toNat ((BitVec.add_right_inj w).1 (BitVec.sub_eq_iff_eq_add.1 z |>.trans (BitVec.zero_add _)))
      simp only [BitVec.toNat_ofNat] at this; omega
    simp only [Op.eval]; rw [if_neg this]

theorem Maps.three {V : Vector} {m f a b c d e g} {u v w : List W × ZMod m} (h : Maps V m f [a, b, c] d g) (x : V.Holds m a u.1 u.2) (y : V.Holds m b v.1 v.2) (z : V.Holds m c w.1 w.2)
    (k : e = (List.range V.planes).map ((f (u.1 ++ (v.1 ++ (w.1 ++ [])))).getD · 0)) : V.Holds m d e (g [u.2, v.2, w.2]) :=
  k ▸ h [(u.1, a, u.2), (v.1, b, v.2), (w.1, c, w.2)] rfl (List.forall_mem_cons.2 ⟨x, List.forall_mem_cons.2 ⟨y, List.forall_mem_singleton.2 z⟩⟩)

theorem products_ok (hl : Loaded env p) (lanes : Lanes K table) (V0 : K.vector = vector c K.limbs width range) (hL : K.limbs = 8 ∨ K.limbs = 9) (h : K.Multiplies p table) :
    Performs env p ("Lgo_products" ++ K.name) (abi K.sve) K.vector K.prime "products" := by
  obtain ⟨q, lab, h, hr, hm⟩ := h
  simp only [Kind.mulPlain, List.forall_mem_cons] at h
  obtain ⟨h0, h1, h2, h3, -⟩ := h
  have maps := lanes.maps
  have hF := lanes.inlines
  rw [V0] at maps ⊢
  set V := vector c K.limbs width range with hV
  have L9 : K.limbs ≤ 9 := by omega
  have hw : K.wide = 3 ∨ K.wide = 4 := by unfold Kind.wide; omega
  let a (i : ℕ) (g : Shown) := g.args.getD i 0
  let b0 (g : Shown) := if a 4 g = 1 then 672 else a 2 g
  let per (g : Shown) := if a 4 g = 1 then K.wide else a 4 g
  let C := Called env p (abi K.sve) V "products" (q.headD 0)
  have task {g x} (k : C g x) : g.args = [a 0 g, a 1 g, a 2 g, a 3 g, a 4 g] ∧ products K.limbs (a 0 g) (a 1 g) (a 2 g) (a 3 g) (a 4 g) = some x.2 := by
    have := k.task
    obtain ⟨_, _, _, l⟩ := g
    rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> first | exact ⟨rfl, this⟩ | cases this
  have cond {g x} (k : C g x) := Option.ite_none_right_eq_some.1 (task k).2
  have facts {g x} (k : C g x) : (1 ≤ a 3 g ∧ a 0 g + a 3 g ≤ 668 ∧ a 1 g + a 3 g ≤ 668 ∧ a 2 g + a 4 g ≤ 668 ∧ 1 ≤ a 4 g ∧ (a 0 g = a 1 g ∨ a 0 g + a 3 g ≤ a 1 g ∨ a 1 g + a 3 g ≤ a 0 g)) ∧
      ∀ i r, i % K.wide = 0 → 1 ≤ r → r ≤ K.wide → i + r ≤ a 3 g → (r < K.wide → i + r = a 3 g) → i % per g + r ≤ per g ∧ (a 4 g = 1 → i % per g = 0) ∧
        (a 4 g ≠ 1 → a 2 g + i % per g = a 0 g + i ∨ a 0 g + a 3 g ≤ a 2 g ∨ a 2 g + a 4 g ≤ a 0 g) := by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := (cond k).1
    simp only [Trios.apart, Bool.or_eq_true, decide_eq_true_eq] at c5 c6
    refine ⟨⟨c1, c2, c3, c4, by omega, c5⟩, fun i r i0 r1 r2 r3 r4 => ?_⟩
    simp only [per]
    split
    · exact ⟨by omega, fun _ => i0, fun h => absurd ‹_› h⟩
    by_cases e : a 4 g = a 3 g
    · rw [e, Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨⟨p0, p1, p2⟩, p3⟩ : (0 < a 4 g ∧ a 4 g % K.wide = 0 ∧ a 3 g % a 4 g = 0) ∧ _ := ((c6.resolve_left ‹_›).resolve_left fun h => e h.1).imp_left (·.resolve_left e)
    have d1 := Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff (Nat.dvd_of_mod_eq_zero p1)).2 (Nat.dvd_of_mod_eq_zero i0))
    have := Nat.mod_lt i p0
    refine ⟨?_, fun h => absurd h ‹_›, fun _ => .inr p3⟩
    generalize i % a 4 g = t at *
    rcases hw with w | w <;> rw [w] at p1 d1 r2 <;> omega
  have spill {g x} (k : C g x) {i} (u : 36 ≤ i) (v : i < 186) : i ∈ x.2.written := Option.some.inj (cond k).2 ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_range'_1.2 ⟨u, v⟩))
  have spare {g x} (k : C g x) {i} (h : InEl K.limbs 674 6 i) : i ∈ x.2.written := by
    obtain ⟨j, hj, u, v⟩ := h
    exact Option.some.inj (cond k).2 ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i - (192 + 680 * j), by simp; omega, List.mem_map.2 ⟨j, List.mem_range.2 hj, by omega⟩⟩))
  have dest {g x} (k : C g x) {i} : InEl K.limbs (a 0 g + 2) (a 3 g) i → i ∈ x.2.written := lanes_mem (cl := fun _ => 17) (by rw [← Option.some.inj (cond k).2])
  have plus' {g x} (k : C g x) {j t} (hj : j < K.limbs) (ht : t < 3) : 4 * j + t ∈ x.2.written := Option.some.inj (cond k).2 ▸ List.mem_append_right _ (List.mem_flatMap.2
    ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem (a := t) (by simp; omega))), List.mem_map_of_mem (List.mem_range.2 hj)⟩)
  have beside {g x} (k : C g x) {i} (h : InEl K.limbs (a 1 g) (a 3 g + 4) i ∨ InEl K.limbs (a 2 g) (a 4 g + 4) i ∨ InEl K.limbs 672 (2 + 4) i) : x.2.Near i := by
    refine .inr (.inr (Option.some.inj (cond k).2 ▸ ?_))
    rcases h with h | h | h <;> obtain ⟨r, u, v⟩ := around_mem h <;> exact ⟨r, by simp [u], v⟩
  let add (mem : Mem) (w : W) (t : ℕ) := (List.range K.limbs).map fun j => word mem w (t + 4 * j)
  let R (g : Shown) (x : State × Task) (j : ℕ) (y : List W) := ∀ u v, V.Holds K.prime 16 (elem K.limbs x.1.mem g.w (a 1 g + j)) u → V.Holds K.prime 16 (elem K.limbs x.1.mem g.w (a 2 g + j % a 4 g)) v →
    (∀ t < 3, ∃ z, V.Holds K.prime 21 (add x.1.mem g.w t) z) → V.Holds K.prime 17 y (u * v)
  let Low (g : Shown) (x : State × Task) (s : State) (i : ℕ) := C g x ∧ Mid env p K.sve V g x s ∧ Keep K.limbs g.w (a 0 g) i 672 x.1.mem s.mem ∧ (∀ c < 36, word s.mem g.w c = word x.1.mem g.w c) ∧
    ∀ j < i, R g x j (elem K.limbs s.mem g.w (a 0 g + j))
  let Go (g : Shown) (x : State × Task) (s : State) (i : ℕ) := Low g x s i ∧ (a 4 g = 1 → ∀ j < 4, elem K.limbs s.mem g.w (672 + j) = elem K.limbs x.1.mem g.w (a 2 g))
  let Ends (g : Shown) (s : State) := word s.mem g.w 180 = addr g.w (b0 g) ∧ word s.mem g.w 181 = addr g.w (b0 g + per g)
  let Ready (g : Shown) (s : State) (i at' : ℕ) := s.rip = env.sym (.code at') ∧ s.reg (A64.xLoc 0) = addr g.w (a 0 g + i) ∧ s.reg (A64.xLoc 1) = addr g.w (a 1 g + i) ∧ s.reg (A64.xLoc 5) = .ofNat 64 (a 3 g - i)
  let Top (g : Shown) (x : State × Task) (s : State) (i : ℕ) := Go g x s i ∧ Ends g s ∧ Ready g s i (Kind.lab q 2) ∧ s.reg (A64.xLoc 2) = addr g.w (b0 g + i % per g)
  -- pieces without windows
  let Flat (S : Seg) := S.stride = 680 ∧ S.limbs = K.limbs ∧ S.wins = [] ∧ S.flats.all fun r => 36 ≤ r.1 && r.2.1 ≤ 186 && r.1 < r.2.1
  have flatFits {S : Seg} (o) (e : Flat S) : S.Fits o 190 V.size :=
    ⟨by rw [e.1, e.2.1]; show _ ≤ 6312; omega, fun r hr => by have := List.all_eq_true.1 e.2.2.2 r hr; simp at this; omega, e.2.2.1 ▸ nofun, e.2.2.1 ▸ nofun⟩
  have flatSees {S : Seg} {o st i} (e : Flat S) (v : S.Sees o st i) : 36 ≤ i ∧ i < 186 := by
    rcases v with ⟨r, hr, -, u, v⟩ | ⟨v, hv, -⟩
    · have := List.all_eq_true.1 e.2.2.2 r hr; simp at this; omega
    · rw [e.2.2.1] at hv; cases hv
  have flatSeen {S : Seg} {g x o e} (k : C g x) (f : Flat S) (h : S.Touch env p (g.at V.size o) e) : Seen env p (abi K.sve) g x e := touches h fun _ _ v => .inl (.inl (spill k (flatSees f v).1 (flatSees f v).2))
  have flatEl {S : Seg} {g x s s' o} (f : Flat S) (d : Mid env p K.sve V g x s) (A : S.After env (meaning table) (g.at V.size o) s s') {e} (he : e < 680) : elem K.limbs s'.mem g.w e = elem K.limbs s.mem g.w e :=
    elem_keep (z := g.at V.size o) d.ok (flatFits o f) A rfl L9 he fun _ _ v => by have := flatSees f v; omega
  have flatLow {S : Seg} {g x s s' o i} (f : Flat S) (G : Low g x s i) (hi : i ≤ a 3 g) (A : S.After env (meaning table) (g.at V.size o) s s') (n : S.saves = false) (kp : ∀ l ∈ framed, l ∈ S.kept) (l : Kind.w3 ∈ S.left) : Low g x s' i := by
    obtain ⟨k, d, k1, k2, k3⟩ := G
    have := (facts k).1
    refine ⟨k, d.next (flatFits o f) A n kp l (List.all_eq_true.2 fun r hr => by have := List.all_eq_true.1 f.2.2.2 r hr; simp at this ⊢; omega) fun _ v => spill k (flatSees f v).1 (flatSees f v).2,
      fun e he b => (flatEl f d A (by omega)).trans (k1 e he b), fun c hc => (word_spared (z := g.at V.size o) d.ok (flatFits o f) A (show c < 6312 by omega) fun v => by have := flatSees f v; omega).trans (k2 c hc), fun j hj => ?_⟩
    rw [flatEl f d A (by omega)]; exact k3 j hj
  have flatGo {S : Seg} {g x s s' o i} (f : Flat S) (G : Go g x s i) (hi : i ≤ a 3 g) (A : S.After env (meaning table) (g.at V.size o) s s') (n : S.saves = false) (kp : ∀ l ∈ framed, l ∈ S.kept) (l : Kind.w3 ∈ S.left) : Go g x s' i :=
    ⟨flatLow f G.1 hi A n kp l, fun e j hj => (flatEl f G.1.2.1 A (by omega)).trans (G.2 e j hj)⟩
  have start {S : Seg} {g x s} {o : ℕ → ℕ} (d : Mid env p K.sve V g x s) (e : S.below = 3 ∧ S.stack = 1) : (g.at V.size o).room.Ok env p s.mem ∧ (g.at V.size o).sp.toNat % 16 = 0 ∧ S.below = (g.at V.size o).below ∧ S.stack ≤ (g.at V.size o).stack :=
    ⟨d.ok, d.aligned, e.1, e.2 ▸ Nat.le_add_left 1 _⟩
  have three {g x s} (d : Mid env p K.sve V g x s) : s.reg (A64.xLoc 3) = g.w + 0 := d.space.trans (BitVec.add_zero _).symm
  have first {l : List W} {v k} (e : v :: l = k) : v = k.getD 0 0 := by subst e; rfl
  -- a turn
  let y (g : Shown × ℕ) (b : ℕ) := if b = 0 then a 0 g.1 + g.2 else if b = 1 then a 1 g.1 + g.2 else b0 g.1 + g.2 % per g.1
  let z (g : Shown × ℕ) := g.1.at V.size (place (y g))
  let Turn (r : ℕ) (g : Shown × ℕ) := g.2 % K.wide = 0 ∧ g.2 + r ≤ a 3 g.1 ∧ (r < K.wide → g.2 + r = a 3 g.1)
  have ptr (g : Shown × ℕ) (b : ℕ) (hb : b ≤ 2) (k j : ℕ) (e : k = 16 + 8 * j) : addr g.1.w (y g b + j) = g.1.w + .ofNat 64 (8 * place (y g) b) + .ofNat 64 k := addr_plus _ (by simp only [place, if_neg (show b ≠ 3 by omega)]; omega)
  have turn (r) (r1 : 1 ≤ r) (r2 : r ≤ K.wide) : Walk env (fun g : Shown × ℕ => Seen env p (abi K.sve) g.1) (fun g x s => Turn r g ∧ Top g.1 x s g.2) fun g x s => Turn r g ∧ Go g.1 x s (g.2 + r) ∧ Ends g.1 s ∧
      s.rip = env.sym (.code (Kind.backOf q r)) ∧ word s.mem g.1.w 182 = .ofNat 64 (a 3 g.1 - g.2) - .ofNat 64 (Kind.early r) ∧ (r ≠ 1 → ∀ b ≤ 2, s.reg (A64.xLoc b) = addr g.1.w (y g b)) := by
    obtain ⟨ctl, rule, ch⟩ := hr (K.choose q r, _) (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_range'_1.2 ⟨r1, by omega⟩, .head _⟩))
    let back : W := if r = 1 then 16 else 0
    have fl : Flat { K.choose q r with control := ctl } := ⟨rfl, rfl, rfl, rfl⟩
    have spec {g : Shown × ℕ} {x} (t : Turn r g) (k : C g.1 x) := Rule.spec rule (r := a 3 g.1 - g.2) (show r ≤ _ by have := t.2.1; omega)
      (show _ ≤ if r = K.wide then 680 else r by have := t.2.2; have := (facts k).1; split <;> omega) (x := [.ofNat 64 (a 3 g.1 - g.2)]) (BitVec.sub_zero _).symm
    refine Walk.trans (Q := fun g x s => Turn r g ∧ Go g.1 x s g.2 ∧ Ends g.1 s ∧ s.rip = env.sym (.code (Kind.backOf q r - 3)) ∧ s.reg (A64.xLoc 5) = .ofNat 64 (a 3 g.1 - g.2) - .ofNat 64 (Kind.early r) ∧
        (z g).Is env [] (if r = 1 then .ptr 5 0 else .ptr 2 16) (s.reg (A64.xLoc 0)) ∧ (z g).Is env [] (if r = 1 then .ptr 2 16 else if r = 2 then .ptr 5 0 else .ptr 2 32) (s.reg (A64.xLoc 4)) ∧
        s.reg (A64.xLoc 1) = addr g.1.w (y g 1) - back ∧ s.reg (A64.xLoc 2) = addr g.1.w (y g 2) - back)
      (ch.walk hl hF z (fun g => [.ofNat 64 (a 3 g.1 - g.2)]) 190 ?_ ?_) (Walk.cases (fun g => [sideOf (Kind.mulPass r []) (y g 0) (y g 1), sideOf (Kind.mulPass r []) (y g 0) (y g 2)]) fun l => ?_)
    · rintro g x s ⟨t, G, -, ⟨rip, r0, r1, r5⟩, r2⟩
      refine ⟨start G.1.2.1 ⟨rfl, rfl⟩, flatFits _ fl, rip, ?_, congrArg ([·]) r5, (spec t G.1.1).1, fun _ => flatSeen G.1.1 fl⟩
      simp only [Kind.choose, List.forall_mem_cons]
      exact ⟨three G.1.2.1, r0.trans (ptr g 0 (by decide) 16 0 rfl), r1.trans (ptr g 1 (by decide) 16 0 rfl), r2.trans (ptr g 2 (by decide) 16 0 rfl), nofun⟩
    · rintro g x s s' ⟨t, G, en, ⟨rip, r0, r1, r5⟩, r2⟩ A
      have o : [s'.reg (A64.xLoc 5)] = ((total ctl).fn 0 [s.reg (A64.xLoc 5)]).take 1 := A.outs
      have lf := (List.forall_mem_cons.1 A.left).2
      have far : g.1.w + 6944 = g.1.w + .ofNat 64 (8 * 868) + 0 := (BitVec.add_zero _).symm
      refine ⟨t, flatGo fl G (by have := t.2.1; omega) A rfl (fun _ h => h) (.head _), ⟨(flat_spared (z := z g) G.1.2.1.ok (flatFits _ fl) A (by decide) rfl).trans en.1, (flat_spared (z := z g) G.1.2.1.ok (flatFits _ fl) A (by decide) rfl).trans en.2⟩,
        A.rip, (first o).trans ((take_one _).trans (r5 ▸ (spec t G.1.1).2.1 nofun)), ?_⟩
      by_cases e : r = 1
      · simp only [Kind.choose, e, if_true, List.forall_mem_cons, back] at lf ⊢
        exact ⟨lf.1.trans far, lf.2.1, lf.2.2.1.trans (addr_back ..), lf.2.2.2.1.trans (addr_back ..)⟩
      · simp only [Kind.choose, e, if_false, List.forall_mem_cons, back, minus_zero] at lf ⊢
        refine ⟨lf.1, ?_, lf.2.2.1.trans (ptr g 1 (by decide) 16 0 rfl).symm, lf.2.2.2.1.trans (ptr g 2 (by decide) 16 0 rfl).symm⟩
        have := lf.2.1
        split at this <;> simp only [*, if_true, if_false]
        exacts [this.trans far, this]
    have sd {g : Shown × ℕ} {x} (t : Turn r g) (k : C g.1 x) (b) (hb : b = 1 ∨ b = 2) : (y g b = a 0 g.1 + g.2 ∨ a 0 g.1 + a 3 g.1 ≤ y g b ∨ y g b + r ≤ a 0 g.1) ∧
        (∀ i, InEl K.limbs (y g b + (Kind.mulPass r l).lo) (Kind.mulPass r l).len i → x.2.Near i) ∧ y g b + (Kind.mulPass r l).lo + (Kind.mulPass r l).len ≤ 678 := by
      obtain ⟨f1, f2⟩ := facts k
      obtain ⟨f2, f3, f4⟩ := f2 g.2 r t.1 r1 r2 t.2.1 t.2.2
      have t1 := t.2.1; have t2 := t.2.2
      have ll : (Kind.mulPass r l).lo + (Kind.mulPass r l).len ≤ r + 3 ∧ (Kind.mulPass r l).lo + (Kind.mulPass r l).len ≤ 6 := by simp only [Kind.mulPass]; split <;> omega
      rcases hb with rfl | rfl
      · simp only [y, Nat.one_ne_zero, if_false, if_true]
        exact ⟨by omega, fun i h => beside k (.inl (h.mono (by omega) (by omega))), by omega⟩
      · simp only [y, b0, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, if_false]
        split
        · rw [f3 ‹_›]; exact ⟨by omega, fun i h => beside k (.inr (.inr (h.mono (by omega) (by omega)))), by omega⟩
        · have := f4 ‹_›
          simp only [per, if_neg ‹_›] at *
          exact ⟨by omega, fun i h => beside k (.inr (.inl (h.mono (by omega) (by omega)))), by omega⟩
    have nr {g : Shown × ℕ} {x} (t : Turn r g) (k : C g.1 x) (b) (hb : b = 1 ∨ b = 2) := near_mem (l := []) ⟨r1, by omega⟩ t.2.1 (fun h => t.2.2 (by omega)) (sd t k b hb).1
    by_cases ex : ∃ g x, Turn r g ∧ C g.1 x ∧ [sideOf (Kind.mulPass r []) (y g 0) (y g 1), sideOf (Kind.mulPass r []) (y g 0) (y g 2)] = l; swap
    · exact Walk.never fun g x s h => ex ⟨_, _, h.2.1, h.2.2.1.1.1, h.1⟩
    obtain ⟨g0, x0, t0, k0, e0⟩ := ex
    have mu : (K.multiply q r l).Passes p table := e0 ▸ hm (r, [_, _]) (List.mem_flatMap.2 ⟨r, List.mem_range'_1.2 ⟨r1, by omega⟩,
      List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, (nr t0 k0 1 (.inl rfl)).1, List.mem_map_of_mem (nr t0 k0 2 (.inr rfl)).1⟩)⟩)
    clear t0 k0 e0
    have good {g : Shown × ℕ} {x} (e : [sideOf (Kind.mulPass r []) (y g 0) (y g 1), sideOf (Kind.mulPass r []) (y g 0) (y g 2)] = l) (t : Turn r g) (k : C g.1 x) : (Kind.mulPass r l).Good (y g) := by
      have := (facts k).1; have := t.2.1
      refine ⟨⟨r1, show a 0 g.1 + g.2 + r ≤ _ by omega, show 0 < max r 3 by omega, show 3 - r ≤ 2 by omega⟩, ?_⟩
      have bd (b hb) : y g b + (Kind.mulPass r l).lo + (Kind.mulPass r l).len ≤ if (Kind.mulPass r l).spare = 0 then 680 else 678 := (sd t k b hb).2.2.trans (by split <;> omega)
      subst e
      exact List.forall_mem_cons.2 ⟨⟨Nat.le_succ 1, bd 1 (.inl rfl), rfl, (nr t k 1 (.inl rfl)).2⟩, List.forall_mem_singleton.2 ⟨le_rfl, bd 2 (.inr rfl), rfl, (nr t k 2 (.inr rfl)).2⟩⟩
    have m1 {u v} (e : [u, v] = l) : (u, 1) ∈ (Kind.mulPass r l).sides.zipIdx 1 := by subst e; exact .head _
    have m2 {u v} (e : [u, v] = l) : (v, 1 + 1) ∈ (Kind.mulPass r l).sides.zipIdx 1 := by subst e; exact .tail _ (.head _)
    have flats {u} (h : u ∈ (K.multiply q r l).flats) : (36 ≤ u.1 ∧ u.2.1 ≤ 180 ∨ 182 ≤ u.1 ∧ u.2.1 ≤ 186) ∧ u.1 < u.2.1 ∨ u.2.2 = false ∧ (u.1 = 186 ∧ u.2.1 = 187 ∨ ∃ j < K.limbs, u.1 = 4 * j ∧ u.2.1 = 4 * j + 3) := by
      rcases List.mem_append.1 h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp
      · split at h
        · cases h
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h; exact .inr ⟨rfl, .inr ⟨j, List.mem_range.1 hj, rfl, rfl⟩⟩
    have fits {g : Shown × ℕ} (gd : (Kind.mulPass r l).Good (y g)) : (K.multiply q r l).Fits (place (y g)) 190 V.size :=
      gd.fits rfl ⟨rfl, L9⟩ fun u hu => by rcases flats hu with h | ⟨-, h | ⟨j, _, h⟩⟩ <;> omega
    have sees {g : Shown × ℕ} {x st i} (e : [sideOf (Kind.mulPass r []) (y g 0) (y g 1), sideOf (Kind.mulPass r []) (y g 0) (y g 2)] = l) (t : Turn r g) (k : C g.1 x) (v : (K.multiply q r l).Sees (place (y g)) st i) :
        (i ∈ x.2.written ∧ 36 ≤ i ∧ i ≠ 180 ∧ i ≠ 181) ∨ st = false ∧ (x.2.Near i ∨ i = 186) := by
      have := t.2.1
      rcases (good e t k).sees (S := K.multiply q r l) rfl rfl v with ⟨u, hu, w, b1, b2⟩ | h | h | ⟨st, u, hu, h⟩
      · rcases flats hu with h | ⟨n, h | ⟨j, hj, h⟩⟩
        · exact .inl ⟨spill k (by omega) (by omega), by omega⟩
        · exact .inr ⟨by simpa [n] using w, .inr (by omega)⟩
        · exact .inr ⟨by simpa [n] using w, .inl (.inl ((show 4 * j + (i - 4 * j) = i by omega) ▸ plus' k hj (by omega)))⟩
      · exact .inl ⟨dest k (h.mono (show _ ≤ a 0 g.1 + g.2 + 2 by omega) (show a 0 g.1 + g.2 + 2 + r ≤ _ by omega)), let ⟨_, _, h, _⟩ := h; by omega⟩
      · exact .inl ⟨spare k (h.mono (by omega) (show 678 + (3 - r) ≤ _ by omega)), let ⟨_, _, h, _⟩ := h; by omega⟩
      · subst e
        rcases hu with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
        exacts [.inr ⟨st, .inl ((sd t k 1 (.inl rfl)).2.1 _ h)⟩, .inr ⟨st, .inl ((sd t k 2 (.inr rfl)).2.1 _ h)⟩]
    refine mu.walk hl hF z (fun _ => []) 190 ?_ ?_
    · rintro g x s ⟨e, t, G, -, rip, -, r0, r4, p1, p2⟩
      have gd := good e t G.1.1
      refine ⟨start G.1.2.1 ⟨rfl, rfl⟩, fits gd, rip, ?_, rfl, nofun, fun _ h => touches h fun _ _ v => ?_⟩
      · have u1 := gd.pointer (env := env) (z := z g) rfl (m1 e) back []
        have u2 := gd.pointer (env := env) (z := z g) rfl (m2 e) back []
        subst e
        simp only [Kind.multiply, Pass.ptrs, Kind.mulPass, List.zipIdx, List.map, List.forall_mem_cons]
        exact ⟨three G.1.2.1, G.1.2.1.flag, r4, r0, (congrArg ((z g).Is env [] _) p1).mpr u1, (congrArg ((z g).Is env [] _) p2).mpr u2, nofun⟩
      · rcases sees e t G.1.1 v with h | ⟨h, u | u⟩
        exacts [.inl (.inl h.1), .inl u, .inr ⟨h, u⟩]
    · rintro g x s s' ⟨e, t, ⟨⟨k, d, k1, k2, k3⟩, k4⟩, en, rip, r5, r0, r4, p1, p2⟩ A
      have gd := good e t k; have f := fits gd
      obtain ⟨f1, f2⟩ := facts k
      obtain ⟨f2, f3, f4⟩ := f2 g.2 r t.1 r1 r2 t.2.1 t.2.2
      have t1 := t.2.1
      have wr {i} (v : (K.multiply q r l).Sees (place (y g)) true i) := (sees e t k v).resolve_right (by simp)
      have kp {j} (u : j < 676) (b : j < a 0 g.1 + g.2 ∨ a 0 g.1 + g.2 + r ≤ j) : elem K.limbs s'.mem g.1.w j = elem K.limbs s.mem g.1.w j :=
        gd.keep (z := z g) rfl ⟨rfl, L9⟩ rfl d.ok f A rfl (e := j) (by split <;> omega) b
      have wd {i} (u : i < 36 ∨ i = 180 ∨ i = 181) : word s'.mem g.1.w i = word s.mem g.1.w i := word_spared (z := z g) d.ok f A (show i < 6312 by omega) fun v => by have := wr v; omega
      refine ⟨t, ⟨⟨k, d.next f A rfl (fun _ h => h) (.head _) (List.all_eq_true.2 fun u hu => by rcases flats hu with h | ⟨h, -⟩ <;> simp [*]; omega) fun _ v => (wr v).1,
        fun j u b => (kp (by omega) (by omega)).trans (k1 j u (by omega)), fun c hc => (wd (.inl hc)).trans (k2 c hc), fun j hj => ?_⟩, fun o j hj => (kp (by omega) (by omega)).trans (k4 o j hj)⟩,
        ⟨(wd (by omega)).trans en.1, (wd (by omega)).trans en.2⟩, A.rip, (A.left _ (.tail _ (.head _))).trans r5, fun n1 b hb => ?_⟩
      · by_cases lt : j < g.2
        · rw [kp (j := a 0 g.1 + j) (by omega) (by omega)]; exact k3 j lt
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
        have hj : j < r := by omega
        intro u v hu hv hz
        have pc := A.pieces _ (List.mem_map_of_mem (List.mem_range.2 hj))
        have s1 := gd.source (S := K.multiply q r l) (z := z g) (s := s) rfl rfl (m1 e) j
        have s2 := gd.source (S := K.multiply q r l) (z := z g) (s := s) rfl rfl (m2 e) j
        have e1 : elem K.limbs s.mem g.1.w (y g 1 + j) = elem K.limbs x.1.mem g.1.w (a 1 g.1 + (g.2 + j)) := (congrArg _ (Nat.add_assoc ..)).trans (k1 _ (by omega) (by omega))
        have e2 : elem K.limbs s.mem g.1.w (y g 2 + j) = elem K.limbs x.1.mem g.1.w (a 2 g.1 + (g.2 + j) % a 4 g.1) := by
          show elem _ _ _ (b0 g.1 + g.2 % per g.1 + j) = _
          by_cases o : a 4 g.1 = 1
          · rw [f3 o, o, Nat.mod_one, show b0 g.1 = 672 from if_pos o]; exact k4 o j (by omega)
          · have := f4 o
            simp only [b0, per, if_neg o] at f2 this ⊢
            rw [mod_less (by omega), Nat.add_assoc]; exact k1 _ (by omega) (by omega)
        replace s1 := s1.trans e1; replace s2 := s2.trans e2
        rw [places_elem (i := a 0 g.1 + (g.2 + j)) rfl (by simp only [z, Shown.at, place, y]; simp; omega)] at pc
        have mp := maps (Kind.lane r j) (by simp only [Kind.lane, Kind.laneIds]; split_ifs <;> simp <;> omega)
        generalize sideOf (Kind.mulPass r []) (y g 0) (y g 1) = sa at e s1; generalize sideOf (Kind.mulPass r []) (y g 0) (y g 2) = sb at e s2
        subst e
        simp only [Pass.ins, Kind.mulPass, List.zipIdx, List.map, List.cons_append, List.nil_append, List.flatMap_cons] at pc
        rw [s1, s2] at pc
        by_cases four : r = 4
        · rw [runClasses, if_neg (by simp [Kind.lane, four])] at mp
          have := mp.two (u := (_, u)) (v := (_, v)) hu hv (pc.trans (by rw [if_pos four]; rfl))
          rwa [runFormula, if_pos (by simp only [Kind.lane, if_pos four]; omega)] at this
        · have l3 : Kind.lane r j < 3 := by simp only [Kind.lane]; split_ifs <;> omega
          obtain ⟨zz, hz⟩ := hz _ l3
          rw [runClasses, if_pos l3] at mp
          have s3 : ((K.multiply q r [sa, sb]).places (.flat (Kind.lane r j) 4)).map ((z g).get s) = add x.1.mem g.1.w (Kind.lane r j) := by
            simp only [Seg.places, List.map_map, add]
            exact List.map_congr_left fun i hi => k2 _ (by have : i < K.limbs := List.mem_range.1 hi; omega)
          exact mp.three (u := (_, u)) (v := (_, v)) (w := (_, zz)) hu hv hz (pc.trans (by rw [if_neg four, List.flatMap_cons, s3]; rfl))
      · have lf := (List.forall_mem_cons.1 (List.forall_mem_cons.1 A.left).2).2
        have u1 := gd.pointer (env := env) (z := z g) rfl (m1 e) 0 []
        have u2 := gd.pointer (env := env) (z := z g) rfl (m2 e) 0 []
        generalize sideOf (Kind.mulPass r []) (y g 0) (y g 1) = sa at e u1; generalize sideOf (Kind.mulPass r []) (y g 0) (y g 2) = sb at e u2
        subst e
        simp only [Kind.multiply, Pass.ptrs, Kind.mulPass, List.zipIdx, List.map, List.forall_mem_cons, if_neg n1] at lf
        match b, hb with
        | 0, _ => exact lf.1.trans (ptr g 0 (by decide) 16 0 rfl).symm
        | 1, _ => exact (is_eq lf.2.1 u1 (by cases sa <;> rfl)).trans (BitVec.sub_zero _)
        | 2, _ => exact (is_eq lf.2.2.1 u2 (by cases sb <;> rfl)).trans (BitVec.sub_zero _)
  have loopA {t n} (h : t < (n - 1) / K.wide) : K.wide * t % K.wide = 0 ∧ K.wide * t + K.wide < n := by rcases hw with w | w <;> rw [w] at h ⊢ <;> omega
  have loopB {n} (h : 1 ≤ n) : K.wide * ((n - 1) / K.wide) % K.wide = 0 ∧ K.wide * ((n - 1) / K.wide) < n ∧ n ≤ K.wide * ((n - 1) / K.wide) + K.wide := by rcases hw with w | w <;> rw [w] at * <;> omega
  have ew : Kind.early K.wide < K.wide := by unfold Kind.early; split <;> omega
  obtain ⟨c1, u1, b1⟩ := hr _ (List.mem_append_left _ (.head _))
  obtain ⟨c2, u2, b2⟩ := hr _ (List.mem_append_left _ (.tail _ (.head _)))
  obtain ⟨c3, u3, b3⟩ := hr _ (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
  let zs (g : Shown) := g.at V.size fun b => if b = 0 then 192 + a 2 g else 864
  let Before (g : Shown) (x : State × Task) (s : State) := Go g x s 0 ∧ Ready g s 0 (Kind.lab q 1) ∧ s.reg (A64.xLoc 2) = addr g.w (b0 g) ∧ s.reg (A64.xLoc 6) = .ofNat 64 (per g)
  have ready {S : Seg} {g s s' o i j} (r : Ready g s 0 i) (A : S.After env (meaning table) (g.at V.size o) s s') (e : S.exit = .code j) (kp : ∀ l ∈ [0, 1, 5].map A64.xLoc, l ∈ S.kept) : Ready g s' 0 j :=
    ⟨by have := A.rip; rwa [e] at this, (A.kept _ (kp _ (by decide))).trans r.2.1, (A.kept _ (kp _ (by decide))).trans r.2.2.1, (A.kept _ (kp _ (by decide))).trans r.2.2.2⟩
  have k015 : ∀ l ∈ [0, 1, 5].map A64.xLoc, l ∈ [0, 1, 2, 5].map A64.xLoc ++ framed := by decide
  have k2 : A64.xLoc 2 ∈ [0, 1, 2, 5].map A64.xLoc ++ framed := by decide
  refine performs_of rfl lab (Walk.trans (Q := fun g x s => Low g x s 0 ∧ Ready g s 0 (Kind.lab q 0 - 6) ∧ s.reg (A64.xLoc 2) = addr g.w (a 2 g) ∧ s.reg (A64.xLoc 6) = .ofNat 64 (a 4 g))
    ((head hl hF h0 (show _ ≤ 6312 by omega) (fun g x k => by rw [(task k).1]; rfl) ⟨rfl, rfl, rfl, rfl⟩).mono (fun _ _ _ k => k) ?_)
    (Walk.trans (Q := Before) (Walk.cases (fun g => decide (a 4 g = 1)) fun one => ?_)
    (Walk.trans (Q := fun g x s => Top g x s (K.wide * 0)) (h3.walk hl hF zs (fun g => [addr g.w (b0 g), .ofNat 64 (per g)]) 190 ?_ ?_)
    (Walk.trans (Walk.loop (I := fun t g x s => Top g x s (K.wide * t)) (fun g => (a 3 g - 1) / K.wide) ?_)
      (Walk.cases (fun g => a 3 g - K.wide * ((a 3 g - 1) / K.wide)) fun r => ?_)))))
  · rintro g x s ⟨k, d, rip, o, e⟩
    rw [(task k).1] at o
    have o : [s.reg (A64.xLoc 3), s.reg (A64.xLoc 0), s.reg (A64.xLoc 1), s.reg (A64.xLoc 2), s.reg (A64.xLoc 5), s.reg (A64.xLoc 6)] =
      [g.w, g.w + 1536 + Op.eval .shl (.ofNat 64 (a 0 g)) 3 0, g.w + 1536 + Op.eval .shl (.ofNat 64 (a 1 g)) 3 0, g.w + 1536 + Op.eval .shl (.ofNat 64 (a 2 g)) 3 0, .ofNat 64 (a 3 g), .ofNat 64 (a 4 g)] := o
    simp only [pointers_at, List.cons.injEq] at o
    exact ⟨⟨k, d, fun j hj _ => List.map_congr_left fun i hi => e _ (by have := List.mem_range.1 hi; show _ < 6312; omega), fun c hc => e c (show _ < 6312 by omega), nofun⟩, ⟨rip, o.2.1, o.2.2.1, o.2.2.2.2.1⟩, o.2.2.2.1, o.2.2.2.2.2.1⟩
  · cases one
    · have fl : Flat { K.branch q false with control := c2 } := ⟨rfl, rfl, rfl, rfl⟩
      have spec {g x} (k : C g x) (e : decide (a 4 g = 1) = false) := Rule.spec u2 (r := a 4 g) (show 2 ≤ _ by have := (facts k).1; have := of_decide_eq_false e; omega) (show _ ≤ 680 by have := (facts k).1; omega)
        (x := [.ofNat 64 (a 4 g)]) (BitVec.sub_zero _).symm
      refine b2.walk hl hF zs (fun g => [.ofNat 64 (a 4 g)]) 190 ?_ ?_
      · rintro g x s ⟨e, G, r, r2, r6⟩
        exact ⟨start G.2.1 ⟨rfl, rfl⟩, flatFits _ fl, r.1, List.forall_mem_singleton.2 (three G.2.1), congrArg ([·]) r6, (spec G.1 e).1, fun _ => flatSeen G.1 fl⟩
      · rintro g x s s' ⟨e, G, r, r2, r6⟩ A
        have o : [s'.reg (A64.xLoc 6)] = ((total c2).fn 0 [s.reg (A64.xLoc 6)]).take 1 := A.outs
        have n := of_decide_eq_false e
        exact ⟨⟨flatLow fl G (Nat.zero_le _) A rfl (fun _ h => List.mem_append_right _ h) (.head _), fun h => absurd h n⟩, ready r A rfl k015, (A.kept _ k2).trans (r2.trans (by simp only [b0, if_neg n])),
          (first o).trans ((take_one _).trans (.trans (by rw [r6]) (((spec G.1 e).2.1 nofun).trans (by simp only [per, if_neg n]; exact BitVec.sub_zero _))))⟩
    · have fl : Flat { K.branch q true with control := c1 } := ⟨rfl, rfl, rfl, rfl⟩
      have f1 : Flat (K.spreadStart q) := ⟨rfl, rfl, rfl, rfl⟩
      have bp (g : Shown) : addr g.w (a 2 g) = g.w + .ofNat 64 (8 * (192 + a 2 g)) + 0 := (BitVec.add_zero _).symm
      have fits {g x} (k : C g x) : (K.spread q).Fits (zs g).o 190 V.size := by
        have := (facts k).1
        refine ⟨show 190 + 680 * K.limbs ≤ 6312 by omega, nofun, ?_, ?_⟩ <;> simp [Kind.spread, Kind.seg, zs, Shown.at] <;> omega
      have sees {g x st i} (k : C g x) (v : (K.spread q).Sees (zs g).o st i) : InEl K.limbs 674 4 i ∨ st = false ∧ InEl K.limbs (a 2 g + 2) 1 i := by
        rcases v with ⟨_, h, _⟩ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩, w, j, hj, u, v⟩
        · cases h
        · change 192 + a 2 g + 680 * j + 0 ≤ _ at u; change _ < 192 + a 2 g + 680 * j + 1 at v
          exact .inr ⟨by simpa using w, j, hj, by omega, by omega⟩
        · change 864 + 680 * j + 0 ≤ _ at u; change _ < 864 + 680 * j + 4 at v
          exact .inl ⟨j, hj, by omega, by omega⟩
      refine Walk.trans (Q := fun g x s => a 4 g = 1 ∧ Low g x s 0 ∧ Ready g s 0 (Kind.lab q 0 - 4) ∧ s.reg (A64.xLoc 2) = addr g.w (a 2 g)) (b1.walk hl hF zs (fun g => [.ofNat 64 1]) 190 ?_ ?_)
        (Walk.trans (Q := fun g x s => a 4 g = 1 ∧ Low g x s 0 ∧ Ready g s 0 (Kind.lab q 0) ∧ ∀ e ∈ (K.spread q).given, (zs g).Is env [] e.2 ((zs g).get s e.1))
          (h1.walk hl hF zs (fun _ => []) 190 ?_ ?_) (h2.walk hl hF zs (fun _ => []) 190 ?_ ?_))
      · rintro g x s ⟨e, G, r, r2, r6⟩
        exact ⟨start G.2.1 ⟨rfl, rfl⟩, flatFits _ fl, r.1, List.forall_mem_singleton.2 (three G.2.1), congrArg ([·]) (of_decide_eq_true e ▸ r6),
          (Rule.spec u1 (r := 1) le_rfl le_rfl (x := [.ofNat 64 1]) (BitVec.sub_zero _).symm).1, fun _ => flatSeen G.1 fl⟩
      · rintro g x s s' ⟨e, G, r, r2, r6⟩ A
        exact ⟨of_decide_eq_true e, flatLow fl G (Nat.zero_le _) A rfl (fun _ h => List.mem_append_right _ h) (.head _), ready r A rfl k015, (A.kept _ k2).trans r2⟩
      · rintro g x s ⟨e, G, r, r2⟩
        exact ⟨start G.2.1 ⟨rfl, rfl⟩, flatFits _ f1, r.1, List.forall_mem_cons.2 ⟨three G.2.1, List.forall_mem_singleton.2 (r2.trans (bp g))⟩, rfl, nofun, fun _ => flatSeen G.1 f1⟩
      · rintro g x s s' ⟨e, G, r, r2⟩ A
        have lf := A.left
        simp only [Kind.spreadStart, List.forall_mem_cons] at lf
        refine ⟨e, flatLow f1 G (Nat.zero_le _) A rfl (fun _ h => List.mem_append_right _ h) (.head _), ready r A rfl (fun _ h => List.mem_append_left _ h), ?_⟩
        simp only [Kind.spread, List.forall_mem_cons]
        exact ⟨lf.1, lf.2.1, lf.2.2.1.trans (BitVec.add_zero _).symm, lf.2.2.2.1, nofun⟩
      · rintro g x s ⟨e, G, r, gv⟩
        exact ⟨start G.2.1 ⟨rfl, rfl⟩, fits G.1, r.1, gv, rfl, nofun, fun _ h => touches h fun _ _ v => .inl ((sees G.1 v).elim (fun h => .inl (spare G.1 (h.mono le_rfl (by omega)))) fun h => beside G.1 (.inr (.inl (h.2.mono (by omega) (by omega)))))⟩
      · rintro g x s s' ⟨e, ⟨k, d, k1, k2, k3⟩, r, -⟩ A
        have := (facts k).1
        have wr {i} (v : (K.spread q).Sees (zs g).o true i) := (sees k v).resolve_right (by simp)
        have lf := A.left
        simp only [Kind.spread, List.forall_mem_cons] at lf
        refine ⟨⟨⟨k, d.next (fits k) A rfl (fun _ h => List.mem_append_right _ h) (.head _) rfl fun _ v => spare k ((wr v).mono le_rfl (by omega)),
          fun j u b => (elem_keep (z := zs g) d.ok (fits k) A rfl L9 (by omega) fun _ _ v => let ⟨_, _, _, _⟩ := wr v; by omega).trans (k1 j u b),
          fun c hc => (word_spared (z := zs g) d.ok (fits k) A (show c < 6312 by omega) fun v => let ⟨_, _, _, _⟩ := wr v; by omega).trans (k2 c hc), nofun⟩, fun _ j hj => ?_⟩,
          ready r A rfl (fun _ h => List.mem_append_left _ h), lf.2.1.trans (by simp only [b0, if_pos e]; rfl), lf.2.2.1.trans (by simp only [per, if_pos e])⟩
        have pc := A.pieces ⟨7, [.plane 0 0], .plane 1 j⟩ (List.mem_map_of_mem (f := fun j => (⟨7, [.plane 0 0], .plane 1 j⟩ : Piece)) (List.mem_range.2 hj))
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at pc
        rw [places_elem (b := 0) (j := 0) (i := a 2 g) rfl rfl, places_elem (b := 1) (i := 672 + j) rfl (by show 864 + j = _; omega)] at pc
        exact pc.trans ((copy_fn lanes.copies (by simp [elem, Kind.spread, Kind.seg])).trans (k1 _ (by omega) (by omega)))
  · rintro g x s ⟨G, r, r2, r6⟩
    have fl : Flat (K.periodic q) := ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨start G.1.2.1 ⟨rfl, rfl⟩, flatFits _ fl, r.1, List.forall_mem_singleton.2 (three G.1.2.1), congrArg₂ ([·, ·]) r2 r6, nofun, fun _ => flatSeen G.1.1 fl⟩
  · rintro g x s s' ⟨G, r, r2, r6⟩ A
    have fl : Flat (K.periodic q) := ⟨rfl, rfl, rfl, rfl⟩
    have o : [s'.reg (A64.xLoc 2), word s'.mem g.w 180, word s'.mem g.w 181] = [s.reg (A64.xLoc 2), s.reg (A64.xLoc 2), s.reg (A64.xLoc 2) + Op.eval .shl (s.reg (A64.xLoc 6)) 3 0] := A.outs
    simp only [r2, r6, shl3, List.cons.injEq] at o
    exact ⟨flatGo fl G (Nat.zero_le _) A rfl (fun _ h => List.mem_append_right _ h) (.head _), ⟨o.2.1, o.2.2.1.trans ((plus ..).trans (congrArg (g.w + .ofNat 64 ·) (by omega)))⟩,
      ready r A rfl (fun _ h => List.mem_append_left _ h), o.1.trans (by rw [Nat.mul_zero, Nat.zero_mod]; rfl)⟩
  · let π (g : Shown × ℕ) := (g.1, K.wide * g.2)
    have fl : Flat { K.again q with control := c3 } := ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨T, tn⟩ := (turn K.wide (by omega) le_rfl).comap π
    have spec {g : Shown × ℕ} {x} (k : C g.1 x) (t : g.2 < (a 3 g.1 - 1) / K.wide) (l) := Rule.spec u3 (r := a 3 g.1 - K.wide * g.2 - Kind.early K.wide) (show K.wide - Kind.early K.wide + 1 ≤ _ by have := loopA t; omega)
      (show _ ≤ 680 by have := (facts k).1; omega) (x := .ofNat 64 (a 3 g.1 - K.wide * g.2 - Kind.early K.wide) :: l) (BitVec.sub_zero _).symm
    refine Walk.trans (Q := fun g x s => g.2 < (a 3 g.1 - 1) / K.wide ∧ _) ⟨T, fun g x s u k => (tn g x s u ⟨⟨(loopA k.1).1, (loopA k.1).2.le, fun h => absurd h (lt_irrefl _)⟩, k.2⟩).imp fun _ h => h.imp fun _ h => ⟨h.1, ⟨k.1, h.2.1⟩, h.2.2⟩⟩
      (b3.walk hl hF (fun g => z (π g)) (fun g => [.ofNat 64 (a 3 g.1 - K.wide * g.2 - Kind.early K.wide), addr g.1.w (y (π g) 2), addr g.1.w (b0 g.1), addr g.1.w (b0 g.1 + per g.1)]) 190 ?_ ?_)
    · rintro g x s ⟨lt, t, G, en, rip, cnt, rb⟩
      have rb := rb (by omega); have := loopA lt
      refine ⟨start G.1.2.1 ⟨rfl, rfl⟩, flatFits _ fl, rip, ?_, ?_, (spec (g := g) G.1.1 lt _).1, fun _ => flatSeen G.1.1 fl⟩
      · exact List.forall_mem_cons.2 ⟨three G.1.2.1, List.forall_mem_cons.2 ⟨(rb 0 (by decide)).trans (ptr (π g) 0 (by decide) 16 0 rfl), List.forall_mem_singleton.2 ((rb 1 (by decide)).trans (ptr (π g) 1 (by decide) 16 0 rfl))⟩⟩
      · show [word s.mem g.1.w 182, s.reg (A64.xLoc 2), word s.mem g.1.w 180, word s.mem g.1.w 181] = _
        rw [cnt, rb 2 le_rfl, en.1, en.2, sub_ofNat (by omega)]
    · rintro g x s s' ⟨lt, t, G, en, rip, cnt, rb⟩ A
      have rb := rb (by omega); have := loopA lt
      obtain ⟨f1, f2⟩ := facts G.1.1
      obtain ⟨f2, -⟩ := f2 _ _ t.1 (by omega) le_rfl t.2.1 t.2.2
      have o : [s'.reg (A64.xLoc 5), s'.reg (A64.xLoc 2)] = ((total c3).fn 0 [word s.mem g.1.w 182, s.reg (A64.xLoc 2), word s.mem g.1.w 180, word s.mem g.1.w 181]).take 2 := A.outs
      rw [cnt, rb 2 le_rfl, en.1, en.2, sub_ofNat (by omega)] at o
      obtain ⟨-, s1, s2⟩ := spec (g := g) G.1.1 lt [addr g.1.w (y (π g) 2), addr g.1.w (b0 g.1), addr g.1.w (b0 g.1 + per g.1)]
      replace s2 := s2.trans (wrap_eval _ _ f2 (by simp only [b0, per, π] at f1 ⊢; split <;> omega))
      have lf := A.left
      simp only [Kind.again, List.forall_mem_cons] at lf
      generalize (total c3).fn 0 _ = v at o s1 s2
      have o1 : s'.reg (A64.xLoc 5) = v.getD 0 0 ∧ s'.reg (A64.xLoc 2) = v.getD 1 0 := by
        rcases v with _ | ⟨_, _ | _⟩ <;> cases o; exact ⟨rfl, rfl⟩
      rw [Nat.mul_succ]
      refine ⟨flatGo fl G (by omega) A rfl (fun _ h => h) (.head _), ⟨(flat_spared (z := z _) G.1.2.1.ok (flatFits _ fl) A (by decide) rfl).trans en.1, (flat_spared (z := z _) G.1.2.1.ok (flatFits _ fl) A (by decide) rfl).trans en.2⟩,
        ⟨A.rip, lf.2.1.trans ((ptr (π g) 0 (by decide) _ K.wide rfl).symm.trans (congrArg _ (Nat.add_assoc ..))), lf.2.2.1.trans ((ptr (π g) 1 (by decide) _ K.wide rfl).symm.trans (congrArg _ (Nat.add_assoc ..))),
          o1.1.trans ((s1 nofun).trans ((sub_ofNat (k := K.wide - Kind.early K.wide) (by omega)).trans (congrArg _ (by omega))))⟩, o1.2.trans ((List.cons.inj s2).1.trans (congrArg (addr _ <| _ + ·) ?_))⟩
      split
      · exact (mod_full ‹_›).symm
      · exact (mod_less (by dsimp only [π] at *; omega)).symm
  · by_cases rr : 1 ≤ r ∧ r ≤ K.wide; swap
    · exact Walk.never fun g x s k => rr (by have := loopB (facts k.2.1.1.1).1.1; have := k.1; omega)
    obtain ⟨ctl, rule, bk⟩ := hr (K.mulBack q r, _) (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_range'_1.2 ⟨rr.1, by omega⟩, .tail _ (.head _)⟩))
    have fl : Flat { K.mulBack q r with control := ctl } := ⟨rfl, rfl, rfl, rfl⟩
    let π (g : Shown) := (g, K.wide * ((a 3 g - 1) / K.wide))
    obtain ⟨T, tn⟩ := (turn r rr.1 rr.2).comap π
    refine Walk.trans (Q := fun g x s => (π g).2 + r = a 3 g ∧ _) ⟨T, fun g x s u k => have b := loopB (facts k.2.1.1.1).1.1; have e : (π g).2 + r = a 3 g := by have := k.1; dsimp only [π]; omega
        (tn g x s u ⟨⟨b.1, e.le, fun _ => e⟩, k.2⟩).imp fun _ h => h.imp fun _ h => ⟨h.1, ⟨e, h.2.1⟩, h.2.2⟩⟩
      (bk.walk hl hF (fun g => z (π g)) (fun g => [.ofNat 64 r - .ofNat 64 (Kind.early r), g.lr]) 190 ?_ ?_)
    · rintro g x s ⟨e, t, G, en, rip, cnt, -⟩
      exact ⟨start G.1.2.1 ⟨rfl, rfl⟩, flatFits _ fl, rip, List.forall_mem_cons.2 ⟨three G.1.2.1, List.forall_mem_singleton.2 G.1.2.1.sp⟩, congrArg₂ ([·, ·]) (cnt.trans (by rw [show a 3 (π g).1 - (π g).2 = r by dsimp only [π] at *; omega])) G.1.2.1.lr,
        (Rule.spec rule (r := r) le_rfl le_rfl rfl).1, fun _ => flatSeen G.1.1 fl⟩
    · rintro g x s s' ⟨e, t, ⟨⟨k, d, k1, k2, k3⟩, -⟩, -⟩ A
      obtain ⟨b1, b2⟩ := d.back ⟨k.sp, k.lr⟩ A (fun _ v => spill k (flatSees fl v).1 (flatSees fl v).2) ⟨rfl, rfl, ⟨_, _, rfl⟩, fun _ h => h⟩
      refine ⟨b1, fun known t ht ν src _ u hu => ?_, b2⟩
      rw [(task k).1] at ht
      obtain ⟨-, e'⟩ := Option.ite_none_right_eq_some.1 (show products K.limbs (a 0 g) (a 1 g) (a 2 g) (a 3 g) (a 4 g) = some t from ht)
      cases e'
      have := (facts k).1
      have ad (t) (ht : t < 3) : V.Holds K.prime 21 (add x.1.mem g.w t) (ν ⟨(List.range K.limbs).map (4 * · + t), 21⟩) := by
        have := src ⟨(List.range K.limbs).map (4 * · + t), 21⟩ (List.mem_flatMap.2 ⟨_, List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem (a := t) (by simp; omega))), List.mem_append_left _ (.head _)⟩)
        simpa only [List.map_map, Function.comp_def, add, Nat.add_comm t] using this
      rcases List.mem_append.1 hu with hy | hy
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
        have hj := List.mem_range.1 hj
        dsimp only [π] at this e k3
        rw [elem_el, flatEl fl d A (by omega)]
        exact k3 j (by omega) _ _ (elem_el .. ▸ src (el K.limbs (a 1 g + j) 16) (List.mem_flatMap.2 ⟨_, hu, .head _⟩)) (elem_el .. ▸ src (el K.limbs (a 2 g + j % a 4 g) 16) (List.mem_flatMap.2 ⟨_, hu, .tail _ (.head _)⟩)) fun t ht => ⟨_, ad t ht⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
        have ht : t < 3 := by simp at ht; omega
        have : ((List.range K.limbs).map (4 * · + t)).map (word s'.mem g.w) = add x.1.mem g.w t := by
          simp only [List.map_map, add]
          refine List.map_congr_left fun i hi => ?_
          have := List.mem_range.1 hi
          show word s'.mem g.w (4 * i + t) = _
          exact (word_spared (z := z (π g)) d.ok (flatFits _ fl) A (show _ < 6312 by omega) fun v => by have := flatSees fl v; omega).trans ((k2 _ (by omega)).trans (by rw [Nat.add_comm]))
        simpa [this, Elem.value] using ad t ht

end NistP.GoSmall.Asm.Arm
