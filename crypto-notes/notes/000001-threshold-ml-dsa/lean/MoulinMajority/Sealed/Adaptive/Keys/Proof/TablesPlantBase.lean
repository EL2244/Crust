import MoulinMajority.Sealed.Adaptive.Keys.Proof.TablesBase
/-! # Keys as names in the box: the tables of the two sides -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Adaptive.OnBytes (PairPoint)
open MoulinMajority.Linking.Name (rest Known)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {m : ℕ}
attribute [local irreducible] pairOf

/-! ## Streams, inputs and pairs -/
theorem xor_val (a b : Fin 256) : (a ^^^ b).1 = a.1 ^^^ b.1 := Fin.xor_val_of_two_pow (w := 8) a b
theorem xor_back (a b : Fin 256) : a ^^^ b ^^^ b = a := Fin.ext (by simp only [xor_val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
theorem joined_at (u v : Stream) (k : Fin 64) : joined u v k = u ⟨k.1, k.2.trans (by norm_num)⟩ ^^^ v ⟨k.1, k.2.trans (by norm_num)⟩ := by
  have : k.1 < 2 ^ 25 := k.2.trans (by norm_num)
  simp only [joined, Moulin.Engine.nth, dif_pos this]
theorem joined_comm (u v : Stream) : joined u v = joined v u := funext fun k => Fin.ext (by simp only [joined, xor_val, Nat.xor_comm])
theorem joined_plant (u : Stream) (y : Dig) (v : Stream) : joined (plant u y v) v = y := funext fun k => by
  rw [joined_at, plant, dif_pos k.2, xor_back]
theorem plant_back (u : Stream) (y : Dig) (v : Stream) : plant (plant u y v) (joined u v) v = u := funext fun p => by
  by_cases h : p.1 < 64
  · rw [plant, dif_pos h, joined_at, xor_back]
  · rw [plant, dif_neg h, plant, dif_neg h]
theorem avg_plant (v : Stream) (F : Stream → ℝ≥0∞) : avg (unif Stream) F = avg (unif Stream) fun u => avg (unif Dig) fun y => F (plant u y v) :=
  MoulinMajority.Sessions.avg_unif_set (joined · v) (plant · · v) (fun u y => joined_plant u y v) (fun u y => plant_back u y v) F
theorem input_inj (W : Gear G) {a b a' b' : Party G} {h h' : Handle G} (ne : a ≠ b) (e : W.input a b h = W.input a' b' h') : (a, b, h) = (a', b', h') := by
  obtain ⟨e, e₁⟩ := List.append_inj' e (by rw [List.length_ofFn, List.length_ofFn])
  obtain ⟨e, -⟩ := List.append_inj' e rfl
  obtain ⟨e, e₂⟩ := List.append_inj' e (by rw [List.length_ofFn, List.length_ofFn])
  obtain ⟨t, x, y⟩ := h; obtain ⟨t', x', y'⟩ := h'
  cases W.apart e
  have e₁ := List.ofFn_injective e₁; have e₂ := List.ofFn_injective e₂
  rcases lt_or_gt_of_ne ne with c | c <;> simp only [Handle.from, c, c.not_gt, if_true, if_false] at e₁ e₂ <;> rw [e₁, e₂]
theorem pair_cases {a b a' b' : Party G} (e : pairOf a b = pairOf a' b') : (a, b) = (a', b') ∨ (a, b) = (b', a') := by
  unfold pairOf at e
  rcases le_total a b with u | u <;> rcases le_total a' b' with v | v <;>
    simp only [u, v, min_eq_left, max_eq_right, min_eq_right, max_eq_left, Prod.mk.injEq] at e ⊢ <;> tauto
theorem pair_opened {F : List (Party G)} {a b : Party G} (h : a ∈ F ∨ b ∈ F) : Sealed.Opened F (pairOf a b) := by
  unfold pairOf
  rcases le_total a b with u | u <;> simp only [Sealed.Opened, u, min_eq_left, max_eq_right, min_eq_right, max_eq_left]
  exacts [h, h.symm]
theorem pair_lt {a b : Party G} (h : a ≠ b) : (pairOf a b).1 < (pairOf a b).2 := by unfold pairOf; exact min_lt_max.2 h

instance : LawfulBEq (Bytes ⊕ ℕ) where
  eq_of_beq {a b} h := by
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg _ (eq_of_beq (show (a == b) = true from h))
    · cases h
    · cases h
    · exact congrArg _ (eq_of_beq (show (a == b) = true from h))
  rfl {a} := by rcases a with a | a <;> exact beq_self_eq_true a

/-! ## The box under the layer -/
abbrev At (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
abbrev Spot (G : Setup) (m : ℕ) := Hop.Keyed.Cell Dig (Slot G m) (Keyed G)
abbrev Both (G : Setup) (m : ℕ) : At G ⊕ Spot G m → Type := Two (Below G) (Hop.Keyed.Cell.Ans Keyed.Ans)
abbrev bothLaw (G : Setup) (m : ℕ) : (z : At G ⊕ Spot G m) → PMF (Both G m z) := laws (belowLaw G) (Hop.Keyed.Cell.law Keyed.law)
abbrev Boths (G : Setup) (m : ℕ) := Prog (At G ⊕ Spot G m) (Both G m)
abbrev Names (G : Setup) (m : ℕ) := List (Slot G m × Dig)
def side (z : At G) : Boths G m (Below G z) := .ask (.inl z) .ret
def finding {H N X : Type} (may : H → X → Prop) (late : Bool) (t : List (H × N)) (y : N) (u : X) : Option (H × N) :=
  if late then t.find? fun p => p.2 = y ∧ may p.1 u else none
def askIn (late : Bool) (t : Names G m) (y : Dig) (u : Keyed G) : Boths G m u.Ans :=
  (finding may late t y u).elim (.ask (.inr (.base y u)) .ret) fun p => .ask (.inr (.own p.1 u)) .ret
def evalIn (late : Bool) (c : Slot G m) (u : Keyed G) (_ : may c u) : Boths G m u.Ans :=
  if late then .ask (.inr (.own c u)) .ret else .ask (.inr (.name c)) fun y => .ask (.inr (.base y u)) .ret
abbrev below (late : Bool) := Hop.under (Below G) (Many.inBox (N := Dig) (Y := Keyed.Ans) (may (G := G) (m := m)) late)
theorem raw_below (late) (t : Names G m) (x) : (raw (V := Up G m) (fun z => .ask (.inr z) .ret) x).serve (below late) t = (·, t) <$> raw side x := by
  obtain ⟨k | n, y⟩ := x <;> rfl
theorem run_below (W : Gear G) (late) (s a) (t : Names G m) (x : Atom G) :
    ((boxWay G W m).run s a x).serve (below late) t = (·, t) <$> boxRun side (askIn late t) (evalIn late) s a x := by
  have seen (p) : (seen (V := Up G m) (fun z => .ask (.inr z) .ret) a p).serve (below late) t = (·, t) <$> seen side a p := by
    unfold Veiled.seen; cases a.fixed.lookup p; exacts [raw_below .., rfl]
  cases x with
  | ora | cell | extra => rfl
  | half => exact seen _
  | value z => simp only [boxWay, boxRun, MoulinMajority.Sessions.serve_bind', seen, bind_map_left, _root_.map_bind]; rfl
  | keyed y u =>
    show second (Many.inBox may late (.ask y u) t) >>= _ = _ <$> askIn late t y u
    rw [Many.inBox, askIn, ← finding]; cases finding may late t y u <;> rfl
  | use z u =>
    simp only [boxWay, boxRun]; cases slot a.nums (sign z) with
    | none => rfl
    | some e =>
      simp only [Option.elim_some]; split_ifs
      · cases late <;> rfl
      · rfl
theorem nest_below (W : Gear G) (late) (x s a) (t : Names G m) : Law.nest ((boxWay G W m).host W) (below late) x ((s, a), t) =
    ((boxWay G W m).pre x s a).serve (below late) t >>= fun r =>
      (fun y => (y.1, (y.2, r.1), r.2)) <$> (code W x s).via (boxRun side (askIn late r.2) (evalIn late) s r.1) := by
  simp only [Law.nest, Way.host, MoulinMajority.Sessions.serve_bind', MoulinMajority.Threshold.serve_map', serve_via (run_below W late s _ _), _root_.map_bind, Functor.map_map]
theorem boxed_eq (W : Gear G) (late) (B : Caller (Svc.Ans (G := G))) : ENNReal.ofReal ((Many.boxed may Keyed.law late).chance ((toBox W m).run B)) =
    starts fun s => rest (bothLaw G m) (Law.nest ((boxWay G W m).host W) (below late)) (fun b t => verdict b t.1) (B ()) ((s, {}), []) fun _ => none := by
  rw [Many.boxed, Hop.box, comp_on, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (lazy_drawn ..).trans (congrArg _ (funext fun k => (lazy_drawn ..).trans (congrArg _ (funext fun x => ?_))))
  refine congrArg (fun p => lazy (bothLaw G m) p (fun _ => none) true) (congrArg (Prog.bind _) (funext fun y => congrArg Prog.ret ?_))
  simp only [decide_true, Bool.and_true]

/-! ## The two tables -/
def ownCell (o : Option (Handle G)) : Keyed G → Extra G | .run rid p => .run o rid p | .echo a b v e => .echo o a b v e | .mark l a b v => .mark o l a b v
def ownAs (o : Option (Handle G)) : (u : Keyed G) → (ownCell o u).Ans → u.Ans | .run .., y => y | .echo .., y => y | .mark .., y => y
theorem owned_eq (o) (u : Keyed G) : owned peek o u = .ask (.inl (.inr (ownCell o u))) fun y => .ret (ownAs o u y) := by cases u <;> rfl
theorem ownCell_inj {o o' : Option (Handle G)} {u u'} (e : ownCell o u = ownCell o' u') : o = o' ∧ u = u' := by
  cases u <;> cases u' <;> cases e <;> exact ⟨rfl, rfl⟩
abbrev Nums (G : Setup) (m : ℕ) := List (Named G × Slot G m)
/-- The cell has the same place on both sides. -/
def Free (l : Nums G m) (z : At G) : Prop := (∀ y u, z ≠ .inl (.inl (.base (.keyed y u)))) ∧ (∀ h u, z ≠ .inl (.inr (ownCell (some h) u))) ∧
  ∀ n y, z = .inl (.inr (.table n y)) → ∀ e ∈ l, e.1.mine ≠ (.inr n, y)
/-- The point may have been read. -/
def Read (s : Chest G) (n : ℕ) (y : Bytes) : Prop := n ∈ s.ring.shown ∨ ∃ z ∈ s.named, z.mine = (.inr n, y) ∨ z.theirs = (.inr n, y)
/-- The name of a handle, with the streams at the two points of its key. -/
def Set (late : Bool) (κ : Keys G) (T : Tab (Below G)) (T' : Tab (Both G m)) (e : Named G × Slot G m) (y : Dig) : Prop :=
  T' (.inr (.name e.2)) = some y ∧ (late = false → y ≠ κ.1 e.2.1.1) ∧ ∃ u v, Known (bothLaw G m) (raw side e.1.mine) u T' ∧
    Known (bothLaw G m) (raw side e.1.theirs) v T' ∧ Known (belowLaw G) (Chest.read peek e.1.theirs) v T ∧ Known (belowLaw G) (Chest.read peek e.1.mine) (plant u y v) T
structure Tabs (late : Bool) (s : Chest G) (F : List (Party G)) (a : Shown G) (b : Aux G m) (t : Names G m) (T : Tab (Below G)) (T' : Tab (Both G m)) : Prop where
  same : ∀ z, Free b.nums z → T z = T' (.inl z)
  base : ∀ y u, T (.inl (.inl (.base (.keyed y u)))) = T' (.inr (.base y u))
  own : ∀ h u, (T (.inl (.inr (ownCell (some h) u)))).map (ownAs _ u) = (slot b.nums (u.pair, h)).bind fun e => T' (.inr (.own e.2 u))
  fresh : ∀ c ∉ b.nums.map (·.2), T' (.inr (.name c)) = none ∧ ∀ u, T' (.inr (.own c u)) = none
  unread : ∀ n y, T (.inl (.inr (.table n y))) ≠ none → Read s n y
  set : ∀ e ∈ b.nums, ∃ y, Set late s.vault.keys T T' e y
  right : ∀ x ∈ b.fixed, Known (belowLaw G) (Chest.read peek x.1) x.2 T
  there : ∀ e ∈ b.nums, Sealed.Opened F e.2.1.1 → (b.fixed.lookup e.1.mine).isSome
  lists : if late then List.Forall₂ (fun z p => z.2 = p.2 ∧ ∃ e, slot b.nums z.1 = some e ∧ e.2 = p.1) a t else a = []
variable {late : Bool} {s s' : Chest G} {F F' : List (Party G)} {a : Shown G} {b : Aux G m} {t : Names G m} {T T₁ : Tab (Below G)} {T' T₁' : Tab (Both G m)}
  {l : Nums G m} {o : ℝ≥0∞ → ℝ≥0∞ → Prop}
theorem Set.mono {κ e y} (h : Set late κ T T' e y) (u : Common.Ext T T₁) (u' : Common.Ext T' T₁') : Set late κ T₁ T₁' e y :=
  let ⟨a, b, p, q, c, d, f, g⟩ := h; ⟨u' _ _ a, b, p, q, c.mono u', d.mono u', f.mono u, g.mono u⟩
theorem Tabs.mono (h : Tabs late s F a b t T T') (g : Grows s s') (f : F' ⊆ F) : Tabs late s' F' a b t T T' := { h with
  unread := fun n y u => (h.unread n y u).imp (g.shown ·) fun ⟨z, m, e⟩ => ⟨z, g.named m, e⟩
  set := g.keys ▸ h.set
  there := fun e m u => h.there e m (u.imp (f ·) (f ·)) }
/-- A new value in one empty cell on each side. -/
theorem Tabs.put (h : Tabs late s F a b t T T') {z z' v v'} (n : T z = none) (n' : T' z' = none)
    (same : ∀ y, Free b.nums y → put T z v y = put T' z' v' (.inl y))
    (base : ∀ y u, put T z v (.inl (.inl (.base (.keyed y u)))) = put T' z' v' (.inr (.base y u)))
    (own : ∀ h u, (put T z v (.inl (.inr (ownCell (some h) u)))).map (ownAs _ u) = (slot b.nums (u.pair, h)).bind fun e => put T' z' v' (.inr (.own e.2 u)))
    (fresh : ∀ c ∉ b.nums.map (·.2), z' ≠ .inr (.name c) ∧ ∀ u, z' ≠ .inr (.own c u)) (read : ∀ n y, z = .inl (.inr (.table n y)) → Read s n y) :
    Tabs late s F a b t (put T z v) (put T' z' v') := { h with
  same, base, own
  fresh := fun c m => ⟨(put_ne _ _ (fresh c m).1.symm).trans (h.fresh c m).1, fun u => (put_ne _ _ ((fresh c m).2 u).symm).trans ((h.fresh c m).2 u)⟩
  unread := fun k y u => by
    by_cases e : z = .inl (.inr (.table k y))
    exacts [read k y e, h.unread k y (by rwa [put_ne _ _ (Ne.symm e)] at u)]
  set := fun e m => (h.set e m).imp fun _ u => u.mono (ext_update n v) (ext_update n' v')
  right := fun x m => (h.right x m).mono (ext_update n v) }
theorem Tabs.free (h : Tabs late s F a b t T T') {z} (f : Free b.nums z) (read : ∀ n y, z = .inl (.inr (.table n y)) → Read s n y) (n : T z = none) (v) :
    Tabs late s F a b t (Linking.Guess.put T z v) (Linking.Guess.put T' (.inl z) v) := by
  refine h.put n ((h.same z f).symm.trans n) (fun y u => ?_) (fun y u => ?_) (fun k u => ?_) (fun _ _ => ⟨nofun, nofun⟩) read
  · by_cases e : y = z
    · subst e; rw [put_self, put_self]
    · rw [put_ne _ _ e, put_ne _ _ fun c => e (Sum.inl.inj c)]; exact h.same y u
  · rw [put_ne _ _ (f.1 y u).symm, put_ne _ _ (by nofun)]; exact h.base y u
  · rw [put_ne _ _ (f.2.1 k u).symm, h.own]; exact congrArg _ (funext fun e => (put_ne _ _ (by nofun)).symm)
theorem tie_free (mean : Mean o) {z} (f : Free b.nums z) (read : ∀ n y, z = .inl (.inr (.table n y)) → Read s n y) :
    Tie (belowLaw G) (bothLaw G m) o (Tabs late s F a b t) (.ask z .ret) (side z) :=
  Tie.ask (ν := belowLaw G) (ν' := bothLaw G m) (Φ := Tabs late s F a b t) mean (z' := .inl z) (fun v => v) (PMF.map_id _) (fun _ _ h => Option.map_id'.trans (h.same z f)) (fun _ _ v h n => h.free f read n v) (f := fun v => v) fun _ => rfl
theorem tie_base (mean : Mean o) (y) (u : Keyed G) :
    Tie (belowLaw G) (bothLaw G m) o (Tabs late s F a b t) (look (.base (.keyed y u))) (.ask (.inr (.base y u)) .ret) := by
  refine Tie.ask (ν := belowLaw G) (ν' := bothLaw G m) (Φ := Tabs late s F a b t) mean (z := .inl (.inl (.base (.keyed y u)))) (z' := .inr (.base y u)) (fun v => v) (PMF.map_id _)
    (fun _ _ h => Option.map_id'.trans (h.base y u)) (fun T T' v h n => ?_) (f := fun v => v) fun _ => rfl
  refine h.put n ((h.base y u).symm.trans n) (fun z f => ?_) (fun y' u' => ?_) (fun k u' => ?_) (fun _ _ => ⟨nofun, nofun⟩) nofun
  · rw [put_ne _ _ (f.1 y u), put_ne _ _ (by nofun)]; exact h.same z f
  · by_cases e : (y', u') = (y, u)
    · cases e; rw [put_self, put_self]
    · rw [put_ne _ _ fun c => e (by cases c; rfl), put_ne _ _ fun c => e (by cases c; rfl)]; exact h.base y' u'
  · rw [put_ne _ _ (by nofun), h.own]; exact congrArg _ (funext fun e => (put_ne _ _ (by nofun)).symm)
theorem slot_some {x e} (h : slot l x = some e) : e ∈ l ∧ sign e.1 = x := ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem tie_own (mean : Mean o) (inj : ∀ e ∈ b.nums, ∀ e' ∈ b.nums, e.2 = e'.2 → e = e') {k} {u : Keyed G} {e} (w : slot b.nums (u.pair, k) = some e) :
    Tie (belowLaw G) (bothLaw G m) o (Tabs late s F a b t) (owned peek (some k) u) (.ask (.inr (.own e.2 u)) .ret) := by
  have same (T T') (h : Tabs late s F a b t T T') : (T (.inl (.inr (ownCell (some k) u)))).map (ownAs _ u) = T' (.inr (.own e.2 u)) := by rw [h.own, w]; rfl
  rw [owned_eq]
  refine Tie.ask (ν := belowLaw G) (ν' := bothLaw G m) (Φ := Tabs late s F a b t) mean (z' := .inr (.own e.2 u)) (ownAs _ u) (by cases u <;> exact PMF.map_id _) same (fun T T' v h n => ?_) (f' := fun v => v) fun _ => rfl
  refine h.put n ((same T T' h).symm.trans (by rw [n]; rfl)) (fun z f => ?_) (fun y' u' => ?_) (fun k' u' => ?_)
    (fun c m => ⟨nofun, fun _ c' => m (by cases c'; exact List.mem_map_of_mem (slot_some w).1)⟩) fun _ _ c => by cases u <;> cases c
  · rw [put_ne _ _ (f.2.1 k u), put_ne _ _ (by nofun)]; exact h.same z f
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.base y' u'
  · by_cases c : (k', u') = (k, u)
    · cases c; rw [put_self, w, Option.bind_some, put_self]; rfl
    rw [put_ne _ _ fun d => c (by obtain ⟨d', rfl⟩ := ownCell_inj (Sum.inr.inj (Sum.inl.inj d)); cases d'; rfl), h.own]
    cases w' : slot b.nums (u'.pair, k') with
    | none => rfl
    | some e' =>
      rw [Option.bind_some, Option.bind_some]
      refine (put_ne _ _ fun d => c ?_).symm
      obtain ⟨d', rfl⟩ := Hop.Keyed.Cell.own.inj (Sum.inr.inj d)
      cases inj _ (slot_some w').1 _ (slot_some w).1 d'
      cases (slot_some w').2.symm.trans (slot_some w).2; rfl
theorem known_then {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {p : Prog Z V α} {x T} (h : Known ν p x T) (K : α → Prog Z V Bool) :
    lazy ν (p >>= K) T true = lazy ν (K x) T true := by rw [lazy_then, h T (Common.Ext.refl T), avg_pure]
/-- A point is read on both sides, or the stream that a fall has set stands for it. -/
theorem tie_point (mean : Mean o) {p : PairPoint} (read : ∀ n, p.1 = .inr n → Read s n p.2) (out : ∀ e ∈ b.nums, e.1.mine = p → Sealed.Opened F e.2.1.1) :
    Tie (belowLaw G) (bothLaw G m) o (Tabs late s F a b t) (Chest.read peek p) (seen side b p) := fun K K' u T T' h => by
  unfold seen
  cases w : b.fixed.lookup p with
  | some v =>
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 w
    rw [known_then (h.right (p, v) (by rw [e]; simp))]; exact u v T T' h
  | none =>
    obtain ⟨k | n, y⟩ := p
    · exact tie_free mean (z := .inl (.inr (.base (.half k y)))) ⟨nofun, fun _ u => by cases u <;> nofun, nofun⟩ nofun K K' u T T' h
    · refine tie_free mean (z := .inl (.inr (.table n y))) ⟨nofun, fun _ u => by cases u <;> nofun, fun _ _ c e m d => ?_⟩
        (fun _ _ c => by cases c; exact read n rfl) K K' u T T' h
      cases c; have := h.there e m (out e m d); rw [d, w] at this; cases this
end MoulinMajority.Adaptive.Sealed.Keys.Veiled
