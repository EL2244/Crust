import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesKeeps
import MoulinMajority.Proof.ByteEncode
/-! # Keys as names in the box: the tables of the two sides -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Adaptive.OnBytes (PairPoint)
open MoulinMajority.Adaptive.Sealed.OnBytes.Thin (pair_comm)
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
set_option exponentiation.threshold 2100 in
theorem small {n : ℕ} (h : n ≤ 2 ^ 15) : n < 2 ^ 2037 := h.trans_lt (Nat.pow_lt_pow_right one_lt_two (by norm_num))
theorem length_encode {l : List Bytes} (h : ∀ x ∈ l, x.length ≤ 2048) : (encode l).length ≤ l.length * 4096 := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    have a := h p (.head _)
    have b := ih fun x m => h x (.tail _ m)
    have c := Byte.lenBytes_lt (L := p.length) (small (by omega))
    simp only [Byte.encode_cons, List.length_append, List.length_cons, List.length_reverse, Byte.le_length]
    omega
theorem five_inj {n n' a b a' b' : ℕ} {x x' : Dig} {c d c' d' : Ct} (k : n ≤ 2)
    (e : encode [le n a, le n b, List.ofFn x, List.ofFn c, List.ofFn d] = encode [le n' a', le n' b', List.ofFn x', List.ofFn c', List.ofFn d']) :
    le n a = le n' a' ∧ le n b = le n' b' ∧ x = x' ∧ c = c' ∧ d = d' := by
  have a := length_encode (l := [le n a, le n b, List.ofFn x, List.ofFn c, List.ofFn d])
    (by simp only [List.forall_mem_cons, Byte.le_length, List.length_ofFn, List.not_mem_nil, false_imp_iff, implies_true, and_true]; omega)
  rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_singleton] at a
  have := Byte.encode_inj _ _ (small (a.trans (by norm_num))) e
  simpa only [List.cons.injEq, List.ofFn_inj, and_true] using this
/-- The hash of the name is in the log, and both parties are members of its committees. -/
def Member (l : List Made) (h : Handle G) (a b : Party G) : Prop := h.1 ∈ l ∧ {a, b} ⊆ G.members h.1.old ∪ G.members h.1.new
theorem Member.symm {l} {h : Handle G} {a b} (m : Member l h a b) : Member l h b a := ⟨m.1, Finset.pair_comm a b ▸ m.2⟩
/-- The input of a half names its two parties and the key. -/
theorem input_inj (fit : G.Fit) {l} (tidy : Tidy l) {a b a' b' : Party G} {h h' : Handle G} (m : Member l h a b) (m' : Member l h' a' b')
    (e : h.input a b = h'.input a' b') : (a, b, h) = (a', b', h') := by
  obtain ⟨x, c⟩ := h; obtain ⟨x', c'⟩ := h'
  obtain rfl : x = x' := tidy _ m.1 _ m'.1 (by
    unfold Handle.input at e; dsimp only at e
    split_ifs at e <;> exact (five_inj (by norm_num) e).2.2.1)
  have one (ρ) : Set.InjOn G.point (G.members ρ : Finset _) := (fit.2 ρ).1.injOn
  have mem {u v : Party G} (w : {u, v} ⊆ G.members x.old ∪ G.members x.new) : (u ∈ G.members x.old ∨ u ∈ G.members x.new) ∧ (v ∈ G.members x.old ∨ v ∈ G.members x.new) := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_union] using w
  obtain ⟨ma, mb⟩ := mem m.2; obtain ⟨ma', mb'⟩ := mem m'.2
  unfold Handle.input at e; dsimp only at e
  by_cases same : x.old = x.new
  · rw [if_pos same, if_pos same] at e
    obtain ⟨e₁, e₂, -, e₃, e₄⟩ := five_inj (by norm_num) e
    have low (u : Party G) : G.point u < 256 ^ 1 := (fit.1 u).2.trans_lt (by norm_num)
    rw [← same, or_self] at ma mb ma' mb'
    rw [one _ ma ma' (Byte.le_inj (low _) (low _) e₁), one _ mb mb' (Byte.le_inj (low _) (low _) e₂), Prod.ext e₃ e₄]
  rw [if_neg same, if_neg same] at e
  obtain ⟨e₁, e₂, -, e₃, e₄⟩ := five_inj (by norm_num) e
  have two {u v : Party G} (mu : u ∈ G.members x.old ∨ u ∈ G.members x.new) (mv : v ∈ G.members x.old ∨ v ∈ G.members x.new)
      (w : le 2 (number (G.members x.new) u) = le 2 (number (G.members x.new) v)) : u = v := by
    have ru := fit.1 u; have rv := fit.1 v
    replace w := Byte.le_inj (by unfold number; split <;> omega) (by unfold number; split <;> omega) w
    unfold number at w
    by_cases p : u ∈ G.members x.new <;> by_cases q : v ∈ G.members x.new <;> simp only [p, q, if_true, if_false] at w
    exacts [one _ p q (by omega), by omega, by omega, one _ (mu.resolve_right p) (mv.resolve_right q) (by omega)]
  obtain rfl := two ma ma' e₁; obtain rfl := two mb mb' e₂
  replace e₃ := Prod.ext e₃ e₄
  split_ifs at e₃
  exacts [by rw [e₃], by rw [Prod.swap_injective e₃]]
theorem sign_of_input (fit : G.Fit) {s : Trunk G} (tidy : Tidy s.log) {z z' : Named G} (f : Fine s z) (f' : Fine s z')
    (e : z'.mine.2 = z.mine.2 ∨ z'.theirs.2 = z.mine.2 ∨ z'.mine.2 = z.theirs.2) : sign z' = sign z := by
  rw [f.mine, f.theirs, f'.mine, f'.theirs] at e
  rcases e with e | e | e
  · obtain ⟨a, b, d⟩ : z'.i = z.i ∧ z'.j = z.j ∧ z'.h = z.h := by simpa using input_inj fit tidy f'.bound f.bound e
    rw [sign, sign, a, b, d]
  · obtain ⟨a, b, d⟩ : z'.j = z.i ∧ z'.i = z.j ∧ z'.h = z.h := by simpa using input_inj fit tidy (Member.symm f'.bound) f.bound e
    rw [sign, sign, a, b, d, pair_comm]
  · obtain ⟨a, b, d⟩ : z'.i = z.j ∧ z'.j = z.i ∧ z'.h = z.h := by simpa using input_inj fit tidy f'.bound (Member.symm f.bound) e
    rw [sign, sign, a, b, d, pair_comm]
theorem pair_cases {a b a' b' : Party G} (e : pairOf a b = pairOf a' b') : (a, b) = (a', b') ∨ (a, b) = (b', a') := by
  unfold pairOf at e
  rcases le_total a b with u | u <;> rcases le_total a' b' with v | v <;>
    simp only [u, v, min_eq_left, max_eq_right, min_eq_right, max_eq_left, Prod.mk.injEq] at e ⊢ <;> tauto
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
abbrev Boxed (G : Setup) (m : ℕ) := Hop.Keyed.Cell Dig (Slot G m) (Use G)
abbrev Both (G : Setup) (m : ℕ) : At G ⊕ Boxed G m → Type := Two (Below G) (Hop.Keyed.Cell.Ans Use.Ans)
abbrev bothLaw (G : Setup) (m : ℕ) : (z : At G ⊕ Boxed G m) → PMF (Both G m z) := laws (belowLaw G) (Hop.Keyed.Cell.law Use.law)
abbrev Boths (G : Setup) (m : ℕ) := Prog (At G ⊕ Boxed G m) (Both G m)
abbrev Names (G : Setup) (m : ℕ) := List (Slot G m × Dig)
def side (z : At G) : Boths G m (Below G z) := .ask (.inl z) .ret
def finding {H N X : Type} (may : H → X → Prop) (late : Bool) (t : List (H × N)) (y : N) (u : X) : Option (H × N) :=
  if late then t.find? fun p => p.2 = y ∧ may p.1 u else none
def askIn (late : Bool) (t : Names G m) (y : Dig) (u : Use G) : Boths G m u.Ans :=
  (finding may late t y u).elim (.ask (.inr (.base y u)) .ret) fun p => .ask (.inr (.own p.1 u)) .ret
def evalIn (late : Bool) (c : Slot G m) (u : Use G) (_ : may c u) : Boths G m u.Ans :=
  if late then .ask (.inr (.own c u)) .ret else .ask (.inr (.name c)) fun y => .ask (.inr (.base y u)) .ret
abbrev below (late : Bool) := Hop.under (Below G) (Many.inBox (N := Dig) (Y := Use.Ans) (may (G := G) (m := m)) late)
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
    | some e => cases late <;> rfl
theorem nest_below (W : Gear G) (late) (x s a) (t : Names G m) : Law.nest ((boxWay G W m).host W) (below late) x ((s, a), t) =
    ((boxWay G W m).pre x s a).serve (below late) t >>= fun r =>
      (fun y => (y.1, (y.2, r.1), r.2)) <$> (code W x s).via (boxRun side (askIn late r.2) (evalIn late) s r.1) := by
  simp only [Law.nest, Way.host, MoulinMajority.Sessions.serve_bind', MoulinMajority.Threshold.serve_map', serve_via (run_below W late s _ _), _root_.map_bind, Functor.map_map]
theorem boxed_eq (W : Gear G) (late) (B : Caller (Svc.Ans (G := G))) : ENNReal.ofReal ((Many.boxed may Use.law late).chance ((toBox W m).run B)) =
    starts fun s => rest (bothLaw G m) (Law.nest ((boxWay G W m).host W) (below late)) (fun b t => verdict b t.1) (B ()) ((s, {}), []) fun _ => none := by
  rw [Many.boxed, Hop.box, comp_on, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (lazy_drawn ..).trans (congrArg _ (funext fun k => (lazy_drawn ..).trans (congrArg _ (funext fun x => ?_))))
  refine congrArg (fun p => lazy (bothLaw G m) p (fun _ => none) true) (congrArg (Prog.bind _) (funext fun y => congrArg Prog.ret ?_))
  simp only [decide_true, Bool.and_true]

/-! ## The two tables -/
def baseAt (y : Dig) : Use G → At G | .keyed u => .inl (.inl (.base (.keyed y u))) | .pad rid n => .inl (.inr (.base (.pad y rid n)))
def baseAs (y : Dig) : (u : Use G) → Below G (baseAt y u) → u.Ans | .keyed _, v => v | .pad .., v => v
theorem based_eq (y) (u : Use G) : based look peek y u = .ask (baseAt y u) fun v => .ret (baseAs y u v) := by cases u <;> rfl
theorem baseAt_inj {y y'} {u u' : Use G} (e : baseAt y u = baseAt y' u') : (y, u) = (y', u') := by cases u <;> cases u' <;> cases e <;> rfl
def ownCell (o : Option (Handle G)) (p : Party G × Party G) : Use G → Extra G
  | .keyed (.run rid n) => .run o rid p n | .keyed (.echo n v e) => .echo o (facing (marks o) p n).1 (facing (marks o) p n).2 n v e
  | .keyed (.mark l n v) => .mark o l (facing (nums o) p n).1 (facing (nums o) p n).2 n v
  | .pad rid n => .pad o rid (facing (marks o) p n).1 (facing (marks o) p n).2 n
def ownAs (o : Option (Handle G)) (p : Party G × Party G) : (u : Use G) → (ownCell o p u).Ans → u.Ans
  | .keyed (.run ..), y => y | .keyed (.echo ..), y => y | .keyed (.mark ..), y => y | .pad .., y => y
theorem owned_eq (o p) (u : Use G) : owned peek o p u = .ask (.inl (.inr (ownCell o p u))) fun y => .ret (ownAs o p u y) := by
  rcases u with (_ | _ | _) | _ <;> rfl
theorem facing_inj {f f' n n'} {p p' : Party G × Party G} (a : p.1 < p.2) (a' : p'.1 < p'.2) (e₁ : (facing f p n).1 = (facing f' p' n').1)
    (e₂ : (facing f p n).2 = (facing f' p' n').2) : p = p' := by
  unfold facing at e₁ e₂
  split_ifs at e₁ e₂
  exacts [Prod.ext e₂ e₁, absurd a' (e₁ ▸ e₂ ▸ a.not_gt), absurd a (e₁ ▸ e₂ ▸ a'.not_gt), Prod.ext e₁ e₂]
theorem ownCell_inj {o o' : Option (Handle G)} {p p' u u'} (a : p.1 < p.2) (a' : p'.1 < p'.2) (e : ownCell o p u = ownCell o' p' u') : o = o' ∧ p = p' ∧ u = u' := by
  rcases u with (_ | _ | _) | _ <;> rcases u' with (_ | _ | _) | _ <;> simp only [ownCell, reduceCtorEq, Extra.run.injEq, Extra.echo.injEq, Extra.mark.injEq, Extra.pad.injEq] at e
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, e₁, e₂, rfl, rfl, rfl⟩ := e; exact ⟨rfl, facing_inj a a' e₁ e₂, rfl⟩
  · obtain ⟨rfl, rfl, e₁, e₂, rfl, rfl⟩ := e; exact ⟨rfl, facing_inj a a' e₁ e₂, rfl⟩
  · obtain ⟨rfl, rfl, e₁, e₂, rfl⟩ := e; exact ⟨rfl, facing_inj a a' e₁ e₂, rfl⟩
theorem base_ne_own {y} {u u' : Use G} {o p} : baseAt y u ≠ .inl (.inr (ownCell o p u')) := by
  cases u <;> rcases u' with (_ | _ | _) | _ <;> nofun
theorem table_ne_base {n x y} {u : Use G} : .inl (.inr (.table n x)) ≠ baseAt y u := by cases u <;> nofun
theorem table_ne_own {n x o p} {u : Use G} : (.inl (.inr (.table n x)) : At G) ≠ .inl (.inr (ownCell o p u)) := by rcases u with (_ | _ | _) | _ <;> nofun
abbrev Nums (G : Setup) (m : ℕ) := List (Named G × Slot G m)
/-- The cell has the same place on both sides. -/
def Free (l : Nums G m) (z : At G) : Prop := (∀ y u, z ≠ baseAt y u) ∧ (∀ h p u, z ≠ .inl (.inr (ownCell (some h) p u))) ∧
  ∀ n y, z = .inl (.inr (.table n y)) → ∀ e ∈ l, e.1.mine ≠ (.inr n, y)
theorem free_half {l : Nums G m} {k y} : Free l (.inl (.inr (.base (.half k y)))) :=
  ⟨fun _ u => by cases u <;> nofun, fun _ _ u => by rcases u with (_ | _ | _) | _ <;> nofun, nofun⟩
theorem free_table {l : Nums G m} {n y} (h : ∀ e ∈ l, e.1.mine ≠ (.inr n, y)) : Free l (.inl (.inr (.table n y))) :=
  ⟨fun _ _ => table_ne_base, fun _ _ _ => table_ne_own, fun _ _ c => by cases c; exact h⟩
/-- The point may have been read. -/
def Read (s : Trunk G) (n : ℕ) (y : Bytes) : Prop := n ∈ s.ring.shown ∨ ∃ z ∈ s.named, z.mine = (.inr n, y) ∨ z.theirs = (.inr n, y)
/-- The name of a handle, with the streams at the two points of its key. -/
def Set (late : Bool) (κ : Keys G) (T : Tab (Below G)) (T' : Tab (Both G m)) (e : Named G × Slot G m) (y : Dig) : Prop :=
  T' (.inr (.name e.2)) = some y ∧ (late = false → ∀ p, y ≠ κ.1 p) ∧ ∃ u v, Known (bothLaw G m) (raw side e.1.mine) u T' ∧
    Known (bothLaw G m) (raw side e.1.theirs) v T' ∧ Known (belowLaw G) (Chest.read peek e.1.theirs) v T ∧ Known (belowLaw G) (Chest.read peek e.1.mine) (plant u y v) T
structure Tabs (late : Bool) (s : Trunk G) (F : List (Party G)) (a : Shown G) (b : Aux G m) (t : Names G m) (T : Tab (Below G)) (T' : Tab (Both G m)) : Prop where
  same : ∀ z, Free b.nums z → T z = T' (.inl z)
  base : ∀ y u, (T (baseAt y u)).map (baseAs y u) = T' (.inr (.base y u))
  own : ∀ h p u, p.1 < p.2 → (T (.inl (.inr (ownCell (some h) p u)))).map (ownAs _ p u) = (slot b.nums (p, h)).bind fun e => T' (.inr (.own e.2 u))
  fresh : ∀ c ∉ b.nums.map (·.2), T' (.inr (.name c)) = none ∧ ∀ u, T' (.inr (.own c u)) = none
  unread : ∀ n y, T (.inl (.inr (.table n y))) ≠ none → Read s n y
  set : ∀ e ∈ b.nums, ∃ y, Set late s.vault.keys T T' e y
  right : ∀ x ∈ b.fixed, Known (belowLaw G) (Chest.read peek x.1) x.2 T
  there : ∀ e ∈ b.nums, OnBytes.Opened F e.2.1.1 → (b.fixed.lookup e.1.mine).isSome
  lists : if late then List.Forall₂ (fun z p => z.2 = p.2 ∧ ∃ e, slot b.nums z.1 = some e ∧ e.2 = p.1) a t else a = []
variable {late : Bool} {s s' : Trunk G} {F F' : List (Party G)} {a : Shown G} {b : Aux G m} {t : Names G m} {T T₁ : Tab (Below G)} {T' T₁' : Tab (Both G m)}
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
    (base : ∀ y u, (put T z v (baseAt y u)).map (baseAs y u) = put T' z' v' (.inr (.base y u)))
    (own : ∀ h p u, p.1 < p.2 → (put T z v (.inl (.inr (ownCell (some h) p u)))).map (ownAs _ p u) = (slot b.nums (p, h)).bind fun e => put T' z' v' (.inr (.own e.2 u)))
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
  refine h.put n ((h.same z f).symm.trans n) (fun y u => ?_) (fun y u => ?_) (fun k p u a => ?_) (fun _ _ => ⟨nofun, nofun⟩) read
  · by_cases e : y = z
    · subst e; rw [put_self, put_self]
    · rw [put_ne _ _ e, put_ne _ _ fun c => e (Sum.inl.inj c)]; exact h.same y u
  · rw [put_ne _ _ (f.1 y u).symm, put_ne _ _ (by nofun)]; exact h.base y u
  · rw [put_ne _ _ (f.2.1 k p u).symm, h.own _ _ _ a]; exact congrArg _ (funext fun e => (put_ne _ _ (by nofun)).symm)
theorem tie_free (mean : Mean o) {z} (f : Free b.nums z) (read : ∀ n y, z = .inl (.inr (.table n y)) → Read s n y) :
    Tie (belowLaw G) (bothLaw G m) o (Tabs late s F a b t) (.ask z .ret) (side z) :=
  Tie.ask (ν := belowLaw G) (ν' := bothLaw G m) (Φ := Tabs late s F a b t) mean (z' := .inl z) (fun v => v) (PMF.map_id _) (fun _ _ h => Option.map_id'.trans (h.same z f)) (fun _ _ v h n => h.free f read n v) (f := fun v => v) fun _ => rfl
theorem tie_base (mean : Mean o) (y) (u : Use G) :
    Tie (belowLaw G) (bothLaw G m) o (Tabs late s F a b t) (based look peek y u) (.ask (.inr (.base y u)) .ret) := by
  rw [based_eq]
  refine Tie.ask (ν := belowLaw G) (ν' := bothLaw G m) (Φ := Tabs late s F a b t) mean (z := baseAt y u) (z' := .inr (.base y u)) (baseAs y u)
    (by rcases u with (_ | _ | _) | _ <;> exact PMF.map_id _)
    (fun _ _ h => h.base y u) (fun T T' v h n => ?_) (f' := fun v => v) fun _ => rfl
  refine h.put n ((h.base y u).symm.trans (by rw [n]; rfl)) (fun z f => ?_) (fun y' u' => ?_) (fun k p u' a => ?_) (fun _ _ => ⟨nofun, nofun⟩)
    fun _ _ c => (table_ne_base c.symm).elim
  · rw [put_ne _ _ (f.1 y u), put_ne _ _ (by nofun)]; exact h.same z f
  · by_cases e : (y', u') = (y, u)
    · cases e; rw [put_self, put_self]; rfl
    · rw [put_ne _ _ fun c => e (baseAt_inj c), put_ne _ _ fun c => e (by cases c; rfl)]; exact h.base y' u'
  · rw [put_ne _ _ base_ne_own.symm, h.own _ _ _ a]; exact congrArg _ (funext fun e => (put_ne _ _ (by nofun)).symm)
theorem slot_some {x e} (h : slot l x = some e) : e ∈ l ∧ sign e.1 = x := ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem tie_own (mean : Mean o) (inj : ∀ e ∈ b.nums, ∀ e' ∈ b.nums, e.2 = e'.2 → e = e') {k p} (lt : p.1 < p.2) (u : Use G) {e} (w : slot b.nums (p, k) = some e) :
    Tie (belowLaw G) (bothLaw G m) o (Tabs late s F a b t) (owned peek (some k) p u) (.ask (.inr (.own e.2 u)) .ret) := by
  have same (T T') (h : Tabs late s F a b t T T') : (T (.inl (.inr (ownCell (some k) p u)))).map (ownAs _ p u) = T' (.inr (.own e.2 u)) := by rw [h.own _ _ _ lt, w]; rfl
  rw [owned_eq]
  refine Tie.ask (ν := belowLaw G) (ν' := bothLaw G m) (Φ := Tabs late s F a b t) mean (z' := .inr (.own e.2 u)) (ownAs _ p u)
    (by rcases u with (_ | _ | _) | _ <;> exact PMF.map_id _) same (fun T T' v h n => ?_) (f' := fun v => v) fun _ => rfl
  refine h.put n ((same T T' h).symm.trans (by rw [n]; rfl)) (fun z f => ?_) (fun y' u' => ?_) (fun k' p' u' lt' => ?_)
    (fun c m => ⟨nofun, fun _ c' => m (by cases c'; exact List.mem_map_of_mem (slot_some w).1)⟩) fun _ _ c => (table_ne_own c.symm).elim
  · rw [put_ne _ _ (f.2.1 k p u), put_ne _ _ (by nofun)]; exact h.same z f
  · rw [put_ne _ _ base_ne_own, put_ne _ _ (by nofun)]; exact h.base y' u'
  · by_cases c : (k', p', u') = (k, p, u)
    · cases c; rw [put_self, w, Option.bind_some, put_self]; rfl
    rw [put_ne _ _ fun d => c (by obtain ⟨d', rfl, rfl⟩ := ownCell_inj lt' lt (Sum.inr.inj (Sum.inl.inj d)); cases d'; rfl), h.own _ _ _ lt']
    cases w' : slot b.nums (p', k') with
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
theorem tie_point (mean : Mean o) {p : PairPoint} (read : ∀ n, p.1 = .inr n → Read s n p.2) (out : ∀ e ∈ b.nums, e.1.mine = p → OnBytes.Opened F e.2.1.1) :
    Tie (belowLaw G) (bothLaw G m) o (Tabs late s F a b t) (Chest.read peek p) (seen side b p) := fun K K' u T T' h => by
  unfold seen
  cases w : b.fixed.lookup p with
  | some v =>
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 w
    rw [known_then (h.right (p, v) (by rw [e]; simp))]; exact u v T T' h
  | none =>
    obtain ⟨k | n, y⟩ := p
    · exact tie_free mean (z := .inl (.inr (.base (.half k y)))) free_half nofun K K' u T T' h
    · refine tie_free mean (z := .inl (.inr (.table n y))) (free_table fun e m d => ?_)
        (fun _ _ c => by cases c; exact read n rfl) K K' u T T' h
      have := h.there e m (out e m d); rw [d, w] at this; cases this
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
