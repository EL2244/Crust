import Shamir.Protocol.Layout
import Shamir.Protocol.CompleteDefs
import Shamir.Protocol.Basic
import Shamir.Protocol.Paths
import Shamir.Protocol.PrivacyAlg
import Rep3.Protocol.Check
/-! Honest members make no errors in products and reshares. -/
namespace Faest.Shamir
namespace Exact
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell)
open List (finRange range)
open Paths
variable {n : Nat} {G : Committee n} {F : Full G} {C : Choice n} {P : Program} {D : Nat}

theorem find_zipIdx {α β : Type} [DecidableEq β] (f : α → β) {l : List α} (nd : (l.map f).Nodup) {t e} (h : l[t]? = some e) (k) :
    (l.zipIdx k).find? (fun x => decide (f x.1 = f e)) = some (e, k + t) := by
  induction l generalizing t k with
  | nil => cases h
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    cases t with
    | zero => cases h; simp
    | succ t =>
      have ne : f x ≠ f e := fun y => nd.1 (y ▸ List.mem_map_of_mem (List.mem_of_getElem? h))
      rw [List.zipIdx_cons, List.find?_cons_of_neg (by simpa using ne), ih nd.2 h]
      congr 2; omega

theorem eq_of_name {ps : List Product} (nd : (ps.map (·.name)).Nodup) {p q} (hp : p ∈ ps) (hq : q ∈ ps) (e : q.name = p.name) : q = p := by
  induction ps with
  | nil => cases hp
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hq') nd.1
    · exact absurd (e ▸ List.mem_map_of_mem (f := (·.name)) hp') nd.1
    · exact ih nd.2 hp' hq'

theorem named_filter {ps : List Product} (nd : (ps.map (·.name)).Nodup) {p} (hp : p ∈ ps) (f : Product → Bool) :
    named (ps.filter f) p.name = if f p then some p else none := by
  cases e : named (ps.filter f) p.name with
  | none =>
    rw [named, List.find?_eq_none] at e
    have := e p
    cases h : f p <;> simp_all
  | some q =>
    have a := List.mem_filter.1 (List.mem_of_find?_eq_some e)
    have b := List.find?_some e
    obtain rfl := eq_of_name nd hp a.1 (by simpa using b)
    simp [a.2]

theorem named_self {ps : List Product} (nd : (ps.map (·.name)).Nodup) {p} (hp : p ∈ ps) : named ps p.name = some p := by
  have := named_filter nd hp fun _ => true
  rwa [List.filter_eq_self.2 fun _ _ => rfl] at this

/-- The values of the wires before step r. -/
def plain (F : Full G) (r : Nat) (i : Fin n) : State := ⟨fun w => value (F.sharing r (.wire w)), (F.state r i).pub⟩

structure Ctx (F : Full G) (C : Choice n) (P : Program) (D : Nat) : Prop where
  good : F.Good C P D
  honest : F.AllHonest
  mat : HonestMaterial F
  st : ∀ r, HonestState F r

namespace Ctx
variable (X : Ctx F C P D)
include X

theorem get {l : Lin} (a : l.Affine) (r i) :
    G.scheme.valid (fun j => (F.me r j).get l) = true ∧ value (fun j => (F.me r j).get l) = l (plain F r i) := by
  let pub := (F.state r i).pub
  let φ (x : Wire → K) : K := l ⟨x, pub⟩ + l ⟨fun _ => 0, pub⟩
  have add : Pv.Add φ := fun M N => by simp only [φ, a pub M N]; grind
  have e : (fun j => (F.me r j).get l) = fun j k => φ (fun w => F.sharing r (.wire w) j k) + G.scheme.unit.scale (l ⟨fun _ => 0, pub⟩) j k := by
    funext j k
    simp only [Me.get, Full.me_toLocal, Full.me_i, (X.st r).pub j i, φ, Table.scale, Full.sharing, pub]
    cases G.scheme.unit j k <;> simp <;> grind
  rw [e]
  refine ⟨Scheme.valid_add (add.valid _ _ fun w => (X.st r).valid _) (X.good.laws.unit _).1, ?_⟩
  rw [value_add, add.value, (X.good.laws.unit _).2]
  simp only [φ, plain, pub]; grind

theorem operand (p : Product) {l : Lin} (a : l.Affine) (r i) :
    G.scheme.valid (fun j => (F.me r j).operand p l) = true ∧ value (fun j => (F.me r j).operand p l) = p.field.proj (l (plain F r i)) :=
  ⟨Scheme.valid_map (additive_proj _) (X.get a r i).1, (value_map (additive_proj _) _).trans (congrArg _ (X.get a r i).2)⟩

theorem drawn {r t e} (h : (F.op r).draws[t]? = some e) (i inbox) :
    ((F.me r i).drawn (F.op r) inbox).share e.1 = (F.me r i).shamirShare (F.op r) inbox e.2 t ∧
    ((F.me r i).drawn (F.op r) inbox).plus e.1 = (F.me r i).additiveShare (F.op r) e.2 t := by
  have := find_zipIdx (·.1) (X.good.draws_nodup r) h 0
  simp only [Me.drawn, this, Option.elim_some, Nat.zero_add, and_self]

theorem words {r op} {p : Product} (a : ∀ l ∈ p.operands, l.Affine) (i) : (sum fun j => (F.me r j).word op p) = p.value (plain F r i) +
    if p.masked then value (F.sharing r (.wire (.mask p.name)))
    else sum fun j => (F.me r j).additiveShare op p.field (((ordinary op.products).map (·.name)).idxOf p.name) := by
  have x := X.operand p (a p.x (by simp [Product.operands])) r i
  have y := X.operand p (a p.y (by simp [Product.operands])) r i
  have z := X.operand p (a p.a (by simp [Product.operands])) r i
  simp only [Me.word, sum_add]
  rw [X.good.laws.product _ _ x.1 y.1, x.2, y.2, Product.value, ← z.2]
  congr 1
  cases p.masked
  · rfl
  · simp only [ite_true, sum_add, Full.me_toSource, X.mat.zero, K.add_zero]; rfl

theorem heard {r ps k v u p} (e : F.op r = .layer ps k v u) (hp : p ∈ ps) {i}
    (h : p.masked = true ∨ if v then k.has p i = true else G.scheme.court (k.first p.name) i = true) :
    (F.inbox r i).total p.field (.product p.name) =
      if toKings ps v p.name then k.part p i (sum fun j => (F.me r j).word (.layer ps k v u) p) else sum fun j => (F.me r j).word (.layer ps k v u) p := by
  have nd := X.good.layer_nodup r
  have wf := fun j => X.good.word_field (r := r) (p := p) (by rw [e]; exact hp) j
  rw [e] at nd wf
  replace nd : (ps.map (·.name)).Nodup := nd
  rw [map_sum (k.part_add p i)]
  have one (j) : p.field.proj (F.inbox r i j (.product p.name)) =
      if toKings ps v p.name then k.part p i ((F.me r j).word (.layer ps k v u) p) else (F.me r j).word (.layer ps k v u) p := by
    rw [Full.inbox_honest (X.honest j) (Full.forces_of_not_opening (by rw [e]; rfl) i), e, ite_eq_left]
    · simp only [Me.content, named_self nd hp, Option.elim_some]
      split
      · exact k.proj_part ..
      · exact wf j
    · exact List.mem_append_right _ (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simpa using h⟩, rfl⟩)
  simp only [Inbox.total, one]
  split <;> rfl

theorem product {r ps k v u p} (e : F.op r = .layer ps k v u) (e' : F.op (r + 1) = .settle ps k v) (hp : p ∈ ps)
    (a : ∀ l ∈ p.operands, l.Affine) (i) : value (F.sharing (r + 2) (.wire (.result p.name))) = p.value (plain F r i) := by
  have nd := X.good.layer_nodup r
  rw [e] at nd
  replace nd : (ps.map (·.name)).Nodup := nd
  have W := X.words (r := r) (op := .layer ps k v u) a i
  simp only [Op.products] at W
  cases m : p.masked
  · have mem : p ∈ ordinary ps := List.mem_filter.2 ⟨hp, by simp [m]⟩
    have lt : ((ordinary ps).map (·.name)).idxOf p.name < (ordinary ps).length := by
      simpa using List.idxOf_lt_length_iff.2 (List.mem_map_of_mem (f := (·.name)) mem)
    have at' : (ordinary ps)[((ordinary ps).map (·.name)).idxOf p.name] = p := by
      refine eq_of_name nd hp (List.mem_filter.1 (List.getElem_mem lt)).1 ?_
      have := List.getElem_idxOf (x := p.name) (xs := (ordinary ps).map (·.name)) (by simpa using lt)
      rwa [List.getElem_map] at this
    have dr : (F.op r).draws[((ordinary ps).map (·.name)).idxOf p.name]? = some (.wire (.result p.name), p.field) := by
      rw [e]; simp [Op.draws, results, lt, at']
    have mat := (X.mat.double r _ _ dr).2
    generalize ((ordinary ps).map (·.name)).idxOf p.name = t at *
    have s1 (j) : (F.state (r + 1) j).share (.wire (.result p.name)) = (F.me r j).shamirShare (.layer ps k v u) (F.inbox r j) p.field t := by
      have := (X.drawn dr j (F.inbox r j)).1
      rw [Full.state_succ (X.honest j)]
      rw [e] at this ⊢
      simp only [Me.update, Three.maskedOf, named_filter nd hp, m]
      exact this
    have h1 (j) : (F.state (r + 1) j).heard p.name = (F.inbox r j).total p.field (.product p.name) := by
      rw [Full.state_succ (X.honest j), e]
      simp only [Me.update, named_self nd hp, Option.elim_some]
    have fld : p.field.proj (sum fun j => (F.me r j).word (.layer ps k v u) p) = sum fun j => (F.me r j).word (.layer ps k v u) p :=
      sum_mem _ fun j => by have := X.good.word_field (r := r) (p := p) (by rw [e]; exact hp) j; rwa [e] at this
    have tk : toKings ps v p.name = v := by simp [toKings, Three.maskedOf, named_filter nd hp, m]
    generalize hw : (sum fun j => (F.me r j).word (.layer ps k v u) p) = w at *
    have s2 : F.sharing (r + 2) (.wire (.result p.name)) = fun j q => (F.me r j).shamirShare (.layer ps k v u) (F.inbox r j) p.field t q +
        sum fun l => (G.scheme.one (G.scheme.court l)).scale (if v then k.part p l w else times (l = k.first p.name) w) j q := by
      funext j q
      rw [Full.sharing, Full.state_succ (X.honest j), e']
      simp only [Me.update, ordinary, named_filter nd hp, m, Me.drawn, Op.draws, List.zipIdx_nil, List.find?_nil, Option.elim_none,
        Bool.not_false, ite_true, Option.elim_some, Full.me_toLocal, Full.me_i, s1]
      refine congrArg _ (sum_congr fun l => ?_)
      cases c : G.scheme.court l j
      · rw [(X.good.laws.forCourt _).scale_outside _ c, (X.good.laws.forCourt _).scale_outside _ c]
      congr 1
      cases v
      · by_cases f : l = k.first p.name
        · subst f
          have := X.heard e hp (i := j) (.inr (by simpa using c))
          simp only [tk, hw] at this
          simp [h1, this]
        · simp [f]
      · rw [ite_eq_left rfl, ite_eq_left rfl, Full.inbox_honest (X.honest _) (Full.forces_of_not_opening (by rw [e']; rfl) j), e']
        cases has : k.has p l
        · rw [Kings.part_of_not_has has, ite_eq_right, Subfield.proj_zero]
          intro x
          obtain ⟨p', x, y⟩ := List.mem_map.1 x
          obtain ⟨x, z⟩ := List.mem_filter.1 x
          have same : p' = p := eq_of_name nd hp (List.mem_filter.1 x).1 (Key.product.inj y)
          rw [same] at z
          simp [has] at z
        · rw [ite_eq_left (show _ ∈ G.keys (.settle ps k true) l j from List.mem_map.2 ⟨p, List.mem_filter.2 ⟨mem, by simp [c, has]⟩, rfl⟩)]
          have := X.heard e hp (i := l) (.inr (by simpa using has))
          simp only [tk, hw] at this
          simp [Me.content, h1, this]
    have all : (sum fun l => if v then k.part p l w else times (l = k.first p.name) w) = w := by
      cases v
      · exact (sum_single (k.first p.name) fun l ne => by simp [ne]).trans (by simp)
      · exact (X.good.fits.pieces ps k u (e ▸ Paths.opAt_mem (Paths.lt_of_opAt e)) p mem w).trans fld
    rw [s2, value_add, value_sum]
    simp only [((X.good.laws.forCourt _).one _).2]
    rw [all, W, m]
    simp only [e] at mat
    rw [mat]; simp only [Bool.false_eq_true, ite_false]; grind
  · have s2 : F.sharing (r + 2) (.wire (.result p.name)) = fun j q => F.sharing r (.wire (.mask p.name)) j q +
        G.scheme.unit.scale (sum fun j => (F.me r j).word (.layer ps k v u) p) j q := by
      funext j q
      rw [Full.sharing, Full.state_succ (X.honest j), e']
      simp only [Me.update, ordinary, named_filter nd hp, m, Me.drawn, Op.draws, List.zipIdx_nil, List.find?_nil, Option.elim_none,
        Bool.not_true, Bool.false_eq_true, ite_false, Full.me_toLocal]
      rw [Full.state_succ (X.honest j), e]
      simp only [Me.update, Three.maskedOf, named_filter nd hp, m, ite_true, Option.elim_some, X.heard e hp (.inl m),
        toKings_masked (List.mem_filter.2 ⟨hp, m⟩ : p ∈ Three.maskedOf ps), Bool.false_eq_true, ite_false]
      rfl
    rw [s2, value_add, (X.good.laws.unit _).2, W, m]
    simp only [ite_true]; grind

theorem cells {r q ps} (a : ∀ p ∈ ps, ∀ l ∈ p.operands, l.Affine) (i c) : G.scheme.valid (F.cells r q ps c) = true ∧
    (∀ t, c = .x t ∨ c = .y t ∨ c = .z t → value (F.cells r q ps c) = Memory.load ps (· (plain F r i)) c) := by
  have res (m) : Lin.Affine (·.val (.result m)) := fun _ _ _ => (K.add_zero _).symm
  have one (t : Nat) (f : Product → Lin) (hf : ∀ p : Product, f p ∈ p.operands) :
      G.scheme.valid (fun j k => ps[t]?.elim 0 fun p => p.field.proj ((F.me r j).get (f p) k)) = true ∧
      value (fun j k => ps[t]?.elim 0 fun p => p.field.proj ((F.me r j).get (f p) k)) = ps[t]?.elim 0 fun p => p.field.proj (f p (plain F r i)) := by
    cases e : ps[t]? with
    | none => exact ⟨Scheme.valid_zero, value_zero⟩
    | some p => exact X.operand p (a p (List.mem_of_getElem? e) _ (hf p)) r i
  cases c with
  | x t => exact (one t (·.x) (by simp [Product.operands])).imp id fun h _ _ => h
  | y t => exact (one t (·.y) (by simp [Product.operands])).imp id fun h _ _ => h
  | z t =>
    have u : F.cells r q ps (.z t) = fun j k => ps[t]?.elim 0 fun p =>
        (F.me r j).get (·.val (.result p.name)) k + (F.me r j).operand p p.a k := rfl
    simp only [u, Memory.load]
    cases e : ps[t]? with
    | none => exact ⟨Scheme.valid_zero, fun _ _ => value_zero⟩
    | some p =>
      have u := X.get (res p.name) r i
      have w := X.operand p (a p (List.mem_of_getElem? e) p.a (by simp [Product.operands])) r i
      exact ⟨Scheme.valid_add u.1 w.1, fun _ _ => by simp only [Option.elim_some]; rw [value_add, u.2, w.2]⟩
  | reshared s slot => exact ⟨(X.st r).valid _, nofun⟩
  | part l => exact ⟨(X.st r).valid _, nofun⟩

theorem reshare {r q p ps s slot} (e : F.op r = .reshare q p ps s) (hs : slot ∈ p.slots s) :
    F.sharing (r + 1) (.reshared q s slot) = fun j k => F.sharing r (.reshared q s slot) j k +
      G.scheme.unit.scale (sum fun l => (F.me r l).reshareWord q p ps s slot) j k := by
  funext j k
  have lt := List.idxOf_lt_length_iff.2 hs
  rw [Full.sharing, Full.state_succ (X.honest j), e]
  simp only [Me.update, Me.drawn, Op.draws, List.zipIdx_nil, List.find?_nil, Option.elim_none, hs, and_self, ite_true, Full.me_toLocal, Full.me_i]
  congr 2
  refine sum_congr fun l => ?_
  rw [Full.inbox_honest (X.honest l) (Full.forces_of_not_opening (by rw [e]; rfl) j), e, ite_eq_left, Subfield.proj_big]
  · simp [Me.content, List.getD, lt]
  · exact List.mem_map_of_mem (List.mem_range.2 lt)

end Ctx

theorem exact (X : Ctx F C P D) {r q p ps c₀} (i) (e : F.op r = .verify q p ps c₀) :
    p.HasErrors ps ((F.state r i).tosses q) (F.memory r q ps) fun _ => 0 := by
  have g := X.good
  obtain ⟨a, b, br, hr, rfl, rfl, rfl, -⟩ := g.place e
  have ck := g.checkAt br
  have pr₀ : pos C.settings P.inputs a ≤ r := by have := pos_le_start C.settings P.inputs a (last C.settings a); unfold verifyAt at hr; omega
  have cf := Three.checkStep _ _ (g.plan br)
  have src (u) (hu : u ∈ unchecked a) : ∃ a₁ us c, a = a₁ ++ .layer us :: c ∧ u ∈ us := by
    obtain ⟨j, hj, hv⟩ := List.mem_flatMap.1 (Three.Val.unchecked_sub hu)
    obtain ⟨a₁, c, rfl⟩ := List.append_of_mem hj
    cases j <;> first | exact ⟨_, _, _, rfl, hv⟩ | cases hv
  have avail (u) (hu : u ∈ unchecked a) : ∀ l ∈ u.operands, l.Available P.inputs a := by
    obtain ⟨a₁, us, c, rfl, m⟩ := src u hu
    exact fun l hl => Three.Val.available_mono
      (Three.Priv.available_at g.wellFormed (i := .layer us) (b := c ++ .check :: b) (by simp [br]) m l hl)
  have aff (u) (hu : u ∈ unchecked a) (l) (hl : l ∈ u.operands) := (avail u hu l hl).1
  have mem (s c) : F.memory s a.length (unchecked a) c = value (F.cells s a.length (unchecked a) c) := g.worth_valid (X.cells aff i c).1
  have ld (t) (c) (h : c = .x t ∨ c = .y t ∨ c = .z t) := (mem r c).trans ((X.cells (q := a.length) aff i c).2 t h)
  refine ⟨⟨plain F r i, fun t => ⟨ld t _ (.inl rfl), ld t _ (.inr (.inl rfl))⟩⟩, fun t => ?_, fun s slot hs m => ?_⟩
  · rw [ld t _ (.inl rfl), ld t _ (.inr (.inl rfl)), ld t _ (.inr (.inr rfl))]
    simp only [Memory.load]
    cases x : (unchecked a)[t]? with
    | none => simp
    | some u =>
      have hu := List.mem_of_getElem? x
      obtain ⟨a₁, us, c, ea, m⟩ := src u hu
      have b₁ : F.branch C = a₁ ++ .layer us :: (c ++ .check :: b) := by simp [br, ea]
      have le := pos_lt C.settings P.inputs a₁ (.layer us) c
      rw [← ea, show (C.settings.ops P.inputs a₁ (.layer us)).length = 2 from rfl] at le
      have pr := X.product (g.op_pos (k := 0) b₁ (ops_pos ..)) (g.op_pos (k := 1) b₁ (Nat.lt_succ_self 1)) m (aff u hu) i
      have ps2 : pos C.settings P.inputs (a₁ ++ [.layer us]) = pos C.settings P.inputs a₁ + 0 + 2 := pos_snoc ..
      have keep : F.sharing r (.wire (.result u.name)) = F.sharing (pos C.settings P.inputs a₁ + 0 + 2) (.wire (.result u.name)) := by
        funext j
        rw [← ps2]
        exact g.wire_stable (r := r) (a := a₁ ++ [.layer us]) (b := c ++ .check :: b) (by simp [b₁])
          (.inr ⟨u, by simp [products, Instr.products, m], rfl⟩) (by omega) j
      have same (l) (hl : l ∈ u.operands) : l (plain F (pos C.settings P.inputs a₁ + 0) i) = l (plain F r i) := by
        have av := Three.Priv.available_at g.wellFormed b₁ m l hl
        rw [← (X.get av.1 _ i).2, ← (X.get av.1 _ i).2]
        exact congrArg _ (funext fun j => (g.get_stable (r := r) b₁ av (by omega) j).symm)
      rw [← keep, Product.value, same u.x (by simp [Product.operands]), same u.y (by simp [Product.operands]),
        same u.a (by simp [Product.operands])] at pr
      simp only [Option.elim_some]
      rw [show (plain F r i).val (.result u.name) = _ from pr]
      grind
  · have es := ck.reshare s hs
    have lt := main_lt_verify C.settings P.inputs a (m := 2 * s + 1) (by unfold last; omega)
    have ge : pos C.settings P.inputs a ≤ mainAt C.settings P.inputs a (2 * s + 1) := by
      have := pos_le_start C.settings P.inputs a (2 * s + 1)
      have := start_le_take C.settings P.inputs a (2 * s + 1)
      have := take_lt_main C.settings P.inputs a (2 * s + 1)
      omega
    rw [← hr] at lt
    generalize mainAt C.settings P.inputs a (2 * s + 1) = u at es lt ge
    generalize C.settings.plan a = p at *
    replace es : F.op u = .reshare a.length p (unchecked a) s := es
    obtain ⟨t₀, id, rfl, tk⟩ := g.reshare_takes es m
    obtain ⟨a', i', b', m', extra, br', cert, inx, lt', dw⟩ := g.taken_source tk
    have d : F.op (start C.settings P.inputs a' m') = _ := (g.certAt br' cert).draw
    generalize start C.settings P.inputs a' m' = b₀ at lt' dw d
    have inn : (Item.stock id, Subfield.big) ∈ (F.op b₀).draws := by rw [d]; exact List.mem_append_left _ inx
    obtain ⟨t, dr⟩ := List.mem_iff_getElem?.1 inn
    have first (j) : (F.state (b₀ + 1) j).share (.stock id) = (F.me b₀ j).shamirShare (F.op b₀) (F.inbox b₀ j) .big t ∧
        (F.state (b₀ + 1) j).plus (.stock id) = (F.me b₀ j).additiveShare (F.op b₀) .big t := by
      have := X.drawn dr j (F.inbox b₀ j)
      rw [Full.state_succ (X.honest j)]
      rw [d] at this ⊢
      exact this
    have sh : F.sharing (t₀ + 1) (.reshared a.length s slot) = fun j => (F.me b₀ j).shamirShare (F.op b₀) (F.inbox b₀ j) .big t := by
      funext j
      rw [← (first j).1, Full.sharing, (g.taken_share tk j).1]
      exact g.drawn_stable dw nofun (by omega) j
    have pl (j) : (F.state (t₀ + 1) j).plus (.reshared a.length s slot) = (F.me b₀ j).additiveShare (F.op b₀) .big t := by
      rw [← (first j).2, (g.taken_share tk j).2]; exact g.plus_stable dw (by omega) j
    have fin : F.cells r a.length (unchecked a) (.reshared s slot) = F.sharing (t₀ + 1 + 1) (.reshared a.length s slot) := by
      funext j
      exact g.reshared_stable tk (by omega) j
    have ts (j) : p.sum ((F.state (t₀ + 1) j).tosses a.length) s = p.sum ((F.state r i).tosses a.length) s := by
      refine cf.sumTosses _ _ _ fun u hu => ?_
      rw [(X.st _).tosses j i, (g.reshare_reads es (r := r) (by omega) i).1 u hu]
    have mat := (X.mat.double b₀ _ _ dr).2
    simp only at mat
    have words : (sum fun l => (F.me (t₀ + 1) l).reshareWord a.length p (unchecked a) s slot) =
        Three.inner (p.sum ((F.state r i).tosses a.length) s slot) (F.memory (t₀ + 1) a.length (unchecked a)) +
          sum fun j => (F.me b₀ j).additiveShare (F.op b₀) .big t := by
      simp only [Me.reshareWord, Full.me_toLocal, ts, pl, sum_add]
      rw [funext (mem _), ← Pv.inner_sum g.laws _ (cf.sumAdditive _ s slot) _ fun c => (X.cells aff i c).1]
      rfl
    have ops (t) (c) (h : c = .x t ∨ c = .y t) : F.cells (t₀ + 1) a.length (unchecked a) c = F.cells r a.length (unchecked a) c := by
      funext j k
      have st (u) (hu : u ∈ unchecked a) (l) (hl : l ∈ u.operands) : (F.me (t₀ + 1) j).get l = (F.me r j).get l := by
        rw [g.get_stable br (avail u hu l hl) (by omega), g.get_stable br (avail u hu l hl) (r := r) (by omega)]
      rcases h with rfl | rfl <;> simp only [Full.cells, Me.memory, Memory.load] <;> cases x : (unchecked a)[t]? <;>
        simp only [Option.elim] <;> rw [st _ (List.mem_of_getElem? x) _ (by simp [Product.operands])]
    have rd := cf.sumReads ((F.state r i).tosses a.length) s slot (F.memory (t₀ + 1) a.length (unchecked a))
      (F.memory r a.length (unchecked a)) hs m
      (fun t => ⟨congrArg F.worth (ops t _ (.inl rfl)), congrArg F.worth (ops t _ (.inr rfl))⟩) fun z l => congrArg F.worth (by
        funext j
        exact ((g.reshare_reads es (r := r) (by omega) j).2.1 z l).symm)
    rw [mem, fin, X.reshare es m, value_add, (g.laws.unit _).2, sh, mat, words]
    have : Three.inner (p.sum ((F.state r i).tosses a.length) s slot) (F.memory (t₀ + 1) a.length (unchecked a)) =
        Three.inner (p.sum ((F.state r i).tosses a.length) s slot) (F.memory r a.length (unchecked a)) :=
      total_congr fun u hu => by rw [(rd u hu).1, (rd u hu).2]
    rw [this]; grind

end Exact

theorem exactStep (hm : MaterialStep) (hs : StateStep) : ExactStep := fun n G F C P D g h _ _ _ _ _ i e =>
  Exact.exact ⟨g, h, hm n G F C P D g h, hs n G F C P D g h⟩ i e

end Faest.Shamir
