import Shamir.Protocol.ValueCheck
/-! An opening reveals the output of the program. -/
namespace Faest.Shamir.Val
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses Secret CheckStep CheckFacts)
open List (finRange range)
open Paths Full
variable {n : Nat} {G : Committee n} {F : Full G} {C : Choice n} {P : Program} {D : Nat} {sent : Sent n}
local notation "at'" => pos C.settings P.inputs

theorem input_share (g : F.Good C P D) {a b} (l : b < P.inputs a) (j) :
    (F.state 1 j).share (.wire (.input a b)) = (F.source 0 j).inputShare (F.inbox 0 j) a b := by
  rw [state_raw, g.op_zero]
  simp only [Me.update, mem_inputBits.2 l, ite_true]; rfl

theorem input_value (g : F.Good C P D) (a b) :
    F.worth (F.sharing 1 (.wire (.input a b))) = .ofBool ((F.inputs P a).getLsbD b) := by
  by_cases l : b < P.inputs a
  · simp only [Full.inputs, Roles.inputs, getLsbD_bvOfFn, l, decide_true, Bool.true_and]
    cases o : F.corrupt (G.roles.owner a b)
    · simp only [Bool.false_eq_true, ite_false]
      have lc := g.laws.forCourt (G.roles.owner a b)
      let s := F.source 0 (G.roles.owner a b)
      let v : K := .ofBool ((F.input (G.roles.owner a b) a).getD b false)
      have e (j) (hj : F.Honest j) : F.sharing 1 (.wire (.input a b)) j = fun p => Subfield.F2.proj (s.deal .F2 v b a j p) := by
        funext p
        rw [sharing, input_share g l]
        simp only [Source.inputShare, Source.dealt]
        cases c : G.scheme.court (G.roles.owner a b) j
        · have hid : hidden F.corrupt (.share (G.roles.owner a b) j) = true := by
            simp only [hidden, List.all_eq_true, StreamId.heldBy]
            intro k _
            cases z : F.corrupt k
            · rfl
            · have : G.roles.owner a b ≠ k := fun e => by rw [e, z] at o; cases o
              have : j ≠ k := fun e => by rw [Full.Honest, e, z] at hj; cases hj
              simp [*]
          simp only [source, c, Bool.false_eq_true, ite_false, Source.deal, s, lc.scale_outside _ c, (lc.fill _).2.2 j c, K.zero_add,
            Source.read, g.same _ hid j (G.roles.owner a b)]
          exact (s.read_field ..).symm
        · have mem : Key.input a b p ∈ G.keys (.input (inputBits P.inputs) C.settings.first) (G.roles.owner a b) j := by
            simp only [Committee.keys, List.mem_flatMap, List.mem_filter, List.mem_map]
            exact ⟨(a, b), ⟨mem_inputBits.2 l, by simp [c]⟩, p, List.mem_finRange p, rfl⟩
          have : F.inbox 0 j (G.roles.owner a b) (.input a b p) = s.deal .F2 v b a j p := by
            rw [inbox_honest o (forces_of_not_opening (by rw [g.op_zero]; rfl) j), g.op_zero, ite_eq_left mem]
            rfl
          simp only [source, c, ite_true, this]
      have vv : value (s.deal .F2 v b a) = v := by
        refine (value_add ..).trans ?_
        have lc' : G.scheme.LawsFor (G.scheme.court s.i) := lc
        rw [(lc'.one v).2, (lc'.fill _).2.1, K.add_zero]
      rw [g.worth_congr e, worth_map (additive_proj _), g.worth_valid (y := s.deal .F2 v b a) (Scheme.valid_add (lc.one v).1 (lc.fill _).1)]
      exact (congrArg _ vv).trans (Subfield.proj_ofBool ..)
    · simp only [ite_true, extract, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range l, Option.map, Option.getD, o,
        Bool.true_and]
      rw [← Subfield.proj_F2, ← g.worth_mem .F2 (x := F.sharing 1 _) fun j _ => by rw [sharing, input_share g l]; exact Source.inputShare_field _ _ a b]
      refine congrArg _ (g.worth_congr fun j hj => ?_)
      have ne : G.roles.owner a b ≠ j := fun e => by rw [Full.Honest, ← e, o] at hj; cases hj
      rw [sharing, input_share g l, state_raw]
      unfold inbox message messageOf got me source
      rw [g.op_zero]
      simp only [op, opAt, List.getD_cons_zero, Me.update, mem_inputBits.2 l, ite_true, Source.inputShare, o,
        Committee.place, List.take_zero, List.countP_nil]
      rfl
  · simp only [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt l)]
    refine (g.worth_congr (y := fun _ _ => 0) fun j _ => ?_).trans worth_zero
    rw [sharing, state_raw, g.op_zero]
    simp only [Me.update, mt mem_inputBits.1 l, ite_false]

theorem checked {a : List Instr} (u : unchecked a = []) {p} (m : p ∈ products a) : ∃ a₁ a₂, a = a₁ ++ .check :: a₂ ∧ p ∈ unchecked a₁ := by
  suffices p ∈ unchecked a ∨ ∃ a₁ a₂, a = a₁ ++ .check :: a₂ ∧ p ∈ unchecked a₁ from this.resolve_left (by simp [u])
  clear u
  induction a using Three.Val.snoc_ind with
  | nil => cases m
  | snoc a i ih =>
    rw [Three.Val.products_append, List.mem_append] at m
    rw [Order.unchecked_snoc]
    rcases m with m | m
    · rcases ih m with z | ⟨a₁, a₂, rfl, z⟩
      · cases i <;> first | exact .inl (List.mem_append_left _ z) | exact .inr ⟨a, [], rfl, z⟩
      · exact .inr ⟨a₁, a₂ ++ [i], by simp, z⟩
    · cases i <;> simp_all [products, Instr.products]

theorem result_value (g : F.Good C P D) {a b r i p} (h : F.branch C = a ++ b) (u : unchecked a = []) (l : at' a ≤ r) (x : F.reach sent r i)
    (nb : ¬ F.Bad sent) (m : p ∈ products a) : (clear F r i).val (.result p.name) = p.value (clear F r i) := by
  obtain ⟨a₁, a₂, rfl, mp⟩ := checked u m
  have h1 : F.branch C = a₁ ++ .check :: (a₂ ++ b) := by rw [h]; simp
  have p1 := pos_lt C.settings P.inputs a₁ .check a₂
  rw [length_check] at p1
  have p0 := (atVerify C P a₁).pos
  obtain ⟨t, lt, rfl⟩ := List.getElem_of_mem mp
  have x1 := Order.mono (s := verifyAt C.settings P.inputs a₁ + 1) (by omega) x
  obtain ⟨e1, e2, e3⟩ := memory_load g h1 (atVerify ..) x1.1 (fun c => nb (.inl c)) t
  have eq := Classical.byContradiction fun ne => nb (.inr (.inr ⟨_, _, _, _, _, i, (g.checkAt h1).verify, x1, t, ne⟩))
  rw [e1, e2, e3] at eq
  simp only [Memory.load, List.getElem?_eq_getElem lt, Option.elim] at eq
  have mp' := Three.Val.unchecked_sub mp
  have w (v) (y : at' a₁ ≤ v) (w) (d : Made P.inputs a₁ w) : (clear F v i).val w = (clear F (at' a₁) i).val w :=
    congrArg F.worth (funext fun j => g.wire_stable h1 d y j)
  have same : Three.Val.Same P.inputs a₁ (clear F r i) (clear F (verifyAt C.settings P.inputs a₁) i) :=
    ⟨fun v d => (w r (by omega) v (.inl d)).trans (w _ (by omega) v (.inl d)).symm,
     fun v d => (g.pub_stable h1 d (by omega) i).trans (g.pub_stable h1 d (by omega) i).symm⟩
  rw [same.value (Three.Val.fine (h1 ▸ g.wellFormed) mp'), w r (by omega) _ (.inr ⟨_, mp', rfl⟩),
    ← w (verifyAt C.settings P.inputs a₁) (by omega) _ (.inr ⟨_, mp', rfl⟩), Product.value, ← eq]
  grind

theorem sol (g : F.Good C P D) {coins : Nat → Bool} (hc : F.HasCoins coins) {a b r i} (h : F.branch C = a ++ b) (u : unchecked a = [])
    (l : at' a ≤ r) (x : F.reach sent r i) (nb : ¬ F.Bad sent) (ag : F.Agreed r) :
    Three.Val.Sol (fun a => (F.inputs P a).getLsbD) (fun j v => v = .ofBool (coins j)) a (clear F r i) fun _ => 0 where
  input s k := by
    have := pos_pos C.settings P.inputs a
    rw [← input_value g]
    exact congrArg F.worth (funext fun j => g.input_stable (by omega) s k j)
  coin j m := by
    obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem m
    have e : F.op (at' a₁) = .draw [(.wire (.coin j), .F2)] (C.settings.supply a₁ 0) := by rw [op, g.path_eq, h, List.append_assoc]; exact coinAt ..
    have := pos_lt C.settings P.inputs a₁ (.coin j) a₂
    have := ops_pos C.settings P.inputs a₁ (.coin j)
    rw [← hc _ j _ e]
    exact congrArg F.worth (funext fun k => g.drawn_wire e ⟨.F2, by rw [e]; exact .head _⟩ (by omega) k)
  mask m A d := g.worth_mem A fun j _ => g.wire_field h (w := .mask m) d r j
  result p m := by rw [result_value g h u l x nb m, K.add_zero]
  pub p m k := by
    have : (clear F r i).val (.result p.name) = (clear F r i).val (.mask p.name) + (F.state r i).pub p.name := by
      show F.worth _ = F.worth _ + _
      rw [← g.worth_unit ((F.state r i).pub p.name), ← worth_add]
      exact g.worth_congr fun j hj => funext fun q => by rw [masked_result g h m k l, ag j i hj (Order.honest x)]
    rw [this]; simp only [clear]; grind

theorem fit_getD {m} {o : Bits} {x : List Lin} {s k} (e : Three.fit x.length (o.drop m) = readBits x s) (l : k < x.length) :
    o.getD (m + k) false = K.bit (x[k] s) := by
  have := congrArg (·[k]?) e
  simpa [Three.fit, readBits, l, List.getElem?_drop] using this

theorem opens (g : F.Good C P D) (coins : BitVec P.coins) {r i} (hc : F.HasCoins coins.getLsbD)
    (ho : F.out.opened = (P.run (F.inputs P) coins).opened) (o : (F.op r).isOpening = true) (x : F.reach sent r i) (nb : ¬ F.Bad sent)
    (j k) (hk : k < G.shows j (F.op r)) : F.worth (F.secret r j k) = (G.targets (P.run (F.inputs P) coins) j (F.op r)).getD k 0 := by
  obtain ⟨a, ins, b, h, oi, hr, e⟩ := opening_place g o
  have ag := agreed_opening g o x fun c => nb (.inl c)
  have wf := h ▸ g.wellFormed
  have ok := wf.allowed a ins b rfl
  have u : unchecked a = [] := by rcases e with ⟨_, _, rfl, -⟩ | ⟨_, rfl, -⟩ <;> exact ok.1
  have s := (sol g hc h u (by omega) x nb ag).same wf
  have run := g.valid.listing.computes (F.inputs P) coins fun m => (clear F r i).val (.mask m)
  have sp := Three.Val.run_split _ _ C.listing _ ((congrArg (Three.follow C.listing ·.opened) run).trans ((congrArg (Three.follow C.listing) ho.symm).trans h))
  rw [run] at sp
  have val {l : Lin} (av : l.Available P.inputs a) : F.worth (fun m p => Subfield.F2.proj ((F.me r m).get l p)) = .ofBool (K.bit (l (clear F r i))) := by
    rw [← Subfield.proj_F2, ← worth_gets g ag (Order.honest x) av.1]; exact worth_map (additive_proj _) _
  rcases e with ⟨y, c, rfl, e | e⟩ | ⟨y, rfl, e⟩
  iterate 2
    rw [e] at hk
    have hk : k < y.length := hk
    have := sp.1
    rw [show (Instr.opening y).opens = y from rfl, s.bits ok.2] at this
    unfold secret
    simp only [e, Me.secrets, Committee.targets, List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map,
      List.getElem?_eq_getElem hk, List.getElem?_range hk, Option.map, Option.getD]
    rw [val (ok.2 _ (List.getElem_mem hk)), openedBefore, fit_getD this hk]
  · rw [e] at hk
    have hk : k < (givenTo G.roles (Instr.give y).gives (givenBefore a) j).length := hk
    unfold secret
    simp only [e, Me.secrets, Committee.targets, List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map, Option.getD]
    have m := List.getElem_mem hk
    generalize (givenTo G.roles (Instr.give y).gives (givenBefore a) j)[k] = t at m ⊢
    simp only [givenTo, List.mem_flatMap, List.mem_filter, List.mem_mapIdx] at m
    obtain ⟨z, -, ⟨v, hv, rfl⟩, -⟩ := m
    have := sp.2 z
    have av : ∀ l ∈ (Instr.give y).gives z, l.Available P.inputs a := ok.2 z
    rw [s.bits av] at this
    exact (val (av _ (List.getElem_mem hv))).trans (congrArg _ (fit_getD this hv).symm)

end Val

theorem valueStep (hc : Rep3.Three.CheckStep) : ValueStep := fun _ _ F _ _ _ g =>
  { sameValues := g.sameValues
    published := Full.published_eq g
    verify := fun _ r q p ps c i e x nc nu => by
      obtain ⟨a, b, h, rfl, rfl, rfl, l1, l2, -⟩ := g.verify_place e
      have hr : Val.AtVerify _ _ a r := ⟨l1, l2⟩
      refine ⟨Val.agreed_verify g h hr x nc, fun _ => Val.tosses_agree g h hr x, Val.cells_consistent g h hr x nc nu, Val.not_stops g h hr x,
        ⟨⟨_, fun t => ⟨(Val.memory_load g h hr x nc t).1, (Val.memory_load g h hr x nc t).2.1⟩⟩, fun t => ?_, fun s slot _ _ => ?_⟩,
        Val.in_fields g h hr x nc _, Val.defect_zero g h hr hc nc nu⟩ <;> simp only [Full.errors] <;> grind
    agreed := fun _ _ _ => Val.agreed_opening g
    consistent := fun _ _ _ => Val.consistent_opening g
    opens := fun coins _ _ _ => Val.opens g coins }

end Faest.Shamir
