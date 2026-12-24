import Shamir.Protocol.ValueAlg
import Shamir.Protocol.Paths
import Shamir.Protocol.Order
/-! Agreement on published values, and consistency of the wires. -/
namespace Faest.Shamir.Val
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses Secret CheckStep CheckFacts)
open List (finRange range)
open Paths Full
variable {n : Nat} {G : Committee n} {F : Full G} {C : Choice n} {P : Program} {D : Nat} {sent : Sent n}
local notation "at'" => pos C.settings P.inputs

theorem published_compare {s i} (e : F.op s = .compare) (x : F.reach sent (s + 1) i) (nc : ¬ F.Coll sent) {j} (hj : F.Honest j) :
    (F.state s j).published = (F.state s i).published := by
  have hi : F.Honest i := Order.honest x
  have ok := accepts_of_passes x.2.2.1
  have nf : F.forces s i = false := forces_of_not_opening (by rw [e]; rfl) i
  simp only [Me.accepts, e, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have ok := ok.2 j (List.mem_finRange j)
  simp only [me_i, inbox_honest hj nf, inbox_honest hi nf, e, Committee.keys, Me.content] at ok
  simp at ok
  exact Classical.byContradiction fun ne => nc ⟨s, j, i, e, Order.barrier e x hj, x.1, ne, Prod.ext ok.1 ok.2⟩

theorem agreed_compare (g : F.Good C P D) {s i} (e : F.op s = .compare) (x : F.reach sent (s + 1) i) (nc : ¬ F.Coll sent) : F.Agreed s := fun j k hj hk =>
  (published_eq g s j k hj hk ((published_compare e x nc hj).trans (published_compare e x nc hk).symm)).1

theorem Agreed.keep {s r} (ag : F.Agreed s) (l : s ≤ r) (h : ∀ u, s ≤ u → u < r → (F.op u).products = []) : F.Agreed r := fun j k hj hk => by
  have this (i : Fin n) : (F.state r i).pub = (F.state s i).pub :=
    funext fun m => F.pub_keep l (fun u a b ⟨p, hp, _⟩ => by rw [h u a b] at hp; cases hp) i
  rw [this, this, ag j k hj hk]

theorem agreed_opening (g : F.Good C P D) {r i} (o : (F.op r).isOpening = true) (x : F.reach sent r i) (nc : ¬ F.Coll sent) : F.Agreed r := by
  obtain ⟨s, l, c, st⟩ := Order.before_opening g o
  refine Agreed.keep (s := s) ?_ l fun u a b => ?_
  · rcases c with ⟨rfl, -⟩ | ⟨l', e⟩
    · exact fun _ _ _ _ => rfl
    · exact agreed_compare g e (Order.mono l' x) nc
  · have := st u a b
    cases e : F.op u <;> simp_all [Order.Static, Op.products]

theorem cert_consistent (g : F.Good C P D) {a i b m extra r j e} (h : F.branch C = a ++ i :: b) (c : Certifies C.settings P.inputs a i m extra)
    (l : start C.settings P.inputs a m + 4 ≤ r) (x : F.reach sent r j) (nu : ¬ F.Uncert sent) (me : e ∈ freshAt P.inputs a m ++ extra) :
    F.Consistent (F.sharing (start C.settings P.inputs a m + 3) e.1) :=
  Classical.byContradiction fun no => nu ⟨_, _, _, _, _, j, (g.certAt h c).certify, Order.mono l x, e, me, no⟩

theorem fresh_consistent (g : F.Good C P D) {a i b extra r j w A} (h : F.branch C = a ++ i :: b) (c : Certifies C.settings P.inputs a i 0 extra)
    (l : at' a + 4 ≤ r) (x : F.reach sent r j) (nu : ¬ F.Uncert sent) (m : (Item.wire w, A) ∈ freshWires P.inputs a) :
    F.Consistent (F.sharing r (.wire w)) := by
  obtain ⟨w', e, f⟩ := fresh_field m
  cases e
  refine (cert_consistent g h c l x nu (List.mem_append_left _ m)).congr fun k _ => ?_
  exact (g.wire_stable h (.inl f.defined) (by omega) k).trans (g.wire_stable h (.inl f.defined) (Nat.le_add_right ..) k).symm

/-- A value that is taken from the stock was certified. -/
theorem taken_consistent (g : F.Good C P D) {t it id r j} (tk : (F.op t).Takes it id) (l : t ≤ r) (x : F.reach sent r j)
    (nu : ¬ F.Uncert sent) : F.Consistent (F.sharing (t + 1) it) := by
  obtain ⟨a, i, b, m, extra, h, c, me, lt, d⟩ := g.taken_source tk
  refine (cert_consistent g h c (by omega) x nu (List.mem_append_right _ me)).congr fun k _ => ?_
  exact (g.taken_share tk k).1.trans ((g.drawn_stable d nofun (by omega) k).trans (g.drawn_stable d nofun (by omega) k).symm)

theorem wires_consistent (g : F.Good C P D) {a i b r j} (h : F.branch C = a ++ i :: b) (l : at' a ≤ r)
    (c : freshWires P.inputs a ≠ [] → ∃ extra, Certifies C.settings P.inputs a i 0 extra ∧ at' a + 4 ≤ r)
    (x : F.reach sent r j) (nu : ¬ F.Uncert sent) (w) (d : Defined P.inputs a w) : F.Consistent (F.sharing r (.wire w)) := by
  rcases certified C.settings d with ⟨A, m⟩ | ⟨a₁, i', a₂, A, extra, rfl, c', m⟩
  · obtain ⟨extra, c, l'⟩ := c (List.ne_nil_of_mem m)
    exact fresh_consistent g h c l' x nu m
  · have := pos_lt C.settings P.inputs a₁ i' a₂
    have := c'.length
    rw [start_zero] at this
    exact fresh_consistent g (b := a₂ ++ i :: b) (by rw [h]; simp) c' (by omega) x nu m

/-- The instruction of an opening step. -/
theorem opening_place (g : F.Good C P D) {r} (o : (F.op r).isOpening = true) : ∃ a i b, F.branch C = a ++ i :: b ∧ i.isOpening = true ∧
    at' a + lead P.inputs a ≤ r ∧ ((∃ x c, i = .opening x ∧ (F.op r = .opening x (openedBefore a) c ∨ F.op r = .spread (.opening x (openedBefore a) c))) ∨
      ∃ y, i = .give y ∧ F.op r = .give (Instr.give y).gives (givenBefore a)) := by
  cases e : F.op r <;> rw [e] at o <;> try cases o
  · obtain ⟨a, i, b, h, ⟨s, -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨x, rfl, -, hr, rfl⟩⟩ := g.place e
    · cases o
    · cases o
    · exact ⟨a, _, b, h, rfl, by omega, .inl ⟨_, _, rfl, .inr rfl⟩⟩
  · obtain ⟨a, b, h, hr, rfl, -⟩ := g.place e
    exact ⟨a, _, b, h, rfl, by omega, .inl ⟨_, _, rfl, .inl rfl⟩⟩
  · obtain ⟨a, y, b, h, hr, rfl, rfl⟩ := g.place e
    exact ⟨a, _, b, h, rfl, by omega, .inr ⟨_, rfl, rfl⟩⟩

/-- Value k of an opening is the first bit of an available operand, or there is none. -/
theorem secret_opening (g : F.Good C P D) {a i b r} (h : F.branch C = a ++ i :: b)
    (e : (∃ x c, i = .opening x ∧ (F.op r = .opening x (openedBefore a) c ∨ F.op r = .spread (.opening x (openedBefore a) c))) ∨ ∃ y, i = .give y ∧ F.op r = .give (Instr.give y).gives (givenBefore a))
    (j k) : (F.secret r j k = fun _ _ => 0) ∨
      ∃ l : Lin, l.Available P.inputs a ∧ F.secret r j k = fun m p => Subfield.F2.proj (gets F r l m p) := by
  have ok := g.wellFormed.allowed a i b h
  rcases e with ⟨x, c, rfl, e | e⟩ | ⟨y, rfl, e⟩
  iterate 2
    unfold secret
    simp only [e, Me.secrets, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases z : x[k]? with
    | none => exact .inl rfl
    | some l => exact .inr ⟨l, ok.2 l (List.mem_of_getElem? z), rfl⟩
  · unfold secret
    simp only [e, Me.secrets, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases z : (givenTo G.roles (Instr.give y).gives (givenBefore a) j)[k]? with
    | none => exact .inl rfl
    | some t =>
      refine .inr ⟨t.2.2, ?_, rfl⟩
      have m := List.mem_of_getElem? z
      simp only [givenTo, List.mem_flatMap, List.mem_filter, List.mem_mapIdx] at m
      obtain ⟨s, -, ⟨u, hu, rfl⟩, -⟩ := m
      exact ok.2 s _ (List.getElem_mem hu)

theorem opening_wires (g : F.Good C P D) {a i b r j} (h : F.branch C = a ++ i :: b) (o : i.isOpening = true) (hr : at' a + lead P.inputs a ≤ r)
    (x : F.reach sent r j) (nu : ¬ F.Uncert sent) (w) (d : Defined P.inputs a w) : F.Consistent (F.sharing r (.wire w)) :=
  wires_consistent g h (by omega) (fun f => ⟨[], .inr ⟨o, f, rfl, rfl⟩, by
    rcases lead_cases P.inputs a with ⟨z, -⟩ | ⟨-, z⟩
    · exact absurd z f
    · omega⟩) x nu w d

theorem consistent_opening (g : F.Good C P D) {r i} (o : (F.op r).isOpening = true) (x : F.reach sent r i) (nc : ¬ F.Coll sent)
    (nu : ¬ F.Uncert sent) (j k) : F.Consistent (F.secret r j k) := by
  obtain ⟨a, ins, b, h, oi, hr, e⟩ := opening_place g o
  rcases secret_opening g h e j k with z | ⟨l, av, z⟩ <;> rw [z]
  · exact .zero
  · exact (consistent_gets g (agreed_opening g o x nc) av (opening_wires g h oi hr x nu)).map (additive_proj _)

theorem named_of_nodup {ps : List Product} (nd : (ps.map (·.name)).Nodup) {p} (m : p ∈ ps) : named ps p.name = some p := by
  induction ps with
  | nil => cases m
  | cons q ps ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 m with rfl | m
    · simp [named]
    · have : q.name ≠ p.name := fun e => nd.1 (e ▸ List.mem_map_of_mem m)
      simpa [named, this] using ih nd.2 m

theorem split_product {a : List Instr} {p} (m : p ∈ products a) : ∃ a₁ ps a₂, a = a₁ ++ .layer ps :: a₂ ∧ p ∈ ps := by
  obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 m
  obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem hi
  cases i <;> first | exact ⟨_, _, _, rfl, hp⟩ | cases hp

/-- The result of a masked product is the mask plus the published value. -/
theorem masked_result (g : F.Good C P D) {a b r p} (h : F.branch C = a ++ b) (m : p ∈ products a) (k : p.masked = true) (l : at' a ≤ r) (j q) :
    F.sharing r (.wire (.result p.name)) j q =
      F.sharing r (.wire (.mask p.name)) j q + G.scheme.unit.scale ((F.state r j).pub p.name) j q := by
  obtain ⟨a₁, ps, a₂, rfl, hp⟩ := split_product m
  have h1 : F.branch C = a₁ ++ .layer ps :: (a₂ ++ b) := by rw [h]; simp
  have h2 : F.branch C = (a₁ ++ [.layer ps]) ++ (a₂ ++ b) := by rw [h]; simp
  have p2 : at' (a₁ ++ [.layer ps]) = at' a₁ + 1 + 1 := pos_snoc ..
  have p3 := pos_lt C.settings P.inputs a₁ (.layer ps) a₂
  have p4 : (C.settings.ops P.inputs a₁ (.layer ps)).length = 2 := rfl
  have e1 : F.op (at' a₁) = .layer ps (C.settings.king a₁) (C.settings.via a₁) (C.settings.supply a₁ 0) := by rw [op, g.path_eq, h1]; exact layerAt ..
  have e2 : F.op (at' a₁ + 1) = .settle ps (C.settings.king a₁) (C.settings.via a₁) := by rw [op, g.path_eq, h1]; exact settleAt ..
  have mp : p ∈ products (a₁ ++ [.layer ps]) := by simp [products, Instr.products, hp]
  have nd : (ps.map (·.name)).Nodup := by have := g.layer_nodup (at' a₁); rwa [e1] at this
  have n1 : named (Three.maskedOf ps) p.name = some p :=
    named_of_nodup ((List.filter_sublist.map _).nodup nd) (List.mem_filter.2 ⟨hp, k⟩)
  have n2 : named (ordinary ps) p.name = none := by
    refine List.find?_eq_none.2 fun q hq e => ?_
    have hq := List.mem_filter.1 hq
    have := (named_of_nodup nd hq.1).symm.trans ((of_decide_eq_true e) ▸ named_of_nodup nd hp)
    cases this; simp [k] at hq
  have dm : Defined P.inputs a₁ (.mask p.name) := ⟨_, (g.wellFormed.allowed a₁ _ _ h1 p hp).2 k⟩
  simp only [sharing]
  rw [g.wire_stable h2 (.inr ⟨p, mp, rfl⟩) (by omega), g.wire_stable h1 (.inl dm) (by omega),
    g.pub_stable h2 ⟨p, mp, rfl, k⟩ (by omega), p2, state_raw, e2]
  simp only [Me.update, n2, Option.elim, Me.drawn, Op.draws, List.zipIdx_nil, List.find?_nil, me_toLocal]
  rw [state_raw, e1]
  simp only [Me.update, n1, Option.elim, me_toLocal, me_i]

end Faest.Shamir.Val
