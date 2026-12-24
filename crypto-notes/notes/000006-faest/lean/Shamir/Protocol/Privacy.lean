import Shamir.Protocol.PrivacyDiff
/-! Two balanced runs have the same errors, and show the same. -/
namespace Faest.Shamir.Pv
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses Pairs Secret)
open List (finRange range)
open Paths
variable {n : Nat} {G : Committee n} {F E : Full G} {θ : Offsets n} {C : Choice n} {P : Program} {D : Nat}
local notation "at'" => pos C.settings P.inputs

theorem affine (g : E.Good C P D) {a b} (e : E.branch C = a ++ b) : ∀ p ∈ unchecked a, ∀ l ∈ p.operands, Lin.Affine l :=
  fun _ hp l hl => ((Three.Val.fine (e ▸ g.wellFormed) (Three.Val.unchecked_sub hp)).1 l hl).1

theorem inner_congr {uv : Pairs} {M N : Memory} (h : ∀ q ∈ uv, q.1 M = q.1 N ∧ q.2 M = q.2 N) : Three.inner uv M = Three.inner uv N :=
  total_congr fun q hq => by rw [(h q hq).1, (h q hq).2]

/-- During a check, the operands stay as they are. -/
theorem get_keep (g : E.Good C P D) {a b} (e : E.branch C = a ++ .check :: b) {u} (h1 : at' a ≤ u)
    (h2 : u ≤ verifyAt C.settings P.inputs a) (i) : (E.me u i).get = (E.me (at' a) i).get := by
  have len := length_check C.settings P.inputs a
  have := g.quiet_instr (k := u - at' a) e (.inl rfl) (by omega) i
  rw [show at' a + (u - at' a) = u by omega] at this
  funext l k
  simp only [Me.get, Full.me_toLocal, Full.me_i, this.1, this.2]

namespace Ctx
variable (c : Ctx F E θ C P D)
include c

theorem memory_diff {a b r i} (e : E.branch C = a ++ b) (hi : E.Honest i) (ag : E.Agreed r) (q x) :
    (∀ j, E.Honest j → ∀ k, F.cells r q (unchecked a) x j k = E.cells r q (unchecked a) x j k +
      (G.scheme.one E.H).scale (hidMem θ E.path r q (unchecked a) (E.state r i).pub x) j k) ∧
    F.memory r q (unchecked a) x = E.memory r q (unchecked a) x + hidMem θ E.path r q (unchecked a) (E.state r i).pub x := by
  have h : ∀ j, E.Honest j → ∀ k, F.cells r q (unchecked a) x j k = E.cells r q (unchecked a) x j k +
      (G.scheme.one E.H).scale (hidMem θ E.path r q (unchecked a) (E.state r i).pub x) j k := fun j hj k => by
    rw [c.cells_diff hj (affine c.e e), ag j i hj hi]
  exact ⟨h, by rw [Full.memory, c.worth]; exact c.e.worth_shift h⟩

theorem product_error {a b r i} (e : E.branch C = a ++ b) (l : at' a ≤ r) (hi : E.Honest i) (ag : E.Agreed r) (q)
    (cons : ∀ x, E.Consistent (E.cells r q (unchecked a) x)) (t) :
    F.memory r q (unchecked a) (.z t) + F.memory r q (unchecked a) (.x t) * F.memory r q (unchecked a) (.y t) =
      E.memory r q (unchecked a) (.z t) + E.memory r q (unchecked a) (.x t) * E.memory r q (unchecked a) (.y t) := by
  have md := c.memory_diff e hi ag q
  cases et : (unchecked a)[t]? with
  | none =>
    rw [(md _).2, (md _).2, (md _).2]
    simp only [hidMem, Memory.load, et, Option.elim, K.add_zero]
  | some p =>
    have hp := Three.Val.unchecked_sub (List.mem_of_getElem? et)
    obtain ⟨ins, hi', hp'⟩ := List.mem_flatMap.1 hp
    obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem hi'
    obtain ⟨ps, rfl⟩ : ∃ ps, ins = .layer ps := by cases ins <;> first | exact ⟨_, rfl⟩ | cases hp'
    have e1 : E.branch C = a₁ ++ .layer ps :: (a₂ ++ b) := by simp [e]
    have e2 : E.branch C = (a₁ ++ [.layer ps]) ++ (a₂ ++ b) := by simp [e]
    have av := Three.Priv.available_at c.e.wellFormed e1 hp'
    have o1 : E.op (at' a₁) = .layer ps (C.settings.king a₁) (C.settings.via a₁) (C.settings.supply a₁ 0) := by
      rw [Full.op, c.e.path_eq, e1]; exact layerAt ..
    have o2 : E.op (at' a₁ + 1) = .settle ps (C.settings.king a₁) (C.settings.via a₁) := by rw [Full.op, c.e.path_eq, e1]; exact settleAt ..
    have p2 : at' (a₁ ++ [.layer ps]) = at' a₁ + 2 := pos_snoc ..
    have l2 : at' a₁ + 2 ≤ r := by
      have := pos_lt C.settings P.inputs a₁ (.layer ps) a₂
      exact Nat.le_trans this l
    have nd : (ps.map (·.name)).Nodup := by have := c.e.layer_nodup (at' a₁); rwa [o1] at this
    have gE (j) (x) (hx : x ∈ p.operands) : (E.me (at' a₁) j).get x = (E.me r j).get x := (c.e.get_stable e1 (av x hx) (by omega) j).symm
    have gF (j) (x) (hx : x ∈ p.operands) : (F.me (at' a₁) j).get x = (F.me r j).get x :=
      (c.f.get_stable (c.branch ▸ e1) (av x hx) (by omega) j).symm
    have made : Made P.inputs (a₁ ++ [.layer ps]) (.result p.name) := .inr ⟨p, by simp [Instr.products]; exact .inr hp', rfl⟩
    have keep : θ.hid E.path r (.wire (.result p.name)) = θ.hid E.path (at' a₁ + 2) (.wire (.result p.name)) := by
      rw [c.hid_eq, c.hid_eq, ← p2]
      congr 2 <;> funext j
      · exact c.f.wire_stable (c.branch ▸ e2) made (p2 ▸ l2) j
      · exact c.e.wire_stable e2 made (p2 ▸ l2) j
    have step : θ.hid E.path (at' a₁ + 2) (.wire (.result p.name)) = θ.hid E.path (at' a₁ + 1) (.wire (.result p.name)) := by
      have o2 : opAt E.path (at' a₁ + 1) = _ := o2
      simp only [Offsets.hid.eq_def _ _ (at' a₁ + 1 + 1), o2, Op.draws, List.zipIdx_nil, List.find?_nil, Option.elim]
    have first : θ.hid E.path (at' a₁ + 1) (.wire (.result p.name)) = if p.masked then θ.hid E.path (at' a₁) (.wire (.mask p.name))
        else sum (θ.o (at' a₁) (((ordinary ps).map (·.name)).idxOf p.name)) := by
      have o1 : opAt E.path (at' a₁) = _ := o1
      simp only [Offsets.hid.eq_def _ _ (at' a₁ + 1), o1, named_masked nd hp', Op.draws, results]
      cases m : p.masked
      · rw [(found_idx (l := ordinary ps) ((List.filter_sublist.map _).nodup nd) (List.mem_filter.2 ⟨hp', by simp [m]⟩)).2]; rfl
      · rfl
    have quiet := c.quiet (at' a₁)
    simp only [Quiet, o1, Op.core] at quiet
    let ha := p.field.proj (lin (E.state r i).pub p.a fun w => θ.hid E.path r (.wire w))
    have key : (sum fun j => times (E.H j) (dot (F.cells r q (unchecked (a₁ ++ .layer ps :: a₂)) (.x t) j) (F.cells r q (unchecked (a₁ ++ .layer ps :: a₂)) (.y t) j) +
        dot (E.cells r q (unchecked (a₁ ++ .layer ps :: a₂)) (.x t) j) (E.cells r q (unchecked (a₁ ++ .layer ps :: a₂)) (.y t) j))) =
        ha + θ.hid E.path r (.wire (.result p.name)) := by
      have each (j) (hj : E.Honest j) : dot (F.cells r q (unchecked (a₁ ++ .layer ps :: a₂)) (.x t) j) (F.cells r q (unchecked (a₁ ++ .layer ps :: a₂)) (.y t) j) +
          dot (E.cells r q (unchecked (a₁ ++ .layer ps :: a₂)) (.x t) j) (E.cells r q (unchecked (a₁ ++ .layer ps :: a₂)) (.y t) j) =
          sum ((G.scheme.one E.H).scale ha j) + if p.masked then
            sum ((G.scheme.one E.H).scale (θ.hid E.path (at' a₁) (.wire (.mask p.name))) j) + θ.z (at' a₁) ((ps.map (·.name)).idxOf p.name) j
          else θ.o (at' a₁) (((ordinary ps).map (·.name)).idxOf p.name) j := by
        have w := quiet j hj p hp'
        have da : (fun k => p.field.proj ((F.me r j).get p.a k)) =
            fun k => p.field.proj ((E.me r j).get p.a k) + (G.scheme.one E.H).scale ha j k := by
          funext k
          rw [c.get_diff hj (av _ (by simp [Product.operands])).1, p.field.proj_add, Table.map_scale (additive_proj _), ag j i hj hi]
        have cx (X : Full G) : X.cells r q (unchecked (a₁ ++ .layer ps :: a₂)) (.x t) j = fun k => p.field.proj ((X.me r j).get p.x k) := by
          funext k; simp only [Full.cells, Me.memory, Memory.load, et, Option.elim]
        have cy (X : Full G) : X.cells r q (unchecked (a₁ ++ .layer ps :: a₂)) (.y t) j = fun k => p.field.proj ((X.me r j).get p.y k) := by
          funext k; simp only [Full.cells, Me.memory, Memory.load, et, Option.elim]
        simp only [Me.word, Op.products] at w
        unfold Me.operand at w
        rw [gE j p.x (by simp [Product.operands]), gE j p.y (by simp [Product.operands]), gE j p.a (by simp [Product.operands]),
          gF j p.x (by simp [Product.operands]), gF j p.y (by simp [Product.operands]), gF j p.a (by simp [Product.operands]), da, Shamir.sum_add] at w
        rw [cx, cx, cy, cy]
        cases m : p.masked
        · have f := found_idx (l := ordinary ps) ((List.filter_sublist.map _).nodup nd) (List.mem_filter.2 ⟨hp', by simp [m]⟩ : p ∈ ordinary ps)
          have := c.sh.additive (at' a₁) j _ (.wire (.result p.name), p.field) hj (by
            rw [o1]; simp only [Op.draws, results, List.getElem?_map]; rw [show (ordinary ps)[_]? = _ from f.1]; rfl)
          simp only [m, Bool.false_eq_true, ite_false] at w ⊢
          rw [o1] at this
          dsimp only at this
          rw [this] at w
          grind
        · have := c.sh.zero (at' a₁) j _ p hj (by rw [o1]; exact (found_idx nd hp').1) m
          have s := funext ((c.tw (at' a₁) j hj).share (.wire (.mask p.name)))
          simp only [m, ite_true, Full.me_toSource, Full.me_toLocal] at w ⊢
          rw [this, s, Shamir.sum_add] at w
          grind
      rw [keep, step, first, sum_congr (g := fun j => times (E.H j) (sum ((G.scheme.one E.H).scale ha j) + _)) fun j => by
        cases h : E.H j
        · rfl
        · exact each j (Full.H_honest h)]
      cases m : p.masked
      · simp only [Bool.false_eq_true, ite_false, times_add, Shamir.sum_add, c.e.sum_one, c.o_sum]
      · simp only [ite_true, times_add, Shamir.sum_add, c.e.sum_one, c.z_sum, K.add_zero]
    rw [c.e.product_shift (cons _) (cons _) (md (.x t)).1 (md (.y t)).1] at key
    have z := (md (.z t)).2
    simp only [hidMem, Memory.load, et, Option.elim] at z
    have z0 : lin (E.state r i).pub (·.val (.result p.name)) (fun w => θ.hid E.path r (.wire w)) = θ.hid E.path r (.wire (.result p.name)) :=
      K.add_zero _
    rw [z, z0]
    simp only [Full.memory, c.worth]
    grind

theorem reshare_error {a b i} (e : E.branch C = a ++ .check :: b) (hi : E.Honest i) {r p} (hp : p = C.settings.plan a)
    (hr : start C.settings P.inputs a (last C.settings a) < r) (hr' : r ≤ verifyAt C.settings P.inputs a) (ag : E.Agreed r) (T : Tosses) (hT : ∀ j, E.Honest j → (E.state r j).tosses a.length = T)
    (cons : ∀ x, E.Consistent (E.cells r a.length (unchecked a) x)) {k slot} (hk : k ≤ p.folds.length) (hs : slot ∈ p.slots k) :
    F.memory r a.length (unchecked a) (.reshared k slot) + Three.inner (p.sum T k slot) (F.memory r a.length (unchecked a)) =
      E.memory r a.length (unchecked a) (.reshared k slot) + Three.inner (p.sum T k slot) (E.memory r a.length (unchecked a)) := by
  subst hp
  have md := c.memory_diff e hi ag a.length
  have cf := Three.checkStep _ _ (c.e.plan e)
  have ck := c.e.checkAt e
  have m1 := main_lt_start C.settings P.inputs a (show 2 * k + 1 < last C.settings a by unfold last; omega)
  have m2 := pos_le_start C.settings P.inputs a (2 * k + 1)
  have m3 := start_le_take C.settings P.inputs a (2 * k + 1)
  have m4 := take_lt_main C.settings P.inputs a (2 * k + 1)
  have quiet := c.quiet (mainAt C.settings P.inputs a (2 * k + 1))
  simp only [Quiet, show E.op _ = _ from ck.reshare k hk, Op.core] at quiet
  have word (X : Full G) (g : X.Good C P D) (eX : X.branch C = a ++ .check :: b) (j) (t : (X.state r j).tosses a.length = T) :
      (X.me (mainAt C.settings P.inputs a (2 * k + 1)) j).reshareWord a.length (C.settings.plan a) (unchecked a) k slot =
        (sum fun m => Three.inner ((C.settings.plan a).sum T k slot) (X.cells r a.length (unchecked a) · j m)) +
          (X.state r j).plus (.reshared a.length k slot) := by
    have st := still g eX (k := k) (r := r) (by omega) hr' j
    unfold Me.reshareWord
    rw [cf.sumTosses _ T k fun s hs => by rw [← t]; exact (st.tosses s hs).symm, st.plus slot]
    congr 1
    refine sum_congr fun m => inner_congr (cf.sumReads T k slot _ _ hk hs (fun t => ?_) fun h l => (congrFun (st.part h l) m).symm)
    simp only [Full.cells, Me.memory, get_keep g eX (u := r) (by omega) hr', get_keep g eX (u := mainAt C.settings P.inputs a (2 * k + 1)) (by omega) (by omega),
      and_self]
  let Hm := hidMem θ E.path r a.length (unchecked a) (E.state r i).pub
  let Y (x : Cell) := G.scheme.recovered E.H (E.cells r a.length (unchecked a) x)
  let Y' (x : Cell) : Sharing n G.ν := fun j m => Y x j m + (G.scheme.one E.H).scale (Hm x) j m
  have vY (x) := (c.e.consistent_iff.1 (cons x)).1
  have eY (x) := (c.e.consistent_iff.1 (cons x)).2
  have s1 := inner_sum c.e.laws _ (cf.sumAdditive T k slot) Y vY
  have s2 := inner_sum c.e.laws _ (cf.sumAdditive T k slot) Y' fun x => Scheme.valid_add (vY x) (c.e.lawsH.one _).1
  replace m1 : (fun x => value (Y x)) = E.memory r a.length (unchecked a) := rfl
  replace m2 : (fun x => value (Y' x)) = F.memory r a.length (unchecked a) := funext fun x => by
    rw [(md x).2, Shamir.value_add, (c.e.lawsH.one _).2]; rfl
  rw [m1] at s1
  rw [m2] at s2
  have each (j) : (sum fun m => Three.inner ((C.settings.plan a).sum T k slot) (Y' · j m)) =
      (sum fun m => Three.inner ((C.settings.plan a).sum T k slot) (Y · j m)) + θ.hidPlus E.path r (.reshared a.length k slot) j := by
    cases h : E.H j
    · simp only [Y', c.e.lawsH.scale_outside _ h, c.hidPlus_out _ _ h, K.add_zero]
    · have hj := Full.H_honest h
      have w := quiet j hj slot hs
      rw [word E c.e e j (hT j hj), word F c.f (c.branch ▸ e) j (by rw [(c.tw r j hj).tosses]; exact hT j hj), (c.tw _ j hj).plus] at w
      simp only [fun x => (md x).1 j hj, fun x => eY x j hj] at w
      simp only [Y', Y, Hm]
      grind
  simp only [each, Shamir.sum_add] at s2
  rw [(md _).2, ← s2, s1]
  have : hidMem θ E.path r a.length (unchecked a) (E.state r i).pub (.reshared k slot) =
      sum (θ.hidPlus E.path r (.reshared a.length k slot)) := hid_plus θ _ _ nofun
  rw [this]
  grind

theorem calm_verify (hv : ValueFacts E P) (bal : Balanced F E θ) {r q p ps pb j} (o : (E.op r).core = .verify q p ps pb)
    (np : (E.op r).parts = false) (nc : ¬ E.Coll E.sent)
    (nu : ¬ E.Uncert E.sent) (rj : E.reach E.sent r j) (hj : E.Honest j) (to) : F.message r j to = E.message r j to := by
  obtain ⟨a, b, e, hr, hr', rfl, hp, rfl⟩ := verify_place c.e o
  have p0 := pos_le_start C.settings P.inputs a (last C.settings a)
  have sc (me : Me G) (to) : me.secrets to (E.op r) = me.secrets to (.verify a.length p (unchecked a) pb) := by
    rw [← o]; cases E.op r <;> rfl
  obtain ⟨ag, hT, cons, st, he, -, -⟩ := hv.verify _ _ _ _ _ _ _ o rj nc nu
  have cf : Three.CheckFacts p (unchecked a) := Three.checkStep _ _ (hp ▸ c.e.plan e)
  have md := c.memory_diff e hj ag a.length
  generalize eT : (E.state r j).tosses a.length = T at *
  generalize eH : hidMem θ E.path r a.length (unchecked a) (E.state r j).pub = Hm at *
  have fE : E.forces r to = false := Full.forces_of_not_opening (by rw [Op.isOpening, o]) _
  have fF : F.forces r to = false := Full.forces_of_not_opening (by rw [c.op, Op.isOpening, o]) _
  have tF : (F.state r j).tosses a.length = T := by rw [(c.tw r j hj).tosses, eT]
  have diff (f : Secret) (af : f.Additive) (k) : f ((F.me r j).memory a.length (unchecked a) k) =
      f ((E.me r j).memory a.length (unchecked a) k) + times (G.scheme.one E.H j k) (f Hm) := by
    rw [← Add.times af, ← af]
    exact congrArg f (funext fun x => (md x).1 j hj k)
  have mem (f : Secret) (af : f.Additive) : f (F.memory r a.length (unchecked a)) = f (E.memory r a.length (unchecked a)) + f Hm := by
    rw [← af]; exact congrArg f (funext fun x => (md x).2)
  have sec : (F.me r j).secrets to (.verify a.length p (unchecked a) pb) = (E.me r j).secrets to (.verify a.length p (unchecked a) pb) := by
    simp only [Me.secrets, Full.me_toLocal, eT, tF]
    refine List.map_congr_left fun f hf => funext fun k => ?_
    rw [diff f (cf.revealedAdditive T f hf)]
    cases one : G.scheme.one E.H j k
    · exact K.add_zero _
    have front (f : Secret) (hf : f ∈ (p.claim T p.folds.length).uv.map (·.1) ++ (p.claim T p.folds.length).uv.map (·.2)) : f Hm = 0 := by
      obtain ⟨l, hl, el⟩ := List.getElem_of_mem hf
      have hl2 : l < 2 * p.length := by simp [cf.length] at hl; omega
      have el' : (p.revealed T)[l]? = some f := by
        rw [Plan.revealed, List.getElem?_append_left hl, List.getElem?_eq_getElem hl, el]
      have s := congrFun (bal.verify _ _ _ _ _ _ o nc rj to l hl2) k
      simp only [Full.secret, c.op, sc, Me.secrets, Full.me_toLocal, eT, tF, List.getD_eq_getElem?_getD, List.getElem?_map, el',
        Option.map_some, Option.getD_some] at s
      rw [diff f (cf.revealedAdditive T f (List.mem_append_left _ hf)), one, times_true] at s
      grind
    have last : (p.claim T p.folds.length).c Hm = 0 := by
      have hF : p.HasErrors (unchecked a) T (F.memory r a.length (unchecked a)) (E.errors r a.length p (unchecked a) T) := by
        refine ⟨⟨⟨fun w => F.worth (F.sharing r (.wire w)), (F.state r j).pub⟩, fun t => ?_⟩, fun t => ?_, fun s slot hs m => ?_⟩
        · simp only [Full.memory, Memory.load]
          unfold Full.cells
          simp only [Me.memory, Memory.load]
          cases et : (unchecked a)[t]? with
          | none => simp
          | some x =>
            have af := affine c.e e x (List.mem_of_getElem? et)
            simp only [Option.elim]
            rw [Full.worth_map (additive_proj _), Full.worth_map (additive_proj _),
              worth_get c.f (c.honest.2 hj) (c.agreed ag) (af _ (by simp [Product.operands])),
              worth_get c.f (c.honest.2 hj) (c.agreed ag) (af _ (by simp [Product.operands]))]
            exact ⟨rfl, rfl⟩
        · have := c.product_error e (by omega) hj ag _ cons t
          simp only [Full.errors]; grind
        · have := c.reshare_error e hj hp hr hr' ag T hT cons hs m
          simp only [Full.errors]; grind
      have ob := cf.oblivious T _ _ _ st hF he
      have ad (f) (hf : f ∈ (p.claim T p.folds.length).uv.map (·.1) ++ (p.claim T p.folds.length).uv.map (·.2)) :
          f (F.memory r a.length (unchecked a)) = f (E.memory r a.length (unchecked a)) := by
        rw [mem f (cf.revealedAdditive T f (List.mem_append_left _ hf)), front f hf, K.add_zero]
      rw [Plan.defect, Plan.defect, mem (p.claim T p.folds.length).c (cf.revealedAdditive T _ (by simp [Plan.revealed])),
        inner_congr (N := E.memory r a.length (unchecked a)) fun x hx =>
          ⟨ad _ (List.mem_append_left _ (List.mem_map_of_mem hx)), ad _ (List.mem_append_right _ (List.mem_map_of_mem hx))⟩] at ob
      grind
    rcases List.mem_append.1 hf with hf | hf
    · rw [front f hf]; exact K.add_zero _
    · rw [List.mem_singleton.1 hf, last]; exact K.add_zero _
  have rv : (E.op r).reveals = true := by revert o; cases E.op r <;> simp [Op.core, Op.reveals]
  rw [Full.message_honest hj fE, Full.message_honest (c.honest.2 hj) fF, c.op]
  refine List.map_congr_left fun key hk => ?_
  rw [G.keys_of_reveals rv] at hk
  obtain ⟨g, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hk
  rw [Me.content_of_reveals _ rv, Me.content_of_reveals _ rv, sc, sc, sec]
  simp only [Me.reveal, np, Bool.false_eq_true, ite_false]; rfl

end Ctx

theorem honest_of_reach {a r i} (h : E.reach a r i) : E.Honest i := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih h.1

end Pv

theorem privacyStep (ht : TwinStep) (hr : ReachStep) (hv : ValueStep) (ho : OrderStep) : PrivacyStep := by
  intro n G F E θ C P D gE gF fits sh bal good
  have c : Pv.Ctx F E θ C P D := ⟨gE, gF, fits, sh, fun r => ht n G F E θ C P D gE sh r fun s _ => bal.quiet s, bal.quiet⟩
  have v := hv n G E C P D gE
  have nc : ¬ E.Coll E.sent := fun h => good (.inl h)
  have nu : ¬ E.Uncert E.sent := fun h => good (.inr (.inl h))
  have calm (s j) (h : E.reach E.sent s j) : Calm F E θ s j := by
    cases np : (E.op s).parts
    case true => exact .inl np
    cases o : (E.op s).core with
    | certify c k mono fresh =>
      cases x : E.op s with
      | spread op =>
        rw [x] at o
        have := (gE.after_spread x).2
        rw [show op = _ from o] at this; cases this
      | _ => rw [x] at o; first | exact bal.certify _ _ _ _ _ _ (x.trans o) h | cases o
    | verify => refine .inr ?_; simp only [o]; exact c.calm_verify v bal o np nc nu h (Pv.honest_of_reach h)
    | opening => refine .inr ?_; simp only [o]; exact .inl (v.agreed _ _ _ (by rw [Op.isOpening, o]) h nc)
    | give => refine .inr ?_; simp only [o]; exact .inl (v.agreed _ _ _ (by rw [Op.isOpening, o]) h nc)
    | _ => refine .inr ?_; simp only [o]
  have step (a) (sb : Sub a E.sent) (r) := hr n G F E θ C P D a gE sh r (fun s _ => bal.quiet s)
    fun s j _ h => calm s j ((ho n G E C P D a gE).sub _ _ _ sb h)
  have reach {r i} (h : F.reach E.sent r i) : E.reach E.sent r i := ((step _ (fun _ _ => List.prefix_rfl) r).1 r i (Nat.le_refl _)).1 h
  refine ⟨fun a sb => funext fun i => funext fun s => (step a sb (s + 1)).2 s i (Nat.lt_succ_self _), ?_⟩
  rintro (⟨r, i, j, o, ri, rj, ne, eq⟩ | ⟨r, q, s, mono, fresh, i, o, ri, e, he, inc⟩ | ⟨r, q, p, ps, pb, i, o, ri, t, ne⟩)
  · have hi := (c.tw r i (Pv.honest_of_reach (reach ri))).published
    have hj := (c.tw r j (Pv.honest_of_reach (reach rj))).published
    exact nc ⟨r, i, j, c.op r ▸ o, reach ri, reach rj, hi ▸ hj ▸ ne, hi ▸ hj ▸ eq⟩
  · refine nu ⟨r, q, s, mono, fresh, i, c.op r ▸ o, reach ri, e, he, fun k => inc ?_⟩
    obtain ⟨y, vy, ey⟩ := (gE.consistent_shift (x := F.sharing r e.1) fun i hi p => (c.tw r i hi).share e.1 p).2 k
    exact ⟨y, vy, fun i hi => ey i (c.honest.1 hi)⟩
  · rw [c.op] at o
    refine good (.inr (.inr ⟨r, q, p, ps, pb, i, o, reach ri, t, fun eq => ne ?_⟩))
    have r0 := (reach ri).1
    obtain ⟨ag, -, cons, -⟩ := v.verify _ _ _ _ _ _ _ (congrArg Op.core o) r0 nc nu
    obtain ⟨a, b, e, hr, -, rfl, hp, rfl⟩ := Pv.verify_place gE (congrArg Op.core o)
    have := Paths.pos_le_start C.settings P.inputs a (Paths.last C.settings a)
    have := c.product_error e (by omega) (Pv.honest_of_reach r0) ag _ cons t
    grind

end Faest.Shamir
