import Shamir.Protocol.Layout
import Shamir.Protocol.MissGamma
import Shamir.Protocol.Twin
import Rep3.Protocol.Strings
import Rep3.Protocol.Paths
/-! Drawing one toss afresh changes nothing that is seen before it. -/
namespace Faest.Shamir.Miss
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses xorBits element)
open List (finRange range)
variable {n : Nat}

namespace Link

theorem total_single {ι : Type} {l : List ι} (nd : l.Nodup) {a} (ha : a ∈ l) {f : ι → K} (h : ∀ b, b ≠ a → f b = 0) : total l f = f a := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    have e : total (x :: l) f = f x + total l f := rfl
    rw [List.nodup_cons] at nd
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [e, total_eq_zero fun b hb => h b (fun e => nd.1 (e ▸ hb))]; grind
    · rw [e, ih nd.2 ha, h x fun e => nd.1 (e ▸ ha)]; grind

theorem length_enc (l : Items) (x y : Item → K) :
    (l.flatMap fun e => e.2.encode (x e.1)).length = (l.flatMap fun e => e.2.encode (y e.1)).length := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.flatMap_cons, List.length_append, ih]; simp

theorem enc_add (l : Items) (x y : Item → K) : (l.flatMap fun e => e.2.encode (x e.1 + y e.1)) =
    xorBits (l.flatMap fun e => e.2.encode (x e.1)) (l.flatMap fun e => e.2.encode (y e.1)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.flatMap_cons]
    rw [Three.append_xor (by simp), Three.encode_xorBits, ih]

theorem combination_add (m o γ l) (x y : Item → K) :
    combination m o γ l (fun it => x it + y it) = combination m o γ l x + combination m o γ l y := by
  simp only [combination, ← total_add]
  refine total_congr fun j _ => ?_
  rw [enc_add, Layout.element_xor _ (length_enc ..)]; grind

theorem combination_congr (m o γ) {l : Items} {x y : Item → K} (h : ∀ e ∈ l, x e.1 = y e.1) : combination m o γ l x = combination m o γ l y := by
  unfold combination
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left (g := fun e => e.2.encode (y e.1)) fun e he => by rw [h e he]]

theorem combination_times (m o γ l) (b : Bool) (x : Item → K) : combination m o γ l (fun it => times b (x it)) = times b (combination m o γ l x) := by
  cases b
  · have := combination_add m o γ l (fun _ => 0) (fun _ => 0)
    have e : (fun _ : Item => (0 : K) + 0) = fun _ => 0 := by funext _; grind
    rw [e] at this
    show combination m o γ l (fun _ => 0) = 0
    grind
  · rfl

theorem at_idxOf {ps : List Product} (nd : (ps.map (·.name)).Nodup) {p} (h : p ∈ ps) : ps[(ps.map (·.name)).idxOf p.name]? = some p := by
  induction ps with
  | nil => cases h
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have : a.name ≠ p.name := fun e => nd.1 (e ▸ List.mem_map_of_mem h)
      rw [List.map_cons, List.idxOf_cons, beq_false_of_ne this]
      simpa using ih nd.2 h

variable {S : Site} {path : List (Op n)} {lead : Fin n} {v : Nat → K}

theorem sum_o (r t) : Shamir.sum ((S.theta path lead v).o r t) = (opAt path r).draws[t]?.elim 0 (S.val path v r ·.1) := by
  rw [Shamir.sum, total_single (List.nodup_finRange n) (List.mem_finRange lead) fun b hb => by simp [Site.theta, hb]]
  simp [Site.theta]

theorem drawn_cases (r it) : Tw.hidDrawn (S.theta path lead v) path r it = (S.theta path lead v).hid path r it ∧ it ∉ (opAt path r).draws.map (·.1) ∨
    Tw.hidDrawn (S.theta path lead v) path r it = S.val path v r it := by
  unfold Tw.hidDrawn
  cases x : (opAt path r).draws.zipIdx.find? (·.1.1 = it) with
  | none =>
    refine .inl ⟨rfl, fun m => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 m
    obtain ⟨t, ht⟩ := List.getElem?_of_mem he
    simpa using List.find?_eq_none.1 x (e, t) (List.mk_mem_zipIdx_iff_getElem?.2 ht)
  | some e =>
    have f := Tw.found x
    have y : e.1.1 = it := by simpa using List.find?_some x
    refine .inr ?_
    rw [Option.elim, sum_o, f, Option.elim, y]

theorem hid_succ (θ : Offsets n) (r it) : θ.hid path (r + 1) it = match opAt path r, it with
    | .take items, it => θ.hid path r ((items.lookup it).elim it .stock)
    | .input bits _, .wire (.input a b) => if (a, b) ∈ bits then .ofBool (θ.x a b) else 0
    | .layer ps .., .wire (.result m) =>
      if (named (Three.maskedOf ps) m).isSome then θ.hid path r (.wire (.mask m)) else Tw.hidDrawn θ path r it
    | _, _ => Tw.hidDrawn θ path r it := rfl

theorem mem_lookup {l : List (Item × Nat)} {it id} (h : l.lookup it = some id) : (it, id) ∈ l := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    by_cases x : it = a
    · subst x; simp at h; simp [h]
    · rw [List.lookup_cons, beq_false_of_ne x] at h; exact List.mem_cons_of_mem _ (ih h)

/-- Neither a pad nor a stock value of the toss. -/
def Low (S : Site) (v : Nat → K) (it : Item) : Prop := S.stockVal v it = 0 ∧ ∀ c, it ≠ .pad c

theorem Low.val {it} (h : Low S v it) (t) : S.val path v t it = 0 := by
  cases it with
  | pad c => exact absurd rfl (h.2 c)
  | _ => exact h.1

theorem take_at (a : S.At path) : opAt path (S.Y.tk (2 * S.s)) =
    .take (((range (S.Y.p.tossed S.s)).map (Item.toss S.Y.q S.s)).map fun it => (it, S.Y.taken it)) := by
  have := a.2
  rw [a.1.take _ (by omega), needs, ite_eq_left (by omega), show 2 * S.s / 2 = S.s by omega]

theorem id_mem {k} (h : k < S.Y.p.tossed S.s) : (Item.toss S.Y.q S.s k, S.id k) ∈
    ((range (S.Y.p.tossed S.s)).map (Item.toss S.Y.q S.s)).map fun it => (it, S.Y.taken it) :=
  List.mem_map.2 ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 h, rfl⟩, rfl⟩

/-- What a step of taking puts in the place of a low item is low. -/
theorem low_source (sp : Shape path) (a : S.At path) {t l it} (e : opAt path t = .take l) (h : Low S v it)
    (c : t ≠ S.Y.tk (2 * S.s) ∨ ∀ k, it ≠ .toss S.Y.q S.s k) : Low S v ((l.lookup it).elim it .stock) := by
  cases x : l.lookup it with
  | none => exact h
  | some id =>
    have m := mem_lookup x
    by_cases y : t = S.Y.tk (2 * S.s)
    · rw [y, take_at a] at e
      cases e
      simp only [List.mem_map] at m
      obtain ⟨_, ⟨k, _, rfl⟩, z⟩ := m
      exact absurd (Prod.mk.inj z).1.symm (c.resolve_left (· y) k)
    · refine ⟨?_, nofun⟩
      show (List.find? _ _).elim 0 v = 0
      rw [List.find?_eq_none.2 fun k hk z => sp.apart _ _ _ _ e (take_at a) y _ m _ (id_mem (List.mem_range.1 hk))
        (of_decide_eq_true z).symm]
      rfl

theorem low_wire (w) : Low S v (.wire w) := ⟨rfl, nofun⟩

theorem hid_zero (sp : Shape path) (a : S.At path) (t it) (h : Low S v it)
    (c : t < S.r ∨ t ≤ S.r ∧ ∀ k, it ≠ .toss S.Y.q S.s k) : (S.theta path lead v).hid path t it = 0 := by
  induction t generalizing it with
  | zero => rfl
  | succ t ih =>
    have l : t < S.r := by omega
    have d : Tw.hidDrawn (S.theta path lead v) path t it = 0 := by
      rcases drawn_cases (S := S) (path := path) (lead := lead) (v := v) t it with x | x
      · rw [x.1]; exact ih it h (.inl l)
      · rw [x]; exact h.val t
    rw [hid_succ]
    split
    · next e => exact ih _ (low_source sp a e h (c.imp (by unfold Site.r; omega) (·.2))) (.inl l)
    · split <;> rfl
    · split
      · exact ih _ (low_wire _) (.inl l)
      · exact d
    · exact d

theorem hidPlus_zero (sp : Shape path) (a : S.At path) (t it) (h : Low S v it) (c : t < S.r) :
    (S.theta path lead v).hidPlus path t it = fun _ => 0 := by
  induction t generalizing it with
  | zero => rfl
  | succ t ih =>
    unfold Offsets.hidPlus
    split
    · next e => exact ih _ (low_source sp a e h (.inl (by unfold Site.r at c; omega))) (by omega)
    cases x : (opAt path t).draws.zipIdx.find? (·.1.1 = it) with
    | none => exact ih _ h (by omega)
    | some e =>
      have f := Tw.found x
      have y : e.1.1 = it := by simpa using List.find?_some x
      funext i
      simp only [Option.elim, Site.theta]
      split
      · rw [f]; simp only [y, h.val]
      · rfl

theorem stocked_succ {t id} (h : id ∈ (path.take (t + 1)).flatMap Op.stocked) :
    id ∈ (path.take t).flatMap Op.stocked ∨ id ∈ (opAt path t).stocked := by
  rw [List.take_add_one, List.flatMap_append, List.mem_append] at h
  refine h.imp_right fun h => ?_
  unfold opAt
  rw [List.getD_eq_getElem?_getD]
  cases x : path[t]? with
  | none => simp [x] at h
  | some o => simpa [x] using h

theorem stocked_mono {t id} (h : id ∈ (path.take t).flatMap Op.stocked ∨ id ∈ (opAt path t).stocked) :
    id ∈ (path.take (t + 1)).flatMap Op.stocked := by
  rw [List.take_add_one, List.flatMap_append, List.mem_append]
  refine h.imp_right fun h => ?_
  unfold opAt at h
  rw [List.getD_eq_getElem?_getD] at h
  cases x : path[t]? with
  | none => simp [x, Op.stocked, Op.draws] at h
  | some o => simpa [x] using h

theorem mem_stocked {op : Op n} {id} : id ∈ op.stocked ↔ Item.stock id ∈ op.draws.map (·.1) := by
  simp only [Op.stocked, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨⟨it, F⟩, m, e⟩
    cases it <;> simp at e
    exact ⟨_, m, by rw [e]⟩
  · rintro ⟨⟨it, F⟩, m, e⟩
    cases e
    exact ⟨_, m, rfl⟩

theorem hid_stock (sp : Shape path) {t id} (h : id ∈ (path.take t).flatMap Op.stocked) :
    (S.theta path lead v).hid path t (.stock id) = S.stockVal v (.stock id) := by
  induction t with
  | zero => simp at h
  | succ t ih =>
    have d : Tw.hidDrawn (S.theta path lead v) path t (.stock id) = S.stockVal v (.stock id) := by
      rcases drawn_cases (S := S) (path := path) (lead := lead) (v := v) t (.stock id) with x | x
      · rw [x.1]; exact ih ((stocked_succ h).resolve_right fun y => x.2 (mem_stocked.1 y))
      · exact x
    rw [hid_succ]
    split
    · next l e =>
      cases x : l.lookup (.stock id) with
      | none => exact ih ((stocked_succ h).resolve_right (by rw [e]; simp [Op.stocked, Op.draws]))
      | some z => exact absurd rfl ((sp.take _ _ e _ (mem_lookup x)).1 id)
    · next h => cases h
    · next h => cases h
    · exact d

theorem stockVal_id (sp : Shape path) (a : S.At path) {k} (h : k < S.Y.p.tossed S.s) : S.stockVal v (.stock (S.id k)) = v k := by
  have nd := sp.nodup _ _ (take_at a)
  simp only [List.map_map] at nd
  show (List.find? _ _).elim 0 v = _
  cases x : (range (S.Y.p.tossed S.s)).find? (S.id · = S.id k) with
  | none => simpa using List.find?_eq_none.1 x k (List.mem_range.2 h)
  | some k' =>
    have m := List.mem_range.1 (List.mem_of_find?_eq_some x)
    have e : S.id k' = S.id k := by simpa using List.find?_some x
    have : k' = k := (List.Nodup.getElem_inj nd (i := k') (j := k) (hi := by simpa using m) (hj := by simpa using h)).1 (by simpa [Site.id] using e)
    rw [this]; rfl

theorem fits {G : Committee n} {E : Full G} {P} (sp : Shape E.path) (hl : E.H lead = true) : (S.theta E.path lead v).Fits E P := by
  refine ⟨fun r t i => ?_, fun r t i => ?_, fun _ _ => total_eq_zero fun _ _ => rfl, fun _ _ h => nomatch h⟩
  · by_cases c : i = lead
    · subst c
      rw [ite_eq_left hl]
      simp only [Site.theta, ite_true]
      cases x : (opAt E.path r).draws[t]? with
      | none => rfl
      | some e =>
        rcases sp.draws r e (List.mem_of_getElem? x) with ⟨w, y⟩ | y
        · simp [y, (low_wire (S := S) (v := v) w).val]
        · simp [y]
    · simp only [Site.theta, ite_eq_right c]
      split
      · cases (E.op r).draws[t]? <;> simp
      · rfl
  · simp only [Site.theta]
    split
    · cases (E.op r).products[t]? <;> simp
    · rfl

section
variable {G : Committee n} {F E : Full G} {C : Choice n} {P : Program} {D : Nat}

theorem share_eq (sp : Shape E.path) (a : S.At E.path) {t i} (tw : TwinAt F E (S.theta E.path lead v) t i) {it} (h : Low S v it)
    (c : t < S.r ∨ t ≤ S.r ∧ ∀ k, it ≠ .toss S.Y.q S.s k) : (F.state t i).share it = (E.state t i).share it := by
  funext p; rw [tw.share, hid_zero sp a _ _ h c, Tw.scale_zero, K.add_zero]

theorem get_eq (sp : Shape E.path) (a : S.At E.path) {t i} (tw : TwinAt F E (S.theta E.path lead v) t i) (c : t < S.r) :
    (F.me t i).get = (E.me t i).get := by
  funext l p
  have (w : Wire) := share_eq sp a tw (low_wire w) (.inl c)
  simp only [Me.get, Full.me, Full.source, this, tw.pub]

theorem memory_eq (sp : Shape E.path) (a : S.At E.path) {t i} (tw : TwinAt F E (S.theta E.path lead v) t i) (l : t < S.r) (q ps) :
    (F.me t i).memory q ps = (E.me t i).memory q ps := by
  funext k c
  have g := get_eq sp a tw l
  cases c with
  | reshared s slot => exact congrFun (share_eq sp a tw (it := .reshared q s slot) ⟨rfl, nofun⟩ (.inl l)) k
  | part m => exact congrFun (share_eq sp a tw (it := .part q m) ⟨rfl, nofun⟩ (.inl l)) k
  | _ => simp only [Me.memory, g]

theorem core_cases (sp : Shape E.path) {t o} (e : (E.op t).core = o) :
    E.op t = o ∨ E.op t = .spread o ∧ ((∃ q p s, o = .toss q p s true) ∨ (∃ q p ps, o = .verify q p ps true) ∨ ∃ x b, o = .opening x b true) := by
  cases x : E.op t with
  | spread o' => rw [x] at e; cases e; exact .inr ⟨rfl, sp.spread t _ x⟩
  | _ => rw [x] at e; exact .inl e

theorem quiet (sp : Shape E.path) (sh : Shifted F E (S.theta E.path lead v)) (a : S.At E.path) {t} (h : t < S.r)
    (tw : Twin F E (S.theta E.path lead v) t) : Quiet F E (S.theta E.path lead v) t := by
  unfold Quiet
  split
  · next ps k via u e =>
    replace e := (core_cases sp e).resolve_right (by simp)
    intro i hi p hp
    have nd := sp.layer _ _ _ _ _ e
    have op : (F.me t i).operand p = (E.me t i).operand p := by funext l k; simp only [Me.operand, get_eq sp a (tw i hi) h]
    have mk : (F.me t i).share (.wire (.mask p.name)) = (E.me t i).share (.wire (.mask p.name)) :=
      share_eq sp a (tw i hi) (low_wire _) (.inl h)
    have pr : (E.op t).products = ps := by rw [e]; rfl
    simp only [Me.word, op, mk, pr]
    split
    · next um =>
      have := sh.zero t i _ p hi (by rw [pr]; exact at_idxOf nd hp) um
      simp only [Site.theta, K.add_zero] at this
      exact congrArg (fun z => _ + (_ + z)) this
    · next um =>
      have m : p ∈ ordinary ps := List.mem_filter.2 ⟨hp, by simpa using um⟩
      have x := at_idxOf ((List.filter_sublist.map _).nodup nd) m
      have y : (opAt E.path t).draws[((ordinary ps).map (·.name)).idxOf p.name]? = some (.wire (.result p.name), p.field) := by
        rw [show opAt E.path t = _ from e]; simp only [Op.draws, results, List.getElem?_map]; exact congrArg (Option.map _) x
      have := sh.additive t i _ _ hi y
      simp only [Site.theta, y, Option.elim, (low_wire (S := S) (v := v) _).val, ite_self, K.add_zero] at this
      exact congrArg (fun z => _ + z) this
  · next q p ps s e =>
    intro i hi slot _
    have pl := (tw i hi).plus (.reshared q s slot)
    rw [hidPlus_zero sp a _ (.reshared q s slot) ⟨rfl, nofun⟩ h, K.add_zero] at pl
    have ts := (tw i hi).tosses
    simp only [Me.reshareWord, memory_eq sp a (tw i hi) h]
    simp only [Full.me, pl, ts]
  · exact fun k _ => hid_zero sp a _ _ ⟨rfl, nofun⟩ (.inl h)
  · exact fun k _ => hid_zero sp a _ _ ⟨rfl, nofun⟩ (.inl h)
  · trivial

theorem twins (ht : TwinStep) (g : E.Good C P D) (sp : Shape E.path) (sh : Shifted F E (S.theta E.path lead v)) (a : S.At E.path) {t}
    (h : t ≤ S.r) : (∀ u, u < t → Quiet F E (S.theta E.path lead v) u) ∧ Twin F E (S.theta E.path lead v) t := by
  induction t with
  | zero => exact ⟨nofun, ht _ _ _ _ _ _ _ _ g sh 0 nofun⟩
  | succ t ih =>
    have ih := ih (by omega)
    have q : ∀ u, u < t + 1 → Quiet F E (S.theta E.path lead v) u := fun u l => by
      by_cases e : u = t
      · exact e ▸ quiet sp sh a (by omega) ih.2
      · exact ih.1 u (by omega)
    exact ⟨q, ht _ _ _ _ _ _ _ _ g sh _ q⟩

theorem message_of (sh : Shifted F E (S.theta E.path lead v)) {t j} (hj : E.Honest j) (to) (no : E.forces t to = false)
    (h : ∀ key, (F.me t j).content (E.op t) to key = (E.me t j).content (E.op t) to key ∨ key ∉ G.keys (E.op t) j to) :
    F.message t j to = E.message t j to := by
  have o := Tw.op_eq sh t
  have f : F.forces t to = false := by rw [← no]; simp only [Full.forces, o, sh.corrupt]
  simp only [Full.message, Full.messageOf, f, no, sh.corrupt, show E.corrupt j = false from hj, o, Bool.false_eq_true, ite_false]
  exact List.map_congr_left fun key m => (h key).resolve_right fun x => x m

theorem reach_honest {a t j} (h : E.reach a t j) : E.Honest j := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih h.1

theorem reach_passes {a t j u} (h : E.reach a t j) (l : u < t) : E.passes u j = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : u = t
    · exact e ▸ h.2.2.1
    · exact ih h.1 (by omega)

theorem calm (hv : ValueStep) (g : E.Good C P D) (sp : Shape E.path) (sh : Shifted F E (S.theta E.path lead v)) (a : S.At E.path)
    (hg : S.HasG E) {t j b} (h : t < S.r) (tw : Twin F E (S.theta E.path lead v) t) (re : E.reach b t j) :
    Calm F E (S.theta E.path lead v) t j := by
  have hj := reach_honest re
  have T := tw j hj
  by_cases pa : (E.op t).parts = true
  · exact .inl pa
  refine .inr ?_
  split
  · next c m mono fr e =>
    replace e := (core_cases sp e).resolve_right (by simp)
    refine fun to => message_of sh hj to (by simp only [Full.forces, e]) fun key => ?_
    rw [e]
    cases key with
    | plane gr p =>
      refine .inl ?_
      show (F.state t j).share (.pad c) p + combination m mono ((F.state t j).gamma c) fr ((F.state t j).share · p) =
        (E.state t j).share (.pad c) p + combination m mono ((E.state t j).gamma c) fr ((E.state t j).share · p)
      obtain ⟨u, y, fresh, ids, rfl, o0, o1, o2, efr, wires⟩ := sp.certify _ _ _ _ _ e
      obtain ⟨i, hi, ok, eg⟩ := hg
      have ej : (E.state (u + 3) j).gamma = S.γ (u + 3) := by
        rw [eg]; simp only [ite_eq_left (Nat.le_of_lt h)]
        exact gamma_eq hv g hj hi (fun _ _ _ l _ => reach_passes re l) fun w c s l => ok w c s (by omega)
      have pad : (S.theta E.path lead v).hid E.path (u + 3) (.pad c) = combination m mono (S.γ (u + 3) c) fr (S.stockVal v) := by
        have d := (drawn_cases (S := S) (path := E.path) (lead := lead) (v := v) u (.pad c)).resolve_left fun x => x.2 (by rw [o0]; simp [Op.draws])
        have h1 : (S.theta E.path lead v).hid E.path (u + 1) (.pad c) = S.val E.path v u (.pad c) := by rw [hid_succ, o0]; exact d
        have h2 : (S.theta E.path lead v).hid E.path (u + 2) (.pad c) = S.val E.path v u (.pad c) := by rw [hid_succ, o1, Tw.hidDrawn, o1]; exact h1
        have h3 : (S.theta E.path lead v).hid E.path (u + 3) (.pad c) = S.val E.path v u (.pad c) := by rw [hid_succ, o2, Tw.hidDrawn, o2]; exact h2
        rw [h3, Site.val, show opAt E.path (u + 3) = _ from e]
      have each : ∀ x ∈ fr, (S.theta E.path lead v).hid E.path (u + 3) x.1 = S.stockVal v x.1 := fun x hx => by
        rw [efr] at hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨w, z⟩ := wires x hx
          rw [z]; exact hid_zero sp a _ _ (low_wire w) (.inl h)
        · obtain ⟨id, hid, rfl⟩ := List.mem_map.1 hx
          exact hid_stock sp (stocked_mono (.inl (stocked_mono (.inl (stocked_mono (.inr (mem_stocked.2 (by rw [o0]; simp [Op.draws, hid]))))))))
      rw [T.gamma, ej, T.share, pad,
        combination_congr (x := fun it => (F.state (u + 3) j).share it p) (y := fun it => (E.state (u + 3) j).share it p + times (G.scheme.one E.H j p) (S.stockVal v it)) _ _ _
          fun x hx => by rw [T.share, each x hx]; rfl,
        combination_add, combination_times]
      simp only [Table.scale]
      grind
    | _ => exact .inr (by simp [Committee.keys])
  · next q p ps bb e =>
    have sec (to) : (F.me t j).secrets to (.verify q p ps bb) = (E.me t j).secrets to (.verify q p ps bb) := by
      have ts : (F.me t j).tosses = (E.me t j).tosses := T.tosses
      simp only [Me.secrets, memory_eq sp a T h, ts]
    have rv (to xs key) := Tw.reveal_congr (a := F.me t j) (b := E.me t j) rfl (op := E.op t) (fun x => absurd x pa) to xs key
    rcases core_cases sp e with e | ⟨e, -⟩ <;>
    · refine fun to => message_of sh hj to (by simp only [Full.forces, e]) fun key => ?_
      have rv := rv to
      rw [e] at rv ⊢
      cases key with
      | plane gr k => exact .inl ((congrArg (fun xs => (F.me t j).reveal _ to xs (.plane gr k)) (sec to)).trans (rv _ (.plane gr k)))
      | _ => exact .inr (by simp [Committee.keys])
  · exact .inr fun w => hid_zero sp a _ _ (low_wire w) (.inl h)
  · exact .inr fun w => hid_zero sp a _ _ (low_wire w) (.inl h)
  · trivial

end
end Link
open Link

theorem linkStep (ht : TwinStep) (hr : ReachStep) (hv : ValueStep) (hs : ShapeStep) : LinkStep := by
  intro n I shift hsh S out lead τ v a hl sent F F' hg
  replace a : S.At F.path := a
  have g : F.Good I.C I.P I.D := I.good ..
  have sp := (hs _ _ F _ _ _ g).shape
  have sh : Shifted F' F (S.theta F.path lead v) := hsh τ _ _ sent out _ (fits (E := F) sp hl) fun _ _ _ => rfl
  have tw {t} (h : t ≤ S.r) := twins ht g sp sh a h
  have R (b) := hr _ _ F' F _ _ _ _ b g sh S.r (tw (Nat.le_refl _)).1 fun t j l re => calm hv g sp sh a hg l (tw (by omega)).2 re
  refine ⟨?_, fun b t i l => (R b).1 t i l, fun b t i l => (R b).2 t i l, fun t i l hi => ?_⟩
  · obtain ⟨i, hi, ok, eg⟩ := hg
    refine ⟨i, hi, fun u c s l e => ?_, ?_⟩
    · have e : F.op u = .gamma c s := e
      rw [Tw.passes_eq sh (tw (by omega)).2 ((tw (Nat.le_refl _)).1 _ l) (by rw [e]; trivial), ok u c s l e]
    · rw [eg]; funext t; split
      · next l => exact ((tw l).2 i hi).gamma.symm
      · rfl
  · have T := (tw l).2 i hi
    refine ⟨fun it h1 h2 h3 => share_eq sp a T ⟨?_, h2⟩ (.inr ⟨l, h1⟩), fun k hk m p => ?_, T.pub, T.tosses, T.gamma, T.published⟩
    · cases it with
      | stock id => exact absurd rfl (h3 id)
      | _ => rfl
    · rw [T.share, hid_stock sp m, stockVal_id sp a hk]

end Faest.Shamir.Miss
