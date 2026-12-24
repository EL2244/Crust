import Shamir.Protocol.Stable
import Shamir.Protocol.Layout
import Shamir.Protocol.CompleteDefs
import Shamir.Protocol.Basic
import Shamir.Protocol.Place
import Rep3.Protocol.PrivacyOrder
import Rep3.Protocol.Strings
import Rep3.Protocol.Check
/-! If nobody is corrupt, all sharings are valid and all members agree. -/
namespace Faest.Shamir.Honest
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell)
open List (finRange range)
variable {n ν : Nat} {ι : Type}

def Linear (φ : (ι → K) → K) : Prop := ∀ x y, φ (fun w => x w + y w) = φ x + φ y

theorem Linear.zero {φ : (ι → K) → K} (h : Linear φ) : φ (fun _ => 0) = 0 := by
  have := h (fun _ => 0) (fun _ => 0)
  simp only [Rep3.K.add_zero] at this; grind
theorem Linear.total {φ : (ι → K) → K} (h : Linear φ) {κ : Type} (l : List κ) (f : κ → ι → K) :
    φ (fun w => total l (f · w)) = total l fun a => φ (f a) := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact (h (f a) _).trans (congrArg _ ih)
theorem Linear.times {φ : (ι → K) → K} (h : Linear φ) (b : Bool) (x : ι → K) : φ (fun w => times b (x w)) = times b (φ x) := by
  cases b
  · exact h.zero
  · rfl
theorem Linear.eval {φ : (ι → K) → K} (h : Linear φ) (c : Table n ν) (x : ι → Sharing n ν) :
    c.eval (fun i p => φ (x · i p)) = φ fun w => c.eval (x w) := by
  simp only [Table.eval, sum, h.total, h.times]
theorem Linear.value {φ : (ι → K) → K} (h : Linear φ) (x : ι → Sharing n ν) :
    value (fun i p => φ (x · i p)) = φ fun w => value (x w) := by
  simp only [Shamir.value, sum, h.total]
theorem Linear.valid {φ : (ι → K) → K} (h : Linear φ) {S : Scheme n} {x : ι → Sharing n S.ν} (v : ∀ w, S.valid (x w) = true) :
    S.valid (fun i p => φ (x · i p)) = true := by
  simp only [Scheme.valid, List.all_eq_true, decide_eq_true_eq] at *
  intro c hc
  rw [h.eval, funext fun w => v w c hc, h.zero]

theorem linear_combination (s mono γ fresh) : Linear (combination s mono γ fresh) := fun x y => by
  have e : (fresh.flatMap fun e => e.2.encode (x e.1 + y e.1)) =
      Three.xorBits (fresh.flatMap fun e => e.2.encode (x e.1)) (fresh.flatMap fun e => e.2.encode (y e.1)) ∧
      (fresh.flatMap fun e => e.2.encode (x e.1)).length = (fresh.flatMap fun e => e.2.encode (y e.1)).length := by
    induction fresh with
    | nil => exact ⟨rfl, by simp only [List.flatMap_nil]⟩
    | cons a l ih =>
      have len : (a.2.encode (x a.1)).length = (a.2.encode (y a.1)).length := by simp only [Subfield.length_encode]
      simp only [List.flatMap_cons, List.length_append]
      rw [Three.append_xor len, Three.encode_xorBits, ih.1, len, ih.2]; exact ⟨rfl, rfl⟩
  simp only [combination, ← total_add, e.1, Layout.element_xor _ e.2]
  exact total_congr fun _ _ => Lean.Grind.Semiring.left_distrib ..

variable {G : Committee n} {F : Full G} {C : Choice n} {P : Program} {D : Nat}

structure Core (F : Full G) (r : Nat) : Prop where
  valid : ∀ it, G.scheme.valid (F.sharing r it) = true
  pub : ∀ i j, (F.state r i).pub = (F.state r j).pub
  tosses : ∀ i j, (F.state r i).tosses = (F.state r j).tosses
  gamma : ∀ i j, (F.state r i).gamma = (F.state r j).gamma
  published : ∀ i j, (F.state r i).published = (F.state r j).published

theorem total_masked (a : F.AllHonest) {r ps k v u} (e : F.op r = .layer ps k v u) {i j m A} (s : toKings ps v m = false)
    (hi : Key.product m ∈ G.keys (F.op r) i i) (hj : Key.product m ∈ G.keys (F.op r) j j) :
    (F.inbox r i).total A (.product m) = (F.inbox r j).total A (.product m) := by
  have f (i) := Full.forces_of_not_opening (F := F) (r := r) (by rw [e]; rfl) i
  have key {i} (hi : Key.product m ∈ G.keys (F.op r) i i) (l) : Key.product m ∈ G.keys (F.op r) l i := by
    rw [e] at hi ⊢
    simp only [Committee.keys, Committee.dealKeys, List.mem_append] at hi ⊢
    refine .inr (hi.resolve_left ?_)
    split <;> simp
  refine sum_congr fun l => ?_
  rw [Full.inbox_honest (a l) (f i), Full.inbox_honest (a l) (f j), ite_eq_left (key hi l), ite_eq_left (key hj l), e]
  simp [Me.content, s]

theorem mem_masked {ps k v u p} (h : p ∈ Three.maskedOf ps) (i j : Fin n) : Key.product p.name ∈ G.keys (.layer ps k v u) i j := by
  obtain ⟨x, y⟩ := List.mem_filter.1 h
  exact List.mem_append_right _ (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨x, by simp [y]⟩, rfl⟩)

theorem total_sum (a : F.AllHonest) {r q p ps s} (e : F.op r = .reshare q p ps s) (i j m) :
    (F.inbox r i).total .big (.sum m) = (F.inbox r j).total .big (.sum m) := by
  have f (i) := Full.forces_of_not_opening (F := F) (r := r) (by rw [e]; rfl) i
  refine sum_congr fun l => ?_
  rw [Full.inbox_honest (a l) (f i), Full.inbox_honest (a l) (f j), e]; rfl

theorem values_eq (a : F.AllHonest) {r} (h : (F.op r).reveals = true) (ng : ∀ x b, F.op r ≠ .give x b) (ns : ∀ o, F.op r ≠ .spread o) (i j) :
    G.values i (F.op r) (F.inbox r i) = G.values j (F.op r) (F.inbox r j) := by
  obtain ⟨s, gr, sh⟩ := Full.public_reveal ng ns i j
  have e : G.values j (F.op r) (F.inbox r j) = G.values i (F.op r) (F.inbox r j) := by simp only [Committee.values, s, gr]
  rw [e]
  refine G.values_congr _ _ fun g hg => funext fun l => ?_
  cases hp : (F.op r).parts
  · have ns := Op.isSpread_false.2 ns
    rw [Full.group_honest h hp ns i (a l) hg, Full.group_honest h hp ns j (a l) (gr ▸ hg), sh]
  · rw [Full.group_parts hp i (a l) hg, Full.group_parts hp j (a l) (gr ▸ hg)]

theorem drawn_valid (m : HonestMaterial F) {r} (c : Core F r) (it) :
    G.scheme.valid (fun i => ((F.me r i).drawn (F.op r) (F.inbox r i)).share it) = true := by
  simp only [Me.drawn]
  cases e : (F.op r).draws.zipIdx.find? (·.1.1 = it) with
  | none => exact c.valid it
  | some x =>
    have := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some e)
    exact (m.double r x.2 x.1 this).1

theorem named_name {ps m p} (h : named ps m = some p) : p ∈ ps ∧ p.name = m :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem heard_eq (g : F.Good C P D) (a : F.AllHonest) {r ps k} (e : F.op r = .settle ps k false) {p} (hp : p ∈ ordinary ps) {i}
    (hi : G.scheme.court (k.first p.name) i = true) : (F.state r i).heard p.name = (F.state r (k.first p.name)).heard p.name := by
  obtain ⟨x, y, br, rfl, rfl, hv⟩ := g.place e
  have l : F.op (Paths.pos C.settings P.inputs x) = .layer ps (C.settings.king x) false (C.settings.supply x 0) := by
    rw [Full.op, g.path_eq, br, hv]; exact Paths.layerAt ..
  have mem {j} (hj : G.scheme.court ((C.settings.king x).first p.name) j = true) :
      Key.product p.name ∈ G.keys (F.op (Paths.pos C.settings P.inputs x)) j j := by
    rw [l]
    exact List.mem_append_right _ (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨(List.mem_filter.1 hp).1, by simp [hj]⟩, rfl⟩)
  have t A := total_masked a l (A := A) rfl (mem hi) (mem (g.laws.court_self _))
  rw [Full.state_succ (a _), Full.state_succ (a _), l]
  simp only [Me.update]
  cases o : named ps p.name with
  | none => simp only [Option.elim]
  | some p' => simp only [Option.elim, (named_name o).2]; exact t _

theorem same_name {ps : List Product} (nd : (ps.map (·.name)).Nodup) {p q} (hp : p ∈ ps) (hq : q ∈ ps) (e : p.name = q.name) : p = q := by
  induction ps with
  | nil => cases hp
  | cons x ps ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · rfl
    · exact absurd (List.mem_map.2 ⟨_, hq', e.symm⟩) nd.1
    · exact absurd (List.mem_map.2 ⟨_, hp', e⟩) nd.1
    · exact ih nd.2 hp' hq'

theorem settle_nodup (g : F.Good C P D) {r ps k v} (e : F.op r = .settle ps k v) : ((ordinary ps).map (·.name)).Nodup := by
  obtain ⟨x, y, br, -⟩ := g.place e
  exact (List.filter_sublist.map _).nodup (g.layer_nodup' br)

theorem valid_shift {x : Sharing n G.ν} (v : G.scheme.valid x = true) {c : Table n G.ν} (hc : ∀ w, G.scheme.valid (c.scale w) = true)
    {w : Fin n → K} (w₀ : K) (h : ∀ i p, c i p = true → w i = w₀) : G.scheme.valid (fun i p => x i p + c.scale (w i) i p) = true := by
  have : (fun i p => x i p + c.scale (w i) i p) = fun i p => x i p + c.scale w₀ i p := by
    funext i p
    cases e : c i p
    · simp [Table.scale, e]
    · simp only [h i p e]
  rw [this]; exact Scheme.valid_add v (hc w₀)

theorem share_valid (g : F.Good C P D) (a : F.AllHonest) (m : HonestMaterial F) {r} (c : Core F r) (it) :
    G.scheme.valid (F.sharing (r + 1) it) = true := by
  have d := drawn_valid m c
  obtain ⟨i₀, -⟩ := g.exists_H
  have e : F.sharing (r + 1) it = fun i => ((F.me r i).update (F.op r) (F.inbox r i)).share it := by
    funext i; rw [Full.sharing, Full.state_succ (a i)]
  rw [e]
  cases o : F.op r with
  | input bits u =>
    obtain ⟨rfl, -⟩ := g.place o
    rw [o] at d
    replace d := d it
    rcases it with (⟨x, y⟩ | _ | _ | _) | _ | _ | _ | _ | _ | _
    rotate_left
    iterate 9 exact d
    simp only [Me.update]
    by_cases h : (x, y) ∈ bits
    · simp only [h, ite_true]; exact m.input bits u x y o h
    · simp only [h, ite_false]; exact Scheme.valid_zero
  | layer ps k v u =>
    rw [o] at d
    rcases it with (_ | _ | _ | x) | _ | _ | _ | _ | _ | _
    iterate 3 exact d _
    rotate_left
    iterate 6 exact d _
    simp only [Me.update]
    cases y : named (Three.maskedOf ps) x with
    | none => exact d _
    | some p =>
      exact valid_shift (c.valid (.wire (.mask x))) (fun w => (g.laws.unit w).1) _ fun i _ _ =>
        total_masked a o (j := i₀) (toKings_masked (named_name y).1 _) (o ▸ mem_masked (named_name y).1 ..) (o ▸ mem_masked (named_name y).1 ..)
  | settle ps k v =>
    rw [o] at d
    rcases it with (_ | _ | _ | x) | _ | _ | _ | _ | _ | _
    iterate 3 exact d _
    rotate_left
    iterate 6 exact d _
    simp only [Me.update]
    cases y : named (ordinary ps) x with
    | none => exact d _
    | some p =>
      obtain ⟨hp, rfl⟩ := named_name y
      refine Scheme.valid_add (d (.wire (.result p.name))) (valid_sum fun j => ?_)
      have l := g.laws.forCourt j
      have z := valid_shift Scheme.valid_zero (fun w => (l.one w).1) (w := fun i => if v then p.field.proj (F.inbox r i j (.product p.name))
          else times (j = k.first p.name) ((F.state r i).heard p.name))
        (if v then p.field.proj (if k.has p j then (F.state r j).heard p.name else 0) else times (j = k.first p.name) ((F.state r j).heard p.name))
        fun i q h => ?_
      · simp only [Rep3.K.zero_add] at z; exact z
      have hi : G.scheme.court j i = true := by
        cases z : G.scheme.court j i
        · rw [l.oneOutside i q z] at h; cases h
        · rfl
      cases v
      · by_cases f : j = k.first p.name
        · subst f; exact congrArg (times _) (heard_eq g a o hp hi)
        · simp [f]
      · simp only [ite_true]
        rw [Full.inbox_honest (a _) (Full.forces_of_not_opening (by rw [o]; rfl) i), o]
        refine congrArg _ (ite_congr (propext ⟨fun m => ?_, fun m => List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp [hi, m]⟩, rfl⟩⟩)
          (fun _ => rfl) fun _ => rfl)
        obtain ⟨p', x, e⟩ := List.mem_map.1 m
        obtain ⟨x, z⟩ := List.mem_filter.1 x
        rw [same_name (settle_nodup g o) x hp (Key.product.inj e)] at z
        simpa [hi] using z
  | reshare q p ps s =>
    rw [o] at d
    rcases it with _ | _ | ⟨q', s', slot⟩ | _ | _ | _ | _
    iterate 2 exact d _
    rotate_left
    iterate 4 exact d _
    simp only [Me.update]
    by_cases h : q' = q ∧ s' = s ∧ slot ∈ p.slots s
    · simp only [h, and_self, ite_true]
      obtain ⟨rfl, rfl, -⟩ := h
      exact valid_shift (d (.reshared q' s' slot)) (fun w => (g.laws.unit w).1) _ fun i _ _ => total_sum a o i i₀ _
    · simp only [h, ite_false, Rep3.K.add_zero]; exact d _
  | take l => rw [o] at d; exact d _
  | _ => rw [o] at d; exact d _

theorem update_tosses (me : Me G) (op inbox) : (me.update op inbox).tosses = match op with
    | .toss q _ s _ => fun q' s' => if q' = q ∧ s' = s then ((G.values me.i op inbox).getD · 0) else me.tosses q' s'
    | _ => me.tosses := by cases op <;> rfl
theorem update_gamma (me : Me G) (op inbox) : (me.update op inbox).gamma = match op with
    | .gamma q _ => fun q' => if q' = q then ((G.values me.i op inbox).getD · 0) else me.gamma q'
    | _ => me.gamma := by cases op <;> rfl

theorem core (g : F.Good C P D) (a : F.AllHonest) (m : HonestMaterial F) (r) : Core F r := by
  induction r with
  | zero => exact ⟨fun _ => Scheme.valid_zero, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ r c =>
    have pb (i j) : (F.state (r + 1) i).published = (F.state (r + 1) j).published := by
      rw [Full.state_succ (a i), Full.state_succ (a j), Full.update_published, Full.update_published]
      refine congr (congrArg _ (c.published i j)) ?_
      cases o : F.op r with
      | layer ps k v u => 
        simp only [Full.added]
        exact congrArg _ <| Three.pack_congr fun p hp => congrArg _ <| total_masked a o (toKings_masked hp _) (o ▸ mem_masked hp ..) (o ▸ mem_masked hp ..)
      | reshare q p ps s => simp only [Full.added]; exact List.map_congr_left fun k _ => total_sum a o i j k
      | _ => simp only [Full.added]
    refine ⟨share_valid g a m c, fun i j => (Full.published_eq g _ i j (a i) (a j) (pb i j)).1, fun i j => ?_, fun i j => ?_, pb⟩
    · rw [Full.state_succ (a i), Full.state_succ (a j), update_tosses, update_tosses]
      cases o : F.op r with
      | toss q p s b =>
        have v := values_eq a (r := r) (by rw [o]; rfl) (by rw [o]; nofun) (by rw [o]; nofun) i j
        rw [o] at v
        simp only [Full.me_i, v, Full.me_toLocal, c.tosses i j]
      | _ => simp only [Full.me_toLocal, c.tosses i j]
    · rw [Full.state_succ (a i), Full.state_succ (a j), update_gamma, update_gamma]
      cases o : F.op r with
      | gamma q s =>
        have v := values_eq a (r := r) (by rw [o]; rfl) (by rw [o]; nofun) (by rw [o]; nofun) i j
        rw [o] at v
        simp only [Full.me_i, v, Full.me_toLocal, c.gamma i j]
      | _ => simp only [Full.me_toLocal, c.gamma i j]

theorem get_valid (g : F.Good C P D) {r} (c : Core F r) {l : Lin} (h : l.Affine) : G.scheme.valid (fun i => (F.me r i).get l) = true := by
  obtain ⟨i₀, -⟩ := g.exists_H
  let pub := (F.state r i₀).pub
  have lin : Linear fun x => l ⟨x, pub⟩ + l ⟨fun _ => 0, pub⟩ := fun x y => by simp only [h pub x y]; grind
  have := Scheme.valid_add (lin.valid fun w => c.valid (.wire w)) (g.laws.unit (l ⟨fun _ => 0, pub⟩)).1
  refine Eq.trans (congrArg _ ?_) this
  funext i p
  simp only [Me.get, Full.me_toLocal, c.pub i i₀, Table.scale, Full.sharing, Full.me_i]
  cases G.scheme.unit i p <;> simp [pub] <;> grind

theorem cells_valid (g : F.Good C P D) {r} (c : Core F r) {q ps} (h : ∀ p ∈ ps, ∀ l ∈ p.operands, l.Affine) (x : Cell) :
    G.scheme.valid (F.cells r q ps x) = true := by
  have op {p} (hp : p ∈ ps) {l} (hl : l ∈ p.operands) := Scheme.valid_map (additive_proj p.field) (get_valid g c (h p hp l hl))
  cases x with
  | reshared s slot => exact c.valid (.reshared q s slot)
  | part l => exact c.valid (.part q l)
  | x t =>
    unfold Full.cells
    simp only [Me.memory, Memory.load]
    cases e : ps[t]? with
    | none => exact Scheme.valid_zero
    | some p => exact op (List.mem_of_getElem? e) (by simp [Product.operands])
  | y t =>
    unfold Full.cells
    simp only [Me.memory, Memory.load]
    cases e : ps[t]? with
    | none => exact Scheme.valid_zero
    | some p => exact op (List.mem_of_getElem? e) (by simp [Product.operands])
  | z t =>
    unfold Full.cells
    simp only [Me.memory, Memory.load]
    cases e : ps[t]? with
    | none => exact Scheme.valid_zero
    | some p =>
      exact Scheme.valid_add (get_valid g c (l := (·.val (.result p.name))) fun _ _ _ => by simp)
        (op (List.mem_of_getElem? e) (l := p.a) (by simp [Product.operands]))

theorem verify_facts (g : F.Good C P D) {r q p ps b} (o : F.op r = .verify q p ps b) :
    Three.CheckFacts p ps ∧ ∀ x ∈ ps, ∀ l ∈ x.operands, l.Affine := by
  obtain ⟨x, y, br, -, -, rfl, rfl, -⟩ := g.place o
  refine ⟨Three.checkStep _ _ (g.plan br), fun p hp l hl => ?_⟩
  have m : p ∈ products (F.branch C) := by
    rw [br, products, List.flatMap_append]; exact List.mem_append_left _ (Three.Val.unchecked_sub hp)
  obtain ⟨_, k⟩ := Three.Priv.available g.wellFormed m
  exact (k l hl).1

theorem getD_valid {α : Type} (l : List α) (f : α → Sharing n G.ν) (h : ∀ x ∈ l, G.scheme.valid (f x) = true) (k : Nat) :
    G.scheme.valid (fun i => (l.map (f · i)).getD k fun _ => 0) = true := by
  simp only [List.getD, List.getElem?_map]
  cases e : l[k]? with
  | none => exact Scheme.valid_zero
  | some x => exact h x (List.mem_of_getElem? e)

theorem secrets_verify {r} (c : Core F r) (q p ps b i j) (k : Nat) :
    (fun l => ((F.me r l).secrets j (.verify q p ps b)).getD k fun _ => 0) = fun l =>
    (((p.revealed ((F.state r i).tosses q)).map fun f l s => f (F.cells r q ps · l s)).map (· l)).getD k fun _ => 0 := by
  funext l
  simp only [Me.secrets, Full.me_toLocal, c.tosses l i, List.map_map]; rfl

theorem secret_verify {r q p ps b} (c : Core F r) (o : F.op r = .verify q p ps b) (i j k) : F.secret r j k = fun l =>
    (((p.revealed ((F.state r i).tosses q)).map fun f l s => f (F.cells r q ps · l s)).map (· l)).getD k fun _ => 0 := by
  unfold Full.secret; rw [o]; exact secrets_verify c ..

theorem secrets_valid (g : F.Good C P D) {r} (c : Core F r) {s} (ns : (F.op s).isSpread = false) (j) (k : Nat) :
    G.scheme.valid (fun i => ((F.me r i).secrets j (F.op s)).getD k fun _ => 0) = true := by
  cases o : F.op s with
  | gamma q s => exact getD_valid _ (fun k => F.sharing r (.gamma q k)) (fun _ _ => c.valid _) k
  | toss q p s b => exact getD_valid _ (fun k => F.sharing r (.toss q s k)) (fun _ _ => c.valid _) k
  | verify q p ps b =>
    obtain ⟨f, af⟩ := verify_facts g o
    rw [secrets_verify c q p ps b j]
    exact getD_valid _ id (List.forall_mem_map.2 fun x hx => Linear.valid (f.revealedAdditive _ x hx) (cells_valid g c af)) k
  | opening x b _ =>
    obtain ⟨u, v, br, -⟩ := g.place o
    have := (g.wellFormed.allowed u _ v br).2
    exact getD_valid x (fun l i k => Subfield.F2.proj ((F.me r i).get l k))
      (fun l hl => Scheme.valid_map (additive_proj _) (get_valid g c (this l hl).1)) k
  | give x b =>
    obtain ⟨u, y, v, br, -, rfl, -⟩ := g.place o
    have := (g.wellFormed.allowed u _ v br).2
    refine getD_valid _ (fun (e : Party × Nat × Lin) i k => Subfield.F2.proj ((F.me r i).get e.2.2 k))
      (fun e he => Scheme.valid_map (additive_proj _) (get_valid g c ?_)) k
    obtain ⟨a, -, h⟩ := List.mem_flatMap.1 he
    obtain ⟨t, ht, rfl⟩ := List.mem_mapIdx.1 (List.mem_filter.1 h).1
    exact (this a _ (List.getElem_mem ht)).1
  | spread x => rw [o] at ns; cases ns
  | _ => exact Scheme.valid_zero

theorem secret_valid (g : F.Good C P D) {r} (c : Core F r) (j k) : G.scheme.valid (F.secret r j k) = true := by
  cases ns : (F.op r).isSpread
  · exact secrets_valid g c ns j k
  · cases o : F.op r with
    | spread x =>
      obtain ⟨e, hp⟩ := g.after_spread o
      have := secrets_valid g c (s := r + 1) (e ▸ Op.not_spread_of_parts hp) j k
      unfold Full.secret; rw [o]; rw [e] at this; exact this
    | _ => rw [o] at ns; cases ns

theorem of_consistent (a : F.AllHonest) {x} (h : F.Consistent x) : G.scheme.valid x = true := by
  obtain ⟨y, v, e⟩ := h
  rw [funext fun i => e i (a i)]; exact v

theorem shown_valid (g : F.Good C P D) (a : F.AllHonest) {r} (c : Core F r) (i l) : G.scheme.valid (F.shown r i l) = true :=
  of_consistent a (g.consistent_shown (.of_valid (secret_valid g c i l)))

theorem reveals_of_lt (g : F.Good C P D) {r i k} (hk : k < G.groups i (F.op r)) : (F.op r).reveals = true := by
  cases e : (F.op r).reveals
  · have := G.width_pos g.laws (F.op r)
    rw [Committee.groups, G.shows_of_not_reveals e, Nat.div_eq_of_lt (by omega)] at hk; omega
  · rfl

theorem group_parts_eq (a : F.AllHonest) {s} (e : F.op s = .spread (F.op (s + 1))) (hp : (F.op (s + 1)).parts = true) (i) {k}
    (hk : k < G.groups i (F.op (s + 1))) : (F.inbox (s + 1) i).group k = fun j => G.scheme.unpacked (G.scheme.extended
      (fun m => G.scheme.packed fun q => F.shown s i ((k * (G.scheme.d + 1) + m) * G.ν + q)) j) := by
  funext j
  obtain ⟨-, gl, sh, -⟩ := Full.public_spread e hp j i
  rw [Full.group_parts hp i (a j) hk, Full.state_spread e, ← sh]
  exact congrArg G.scheme.unpacked (funext fun l => Full.group_spread e j (a l) (by rw [gl, e, G.groups_spread i hp]; exact hk))

theorem low (g : F.Good C P D) (a : F.AllHonest) (c : ∀ r, Core F r) (r i) :
    ((range (G.groups i (F.op r))).all fun k =>
      if (F.op r).parts then G.scheme.codeword ((F.inbox r i).group k) else G.scheme.lowDegree ((F.inbox r i).group k)) = true :=
  List.all_eq_true.2 fun k hk => by
    have hk := List.mem_range.1 hk
    have pk (s) (f : Fin G.ν → Nat) := (g.laws.pack (fun q => F.shown s i (f q)) fun _ => shown_valid g a (c s) ..).1
    cases hp : (F.op r).parts
    · rw [ite_eq_right nofun]
      cases ns : (F.op r).isSpread
      · rw [show (F.inbox r i).group k = _ from funext fun j => Full.group_honest (reveals_of_lt g hk) hp ns i (a j) hk]; exact pk ..
      · cases o : F.op r with
        | spread x => rw [show (F.inbox r i).group k = _ from funext fun j => Full.group_spread o i (a j) hk]; exact (g.laws.extend _ fun _ => pk ..).1 i
        | _ => rw [o] at ns; cases ns
    · obtain ⟨s, rfl, e⟩ := g.before_parts hp
      rw [ite_eq_left rfl, group_parts_eq a e hp i hk]; exact (g.laws.extend _ fun _ => pk ..).2.1

theorem values_value (g : F.Good C P D) (a : F.AllHonest) {r} (c : Core F r) (np : (F.op r).parts = false) (ns : (F.op r).isSpread = false)
    (i) {k} (hk : k < G.shows i (F.op r)) : (G.values i (F.op r) (F.inbox r i)).getD k 0 = value (F.shown r i k) := by
  have hg := G.lt_groups g.laws np ns hk
  rw [G.getD_values g.laws _ np ns _ hk, show (F.inbox r i).group _ = _ from funext fun j => Full.group_honest (reveals_of_lt g hg) np ns i (a j) hg,
    (g.laws.pack _ fun _ => shown_valid g a c ..).2]
  simp only [Nat.div_add_mod']

theorem values_value_parts (g : F.Good C P D) (a : F.AllHonest) {s} (c : Core F s) (e : F.op s = .spread (F.op (s + 1)))
    (hp : (F.op (s + 1)).parts = true) (i) {k} (hk : k < G.shows i (F.op (s + 1))) :
    (G.values i (F.op (s + 1)) (F.inbox (s + 1) i)).getD k 0 = value (F.shown s i k) := by
  have pk (f : Fin G.ν → Nat) := g.laws.pack (fun q => F.shown s i (f q)) fun _ => shown_valid g a c ..
  rw [G.getD_values_parts g.laws _ hp _ hk, group_parts_eq a e hp i (G.width_parts hp ▸ G.lt_groups' g.laws hk),
    (g.laws.extend _ fun _ => (pk _).1).2.2, Scheme.unpacked, (pk _).2]
  simp only [G.split_batch g.laws]

theorem values_verify (g : F.Good C P D) (a : F.AllHonest) (c : ∀ r, Core F r) {r q p ps b} (o : F.op r = .verify q p ps b) (i) {k}
    (hk : k < G.shows i (F.op r)) : (G.values i (F.op r) (F.inbox r i)).getD k 0 = value (F.secret r i k) := by
  cases hp : (F.op r).parts
  · rw [values_value g a (c r) hp (by rw [o]; rfl) i hk, Full.shown_unforced (Full.forces_of_not_opening (by rw [o]; rfl) i)]
  · obtain ⟨s, rfl, e⟩ := g.before_parts hp
    rw [values_value_parts g a (c s) e hp i hk, Full.shown_unforced (Full.forces_of_not_opening (by rw [e, o]; rfl) i)]
    refine congrArg value (funext fun l => ?_)
    simp only [Full.secret, Full.me, Full.state_spread e]
    rw [e, o]; rfl

theorem total_getD {α : Type} (l : List α) (d : α) (f : α → K) : total (range l.length) (fun k => f (l.getD k d)) = total l f := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.length_cons, List.range_succ_eq_map, total_cons, total_map, total_cons, ← ih]; rfl

theorem verify_values (g : F.Good C P D) (a : F.AllHonest) (c : ∀ r, Core F r) {r q p ps b} (o : F.op r = .verify q p ps b) (i) {k}
    (hk : k < 2 * p.length + 1) : (G.values i (F.op r) (F.inbox r i)).getD k 0 =
      (p.revealed ((F.state r i).tosses q)).getD k (fun _ => 0) (F.memory r q ps) := by
  obtain ⟨f, af⟩ := verify_facts g o
  rw [values_verify g a c o i (by rw [o]; exact hk), secret_verify (c r) o i]
  simp only [List.getD, List.getElem?_map]
  cases e : (p.revealed ((F.state r i).tosses q))[k]? with
  | none => exact value_zero
  | some x =>
    exact (Linear.value (f.revealedAdditive _ x (List.mem_of_getElem? e)) _).trans
      (congrArg x (funext fun y => (g.worth_valid (cells_valid g (c r) af y)).symm))

end Honest
open Honest

theorem stateStep (hm : MaterialStep) : StateStep := fun n G F C P D g a r => by
  have all := core g a (hm n G F C P D g a)
  have c := all r
  refine ⟨c.valid, c.pub, c.tosses, c.gamma, c.published, fun i => ?_⟩
  rw [Full.passes, (Full.wellFormed_iff r i).2 fun j h => (by rw [a j] at h; cases h), Bool.true_and]
  unfold Me.accepts
  simp only [Full.me_i, low g a all, Bool.true_and]
  have f (h : (F.op r).isOpening = false) (j) := Full.inbox_honest (F := F) (r := r) (i := i) (a j) (Full.forces_of_not_opening h i)
  cases o : F.op r with
  | compare =>
    rw [o] at f
    simp [f rfl, Committee.keys, Me.content, c.published _ i]
  | certify q s mono fresh =>
    rw [o] at f
    have e : (F.inbox r i).group 0 = fun j p => F.sharing r (.pad q) j p + combination s mono ((F.state r i).gamma q) fresh (F.sharing r · j p) := by
      funext j p
      rw [Inbox.group, f rfl, ite_eq_left (by simp [Committee.keys]), ← c.gamma j i]; rfl
    simp only [e]
    exact Scheme.valid_add (c.valid _) ((linear_combination _ _ _ _).valid c.valid)
  | toss q p s b =>
    cases s with
    | zero => rw [Full.state_succ (a i), update_tosses, o]; simp only [Full.me_i, and_self, ite_true]
    | succ s => rfl
  | verify q p ps b =>
    have v {k} := verify_values g a all o i (k := k)
    have len := (verify_facts g o).1.length ((F.state r i).tosses q)
    rw [o] at v
    dsimp only
    generalize (F.state r i).tosses q = T at v len ⊢
    generalize F.memory r q ps = M at v ⊢
    have e : (Rep3.total (List.range p.length) fun l => (G.values i (.verify q p ps b) (F.inbox r i)).getD l 0 *
        (G.values i (.verify q p ps b) (F.inbox r i)).getD (p.length + l) 0) = Rep3.Three.inner (p.claim T p.folds.length).uv M := by
      rw [Rep3.Three.inner, ← total_getD _ (fun _ => 0, fun _ => 0), len]
      refine Rep3.total_congr fun l hl => ?_
      have hl := List.mem_range.1 hl
      rw [v (by omega), v (by omega)]
      simp [Rep3.Three.Plan.revealed, List.getD, List.getElem?_append, len, hl, show ¬ p.length + l < p.length by omega]
    have e' : (G.values i (.verify q p ps b) (F.inbox r i)).getD (2 * p.length) 0 = (p.claim T p.folds.length).c M := by
      rw [v (by omega)]
      simp [Rep3.Three.Plan.revealed, List.getD, len, Nat.two_mul]
    simp only [e, e', Rep3.Three.Plan.defect]
    exact decide_eq_decide.2 ((by grind : ∀ x y : Rep3.K, x = y ↔ x + y = 0) _ _)
  | _ => rfl

end Faest.Shamir
