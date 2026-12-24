import Shamir.Protocol.MissDefs
import Rep3.Protocol.Paths
/-! What the steps of a path look like. -/
namespace Faest.Shamir.Miss
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses)
open List (finRange range)
variable {n : Nat}

theorem fresh_wires (inputs) (before : List Instr) : ∀ e ∈ freshWires inputs before, ∃ w, e.1 = .wire w := by
  unfold freshWires
  suffices ∀ l : Items, (∀ e ∈ l, ∃ w, e.1 = .wire w) → ∀ e ∈ before.foldl (init := l) (fun l i => match i with
    | .coin j => l ++ [(.wire (.coin j), .F2)]
    | .mask m F => l ++ [(.wire (.mask m), F)]
    | .layer ps => l ++ results ps
    | _ => []), ∃ w, e.1 = .wire w from this _ (by simp only [List.mem_map]; rintro _ ⟨⟨a, b⟩, _, rfl⟩; exact ⟨_, rfl⟩)
  induction before with
  | nil => exact fun l h => h
  | cons i rest ih =>
    intro l h
    refine ih _ fun e he => ?_
    cases i <;> simp only [List.mem_append, List.mem_singleton, results, List.mem_map, List.not_mem_nil] at he
    all_goals first
      | (rcases he with he | rfl; exact h e he; exact ⟨_, rfl⟩)
      | (rcases he with he | ⟨_, _, rfl⟩; exact h e he; exact ⟨_, rfl⟩)

abbrev stockItems (ids : List Nat) : Items := ids.map fun id => (Item.stock id, Subfield.big)

/-- A certification starts at t. -/
def Block (l : List (Op n)) (t : Nat) (c : Tag) (s : Nat) (mono : Weights) (y : Supply n) (fresh : Items) (ids : List Nat) : Prop :=
  l[t]? = some (.draw (stockItems ids ++ (.pad c :: (range s).map (Item.gamma c)).map (·, .big)) y) ∧ l[t + 1]? = some .compare ∧
    l[t + 2]? = some (.gamma c s) ∧ l[t + 3]? = some (.certify c s mono (fresh ++ stockItems ids)) ∧ ∀ e ∈ fresh, ∃ w, e.1 = .wire w

structure Certs (l : List (Op n)) : Prop where
  back : ∀ u c s mono fr, l[u]? = some (.certify c s mono fr) → ∃ t c s mono y fresh ids, u = t + 3 ∧ Block l t c s mono y fresh ids
  forth : ∀ t d y id F, l[t]? = some (.draw d y) → (Item.stock id, F) ∈ d → ∃ c s mono y fresh ids, Block l t c s mono y fresh ids

theorem some_left {α : Type} {a : List α} (b : List α) {t : Nat} {x} (h : a[t]? = some x) : (a ++ b)[t]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

theorem some_right {α : Type} (a : List α) {b : List α} {t : Nat} {x} (h : b[t]? = some x) : (a ++ b)[a.length + t]? = some x := by
  rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, h]

theorem Block.left {a : List (Op n)} (b) {t c s mono y fresh ids} (h : Block a t c s mono y fresh ids) : Block (a ++ b) t c s mono y fresh ids :=
  ⟨some_left b h.1, some_left b h.2.1, some_left b h.2.2.1, some_left b h.2.2.2.1, h.2.2.2.2⟩

theorem Block.right (a : List (Op n)) {b t c s mono y fresh ids} (h : Block b t c s mono y fresh ids) :
    Block (a ++ b) (a.length + t) c s mono y fresh ids :=
  ⟨some_right a h.1, some_right a h.2.1, some_right a h.2.2.1, some_right a h.2.2.2.1, h.2.2.2.2⟩

theorem split {α : Type} {a b : List α} {u : Nat} {x} (h : (a ++ b)[u]? = some x) : a[u]? = some x ∨ ∃ t, u = a.length + t ∧ b[t]? = some x := by
  by_cases l : u < a.length
  · exact .inl (by rwa [List.getElem?_append_left l] at h)
  · exact .inr ⟨u - a.length, by omega, by rwa [List.getElem?_append_right (by omega)] at h⟩

theorem Certs.append {a b : List (Op n)} (ha : Certs a) (hb : Certs b) : Certs (a ++ b) := by
  refine ⟨fun u c s mono fr h => ?_, fun t d y id F h m => ?_⟩
  · rcases split h with h | ⟨u', e', h⟩
    · obtain ⟨t, _, _, _, _, _, _, e, k⟩ := ha.back _ _ _ _ _ h
      exact ⟨t, _, _, _, _, _, _, e, k.left b⟩
    · obtain ⟨t, _, _, _, _, _, _, e, k⟩ := hb.back _ _ _ _ _ h
      exact ⟨a.length + t, _, _, _, _, _, _, by omega, k.right a⟩
  · rcases split h with h | ⟨u', e', h⟩
    · obtain ⟨_, _, _, _, _, _, k⟩ := ha.forth _ _ _ _ _ h m
      exact ⟨_, _, _, _, _, _, k.left b⟩
    · obtain ⟨_, _, _, _, _, _, k⟩ := hb.forth _ _ _ _ _ h m
      exact ⟨_, _, _, _, _, _, e' ▸ k.right a⟩

def Bare : Op n → Prop
  | .certify .. => False
  | .draw d _ => ∀ id F, (Item.stock id, F) ∉ d
  | _ => True

theorem Certs.bare {l : List (Op n)} (h : ∀ op ∈ l, Bare op) : Certs l :=
  ⟨fun _ _ _ _ _ e => (h _ (List.mem_of_getElem? e)).elim, fun _ _ _ id F e m => absurd m (h _ (List.mem_of_getElem? e) id F)⟩

theorem Certs.flatMap {α : Type} (l : List α) (f : α → List (Op n)) (h : ∀ x, Certs (f x)) : Certs (l.flatMap f) := by
  induction l with
  | nil => exact .bare nofun
  | cons x l ih => exact (h x).append ih

theorem certs_certify (S : Settings n) (a m fresh) (ids : List Nat) (hw : ∀ e ∈ fresh, ∃ w, e.1 = Item.wire w) :
    Certs (S.certify a m fresh (stockItems ids)) := by
  have k : Block (S.certify a m fresh (stockItems ids)) 0 _ _ _ _ fresh ids := ⟨rfl, rfl, rfl, rfl, hw⟩
  refine ⟨fun u c s mono fr h => ⟨0, _, _, _, _, _, _, ?_, k⟩, fun t d y id F h _ => ?_⟩
  · match u, h with
    | 3, _ => rfl
    | 0, h | 1, h | 2, h => cases h
    | u + 4, h => simp [Settings.certify] at h
  · match t, h with
    | 0, _ => exact ⟨_, _, _, _, _, _, k⟩
    | 3, h | 1, h | 2, h => cases h
    | u + 4, h => simp [Settings.certify] at h

theorem bare_reveal (b) {op : Op n} (h : Bare op) : ∀ o ∈ reveal b op, Bare o := by
  unfold reveal; split
  · intro o ho
    rcases List.mem_cons.1 ho with rfl | ho
    · trivial
    · exact List.mem_singleton.1 ho ▸ h
  · exact fun o ho => List.mem_singleton.1 ho ▸ h

theorem certs_stage (S : Settings n) (a fresh m) (hw : ∀ e ∈ fresh, ∃ w, e.1 = Item.wire w) : Certs (S.stage a fresh m) := by
  unfold Settings.stage
  refine Certs.append ?_ (.bare fun op h => ?_)
  · split
    · exact certs_certify S a m fresh _ hw
    · split
      · exact .bare nofun
      · exact certs_certify S a m [] _ nofun
  · rcases List.mem_cons.1 h with rfl | h
    · trivial
    · split at h
      · exact bare_reveal _ (by trivial) _ h
      · rw [List.mem_singleton.1 h]; trivial

theorem certs_ops (S : Settings n) (inputs a i) : Certs (S.ops inputs a i) := by
  have c : Certs (if (freshWires inputs a).isEmpty then [] else S.certify a 0 (freshWires inputs a) []) := by
    split
    · exact .bare nofun
    · exact certs_certify S a 0 _ [] (fresh_wires _ _)
  cases i with
  | check =>
    refine (Certs.flatMap _ _ fun m => certs_stage S a _ m (fresh_wires _ _)).append (.bare fun op h => ?_)
    rcases List.mem_cons.1 h with rfl | h
    · trivial
    · exact bare_reveal _ (by trivial) _ h
  | opening x => exact c.append (.bare (bare_reveal _ (by trivial)))
  | give x => exact c.append (.bare (by simp [Bare]))
  | _ => exact .bare (by simp [Settings.ops, Bare])

theorem certs_path (S : Settings n) (inputs branch) : Certs (S.path inputs branch) := by
  have (rest before : List Instr) : Certs (S.opsFrom inputs before rest) := by
    induction rest generalizing before with
    | nil => exact .bare nofun
    | cons i rest ih => exact (certs_ops S inputs before i).append (ih _)
  exact Certs.append (a := [_]) (.bare (by simp [Bare])) (this branch [])

/-! ## Single steps -/

def Role (q : Nat) (it : Item) : Prop := (∃ s k, it = .toss q s k) ∨ (∃ s x, it = .reshared q s x) ∨ ∃ l, it = .part q l
def Spare (it : Item) : Prop := (∃ id, it = .stock id) ∨ (∃ c, it = .pad c) ∨ ∃ c k, it = .gamma c k

theorem needs_role {q p m it} (h : it ∈ needs q p m) : Role q it := by
  unfold needs at h
  split at h
  · obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; exact .inl ⟨_, _, rfl⟩
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; exact .inr (.inl ⟨_, _, rfl⟩)
    · split at h
      · obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; exact .inr (.inr ⟨_, rfl⟩)
      · cases h

/-- The steps of a certification. -/
def CertOp : Op n → Prop
  | .draw d _ => ∀ e ∈ d, Spare e.1 ∧ e.2 = .big
  | .compare | .gamma .. | .certify .. => True
  | _ => False

theorem certOp_certify (S : Settings n) (a m fresh) (ids : List Nat) : ∀ op ∈ S.certify a m fresh (stockItems ids), CertOp op := by
  simp only [Settings.certify, List.mem_cons, List.not_mem_nil, or_false]
  rintro op (rfl | rfl | rfl | rfl) <;> try trivial
  intro e he
  simp only [List.mem_append, List.mem_map, List.mem_cons] at he
  rcases he with ⟨_, _, rfl⟩ | ⟨_, rfl | ⟨_, _, rfl⟩, rfl⟩
  · exact ⟨.inl ⟨_, rfl⟩, rfl⟩
  · exact ⟨.inr (.inl ⟨_, rfl⟩), rfl⟩
  · exact ⟨.inr (.inr ⟨_, _, rfl⟩), rfl⟩

def Nice : Op n → Prop
  | .take l => ∃ q, ∀ e ∈ l, Role q e.1
  | .draw d _ => ∀ e ∈ d, (∃ w, e.1 = .wire w) ∨ e.2 = .big
  | .spread o => (∃ q p s, o = .toss q p s true) ∨ (∃ q p ps, o = .verify q p ps true) ∨ ∃ x b, o = .opening x b true
  | _ => True

theorem CertOp.nice {op : Op n} (h : CertOp op) : Nice op := by
  cases op <;> first | trivial | exact h.elim | exact fun e he => .inr (h e he).2

theorem nice_reveal {b} {f : Bool → Op n} (h : Nice (.spread (f true))) (h' : ∀ b, Nice (f b)) : ∀ o ∈ reveal b (f b), Nice o := by
  cases b <;> simp [reveal, h, h']

def certPart (S : Settings n) (a : List Instr) (fresh : Items) (m : Nat) : List (Op n) :=
  if m = 0 then S.certify a m fresh (stockItems (S.refill a m))
  else if (stockItems (S.refill a m)).isEmpty then [] else S.certify a m [] (stockItems (S.refill a m))

def tailPart (S : Settings n) (a : List Instr) (m : Nat) : List (Op n) :=
  if m % 2 = 0 then reveal (S.parts a m) (.toss a.length (S.plan a) (m / 2) (S.parts a m)) else [.reshare a.length (S.plan a) (unchecked a) (m / 2)]

theorem stage_eq (S : Settings n) (a fresh m) : S.stage a fresh m =
    certPart S a fresh m ++ .take ((needs a.length (S.plan a) m).map fun it => (it, S.taken a it)) :: tailPart S a m := rfl

theorem certOp_part (S : Settings n) (a fresh m) : ∀ op ∈ certPart S a fresh m, CertOp op := by
  unfold certPart
  split
  · exact certOp_certify S a m fresh _
  · split
    · nofun
    · exact certOp_certify S a m [] _

theorem nice_ops (S : Settings n) (inputs a i) : ∀ op ∈ S.ops inputs a i, Nice op := by
  have c : ∀ op ∈ (if (freshWires inputs a).isEmpty then [] else S.certify a 0 (freshWires inputs a) []), Nice op := by
    split
    · nofun
    · exact fun op h => (certOp_certify S a 0 _ [] op h).nice
  intro op h
  cases i with
  | check =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨m, _, h⟩ := List.mem_flatMap.1 h
      rw [stage_eq] at h
      rcases List.mem_append.1 h with h | h
      · exact (certOp_part _ _ _ _ _ h).nice
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨a.length, fun e he => by obtain ⟨_, x, rfl⟩ := List.mem_map.1 he; exact needs_role x⟩
      unfold tailPart at h
      split at h
      · exact nice_reveal (f := .toss _ _ _) (.inl ⟨_, _, _, rfl⟩) (fun _ => trivial) _ h
      · rw [List.mem_singleton.1 h]; trivial
    · rcases List.mem_cons.1 h with rfl | h
      · trivial
      · exact nice_reveal (f := .verify _ _ _) (.inr (.inl ⟨_, _, _, rfl⟩)) (fun _ => trivial) _ h
  | opening x =>
    rcases List.mem_append.1 h with h | h
    · exact c _ h
    · exact nice_reveal (f := .opening _ _) (.inr (.inr ⟨_, _, rfl⟩)) (fun _ => trivial) _ h
  | give x =>
    rcases List.mem_append.1 h with h | h
    · exact c _ h
    · rw [List.mem_singleton.1 h]; trivial
  | layer ps => simp only [Settings.ops, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> trivial
  | _ => rw [List.mem_singleton.1 h]; simp [Nice]

theorem mem_opsFrom (S : Settings n) (inputs) {op} (before rest) (h : op ∈ S.opsFrom inputs before rest) :
    ∃ a i, i ∈ rest ∧ op ∈ S.ops inputs a i := by
  induction rest generalizing before with
  | nil => cases h
  | cons i rest ih =>
    rcases List.mem_append.1 h with h | h
    · exact ⟨_, i, List.mem_cons_self, h⟩
    · obtain ⟨a, j, x, y⟩ := ih _ h
      exact ⟨a, j, List.mem_cons_of_mem _ x, y⟩

theorem opAt_some {path : List (Op n)} {t op} (h : path[t]? = some op) : opAt path t = op := by simp [opAt, h]

theorem opAt_cases (path : List (Op n)) (t) : path[t]? = some (opAt path t) ∨ opAt path t = .take [] := by
  cases h : path[t]? <;> simp [opAt, h]

theorem nice_path (S : Settings n) (inputs branch t) : Nice (opAt (S.path inputs branch) t) := by
  rcases opAt_cases (S.path inputs branch) t with h | h
  · rcases List.mem_cons.1 (List.mem_of_getElem? h) with h | h
    · rw [h]; trivial
    · obtain ⟨a, i, _, h⟩ := mem_opsFrom _ _ _ _ h
      exact nice_ops S inputs a i _ h
  · rw [h]; exact ⟨0, nofun⟩

theorem layer_ops (S : Settings n) (inputs a i) {ps k via u} (h : Op.layer ps k via u ∈ S.ops inputs a i) : i = .layer ps := by
  have c : Op.layer ps k via u ∉ (if (freshWires inputs a).isEmpty then [] else S.certify a 0 (freshWires inputs a) []) := by
    split
    · nofun
    · exact fun h => certOp_certify S a 0 _ [] _ h
  have r (b) (o : Op n) (x : Op.layer ps k via u ∈ reveal b o) : o = .layer ps k via u := by
    unfold reveal at x; split at x <;> simp at x <;> exact x.symm
  cases i with
  | check =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨m, _, h⟩ := List.mem_flatMap.1 h
      rw [stage_eq] at h
      rcases List.mem_append.1 h with h | h
      · exact (certOp_part _ _ _ _ _ h).elim
      rcases List.mem_cons.1 h with h | h
      · cases h
      unfold tailPart at h
      split at h
      · cases r _ _ h
      · cases List.mem_singleton.1 h
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · cases r _ _ h
  | opening x =>
    rcases List.mem_append.1 h with h | h
    · exact absurd h c
    · cases r _ _ h
  | give x =>
    rcases List.mem_append.1 h with h | h
    · exact absurd h c
    · cases List.mem_singleton.1 h
  | layer ps => simp [Settings.ops] at h; rw [h.1]
  | _ => cases List.mem_singleton.1 h

theorem flat_apart {α β : Type} {l : List α} {f : α → List β} (nd : (l.flatMap f).Nodup) :
    (∀ (t : Nat) x, l[t]? = some x → (f x).Nodup) ∧
    ∀ (t t' : Nat) x x', l[t]? = some x → l[t']? = some x' → t ≠ t' → ∀ a ∈ f x, ∀ b ∈ f x', a ≠ b := by
  have := List.pairwise_flatMap.1 nd
  refine ⟨fun t x h => this.1 x (List.mem_of_getElem? h), fun t t' x x' h h' ne a ha b hb => ?_⟩
  obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 h'
  rcases Nat.lt_or_gt_of_ne ne with x | x
  · exact List.pairwise_iff_getElem.1 this.2 t t' l1 l2 x a ha b hb
  · exact fun e => List.pairwise_iff_getElem.1 this.2 t' t l2 l1 x b hb a ha e.symm

variable {G : Committee n} {F : Full G} {C : Choice n} {P : Program} {D : Nat}

theorem fits (g : F.Good C P D) : G.Fits D F.path := g.path ▸ g.valid.fits _ (Three.Paths.follow_branch ..)

theorem shape (g : F.Good C P D) : Shape F.path := by
  have nice (t) : Nice (opAt F.path t) := g.path ▸ nice_path ..
  have certs : Certs F.path := g.path ▸ certs_path ..
  have tk := flat_apart (fits g).taken
  have some {t op} (e : opAt F.path t = op) (ne : op ≠ .take []) : F.path[t]? = some op :=
    e ▸ (opAt_cases F.path t).resolve_right (e ▸ ne)
  refine ⟨fun t l e x hx => ?_, fun t x hx => ?_, fun t o e => ?_, fun u c s mono fr e => ?_, fun t l e => ?_,
    fun t t' l l' e e' ne x hx y hy => ?_, fun t ps k via u e => ?_⟩
  · have := nice t
    rw [e] at this
    obtain ⟨q, h⟩ := this
    rcases h x hx with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact ⟨nofun, nofun⟩
  · have := nice t
    generalize opAt F.path t = op at this hx
    cases op with
    | draw d _ => exact this x hx
    | layer ps _ _ _ => obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact .inl ⟨_, rfl⟩
    | _ => cases hx
  · have := nice t
    rwa [e] at this
  · obtain ⟨t, c', s', mono', y, fresh, ids, rfl, k⟩ := certs.back _ _ _ _ _ (some e nofun)
    have := (opAt_some k.2.2.2.1).symm.trans e
    cases this
    exact ⟨t, y, fresh, ids, rfl, opAt_some k.1, opAt_some k.2.1, opAt_some k.2.2.1, rfl, k.2.2.2.2⟩
  · by_cases z : l = []
    · simp [z]
    · exact tk.1 t _ (some e fun x => z (Op.take.inj x))
  · exact tk.2 t t' _ _ (some e fun z => by cases z; cases hx) (some e' fun z => by cases z; cases hy) ne _
      (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
  · have m := List.mem_of_getElem? (some e nofun)
    rw [g.path, Choice.path, Settings.path, List.mem_cons] at m
    obtain ⟨a, i, m, h⟩ := mem_opsFrom _ _ _ _ (m.resolve_left nofun)
    rw [layer_ops _ _ _ _ h] at m
    have nd := (g.valid.listing.wellFormed _ (Three.Paths.follow_branch C.listing F.out.opened)).names
    obtain ⟨a, b, x⟩ := List.append_of_mem m
    rw [x] at nd
    simp only [products, List.flatMap_append, List.flatMap_cons, Instr.products, List.map_append] at nd
    exact (List.nodup_append.1 (List.nodup_append.1 nd).2.1).1

end Faest.Shamir.Miss
