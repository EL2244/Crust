import SeedEngine.Proof.HonestPromise
import SeedEngine.Statement.Promise
/-! An invariant of the functionality with its log: the definitions, and what later states keep. -/
noncomputable section
namespace SeedEngine.Proof.Promise
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- The part of a record that results read. -/
def strip (B : G.Record) : G.Record :=
  { B with given := fun _ _ => none, terms := fun _ _ => none, own := fun _ => none, spoiled := False }

/-- The name has passed, with the record `C`. -/
def Closed (s : G.Func) (rid : G.Dg) (C : G.Record) : Prop := ∃ B, s.records rid = some B ∧ strip B = C ∧ C.first.isSome

theorem Closed.unique {s : G.Func} {rid C C'} (h : Closed s rid C) (h' : Closed s rid C') : C = C' := by
  obtain ⟨B, a, rfl, -⟩ := h
  obtain ⟨B', a', rfl, -⟩ := h'
  rw [Option.some.inj (a.symm.trans a')]

/-- What held at a pass. -/
def Sound (C : G.Record) (t : G.Sets → G.Stream) : Prop :=
  let P := C.req.prog
  C.Joined ∧ P.span ≤ C.stage ∧ ∃ j a, C.priv j = some a ∧ (∀ c, P.Holds (C.hand t) (C.run t a) c) ∧
    (P.Linked → P.gap (C.hand t) (C.run t a) = 0) ∧
    (∀ r, 1 ≤ r → r ≤ P.depth → P.test r (P.pub (P.before (r + 1) (C.run t a)))) ∧
    ∀ p i value b, P.role p = .input i value → i ∈ G.plus.1 → i ∈ P.preparers → 1 ≤ P.round p → P.round p ≤ P.depth + 1 →
      C.priv i = some b → i ∉ G.corrupt → C.run t a p = P.truth (C.hand t) (fun _ => b) (C.run t a) p

/-- A record and a later one of the same name. -/
structure Ext (B B' : G.Record) : Prop where
  x : B'.x = B.x
  req : B'.req = B.req
  priv : ∀ j a, B.priv j = some a → B'.priv j = some a
  spoiled : B.spoiled → B'.spoiled
  first : B.first.isSome → strip B' = strip B

theorem Ext.refl (B : G.Record) : Ext B B := ⟨rfl, rfl, fun _ _ => id, id, fun _ => rfl⟩

theorem Ext.joined {B B' : G.Record} (h : Ext B B') (k : B.Joined) : B'.Joined := fun j a b => by
  rw [h.req] at a
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (k j a b)
  rw [h.priv j x e]; rfl

/-- A state and a later one. -/
structure Later (s s' : G.Func) : Prop where
  known : s.known.isSome → s'.known = s.known
  hid : s'.hid = s.hid
  records : ∀ rid B, s.records rid = some B → ∃ B', s'.records rid = some B' ∧ Ext B B'
  made : ∀ g, (s.made g).isSome → (s'.made g).isSome

theorem Later.streams {s s' : G.Func} (h : Later s s') (k : s.known.isSome) : s'.streams = s.streams := by
  funext P rid; simp only [Func.streams, h.known k, h.hid]

theorem Later.closed {s s' : G.Func} (h : Later s s') {rid C} (k : Closed s rid C) : Closed s' rid C := by
  obtain ⟨B, a, rfl, b⟩ := k
  obtain ⟨B', a', e⟩ := h.records _ _ a
  exact ⟨B', a', e.first b, b⟩

theorem records_update {s : G.Func} {rid : G.Dg} {B' : G.Record} (h : ∀ B, s.records rid = some B → Ext B B') :
    ∀ n B, s.records n = some B → ∃ B'', update s.records rid (some B') n = some B'' ∧ Ext B B'' := fun n B e => by
  by_cases k : n = rid
  · subst k; exact ⟨B', update_self .., h B e⟩
  · exact ⟨B, by rwa [update_of_ne k], .refl B⟩

theorem records_same {s : G.Func} : ∀ n B, s.records n = some B → ∃ B'', s.records n = some B'' ∧ Ext B B'' :=
  fun _ B e => ⟨B, e, .refl B⟩

/-- The carried wire has the value of the output at its address. -/
def Source (s : G.Func) (y : G.Request) (car : G.Cars) (k : G.S) (c : G.Car k) (ad : G.Address) : Prop :=
  ∃ C z j a u, Closed s ad.rid C ∧ C.first = some ((y.source k c).1, z) ∧ C.priv j = some a ∧
    C.req.prog.out k (y.source k c).2 = some u ∧ u.tag = some ad.tag ∧ u.wire.slot = ad.slot ∧ u.knows = ad.knows ∧
    car k c = C.req.prog.wire u.wire none (C.hand (s.streams C.req.prog ad.rid)) (C.run (s.streams C.req.prog ad.rid) a)

/-- What holds of each record. -/
structure Rec (X : G.Profile) (l : G.Log) (s : G.Func) (rid : G.Dg) (B : G.Record) : Prop where
  parse : X.parse B.x = some B.req
  known : s.known.isSome
  priv : ∀ j a, B.priv j = some a → j ∉ G.corrupt ∧ B.req.prog.allowed j a ∧ ∃ n, l.Started j n B.x a rid
  car : ∀ k c, B.car k c ∈ (G.kind k).W
  reads : ∀ k c ad, B.req.prog.reads k c = some ad → Source s B.req B.car k c ad
  las : ∀ k n, B.las k n ∈ (G.kind k).W
  needs : ∀ k n, B.req.prog.needs k n → ∃ z, ⟨.inl (.store k n (B.las k n) z), ()⟩ ∈ l
  given : ∀ j r e, B.given j r = some e → (B.priv j).isSome
  own : ∀ p j value e a, B.req.prog.role p = .input j value → j ∈ G.plus.1 → B.given j (B.req.prog.round p) = some e →
    B.priv j = some a → B.own p = some (B.req.prog.truth (B.hand (s.streams B.req.prog rid)) (fun _ => a) e p)
  spoiled : B.spoiled → B.first = none ∧ ¬ B.req.prog.Sealed
  first : ∀ g z, B.first = some (g, z) → (s.made g).isSome ∧ Sound (strip B) (s.streams B.req.prog rid)

theorem Source.later {s s' : G.Func} (h : Later s s') (k : s.known.isSome) {y car k' c ad} (r : Source s y car k' c ad) :
    Source s' y car k' c ad := by
  obtain ⟨C, z, j, a, u, b, r⟩ := r
  exact ⟨C, z, j, a, u, h.closed b, by rwa [h.streams k]⟩

theorem Rec.later {l l' : G.Log} {s s' : G.Func} {rid B} (r : Rec X l s rid B) (hl : l ⊆ l') (h : Later s s') :
    Rec X l' s' rid B where
  parse := r.parse
  known := by rw [h.known r.known]; exact r.known
  priv j a e := ⟨(r.priv j a e).1, (r.priv j a e).2.1, (r.priv j a e).2.2.imp fun _ k => hl k⟩
  car := r.car
  reads k c ad e := (r.reads k c ad e).later h r.known
  las := r.las
  needs k n e := (r.needs k n e).imp fun _ k => hl k
  given := r.given
  own := by rw [h.streams r.known]; exact r.own
  spoiled := r.spoiled
  first g z e := ⟨h.made _ (r.first g z e).1, by rw [h.streams r.known]; exact (r.first g z e).2⟩

/-- The state of a run on the name `rid` with the private values `a`. -/
def Belongs (s : G.Func) (i : G.H) (rid : G.Dg) (a : G.Priv) : G.Stand → Prop
  | .idle => False
  | .joined n | .going n _ => n = rid
  | .over => True
  | .passed out => ∃ C g z got, Closed s rid C ∧ C.first = some (g, z) ∧ out = C.result (s.streams C.req.prog rid) a rid i g got z

theorem Belongs.later {s s' : G.Func} (h : Later s s') (k : s.known.isSome) {i rid a t} (b : Belongs s i rid a t) :
    Belongs s' i rid a t := by
  cases t with
  | passed out => obtain ⟨C, g, z, got, c, r⟩ := b; exact ⟨C, g, z, got, h.closed c, by rwa [h.streams k]⟩
  | _ => exact b

/-- The invariant. -/
structure Inv (X : G.Profile) (l : G.Log) (s : G.Func) : Prop where
  salt : ∀ i, (s.salt i).isSome → i ∉ G.corrupt ∧ s.known.isSome
  used : ∀ i n, s.stand i n ≠ .idle → n < s.count i ∨ n = s.count i ∧ s.salt i = none
  got : ∀ i n out, ⟨.inl (.result i n), some out⟩ ∈ l → s.stand i n = .passed out
  store : ∀ k n v z, s.store k n = some (v, z) → v ∈ (G.kind k).W ∧ ⟨.inl (.store k n v z), ()⟩ ∈ l
  known : ∀ k, s.known = some k → ⟨.inr (.fix k), ()⟩ ∈ l
  each : ∀ rid B, s.records rid = some B → Rec X l s rid B
  run : ∀ i n x a rid, l.Started i n x a rid →
    ∃ B, s.records rid = some B ∧ B.x = x ∧ B.priv i = some a ∧ Belongs s i rid a (s.stand i n)
  back : ∀ i n rid, (s.stand i n = .joined rid ∨ ∃ r, s.stand i n = .going rid r) → ∃ x a, l.Started i n x a rid
  going : ∀ i n rid r, s.stand i n = .going rid r → ∃ B, s.records rid = some B ∧ B.Joined
  once : ∀ i n x a m x' a' rid, l.Started i n x a rid → l.Started i m x' a' rid → n = m
  made : ∀ g outs, s.made g = some outs → ∃ rid C z j a, Closed s rid C ∧ C.first = some (g, z) ∧ C.priv j = some a ∧
    outs = C.outputs (s.streams C.req.prog rid) a rid
  uniq : ∀ rid rid' C C' g z z', Closed s rid C → Closed s rid' C' → C.first = some (g, z) → C'.first = some (g, z') → rid = rid'
  spoil : ∀ rid, l.Spoiled rid → ∃ B, s.records rid = some B ∧ B.spoiled

theorem inv_first (t : G.Dg → G.Stream) : Inv X [] (first t) where
  salt := nofun
  used _ _ h := absurd rfl h
  got := nofun
  store := nofun
  known := nofun
  each := nofun
  run := nofun
  back _ _ _ h := by rcases h with h | ⟨_, h⟩ <;> cases h
  going := nofun
  once := nofun
  made := nofun
  uniq _ _ _ _ _ _ _ h := by obtain ⟨_, h, -⟩ := h; cases h
  spoil _ h := by obtain ⟨_, h⟩ := h; cases h

theorem Inv.closed_known {l : G.Log} {s : G.Func} (h : Inv X l s) {rid C} (c : Closed s rid C) : s.known.isSome := by
  obtain ⟨B, e, -⟩ := c; exact (h.each _ _ e).known

/-- The entry is no start that succeeds, no result and no spoil. -/
def Plain (e : (c : G.Both) × Both.Ans G c) : Prop :=
  (∀ i x a r, e ≠ ⟨.inl (.start i x a), some r⟩) ∧ (∀ i n out, e ≠ ⟨.inl (.result i n), some out⟩) ∧
    ∀ rid a, e ≠ ⟨.inr (.spoil rid), some a⟩

/-- The frame of a step that changes at most the record of `rid` and the run `(i, n)`. -/
theorem Inv.frame {l : G.Log} {s s' : G.Func} (h : Inv X l s) (e : (c : G.Both) × Both.Ans G c) (later : Later s s')
    (salt : ∀ i, (s'.salt i).isSome → i ∉ G.corrupt ∧ s'.known.isSome)
    (used : ∀ i n, s'.stand i n ≠ .idle → n < s'.count i ∨ n = s'.count i ∧ s'.salt i = none)
    (got : ∀ i n out, s.stand i n = .passed out ∨ e = ⟨.inl (.result i n), some out⟩ → s'.stand i n = .passed out)
    (store : ∀ k n v z, s'.store k n = some (v, z) →
      s.store k n = some (v, z) ∨ v ∈ (G.kind k).W ∧ e = ⟨.inl (.store k n v z), ()⟩)
    (known : ∀ k, s'.known = some k → s.known = some k ∨ e = ⟨.inr (.fix k), ()⟩)
    (each : ∀ rid B, s'.records rid = some B → s.records rid = some B ∨ Rec X (e :: l) s' rid B)
    (run : ∀ i n x a rid, l.Started i n x a rid → s'.stand i n = s.stand i n ∨ Belongs s' i rid a (s'.stand i n))
    (new : ∀ i n x a rid, e = ⟨.inl (.start i x a), some (rid, n)⟩ →
      (∃ B, s'.records rid = some B ∧ B.x = x ∧ B.priv i = some a ∧ s'.stand i n = .joined rid) ∧
        ∀ m x' a', ¬ l.Started i m x' a' rid)
    (back : ∀ i n rid, (s'.stand i n = .joined rid ∨ ∃ r, s'.stand i n = .going rid r) →
      (s.stand i n = .joined rid ∨ ∃ r, s.stand i n = .going rid r) ∨ ∃ x a, e = ⟨.inl (.start i x a), some (rid, n)⟩)
    (going : ∀ i n rid r, s'.stand i n = .going rid r → (∃ r, s.stand i n = .going rid r) ∨ ∃ B, s.records rid = some B ∧ B.Joined)
    (made : ∀ g outs, s'.made g = some outs → s.made g = some outs ∨ ∃ rid C z j a, Closed s' rid C ∧ C.first = some (g, z) ∧
      C.priv j = some a ∧ outs = C.outputs (s'.streams C.req.prog rid) a rid)
    (uniq : ∀ rid C, Closed s' rid C → Closed s rid C ∨ ∀ g z, C.first = some (g, z) → s.made g = none ∧
      ∀ rid' C', Closed s' rid' C' → rid' = rid ∨ Closed s rid' C')
    (spoil : ∀ rid a, e = ⟨.inr (.spoil rid), some a⟩ → ∃ B, s'.records rid = some B ∧ B.spoiled) : Inv X (e :: l) s' where
  salt := salt
  used := used
  got i n out k := got i n out ((List.mem_cons.1 k).elim (fun k => .inr k.symm) fun k => .inl (h.got i n out k))
  store k n v z a := (store k n v z a).elim (fun a => ⟨(h.store k n v z a).1, List.mem_cons_of_mem _ (h.store k n v z a).2⟩)
    fun a => ⟨a.1, a.2 ▸ List.mem_cons_self⟩
  known k a := (known k a).elim (fun a => List.mem_cons_of_mem _ (h.known k a)) fun a => a ▸ List.mem_cons_self
  each rid B a := (each rid B a).elim (fun a => (h.each rid B a).later (List.subset_cons_self ..) later) id
  run i n x a rid k := by
    rcases List.mem_cons.1 k with k | k
    · obtain ⟨B, a1, a2, a3, a4⟩ := (new i n x a rid k.symm).1
      exact ⟨B, a1, a2, a3, by rw [a4]; rfl⟩
    · obtain ⟨B, a1, a2, a3, a4⟩ := h.run i n x a rid k
      obtain ⟨B', b1, b2⟩ := later.records _ _ a1
      refine ⟨B', b1, b2.x.trans a2, b2.priv _ _ a3, (run i n x a rid k).elim (fun b => ?_) id⟩
      rw [b]; exact a4.later later (h.each _ _ a1).known
  back i n rid k := by
    rcases back i n rid k with k | ⟨x, a, k⟩
    · obtain ⟨x, a, k⟩ := h.back i n rid k
      exact ⟨x, a, List.mem_cons_of_mem _ k⟩
    · exact ⟨x, a, k ▸ List.mem_cons_self⟩
  going i n rid r k := by
    obtain ⟨B, a, b⟩ := (going i n rid r k).elim (fun ⟨r, k⟩ => h.going i n rid r k) id
    obtain ⟨B', b1, b2⟩ := later.records _ _ a
    exact ⟨B', b1, b2.joined b⟩
  once i n x a m x' a' rid k k' := by
    rcases List.mem_cons.1 k with k | k <;> rcases List.mem_cons.1 k' with k' | k'
    · have := k.trans k'.symm
      cases this; rfl
    · exact absurd k' ((new _ _ _ _ _ k.symm).2 _ _ _)
    · exact absurd k ((new _ _ _ _ _ k'.symm).2 _ _ _)
    · exact h.once _ _ _ _ _ _ _ _ k k'
  made g outs k := (made g outs k).elim (fun k => by
    obtain ⟨rid, C, z, j, a, c, r⟩ := h.made g outs k
    exact ⟨rid, C, z, j, a, later.closed c, by rwa [later.streams (h.closed_known c)]⟩) id
  uniq rid rid' C C' g z z' c c' f f' := by
    have old : ∀ {rid C z}, Closed s rid C → C.first = some (g, z) → s.made g ≠ none := fun ⟨B, b1, b2, _⟩ f k => by
      subst b2
      have := ((h.each _ _ b1).first _ _ f).1
      simp [k] at this
    rcases uniq _ _ c with k | k
    · rcases uniq _ _ c' with k' | k'
      · exact h.uniq _ _ _ _ _ _ _ k k' f f'
      · exact absurd (k' _ _ f').1 (old k f)
    · exact ((k _ _ f).2 _ _ c').elim Eq.symm fun k' => absurd (k _ _ f).1 (old k' f')
  spoil rid k := by
    obtain ⟨a, k⟩ := k
    rcases List.mem_cons.1 k with k | k
    · exact spoil rid a k.symm
    · obtain ⟨B, a1, a2⟩ := h.spoil rid ⟨a, k⟩
      obtain ⟨B', b1, b2⟩ := later.records _ _ a1
      exact ⟨B', b1, b2.spoiled a2⟩

end SeedEngine.Proof.Promise
