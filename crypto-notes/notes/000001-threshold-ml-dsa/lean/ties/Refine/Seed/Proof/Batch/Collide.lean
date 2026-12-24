import Refine.Seed.Proof.Batch.Fits

/-! # One plan for a batch, and collisions -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising
open _root_.Seed.Phase hiding Tables Core Game

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}

/-! ## One plan -/

theorem keys_zero (a w : ℕ) (A : Finset F) (y : Slot (types st) → F) (ω x j) :
    ∀ z ∈ slices A ((plan H st γ a w).lin y ω x + (plan H st γ a w).const y ω) j, ∀ k, keysWidth y ≤ k.val → z k = 0 := by
  intro z hz k hk
  rw [affine, slices] at hz
  obtain rfl := Option.some.inj (Option.ite_none_right_eq_some.1 hz).2
  exact sum_eq_zero fun l _ => by rw [keysAt, if_neg (not_lt.2 hk), mul_zero]

theorem columns_zero {b : List ℕ} {w : ℕ} {l : List F} (h : unpackF b w = some l) (k : Columns st) (hk : w ≤ k.val) :
    columns st l k = 0 := List.getD_eq_default _ _ ((unpackF_some h).2.1.trans_le hk)

theorem noted_eq (q) (m : Member F (types st)) (x s) :
    noted q m x s = { m with seen := (noted q m x s).seen, twice := (noted q m x s).twice } := by
  unfold noted; split <;> rfl

/-- OnePlan, on any state that keeps the invariant. -/
theorem one_plan_of : ∀ H st γ π c m t b m' y, Inv H st γ π c m t → next H st γ π m c t b = some (m', y) →
  m'.last ≠ none → m'.batch = m.batch ∧ m'.out = m.out ∧ (m.went → m'.went ∧ m'.squares = m.squares ∧
    let w := keysWidth (m.squares.getD 0)
    (∀ x ∈ y, ∀ j, ∀ z ∈ x.2.2.2 j, ∀ k, w ≤ k.val → z k = 0) ∧
    ∀ j, ∀ x ∈ (inboxOf H st γ π m c t b).1 .spreadKeys j, ∀ z ∈ x.2.2.2, ∀ k, w ≤ k.val → z k = 0) := by
  intro H st γ π c m t b m' y h e hn
  have inb : ∀ j, ∀ x ∈ (inboxOf H st γ π m c t b).1 .spreadKeys j, ∀ z ∈ x.2.2.2, ∀ k,
      keysWidth (m.squares.getD 0) ≤ k.val → z k = 0 := fun j x hx z hz k hk => by
    obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨p, -, hl⟩ := Option.bind_eq_some_iff.1 hl
    exact columns_zero hl k hk
  have w := h.went
  unfold next at e
  rcases hl : m.last with _ | s
  · simp only [_root_.Seed.Phase.round, hl, _root_.Seed.Phase.join] at e
    split at e
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨rfl, rfl, fun k => by rw [k, last, hl] at w; cases w⟩
    · cases e
  rw [round_eq hl] at e
  rw [last_some hl] at w
  by_cases r : s = .reveal
  · subst r
    rw [stepOf, if_neg (by simp [Step.early])] at e
    simp only [noted, Step.noted, Bool.false_eq_true, if_false, blame] at e
    split at e <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    · have a := (catchUp_grows (t := t) (π := π) h.toCore hl (b := b) (K := contexts H st γ π m c t b)).2.1
      exact ⟨(congrArg (·.batch) a :), (congrArg (·.out) a :), fun k => by rw [k] at w; cases w⟩
    · exact absurd rfl hn
  have k := (h.toCore.noted (planOf H st γ m) (inboxOf H st γ π m c t b) s).step (π := π) (t := t) (m₀ := m)
    (by rw [noted_eq]; exact hl) r (by rw [noted_eq]) _ rfl rfl e
  refine ⟨k.core.batch.trans h.batch.symm, k.core.out.trans h.out.symm, fun g => ?_⟩
  rw [g] at w
  suffices m'.went ∧ m'.squares = m.squares ∧ ∀ x ∈ y, ∀ j, ∀ z ∈ x.2.2.2 j, ∀ k,
      keysWidth (m.squares.getD 0) ≤ k.val → z k = 0 from ⟨this.1, this.2.1, this.2.2, inb⟩
  cases s <;> try cases w
  all_goals
    rw [stepOf, if_neg (by simp [Step.early])] at e
    try simp only [noted, Step.noted, Bool.false_eq_true, if_false] at e
  · simp only [spreadKeys, Option.bind_eq_some_iff] at e
    obtain ⟨W, -, a, ea, z, ez, e⟩ := e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    refine ⟨g, rfl, fun x hx j u hu => ?_⟩
    obtain rfl := Option.some.inj hx
    rw [ez]
    dsimp only at hu
    cases et : (env H st π).tails <;> rw [et] at hu
    · cases hu
    · exact keys_zero _ _ _ _ _ _ j u hu
  · simp only [gatherKeys] at e
    split at e
    · cases e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨g, rfl, fun x hx j u hu => by obtain rfl := Option.some.inj hx; cases hu⟩
  · simp only [«show», Option.bind_eq_some_iff] at e
    obtain ⟨W, -, a, ea, z, ez, e⟩ := e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨g, rfl, fun x hx j u hu => by obtain rfl := Option.some.inj hx; cases hu⟩
  · cases e

/-! ## Collisions -/

theorem spread_fst {j} {x : Log.Message} (h : x.parts.length = st.n.val) : (bodyOf H st π m .spread j x).1 =
    .spread fun j => if j = 0 ∧ x.body ≠ [] then .inr x.id else .inl (digestsOf H st x.parts j) := by
  unfold bodyOf
  dsimp only
  rw [if_neg (not_not.2 h)]
  split <;> rfl

theorem body_congr {s j} {x y : Log.Message} (h1 : x.id = y.id) (h2 : x.parts = y.parts) (h3 : x.body = y.body) :
    (bodyOf H st π m s j x).1 = (bodyOf H st π m s j y).1 := by
  obtain ⟨a, b, d, _, _, _⟩ := x
  obtain ⟨a', b', d', _, _, _⟩ := y
  obtain rfl : a = a' := h1
  obtain rfl : b = b' := h2
  obtain rfl : d = d' := h3
  by_cases g : s = .spread ∧ b.length = st.n.val
  · rw [g.1, spread_fst g.2, spread_fst g.2]
  unfold bodyOf
  dsimp only
  cases s <;> dsimp only
  case join => split <;> rfl
  case deal => cases (if b.length = st.n.val then unpackF d ((3 * st.f.val + 1) * 36) else none) <;> rfl
  case spread => rw [if_pos fun k => g ⟨rfl, k⟩, if_pos fun k => g ⟨rfl, k⟩]
  case decide => split_ifs <;> rfl
  case reveal => split <;> rfl
  case digits => cases unpackF d (keys st * 44) <;> rfl

/-- A context that has the digest of the one under which a step was noted is that context. -/
theorem context_eq (h : Core H st γ c m t.posted) {b s k} (hu : Under H γ m s k)
    (e : contextOf st (contexts H st γ π m c t b s) = contextOf st k) : contexts H st γ π m c t b s = k := by
  unfold contexts at e ⊢
  dsimp only at e ⊢
  by_cases hl : m.last = some .reveal
  · obtain ⟨-, a, j, -⟩ := catchUp_grows (t := t) (π := π) h hl (b := b) (K := context (planOf H st γ m) m)
    rw [if_neg (not_not.2 hl)] at e ⊢
    generalize catchUp (planOf H st γ m) m (inboxAt H st π m c t b (context (planOf H st γ m) m)) = n at a j e ⊢
    have r : m.joins.isSome → runOf (planOf H st γ m) n = runOf (planOf H st γ m) m := fun k => by
      rw [a, j k]; rfl
    cases s <;> simp only [Under, reduceCtorEq, or_self, or_true, true_or, if_true, if_false] at hu e ⊢
    · subst hu; exact congrArg Ctx.name e
    · rw [hu.2, ← r hu.1]; rfl
    · rw [hu.2, ← r hu.1]; rfl
    · obtain ⟨-, d, rfl⟩ := hu; exact congrArg Ctx.counted e
    · obtain ⟨-, d, rfl⟩ := hu; exact congrArg Ctx.counted e
    · subst hu; exact congrArg Ctx.name e
  · rw [if_pos hl] at e ⊢
    cases s <;> simp only [Under] at hu
    · exact hu.symm
    · exact hu.2.symm
    · exact hu.2.symm
    · obtain ⟨-, d, rfl⟩ := hu; exact congrArg Ctx.counted e
    · obtain ⟨-, d, rfl⟩ := hu; exact congrArg Ctx.counted e
    · exact hu.symm

theorem formed_head (n a : ℕ) (ds : List Dig) (rest : List ℕ) (h : ds.length = 0 ∨ ds.length = n) :
    let y := [a, ds.length] ++ ds.flatMap Log.bytesOf ++ rest
    Formed n y ∧ y.getD 1 0 = ds.length ∧ Log.digestsIn y ds.length = ds ∧ y.drop (2 + 48 * ds.length) = rest := by
  have l : ([a, ds.length] ++ ds.flatMap Log.bytesOf).length = 2 + 48 * ds.length := by
    rw [List.length_append, Params.flat_len (c := 48) fun _ _ => bytesOf_length _]; rfl
  exact ⟨⟨by simp, h, by rw [List.length_append, l]; exact Nat.le_add_right ..⟩, rfl, Log.Proof.digestsIn_flat .., List.drop_left' l⟩

/-- A noted post with the digest of a formed head meets that head, or has its context, parts and body. -/
theorem meets_or (h : Inv H st γ π c m t) {s j x} (hx : x ∈ t.first s j) (d : Dig) (ds : List Dig) (rest : List ℕ)
    (hd : ds = [] ∨ ds.length = st.n.val ∧ number s ∈ [18, 20, 25])
    (e : x.id = H.S.post d j.val ([number s, ds.length] ++ ds.flatMap Log.bytesOf ++ rest)) :
    Meets H st m t.read s j d ([number s, ds.length] ++ ds.flatMap Log.bytesOf ++ rest) ∨
      ∃ k, Under H γ m s k ∧ contextOf st k = d ∧ m.seen s j = some (k, (bodyOf H st π m s j x).1) ∧
        x.parts = ds ∧ x.body = rest := by
  obtain ⟨-, k, a1, ⟨y, a2, -, -, a3, a4, a5⟩, a6⟩ := h.first s j x hx
  by_cases g : (d, [number s, ds.length] ++ ds.flatMap Log.bytesOf ++ rest) = (contextOf st k, y)
  · obtain ⟨g1, rfl⟩ := Prod.mk.inj g
    obtain ⟨f1, f2, f3, f4⟩ := formed_head st.n.val (number s) ds rest (hd.imp (congrArg _) (·.1))
    rw [if_pos f1, f2, f3] at a4
    rw [if_pos ⟨f1, hd.symm.imp (·.2) fun z => f2.trans (congrArg _ z)⟩, f2, f4] at a5
    exact .inr ⟨k, a6, g1.symm, a1, a4, a5⟩
  · exact .inl ⟨k, _, y, a1, a2, g, e.symm.trans a3⟩

section Mimics
variable (hs : SetupOk st) (i : Inv H st γ π c m t) (hA : Many st (activeOf st m)) {a w : ℕ} {j : F}
include hs i hA

theorem meets_join {ek : List ℕ} (hk : ek.length = 1568 ∧ H.S.kemValid ek)
    (h : Differs st m t .join j (Log.idOf H.S.toCalls (nameOf (plan H st γ a w) m) j.val 17 ek [])
      (.name (nameOf (plan H st γ a w) m), .join ek)) :
    Meets H st m t.read .join j (nameOf (plan H st γ a w) m) ([17, 0] ++ ek) := by
  obtain ⟨y, hy, e, hn⟩ := h
  have lt := ((mem_committee' hs.2.1).1 (hA.1 (i.first _ _ _ hy).1)).2.trans hs.2.1
  refine (meets_or i hy _ [] _ (.inl rfl) (by
    rw [e, Log.idOf, Nat.mod_eq_of_lt (by omega)]; rfl)).resolve_right fun ⟨k, a1, _, a2, _, a3⟩ => hn ?_
  rw [a2, show k = _ from a1]
  unfold bodyOf
  dsimp only
  rw [a3, if_pos hk]
  rfl

theorem meets_deal {s : Key} {d} (hd : d = dealing (plan H st γ a w) (tables H st) (frameOf (plan H st γ a w) m) j s)
    (h : Differs st m t .deal j ((plan H st γ a w).id (runOf (plan H st γ a w) m) j d)
      (.run (runOf (plan H st γ a w) m), .deal d)) :
    Meets H st m t.read .deal j (runOf (plan H st γ a w) m).1 ([18, st.n.val] ++
      (parties st).flatMap (fun r => Log.bytesOf (d.1 r)) ++ packF (responses (runOf (plan H st γ a w) m).2 j d).flatten) := by
  obtain ⟨y, hy, e, hn⟩ := h
  have pl := parties_length (st := st)
  have := meets_or i hy (runOf (plan H st γ a w) m).1 ((parties st).map d.1)
    (packF (responses (runOf (plan H st γ a w) m).2 j d).flatten)
    (.inr ⟨by rw [List.length_map, pl], by decide⟩) (by rw [e, List.length_map, pl, List.flatMap_map]; rfl)
  rw [List.length_map, pl, List.flatMap_map] at this
  refine this.resolve_right fun ⟨k, a1, _, a2, a3, a4⟩ => hn ?_
  obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 a1.1
  have ea : (frameOf (plan H st γ a w) m).active = activeOf st m := active_eq ..
  have er : (runOf (plan H st γ a w) m).2 = activeOf st m := by
    rw [runOf, Frame.run, frameOf, hJ]; exact run_members hA (i.joins J hJ) ..
  rw [er] at a4
  rw [a2, a1.2, read_deal hs d (by rw [hd]; exact dealing_fst s (by rw [ea]; exact hA) j)
    (by rw [hd, ← ea]; exact dealing_snd s j) y a3 a4]
  rfl

omit hA in
theorem meets_spread {d : Dig} {g : F → Dig} (g0 : ∀ r ∉ parties st, g r = H.S.part [])
    (h : Differs st m t .spread j (spreadId H st d j fun r => .inl (g r)) (.counted d, .spread fun r => .inl (g r))) :
    Meets H st m t.read .spread j d ([20, st.n.val] ++ (parties st).flatMap fun r => Log.bytesOf (g r)) := by
  obtain ⟨y, hy, e, hn⟩ := h
  have pl := parties_length (st := st)
  have := meets_or i hy d ((parties st).map g) [] (.inr ⟨by rw [List.length_map, pl], by decide⟩)
    (by rw [e, List.length_map, pl, List.flatMap_map, List.append_nil]; rfl)
  rw [List.length_map, pl, List.flatMap_map, List.append_nil] at this
  refine this.resolve_right fun ⟨k, ⟨_, d', a1⟩, a0, a2, a3, a4⟩ => hn ?_
  subst a1
  rw [a2, show d' = _ from a0, spread_fst (by rw [a3, List.length_map, pl]), a3, a4, digestsOf_map hs g0]
  simp
end Mimics

theorem slices_off {A : Finset F} (hA : A ⊆ committee st) (y : Slot (types st) → F) (w : ℕ) :
    ∀ r ∉ parties st, H.S.part (sliceBytes w (slices A y r)) = H.S.part [] := fun r k => by
  rw [slices, if_neg fun z => k (List.mem_toFinset.1 (hA z))]; rfl

open _root_.Seed.Phase (catchUp recorded view seedsIn keyPair trueDeal trueSlices) in
/-- Collides, on any state that keeps the invariant. -/
theorem collides_of : ∀ H st γ π c m t (b : Slice U8), Ready H st → Admits st γ π c → Inv H st γ π c m t →
  let b := Rust.nats b.val
  let q := planOf H st γ m
  let x := inboxOf H st γ π m c t b
  let n := catchUp q m x
  let sd := seedsIn q m (view q m x).1
  let under (s : Step) (d : F → Dig) := [number s, st.n.val] ++ (parties st).flatMap fun r => Log.bytesOf (d r)
  (Repeats H st γ π m c t b →
    ∃ s j h, Came [b] j h ∧ Meets H st m t.read s j (contextOf st (contexts H st γ π m c t b s)) h) ∧
  (m.last = some .reveal → Mimics H st γ π m c t b → ∃ j,
    (∃ s ∈ sd j, Meets H st n (b :: t.read) .join j (nameOf q n) ([17, 0] ++ (keyPair q (tables H st) (nameOf q n) j s).1)) ∨
    (∃ d ∈ trueDeal q (tables H st) n sd j, Meets H st n (b :: t.read) .deal j (runOf q n).1
      (under .deal d.1 ++ packF (responses (runOf q n).2 j d).flatten)) ∨
    Meets H st n (b :: t.read) .spread j (recorded q n)
      (under .spread fun r => H.S.part (sliceBytes (width st) (trueSlices q (tables H st) n sd j r)))) := by
  intro H st γ π c m t b hr ha h
  have hs := hr.2.1
  have hb := nats_lt b.val
  dsimp only
  refine ⟨fun ⟨s, j, _, y, hy, y', hy', e, hn⟩ => ?_, fun hl hm => ?_⟩
  · obtain ⟨-, k, a1, ⟨u', a2, -, -, a3, a4, a5⟩, a6⟩ := h.first s j y' hy'
    obtain ⟨-, u, b2, -, -, b3, b4, b5⟩ := postOf_noted hb hy
    refine ⟨s, j, u, b2, k, _, u', a1, a2, fun g => hn ?_, b3.symm.trans (e.symm.trans a3)⟩
    obtain ⟨g1, rfl⟩ := Prod.mk.inj g
    rw [a1, context_eq h.toCore a6 g1, body_congr e (a4.trans b4.symm) (a5.trans b5.symm)]
  have i := h.catchUp hl hb
  have w : m.went = false := by rw [h.went, last_some hl]; rfl
  have eq : planOf H st γ m = plan H st γ #(activeOf st m) (width st) := by rw [planOf, w]; rfl
  unfold Mimics at hm
  dsimp only at hm i
  generalize catchUp (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val)) = n at hm i ⊢
  generalize seedsIn (planOf H st γ m) m (view (planOf H st γ m) m (inboxOf H st γ π m c t (nats b.val))).1 = sd at hm ⊢
  rw [eq] at hm ⊢
  have hA := many_of hs ha i.out
  obtain ⟨j, hj⟩ := hm
  refine ⟨j, hj.imp (fun ⟨s, hs', k⟩ => ⟨s, hs', meets_join hs i hA (hr.2.2.2.1.1 _) k⟩)
    (.imp (fun ⟨d, hd, k⟩ => ⟨d, hd, ?_⟩) fun k => meets_spread hs i (slices_off ?_ _ _) k)⟩
  · rw [active_eq]; exact hA.1
  · obtain ⟨s, -, e⟩ := Option.map_eq_some_iff.1 hd
    exact meets_deal hs i hA e.symm k

theorem collides : Collides := fun H st γ π c m t b hr ha h => collides_of H st γ π c m t b hr ha (Reached.inv h)

theorem one_plan : OnePlan := fun H st γ π c m t b m' y h => one_plan_of H st γ π c m t b m' y (Reached.inv h)

end Refine.Seed.Batch.Proof
