import Graupel.Adaptive.Keygen.Proof.Back.Lowers.Unread
import Graupel.Adaptive.Whole.Proof.Sealed
/-! # The way back: the layer imitate does not read the share of a party that has not fallen -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Graupel.Falls
namespace Unread
open Graupel.Falls.Wide Graupel.Proof
open Graupel.Adaptive.After (Picked picking route)
variable {E : Evaluator} {P : Setting E} {K : Picked} {f : Party → RQ} {s t : Store E} {m m' : Memory E} {ρ : Type}
attribute [local irreducible] each

/-- Unused handles are new, a commitment to w that waits is the one in the memory, and fixed attempts have their streams. -/
structure Marks (P : Setting E) (m : Memory E) (s : Store E) : Prop where
  new : ∀ h, ¬ m.Owns h → s.seals.stage h = .new
  w : ∀ {j B a u}, m.at' j B a = some u → (∀ st c, s.seals.stage u.2.1 = .sealed st c → st = .w (B.rid P) a j ∧ c = u.2.2) ∧
    (j ∈ (m.settled B a).getD ∅ → (s.stream u.2.1).isSome)
def Agree (f : Party → RQ) (m : Memory E) (s : Store E) : Prop := ∀ j ∈ m.book.marked, f j = s.share j
def Post (P : Setting E) (m : Memory E) (r r' : ρ × Memory E × Store E) : Prop :=
  (∃ f, r' = (r.1, r.2.1, put f r.2.2) ∧ Agree f r.2.1 r.2.2) ∧ (Wide.Step P m r.2.1 → Marks P r.2.1 r.2.2)
/-- No commitment to w is new. -/
def Fixes (m m' : Memory E) : Prop := ∀ j B a, (m'.tries j B a).fixed = (m.tries j B a).fixed
theorem fixes_put {j B a y} (e : y.fixed = (m.tries j B a).fixed) : Fixes m (m.put j B a y) := fun k B' a' => by
  rw [Memory.put_tries]; split_ifs with q; exacts [by obtain ⟨rfl, rfl, rfl⟩ := q; exact e, rfl]
theorem fixes_many {j B I g} (e : ∀ y, (g y).fixed = y.fixed) : Fixes m (m.many j B I g) := fun k B' a' => by
  rw [Memory.many_tries]; split_ifs; exacts [e _, rfl]
theorem at_back (G : Wide.Good P m) (w : Wide.Grows m m') {j B a u} (e : (m'.tries j B a).fixed = (m.tries j B a).fixed)
    (d : m'.at' j B a = some u) : m.at' j B a = some u := by
  obtain ⟨z, y, c, h, e1, e2, e3, e4, rfl⟩ := Memory.at'_eq.1 d
  rw [e] at e3
  obtain ⟨z', b⟩ := Option.isSome_iff_exists.1 (G.chain.fixed e3).1
  obtain rfl : z' = z := Option.some.inj ((w.bound _ _ _ b).symm.trans e1)
  obtain ⟨⟨y', q, -⟩, -⟩ := G.slots.bound b
  obtain ⟨y'', q', -, n, -⟩ := w.slot _ _ y' q
  cases e2.symm.trans q'
  exact Memory.at'_eq.2 ⟨_, y', c, h, b, q, e3, n ▸ e4, rfl⟩
section
variable (G : Wide.Good P m) (k : Marks P m s) (g : Agree f m s)
include G k
theorem Marks.calm (c : Calm s t) (st : Wide.Step P m m') (e : Fixes m m') (e' : m'.settled = m.settled) : Marks P m' t :=
  have w := G.grows st
  ⟨fun h n => c.new h (k.new h fun o => n (w.owns o)), fun d => have := k.w (at_back G w (e ..) d)
    ⟨fun a b q => this.1 a b (c.sealed _ _ _ q), fun l => c.stream _ (this.2 (e' ▸ l))⟩⟩
include g
theorem quiet {a : ρ} (c : Calm s t) (e : Fixes m m') (e' : m'.settled = m.settled) (e'' : m'.book.marked = m.book.marked) :
    Post P m (a, m', t) (a, m', put f t) :=
  ⟨⟨f, rfl, fun j l => (g j (e'' ▸ l)).trans (congrFun c.share j).symm⟩, fun st => k.calm G c st e e'⟩
theorem stays {a : ρ} (c : Calm s t := by exact .refl _) : Post P m (a, m, t) (a, m, put f t) := quiet G k g c (fun _ _ _ => rfl) rfl rfl
omit k
/-- A signer that was honest when w was fixed and that is out on an input has fallen. -/
theorem gone {x : Wide.Input E} {O : Finset Party} (o : O ⊆ m.book.marked) :
    ∀ j ∈ (m.settled x.batch x.attempt).getD ∅ \ (x.set \ O), f j = s.share j := fun j l => by
  obtain ⟨l, n⟩ := mem_sdiff.1 l
  cases e : m.settled x.batch x.attempt with
  | none => simp [e] at l
  | some H =>
    rw [e] at l
    exact g j (o (by_contra fun q => n (mem_sdiff.2 ⟨(G.pads.settled e).2.1 l, q⟩)))
theorem gone_touch (x : Wide.Input E) : ∀ j ∈ (m.settled x.batch x.attempt).getD ∅ \
    (m.book.touch (Wide.Input.name P) Wide.Input.set x).honest Wide.Input.set x, f j = s.share j :=
  gone G g (by rw [Book.touch_out]; split_ifs; exacts [inter_subset_left, (G.pads.out x).trans inter_subset_left])
end
theorem Agree.calm (g : Agree f m s) (c : Calm s t) : Agree f m t := fun j l => (g j l).trans (congrFun c.share j).symm

variable (G : Wide.Good P m) (k : Marks P m s) (g : Agree f m s)
include G k g
theorem oracle (z) : Twin (Post P m) ((picking K P).oracle P m s z) ((picking K P).oracle P m (put f s) z) := by
  rcases z with z | ⟨κ, x⟩
  · cases z
    case coin => exact (coin ..).map fun _ _ ⟨e, c⟩ => e ▸ stays G k g c
    all_goals exact Twin.both _ fun _ => stays G k g
  · refine Twin.ite (fun _ => ?_) fun _ => Twin.both _ fun _ => stays G k g
    rcases x with _ | _ | ⟨_, _, u, _⟩
    · refine Twin.map (S := Alike f s) (Twin.both _ fun _ => ⟨rfl, .refl s⟩) fun _ _ ⟨e, c⟩ => ?_
      exact e ▸ quiet G k g c (fun _ _ _ => rfl) rfl rfl
    · exact (value _).map fun _ _ ⟨e, c⟩ => e ▸ stays G k g c
    · cases u <;> exact Twin.both _ fun _ => stays G k g
theorem lot {j z tid} {h : Handle} (q : handle none m.next = some h) (M : Digest → Memory E) (e : ∀ c, Fixes m (M c))
    (e' : ∀ c, (M c).settled = m.settled) (e'' : ∀ c, (M c).book.marked = m.book.marked) (own : ∀ c, (M c).Owns h) :
    Twin (Post P m) ((fun r => (some r.1, M r.1, r.2)) <$> (picking K P).lot h j z tid s)
      ((fun r => (some r.1, M r.1, r.2)) <$> (picking K P).lot h j z tid (put f s)) := by
  refine Twin.map (S := fun r r' => r' = (r.1, put f r.2) ∧ r.2.share = s.share ∧ r.2.stream = s.stream ∧
    ∀ h', h' ≠ h → r.2.seals.stage h' = s.seals.stage h') ((Twin.leaves (lot_stage s.seals h _ _)).map
      fun _ _ ⟨e, c⟩ => e ▸ ⟨rfl, rfl, rfl, c.1⟩) ?_
  rintro ⟨c, t⟩ _ ⟨rfl, a, b, d⟩
  refine ⟨⟨f, rfl, fun i l => (g i (e'' c ▸ l)).trans (congrFun a i).symm⟩, fun st => ?_⟩
  have w := G.grows st
  refine ⟨fun h' n => (d h' fun u => n (u ▸ own c)).trans (k.new h' fun o => n (w.owns o)), fun u => ?_⟩
  have u := at_back G w (e c ..) u
  exact ⟨fun _ _ v => (k.w u).1 _ _ ((d _ (at'_kind u q)).symm.trans v), fun l => b ▸ (k.w u).2 (e' c ▸ l)⟩
theorem fix {j B a z y b} {h : Handle} (e1 : m.bound j B = some z) (e2 : m.slot j z = some y) (e3 : B.blocks[a.val / 7]? = some b)
    (e4 : handle (some (Attempt.position a)) (y.no + a / 7) = some h) (fr : m.Free j) (n : (m.tries j B a).fixed = none) :
    Twin (Post P m) ((fun r => (some r.1, m.put j B a { m.tries j B a with fixed := some (b, r.1.1) }, r.2)) <$>
        (picking K P).fix h ⟨j, z, B, a, b⟩ s)
      ((fun r => (some r.1, m.put j B a { m.tries j B a with fixed := some (b, r.1.1) }, r.2)) <$>
        (picking K P).fix h ⟨j, z, B, a, b⟩ (put f s)) := by
  have new := G.fix_new e1 e2 e3 e4 fr n
  refine Twin.map (S := fun r r' => r' = (r.1, put f r.2) ∧ r.2.share = s.share ∧ r.2.stream = s.stream ∧
    (∀ h', h' ≠ h → r.2.seals.stage h' = s.seals.stage h') ∧ ∀ st c, r.2.seals.stage h = .sealed st c → st = .w (B.rid P) a j ∧ c = r.1.1)
    ((Twin.leaves (lot_stage s.seals h _ _)).map fun r _ ⟨e, c⟩ => e ▸ ⟨rfl, rfl, rfl, c.1, fun st c' v => ?_⟩) ?_
  · obtain ⟨v₁, v₂⟩ := c.2 (k.new h new) st c' v
    obtain ⟨y, e', v₃⟩ := Option.map_eq_some_iff.1 v₂
    exact ⟨v₁, by simp only [e', Option.getD_some, v₃]⟩
  rintro ⟨c, t⟩ _ ⟨rfl, a₁, a₂, d, d'⟩
  refine ⟨⟨f, rfl, fun i l => (g i l).trans (congrFun a₁ i).symm⟩, fun st => ?_⟩
  have w := G.grows st
  have at' := Memory.at'_eq.2 ⟨z, y, (b, c.1), h, w.bound _ _ _ e1, e2, by simp [Memory.put_tries], e4, rfl⟩
  refine ⟨fun h' o => (d h' fun u => o (.inr ⟨_, _, _, _, at', u.symm⟩)).trans (k.new h' fun u => o (w.owns u)), fun {j' B' a' u} v => ?_⟩
  by_cases q : j' = j ∧ B' = B ∧ a' = a
  · obtain ⟨rfl, rfl, rfl⟩ := q
    cases at'.symm.trans v
    refine ⟨d', fun l => ?_⟩
    have l : j' ∈ (m.settled B' a').getD ∅ := l
    cases e : m.settled B' a' with
    | none => simp [e] at l
    | some H =>
      obtain ⟨-, -, -, -, W, -, -, all⟩ := G.pads.settled e
      obtain ⟨v, u, -⟩ := Option.map_eq_some_iff.1 (all _ (by simpa [e] using l))
      obtain ⟨-, -, -, ⟨_, u, -⟩, -⟩ := G.chain.asked u
      simp [(at'_data u).2.2.2.2] at n
  · have v := at_back G w (congrArg (·.fixed) ((Memory.put_tries ..).trans (if_neg q))) v
    exact ⟨fun _ _ x => (k.w v).1 _ _ ((d _ fun x : _ = h => new (x ▸ .inr ⟨_, _, _, _, v, rfl⟩)).symm.trans x), fun l => a₂ ▸ (k.w v).2 l⟩
omit G k g in
/-- A known opener, or the opening. -/
theorem fetch {h : Handle} {y : At E} (ok : f y.j = s.share y.j ∨ (s.stream h).isSome ∨ ∀ st c, s.seals.stage h ≠ .sealed st c) :
    Twin (Alike f s) ((m.opener h).elim ((picking K P).unseal h y s) fun o => pure (o, s))
      ((m.opener h).elim ((picking K P).unseal h y (put f s)) fun o => pure (o, put f s)) := by
  cases m.opener h
  exacts [unseals h y ok, .pure ⟨rfl, .refl s⟩]
theorem serve (x) : Twin (Post P m) ((picking K P).serve P x (m, s)) ((picking K P).serve P x (m, put f s)) := by
  have same {ρ : Type} (a : ρ) : Twin (Post P m) (pure (a, m, s) : Wide.Below _) (pure (a, m, put f s)) := .pure (stays G k g)
  cases x with
  | ora z => exact oracle G k g z
  | coin j z t =>
    simp only [Wide.Code.serve]; split
    · rename_i h q
      refine Twin.ite (fun c => lot G k g q (fun c => { m.setSlot j z ⟨t, m.next, c, none, none⟩ with
        next := m.next + t.extra + 1, tasks := t :: m.tasks, bad := m.bad || decide (∃ t' ∈ m.tasks, t' ≠ t ∧ P.tid t' = P.tid t) })
        (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun d => ?_) fun _ => same _
      exact .inl ⟨j, z, _, (Memory.setSlot_slot m ..).trans (if_pos ⟨rfl, rfl⟩), q⟩
    · exact same _
  | reveal j z L =>
    simp only [Wide.Code.serve]; split
    · split
      · refine Twin.ite (fun _ => (tests ..).bind fun a _ ⟨⟨⟨e, c⟩, _⟩, _⟩ => e ▸ (bare ..).bind fun b _ ⟨e', c'⟩ => e' ▸ ?_) fun _ => same _
        exact .pure (quiet G k g (c.trans c') (fun _ _ _ => rfl) rfl rfl)
      · exact same _
    · exact same _
  | toss j z o =>
    simp only [Wide.Code.serve]; split
    · refine Twin.ite (fun _ => (tests ..).bind fun a _ ⟨⟨⟨e, c⟩, _⟩, _⟩ => e ▸ Twin.ite (fun _ => ?_) fun _ => .pure (stays G k g c)) fun _ => same _
      exact (coin ..).bind fun b _ ⟨e', c'⟩ => e' ▸ Twin.same _ fun _ => .pure (quiet G k g (c.trans c') (fun _ _ _ => rfl) rfl rfl)
    · exact same _
  | bind j z =>
    refine .pure (quiet G k g (.refl s) ?_ ?_ ?_) <;> cases (m.slot j z).bind (·.B) <;> simp only [Option.elim] <;>
      (try split_ifs) <;> first | rfl | exact fun _ _ _ => rfl
  | fix j B a =>
    simp only [Wide.Code.serve]; split
    · rename_i u e
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨z, e1, y, e2, b, e3, h, e4, rfl⟩ := e
      exact Twin.ite (fun c => fix G k g e1 e2 e3 e4 c.1 c.2) fun _ => same _
    · exact same _
  | ask j B x I msg =>
    simp only [Wide.Code.serve]
    exact Twin.ite (fun _ => Twin.both _ fun μ => quiet G k g (.refl s)
      (fixes_many (g := fun y => { y with asked := some (⟨B, x, I, μ⟩, msg) }) fun _ => rfl) rfl rfl) fun _ => same _
  | settle W a =>
    simp only [Wide.Code.serve]
    refine Twin.ite (fun q => (settle m W a).map ?_) fun _ => same _
    rintro t _ ⟨⟨rfl, c⟩, new⟩
    refine ⟨⟨f, rfl, fun i l => g.calm c i (by simpa using l)⟩, fun st => ⟨fun h n => c.new h (k.new h n), fun {j B a' u} d => ?_⟩⟩
    have d : m.at' j B a' = some u := d
    refine ⟨fun _ _ v => (k.w d).1 _ _ (c.sealed _ _ _ v), fun l => ?_⟩
    by_cases e : B = W.toFixed ∧ a' = a
    · obtain ⟨rfl, rfl⟩ := e; exact new j (by simpa using l) u d
    · refine c.stream _ ((k.w d).2 ?_)
      by_cases e' : B = W.toFixed
      · subst e'; simpa [update_of_ne fun v => e ⟨rfl, v⟩] using l
      · simpa [update_of_ne e'] using l
  | bare j z =>
    simp only [Wide.Code.serve]; split
    · exact Twin.ite (fun _ => (bare ..).map fun _ _ ⟨e, c⟩ => e ▸ quiet G k g c (fun _ _ _ => rfl) rfl rfl) fun _ => same _
    · exact same _
  | «unseal» j B a =>
    simp only [Wide.Code.serve]; split
    · rename_i u h _ e
      refine Twin.ite (fun q => (fetch (q.2.elim (fun l => .inr (.inl ((k.w e).2 l)))
        fun l => .inl (g _ ((at'_data e).1 ▸ G.pads.falling j l)))).bind fun r _ ⟨e', c⟩ => e' ▸ ?_) fun _ => same _
      refine Twin.bind (S := Alike' f r.2) ?_ fun t _ ⟨e', c'⟩ => e' ▸ .pure (quiet G k g (c.trans c') (fun _ _ _ => rfl) rfl ?_)
      · cases (m.tries j B a).asked
        exacts [.pure ⟨rfl, .refl _⟩, .pure ⟨rfl, .of rfl rfl rfl⟩]
      · obtain ⟨v, -, q⟩ := m.reads_eq (P := P) j B a
        dsimp only; split_ifs
        exacts [rfl, congrArg (·.marked) q]
    · exact same _
  | emit j W =>
    simp only [Wide.Code.serve]; split
    · exact Twin.ite (fun _ => (emit ..).map fun _ _ ⟨e, c⟩ => e ▸ quiet G k g c
        (fixes_many (g := fun y => { y with sent := true }) fun _ => rfl) rfl rfl) fun _ => same _
    · exact same _
  | steer j B a o =>
    simp only [Wide.Code.serve]; split
    · rename_i u h own W _ e e₀
      refine Twin.ite (fun _ => (tests ..).bind fun r _ ⟨⟨⟨e', c⟩, stage⟩, w⟩ => e' ▸
        Twin.ite (fun all => ?_) fun _ => .pure (stays G k g c)) fun _ => same _
      refine (fetch (.inr (.inr fun st d v => ?_))).bind fun r' _ ⟨e', c'⟩ => e' ▸ Twin.ite
        (fun _ => Twin.both _ fun _ => quiet G k g (c.trans c') (fixes_put (m := { m with opener := _ }) rfl) rfl rfl)
        fun _ => .pure (quiet G k g (c.trans c') (fun _ _ _ => rfl) rfl rfl)
      obtain ⟨rfl, rfl⟩ := (k.w e).1 st d (c.sealed _ _ _ v)
      obtain ⟨-, -, -, ⟨u', q, q'⟩, -⟩ := G.chain.asked e₀
      cases e.symm.trans q
      exact w j (all j (G.slots.signer (at'_data e).2.2.2.1).1) ⟨h, by rw [show (W.x a).2 j = _ from q']; exact c.sealed _ _ _ v⟩
    · exact same _
  | tell j B a =>
    simp only [Wide.Code.serve]; split
    · refine Twin.ite (fun _ => Twin.map (S := Alike f s) ((send _ (gone_touch G g _)).map fun _ _ ⟨e, c⟩ => e ▸ ⟨rfl, c⟩)
        fun _ _ ⟨e, c⟩ => e ▸ quiet G k g c (fixes_put (y := { m.tries j B a with told := true }) rfl) rfl (Book.send_marked ..)) fun _ => same _
    · exact same _
  | close j B a v' =>
    simp only [Wide.Code.serve]; split
    · rename_i y l' _ _
      let m₁ := m.put y.j y.B y.a { m.tries y.j y.B y.a with closed := some (v', l') }
      have one : Twin (Alike f s) ((picking K P).close m y v' l' s) ((picking K P).close m y v' l' (put f s)) := by
        refine (send (m := m₁) _ (gone_touch (m := m) G g _)).bind ?_
        rintro z _ ⟨rfl, c⟩
        refine (send (m := m₁) _ (gone_touch (m := m) G (g.calm c) _)).bind ?_
        rintro _ _ ⟨rfl, c'⟩
        exact .pure ⟨rfl, c.trans c'⟩
      refine Twin.ite (fun _ => one.map fun _ _ ⟨e, c⟩ => e ▸ ?_) fun _ => same _
      have fx : Fixes m (m.put j B a { m.tries j B a with closed := some (v', l') }) := fixes_put rfl
      refine quiet G k g c ?_ ?_ ?_ <;> split_ifs <;> (try unfold Wide.Code.note) <;> (try split_ifs) <;>
        first | rfl | exact fx | exact (Book.send_marked ..).trans (Book.send_marked ..)
    · exact same _
  | mark i =>
    simp only [Wide.Code.serve]
    refine Twin.ite (fun _ => Twin.map (S := fun r r' => r' = (r.1, put (update f i r.1) r.2) ∧ r.2 = put (update s.share i r.1) s)
      (Twin.both _ fun _ => ⟨rfl, rfl⟩) ?_) fun _ => same _
    rintro ⟨r, t⟩ _ ⟨rfl, e⟩
    obtain rfl : t = put (update s.share i r) s := e
    refine ⟨⟨_, rfl, fun j l => ?_⟩, fun _ => ⟨k.new, k.w⟩⟩
    show update f i r j = update s.share i r j
    by_cases e : j = i
    · rw [e, update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, g j ((mem_insert.1 l).resolve_left e)]
  | sync j B a κ =>
    simp only [Wide.Code.serve]; split
    · rename_i i x e _
      have l := G.pads.falling i e
      refine Twin.ite (fun _ => (sync (g i l) ?_).map fun _ _ ⟨e, c⟩ => e ▸ ?_) fun _ => same _
      · rw [Book.honest, ← sdiff_insert]
        exact gone G g (insert_subset l ((G.pads.out x).trans inter_subset_left))
      · refine quiet G k g c ?_ ?_ ?_ <;> split <;> (try split_ifs) <;> (try unfold Wide.Code.note) <;> (try split_ifs) <;>
          first | rfl | exact fun _ _ _ => rfl
    · exact same _
  | finish =>
    simp only [Wide.Code.serve]; split
    · exact Twin.ite (fun _ => Twin.both _ fun _ => quiet G k g (.refl s) (fun _ _ _ => rfl) rfl rfl) fun _ => same _
    · exact same _
end Unread
open Unread in
theorem imitates : Imitates := fun E F T N => by
  refine ⟨fun s s' => ∃ K m t f, s = .inr (true, K, m, t) ∧ s' = .inr (true, K, m, Unread.put f t) ∧ Wide.Good K.1 m ∧ Marks K.1 m t ∧ Agree f m t,
    ?_, ?_, fun t g d C f f' few same => ⟨_, _, _, f', rfl, rfl, (After.good_fresh _ few d).2, ⟨fun _ _ => rfl, nofun⟩,
      fun j l => (same j l).symm⟩⟩
  · rintro y _ _ ⟨K, m, t, f, rfl, rfl, G, k, g⟩
    rcases y with (y | d) | c
    · refine Twin.map (Twin.via (Twin.map (U := fun (r r' : _ × _ × Wide.Memory E × Wide.Store E) => r.1 = r'.1 ∧ ∃ m t f,
        r.2 = (K, m, t) ∧ r'.2 = (K, m, Unread.put f t) ∧ Wide.Good K.1 m ∧ Marks K.1 m t ∧ Agree f m t)
        (Twin.via ((serve G k g y).left (Wide.serve_step _ _ y m t)) _) ?_) _) ?_
      · rintro ⟨a, m', t'⟩ _ ⟨⟨⟨f', rfl, g'⟩, k'⟩, st⟩
        exact ⟨rfl, m', t', f', rfl, rfl, G.step st, k' st, g'⟩
      · rintro ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, m', t', f', rfl, rfl, e⟩
        exact ⟨rfl, K, m', t', f', rfl, rfl, e⟩
    all_goals exact .pure ⟨rfl, K, m, t, f, rfl, rfl, G, k, g⟩
  · rintro _ _ ⟨K, m, t, f, rfl, rfl, -⟩
    exact ⟨⟨_, rfl⟩, _, rfl⟩
end Graupel.Adaptive.Keygen.Back
