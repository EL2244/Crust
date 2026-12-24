import Sylvanite.Proof.Math.Passwords.AccountDefs
import Sylvanite.Proof.Math.Passwords.Bridge
/-! On the right side, `mild` does not read the left strings. -/
namespace Sylvanite.Pw.Account.Ideal
open Final Harden Web
variable {K St SK α β : Type} (shape : Bytes → Option Shape)

/-- The same calls but for the left strings. -/
inductive Alike (Φ : α → β → Prop) : Comp More More.Ans α → Comp More More.Ans β → Prop
  | pure {a b} : Φ a b → Alike Φ (.pure a) (.pure b)
  | sample {γ : Type} (p : PMF γ) {k k'} : (∀ r, Alike Φ (k r) (k' r)) → Alike Φ (.sample p k) (.sample p k')
  | same (q) {k k'} : (∀ r, Alike Φ (k r) (k' r)) → Alike Φ (.query q k) (.query q k')
  | enrol (c) {a a' p p' s s' : Two} {k k'} : a.2 = a'.2 → p.2 = p'.2 → s.2 = s'.2 → (∀ r, Alike Φ (k r) (k' r)) →
      Alike Φ (.query (.call (.enrol c a p s)) k) (.query (.call (.enrol c a' p' s')) k')
  | known (c i) {p p' : Two} {k k'} : p.2 = p'.2 → (∀ r, Alike Φ (k r) (k' r)) →
      Alike Φ (.query (.call (.verify c (.inl i) p)) k) (.query (.call (.verify c (.inl i) p')) k')
  | unknown (c) {a a' p p' : Two} {k k'} : a.2 = a'.2 → p.2 = p'.2 → (∀ r, Alike Φ (k r) (k' r)) →
      Alike Φ (.query (.call (.verify c (.inr a) p)) k) (.query (.call (.verify c (.inr a') p')) k')
  | stray (c i) {a a' p p' : Two} {k k'} : a.2 = a'.2 → p.2 = p'.2 → (∀ r, Alike Φ (k r) (k' r)) →
      Alike Φ (.query (.stray c i a p) k) (.query (.stray c i a' p') k')
  | quiet (c i) {p p' : Two} {k k'} : p.2 = p'.2 → (∀ r, Alike Φ (k r) (k' r)) →
      Alike Φ (.query (.quiet c i p) k) (.query (.quiet c i p') k')

theorem Alike.bind {γ δ} {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {c c' f f'} (h : Alike Φ c c')
    (hf : ∀ a b, Φ a b → Alike Ψ (f a) (f' b)) : Alike Ψ (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ h
  | sample p _ ih => exact .sample p ih
  | same q _ ih => exact .same q ih
  | enrol c a b d _ ih => exact .enrol c a b d ih
  | known c i a _ ih => exact .known c i a ih
  | unknown c a b _ ih => exact .unknown c a b ih
  | stray c i a b _ ih => exact .stray c i a b ih
  | quiet c i a _ ih => exact .quiet c i a ih

theorem Alike.map {γ δ} {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {c c'} {f : α → γ} {f' : β → δ} (h : Alike Φ c c')
    (hf : ∀ a b, Φ a b → Ψ (f a) (f' b)) : Alike Ψ (f <$> c) (f' <$> c') := h.bind fun _ _ e => .pure (hf _ _ e)

def Level (l : List Two) : Prop := ∀ u ∈ l, ∀ v ∈ l, (u.1 = v.1) = (u.2 = v.2)
def right (v : Sides) : Two := (v.1.2, v.2.2)

/-- Equal but for the left strings; among the unknown names, left strings agree exactly where right strings do. -/
structure Right (s s' : Rear K St) : Prop where
  shop : s.back.shop = s'.back.shop
  decoy : s.back.decoy = s'.back.decoy
  drawn : s.drawn = s'.drawn
  hushed : s.hushed = s'.hushed
  jobs : s.back.jobs.map (Prod.map right id) = s'.back.jobs.map (Prod.map right id)
  stored : s.back.stored.map (Prod.map id right) = s'.back.stored.map (Prod.map id right)
  unknown : s.back.unknown.map (·.2) = s'.back.unknown.map (·.2)
  level : Level s.back.unknown ∧ Level s'.back.unknown
  got : s.got = s'.got
  opened : s.back.opened.map right = s'.back.opened.map right

theorem fixKey_ok (k : Two) : (fixKey k).2 = k.2 ∧ (fixKey k).1.length = (fixKey k).2.length := by
  unfold fixKey; split <;> simp [*]

theorem fixPw_ok (e pw : Two) : (fixPw (some e) pw).2 = pw.2 ∧ ((fixPw (some e) pw).1 = e.1) = ((fixPw (some e) pw).2 = e.2) := by
  simp only [fixPw, Option.elim]
  split
  · exact ⟨rfl, ‹_›⟩
  · split <;> simp [*]

theorem fixName_ok {l : List Two} (h : Level l) (a : Two) : (fixName l a).2 = a.2 ∧ Level (fixName l a :: l) := by
  have k (a : Two) (x : ∀ u ∈ l, (u.1 = a.1) = (u.2 = a.2)) : Level (a :: l) := by
    intro u hu v hv
    rcases List.mem_cons.1 hu with rfl | hu' <;> rcases List.mem_cons.1 hv with rfl | hv'
    exacts [by simp, by rw [eq_comm (a := u.1), eq_comm (a := u.2)]; exact x v hv', x u hu', h u hu' v hv']
  unfold fixName
  split
  · exact ⟨rfl, k a ‹_›⟩
  refine ⟨rfl, k _ fun u hu => ?_⟩
  dsimp only
  generalize e : List.find? _ l = o
  rcases o with _ | v
  · have n : u.2 ≠ a.2 := by simpa using List.find?_eq_none.1 e u hu
    have : u.1.length ≤ (l.map (·.1)).flatten.length :=
      (List.sublist_flatten_of_mem (List.mem_map_of_mem hu)).length_le
    simp only [Option.map_none, Option.getD_none, n, eq_iff_iff, iff_false]
    intro x; rw [x, List.length_append] at this; simp only [List.length_singleton] at this; omega
  · have : v.2 = a.2 := by simpa using List.find?_some e
    simpa [← this] using h u hu v (List.mem_of_find?_eq_some e)

abbrev Both (X : Type) (o o' : X × Rear K St) : Prop := o.1 = o'.1 ∧ Right o.2 o'.2

private theorem begins {s s' : Rear K St} (h : Right s s') (q : Cfg → Rogue) (c v v' en hh) (e : right v = right v')
    {u u'} (hu : u.map (·.2) = u'.map (·.2)) (l : Level u ∧ Level u') (f : List ℕ) :
    Bis (Both (Except Err Bytes))
      ((fun o => (o.1, { s with back := o.2, hushed := f })) <$> Back.begin (SK := SK) shape { s.back with unknown := u } q c v en hh)
      ((fun o => (o.1, { s' with back := o.2, hushed := f })) <$> Back.begin shape { s'.back with unknown := u' } q c v' en hh) := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, _, _⟩ := s
  obtain ⟨⟨_, _, _, _, _, _⟩, _, _, _⟩ := s'
  obtain ⟨rfl, rfl, d, -, j, t, -, -, y, z⟩ := h
  simp only [Back.begin, Functor.map_map]
  exact Bis.both _ fun _ => ⟨rfl, rfl, rfl, d, rfl, by simpa [e] using j, t, hu, l, y, z⟩

private theorem stored_get {s s' : Rear K St} (h : Right s s') (i : ℕ) :
    s.back.stored[i]? = none ∧ s'.back.stored[i]? = none ∨
      ∃ r v v', s.back.stored[i]? = some (r, v) ∧ s'.back.stored[i]? = some (r, v') ∧ right v = right v' := by
  have := congrArg (·[i]?) h.stored
  simp only [List.getElem?_map] at this
  rcases e : s.back.stored[i]? with _ | ⟨r, v⟩ <;> rcases e' : s'.back.stored[i]? with _ | ⟨r', v'⟩ <;>
    simp [e, e'] at this
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨r, v, v', rfl, by rw [this.1], this.2⟩]

private theorem drawn {X} {s s' : Rear K St} (h : Right s s') {f f' : Rear K St → Hon K St SK (X × Rear K St)}
    (hf : ∀ t t', Right t t' → t.back.stored = s.back.stored → t.back.unknown = s.back.unknown →
      t'.back.stored = s'.back.stored → t'.back.unknown = s'.back.unknown → Bis (Both X) (f t) (f' t')) :
    Bis (Both X) (s.draw >>= f) (s'.draw >>= f') := by
  unfold Rear.draw
  rw [← h.drawn]
  split
  · exact hf _ _ h rfl rfl rfl rfl
  · exact .query _ fun _ => hf _ _ { h with decoy := rfl, drawn := rfl } rfl rfl rfl rfl

section
variable {shape} {s s' : Rear K St} (h : Right s s')
include h

theorem go_enrol (c) {a a' p p' k k' : Two} (x : a.2 = a'.2) (y : p.2 = p'.2) (z : k.2 = k'.2) :
    Bis (Both (Except Err Bytes)) ((mild shape true).step (SK := SK) (.call (.enrol c a p k)) s) ((mild shape true).step (SK := SK) (.call (.enrol c a' p' k')) s') := by
  simp only [mild, more, More.fix, id_map']
  refine drawn h fun t t' g _ _ _ _ => ?_
  simp only [Rear.act, Back.step, (fixKey_ok _).2, ne_eq, not_true, if_false, Back.pick, if_true, (fixKey_ok _).1, x, y, z]
  exact g.hushed ▸ begins shape g _ c (a, p) (a', p') _ _ (by simp [right, x, y]) g.unknown g.level _

theorem go_known (c i) {p p' : Two} (y : p.2 = p'.2) :
    Bis (Both (Except Err Bytes)) ((mild shape true).step (SK := SK) (.call (.verify c (.inl i) p)) s) ((mild shape true).step (SK := SK) (.call (.verify c (.inl i) p')) s') := by
  simp only [mild, more, More.fix, id_map']
  refine drawn h fun t t' g e _ e' _ => ?_
  simp only [Rear.act, Back.step, ← e, ← e', List.getElem?_map]
  rcases stored_get g i with ⟨a, a'⟩ | ⟨r, ⟨n, w⟩, ⟨n', w'⟩, a, a', b⟩ <;> simp only [a, a', Option.map_some]
  · exact .pure ⟨rfl, g⟩
  obtain ⟨b₁, b₂⟩ := Prod.mk.inj b
  simp only [(fixPw_ok _ _).2, ne_eq, not_true, if_false, Back.pick, if_true]
  simp only [(fixPw_ok _ _).1, y, show n.2 = n'.2 from b₁]
  exact g.hushed ▸ begins shape g _ c _ _ _ _ (by simp [right, (fixPw_ok _ _).1, y, show n.2 = n'.2 from b₁]) g.unknown g.level _

theorem go_unknown (c) {a a' p p' : Two} (x : a.2 = a'.2) (y : p.2 = p'.2) :
    Bis (Both (Except Err Bytes)) ((mild shape true).step (SK := SK) (.call (.verify c (.inr a) p)) s) ((mild shape true).step (SK := SK) (.call (.verify c (.inr a') p')) s') := by
  simp only [mild, more, More.fix, id_map']
  refine drawn h fun t t' g _ e _ e' => ?_
  have f := fixName_ok g.level.1 a
  have f' := fixName_ok g.level.2 a'
  have n {l : List Two} {a} (h : Level (a :: l)) : ¬ ∃ u ∈ l, (u.1 = a.1) ≠ (u.2 = a.2) :=
    fun ⟨u, m, z⟩ => z (h u (List.mem_cons_of_mem _ m) a List.mem_cons_self)
  simp only [Rear.act, Back.step, ← e, ← e']
  rw [if_neg (n f.2), if_neg (n f'.2)]
  simp only [Back.pick, if_true, f.1, f'.1, x, y]
  exact g.hushed ▸ begins shape g _ c (_, p) (_, p') _ _ (by simp [right, f.1, f'.1, x, y]) (by simp [g.unknown, f.1, f'.1, x]) ⟨f.2, f'.2⟩ _

theorem go_stray (c i) {a a' p p' : Two} (x : a.2 = a'.2) (y : p.2 = p'.2) :
    Bis (Both (Except Err Bytes)) ((mild shape true).step (SK := SK) (.stray c i a p) s) ((mild shape true).step (SK := SK) (.stray c i a' p') s') := by
  simp only [mild, more, More.fix, id_map']
  refine drawn h fun t t' g _ _ _ _ => ?_
  simp only [Rear.act]
  rcases stored_get g i with ⟨b, b'⟩ | ⟨r, v, v', b, b', -⟩ <;> simp only [b, b', Option.elim]
  · exact .pure ⟨rfl, g⟩
  simp only [Back.pick, if_true, x, y, show t.back.shop.keys = _ from congrArg _ g.shop]
  exact g.hushed ▸ begins shape g _ c (a, p) (a', p') _ _ (by simp [right, x, y]) g.unknown g.level _

theorem go_quiet (c i) {p p' : Two} (y : p.2 = p'.2) :
    Bis (Both (Except Err Bytes)) ((mild shape true).step (SK := SK) (.quiet c i p) s) ((mild shape true).step (SK := SK) (.quiet c i p') s') := by
  simp only [mild, more, More.fix, id_map']
  refine drawn h fun t t' g _ _ _ _ => ?_
  simp only [Rear.act]
  rcases stored_get g i with ⟨b, b'⟩ | ⟨r, v, v', b, b', d⟩ <;> simp only [b, b', Option.elim]
  · exact .pure ⟨rfl, g⟩
  have l : t.back.jobs.length = t'.back.jobs.length := by simpa using congrArg List.length g.jobs
  have d : v.1.2 = v'.1.2 := (Prod.mk.inj d).1
  simp only [Back.pick, if_true, y, d, l, g.hushed]
  exact begins shape g _ c _ _ _ _ (by simp [right, d, y]) g.unknown g.level _

theorem go_move (c j) :
    Bis (Both (Except Err Bytes)) ((mild shape true).step (SK := SK) (.move c j) s) ((mild shape true).step (SK := SK) (.move c j) s') := by
  simp only [mild, more, More.fix, id_map']
  refine drawn h fun t t' g _ _ _ _ => ?_
  simp only [Rear.act, Back.step]
  rw [show t.got.lookup j = t'.got.lookup j by rw [g.got]]
  rcases t'.got.lookup j with _ | i
  · exact .pure ⟨rfl, g⟩
  have := congrArg (·[i]?) g.opened
  simp only [List.getElem?_map] at this
  rcases e : t.back.opened[i]? with _ | v <;> rcases e' : t'.back.opened[i]? with _ | v' <;> simp [e, e'] at this <;>
    simp only [e, e', Option.elim]
  · exact .pure ⟨rfl, g⟩
  · exact g.hushed ▸ begins shape g _ c v v' _ _ this g.unknown g.level _

theorem go_same (q) : Bis (Both q.Ans) ((mild shape true).step (SK := SK) q s) ((mild shape true).step (SK := SK) q s') := by
  rcases q with _ | (_ | _ | ⟨_, _ | _, _⟩ | _ | ⟨j, r⟩) | _ | _ | _
  case move => exact go_move h _ _
  case call.enrol => exact go_enrol h _ rfl rfl rfl
  case call.verify.inl => exact go_known h _ _ rfl
  case call.verify.inr => exact go_unknown h _ rfl rfl
  case stray => exact go_stray h _ _ rfl rfl
  case quiet => exact go_quiet h _ _ rfl
  all_goals
    simp only [mild, more, More.fix, id_map']
    refine drawn h fun t t' g _ _ _ _ => ?_
    simp only [Rear.act, Back.step, Functor.map_map, g.shop]
  · exact .pure ⟨rfl, g⟩
  · exact Bis.both _ fun _ => ⟨rfl, { g with shop := rfl }⟩
  · exact .pure ⟨rfl, g⟩
  · refine Bis.both _ fun o => ⟨by simp only [g.hushed], ?_⟩
    have := congrArg (·[j]?) g.jobs
    have n : t.back.opened.length = t'.back.opened.length := by simpa using congrArg List.length g.opened
    simp only [List.getElem?_map] at this
    rcases o with ⟨_ | _, _⟩ <;> rcases e : t.back.jobs[j]? with _ | ⟨v, _ | _⟩ <;>
      rcases e' : t'.back.jobs[j]? with _ | ⟨v', _ | _⟩ <;> simp [e, e'] at this <;>
      first
      | exact { g with shop := rfl, got := by simp [g.got] }
      | exact { g with shop := rfl, got := by simp [g.got], stored := by simp [g.stored, this] }
      | exact { g with shop := rfl, got := by simp [g.got, g.hushed, n], opened := by simp [g.opened, this] }

omit h in
theorem Alike.sim {Φ : α → β → Prop} {c c'} (a : Alike Φ c c') {s s' : Rear K St} (h : Right s s') :
    Bis (fun o o' => Φ o.1 o'.1 ∧ Right o.2 o'.2) (c.sim ((mild shape true).step (SK := SK)) s) (c'.sim ((mild shape true).step (SK := SK)) s') := by
  have k {X} {x x' : Hon K St SK (X × Rear K St)} (b : Bis (Both X) x x') {f : X → Comp More More.Ans α} {f' : X → Comp More More.Ans β}
      (ih : ∀ r {s s' : Rear K St}, Right s s' → Bis (fun o o' => Φ o.1 o'.1 ∧ Right o.2 o'.2) ((f r).sim ((mild shape true).step (SK := SK)) s) ((f' r).sim ((mild shape true).step (SK := SK)) s')) :
      Bis (fun o o' => Φ o.1 o'.1 ∧ Right o.2 o'.2) (x >>= fun o => (f o.1).sim ((mild shape true).step (SK := SK)) o.2) (x' >>= fun o => (f' o.1).sim ((mild shape true).step (SK := SK)) o.2) :=
    b.bind fun _ _ e => e.1 ▸ ih _ e.2
  induction a generalizing s s' with
  | pure e => exact .pure ⟨e, h⟩
  | sample p _ ih => exact .sample p fun r => ih r h
  | same q _ ih => exact k (go_same h q) ih
  | enrol c x y z _ ih => exact k (go_enrol h c x y z) ih
  | known c i y _ ih => exact k (go_known h c i y) ih
  | unknown c x y _ ih => exact k (go_unknown h c x y) ih
  | stray c i x y _ ih => exact k (go_stray h c i x y) ih
  | quiet c i y _ ih => exact k (go_quiet h c i y) ih
end

end Sylvanite.Pw.Account.Ideal
