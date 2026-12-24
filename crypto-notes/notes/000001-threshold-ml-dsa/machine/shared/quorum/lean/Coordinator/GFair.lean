import Coordinator.GRead
import Coordinator.GFit
import Honest.SRunB
/-! Claims are fair. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

theorem rf_fair (g : Ctx o x) (a : i ∈ x.c.R.places) (b : j ∈ x.mates 2 i) {p : Prop} {ty : Ty} {tau : Bytes}
    (f : ∀ fp, Octs 64 fp → let st : Claim := ⟨x.c.x.name, i, j, fp, ty, tau⟩; ClaimOk st ∧ Spec.Small ty ∧ st.Form)
    (u : ∀ fp, x.hon j → Spec.Agrees o (x.key o j i) ⟨x.c.x.name, i, j, fp, ty, tau⟩)
    (v : ∀ fp, p → x.hon i → ¬ Spec.Agrees o (x.key o i j) ⟨x.c.x.name, i, j, fp, ty, tau⟩) : x.Fair o p i j ty tau := fun fp h =>
  ⟨(f fp h).1, (f fp h).2.1, (f fp h).2.2, u fp, fun q c => ⟨v fp q c, fun d => v fp q c (g.keys i a j b c d ▸ u fp d)⟩⟩
theorem rf_two (g : Ctx o x) (b : j ∈ x.mates n i) : j ∈ x.mates 2 i :=
  g.mem.2 ⟨(g.speaks 2 j).2 (speaks_place (g.mem.1 b).1), (g.mem.1 b).2⟩
theorem rf_label : ∀ n, TnOk (Mixed.label n) ∧ (∀ cs, Mixed.label n ≠ .gv cs) ∧ Mixed.label n ≠ .acc := fun n => by
  unfold Mixed.label
  split <;> exact ⟨trivial, nofun, nofun⟩
theorem echo_fair (g : Ctx o x) (r : Read o x n) (a : x.c.Tags n j i) (h : x.hon j → Heard o x n j) {p : Prop} (d : p → Denied o x n i j) :
    x.Echo o n p i j := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := tag_parts g r a
  have s : (2 ≤ n ∧ n ≤ 20) ∧ Speaks x.c.R n j := by
    rcases a.2.2 with ⟨m, z⟩ | ⟨m, z⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    · exact ⟨by omega, (g.speaks n j).2 (by rwa [if_neg (by omega)])⟩
    · exact ⟨by omega, (g.speaks n j).2 (by rwa [if_pos (by omega)])⟩
  have l := rf_label n
  show x.Fair o p i j (.echo (x.rs o n).th (Mixed.label n) (under o x n i j)) ((x.got o n i).1.tags j)
  refine rf_fair g (g.par.2.2.2.2.2.2.2.2.2.2.2 a.1) (rf_two (n := n) g (g.mem.2 ⟨s.2, a.2.1⟩))
    (fun fp k => ⟨⟨k, t1 ▸ t2, l.1, by show _ < _; omega, by show _ < _; omega⟩, ⟨fun cs e => absurd e (l.2.1 cs), t3, t4⟩, l.2.2⟩) (fun fp c => ?_)
    fun fp q _ => (d q).2.2.2
  have k := (h c).1
  show (x.got o n i).1.tags j = (o.ro (.key (x.key o j i) (.echo (Mixed.label n) j i (x.rs o n).th (under o x n i j)))).take 32
  rw [t1, t5, Text.tag, k.tags, Spec.mkTags, List.map_map]
  refine (congrArg (·.getD []) (lookup_map (fun u => tag o (proc o x n j) (proc o x n j).th (Mixed.label n) (proc o x n j).i u u
    (if n = 19 then syms x.c.R.f (x.text o n j).m.ent u else (x.text o n j).m.ent)) ((g.to s.1 s.2).2 a))).trans ?_
  rw [Option.getD_some, tag, k.me, k.pk, k.th]
theorem sealed_fair (g : Ctx o x) {b : Place → Bytes} {y : Y} {w : Bool}
    (h : ∀ i, x.hon i → Speaks x.c.R n i → 64 * (x.mates n i).length < (b i).length → Shut o x n i b y w) (cm : x.Calm o n b y w) : x.Sealed o n b y w := by
  intro l i s G tau
  obtain ⟨-, a2, a3⟩ := tag_at g (fun j z => Nat.le_of_lt (l j z)) s
  have fair : ∀ j ∈ G, ∀ p : Prop, (p → x.hon i → tau j ≠ (o.ro (.key (derive o (x.key o i j) (.vtag j i y w)) (.thash y j i))).take 64) →
      x.Fair o p i j (.view y w) (tau j) := fun j m p v => by
    refine rf_fair g (speaks_place s) (rf_two g m) (fun fp k => ⟨⟨k, octs_take _ _⟩, trivial, trivial⟩) (fun fp c => ?_) fun fp => v
    obtain ⟨z, ne⟩ := g.mem.1 m
    obtain ⟨P, u, ks, p1, p2, p3⟩ := h j c z (l j z)
    show (o.ro (.key (x.vtag n b j i) _)).take 64 = (o.ro (.key (derive o (x.key o j i) (.vtag j i y w)) _)).take 64
    rw [Mixed.vtag, p3, sealed, outOf, List.append_assoc, cut_tag (fun _ _ => (derive_vtag ..).1) _ (g.mem.2 ⟨s, ne.symm⟩), p1, p2]
  refine ⟨fun j m => fair j m _ fun q c e => q.2 ?_, fun c => ?_⟩
  · obtain ⟨P, u, ks, p1, p2, p3⟩ := h i c s (l i s)
    rw [e, p3, if_pos q.1, (sealed_parts ..).2.2 _ j ((List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem m)).trans (congrArg some (List.getElem_idxOf _))), p1, p2]
  · obtain ⟨P, u, ks, p1, p2, p3⟩ := h i c s (l i s)
    have cm := (rr_calm g s cm c (fun j z => Nat.le_of_lt (l j z)) ⟨p1, p2⟩).2
    rw [p1, p2] at cm
    by_cases all : ∀ j ∈ G, x.vtag n b j i = derive o (x.key o i j) (.vtag j i y w)
    · refine .inl ?_
      have e : tagSum (x.mates n i).length (x.tags n b i) = sumKey o P y w (x.mates n i) := by
        rw [a2, sumKey, p1, p2]; exact congrArg sumOf (List.map_congr_left all)
      have q := (sealed_parts (o := o) (P := P) y w (x.mates n i) (if w ∨ Hon.Goes x.c.R n i then x.mates n i else []) u ks).2.1
      rw [← p3, p1, show 64 * (x.mates n i).length + 64 * (if w ∨ Hon.Goes x.c.R n i then x.mates n i else []).length =
        (if w ∨ Hon.Goes x.c.R n i then 128 else 64) * (x.mates n i).length by split; omega; rfl] at q
      unfold Mixed.Opens
      dsimp only
      rw [q, e, strip_strip]
      exact (plain_head ..).1
    · obtain ⟨j, m, ne⟩ : ∃ j ∈ G, x.vtag n b j i ≠ derive o (x.key o i j) (.vtag j i y w) := by simpa using all
      obtain ⟨k, lt⟩ := List.getElem?_of_mem m
      have z := cm k j lt
      rw [(a3 k j lt).1] at z
      exact .inr ⟨j, m, fair j m _ fun _ _ e => ne (z ((fa_take _ (show 64 ≤ 64 by decide)).symm.trans ((congrArg (List.take 64) e).trans (fa_take _ (by decide)))))⟩
/-- The hash that an honest place sends for a pair. -/
theorem rf_hash (g : Ctx o x) {P : SP} (h : Sat o x 2 i P t) (a : i ∈ x.c.R.places) (b : j ∈ x.mates 2 i) :
    x.hash77 o i j = (Spec.runHash o (x.key o i j) (x.rs o 2).rid i j).take 192 := by
  have out := h.out
  rw [if_pos rfl] at out
  have m := (g.len ((g.speaks 2 i).2 a)).1
  rw [if_neg (by omega)] at m
  have l : (bindsOf o x.c (x.ledger o 2) i P.seeds P.rk).length = boundOf x.c i := by
    rw [binds_len, h.run.2.1, h.run.1, List.length_map, boundOf, m, Nat.add_comm]
  rw [Mixed.hash77, Mixed.binds, out, List.length_append, l, Nat.add_sub_cancel, List.drop_left, ← List.append_nil (bindsOf ..)]
  refine fa_cut [] ?_ (fc_all _ _ _ _)
  rw [List.getElem?_append_right (by rw [List.length_map, List.length_zipIdx, h.run.2.1]; omega), List.length_map, List.length_zipIdx, h.run.2.1,
    Nat.add_sub_cancel_left, h.run.1, List.map_map]
  exact map_idxOf _ b
theorem run_fair (g : Ctx o x) (h : ∀ i ∈ x.c.R.places, IsBytes (x.msg o 2 i) ∧ (x.hon i → ∃ P t, Sat o x 2 i P t)) (a : i ∈ x.c.R.places)
    (b : j ∈ x.mates 2 i) (l : boundOf x.c j ≤ (x.msg o 2 j).length) :
    x.Fair o (x.hash77 o i j ≠ x.hash77 o j i) i j (.run (x.rs o 2).rid) (x.hash77 o j i) := by
  obtain ⟨s, ne⟩ := g.mem.1 b
  have a' := speaks_place s
  have b' : i ∈ x.mates 2 j := g.mem.2 ⟨(g.speaks 2 i).2 a, ne.symm⟩
  refine rf_fair g a b (fun fp k => ⟨⟨k, ?_, ib_cut (fun u m => (h j a').1 u (List.mem_of_mem_drop m)) _ _⟩, trivial, trivial⟩) (fun fp c => ?_) fun fp q c e => q ?_
  · have m := (g.len s).1
    rw [if_neg (by omega)] at m
    have := List.idxOf_lt_length_of_mem b'
    show (x.hash77 o j i).length = 192
    rw [Mixed.hash77, Mixed.binds, cut, List.length_take, List.length_drop, List.length_drop]
    unfold boundOf at *
    omega
  · obtain ⟨P, t, k⟩ := (h j a').2 c
    show x.hash77 o j i = (Spec.runHash o (x.key o j i) (x.rs o 2).rid i j).take 192
    rw [rf_hash g k a' b', Spec.runHash, Spec.runHash, (lo_comm i j).1, (lo_comm i j).2]
  · obtain ⟨P, t, k⟩ := (h i a).2 c
    exact (rf_hash g k a b).trans (Eq.symm e)
end Threshold.Moulin.Out.G
