-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPurePair`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPureChain
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Pure
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking.Keep
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G} (ok : k.Ok) (F : Firm k g s σ) (ne : ¬ Excused σ)
variable {o o' : Link G} {j j' : Party G} {y y' ct ct' : Bytes} {a c : ℕ}

theorem sent_honest (m : Made k s σ o) (h : j ∈ targets o) (e : (sh σ).kems[(o.sent j).2]? = some (.inl a)) :
    (sh σ).caps[a]? = some (k.host o.party, []) ∧ (sh σ).cts[a]? = some (k.host j, (o.sent j).1) := by
  rcases (m.sent j h).2 with ⟨-, b, u⟩ | ⟨b, u1, u2, u3⟩
  · rw [e] at u; cases u
  · rw [e] at u1; cases u1; exact ⟨u3, u2⟩
include ne in
theorem fine_of : (lg σ).Fine (sh σ) := by by_contra u; exact ne (.inl u)
include ne in
theorem cts_same {x} (h : (sh σ).cts[a]? = some x) (h' : (sh σ).cts[c]? = some x) : a = c := by
  have n : (sh σ).cts.Nodup := (fine_of ne).1
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 h; obtain ⟨l', e'⟩ := List.getElem?_eq_some_iff.1 h'
  exact (List.Nodup.getElem_inj_iff n).1 (e.trans e'.symm)
include ne in
theorem dec_eq {h} (e : (sh σ).cts[a]? = some (h, ct)) : (sh σ).dec k h ct = .inl a := by
  unfold HiddenStore.dec
  cases u : (sh σ).cts.idxOf? (h, ct) with
  | none => exact absurd (List.mem_of_getElem? e) (List.idxOf?_eq_none_iff.1 u)
  | some b =>
    obtain ⟨l, v, -⟩ := List.idxOf?_eq_some_iff.1 u
    rw [cts_same ne e (List.getElem?_eq_some_iff.2 ⟨l, v⟩)]; rfl
include F
theorem kem_same (h : stat o ∈ origins s) (h' : stat o' ∈ origins s) (m : j ∈ targets o) (m' : j' ∈ targets o')
    (e : (sh σ).kems[(o.sent j).2]? = some (.inl a)) (e' : (sh σ).kems[(o'.sent j').2]? = some (.inl a)) : stat o = stat o' ∧ j = j' := by
  have n := (F.kems _ _ _ e e').1
  have u : stat o = stat o' := by
    by_contra u; exact (origin_unlike F h h' fun v => u (origin_eq F h h' v)).2.2 j m j' m' n
  refine ⟨u, (made_stat F h).own j m j' (show j' ∈ targets (stat o) from u ▸ m') (n.trans ?_)⟩
  exact show ((stat o').sent j').2 = ((stat o).sent j').2 by rw [u]
theorem both_small (m : Made k s σ o) (h : j ∈ targets o) (c : Ctx σ o y) (l : ct.length = 1568) {p p' : Bytes} (a : Small p) (b : Small p') :
    ∀ x ∈ [p, p', y] ++ Keep.both o j ct, Small x := by
  have u := small_of (ctx_length F m c); have v := small_of l; have w := small_of (m.sent j h).1
  unfold Keep.both; split_ifs <;>
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exacts [⟨a, b, u, w, v⟩, ⟨a, b, u, v, w⟩]
omit F in
theorem both_length {p p' : Bytes} : ([p, p', y] ++ Keep.both o j ct).length < 2 ^ 40 := by unfold Keep.both; split_ifs <;> simp
theorem xx_eq (m : Made k s σ o) (h : j ∈ targets o) (c : Ctx σ o y) (l : ct.length = 1568)
    (e : encode (xOf o j y ct) = encode (xOf o j y' ct')) : y = y' ∧ ct = ct' := by
  have := enc_inj (both_small F m h c l part_small part_small) (.inr both_length) e
  unfold xOf Keep.both at this; split_ifs at this <;> simp_all
include ok ne
theorem xy_eq (m : Made k s σ o) (m' : Made k s σ o') (h : j ∈ targets o) (h' : j' ∈ targets o') (c : Ctx σ o y) (c' : Ctx σ o' y')
    (l : ct.length = 1568) (e : encode (xOf o j y ct) = encode (yOf o' j' y' ct')) :
    o.task = o'.task ∧ o.party = j' ∧ j = o'.party ∧ ct = (o'.sent j').1 ∧ ct' = (o.sent j).1 ∧ yOf o j y ct = xOf o' j' y' ct' := by
  have u := enc_inj (both_small F m h c l part_small part_small) (.inr both_length) e
  simp only [xOf, yOf, List.cons_append, List.nil_append, List.cons.injEq] at u ⊢
  obtain ⟨u1, u2, rfl, u3⟩ := u
  have t := ctx_inj F ne m m' h h' c c'
  obtain ⟨a1, a2, a3, -⟩ := target_mem m.ok h; obtain ⟨b1, b2, b3, -⟩ := target_mem m'.ok h'
  rw [← t] at u1 u2 b1 b3
  obtain rfl := part_inj ok.1 m.ok a3 b1 u1
  obtain rfl := part_inj ok.1 m.ok a1 b3 u2
  have n : o.task.number o.party ≠ o.task.number o'.party := fun e => a2 (number_inj ok.1 m.ok a3 a1 e).symm
  refine ⟨t, rfl, rfl, ?_, ?_, by rw [t], by rw [t], rfl, u3⟩ <;> unfold Keep.both at u3 <;> rw [← t] at u3 <;>
    split_ifs at u3 <;> first | omega | simp_all
theorem open_calm {x} (h : OpenOut s σ x) (hid : x.1 ∉ (sh σ).shownKems) : x ∉ (sh σ).edges.map (·.1) := fun m => by
  obtain ⟨e, me, rfl⟩ := List.mem_map.1 m
  obtain ⟨o, mo, j, mj, kc, -, y, ct, c, l, e1, -⟩ := F.edges.2 e me
  have bl : Belongs s σ e.1.1 o.party j := ⟨o, mo, j, mj, kc, .inl ⟨rfl, rfl⟩⟩
  have mo := (F.made o mo).1
  rcases h with ⟨i, j', y', lo, hi, u, f⟩ | ⟨o', mo', j', mj', hc, y', ct', c', -, u⟩
  · have := enc_inj (both_small F mo mj c l part_small part_small) (.inr both_length) (e1.symm.trans u)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at this
    exact not_foreign F ne mo c (this.2.2.1 ▸ f)
  · exact hid ((bl.shown F).2 (.inl ((xy_eq ok F ne mo (F.made o' mo').1 mj mj' c c' l (e1.symm.trans u)).2.1 ▸ hc)))
theorem edge_mate (m : Made k s σ o) (h : j ∈ targets o) (cx : Ctx σ o y) (l : ct.length = 1568) {x b}
    (e : ((c, x), b, encode (xOf o j y ct)) ∈ (sh σ).edges) : x = encode (yOf o j y ct) ∧ (sh σ).cts[c]? = some (k.host o.party, ct) ∧
    Belongs s σ c o.party j := by
  obtain ⟨o', mo, j', mj, kc, -, y', ct', c', l', e1, e2, -⟩ := F.edges.2 _ e
  obtain ⟨-, rfl, rfl, u1, u2, u3⟩ := xy_eq ok F ne m (F.made o' mo).1 h mj cx c' l e2
  exact ⟨by rw [u3]; exact e1, u1 ▸ (sent_honest (F.made o' mo).1 mj kc).2, o', mo, _, mj, kc, .inr ⟨rfl, rfl⟩⟩
theorem pair_calm (mo : o ∈ origins s) (h : j ∈ targets o) (cx : Ctx σ o y) (l : ct.length = 1568)
    (kc : (sh σ).kems[(o.sent j).2]? = some (.inl a)) (hid : a ∉ (sh σ).shownKems) :
    let b := (sh σ).dec k (k.host o.party) ct
    (∀ c, ((c, encode (yOf o j y ct)), .inl a, encode (xOf o j y ct)) ∈ (sh σ).edges → b = .inl c ∧ Belongs s σ c o.party j ∧ c ∉ (sh σ).shownKems) ∧
    ((¬ ∃ c, b = .inl c ∧ c ∉ (sh σ).shownKems ∧ ((c, encode (yOf o j y ct)), .inl a, encode (xOf o j y ct)) ∈ (sh σ).edges) →
      (a, encode (xOf o j y ct)) ∉ (lg σ).opened ∧ (.inl a, encode (xOf o j y ct)) ∉ (b, encode (yOf o j y ct)) :: (sh σ).edges.map (·.2) ∧
      ∀ c, b = .inl c → c ∉ (sh σ).shownKems → (c, encode (yOf o j y ct)) ∉ (sh σ).edges.map (·.1)) ∧
    ((∃ o' ∈ origins s, o'.party = j ∧ o'.parts = o.parts ∧ (o'.sent o.party).1 = ct) → b.isLeft) := by
  have m := (F.made o mo).1
  have bl : Belongs s σ a o.party j := ⟨o, mo, j, h, kc, .inl ⟨rfl, rfl⟩⟩
  have up : ¬ (o.party ∈ fl σ ∨ j ∈ fl σ) := fun u => hid ((bl.shown F).2 u)
  intro b
  have mate (n : ¬ ∃ c, b = .inl c ∧ c ∉ (sh σ).shownKems ∧ ((c, encode (yOf o j y ct)), .inl a, encode (xOf o j y ct)) ∈ (sh σ).edges) :
      (Sum.inl a, encode (xOf o j y ct)) ∉ (sh σ).edges.map (·.2) := fun u => by
    obtain ⟨⟨⟨c, x⟩, e⟩, me, rfl⟩ := List.mem_map.1 u
    obtain ⟨rfl, v, w⟩ := edge_mate ok F ne m h cx l me
    exact n ⟨c, dec_eq ne v, fun z => up ((w.shown F).1 z), me⟩
  refine ⟨fun c e => ?_, fun n => ⟨fun u => ?_, fun u => ?_, fun c e hc u => ?_⟩, ?_⟩
  · obtain ⟨-, u, v⟩ := edge_mate ok F ne m h cx l e; exact ⟨dec_eq ne u, v, fun z => up ((v.shown F).1 z)⟩
  · rcases F.opened _ u with (⟨i, j', y', lo, hi, u, f⟩ | ⟨o', mo', j', mj', hc, y', ct', c', -, u⟩) | ⟨e, me, u⟩
    · have := enc_inj (both_small F m h cx l part_small part_small) (.inr both_length) u
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at this
      exact not_foreign F ne m cx (this.2.2.1 ▸ f)
    · exact up (.inl ((xy_eq ok F ne m (F.made o' mo').1 h mj' cx c' l u).2.1 ▸ hc))
    · exact mate n (List.mem_map.2 ⟨e, me, u⟩)
  · rcases List.mem_cons.1 u with u | u
    · exact (target_mem m.ok h).2.1 (xy_eq ok F ne m m h h cx cx l (congrArg (·.2) u)).2.1.symm
    · exact mate n u
  · obtain ⟨⟨x, b', z⟩, me, rfl⟩ := List.mem_map.1 u
    obtain ⟨o', mo', j', mj', -, -, y', ct', c', l', e1, e2, e3, e4⟩ := F.edges.2 _ me
    obtain ⟨-, rfl, rfl, rfl, -, u3⟩ := xy_eq ok F ne (F.made o' mo').1 m mj' h c' cx l' e1.symm
    have ca := (sent_honest m h kc).2
    rcases b' with a' | b'
    · obtain rfl := cts_same ne (e3 a' rfl) ca
      obtain rfl : z = _ := e2.trans (congrArg encode u3)
      exact n ⟨c, e, hc, me⟩
    · exact (fine_of ne).2 _ (List.mem_of_getElem? ca) (e4 rfl)
  · rintro ⟨o', mo', rfl, p, rfl⟩
    have m' := (F.made o' mo').1
    obtain ⟨c, -, u, -⟩ := (m'.sent _ (target_symm m.ok (reads_fun F ne m'.reads (p ▸ m.reads)) h)).2.resolve_left fun u => up (.inl u.1)
    simp only [b, dec_eq ne u, Sum.isLeft_inl]
end MoulinHelped.Adaptive.OnBytes.Linking.Pure
