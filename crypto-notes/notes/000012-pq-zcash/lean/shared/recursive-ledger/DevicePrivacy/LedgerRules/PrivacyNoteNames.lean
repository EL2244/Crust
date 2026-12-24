import DevicePrivacy.LedgerRules.PrivacyCoalitionKnows
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Names of notes along a plain run. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits List
section
variable {W : Type} [DecidableEq W] {c : Core W} {w : World c}
def nids (w : World c) : List W := w.names.map (·.nid)
theorem nids_one (x : Name c) : nids w <+: nids (w.nameS [x]) ∧ x.nid ∈ nids (w.nameS [x]) ∧ (x.nid ∈ nids w → ∀ y ∈ (w.nameS [x]).names,
    ∃ z ∈ w.names, y.nid = z.nid ∧ y.src = z.src) ∧ ∀ y ∈ (w.nameS [x]).names, y.nid = x.nid →
      (x.note.isSome = true → y.note.isSome = true) ∧ (x.ref.isSome = true → y.ref.isSome = true) := by
  simp only [nids, World.nameS, foldl_cons, foldl_nil]
  split
  · rename_i h
    have e : map (·.nid) (w.names.map fun y => if y.nid == x.nid then { y with note := y.note <|> x.note, ref := y.ref <|> x.ref } else y) =
        map (·.nid) w.names := by rw [map_map]; exact map_congr_left fun y _ => by dsimp only [Function.comp]; split <;> rfl
    rw [e]
    refine ⟨prefix_refl _, by simpa using h, fun _ => forall_mem_map.2 fun z m => ⟨z, m, by split <;> exact ⟨rfl, rfl⟩⟩, forall_mem_map.2 fun z m q => ?_⟩
    split at q
    · rw [if_pos ‹_›]; constructor <;> (intro k; simp [k])
    · simp_all
  · rename_i h
    refine ⟨by simp, by simp, fun k => absurd (by simpa using k) h, all_app (fun z m q => absurd (any_eq_true.2 ⟨z, m, by simp [q]⟩) h) (all_one fun _ => ⟨id, id⟩)⟩
theorem nids_pre : ∀ (xs : List (Name c)) (w : World c), nids w <+: nids (w.nameS xs) ∧ ∀ x ∈ xs, x.nid ∈ nids (w.nameS xs)
  | [], _ => ⟨prefix_refl _, nofun⟩
  | x :: xs, w => have a := nids_pre xs (w.nameS [x])
    ⟨(nids_one x).1.trans a.1, forall_mem_cons.2 ⟨a.1.subset (nids_one x).2.1, a.2⟩⟩
/-- s is named, as made by an honest plan -/
def Hsrc (w : World c) (s : W) : Prop := s ∈ nids w ∧ ∀ y ∈ w.names, y.nid = s → y.src.isSome = true
theorem Hsrc.name {s} : ∀ (xs : List (Name c)) {w : World c}, Hsrc w s → Hsrc (w.nameS xs) s
  | [], _, h => h
  | x :: xs, w, h => Hsrc.name xs (w := w.nameS [x]) ⟨(nids_one x).1.subset h.1, by
    by_cases e : x.nid = s
    · exact fun y m q => let ⟨z, a, b, d⟩ := (nids_one x).2.2.1 (e ▸ h.1) y m; d ▸ h.2 z a (b ▸ q)
    · exact nameS_ok (P := fun y => y.nid = s → y.src.isSome = true) (fun _ _ a _ _ => a) _ _ (all_one fun q => absurd q e) h.2⟩
/-- s is named, with its note -/
def Hnote (w : World c) (s : W) : Prop := s ∈ nids w ∧ ∀ y ∈ w.names, y.nid = s → y.note.isSome = true ∧ y.ref.isSome = true
theorem Hnote.name {s} : ∀ (xs : List (Name c)) {w : World c}, Hnote w s → Hnote (w.nameS xs) s
  | [], _, h => h
  | x :: xs, w, h => Hnote.name xs (w := w.nameS [x]) ⟨(nids_one x).1.subset h.1, by
    simp only [World.nameS, foldl_cons, foldl_nil]
    split
    · refine forall_mem_map.2 fun z m q => ?_
      split at q <;> rename_i t
      · rw [if_pos t]; obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (h.2 z m q).1; obtain ⟨_, e'⟩ := Option.isSome_iff_exists.1 (h.2 z m q).2; simp [e, e']
      · rw [if_neg t]; exact h.2 z m q
    · rename_i t
      exact all_app h.2 (all_one fun q => absurd (let ⟨z, a, b⟩ := mem_map.1 h.1; any_eq_true.2 ⟨z, a, beq_iff_eq.2 (b.trans q.symm)⟩) t)⟩
theorem Hnote.of_mem {x : Name c} (a : x.note.isSome = true) (b : x.ref.isSome = true) : ∀ (xs : List (Name c)) (w : World c), x ∈ xs → Hnote (w.nameS xs) x.nid
  | _ :: xs, w, .head _ => Hnote.name xs (w := w.nameS [x]) ⟨(nids_one x).2.1, fun y m q => ((nids_one x).2.2.2 y m q).imp (· a) (· b)⟩
  | y :: xs, w, .tail _ m => Hnote.of_mem a b xs (w.nameS [y]) m
theorem idx_pre {v : World c} {s} (a : nids w <+: nids v) (m : s ∈ nids w) : v.names.findIdx (·.nid == s) = w.names.findIdx (·.nid == s) := by
  have : ∀ w : World c, w.names.findIdx (·.nid == s) = (nids w).findIdx (· == s) := fun w => by rw [nids, findIdx_map]; rfl
  obtain ⟨l, e⟩ := a
  rw [this, this, ← e, findIdx_append, if_pos (findIdx_lt_length.2 ⟨s, m, by simp⟩)]
end
theorem fm_inj {α β} {f : α → Option β} {x : List α} (n : (x.filterMap f).Nodup) {j k : Nat} {a b s} (p : x[j]? = some a) (q : x[k]? = some b)
    (u : f a = some s) (v : f b = some s) : j = k := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 p; obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 q
  have := pairwise_iff_getElem.1 (pairwise_filterMap.1 n)
  rcases Nat.lt_trichotomy j k with c | c | c
  · exact absurd rfl (this _ _ l l' c _ u _ v)
  · exact c
  · exact absurd rfl (this _ _ l' l c _ v _ u)
theorem fl_inj {α β} {f : α → List β} {x : List α} (n : (x.flatMap f).Nodup) {j k i i' : Nat} {a b s} (p : x[j]? = some a) (q : x[k]? = some b)
    (u : (f a)[i]? = some s) (v : (f b)[i']? = some s) : j = k ∧ i = i' := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 p; obtain ⟨l', rfl⟩ := List.getElem?_eq_some_iff.1 q
  obtain ⟨a, b⟩ := pairwise_flatMap.1 n
  have := pairwise_iff_getElem.1 b
  rcases Nat.lt_trichotomy j k with c | rfl | c
  · exact absurd rfl (this _ _ l l' c _ (mem_of_getElem? u) _ (mem_of_getElem? v))
  · exact ⟨rfl, (List.getElem?_inj (List.getElem?_eq_some_iff.1 u).1 (a _ (getElem_mem l))).1 (u.trans v.symm)⟩
  · exact absurd rfl (this _ _ l' l c _ (mem_of_getElem? v) _ (mem_of_getElem? u))
theorem seals {W} [DecidableEq W] {o : Ops W} {P b look t Q} (c : Closed o Q) (h : DQ Q (dBody t)) :
    ∀ s ∈ (moves o P b look t).outs ++ (moves o P b look t).chg, Q s.1 := by
  unfold moves
  extract_lets anc A ws ps
  have k : ∀ y ∈ ws, Q y.1.cmF ∧ ∀ g ∈ y.1.g, Q g.2.1 := fun y m => by
    obtain ⟨i, _, e⟩ := mem_filterMap.1 m
    dsimp only at e; split at e <;> cases e
    have := dq_vfact.1 (c.vfact (P := P) h c.zero i)
    exact ⟨this.1 _ (by simp [Body.vpub]), fun g m => (this.2 g m).1⟩
  refine all_app (fun s m => ?_) fun s m => ?_
  · obtain ⟨y, m', e⟩ := mem_filterMap.1 m
    obtain ⟨z, mz, m2⟩ := mem_flatMap.1 m'
    obtain ⟨q, mq, e2⟩ := mem_filterMap.1 m2
    cases (LedgerRules.ite_some e2).2; cases (LedgerRules.ite_none e).2
    exact (k z mz).2 _ (of_mem_zip mq).1
  · obtain ⟨y, m', e⟩ := mem_filterMap.1 m
    cases (LedgerRules.ite_some e).2; exact (k y m').1
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p : KP P two R accts roles} {h k : Nat} {u v : KW p}
theorem upto_from (I : KW p → Prop) (st : ∀ j u m v e, At p j u m v e → I u → I v) (a : Upto p k u) (i : I u) :
    ∀ d v, k + d ≤ p.ms.length → Upto p (k + d) v → I v
  | 0, _, _, b => a.eq b ▸ i
  | d + 1, _, l, b => let ⟨x, m, v, e, t⟩ := at_of (k := k + d) l; t.post.eq b ▸ st _ x m v e t (upto_from I st a i d x (by omega) t.pre)
theorem Upto.below (a : Upto p k u) : Le u p.w := let ⟨_, r⟩ := a.top; (run_ok (run_inv a) r).1.le
theorem seal_K (a : Upto p k u) {n} (m : n ∈ u.nodes) {y} (q : y ∈ n.exec) : ∀ s ∈ y.mv.outs ++ y.mv.chg, Der (· ∈ u.K) s.1 := by
  obtain ⟨_, ls, w⟩ := (run_inv a).wch m
  obtain ⟨l, ml, q⟩ := w.mem_exec.1 q
  obtain ⟨t, mt, rfl⟩ := mem_map.1 q
  obtain ⟨z, mz, rfl⟩ := mem_map.1 mt
  obtain ⟨b, mb, mz'⟩ := mem_flatten.1 mz
  have : DQ (Der (· ∈ u.K)) (dl dPack l.blk) := fun x e => .base (chain_K a n m _ (w.chain_eq ▸ mem_map_of_mem ml) x e)
  exact seals closedV (dq_pack.1 (dq_dl.1 this b mb) z mz').1
variable (g : ∀ e ∈ p.w.ev, pe e = true)
include g
theorem note_up (a : Upto p k u) {i n} (e : noteAt u i = some n) : noteAt p.w i = some n := by
  cases i with
  | got => exact pre_get a.below.got e
  | chg r f =>
    obtain ⟨x, s, t⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, _, y⟩ := a.below.closed r x s (LedgerRules.ite_some t).1
    exact Option.bind_eq_some_iff.2 ⟨_, y, t⟩
  | out r i =>
    obtain ⟨x, s, t⟩ := Option.bind_eq_some_iff.1 e
    cases c : x.closed
    · obtain ⟨_, z⟩ := a.top
      obtain ⟨y, q, rfl | ⟨_, _, _, o, _⟩⟩ := grew_run z g s c
      · exact Option.bind_eq_some_iff.2 ⟨_, q, t⟩
      · have : y.outs = x.outs := o.trans ((map_congr_left fun z _ => Option.map_id').trans (map_id' _))
        exact Option.bind_eq_some_iff.2 ⟨_, q, this ▸ t⟩
    · obtain ⟨_, _, y⟩ := a.below.closed r x s c
      exact Option.bind_eq_some_iff.2 ⟨_, y, t⟩
theorem ref_ok (a : Upto p k u) : ∀ y ∈ u.names, ∀ ρ, y.ref = some ρ → ∃ n : Note Term, noteAt p.w ρ = some n ∧ n.cm (symOps p.lt) = y.nid := by
  refine upto_ind (fun u => ∀ y ∈ u.names, ∀ ρ, y.ref = some ρ → ∃ n : Note Term, noteAt p.w ρ = some n ∧ n.cm (symOps p.lt) = y.nid)
    nofun (fun _ u _ v _ b i => ?_) a
  obtain ⟨xs, e, o, _⟩ := b.grow.names
  rw [e]
  refine nameS_ok (fun y x s t q ρ e => ?_) _ _ (fun x m ρ e => let ⟨n, s, t⟩ := (o x m).ref ρ e; ⟨n, note_up g b.post s, t⟩) i
  cases z : y.ref with
  | none => exact q ▸ t ρ (by simpa [z] using e)
  | some => exact s ρ (by simpa [z] using e)
/-- a delivered note is no honest plan's, and its class is its own number -/
theorem deliver_at {b tip y} {n : Note Term} (a : At p k u (.deliver b n tip) v (.deliver b y tip)) : n.cm (symOps p.lt) ∈ nids v ∧
    ¬ Hsrc v (n.cm (symOps p.lt)) ∧ y.cls = v.names.findIdx (·.nid == n.cm (symOps p.lt)) ∧
    Hnote v (n.cm (symOps p.lt)) ∧ ∀ n' : Note Term, Hnote v (n'.cm (symOps p.lt)) → n'.pk = n.pk → n'.rcm = n.rcm → n'.psi = n.psi → n' = n := by
  obtain ⟨xs, e, _, _, d⟩ := a.grow.names
  obtain ⟨ys, rfl, ev⟩ := d _ _ _ rfl
  replace e : v.names = ((u.nameS ys).nameS [_]).names := e.trans foldl_append
  cases ev.symm.trans a.ev.2.1
  have o := nids_one (w := u.nameS ys) ⟨n.cm (symOps p.lt), some n, none, some (.got u.got.length)⟩
  have m : n.cm (symOps p.lt) ∈ nids v := by unfold nids; rw [e]; exact o.2.1
  have l : v.names.findIdx (·.nid == n.cm (symOps p.lt)) < v.names.length :=
    let ⟨z, s, t⟩ := mem_map.1 m; findIdx_lt_length.2 ⟨z, s, beq_iff_eq.2 t⟩
  have z1 := beq_iff_eq.1 (findIdx_getElem (w := l))
  have z2 := o.2.2.2 _ (e ▸ getElem_mem l) z1
  obtain ⟨n', z3⟩ := Option.isSome_iff_exists.1 (z2.1 rfl)
  obtain ⟨ρ, z4⟩ := Option.isSome_iff_exists.1 (z2.2 rfl)
  have q := a.pe g
  have sv1 : (sv (c := designQ P two R Term (symOps p.lt)) n).1 = n.cm (symOps p.lt) := rfl
  simp only [pe, nm, nmS, sv1, getElem?_eq_getElem l, Option.bind_some, z3, z4, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at q ⊢
  refine ⟨m, fun s => (by have := s.2 _ (getElem_mem l) z1; rw [q.1.2] at this; cases this), ?_⟩
  generalize x : findIdx? _ _ = j at q ⊢
  cases j with
  | none =>
    refine ⟨rfl, ⟨m, fun y my q => (o.2.2.2 y (e ▸ my) q).imp (· rfl) (· rfl)⟩, fun n2 ⟨s, t⟩ e1 e2 e3 => Classical.byContradiction fun ne => ?_⟩
    obtain ⟨z, mz, ez⟩ := mem_map.1 s
    obtain ⟨n3, e4⟩ := Option.isSome_iff_exists.1 (t z mz ez).1
    have nm := (run_inv a.post).name
    cases cm_inj (p := p) (((nm z mz).nid _ e4).trans ez)
    cases cm_inj (p := p) (((nm _ (getElem_mem l)).nid _ z3).trans z1)
    refine Bool.false_ne_true ((findIdx?_eq_none_iff.1 x z mz).symm.trans (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨bne_iff_ne.2 fun q => ne (cm_inj (p := p) (ez.symm.trans q)), (t z mz ez).2⟩, ?_⟩))
    rw [e4]; exact beq_iff_eq.2 (show hT DomainTagNumber.dig [n2.rcm, n2.psi] = hT DomainTagNumber.dig [n.rcm, n.psi] by rw [e2, e3])
  | some j =>
    obtain ⟨lj, x, _⟩ := findIdx?_eq_some_iff_getElem.1 x
    have q2 := q.2
    rw [Option.getD_some, getElem?_eq_getElem lj, Option.bind_some] at q2
    obtain ⟨_, s, t⟩ := ref_ok g a.post _ (getElem_mem lj) _ q2
    obtain ⟨_, s', t'⟩ := ref_ok g a.post _ (getElem_mem l) _ z4
    cases s.symm.trans s'
    exact absurd (t.symm.trans (t'.trans z1)) (bne_iff_ne.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 x).1).1)
end DevicePrivacy.LedgerRules.Criterion
