import DevicePrivacy.LedgerRules.EventNumbering
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Entries of the view in closed form. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits List
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p : KP P two R accts roles}
theorem fmRel {α β γ} {f : α → Option β} {h : β → γ} : ∀ {vs ks}, mapM f vs = some ks → vs.filterMap (fun v => (f v).map h) = ks.map h
  | [], _, e => by cases e; rfl
  | a :: l, _, e => by
    obtain ⟨b, r, x, y, rfl⟩ := mapM_cons_some e
    rw [filterMap_cons, x, fmRel y]; rfl
theorem ws_of {f : Payee Term → Option (Doc Term)} (h : ∀ a d, f a = some d → ∃ x, d = .w x) : ∀ l : List (Payee Term), ∃ m, Doc.list (l.filterMap f) = .ws m
  | [] => ⟨[], rfl⟩
  | a :: l => by
    obtain ⟨m, e⟩ := ws_of h l
    rw [filterMap_cons]; split
    · exact ⟨m, e⟩
    · obtain ⟨x, rfl⟩ := h _ _ ‹_›; exact ⟨x :: m, congrArg (Doc.cons _) e⟩
variable {k : Nat} {u v : KW p} {m e}
def owedU (u : KW p) (b : Blk Term) : Doc Term := .bag ((owed (env p) u (b.flatten.map (·.1))).map dNote)
theorem ent_gen (h : inPlain p.x = true) (a : At p k u m v e) {o : Blk Term → Doc Term → Prop}
    (ho : (sk v).plans = u.plans → (sk v).hkeys = u.hkeys → (sk v).bad = u.bad → ∀ b, o b (owedU u b)) : EntIs p o k (ent p k) e := by
  have g := pl_of h
  have d := a.did g; have pe := a.pe g
  have fin := Upto.fin a.pre
  have sp : v.packs = (sk v).packs := rfl
  have sg : v.got = (sk v).got := rfl
  generalize ent p k = dd, sk v = s at d sp sg ho
  cases d with
  | @send n ts l =>
    rw [EntIs, fin.pack? l]
    by_cases s : ts.any roles.contains = true
    · rw [if_pos s, shown, if_pos (show sees (env p) ts = true from s)]
      cases u.pack? n with
      | none => rfl
      | some y => exact ⟨_, ho rfl rfl rfl _, by rw [owedU]; erw [flatten_singleton]; rfl⟩
    · rw [if_neg s, shown, if_neg (show ¬ sees (env p) ts = true from s)]
  | @mine _ _ n ks _ _ _ _ q =>
    rw [show (KCo p).mkBlk n.chain (ks.map (·.pack)) = Doc.sortOn p.lt (kP (symOps p.lt) P) (ks.map (·.pack.1)) from congrArg (Doc.sortOn _ _) map_map]
    exact ⟨_, _, mapM_mono (fun i y e => pack?_iff.2 (pre_get fin.packs (pack?_iff.1 e))) q, ho rfl rfl rfl _, by unfold blkD; rw [fmRel q]; rfl⟩
  | forge => exact ⟨_, _, a.mv, _, ho rfl rfl rfl _, rfl⟩
  | refused => exact ⟨_, _, a.mv, rfl⟩
  | offer q => exact ⟨_, _, pack?_iff.2 (pre_get a.le.2.packs (by rw [sp]; exact getElem?_concat_length)), a.mv, q.trans a.t, by rw [a.t]; rfl⟩
  | deliver => exact ⟨_, a.mv, rfl⟩
  | answer => exact ⟨_, _, _, _, a.mv, rfl⟩
  | @credit b i _ tip n x _ q =>
    cases i with
    | got i =>
      cases c : credited u n b x
      · exact .inl rfl
      · obtain ⟨j, _, c⟩ := credited_iff.1 c
        obtain ⟨j', l, i', c1, c2⟩ := credit_from g a.pre c
        exact .inr ⟨j', l, i', j, x, c1, c2, Upto.note g a.pre q⟩
    | _ => rfl
  | pk q => exact ⟨_, .pk _, rfl, q⟩
  | @note i =>
    cases i with
    | chg => cases pe
    | got i => intro l; cases a.last l; rw [sg]; rfl
    | out r i =>
      obtain ⟨j, l, _, _, _, _, x⟩ := join_before h a.ev.1
      obtain ⟨y, y1, y2⟩ := joined g x a.pre l
      obtain ⟨z, z1, z2, z3⟩ := Upto.plan g a.pre y1
      exact ⟨⟨_, _, z, z1, (z3 y2).1, rfl, rfl⟩, by rw [noteAt, noteAt, y1, z1, Option.bind_some, Option.bind_some, z2]; rfl⟩
  | @ask b i _ tip pol ts _ dk ch x pv z q =>
    cases q
    have e : pol = { lo := pol.lo, hi := pol.hi, sess := pol.sess } := by simpa [Criterion.pe, allowAll] using pe
    have : ∀ ks b co, (wants (symOps p.lt) P (hGap P two R) ks x b pol co).map (·.1 / 3) =
        range' pol.lo (pol.hi - pol.lo) ++ reads two (pol.lo + 2 - (2 + two.toNat)) pol.hi := fun _ _ _ => by
      have t : ∀ c < 3, ∀ j, (3 * j + c) / 3 = j := by omega
      rw [e]; simp [wants, Function.comp_def, t, hGap]
    rw [EntIs, ← this]; rfl
  | _ => rfl
theorem kind_at (g : Pl p) (a : At p k u m v e) : match (generalizing := false) e with
    | .block _ _ _ _ _ false _ | .offer .. | .deliver .. | .absorb _ _ _ false => True
    | .plan .. => ∃ l, m.input = .ws l | _ => m.input = .nil := by
  have d := a.did g
  generalize ent p k = dd, sk v = s at d
  cases d with
  | plan => exact ws_of (fun a d e => by cases a <;> cases e; exact ⟨_, rfl⟩) _
  | forge | refused | offer | deliver | answer => trivial
  | _ => rfl
theorem mem_dl {α} {f : α → Doc Term} {l a} : a ∈ (dl f l).words ↔ ∃ x ∈ l, a ∈ (f x).words := by simp [dl, mem_list]
theorem mem_ws {l : List Term} {a} : a ∈ (Doc.ws l).words ↔ a ∈ l := by simp [Doc.ws, mem_list, Doc.words]
theorem body_words {b : Body Term} {n an a} (h : a ∈ b.As ∨ a ∈ b.memo ∨ a = b.cmF ∨ ∃ g ∈ b.pairs, a = g.1 ∨ a = g.2) :
    a ∈ (dPack [(b, n, an)]).words := by
  simp only [dPack, Doc.bag, map_cons, map_nil, dEnt, dBody, dHd, Doc.list, Doc.words, mem_append, mem_ws, mem_dl, mem_cons, not_mem_nil, or_false]
  grind
theorem note_words {n : Note Term} : n.pk ∈ (dNote n).words ∧ n.psi ∈ (dNote n).words ∧ n.rcm ∈ (dNote n).words := by
  simp [dNote, Doc.words, mem_ws]
/-- what the entry that shows a pack holds -/
theorem pack_words (h : inPlain p.x = true) {j n y} (s : PackAt p k j n) (hy : p.w.pack? n = some y) : ∃ u, Upto p k u ∧ n < u.packs.length ∧
    (env p).memo (2 * y.rel + 1) 0 ∈ (ent p k).words ∧ (∀ a ∈ (dPack y.pack.1).words, a ∈ (ent p k).words) ∧
    ∀ t ∈ (id y.pack.1 : Pack Term), ∀ x ∈ madeBy u ((KCo p).head t.1), hostileKey (env p) u x = true → ∀ a ∈ (dNote x).words, a ∈ (ent p k).words := by
  have ow : ∀ {u : KW p} {b : Blk Term}, y.pack.1 ∈ b → ∀ t ∈ (id y.pack.1 : Pack Term), ∀ x ∈ madeBy u ((KCo p).head t.1), hostileKey (env p) u x = true →
      ∀ a ∈ (dNote x).words, a ∈ (owedU u b).words := fun m t mt x mx k a ma =>
    mem_list.2 ⟨_, mem_map_of_mem (mem_flatMap.2 ⟨t.1, mem_map_of_mem (mem_flatten.2 ⟨_, m, mt⟩), mem_filter.2 ⟨mx, k⟩⟩), ma⟩
  rcases s with ⟨ts, x, s, rfl⟩ | ⟨b, par, ep, vs, fs, x, s⟩ <;> obtain ⟨u, m, v, a⟩ := at_ex x <;>
    have E := ent_gen h a (o := fun b s => s = owedU u b) (fun _ _ _ _ => rfl) <;> have d := a.did (pl_of h) <;>
    generalize ent p k = dd at E d ⊢
  · rw [EntIs, if_pos s, hy] at E
    obtain ⟨_, rfl, E⟩ := E
    refine ⟨u, a.pre, by generalize sk v = s at d; cases d; assumption, ?_⟩
    subst E
    exact ⟨mem_append_right _ (mem_list.2 ⟨_, .tail _ (.head _), .head _⟩), fun a m => mem_append_right _ (mem_list.2 ⟨_, .tail _ (.tail _ (.head _)), mem_append_left _ m⟩),
      fun t mt x mx k a ma => mem_append_right _ (mem_list.2 ⟨_, .tail _ (.tail _ (.tail _ (.head _))), ow (.head _) t mt x mx k a ma⟩)⟩
  · obtain ⟨ks, _, q, rfl, E⟩ := E
    obtain ⟨z, mz, e⟩ := mapM_all q n (mem_of_getElem? s)
    cases hy.symm.trans e
    refine ⟨u, a.pre, ?_, ?_⟩
    · generalize sk v = s at d
      cases d with | mine _ q => obtain ⟨_, _, e⟩ := mapM_all q n (mem_of_getElem? s); exact (List.getElem?_eq_some_iff.1 (pack?_iff.1 e)).1
    subst E
    exact ⟨mem_list.2 ⟨_, .tail _ (.head _), mem_list.2 ⟨_, mem_map_of_mem mz, .head _⟩⟩,
      fun a m => mem_list.2 ⟨_, .tail _ (.tail _ (.head _)), mem_dl.2 ⟨_, mem_mergeSort.2 (mem_map_of_mem mz), m⟩⟩,
      fun t mt x mx k a ma => mem_list.2 ⟨_, .tail _ (.tail _ (.tail _ (.head _))), ow (mem_mergeSort.2 (mem_map.2 ⟨_, mz, rfl⟩)) t mt x mx k a ma⟩⟩
theorem owed_up (g : Pl p) (a : Upto p k u) {ts x} (m : x ∈ owed (env p) u ts) : x ∈ owed (env p) p.w ts := by
  obtain ⟨t, mt, m⟩ := mem_flatMap.1 m
  obtain ⟨m, hk⟩ := mem_filter.1 m
  obtain ⟨r, y, a1, a2, a3⟩ := mem_madeBy.1 m
  obtain ⟨G, i⟩ := a.inv
  obtain ⟨z, z1, _, z3⟩ := a.plan g a1
  obtain ⟨_, z3, _, z4⟩ := z3 (i.closed a1 a2)
  refine mem_flatMap.2 ⟨t, mt, mem_filter.2 ⟨mem_madeBy.2 ⟨r, z, z1, z4.trans a2, z3 ▸ a3⟩, ?_⟩⟩
  simp only [hostileKey, (a.hk g).1.2.2, Bool.or_eq_true, contains_iff_mem] at hk ⊢
  exact .inl ((a.hk g).2.subset (hk.resolve_right (by simp)))
end DevicePrivacy.LedgerRules.Criterion
