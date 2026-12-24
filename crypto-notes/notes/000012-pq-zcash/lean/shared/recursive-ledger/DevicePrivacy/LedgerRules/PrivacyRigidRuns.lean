import DevicePrivacy.LedgerRules.LastAnswers
import DevicePrivacy.LedgerRules.CoalitionPaymentKeys
import DevicePrivacy.LedgerRules.PrivacyCoalitionKnows
import DevicePrivacy.LedgerRules.AccountWordWrites
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Plain runs are rigid: an entry that matches itself under two orders matches word by word. -/
namespace DevicePrivacy.LedgerRules.Criterion.RigidEntries
open LedgerRules.ChainCircuits LedgerRules.Criterion.PaymentKeys
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p : KP P two R accts roles} {Z : Term → Term → Prop}
abbrev Fix (Z : Term → Term → Prop) (a : Term) : Prop := C2 Z a a
theorem lr_diag {α : Type} {Q : α → α → Prop} {l : List α} : LR Q l l ↔ ∀ a ∈ l, Q a a :=
  ⟨fun h a m => let ⟨k, e⟩ := List.mem_iff_getElem?.1 m; h.2 k a a e e,
   fun h => ⟨rfl, fun _ a _ u v => Option.some.inj (u.symm.trans v) ▸ h a (List.mem_of_getElem? u)⟩⟩
theorem pr_diag {Q : Term → Term → Prop} {d} (h : PR Q d d) : d.Cl fun a => Q a a := fun a m =>
  let ⟨_, e⟩ := List.mem_iff_getElem?.1 m
  (pr_iff.1 h).2 (a, a) (List.mem_of_getElem? ((List.getElem?_zip_eq_some (z := (a, a))).2 ⟨e, e⟩))
theorem ow_Flat : ∀ {d}, Flat d → ow d = d.words
  | .w _, _ | .n _, _ | .nil, _ => rfl | .cons .., h => by rw [ow, Doc.words, ow_Flat h.1, ow_Flat h.2]
theorem cl_roles {Q : Term → Prop} {rs} : (rolesD (roles := roles) rs).Cl Q := cl_map.2 fun r _ => by cases r <;> exact nofun
theorem cl_txs {Q : Term → Prop} {b : Blk Term} (h : (dl dPack b).Cl Q) : ∀ y ∈ b.flatten, ∀ a ∈ y.1.As, Q a := fun y m =>
  let ⟨k, mk, m⟩ := List.mem_flatten.1 m; (AccountWord.cl_hd.1 (AccountWord.cl_body.1 (AccountWord.cl_pack.1 (cl_map.1 h k mk) y m).1).1).2.1
structure Sx (p : KP P two R accts roles) (Z : Term → Term → Prop) (lt : Term → Term → Bool) (k : Nat) : Prop where
  g : inPlain p.x = true
  rg : rigid roles p.w.ev = true
  ok : P.Ok ∧ (two = true → P.lag = 0)
  old : ∀ j < k, (ent p j).Cl (Fix Z)
  F : Forms p
  T : Table p
  M : More p
  u : BiU Z
  inp : ∀ j ≤ k, (inp p j).Cl (Fix Z)
  ent : ∀ j ≤ k, PR (C2 Z) ((ent p j).wire p.lt) ((ent p j).wire lt)
variable {lt k} (c : Sx p Z lt k)
include c
theorem Sx.ver {i j v y k' r f an x} (l : i ≤ k) (h : PackAt p i j v) (x : Ver p k' v r f an x) (u : p.w.pack? v = some y) : (dPack y.pack.1).Cl (Fix Z) := by
  · obtain ⟨_, _, _, _, _, u', _, _, _, e, _⟩ := c.F.ver _ _ _ _ _ _ x
    cases u.symm.trans u'
    have : PR (C2 Z) ((dPack y.pack.1).wire p.lt) ((dPack y.pack.1).wire lt) := by
      obtain ⟨i, l0, j, h, so⟩ := solo_of c.g c.F c.rg x _ _ h
      have z := c.ent i (Nat.le_trans l0 l)
      rcases h with ⟨rs, e, s, rfl⟩ | ⟨b, par, ep, vs, fs, e, s⟩
      · have x := c.F.ent i _ e
        simp only [EntIs, s, u, ite_true] at x
        obtain ⟨_, _, x⟩ := x
        rw [x] at z; simp only [dPP, Doc.list, Doc.wire, pr_cons] at z
        exact z.2.2.2.1.1
      · obtain ⟨ks, _, w, _, x⟩ := c.F.ent i _ e
        obtain ⟨_, a, b⟩ := (mapM_at w).get s
        cases u.symm.trans b
        rw [x] at z; simp only [Doc.list, Doc.wire, pr_cons, dl, wire_list] at z
        exact solo_pr (ks := ks) (ks' := ks) (f := (·.pack.1)) (g := (·.pack.1)) ((mapM_at w).1 ▸ so _ _ _ _ _ e) (List.mem_of_getElem? a) (List.mem_of_getElem? a) z.2.2.1
    rw [e, wire_one, wire_one] at this; rw [e]; exact pr_diag (Q := C2 Z) this
theorem Sx.verP {i v y k' r f an x} (l : i ≤ k) (h : Sent p i v) (x : Ver p k' v r f an x) (u : p.w.pack? v = some y) : (dPP y.pack).Cl (Fix Z) := by
  refine cl_pp.2 ⟨c.ver l h.at x u, ?_⟩
  obtain ⟨_, _, _, _, _, u', _, _, _, _, _, _, _, _, _, _, e2⟩ := c.F.ver _ _ _ _ _ _ x
  cases u.symm.trans u'
  obtain ⟨rs, e, s⟩ := h
  have z := c.ent i l; have x := c.F.ent i _ e
  simp only [EntIs, s, u, ite_true] at x
  obtain ⟨_, _, x⟩ := x
  rw [x] at z; simp only [dPP, Doc.list, Doc.wire, pr_cons] at z
  have := z.2.2.2.1.2; rw [e2, wire_leaf, wire_leaf] at this; rw [e2]; exact pr_diag (Q := C2 Z) this
theorem Sx.off {k' v l y} (h : k' ≤ k) (x : p.x[k']? = some (.offer v l)) (u : p.w.pack? v = some y) : (dPP y.pack).Cl (Fix Z) := by
  obtain ⟨_, _, a1, a2, _⟩ := c.F.ent _ _ x
  cases u.symm.trans a1
  have i := c.inp k' h; rw [inp_at a2] at i
  exact (cl_cons.1 (cl_cons.1 i).2).1
theorem Sx.packP {i j v y} (l : i ≤ k) (h : PackAt p i j v) (u : p.w.pack? v = some y) : (dPack y.pack.1).Cl (Fix Z) ∧ (Sent p i v → (dPP y.pack).Cl (Fix Z)) := by
  have up : (dPP y.pack).Cl (Fix Z) → (dPack y.pack.1).Cl (Fix Z) ∧ (Sent p i v → (dPP y.pack).Cl (Fix Z)) := fun z => ⟨(cl_pp.1 z).1, fun _ => z⟩
  obtain ⟨k', lt', ⟨_, _, _, _, x⟩ | ⟨_, x⟩ | ⟨_, _, _, x⟩⟩ := c.F.pack i j v y h u
  · exact ⟨c.ver l h x u, fun s => c.verP l s x u⟩
  · exact up (c.off (by omega) x u)
  · exact up <| agg_cl (h := k) (Q := Fix Z) (pl_of c.g) c.ok.1 c.ok.2 c.F c.rg ⟨fun t _ a => (c2_H (lt := p.lt) (lt' := p.lt) t (lr_diag.2 a)).c2, fun _ => .num _⟩
      (fun _ a _ _ _ _ _ _ _ => c.verP (Nat.le_of_lt a)) (fun _ a _ _ _ => c.off (Nat.le_of_lt a))
      (fun _ _ en o b m x q => let ⟨i, s, t⟩ := chain_seen (pl_of c.g) en o b m x q; c.old i s x t) k' (by omega) x u
theorem Sx.pack {i j v y} (l : i ≤ k) (h : PackAt p i j v) (u : p.w.pack? v = some y) : (dPack y.pack.1).Cl (Fix Z) := (c.packP l h u).1
theorem Sx.seal {n : Note Term} (m : n.rcm ∈ (Criterion.ent p k).words) (a : Fix Z n.pk) (b : Fix Z n.psi) (s : Fix Z (n.cm (symOps p.lt))) :
    Fix Z n.pk ∧ Fix Z n.psi ∧ Fix Z n.rcm := by
  obtain ⟨x, _, r⟩ := (c.ent k (Nat.le_refl _)).left _ (mem_wire.2 m)
  cases cm_rcm ((c.u _ _ _ _ (NR.cm (lt := p.lt) (lt' := p.lt) (a := n) (b := { n with rcm := x }) ⟨rfl, a, b, r⟩).c2 s).1 rfl)
  exact ⟨a, b, r⟩
theorem Sx.owed {b : Blk Term} {s : Doc Term} (w : (dBlk b).Cl (· ∈ (Criterion.ent p k).words)) (ws : s.Cl (· ∈ (Criterion.ent p k).words))
    (o : ∃ l : List (Note Term), s = .bag (l.map dNote) ∧ ∀ n ∈ l, n ∈ LedgerRules.owed (env p) p.w (b.flatten.map (·.1))) : s.Cl (Fix Z) := by
  obtain ⟨l, rfl, o⟩ := o
  refine cl_map.2 fun n m => AccountWord.cl_note.2 ?_
  have rc := (AccountWord.cl_note.1 (cl_map.1 ws n m)).2.2
  obtain ⟨_, my, o⟩ := List.mem_flatMap.1 (o n m)
  obtain ⟨y, my', rfl⟩ := List.mem_map.1 my
  obtain ⟨o, hs⟩ := List.mem_filter.1 o
  obtain ⟨r, _, pl, sh, e⟩ : ∃ r z pl, Shut p r z pl ∧ (hd p y.1).txid = pl.q.hd.m (symOps p.lt) P :=
    Classical.byContradiction fun x => by rw [c.F.free _ fun r z pl s e => x ⟨r, z, pl, s, e⟩] at o; cases o
  obtain ⟨f, x, i, j, v, k1, an, li, pa, ve⟩ := c.T.tree (k + 1) r _ pl sh (tree_eq e ▸ c2_tree (lt := p.lt) (lt' := p.lt) ChainCircuits.DomainTagNumber.ta
    (lr_diag.2 fun a q => c.T.know (k + 1) k a (.inl ⟨Nat.lt_succ_self _, cl_txs w y my' a q⟩)))
  obtain ⟨z, _, _, n0, _, u, sh', ch, _, pk, _⟩ := c.F.ver _ _ _ _ _ _ ve
  obtain ⟨d, rfl, rfl, h⟩ := c.F.has sh'
  cases (sh.eq sh').2
  have bd := AccountWord.cl_body.1 (AccountWord.cl_pack.1 (pk ▸ c.pack (by omega) pa u) _ (.head _)).1
  obtain ⟨kb, born⟩ : ∃ kb, Born p kb r := let ⟨_, q⟩ := h.ev.1; let ⟨kb, q⟩ := List.mem_iff_getElem?.1 q; ⟨kb, _, _, _, _, _, _, _, _, _, _, _, _, _, q⟩
  have t1 := c.M.time kb r k1 born (.inl ⟨_, _, _, _, ve⟩)
  have t2 : k1 < i := ver_lt c.F pa ve
  have key : ∀ n, (ChgOf p r n ∨ ∃ t, OutAt p r t n) → (acct p n.pk).isNone = true → Fix Z n.pk := fun n a q =>
    c.inp kb (by omega) _ (c.M.hk kb r n born a (Option.isNone_iff_eq_none.1 q))
  obtain ⟨_, _, s1, mc⟩ := id ch; cases (s1.eq sh').2
  rw [h.made _ n0 e mc] at o
  rcases List.mem_append.1 o with o | o
  · obtain ⟨a, q, rfl⟩ := List.mem_map.1 o
    obtain ⟨q1, q2⟩ := List.mem_filter.1 q
    obtain ⟨t, q1⟩ := List.mem_iff_getElem?.1 q1
    have ou : OutAt p r t a.1.nt := ⟨_, _, _, _, sh', q1, by simpa using q2, rfl⟩
    have := bd.2.2 _ (List.mem_of_getElem? (h.pair (m := n0) (f := f) (e := x) ou))
    exact c.seal rc (key _ (.inr ⟨t, ou⟩) ((c.F.hostile _ ⟨r, .inr ⟨t, ou⟩⟩ 0).2 ▸ hs)) this.2 this.1
  · cases List.mem_singleton.1 o
    exact c.seal (n := atFee n0 f) rc (key n0 (.inl ch) ((c.F.hostile _ ⟨r, .inl ch⟩ _).1 ▸ hs))
      ((AccountWord.cl_hd.1 bd.1).2.1 _ (List.mem_of_getElem? (h.chgIs ch).2.2)) bd.2.1
theorem Sx.pin {e} (h : p.x[k]? = some e) (fl : ∀ i, e = .reveal (.note (.got i)) ∨ (∃ a t ok, e = .credit a (.got i) t ok) → Flat (Criterion.ent p k)) :
    (Criterion.ent p k).Cl (Fix Z) := by
  have ow' : ∀ a ∈ ow (Criterion.ent p k), Fix Z a := by
    have := pr_ow (c.ent k (Nat.le_refl _)); rw [ow_wire, ow_wire] at this; exact (lr_diag (Q := C2 Z)).1 this
  have flat : Flat (Criterion.ent p k) → (Criterion.ent p k).Cl (Fix Z) := fun f a m => ow' a (ow_Flat f ▸ m)
  have x := c.M.owed k e h
  have self : (Criterion.ent p k).Cl (· ∈ (Criterion.ent p k).words) := fun _ => id
  have i := c.inp k (Nat.le_refl _)
  cases e with
  | send v rs =>
    simp only [EntIs] at x
    split at x
    · split at x
      · rw [x]; exact cl_cons.2 ⟨cl_roles, cl_n⟩
      · rename_i s _ y u
        obtain ⟨t, o, x⟩ := x
        have a := (cl_cons.1 (cl_cons.1 (cl_cons.1 (x ▸ self : Doc.Cl _ (.cons _ _))).2).2).2
        have b := c.owed (b := [y.pack.1]) (cl_cons.2 ⟨x ▸ (cl_pp.1 (cl_cons.1 a).1).1, cl_nil⟩) (x ▸ (cl_cons.1 (cl_cons.1 a).2).1) o
        rw [x] at ow' ⊢
        exact cl_cons.2 ⟨cl_roles, cl_cons.2 ⟨cl_n, cl_cons.2 ⟨cl_w.2 (ow' _ (List.mem_append_right _ (.head _))),
          cl_cons.2 ⟨(c.packP (Nat.le_refl _) (.inl ⟨_, h, s, rfl⟩) u).2 ⟨_, h, s⟩, cl_cons.2 ⟨b, cl_nil⟩⟩⟩⟩⟩
    · exact x ▸ cl_nil
  | block _ _ _ vs _ hon ok =>
    cases hon
    · obtain ⟨b, _, m, x⟩ := x
      rw [inp_at m] at i
      have g : (dBlk b).Cl (Fix Z) := (cl_cons.1 (cl_cons.1 (cl_cons.1 i).2).2).1
      split at x
      · obtain ⟨t, o, x⟩ := x
        have a := (cl_cons.1 (cl_cons.1 (x ▸ self : Doc.Cl _ (.cons _ _))).2).2
        have b := c.owed (x ▸ (cl_cons.1 a).1) (x ▸ (cl_cons.1 (cl_cons.1 a).2).1) o
        exact x ▸ cl_cons.2 ⟨cl_n, cl_cons.2 ⟨cl_nil, cl_cons.2 ⟨g, cl_cons.2 ⟨b, cl_nil⟩⟩⟩⟩
      · exact x ▸ cl_cons.2 ⟨cl_n, cl_cons.2 ⟨g, cl_nil⟩⟩
    · cases (plain_ev c.g (List.mem_of_getElem? h) :)
      obtain ⟨ks, t, w, o, x⟩ := x
      have a := (cl_cons.1 (cl_cons.1 (x ▸ self : Doc.Cl _ (.cons _ _))).2).2
      have b := c.owed (x ▸ (cl_cons.1 a).1) (x ▸ (cl_cons.1 (cl_cons.1 a).2).1) o
      rw [x] at ow' ⊢
      refine cl_cons.2 ⟨cl_n, cl_cons.2 ⟨fun a m => ow' a (List.mem_append_right _ (List.mem_append_left _
          (by rw [ow_Flat (by exact flat_dl (fun _ => by exact trivial) ks)]; exact m))),
        cl_cons.2 ⟨cl_map.2 fun _ m0 => ?_, cl_cons.2 ⟨b, cl_nil⟩⟩⟩⟩
      obtain ⟨y, m, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 m0)
      obtain ⟨j, m⟩ := List.mem_iff_getElem?.1 m
      have w := mapM_at w
      have s := List.getElem?_eq_getElem (w.1 ▸ (List.getElem?_eq_some_iff.1 m).1 : j < vs.length)
      exact c.pack (Nat.le_refl _) (.inr ⟨_, _, _, _, _, h, s⟩) (w.2 j _ y s m)
  | offer =>
    obtain ⟨_, _, _, m, _, x⟩ := x
    rw [inp_at m] at i; rw [x] at ow' ⊢
    exact cl_cons.2 ⟨cl_w.2 (ow' _ (.head _)), (cl_cons.1 (cl_cons.1 i).2).1⟩
  | deliver => obtain ⟨_, _, x⟩ := x; exact flat (x ▸ flat_note _)
  | absorb _ _ _ hon =>
    cases hon
    · obtain ⟨_, _, _, _, _, x⟩ := x; exact flat (x ▸ flat_dl flat_fact _)
    · exact x ▸ cl_nil
  | credit _ n => cases n with
    | got => exact flat (fl _ (.inr ⟨_, _, _, rfl⟩))
    | _ => exact x ▸ cl_nil
  | ask =>
    simp only [EntIs] at x; rw [x]; split
    · exact cl_cons.2 ⟨cl_roles, cl_map.2 fun _ _ => cl_n⟩
    · exact cl_nil
  | reveal y => cases y with
    | pk => obtain ⟨_, _, x, _⟩ := x; exact flat (x ▸ trivial)
    | note n => cases n with
      | got => exact flat (fl _ (.inl rfl))
      | out r j => exact flat (by rw [x.2]; cases noteAt p.w (.out r j); trivial; exact flat_note _)
      | chg => exact x ▸ cl_nil
    | _ => exact x ▸ cl_nil
  | _ => exact x ▸ cl_nil
end DevicePrivacy.LedgerRules.Criterion.RigidEntries
