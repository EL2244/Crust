import LedgerRules.OrderKeepingRelation
import DevicePrivacy.LedgerRules.TxidOrderDevice
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Documents of bodies, notes and packs, related place by place. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits
variable {α β : Type} {Q Q' : Term → Term → Prop}
def LR (Q : α → β → Prop) (l : List α) (l' : List β) : Prop := l.length = l'.length ∧ ∀ (k : Nat) a b, l[k]? = some a → l'[k]? = some b → Q a b
theorem LR.get {Q : α → β → Prop} {l l'} (h : LR Q l l') {k : Nat} {a} (e : l[k]? = some a) : ∃ b, l'[k]? = some b ∧ Q a b :=
  have := List.getElem?_eq_getElem (h.1 ▸ (List.getElem?_eq_some_iff.1 e).1 : k < l'.length); ⟨_, this, h.2 k a _ e this⟩
theorem LR.mono {Q Q' : α → β → Prop} {l l'} (h : LR Q l l') (m : ∀ a ∈ l, ∀ b ∈ l', Q a b → Q' a b) : LR Q' l l' :=
  ⟨h.1, fun k a b u v => m a (List.mem_of_getElem? u) b (List.mem_of_getElem? v) (h.2 k a b u v)⟩
theorem lr_cons {Q : α → β → Prop} {a b l l'} : LR Q (a :: l) (b :: l') ↔ Q a b ∧ LR Q l l' :=
  ⟨fun h => ⟨h.2 0 a b rfl rfl, Nat.succ.inj h.1, fun k => h.2 (k + 1)⟩, fun h => ⟨congrArg (· + 1) h.2.1, fun k c d u v => by
    cases k with
    | zero => cases u; cases v; exact h.1
    | succ k => exact h.2.2 k c d u v⟩⟩
theorem lr_nil {Q : α → β → Prop} : LR Q [] [] := ⟨rfl, nofun⟩
theorem LR.ind {Q : α → β → Prop} {M : List α → List β → Prop} (z : M [] []) (s : ∀ a b l l', Q a b → LR Q l l' → M l l' → M (a :: l) (b :: l')) :
    ∀ {l l'}, LR Q l l' → M l l'
  | [], [], _ => z | [], _ :: _, h => nomatch h.1 | _ :: _, [], h => nomatch h.1
  | a :: l, b :: l', h => s a b l l' (lr_cons.1 h).1 (lr_cons.1 h).2 (LR.ind z s (lr_cons.1 h).2)
theorem LR.app {Q : α → β → Prop} {l l' m m'} (h : LR Q l l') (g : LR Q m m') : LR Q (l ++ m) (l' ++ m') :=
  h.ind (M := fun l l' => LR Q (l ++ m) (l' ++ m')) g fun _ _ _ _ a _ i => lr_cons.2 ⟨a, i⟩
theorem LR.map {γ δ} {Q : α → β → Prop} {S : γ → δ → Prop} {f g l l'} (h : LR Q l l') (m : ∀ a b, Q a b → S (f a) (g b)) : LR S (l.map f) (l'.map g) :=
  h.ind (M := fun l l' => LR S (l.map f) (l'.map g)) lr_nil fun _ _ _ _ a _ i => lr_cons.2 ⟨m _ _ a, i⟩
theorem LR.flatMap {γ δ} {Q : α → β → Prop} {S : γ → δ → Prop} {f g l l'} (h : LR Q l l') (m : ∀ a b, Q a b → LR S (f a) (g b)) :
    LR S (l.flatMap f) (l'.flatMap g) :=
  h.ind (M := fun l l' => LR S (l.flatMap f) (l'.flatMap g)) lr_nil fun _ _ _ _ a _ i => (m _ _ a).app i
theorem LR.filterMap {γ δ} {Q : α → β → Prop} {S : γ → δ → Prop} {f : α → Option γ} {g : β → Option δ} {l l'} (h : LR Q l l')
    (m : ∀ a b, Q a b → LR S (f a).toList (g b).toList) : LR S (l.filterMap f) (l'.filterMap g) :=
  h.ind (M := fun l l' => LR S (l.filterMap f) (l'.filterMap g)) lr_nil fun a b _ _ r _ i => by
    have := (m a b r).app i
    simp only [List.filterMap_cons]; cases e : f a <;> cases e' : g b <;> simpa [e, e'] using this
theorem LR.cut {Q : α → β → Prop} {l l'} (h : LR Q l l') : ∀ k, LR Q (l.take k) (l'.take k) ∧ LR Q (l.drop k) (l'.drop k) :=
  h.ind (M := fun l l' => ∀ k, LR Q (l.take k) (l'.take k) ∧ LR Q (l.drop k) (l'.drop k)) (fun k => by simp [lr_nil])
    fun _ _ _ _ r t i k => by
      cases k with
      | zero => exact ⟨lr_nil, lr_cons.2 ⟨r, t⟩⟩
      | succ k => exact ⟨lr_cons.2 ⟨r, (i k).1⟩, (i k).2⟩
theorem pr_cons {a b a' b' : Doc Term} : PR Q (.cons a b) (.cons a' b') ↔ PR Q a a' ∧ PR Q b b' :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .cons h.1 h.2⟩
theorem pr_n {a b} : PR Q (.n a) (.n b) ↔ a = b := ⟨fun h => by cases h; rfl, fun h => h ▸ .n _⟩
theorem pr_w {a b} : PR Q (.w a) (.w b) ↔ Q a b := ⟨fun h => by cases h; assumption, .w⟩
theorem pr_set {a b} : PR Q (.set a) (.set b) ↔ PR Q a b := ⟨fun h => by cases h; assumption, .set⟩
theorem pr_nil : PR Q .nil .nil ↔ True := iff_true_intro .nil
theorem pr_dl {f : α → Doc Term} {g : β → Doc Term} : ∀ {l l'}, PR Q (dl f l) (dl g l') ↔ LR (fun a b => PR Q (f a) (g b)) l l'
  | [], [] => ⟨fun _ => lr_nil, fun _ => .nil⟩
  | [], _ :: _ => ⟨nofun, fun h => nomatch h.1⟩ | _ :: _, [] => ⟨nofun, fun h => nomatch h.1⟩
  | _ :: _, _ :: _ => pr_cons.trans ((and_congr_right' pr_dl).trans (lr_cons (Q := fun a b => PR Q (f a) (g b))).symm)
theorem pr_ws {l l'} : PR Q (.ws l) (.ws l') ↔ LR Q l l' := (pr_dl (f := .w) (g := .w)).trans (by simp only [pr_w])
theorem dp_dl {f : α → Doc Term} {g : β → Doc Term} {l l'} (h : LR (fun a b => DP Q (f a) (g b)) l l') : DP Q (dl f l) (dl g l') :=
  h.ind (M := fun l l' => DP Q (dl f l) (dl g l')) .nil fun _ _ _ _ a _ i => .cons a i
theorem dp_bag {f : α → Doc Term} {g : β → Doc Term} {l l'} (h : LR (fun a b => DP Q (f a) (g b)) l l') : DP Q (.bag (l.map f)) (.bag (l'.map g)) :=
  .set (dp_dl h) (.refl _)
/-- no set inside -/
def Flat : Doc Term → Prop | .cons a b => Flat a ∧ Flat b | .set _ => False | _ => True
theorem Flat.wire {lt} : ∀ {d}, Flat d → d.wire lt = d
  | .cons _ _, h => by rw [Doc.wire, h.1.wire, h.2.wire] | .w _, _ | .n _, _ | .nil, _ => rfl
theorem PR.dp {d d'} (h : PR Q d d') : Flat d → DP Q d d' := by
  induction h with
  | w r => exact fun _ => .w r | n => exact fun _ => .n _ | nil => exact fun _ => .nil
  | cons _ _ i j => exact fun f => .cons (i f.1) (j f.2) | set => exact nofun
theorem flat_dl {f : α → Doc Term} (h : ∀ a, Flat (f a)) : ∀ l, Flat (dl f l) | [] => trivial | a :: l => ⟨h a, flat_dl h l⟩
theorem flat_ws (l) : Flat (.ws l) := flat_dl (f := .w) (fun _ => trivial) l
theorem flat_note (n) : Flat (dNote n) := ⟨trivial, flat_ws _⟩
theorem flat_dEnt (y) : Flat (dEnt y) := ⟨⟨⟨flat_dl (f := dn) (fun _ => trivial) _, trivial, trivial, flat_ws _, flat_ws _, trivial⟩,
  trivial, trivial, trivial, flat_dl (fun _ => flat_ws _) _, trivial⟩, trivial, trivial, trivial⟩
theorem flat_fact : ∀ f, Flat (dFact f)
  | .v _ => ⟨trivial, flat_ws _, flat_dl (f := db) (fun _ => trivial) _, flat_dl (f := dn) (fun _ => trivial) _, flat_dl (fun _ => by exact ⟨trivial, flat_ws _⟩) _, trivial⟩
  | .s _ => ⟨trivial, flat_ws _, trivial, trivial⟩ | .d .. => ⟨trivial, trivial, flat_ws _, trivial⟩
theorem wire_one {lt} (y : Body Term × Nat × Term) : (dPack [y]).wire lt = dPack [y] := by
  simp [dPack, Doc.bag, Doc.list, Doc.wire, (flat_dEnt y).wire, Doc.toList, Doc.sortOn]
theorem dn_inj {a b : U} : PR Q (dn a) (dn b) ↔ a = b := by simp [dn, pr_n, Int.natCast_inj, UInt64.toNat_inj]
def NR (Q : Term → Term → Prop) (a b : Note Term) : Prop := a.v = b.v ∧ Q a.pk b.pk ∧ Q a.psi b.psi ∧ Q a.rcm b.rcm
theorem pr_note {a b} : PR Q (dNote a) (dNote b) ↔ NR Q a b := by simp [dNote, NR, pr_cons, dn_inj, pr_ws, lr_cons, lr_nil]
structure HR (Q : Term → Term → Prop) (a b : Hd Term) : Prop where
  num : a.n = b.n ∧ a.vbal = b.vbal ∧ a.branch = b.branch ∧ a.till = b.till ∧ a.coin = b.coin
  lane : Q a.lane b.lane
  As : LR Q a.As b.As
  memo : LR Q a.memo b.memo
structure ER (Q : Term → Term → Prop) (a b : Body Term × Nat × Term) : Prop where
  hd : HR Q a.1.toHd b.1.toHd
  num : a.1.x = b.1.x ∧ a.1.fee = b.1.fee ∧ a.2.1 = b.2.1
  cmF : Q a.1.cmF b.1.cmF
  pairs : LR (fun g h => Q g.1 h.1 ∧ Q g.2 h.2) a.1.pairs b.1.pairs
  anc : Q a.2.2 b.2.2
theorem pr_ent {a b} : PR Q (dEnt a) (dEnt b) ↔ ER Q a b := by
  simp only [dEnt, dBody, dHd, Doc.list, pr_cons, pr_dl, pr_ws, pr_w, pr_n, pr_nil, dn_inj, lr_cons, lr_nil, and_true, Int.natCast_inj]
  exact ⟨fun ⟨⟨⟨⟨a, b, c, d⟩, e, f, g, h⟩, i, j, k, l⟩, m, n⟩ => ⟨⟨⟨a, b, c, d, e⟩, f, g, h⟩, ⟨i, j, m⟩, k, l, n⟩,
    fun ⟨⟨⟨a, b, c, d, e⟩, f, g, h⟩, ⟨i, j, m⟩, k, l, n⟩ => ⟨⟨⟨⟨a, b, c, d⟩, e, f, g, h⟩, i, j, k, l⟩, m, n⟩⟩
theorem pr_pack {a b : Pack Term} : PR Q (dPack a) (dPack b) ↔ LR (ER Q) a b := pr_set.trans (pr_dl.trans (by simp only [pr_ent]))
theorem dp_pack {a b : Pack Term} (h : LR (ER Q) a b) : DP Q (dPack a) (dPack b) :=
  dp_bag (h.mono fun _ _ _ _ e => (pr_ent.2 e).dp (flat_dEnt _))
theorem pr_blk {a b : Blk Term} : PR Q (dl dPack a) (dl dPack b) ↔ LR (LR (ER Q)) a b := pr_dl.trans (by simp only [pr_pack])
theorem dp_blk {a b : Blk Term} (h : LR (LR (ER Q)) a b) : DP Q (dl dPack a) (dl dPack b) := dp_dl (h.mono fun _ _ _ _ => dp_pack)
theorem ER.mono {a b} (h : ER Q a b) (m : ∀ a b, Q a b → Q' a b) : ER Q' a b := pr_ent.1 ((pr_ent.2 h).mono fun a _ b _ => m a b)
variable {S : Term → Term → Prop}
theorem c2_H (t) {lt lt' l l'} (h : LR (C2 S) l l') : Built S ((symOps lt).H t l) ((symOps lt').H t l') :=
  .ofCl t (h.ind (M := fun l l' => Cl S true (.ofList l) (.ofList l')) .nil fun _ _ _ _ a _ i => .cons a i)
theorem NR.cm {lt lt' a b} (h : NR (C2 S) a b) : Built S (a.cm (symOps lt)) (b.cm (symOps lt')) :=
  c2_H (lt := lt) (lt' := lt') _ (lr_cons.2 ⟨(c2_H (lt := lt) (lt' := lt') _ (lr_cons.2 ⟨h.2.2.2, lr_cons.2 ⟨h.2.1, lr_nil⟩⟩)).c2, lr_cons.2 ⟨h.2.2.1, lr_cons.2 ⟨h.1 ▸ .num _, lr_nil⟩⟩⟩)
theorem c2_root {lt lt'} (t) : ∀ d {l l'}, LR (C2 S) l l' → C2 S (root (symOps lt) t d l) (root (symOps lt') t d l')
  | d, [], [], _ => by cases d <;> exact .num _
  | _, [], _ :: _, h => nomatch h.1 | _, _ :: _, [], h => nomatch h.1
  | 0, _ :: _, _ :: _, h => (lr_cons.1 h).1
  | d + 1, _ :: _, _ :: _, h => by
    rw [root, root]; exact (c2_H t (lr_cons.2 ⟨c2_root t d (h.cut _).1, lr_cons.2 ⟨c2_root t d (h.cut _).2, lr_nil⟩⟩)).c2
    all_goals exact nofun
theorem c2_tree {lt lt'} (t) {l l'} (h : LR (C2 S) l l') : C2 S (tree (symOps lt) t l) (tree (symOps lt') t l') := by
  unfold tree; rw [h.1]; exact c2_root t _ h
theorem lr_chunks {Q : α → β → Prop} (k) : ∀ c {l l'}, LR Q l l' → LR (LR Q) (chunks k c l) (chunks k c l')
  | 0, _, _, _ => lr_nil | c + 1, _, _, h => lr_cons.2 ⟨(h.cut k).1, lr_chunks k c (h.cut k).2⟩
theorem HR.m {lt lt'} {P : Par} {a b} (h : HR (C2 S) a b) : C2 S (a.m (symOps lt) P) (b.m (symOps lt') P) := by
  have u : ∀ c {x y}, C2 S x y → C2 S (u (val (symOps lt)) P c x) (u (val (symOps lt')) P c y) := fun c x y r => by
    unfold ChainCircuits.u; split; exact .num _; exact r
  obtain ⟨⟨e1, e2, e3, e4, e5⟩, l, s, m⟩ := h
  unfold Hd.m; rw [e1, e2, e3, e4, e5, s.1]
  refine (c2_H _ (lr_cons.2 ⟨.num _, lr_cons.2 ⟨m.1 ▸ .num _, lr_cons.2 ⟨u _ (.num _), lr_cons.2 ⟨u _ l, lr_cons.2 ⟨u _ ?_,
    lr_cons.2 ⟨c2_tree _ s, lr_nil⟩⟩⟩⟩⟩⟩)).c2
  unfold memoRoot; rw [m.1]; exact c2_tree _ ((lr_chunks _ _ m).map fun _ _ r => (c2_H _ r).c2)
end DevicePrivacy.LedgerRules.Criterion
