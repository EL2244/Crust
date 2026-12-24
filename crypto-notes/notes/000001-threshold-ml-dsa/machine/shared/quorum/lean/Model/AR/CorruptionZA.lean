import Model.AR.FaceX
/-! Labels at a corruption. -/
namespace E2E.AR.Fz
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.AK
variable {K : Kem1} {α : Type} {p : α → Prop}

theorem some_iff {X Z : Type} [DecidableEq X] {τ : Table X Z} {a : X} : (look τ a).isSome ↔ ∃ v, (a, v) ∈ τ := by
  induction τ with
  | nil => simp [look]
  | cons e τ ih =>
    obtain ⟨b, v⟩ := e
    by_cases c : b = a
    · subst c; simp only [look, if_true, Option.isSome_some, true_iff]; exact ⟨v, List.mem_cons_self⟩
    · simp only [look, if_neg c, ih, List.mem_cons, Prod.mk.injEq, Ne.symm c, false_and, false_or]
theorem mem_of {X Z : Type} [DecidableEq X] {τ : Table X Z} {a : X} {v : Z} (h : look τ a = some v) : (a, v) ∈ τ := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨b, u⟩ := e
    simp only [look] at h; split at h
    · next c => cases h; exact c ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
/-- T makes no call, and its results have p. -/
def Coins (p : α → Prop) : XP K α → Prop
  | .ret x => p x
  | .ask .. => False
  | .coin d k => ∀ b, d.Supp b → Coins p (k b)
def Kept (t t' : Table (Slot K) Big) : Prop := ∀ j z, look t j = some z → look t' j = some z
theorem coins_own {l : List (Slot K)} {s : AK.LSt K} {f : AK.LSt K → Bytes → XP K α}
    (h : ∀ t v, Kept s.t t → Coins p (f { s with t := t } v)) : Coins p (AK.ownAll l s f) := by
  induction l generalizing s f with
  | nil => exact h s.t _ fun _ _ e => e
  | cons j l ih =>
    intro r hr
    refine ih fun t v k => h t _ fun a z e => k a z ?_
    unfold lazy at hr; split at hr
    · rw [supp_pure hr]; exact e
    · next n =>
      obtain ⟨y, _, rfl⟩ := supp_map hr
      have : j ≠ a := fun c => by rw [c, e] at n; cases n
      simp only [look, if_neg this, e]
theorem hot_same {a b : NSt K} (e1 : a.corrupted = b.corrupted) (e2 : a.opn = b.opn) : ∀ n, a.Hot n ↔ b.Hot n
  | .hedge _ => by simp only [NSt.Hot, e1]
  | .der n _ => hot_same e1 e2 n
  | .pair .. => by simp only [NSt.Hot, NSt.Shut, e2]
  | .val _ | .base _ | .vk .. => Iff.rfl
structure Given (l : List (KN K)) (s : AK.LSt K) (lab : List (KN K × Bytes)) (t : Table (Slot K) Big) : Prop where
  kept : Kept s.t t
  old : s.n.lab ⊆ lab
  new : ∀ e ∈ lab, e ∈ s.n.lab ∨ (e.1 ∈ l ∧ s.n.Hot e.1)
  all : ∀ n ∈ l, s.n.Hot n → (look lab n).isSome
theorem coins_label {l : List (KN K)} {s : AK.LSt K} {f : AK.LSt K → XP K α}
    (h : ∀ lab t, Given l s lab t → Coins p (f { s with n := { s.n with lab := lab }, t := t })) : Coins p (labelL l s f) := by
  induction l generalizing s with
  | nil => exact h s.n.lab s.t ⟨fun _ _ e => e, fun _ e => e, fun _ => .inl, nofun⟩
  | cons n l ih =>
    unfold labelL; split
    · next c =>
      refine coins_own fun t v k => ih fun lab t' g => h lab t' ⟨fun j z e => g.kept j z (k j z e),
        fun _ e => g.old (List.mem_cons_of_mem _ e), fun e m => ?_, fun u m y => ?_⟩
      · rcases g.new e m with y | y
        · exact (List.mem_cons.1 y).symm.imp_right fun y : e = (n, v) => by rw [y]; exact ⟨List.mem_cons_self, c.1⟩
        · exact .inr ⟨List.mem_cons_of_mem _ y.1, (hot_same (by rfl) (by rfl) _).1 y.2⟩
      · rcases List.mem_cons.1 m with rfl | m
        · exact some_iff.2 ⟨v, g.old List.mem_cons_self⟩
        · exact g.all u m ((hot_same (by rfl) (by rfl) _).1 y)
    · next c =>
      refine ih fun lab t g => h lab t ⟨g.kept, g.old, fun e m => (g.new e m).imp_right fun y => ⟨List.mem_cons_of_mem _ y.1, y.2⟩,
        fun u m y => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · obtain ⟨v, e⟩ := some_iff.1 (Option.isSome_iff_ne_none.2 fun e => c ⟨y, e⟩)
        exact some_iff.2 ⟨v, g.old e⟩
      · exact g.all u m y

variable {x y : SB K}
theorem under_up (f : ∀ q ∈ x.2.L.n.corrupted, q ∈ y.2.L.n.corrupted) : ∀ {n}, AR.Under x n → AR.Under y n
  | .hedge _, h => f _ h
  | .der n _, h => under_up f (n := n) h
theorem hot_up (f : ∀ q ∈ x.2.L.n.corrupted, q ∈ y.2.L.n.corrupted) (o : ∀ m, (look x.2.L.n.opn m).isSome → (look y.2.L.n.opn m).isSome) :
    ∀ {n}, Hot x n → Hot y n
  | .val _, _ => trivial
  | .hedge _, h => f _ h
  | .der n _, h => hot_up f o (n := n) h
  | .pair .., h => ⟨h.1.imp_right fun ⟨m, a, b⟩ => ⟨m, a, o m b⟩, h.2.imp_right fun ⟨m, a, b⟩ => ⟨m, a, o m b⟩⟩
theorem under_of {q : Party} (f : q ∈ y.2.L.n.corrupted) : ∀ {n}, AK.Under q n → AR.Under y n
  | .hedge _, h => by cases h; exact f
  | .der n _, h => under_of f (n := n) h
theorem hot_tree : ∀ {n}, y.2.L.n.Hot n → SB.isTree n → Hot y n ∧ isPair n = false
  | .hedge _, h, _ => ⟨h, rfl⟩
  | .der n _, h, t => ⟨(hot_tree (n := n) h t.1).1, rfl⟩
theorem hotB_iff {a : KN K} (l : Leaf y a) : HotB y a ↔ ¬ y.2.L.n.Shut a := by
  rcases l with l | ⟨m, rfl, -⟩
  · exact ⟨fun _ ⟨_, e, _⟩ => (by subst e; cases l), fun _ => .inl l⟩
  · refine ⟨fun h ⟨_, e, n⟩ => ?_, fun h => .inr ⟨m, rfl, Option.isSome_iff_ne_none.2 fun n => h ⟨m, rfl, n⟩⟩⟩
    cases e; rcases h with h | ⟨_, e, h⟩
    · cases h
    · cases e; rw [n] at h; cases h
/-- The names by handle. -/
noncomputable def byHandle (x : SB K) : List (KN K) :=
  ((x.1.names.map fun n => if SB.isTree n then n else .val []).zipIdx.map fun u => (look x.2.L.mk' u.2).getD u.1)
theorem mem_byHandle {n : KN K} : n ∈ byHandle x ↔ ∃ h, h < x.1.names.length ∧
    n = (look x.2.L.mk' h).getD (if SB.isTree (x.1.name h) then x.1.name h else .val []) := by
  unfold byHandle ISt.name
  simp only [List.mem_map, List.mem_zipIdx_iff_getElem?, List.getElem?_map, Prod.exists, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, h, ⟨u, e, rfl⟩, rfl⟩
    exact ⟨h, (List.getElem?_eq_some_iff.1 e).1, by rw [List.getD_eq_getElem?_getD, e]; rfl⟩
  · rintro ⟨h, l, rfl⟩
    exact ⟨_, h, ⟨_, List.getElem?_eq_getElem l, rfl⟩, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l]; rfl⟩
/-- The labels once the keys of q have opened. -/
noncomputable def opened (x : SB K) (q : Party) : AK.LSt K :=
  let s := x.2.L
  let o := s.n.made.filter fun u => look s.n.opn u.2.2 = none ∧ (u.1 = q ∨ ∃ y ∈ s.n.encs, AK.Under q y.1.1.1 ∧ y.2.1 = u.2.1)
  { s with n := { s.n with corrupted := q :: s.n.corrupted, opn := (o.filterMap fun u => (x.2.log.find? (·.ct = u.2.1)).map (u.2.2, ·)) ++ s.n.opn } }
theorem out_of (so : Sound x) {q lab t} (g : Given (.hedge q :: byHandle x) (opened x q) lab t) :
    CorruptionOut q x (setL x { opened x q with n := { (opened x q).n with lab := lab }, t := t }) := by
  generalize ey : setL x { opened x q with n := { (opened x q).n with lab := lab }, t := t } = y
  have L := so.lab
  have fq : q ∈ y.2.L.n.corrupted := ey ▸ List.mem_cons_self
  have ff : ∀ r ∈ x.2.L.n.corrupted, r ∈ y.2.L.n.corrupted := fun r m => ey ▸ List.mem_cons_of_mem _ m
  have oo : ∀ m, (look x.2.L.n.opn m).isSome → (look y.2.L.n.opn m).isSome := fun m h =>
    ey ▸ some_iff.2 ((some_iff.1 h).imp fun _ e => List.mem_append_right _ e)
  have hh : ∀ n, (opened x q).n.Hot n ↔ y.2.L.n.Hot n := hot_same (ey ▸ rfl) (ey ▸ rfl)
  have op : ∀ {r ct m}, (r, ct, KN.base m) ∈ x.1.made → (r = q ∨ ∃ w ∈ x.2.L.n.encs, AK.Under q w.1.1.1 ∧ w.2.1 = ct) →
      (look y.2.L.n.opn m).isSome := fun {r ct m} e c => by
    cases z : look x.2.L.n.opn m with
    | some _ => exact oo m (by rw [z]; rfl)
    | none =>
      obtain ⟨u, a, b⟩ := L.log _ e
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨u, a, decide_eq_true b⟩ : (x.2.log.find? (·.ct = ct)).isSome)
      obtain ⟨v, d, d'⟩ := List.mem_map.1 (L.made ▸ e)
      cases d'
      exact ey ▸ some_iff.2 ⟨w, List.mem_append_left _ (List.mem_filterMap.2 ⟨v, List.mem_filter.2 ⟨d, decide_eq_true ⟨z, c⟩⟩, by rw [hw]; rfl⟩)⟩
  have up := fun n => hot_up (n := n) ff oo
  subst ey
  refine ⟨rfl, ⟨⟨so.inj, so.seen, so.nonce, so.made, so.made_inj, so.kem, so.enc, so.encTo, so.opened, so.own, so.due, so.cls, so.tagop,
    so.sent, so.hsec⟩, { L with memo := fun n h m e => ?_, lab := fun e m => ?_, hot := fun h n e a b => ?_, opn := fun m h => ?_
                                tos := fun k i j e v h => ?_ }⟩,
    ⟨ff, fun r m => (List.mem_cons.1 m).symm, fun _ => fq⟩, oo, fun _ k i j r ct m e c => op (so.enc _ _ _ _ _ e).1
      (c.imp_right fun c => ⟨_, mem_of (L.encs _ _ _ _ _ e).2, c, rfl⟩), fun _ _ _ e => op e (.inl rfl)⟩
  · exact ⟨(L.memo n h m e).1, (L.memo n h m e).2.imp_right fun a => ⟨up _ a.1, a.2.imp_right fun b =>
      ⟨b.1, some_iff.2 ((some_iff.1 b.2).imp fun _ z => g.old z)⟩⟩⟩
  · rcases g.new e m with a | ⟨a, b⟩
    · exact ⟨up _ (L.lab e a).1, (L.lab e a).2⟩
    rcases List.mem_cons.1 a with a | a
    · exact ⟨a ▸ fq, .inl ⟨q, a⟩⟩
    obtain ⟨h, l, a⟩ := mem_byHandle.1 a
    replace b := (hh _).1 b
    generalize e.1 = n at a b
    cases z : look x.2.L.mk' h with
    | some u =>
      rw [z, Option.getD_some] at a; subst a
      have f := (L.fits h n z).2
      cases n with
      | pair => exact ⟨⟨(hotB_iff (by exact f.2.1)).2 b.1, (hotB_iff (by exact f.2.2.1)).2 b.2⟩, .inr ⟨h, l, z⟩⟩
      | hedge => exact f.1.elim nofun fun ⟨_, e, _⟩ => nomatch e
      | der => exact f.1.elim nofun fun ⟨_, e, _⟩ => nomatch e
      | _ => exact b.elim
    | none =>
      rw [z, Option.getD_none] at a
      split at a
      · next tr =>
        subst a
        exact ⟨(hot_tree b tr).1, .inr ⟨h, l, by rw [(hot_tree b tr).2]; exact ⟨rfl, tr⟩⟩⟩
      · subst a; exact b.elim
  · have f := L.fits h n e
    refine g.all n (List.mem_cons_of_mem _ (mem_byHandle.2 ⟨h, f.1, by rw [show look x.2.L.mk' h = some n from e]; rfl⟩)) ((hh n).2 ?_)
    cases n <;> first | cases a | skip
    exact ⟨(hotB_iff (by exact f.2.2.1)).1 b.1, (hotB_iff (by exact f.2.2.2.1)).1 b.2⟩
  · obtain ⟨v, a⟩ := some_iff.1 h
    rcases List.mem_append.1 a with a | a
    · obtain ⟨u, b, c⟩ := List.mem_filterMap.1 a
      obtain ⟨_, -, c⟩ := Option.map_eq_some_iff.1 c
      cases c
      obtain ⟨b, d⟩ := List.mem_filter.1 b
      have b' : (u.1, u.2.1, KN.base u.2.2) ∈ x.1.made := L.made ▸ List.mem_map_of_mem b
      obtain ⟨_, l, e⟩ := so.made _ b'
      cases e
      refine ⟨l, fun k i j r ct e => ?_⟩
      have s := so.made_inj _ (so.enc _ _ _ _ _ e).1 _ b' (.inr rfl)
      rcases (of_decide_eq_true d).2 with d | ⟨w, m, d, d'⟩
      · exact .inl ((congrArg (·.1) s).trans d ▸ fq)
      · have := (so.enc _ _ _ _ _ e).2 _ _ _ _ _ (L.back w m) ((congrArg (·.2.1) s).trans d'.symm)
        exact .inr (under_of fq ((congrArg (·.1.1) this).symm ▸ d))
    · have b := L.opn m (some_iff.2 ⟨v, a⟩)
      exact ⟨b.1, fun k i j r ct e => (b.2 k i j r ct e).imp (ff r) (under_up ff)⟩
  · obtain ⟨z, a, b⟩ := L.tos k i j e v h
    exact ⟨z, g.kept _ _ a, b⟩

end E2E.AR.Fz
