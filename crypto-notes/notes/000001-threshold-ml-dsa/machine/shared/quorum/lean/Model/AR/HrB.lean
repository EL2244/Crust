import Model.AR.Frame
import Model.AR.Box
import Model.AR.HrA
import Model.AR.JnH
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z : RW K} {α β : Type}

/-- Both sides give one answer, and the relation stays. -/
def Go (c : Cx) (s : RWorld K) (σ : Sh K) (T T' : BP K α) (x : SB K) (z : RW K) (P : α → SB K → Prop) : Prop :=
  Tri c No T (loc c.cd c.nk c.cm σ T') x z fun a y b v => b = a ∧ RInv c s y σ v ∧ Grow x y ∧ P a y
def Tame (q : BQ K) : Prop := Plain q ∧ DryOr (fun u => Dull (.val [], u)) q
namespace Go
variable {T T' : BP K α} {P Q : α → SB K → Prop}
theorem ret {a : α} (R : RInv c s x σ z) (h : P a x) : Go c s σ (.ret a) (.ret a) x z P := Tri.ret ⟨rfl, R, .refl x, h⟩
theorem mono (h : Go c s σ T T' x z P) (H : ∀ a y v, RInv c s y σ v → Grow x y → P a y → Q a y) : Go c s σ T T' x z Q :=
  Tri.mono h (fun a y _ v q => ⟨q.1, q.2.1, q.2.2.1, H a y v q.2.1 q.2.2.1 q.2.2.2⟩) fun _ _ d => d
theorem bind {k k' : α → BP K β} {S : β → SB K → Prop} (h : Go c s σ T T' x z P)
    (H : ∀ a y v, RInv c s y σ v → Grow x y → P a y → Go c s σ (k a) (k' a) y v S) : Go c s σ (T.bind k) (T'.bind k') x z S := by
  unfold Go; rw [loc_bind]
  refine Tri.bind (Tri.no h) fun a y b v q => ?_
  obtain ⟨rfl, R, g, p⟩ := q
  exact Tri.mono (H b y v R g p) (fun _ _ _ _ q => ⟨q.1, q.2.1, g.trans q.2.2.1, q.2.2.2⟩) fun _ _ d => d
theorem map {f : α → β} {S : β → SB K → Prop} (h : Go c s σ T T' x z P) (H : ∀ a y, P a y → S (f a) y) :
    Go c s σ (T.map f) (T'.map f) x z S := h.bind fun a y _ R _ p => ret R (H a y p)
theorem ite {p : Prop} [Decidable p] {V V' : BP K α} (h : p → Go c s σ T T' x z P) (h' : ¬ p → Go c s σ V V' x z P) :
    Go c s σ (if p then T else V) (if p then T' else V') x z P := by
  by_cases e : p
  · rw [if_pos e, if_pos e]; exact h e
  · rw [if_neg e, if_neg e]; exact h' e
theorem plain (R : RInv c s x σ z) (hT : AllQ Tame T) (hP : Post c T x P) : Go c s σ T T x z P :=
  ((Tri.loc (hT.mono fun _ q => q.1) R.inv.same R.inv.sound).post ((Post.newP (hT.mono fun _ q => q.2)).and hP)).mono
    (fun _ _ _ _ q => ⟨q.1.1, R.both q.1.2.1 (q.2.1.mono fun _ d => d), q.1.2.1.grow, q.2.2⟩) fun _ _ d => d
theorem hash (R : RInv c s x σ z) (q : PCall) : Go c s σ (hashP q) (hashP q) x z fun a y => Hs y q a :=
  plain R (.hashP ⟨rfl, .inl trivial⟩) (Post.hashP q)
theorem each {ε : Type} {f : ε → BP K α} {I : ε → α → SB K → Prop} (hI : ∀ e a y y', I e a y → Grow y y' → I e a y') (l : List ε)
    (R : RInv c s x σ z) (h : ∀ e ∈ l, ∀ y v, RInv c s y σ v → Grow x y → Go c s σ (f e) (f e) y v (I e)) :
    Go c s σ (each f l) (each f l) x z fun bs y => ∀ e ∈ l.zip bs, I e.1 e.2 y := by
  induction l generalizing x z with
  | nil => exact ret R fun _ h => nomatch h
  | cons e l ih =>
    refine (h e List.mem_cons_self x z R (.refl x)).bind fun a y v R' g p => ?_
    refine ((ih R' fun e he y' v' R'' g' => h e (List.mem_cons_of_mem _ he) y' v' R'' (g.trans g')).mono
      (Q := fun bs y' => I e a y' ∧ ∀ e ∈ l.zip bs, I e.1 e.2 y') fun _ _ _ _ g' q => ⟨hI _ _ _ _ p g', q⟩).map fun bs y' q u hu => ?_
    rcases List.mem_cons.1 hu with rfl | hu
    · exact q.1
    · exact q.2 u hu
theorem check (R : RInv c s x σ z) (h : Nat) {u : KCall K} (hu : u.isEcho = true) (t : Bytes) :
    Go c s σ (getBit (.check h u 32 t)) (getBit (.check h u 32 t)) x z fun a y =>
      (∃ v, seenAt y.1 (x.1.name h) u = some v ∧ a = decide (t = v.take 32)) ∧
      (a = true → isVal (x.1.name h) = false → (look x.1.priv (x.1.name h, u)).isSome) :=
  (Tri.check1 hu R.inv.same R.inv.sound).mono (fun _ _ _ _ q => ⟨q.1, R.both q.2.1 (.of_eq q.2.2.2.1 _), q.2.1.grow, q.2.2.2.2.2⟩) fun _ _ d => d
end Go

theorem tame_runHash (k : Nat) (rid : Y) (a b : Id) : AllQ Tame (runHash (K := K) k rid a b) :=
  (AllQ.getH ⟨rfl, .inl rfl⟩).bind fun _ => .getBig ⟨rfl, .inr ⟨trivial, _, _, rfl, nofun, nofun, nofun⟩⟩
theorem tame_view (k : Nat) (i j : Id) (a : Y) (w : Wt) (φ : Big → α) :
    AllQ Tame ((getH (K := K) (.derive k (.vtag j i a w))).bind fun d => (getBig (.eval d (.thash a j i))).map φ) :=
  (AllQ.getH ⟨rfl, .inl rfl⟩).bind fun _ => (AllQ.getBig ⟨rfl, .inr ⟨trivial, _, _, rfl, nofun, nofun, nofun⟩⟩).map _
theorem ans_opened (so : Sound x) {n : KN K} {v : Bytes} {u : KCall K} (h : look x.1.opened n = some v) (e : n.opens = u.kind)
    (ne : n.opens ≠ none) : ans x.1 (.val v) u = look x.1.priv (n, u) := by
  have m := bx_mem h
  cases o : x.1.owner v u with
  | none => exact absurd e (owner_none o _ m rfl ne)
  | some a =>
    obtain ⟨b1, _, b3⟩ := owner_some o
    have q := ((so.own _ m).2 ne).2 _ b1 rfl (b3.trans e.symm)
    cases q
    simp only [ans, gkey, o, Option.getD_some]; exact valAt_sec _ (owner_kind o).1 u
theorem Differs.grow {n : KN K} {st : Claim} (h : Differs x n st) (g : Grow x y) : Differs y n st := fun o => by
  obtain ⟨v, r⟩ := h o
  refine ⟨v, ?_⟩
  revert r; split <;> intro r
  · exact ⟨r.1, r.2.imp (fun ⟨u, a, b⟩ => ⟨u, g.priv _ _ a, g.ansv b⟩) fun ⟨a, b⟩ => ⟨g.mem a, g.priv _ _ b⟩⟩
  · exact ⟨r.1, g.early _ _ _ rfl o r.2⟩
  · exact ⟨r.1, g.priv _ _ r.2⟩
  · exact ⟨r.1, g.priv _ _ r.2⟩

/-- A hidden call under a key that the adversary can know. -/
theorem go_hot (R : RInv c s x σ z) {k : Nat} {u : KCall K} (hu : hid u = true) (ho : noOwn u = true) (h : Hot x (x.1.name k)) :
    Go c s σ (getBig (.eval k u)) (getBig (.eval k u)) x z fun a y => valAt y.1 (x.1.name k) u = some a := by
  have I := R.inv.toInv0
  refine (Tri.evalHot hu ho I.same I.sound fun q => I.hot_known q h).mono
    (fun a y b v ⟨e, sm, g, so, ey, ev, k1, k2, w, np⟩ => ⟨e, ?_, g, w⟩) fun _ _ d => d
  have hw : v.w = z.w := by rw [ev]
  have eo : y.1.opened = x.1.opened := by rw [ey]
  have M : Mono s x σ z s y σ v :=
    Mono.quiet (.refl s) g σ.w List.prefix_rfl [] (by rw [hw]) (by rw [hw]) (by rw [hw]) (fun _ q => by rw [ev]; exact q) k1
  refine ⟨⟨I.keepH M so sm (.refl I g) rfl rfl (by rw [hw]) (by rw [hw]) (by rw [hw]) (by rw [ev])
    (fun a q => (k2 a q).imp_right fun q => .inr (by rw [q]; exact h.grow g)) (known_same I.ground M (.inl rfl)) (fun _ q => .inl q)
    (seals_keep I M (I.base.grow g so rfl) (.inl rfl) rfl rfl (by rw [ey]) eo (by rw [ey]) fun _ _ _ _ _ q => by rw [ey] at q; exact q)
    (np.mono fun a q => Hot.allowed (by rw [q]; exact h.grow g)), by rw [eo]; exact R.inv.msgs,
    fun t i ids l o => (R.inv.burns t i ids l (eo ▸ o)).imp_right (·.grow g), R.inv.warm.grow I.sound g⟩,
    R.shadow, fun Q a b => M.pinv I.ground (R.procs Q a b), R.len⟩
theorem shut_grow (g : Grow x y) {k : Nat} (l : k < x.1.names.length) : y.2.L.shut k = x.2.L.shut k := by
  unfold AK.LSt.shut AK.LSt.hot; rw [g.lg.mk' k l, g.lg.lab]
theorem go_agrees (R : RInv c s x σ z) {b : AK.LSt K} {k : Nat} {st : Claim} (eb : b.shut k = x.2.L.shut k)
    (sp : isVal (x.1.name k) = true ∨ isPair (x.1.name k) = true)
    (pre : ∀ rid p h v, st.ty = .term rid p h v → Hot x (x.1.name k) ∨ Differs x (x.1.name k) st) :
    Go c s σ (agrees k st) (agreesS b k st) x z fun a y => (a = false → Differs y (x.1.name k) st) ∧
      (Differs x (x.1.name k) st → isVal (x.1.name k) = false → a = false) := by
  have so := R.inv.sound
  obtain ⟨name, i, j, fp, ty, tau⟩ := st
  cases hv : isVal (x.1.name k) with
  | true =>
    have t : ∀ (a : Bool) (y : SB K) (st : Claim), (a = false → Differs y (x.1.name k) st) ∧ (Differs x (x.1.name k) st → true = false → a = false) :=
      fun _ _ _ => ⟨fun _ o => (by rw [hv] at o; cases o), fun _ o => nomatch o⟩
    cases ty with
    | view a w => exact .plain R (tame_view ..) fun _ _ => t ..
    | echo th nm v => exact (Go.check R k rfl tau).mono fun _ _ _ _ _ _ => t ..
    | run rid => exact .plain R ((tame_runHash ..).map _) fun _ _ => t ..
    | term rid p h v =>
      simp only [agreesS, eb, (so.val_not hv).2, Bool.false_eq_true, if_false]
      exact Go.map (P := fun _ _ => True) ((Tri.evalVal rfl rfl hv R.inv.same so).mono
        (fun _ _ _ _ q => ⟨q.1, R.both q.2.1 (q.2.2.2.2.2.mono fun _ e => e.elim), q.2.1.grow, trivial⟩) fun _ _ d => d) fun _ _ _ => t ..
  | false =>
    cases ty with
    | view a w =>
      refine .plain R (tame_view ..) (Post.bindG so (.getH trivial) (Post.deriveTag hv) fun d y ⟨e1, e2, e3⟩ g _ =>
        (post_eval (u := .thash a j i) trivial).map fun v y' ⟨p1, _, g'⟩ => ?_)
      have G := g.trans g'
      rw [e3] at p1
      cases l : look x.1.priv (x.1.name k, .vtag j i a w) with
      | some u =>
        rw [l] at p1
        refine ⟨fun q _ => ⟨v, of_decide_eq_false q, .inl ⟨u, G.priv _ _ l, p1⟩⟩, fun D _ => ?_⟩
        obtain ⟨v', d1, d2⟩ := D hv
        have : ans x.1 (.val (u.take 64)) (.thash a j i) = some v' := by
          rcases d2 with ⟨u', a1, a2⟩ | ⟨a1, a2⟩
          · cases l.symm.trans a1; exact a2
          · exact (ans_opened so (so.sent _ _ _ _ _ _ a1 l) rfl nofun).trans a2
        cases p1.symm.trans (G.ansv this); exact decide_eq_false d1
      | none =>
        rw [l] at p1 e3
        have p2 := (ans_sec _ rfl _).symm.trans p1
        refine ⟨fun q _ => ⟨v, of_decide_eq_false q, .inr ⟨g'.mem ?_, p2⟩⟩, fun D _ => ?_⟩
        · rw [e3] at e2; rw [e2]; exact List.mem_append_right _ List.mem_cons_self
        · obtain ⟨v', d1, d2⟩ := D hv
          rcases d2 with ⟨u', a1, _⟩ | ⟨_, a2⟩
          · cases l.symm.trans a1
          · cases p2.symm.trans (G.priv _ _ a2); exact decide_eq_false d1
    | echo th nm v =>
      refine (Go.check R k rfl tau).mono fun a y _ _ g ⟨⟨u, p1, p2⟩, _⟩ => ⟨fun q _ => ⟨u, of_decide_eq_false (p2 ▸ q), p1⟩, fun D _ => ?_⟩
      obtain ⟨v', d1, d2⟩ := D hv
      cases p1.symm.trans (g.early _ _ _ rfl hv d2); rw [p2]; exact decide_eq_false d1
    | run rid =>
      refine .plain R ((tame_runHash ..).map _) (Post.map (P := fun v y => Grow x y ∧
        look y.1.priv (.der (x.1.name k) (.run rid (lo i j) (hi i j)), .rkHash rid (lo i j) (hi i j)) = some v)
        (Post.bindG so (.getH trivial) (post_derive rfl nofun) fun d y ⟨_, e, _⟩ g _ =>
          (post_eval (u := .rkHash rid (lo i j) (hi i j)) trivial).mono fun v y' ⟨p1, _, g'⟩ => ⟨g.trans g', by rw [e.sec hv] at p1; exact (ans_sec _ rfl _).symm.trans p1⟩) fun v y ⟨g, p⟩ =>
        ⟨fun q _ => ⟨v, of_decide_eq_false q, p⟩, fun D _ => ?_⟩)
      obtain ⟨v', d1, d2⟩ := D hv
      cases p.symm.trans (g.priv _ _ d2); exact decide_eq_false d1
    | term rid p h v =>
      have hp := so.hot_iff (sp.resolve_left (by rw [hv]; nofun))
      by_cases ht : Hot x (x.1.name k)
      · have sh : x.2.L.shut k = false := Bool.eq_false_iff.2 fun q => ht.not_cold (hp.2.1.1 q)
        simp only [agreesS, eb, sh, Bool.false_eq_true, if_false]
        refine ((go_hot R (u := .late rid (lo i j) (hi i j) false) rfl rfl ht).mono
          (Q := fun a y => Grow x y ∧ look y.1.priv (x.1.name k, .late rid (lo i j) (hi i j) false) = some a)
          fun _ _ _ _ g q => ⟨g, (valAt_sec _ hv _).symm.trans q⟩).map fun u y ⟨g, q⟩ =>
            ⟨fun e _ => ⟨u, of_decide_eq_false e, q⟩, fun D _ => ?_⟩
        obtain ⟨v', d1, d2⟩ := D hv
        cases q.symm.trans (g.priv _ _ d2); exact decide_eq_false d1
      have D := (pre rid p h v rfl).resolve_left ht
      obtain ⟨v', d1, d2⟩ := D hv
      simp only [agreesS, eb, hp.2.1.2 (hp.2.2.resolve_left ht), if_true]
      refine Tri.bindL (R := fun u y w => u = v' ∧ RInv c s y σ w ∧ Grow x y)
        (((Tri.ghost (T := getBig (.eval k (.late rid (lo i j) (hi i j) false))) (.getBig ⟨_, _, rfl, rfl⟩) R.inv.same so).post ((post_eval (by trivial)).and
          (Post.newP (A := fun u => Dull (.val [], u)) (.getBig (.inr ⟨trivial, _, _, rfl, nofun, nofun, nofun⟩))))).mono
          (fun u y _ w q => ⟨?_, R.both q.1.1 (q.2.2.mono fun _ d => d), q.1.1.grow⟩) fun _ _ d => d) fun u y w ⟨e, R', g⟩ => ?_
      · exact Option.some.inj (((ans_sec _ hv _).symm.trans q.2.1.1).symm.trans (q.1.1.grow.priv _ _ d2))
      · subst e
        have q : decide (readTen tau = termIn u i j p h v) = false := decide_eq_false d1
        exact Tri.ret ⟨q.symm, R', g, fun _ => D.grow g, fun _ _ => q⟩

end E2E.AR
