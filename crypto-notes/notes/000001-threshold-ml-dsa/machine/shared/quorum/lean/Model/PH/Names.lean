import Model.PH.Plea
import Model.SR.Main
/-! While each session is tolerated, the last calls never set the bit. -/
namespace E2E.SR
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z : RW K} {p : Party} {D : RDisk} {α : Type}

theorem lo_hi (a b : Id) : lo a b = lo b a ∧ hi a b = hi b a := by
  unfold lo hi
  by_cases h : a < b
  · simp only [if_pos h, if_neg (Fin.lt_asymm h), and_self]
  · by_cases k : b < a
    · simp only [if_neg h, if_pos k, and_self]
    · cases Fin.le_antisymm (Fin.not_lt.1 h) (Fin.not_lt.1 k); exact ⟨rfl, rfl⟩
theorem cut_zip {l : Id} : ∀ {G : List Id} {bs : List Bytes}, l ∈ G → bs.length = G.length → (∀ e ∈ G.zip bs, e.2.length = 64) →
    (l, (bs.flatten.drop (64 * G.idxOf l)).take 64) ∈ G.zip bs
  | a :: G, b :: bs, m, hl, h => by
    have lb : b.length = 64 := h (a, b) List.mem_cons_self
    rw [List.zip_cons_cons, List.flatten_cons, List.idxOf_cons, ← Bool.cond_eq_ite]
    by_cases e : a = l
    · subst e
      rw [beq_self_eq_true, cond_true, Nat.mul_zero, List.drop_zero, List.take_left' lb]; exact List.mem_cons_self
    · rw [beq_false_of_ne e, cond_false, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' lb]
      exact List.mem_cons_of_mem _ (cut_zip ((List.mem_cons.1 m).resolve_left (Ne.symm e)) (Nat.succ.inj hl)
        fun e he => h e (List.mem_cons_of_mem _ he))
theorem mem_fellows {m : Cmt} {i l : Fin 128} (lt : l.val < m.N) (ne : l ≠ i) : oldId l ∈ fellows m (oldId i) :=
  List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_finRange l, decide_eq_true lt⟩), decide_eq_true fun e => ne (old_one e)⟩

theorem Go.le0 {T T' : BP K α} {P : α → SB K → Prop} (h : Go c s σ T T' x z P) {f : α × SB K → Rat}
    (H : ∀ a y v, RInv c s y σ v → Grow x y → P a y → f (a, y) ≤ 0) : (T.run (c.st K) x).E f ≤ 0 :=
  Rat.le_trans (h f (fun _ => 0) (fun _ _ q => H _ _ _ q.2.1 q.2.2.1 q.2.2.2) (fun _ d => d.elim) (fun _ => Rat.le_refl)
    fun _ _ => En.stable_const 0) (le_of_eq' (E_zero _))
theorem hear_le (R : RInv c s x σ z) {name : Y} {q : Hear} {P : RAns K → SB K → Prop} (h0 : P .quiet x)
    (h : ∀ D ∈ s.disk p, D.name = name → p.2.val < (c.U.com p.1).N ∧ (c.U.com p.1).cor p.2 = false →
      ∃ T', Go c s σ (hearOn agrees (c.U.com p.1) p.1 (oldId p.2) D.name D.pk q) T' x z P) {fin : α → RWorld K → BP K Bool} {k}
    (H : ∀ a y v, RInv c s y σ v → Grow x y → P a y → En.valL c fin (k a) s y ≤ 0) : En.valL c fin (.ask (.hear p name q) k) s x ≤ 0 := by
  rw [En.valL_ask]
  show (((rhear c.U s p name q).map (·, s)).run (c.st K) x).E _ ≤ 0
  rw [E_run_map]
  unfold rhear rhearBy
  cases f : (s.disk p).find? (·.name = name) with
  | none => exact (Go.ret R h0).le0 H
  | some D =>
    have e := List.find?_some f
    obtain rfl : D.name = name := of_decide_eq_true e
    dsimp only
    split
    · next g => obtain ⟨_, G⟩ := h D (List.mem_of_find?_eq_some f) rfl g; exact G.le0 H
    · exact (Go.ret R h0).le0 H
theorem go_shut (R : RInv c s x σ z) (hD : D ∈ s.disk p) (q : Hear) :
    Go c s σ (hearOn agrees (c.U.com p.1) p.1 (oldId p.2) D.name D.pk q) (hearOn (agreesS x.1) (c.U.com p.1) p.1 (oldId p.2) D.name D.pk q) x z
      fun a _ => ¬ Opened (c.U.com p.1) q a := by
  cases q with
  | «show» st sl =>
    by_cases hon : ∀ w, st.i = oldId w → (c.U.com p.1).bad w = false
    case neg => exact (go_hear R hD (fun _ => rfl) _).mono fun _ _ _ _ _ _ o => hon o.2
    have no : ¬ Opened (K := K) (c.U.com p.1) (.show st sl) .quiet := fun o => o.1 rfl
    refine .ite (fun _ => .ret R no) fun t => ?_
    obtain ⟨_, t2, t3, _⟩ := Classical.not_not.1 t
    obtain ⟨w, ew, a1, a2⟩ := fellow t3
    have l := (R.inv.toInv0.base.keys p D hD w a1 a2).1
    refine (Go.hash R _).bind fun dg _ _ R1 g1 h1 => (Go.hash R1 _).bind fun cx _ _ R2 g2 h2 =>
      (go_vouched R2 hD cx st.i sl).bind fun a _ _ R3 g3 p1 => .ite (fun _ => .ret R3 no) fun e =>
      (go_printed R3 _ _).bind fun _ y _ R4 g4 _ => .ite (fun _ => .ret R4 no) fun _ => ?_
    have r := (p1 (Classical.not_not.1 e) w ew (hon w ew)).grow g4
    have hv := R4.hidden hD a1 a2 (hon w ew)
    rw [ew] at r
    have df := r.differs R4 hD (((g2.trans g3).trans g4).hs h1) ((g3.trans g4).hs h2) t2 a2 (hon w ew)
    rw [← ew] at df hv l
    exact (go_agrees R4 ((((g1.trans g2).trans g3).trans g4).name l).symm fun _ _ _ _ _ => df).bind fun a _ _ R5 _ p2 =>
      .ite (fun _ => .ret R5 no) fun e => by rw [p2.2 df hv] at e; exact absurd nofun e
  | _ => exact (go_hear R hD (fun _ => rfl) _).mono fun _ _ _ _ _ _ o => o
/-- u is the fingerprint of the key n of a and b. -/
def FpAt (y : SB K) (n : KN K) (name : Y) (a b : Id) (u : Bytes) : Prop := u.length = 64 ∧ (isVal n = false →
  ∃ v, look y.1.priv (.der n (.run name (lo a b) (hi a b)), .rkHash name (lo a b) (hi a b)) = some v ∧ u = v.take 64)
theorem FpAt.grow {n name a b u} (h : FpAt x n name a b u) (g : Grow x y) : FpAt y n name a b u :=
  ⟨h.1, fun o => let ⟨v, a, b⟩ := h.2 o; ⟨v, g.priv _ _ a, b⟩⟩
theorem post_fp (so : Sound x) (k : Nat) (name : Y) (a b : Id) :
    Post c ((runHash k name a b).map (·.take 64)) x fun u y => FpAt y (x.1.name k) name a b u :=
  Post.map (P := fun v y => isVal (x.1.name k) = false →
      look y.1.priv (.der (x.1.name k) (.run name (lo a b) (hi a b)), .rkHash name (lo a b) (hi a b)) = some v)
    (Post.bindG so (.getH trivial) (post_derive rfl nofun) fun _ _ ⟨_, e, _⟩ _ _ => (post_eval (u := .rkHash ..) trivial).mono fun _ _ ⟨p1, _⟩ hv => by
      rw [e.sec hv] at p1; exact (ans_sec _ rfl _).symm.trans p1)
    fun v _ h => ⟨by simp [Big.take, tab], fun hv => ⟨v, h hv, rfl⟩⟩
theorem go_row (R : RInv c s x σ z) (hD : D ∈ s.disk p) :
    Go c s σ (hearOn agrees (c.U.com p.1) p.1 (oldId p.2) D.name D.pk .row) (hearOn agrees (c.U.com p.1) p.1 (oldId p.2) D.name D.pk .row) x z
      fun a y => ∀ l : Fin 128, l.val < (c.U.com p.1).N → l ≠ p.2 →
        FpAt y (x.1.name (D.pk (oldId l))) D.name (oldId p.2) (oldId l) (fpIn (c.U.com p.1) p.2 l a) := by
  refine (Go.plain R (AllQ.each fun _ _ => (tame_runHash ..).map _)
    (Post.each (I := fun l u y => FpAt y (x.1.name (D.pk l)) D.name (oldId p.2) l u)
      (fun _ => ((AllQ.getH trivial).bind fun _ => .getBig trivial).map _) (fun _ _ _ _ h g => h.grow g) (Grow x) (fun _ _ => Grow.trans) _
      R.inv.sound (.refl x) fun l hl y so g => ?_)).bind fun fps _ _ R1 _ q => (Go.hash R1 _).bind fun dg _ _ R2 g2 h1 =>
    (Go.hash R2 _).bind fun cx y _ R3 g3 h2 => ((go_notes R3 _ _ _ ⟨_, _, _, h2, fun _ _ _ => .inr ⟨_, _, _, g3.hs h1⟩⟩).mono
      (Q := fun _ v => Grow y v) fun _ _ _ _ g _ => g).map fun _ _ g l lt ne =>
        (q.2 _ (cut_zip (mem_fellows lt ne) q.1 fun e he => (q.2 e he).1)).grow ((g2.trans g3).trans g)
  obtain ⟨w, rfl, a, b⟩ := fellow hl
  rw [← g.name (R.inv.toInv0.base.keys p D hD w a b).1]
  exact post_fp so _ _ _ _
/-- The answer is quiet, or a row of an honest party on a stored share of this name. -/
def Rowed (c : Cx) (s : RWorld K) (x : SB K) (p : Party) (name : Y) (a : RAns K) (y : SB K) : Prop := a = .quiet ∨ ∃ D ∈ s.disk p,
  D.name = name ∧ (p.2.val < (c.U.com p.1).N ∧ (c.U.com p.1).cor p.2 = false) ∧ ∀ l : Fin 128, l.val < (c.U.com p.1).N → l ≠ p.2 →
    FpAt y (x.1.name (D.pk (oldId l))) name (oldId p.2) (oldId l) (fpIn (c.U.com p.1) p.2 l a)
theorem plead_le (R : RInv c s x σ z) (o) : En.valL c (asSaid c.E) (plead c.U o) s x ≤ 0 := by
  obtain ⟨p, name, q, l⟩ := o
  have row : ∀ {x z p k}, RInv c s x σ z → (∀ a y v, RInv c s y σ v → Grow x y → Rowed c s x p name a y → En.valL c (asSaid c.E) (k a) s y ≤ 0) →
      En.valL c (asSaid c.E) (.ask (.hear p name .row) k) s x ≤ 0 := fun R => hear_le R (.inl rfl) fun D hD e g =>
    ⟨_, (go_row R hD).mono fun _ _ _ _ _ h => .inr ⟨D, hD, e, g, e ▸ h⟩⟩
  refine hear_le R (P := fun a _ => ¬ Opened (c.U.com p.1) q a) (by cases q <;> first | exact id | exact fun o => o.1 rfl)
    (fun D hD _ _ => ⟨_, go_shut R hD q⟩) fun a x z R _ no => ?_
  dsimp only
  rw [if_neg no]
  refine row R fun r y v R1 g1 h1 => row R1 fun r' y' _ _ g2 h2 => ?_
  rw [decide_eq_false]
  · simp only [En.valL, via, run, E_pure, asSaid, ite_self]; exact Rat.le_refl
  rintro ⟨ne, n1, n2, df⟩
  obtain ⟨D, hD, e, a, f⟩ := h1.resolve_left n1
  obtain ⟨D', hD', e', a', f'⟩ := h2.resolve_left n2
  have hv := R.hidden hD a'.1 ne (by rw [Cmt.bad, a'.2, Bool.and_false])
  have u := f' p.2 a.1 (Ne.symm ne)
  rw [← R1.inv.toInv0.base.pair p (p.1, l) D hD D' hD' (e.trans e'.symm) rfl (Ne.symm ne),
    g1.name (R.inv.toInv0.base.keys p D hD l a'.1 ne).1] at u
  obtain ⟨v1, b1, c1⟩ := ((f l a'.1 ne).grow g2).2 hv
  obtain ⟨v2, b2, c2⟩ := u.2 hv
  rw [(lo_hi _ _).1, (lo_hi _ _).2] at b2
  cases b1.symm.trans b2
  exact df (c1.trans c2.symm)
theorem tail_le (T : Prog (RCmd K) (RAns K) (Party × Y × Hear × Fin 128)) :
    ∀ s x σ z, RInv c s x σ z → En.valL c (asSaid c.E) (T.bind (plead c.U)) s x ≤ 0 := by
  induction T with
  | ret o => exact fun _ _ _ _ R => plead_le R o
  | coin d k ih =>
    intro s x σ z R
    simp only [En.valL, Prog.bind, via, run, E_bind]
    exact E_le_const _ Rat.le_refl fun b _ => ih b s x σ z R
  | ask q k ih =>
    intro s x σ z R
    rw [Prog.bind, En.valL_ask]
    exact Rat.le_trans (keeps c q _ x _ z (R.wake q) _ (fun _ => 0) (fun _ _ h => ih _ _ _ _ _ h.2) (fun _ d => En.lost c _ _ _ _ d)
      (fun _ => Rat.le_refl) fun _ _ => En.stable_const 0) (le_of_eq' (E_zero _))
theorem never_set (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (hp : np ≤ 2 ^ 120) (A : RAdv K (Party × Y × Hear × Fin 128)) :
    rplay U cap np false (Borne U) (fun E => (A E).bind (plead U)) asSaid (boxESys K cd nk cm) ≤ 0 := by
  unfold rplay rprog
  refine E_le_const _ Rat.le_refl fun E _ => ?_
  have i1 : ∀ F : SB K → Rat, (boxESys K cd nk cm).init.E F = F ({}, {}) := fun F => (E_map _ _ _).trans (E_pure _ _)
  have a := tail_le (c := ⟨cd, U, cap, E, np, nk, cm, false, hp⟩) (A E) {} ({}, {}) {} (En.z0 cap) (En.rinv0 _)
  unfold Prog.out Dist.Pr
  rw [E_map, E_bind]
  exact Rat.le_trans (le_of_eq' ((i1 _).trans (E_run_bind ..))) a
theorem plead_budget (U : Setup) {f : RCmd K → Nat} {m : Nat} (h : ∀ p n y, f (.hear p n y) = m) (o) : Budget f (plead U o) (3 * m) := by
  refine ⟨by rw [h]; omega, fun a => ?_⟩
  dsimp only
  split
  · trivial
  · exact ⟨by rw [h, h]; omega, fun _ => ⟨by rw [h, h, h]; omega, fun _ => trivial⟩⟩

end E2E.SR
