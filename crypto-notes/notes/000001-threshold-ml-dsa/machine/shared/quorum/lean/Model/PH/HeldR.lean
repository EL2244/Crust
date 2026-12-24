import Model.PH.HeldI
import Model.PH.HeldW
import Model.PH.KeysR
/-! While each session is borne, a row that is held is the row of its honest owner, and rows agree. -/
namespace E2E.SR
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z : RW K} {p : Party} {α : Type}

/-- The call is answered from a stored share, or the party has none or is corrupt. -/
def Came (c : Cx) (s : RWorld K) (p : Party) (name : Y) (q : Hear) (a : RAns K) (v : SB K) : Prop :=
  (∃ D ∈ s.disk p, D.name = name ∧ Tells c s p D q a v) ∨ a = .quiet ∧ ∀ D ∈ s.disk p, D.name = name → (c.U.com p.1).bad p.2 = true
theorem post_rhear (R : RInv c s x σ z) (I : Ink c s x) (name : Y) (q : Hear) :
    Post c (rhear c.U s p name q) x fun a v => Inked c s x v ∧ Came c s p name q a v := by
  have h : Inked c s x x := ⟨R.inv.sound, .refl x, I⟩
  unfold rhear rhearBy
  cases f : (s.disk p).find? (·.name = name) with
  | none => exact .ret ⟨h, .inr ⟨rfl, fun D m e => absurd (decide_eq_true e) (List.find?_eq_none.1 f D m)⟩⟩
  | some D =>
    have e := List.find?_some f
    obtain rfl : D.name = name := of_decide_eq_true e
    have m := List.mem_of_find?_eq_some f
    refine post_ite (fun _ => (post_hear R m I q).mono fun _ _ k => ⟨k.1, .inl ⟨D, m, rfl, k.2⟩⟩) fun g => .ret ⟨h, .inr ⟨rfl, fun _ _ _ => ?_⟩⟩
    have lt := R.inv.toInv0.base.slot p D m
    rw [Cmt.bad, decide_eq_true lt, Bool.true_and]
    exact Classical.byContradiction fun o => g ⟨lt, Bool.eq_false_iff.2 o⟩
theorem post_came (R : RInv c s x σ z) (I : Ink c s x) (name : Y) (q : Hear) : Post c (rctrl c.U c.cap c.E c.np c.named s (.hear p name q)) x
    fun r v => s = r.2 ∧ Inked c s x v ∧ Came c s p name q r.1 v := (post_rhear R I name q).map fun _ _ k => ⟨rfl, k⟩
theorem post_ink (R : RInv c s x σ z) (I : Ink c s x) (q : RCmd K) :
    Post c (rctrl c.U c.cap c.E c.np c.named s q) x fun r v => Sound v → Ink c r.2 v := by
  cases e : q.isHear with
  | true =>
    cases q <;> cases e
    exact (post_rhear R I _ _).map fun _ _ k _ => k.1.2.2
  | false =>
    intro r hr so _ _ _ _ _ _ l
    have w := post_wax _ r hr
    exact (I _ _ _ _ _ _ (w.2 (nonote_step _ _ _ _ _ _ e) _ _ _ _ _ _ l)).rise (w.1.rise so) (En.all_supp (disk_step ..) hr)
theorem ask_le (R : RInv c s x σ z) (q : RCmd K) {P} (h : Post c (rctrl c.U c.cap c.E c.np c.named s q) x P) {fin : α → RWorld K → BP K Bool} {k}
    (H : ∀ r v σ z, RInv c r.2 v σ z → P r v → En.valL c fin (k r.1) r.2 v ≤ 0) : En.valL c fin (.ask q k) s x ≤ 0 := by
  rw [En.valL_ask]
  exact Rat.le_trans ((keeps c q _ x _ z (R.wake q)).post h _ (fun _ => 0) (fun _ _ h => H _ _ _ _ h.1.2 h.2) (fun _ d => En.lost c _ _ _ _ d)
    (fun _ => Rat.le_refl) fun _ _ => En.stable_const 0) (le_of_eq' (E_zero _))
theorem rows_one (R : RInv c s x σ z) {D D' : RDisk} (m : D ∈ s.disk p) (m' : D' ∈ s.disk p) (e : D.name = D'.name) {a b} (h : RowOf c x p D a)
    (h' : RowOf c x p D' b) : a = b := List.ext_getElem (h.1.trans h'.1.symm) fun n h1 h2 => by
  have lt := h.1 ▸ h1
  have g := List.getElem?_eq_getElem lt
  obtain ⟨-, _, _, a1, a2, a3⟩ := h.2 (_, a[n]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨g, List.getElem?_eq_getElem h1⟩))
  obtain ⟨-, _, _, b1, b2, b3⟩ := h'.2 (_, b[n]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨g, List.getElem?_eq_getElem h2⟩))
  obtain ⟨w, ew, w1, w2⟩ := fellow (List.mem_of_getElem? g)
  dsimp only at a1 a2 a3 b1 b2 b3
  rw [(R.inv.toInv0.base.one p D m D' m' e).2.2.2 _ (ew ▸ w1) (ew ▸ fun o => w2 (old_one o)), e] at a1
  rw [e] at a2
  cases a1.fn b1
  cases a2.symm.trans b2
  exact a3.trans b3.symm
theorem RowOf.rise {D fps} (h : RowOf c x p D fps) (g : Grow x y) : RowOf c y p D fps := ⟨h.1, fun e m => (h.2 e m).rise g.rise⟩
theorem rows_pair (R : RInv c s x σ z) {d i l D D' a b ns ns'} (m : D ∈ s.disk (d, i)) (m' : D' ∈ s.disk (d, l)) (e : D.name = D'.name) (ne : l ≠ i)
    (h : RowOf c x (d, i) D a) (h' : RowOf c x (d, l) D' b) :
    fpIn (K := K) (c.U.com d) i l (.said [a.flatten, ns]) = fpIn (K := K) (c.U.com d) l i (.said [b.flatten, ns']) := by
  have B := R.inv.toInv0.base
  have ln : ∀ {k n u v w}, Print x k n u v w → w.length = 64 := fun ⟨_, _, _, _, _, q⟩ => by rw [q]; simp [Big.take, tab]
  obtain ⟨-, _, _, a1, a2, a3⟩ := h.2 _ (cut_zip (mem_fellows (B.slot (d, l) _ m') ne) h.1 fun e he => ln (h.2 e he))
  obtain ⟨-, _, _, b1, b2, b3⟩ := h'.2 _ (cut_zip (mem_fellows (B.slot (d, i) _ m) ne.symm) h'.1 fun e he => ln (h'.2 e he))
  dsimp only at a1 a2 b1 b2
  rw [B.pair (d, i) (d, l) D m D' m' e rfl ne.symm] at a1
  rw [e, (lo_hi _ _).1, (lo_hi _ _).2] at a1 a2
  cases a1.fn b1
  cases a2.symm.trans b2
  exact a3.trans b3.symm
theorem held_le (R : RInv c s x σ z) (I : Ink c s x) (o : Copy) : En.valL c (finHeld c.U c.E) (askHeld c.U o) s x ≤ 0 := by
  refine ask_le R _ (post_came R I _ _) ?_
  rintro ⟨a, _⟩ y _ _ R1 ⟨rfl, k1, c1⟩
  refine ask_le R1 _ (post_came R1 k1.2.2 _ _) ?_
  rintro ⟨r, _⟩ v _ _ R2 ⟨rfl, k2, c2⟩
  refine ask_le R2 _ (post_came R2 k2.2.2 _ _) ?_
  rintro ⟨r', _⟩ v' _ _ R3 ⟨rfl, k3, c3⟩
  dsimp only at c1 c2 c3 R2 R3 ⊢
  have two : ¬ (o.j ≠ o.i ∧ r ≠ .quiet ∧ r' ≠ .quiet ∧ fpIn (c.U.com o.d) o.i o.j r ≠ fpIn (c.U.com o.d) o.j o.i r') := fun ⟨ne, n1, n2, df⟩ => by
    obtain ⟨D, m, n, t⟩ := c2.resolve_right (n1 ·.1)
    obtain ⟨D', m', n', t'⟩ := c3.resolve_right (n2 ·.1)
    obtain ⟨_, _, rfl, f⟩ := t.1 rfl
    obtain ⟨_, _, rfl, f'⟩ := t'.1 rfl
    exact df (rows_pair R3 m m' (n.trans n'.symm) ne (f.rise k3.2.1) f')
  have one : ∀ b u, Hs u (.rowd o.name (oldId o.i) o.fps) b → Grow v' u → Sound u →
      decide (a = .said [[1]] ∧ (c.U.com o.d).bad o.i = false ∧ ∀ ns, r ≠ .said [o.fps.flatten, ns]) = true → b ≠ o.dg := fun b u hs g so e eb => by
    obtain ⟨e1, e2, e3⟩ := of_decide_eq_true e
    obtain ⟨D, -, n, t⟩ := c1.resolve_right fun k => by rw [k.1] at e1; cases e1
    obtain ⟨cx, h1, d, name, dg, h2, b⟩ := t.2 _ _ _ rfl e1 e2
    cases hs_one k1.1 h1 h2
    have up := (k2.2.1.trans k3.2.1).trans g
    subst eb
    rcases b _ rfl e2 with ⟨_, b⟩ | ⟨D₀, m, n₀, fps, b, f⟩
    · cases hs_one so hs (up.hs b)
    have ef := hs_one so hs (up.hs b)
    injection ef with _ _ ef
    obtain ⟨D₁, m₁, n₁, t₁⟩ := c2.resolve_right fun k => by have := k.2 D₀ m (n₀.trans n); rw [e2] at this; cases this
    obtain ⟨fps', ns, er, f'⟩ := t₁.1 rfl
    exact e3 ns (by rw [ef, rows_one R2 m m₁ (n₀.trans (n.trans n₁.symm)) (f.rise k2.2.1) f']; exact er)
  rw [decide_eq_false two]
  simp only [En.valL, via, run, E_pure]
  split
  case isFalse => simp only [run, E_pure]; exact Rat.le_refl
  refine E_le_const _ Rat.le_refl fun u hu => ?_
  rw [Post.bindG (c := c) (S := fun b _ => b = false) k3.1 (.hashP trivial) (Post.hashP _) (fun b u hs g so => (post_unlike so fun e m => ?_).map
    fun _ _ z => by rw [z, Bool.or_false, Bool.or_false]; exact Bool.and_eq_false_imp.2 fun e => decide_eq_false (one b u hs g so e)) u hu]
  · exact Rat.le_refl
  obtain ⟨-, D, a1, D', a2, a3, rfl⟩ := mem_twins m
  have B := R3.inv.toInv0.base
  have l1 := (B.keys _ D a1 _ a3.2.1 a3.2.2.1).1
  have l2 := (B.keys _ D' a2 _ a3.2.1 a3.2.2.1).1
  exact ⟨g.lt l1, g.lt l2, by rw [g.name l1, g.name l2]; exact (B.one _ D a1 D' a2 a3.1).2.2.2 _ a3.2.1 fun z => a3.2.2.1 (old_one z)⟩
theorem ink_le (T : Prog (RCmd K) (RAns K) Copy) :
    ∀ s x σ z, RInv c s x σ z → Ink c s x → En.valL c (finHeld c.U c.E) (T.bind (askHeld c.U)) s x ≤ 0 := by
  induction T with
  | ret o => exact fun _ _ _ _ R I => held_le R I o
  | coin d k ih =>
    intro s x σ z R I
    simp only [En.valL, Prog.bind, via, run, E_bind]
    exact E_le_const _ Rat.le_refl fun b _ => ih b s x σ z R I
  | ask q k ih => exact fun s x σ z R I => ask_le R q (post_ink R I q) fun _ _ _ _ R' I' => ih _ _ _ _ _ R' (I' R'.inv.sound)
theorem held_ref (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (hp : np ≤ 2 ^ 120) (A : RAdv K Copy) :
    rplay U cap np false (Borne U) (fun E => (A E).bind (askHeld U)) (finHeld U) (boxESys K cd nk cm) ≤ 0 := by
  unfold rplay rprog
  refine E_le_const _ Rat.le_refl fun E _ => ?_
  have i1 : ∀ F : SB K → Rat, (boxESys K cd nk cm).init.E F = F ({}, {}) := fun F => (E_map _ _ _).trans (E_pure _ _)
  have a := ink_le (c := ⟨cd, U, cap, E, np, nk, cm, false, hp⟩) (A E) {} ({}, {}) {} (En.z0 cap) (En.rinv0 _) nofun
  unfold Prog.out Dist.Pr
  rw [E_map, E_bind]
  exact Rat.le_trans (le_of_eq' ((i1 _).trans (E_run_bind ..))) a
end E2E.SR
