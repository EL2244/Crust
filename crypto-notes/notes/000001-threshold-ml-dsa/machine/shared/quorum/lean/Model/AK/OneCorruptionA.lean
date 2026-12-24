import Model.AK.OneExt
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {h : HA K} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {κ : Nat → Made K} {r : D.RS K} {ro : RT K} {o o' : OSt K}
  {α : Type} {nk cm : Nat} {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat}

theorem Core.newHedge (H : Core s t u κ ro o) {p} (h0 : t (.hedge p) = none) (x : Big) :
    Core s (setAt t (.hedge p) (some x)) (.hedge p :: u) κ ro o := by
  have e : ∀ {n}, Nm s n → tv s (setAt t (.hedge p) (some x)) κ n = tv s t κ n := fun hn => H.tv_set h0 _ hn
  have a : ∀ n d, setAt t (.hedge p) (some x) (.row n d) = t (.row n d) := fun _ _ => setAt_ne _ _ nofun
  have g : ∀ n d, setAt t (.hedge p) (some x) (.junk n d) = t (.junk n d) := fun _ _ => setAt_ne _ _ nofun
  have b : ∀ d, setAt t (.hedge p) (some x) (.plain d) = t (.plain d) := fun _ => setAt_ne _ _ nofun
  refine ⟨⟨fun n d y z => ?_, fun m d y => by rw [a]; exact H.half m d y, fun d y => by rw [b]; exact H.out d fun z => y ((H.owned_set h0 _ d).2 z),
    fun n n' y z v w => H.inj n n' y z v (by rwa [e y, e z] at w), fun y hy => ?_, fun y hy n v w => by rw [e v]; exact H.ks y hy n v w,
    fun v d k y => H.plain v d k (by rwa [b] at y), fun n y => ⟨(H.drawn n y).1, fun j z => set_ne ((H.drawn n y).2 j z)⟩,
    fun n d => by rw [a, g]; exact H.both n d, fun y hy => by rw [a]; exact H.rows y hy, H.opn,
    fun v d ct y => H.tests v d ct (by rwa [b] at y), H.shut, by simp only [b]; exact H.apart⟩,
    fun n y z => let ⟨j, c, d, w⟩ := H.hid n y z; ⟨j, c, List.mem_cons_of_mem _ d, w⟩⟩
  · rw [e y, H.sec n d y z]; simp only [whole, a, g]
  · have := H.lab y hy; exact ⟨by rw [e ⟨.inr (J.look_of_mem hy), this.2.1⟩]; exact this.1, this.2⟩
theorem der_ne (n : KN K) (c : KCall K) : n ≠ .der n c := fun e => by
  have := congrArg sizeOf e; simp at this; omega
/-- A name with one new slot; the KEM game is not read. -/
theorem fresh_born (H : Full1 h s t u κ r o) {j n} {x : Big} (h0 : t j = none) (hn : ¬ Nm s n) (hc : ncls n ≠ none) (hp : s.parts n = [j])
    (hs : Secret s j) (hj : ∀ c, j ≠ .row n c ∧ j ≠ .junk n c) (C : Core s (setAt t j (some x)) (j :: u) κ ro o) {z : Rat} (h1 : z ≤ 1)
    {g : NSt K → NP K α} (N : Core (s.push n) (setAt t j (some x)) (j :: u) κ ro o → z ≤ V nk cm F (g s) (setAt t j (some x)) (j :: u) o') :
    z ≤ V nk cm F (born s n g) (setAt t j (some x)) (j :: u) o' := by
  have e : ∀ t u, V nk cm F (born s n g) t u o' =
      V nk cm (fun (_ : Unit) t u _ => V nk cm F (g s) t u o') (born s n fun _ => .ret ()) t u o := fun t u => by
    simp [V, born, sask, von]
  rw [e]
  refine born_sim C hc (by rw [hp]; exact ⟨by simp, fun i y => by rw [List.mem_singleton.1 y, setAt_self]; nofun⟩)
    ⟨j, hp ▸ List.mem_cons_self, List.mem_cons_self, hs⟩
    (fun m y _ => .inl ⟨j, List.mem_cons_self, .inl ⟨hp ▸ List.mem_cons_self, fun w => (H.core.drawn m y).2 j w h0⟩⟩) (fun c => ⟨?_, ?_⟩) h1 N
  · rw [setAt_ne _ _ (hj c).1.symm]
    exact Classical.byContradiction fun y => (H.drawn.row n c y).elim (fun w => by cases n <;> first | exact w | exact hc rfl) fun w => hn w.1
  · rw [setAt_ne _ _ (hj c).2.symm]
    exact Classical.byContradiction fun y => hn (H.drawn.junk n c y).1
theorem born_old {n} {z : Rat} (h1 : z ≤ 1) {g : NSt K → NP K α} (N : z ≤ V nk cm F (g s) t u o) : z ≤ V nk cm F (born s n g) t u o :=
  V_probe _ _ h1 fun _ => by rw [V_off]; exact N
theorem tv_one {n j} {x : Big} (hc : ncls n ≠ none) (hp : s.parts n = [j]) (hx : t j = some x) : tv s t κ n = x.take 64 := by
  rw [tv_named hc, hp]; simp only [sumT, List.foldr_cons, List.foldr_nil, hx, tk]; exact xorB_zeros_o (take_length ..)
theorem Full1.pushNew (H : Full1 h s t u κ r o) {j n q hd v} {x : Big} (h0 : t j = none)
    (hj : (∃ p, j = .hedge p ∧ n = .hedge p) ∨ ∃ m c, j = .row m c ∧ n = .der m c ∧ Nm s m ∧ treeCall c)
    (P : Pushed h s (setAt t j (some x)) (j :: u) q (.h s.names.length) n) (C : Core (s.push n) (setAt t j (some x)) (j :: u) κ ro o)
    (hr : ∀ c y, look r.1.ro c = some y → look ro c = some y) (hh : ∀ p, look hd p = (setAt t j (some x) (.hedge p)).map (·.y))
    (hv : v = tv s (setAt t j (some x)) κ n) : Full1 ((.q q, .a (.h s.names.length)) :: h) (s.push n) (setAt t j (some x)) (j :: u) κ
      ({ r.1 with ro := ro, hedges := hd, vals := r.1.vals ++ [v] }, r.2) o := by
  have W := H.drawn
  have tv' : ∀ {m}, m ∈ s.names ∨ isVal m → tv s (setAt t j (some x)) κ m = tv s t κ m := fun y => H.tv_eq (fun _ => keep h0) y
  have cs : ∀ i, setAt t j (some x) i ≠ none → t i ≠ none ∨ i = j := fun i y => (set_or (t := t) (i := j) (x := some x) i).elim (fun z => .inl (by rwa [z] at y)) .inr
  refine ⟨C, H.ledger.push rfl rfl P, Drawn.push' ⟨W.wf.half, fun m c y => W.wf.back m c ((cs _ y).resolve_right fun z => ?_)⟩
    ⟨fun c z y => by rw [keep h0 (by rw [W.src.pub c z y]; nofun), W.src.pub c z y], W.src.rows, W.src.uniq⟩ rfl rfl P (fun m c y => ?_)
    (fun m c y => W.junk m c ((cs _ y).resolve_right fun z => ?_)) (fun p y => ?_) (fun m y i z w => List.mem_cons_of_mem _ (W.cold m y i z w))
    fun e y z => List.mem_cons_of_mem _ (W.rows e y z), fun a b i k cx lo hi m y => ?_, H.τ, ?_, hh, H.cnt, H.kem⟩
  · rcases hj with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _, w, _⟩ <;> cases z
    exact w.2 rfl
  · rcases cs _ y with z | z
    · exact (W.row m c z).imp id fun z => ⟨z.1, z.2.imp id fun w => ⟨fun g => List.mem_append_left _ (w.1 g),
        fun tk i k e g => let ⟨sv, a, b, c, d⟩ := w.2 tk i k e g; ⟨sv, a, b, c, List.mem_cons_of_mem _ d⟩⟩⟩
    · rcases hj with ⟨_, rfl, _⟩ | ⟨_, _, rfl, rfl, w, g⟩ <;> cases z
      exact .inr ⟨w, .inr ⟨fun _ => List.mem_append_right _ List.mem_cons_self, fun _ _ _ _ e => by rw [e] at g; exact g.elim⟩⟩
  · rcases hj with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> cases z
  · rcases cs _ y with z | z
    · exact (W.hedge p z).push
    · rcases hj with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, _⟩ <;> cases z
      exact ⟨.inl (List.mem_append_right _ List.mem_cons_self), nofun⟩
  · obtain ⟨p1, p2, p3, x', z, p4, p5, p6⟩ := H.memo a b i k cx lo hi m y
    exact ⟨List.mem_append_left _ p1, List.mem_append_left _ p2, p3.imp id (·.imp (List.mem_append_left _) id), x', z,
      hr _ _ (by rw [← tv' (.inl p1)] at p4; exact p4), hr _ _ (by rw [← tv' (.inl p2)] at p5; exact p5), (tv' (p3.symm.imp (·.1) id)).trans p6⟩
  · show r.1.vals ++ [v] = (s.names ++ [n]).map (tv s _ κ)
    rw [H.vals, hv, List.map_append, List.map_congr_left fun m y => tv' (.inl y)]; rfl
theorem E_lazyY {hd : Table Party Y} {p} (e : look hd p = none) (G : Y × Table Party Y → Rat) :
    (lazy (univ Y) hd p).E G = (unifT Big).E fun x => G (x.y, (p, x.y) :: hd) := by
  rw [E_lazy_none e, E_y fun y => G (y, (p, y) :: hd)]; unfold unifT; rfl
theorem hedges_set (H : Full1 h s t u κ r o) (p : Party) (x : Big) (q : Party) :
    look ((p, x.y) :: r.1.hedges) q = (setAt t (.hedge p) (some x) (.hedge q)).map (·.y) := by
  rw [D.look_cons]; split
  · rename_i e; rw [e, setAt_self]; rfl
  · rename_i e; rw [setAt_ne _ _ fun z => e (Slot.hedge.inj z).symm]; exact H.hedges q
theorem step1_hedge (p : Party) : Step1 K (.q (.hedge p)) := fun cd nk cm h Φ F s t u κ r o C H => by
  have nf : ¬ s.Hot (.hedge p) := fun y => let ⟨a, z⟩ := H.ledger.corrupted.2 p y; (C.fair.2.2 p a z).1 rfl
  have P : ∀ t u, (Nm s (.hedge p) ∨ Slot.hedge p ∈ u) → Pushed h s t u (.hedge p) (.h s.names.length) (.hedge p) := fun t u y =>
    ⟨fun kd e => by cases e; exact ⟨trivial, rfl⟩, .inr (.inr ⟨nofun, .inl trivial⟩), fun _ => .inl ⟨p, rfl, rfl⟩, nofun, nofun, nofun,
      fun _ => y.imp id fun z => ⟨nf, fun j w _ => List.mem_singleton.1 w ▸ z, nofun⟩⟩
  rw [RA_q]; simp only [box, boxN, D.V_coin, BSt.give, D.V_ret, H.len]
  cases g : t (.hedge p) with
  | some x =>
    have a := H.drawn.hedge p (by rw [g]; nofun)
    have b : look r.1.hedges p = some x.y := by rw [H.hedges, g]; rfl
    rw [E_lazy_some b, V_draw_some (by rw [g]; nofun), if_pos (a.1.resolve_right fun y => nf ((H.ledger.hot _ a).1 y))]
    exact C.ih _ _ _ _ _ _ _ (H.push rfl rfl (P t u (.inl a)) (H.core.pushOld fun _ => a) ((bytesOf_y x).trans (tv_one (n := .hedge p) nofun rfl g).symm))
  | none =>
    have a : ¬ Nm s (.hedge p) := fun y => (H.core.drawn _ y).2 _ List.mem_cons_self g
    rw [E_lazyY (by rw [H.hedges, g]; rfl), V_draw_none g, if_neg fun y => a ⟨.inl y, nofun⟩]
    refine E_mono _ fun x => fresh_born H g a nofun rfl trivial (fun _ => ⟨nofun, nofun⟩) (H.core.newHedge g x) (C.le _) fun N => ?_
    exact C.ih _ _ _ _ _ _ _ (H.pushNew g (.inl ⟨p, rfl, rfl⟩) (P _ _ (.inr List.mem_cons_self)) N (fun _ _ y => y) (hedges_set H p x)
      ((bytesOf_y x).trans (tv_one (n := .hedge p) nofun rfl (setAt_self ..)).symm))
theorem step1_tree (a : Nat) (c : KCall K) (hc : treeCall c) : Step1 K (.q (.derive a c)) := fun cd nk cm h Φ F s t u κ r o C H => by
  obtain ⟨k1, k2, mk, hk⟩ := C.fair.1
  have f : D.treeK k1 = true ∧ D.treeK k2 = true ∧ cls c = some k1 ∧ (∀ m, ncls (.der m c) = some k2) ∧ c.len = 64 ∧ ¬ (runCall c ∨ seedCall c) ∧
      ∀ tk i j e, c ≠ .coins tk i j e := by
    cases c <;> first | exact hc.elim | (cases mk; exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl, fun y => y.elim id id, nofun⟩)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := f
  obtain ⟨l, tr, nc, nm, nh, nl⟩ := H.ledger.unlabelled C.fair (i := a) rfl hk f1
  have n2 : ncls (.der (s.name a) c) ≠ none := by rw [f4]; nofun
  have cn : look s.cn (s.name a, c) = none := by
    cases g : look s.cn (s.name a, c) with
    | none => rfl
    | some m => obtain ⟨tk, i, j, e, _, _, _, y, _⟩ := H.ledger.cn _ _ _ g; exact absurd y (f7 tk i j e)
  have w := H.core.sec _ c nm (nc.trans f3.symm)
  simp only [whole, cn, if_neg f6] at w
  have P : ∀ t u, (Nm s (.der (s.name a) c) ∨ Slot.row (s.name a) c ∈ u) → Pushed h s t u (.derive a c) (.h s.names.length) (.der (s.name a) c) :=
    fun t u y => ⟨fun kd e => by
        simp only [BQ.hk, mk, Option.map_some, Option.some.injEq] at e; subst e; rw [ShN, if_pos f2]; exact ⟨⟨tr, hc⟩, f4 _⟩,
      .inr (.inr ⟨n2, .inl ⟨tr, hc⟩⟩), fun _ => .inr ⟨a, c, rfl, l, rfl, nc.trans f3.symm⟩, nofun, nofun, nofun,
      fun _ => y.imp id fun z => ⟨nh, fun j w _ => List.mem_singleton.1 w ▸ z, nofun⟩⟩
  rw [RA_q]; simp only [box, boxN, if_pos hc, V_roL, BSt.give, D.V_ret, H.len, H.val, f5]
  cases g : t (.row (s.name a) c) with
  | some x =>
    have b : KN.der (s.name a) c ∈ s.names := (H.drawn.row _ c (by rw [g]; nofun)).elim
      (fun y => by cases e : s.name a <;> rw [e] at y tr <;> first | exact y.elim | exact tr.elim) fun y => (y.2.resolve_left fun z => z nl).1 hc
    rw [L_some (w.trans g), V_draw_some (by rw [g]; nofun), if_pos b]
    exact C.ih _ _ _ _ _ _ _ (H.push rfl rfl (P t u (.inl ⟨.inl b, n2⟩)) (H.core.pushOld fun _ => ⟨.inl b, n2⟩) (tv_one n2 rfl g).symm)
  | none =>
    have b : ¬ Nm s (.der (s.name a) c) := fun y => (H.core.drawn _ y).2 _ List.mem_cons_self g
    rw [L_none (w.trans g), V_draw_none g, if_neg fun y => b ⟨.inl y, n2⟩]
    refine E_mono _ fun x => fresh_born H g b n2 rfl (.inl ⟨hc, nl⟩) (fun _ => ⟨fun y => der_ne _ _ (Slot.row.inj y).1, nofun⟩)
      ((H.core.newRow (z := x) nm (nc.trans f3.symm) (fun _ => keep g) (fun j y _ => setAt_ne _ _ y)
        (by simp only [whole, cn, if_neg f6, setAt_self]) fun y => absurd y f6).more fun _ y _ => List.mem_cons_of_mem _ y) (C.le _) fun N => ?_
    exact C.ih _ _ _ _ _ _ _ (H.pushNew g (.inr ⟨_, _, rfl, rfl, nm, hc⟩) (P _ _ (.inr List.mem_cons_self)) N (fun _ _ => D.look_keep (w.trans g))
      (fun p => (H.hedges p).trans (by rw [setAt_ne t (j := .row (s.name a) c) (j' := .hedge p) _ nofun])) (tv_one n2 rfl (setAt_self ..)).symm)

end E2E.AK
