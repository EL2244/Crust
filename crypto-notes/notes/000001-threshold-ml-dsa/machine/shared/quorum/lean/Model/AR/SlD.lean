import Model.AR.SlC
set_option linter.unusedSimpArgs false
namespace E2E.AR.Se
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist E2E.AR
variable {K : Kem1} {s b d : ISt K} {c : Cx} {x : SB K} {z : RW K} {σ : Sh K}
attribute [local irreducible] unifT ISt.send ISt.call

theorem wk_of (so : Sound x) : Wk x.1 := ⟨so.opened, so.own, so.cls, so.tagop, so.hsec, so.sent⟩
theorem sound_of (so : Sound x) (F : Fr x.1 b) (W : Wk b) (hd : b.due = []) (L : AK.LSt K) : Sound0 (b, { x.2 with L := L }) := by
  have e2 : b.encs = x.1.encs := by rw [F.eq]
  have e3 : b.made = x.1.made := by rw [F.eq]
  have e5 : b.seen = x.1.seen := by rw [F.eq]
  exact { inj := fun c c' u u' a a' q q' => so.inj c c' u u' a a' ((F.apart c a).symm.trans q) ((F.apart c' a').symm.trans q')
          seen := fun c u a q => e5 ▸ so.seen c u a ((F.apart c a).symm.trans q)
          nonce := fun n e l u q => let r := so.nonce n e l u ((F.nonce n e l).symm.trans q)
            ⟨e5 ▸ r.1, fun n' e' l' u' q' => r.2 n' e' l' u' ((F.nonce n' e' l').symm.trans q')⟩
          made := fun e he => let ⟨a, h1, h2⟩ := so.made e (e3 ▸ he); ⟨a, (F.grow x.2).lt h1, h2⟩
          made_inj := by dsimp only; rw [e3]; exact so.made_inj, kem := by dsimp only; rw [e3]; exact so.kem
          enc := by dsimp only; rw [e2, e3]; exact so.enc, encTo := by dsimp only; rw [e2]; exact so.encTo
          opened := W.opened, own := W.own, due := hd, cls := W.cls, tagop := W.tagop, hsec := W.hsec, sent := W.sent }
theorem sl_for {y : SB K} {e n} (h : For x e n) (g : Grow x y) : For y e n := by
  obtain ⟨a, r, b1, b2, b3⟩ := h
  refine ⟨fun u hu => ⟨g.lt (a u hu).1, by rw [g.name (a u hu).1]; exact (a u hu).2⟩, r, b1, fun u hu => ?_, b3⟩
  rw [List.map_congr_left (g := fun u => (u.1, x.1.name u.2)) fun u hu => by rw [g.name (a u hu).1]] at hu
  exact (b2 u hu).grow g
theorem sl_fits {y : SB K} {n u} (h : Fits x n u) (g : Grow x y) : Fits y n u := by
  have lf : ∀ {a}, Leaf x a → Leaf y a := fun h => h.imp_right fun ⟨m, a, b⟩ => ⟨m, a, g.lt b⟩
  cases n <;> first | exact ⟨h.1, lf h.2.1, lf h.2.2.1, h.2.2.2.1, h.2.2.2.2.grow g⟩ | exact ⟨lf h.1, h.2⟩
def withCold (x : SB K) (b : ISt K) (C : List AK.Await) : SB K := (b, { x.2 with L := { x.2.L with cold := C } })
theorem lbl_of (so : Sound x) (F : Fr x.1 b) {C : List AK.Await} (g : Grow x (withCold x b C)) {l} (en : b.names = x.1.names ++ l)
    (np : ∀ n ∈ l, isPair n = false) (pd : ∀ e ∈ b.pend, e.sk ∈ b.names) (sub : ∀ e ∈ x.2.L.cold, e ∈ C)
    (cov : ∀ th i w ids u, .vk th i w ids u ∈ l → ∀ a ∈ ids.zip u, b.Known th i w a ∨
      ∃ e ∈ C, For (withCold x b C) e (.vk th i w ids u) ∧ e.x.1 = a.1 ∧ b.name e.x.2 = a.2)
    (new : ∀ e ∈ C, e ∈ x.2.L.cold ∨ (e.x ∈ e.l ∧ isPair (b.name e.x.2) = true ∧ ∃ n ∈ b.names, For (withCold x b C) e n)) :
    Lbl (withCold x b C) := by
  have e2 : b.encs = x.1.encs := by rw [F.eq]
  have e3 : b.made = x.1.made := by rw [F.eq]
  have L := so.lab
  have nm : ∀ {h}, h < x.1.names.length → b.name h = x.1.name h := fun h => g.name h
  have lt : ∀ {e}, e ∈ x.2.L.cold → e.x.2 < x.1.names.length := fun he => let ⟨a, _, _, _, f⟩ := L.cold _ he; (f.1 _ a).1
  refine ⟨fun h n q => ?_, fun h q => ?_, fun n h m q => ?_, fun e he => ?_, fun h n q p o => L.hot h n q p ?_, e3.trans L.made,
    fun k i j q v a => L.encs k i j q v (e2 ▸ a), fun e he => (congrArg (look · _) e2).trans (L.back e he), fun e he => L.log e (e3 ▸ he),
    fun m q => ⟨g.lt (L.opn m q).1, fun k i j p ct a => ((L.opn m q).2 k i j p ct (e2 ▸ a)).imp_right (·.grow g)⟩,
    fun k i j q e => by have := L.aim k i j q e; rw [← e2] at this; exact this, fun k i j e v a => L.tos k i j e v (e2 ▸ a),
    fun th i w ids u m a ha => ?_, pd, fun e he => (new e he).elim (fun he => ?_) id⟩
  · obtain ⟨a, f⟩ := L.fits h n q
    exact ⟨g.lt a, by rw [g.name a]; exact sl_fits f g⟩
  · by_cases c : h < x.1.names.length
    · exact L.pairs h (by rw [← g.name c]; exact q)
    · have q : isPair (b.name h) = true := q
      simp only [ISt.name, en, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt c)] at q
      cases e : l[h - x.1.names.length]? with
      | none => rw [e] at q; cases q
      | some n => rw [e] at q; rw [Option.getD_some, np n (List.mem_of_getElem? e)] at q; cases q
  · exact ⟨(L.memo n h m q).1, (L.memo n h m q).2.imp_right fun a => ⟨a.1.grow g, a.2⟩⟩
  · exact ⟨(L.lab e he).1.grow g, (L.lab e he).2.imp_right fun ⟨h, a, f⟩ => ⟨h, g.lt a, by rw [g.name a]; exact f⟩⟩
  · cases n <;> first | exact o | cases p
  · rcases List.mem_append.1 (en ▸ (show _ ∈ b.names from m)) with m | m
    · exact (L.cover th i w ids u m a ha).imp F.known fun ⟨e, he, f, a1, a2⟩ => ⟨e, sub e he, sl_for f g, a1, (nm (lt he)).trans a2⟩
    · exact cov th i w ids u m a ha
  · obtain ⟨a1, a2, n, a3, a4⟩ := L.cold e he
    exact ⟨a1, by rw [g.name (lt he)]; exact a2, n, g.mem a3, sl_for a4 g⟩
theorem lbl_same (so : Sound x) (F : Fr x.1 b) (en : b.names = x.1.names) (pd : ∀ e ∈ b.pend, e ∈ x.1.pend ∨ e.sk ∈ x.1.names) : Lbl (b, x.2) :=
  lbl_of (C := x.2.L.cold) (l := []) so F (F.grow x.2) (by rw [en, List.append_nil]) nofun
    (fun e he => en ▸ (pd e he).elim (so.lab.pend e) id) (fun _ q => q) nofun fun _ q => .inl q
noncomputable def kem0 (K : Kem1) (nk cm : Nat) : Step (RO.KSt K.toKem) (KemQ K.toKem) (KemA K.toKem) := (kemSys K.toKem nk cm false).step
/-- A step of the store raised by a program below, and the labels L. -/
def Runs (nk cm : Nat) (d : Dist (BA K × SB K)) (T : KP K (BA K × ISt K)) (k : KL K) (L : AK.LSt K) : Prop := ∀ F : BA K × SB K → Rat,
  d.E F = (T.run (kem0 K nk cm) k.toKSt).E fun r => F (r.1.1, (r.1.2, { k with toKSt := r.2, L := L }))
def Thru : BQ K → Prop | .eval _ (.vtag ..) => True | .seal .. => True | .vkey .. => True | _ => False
theorem low_E {bx nk cm} {q : BQ K} (hq : Thru q) (x : SB K) {γ : Type} (f : BA K → AK.XP K γ) (F : γ × SB K → Rat) :
    ((AK.low (.q q) f).run (kx bx nk cm) x).E F = ((bx x.1 q).run (kem0 K nk cm) x.2.toKSt).E fun r =>
      ((f r.1.1).run (kx bx nk cm) (r.1.2, { x.2 with toKSt := r.2 })).E F := by
  have e : (AK.boxX bx nk cm).step (x.1, x.2.toKSt, x.2.log) (.q q) = ((bx x.1 q).run (kem0 K nk cm) x.2.toKSt).map
      fun r => (.a r.1.1, r.1.2, r.2, x.2.log) := by cases q <;> first | exact hq.elim | rfl
  refine (E_bind _ _ _).trans ((E_map _ _ _).trans ?_)
  rw [e]; exact E_map _ _ _
theorem runs_pass {bx nk cm} {q : BQ K} (hq : Thru q) (hv : ∀ th i w l, q ≠ .vkey th i w l) (x : SB K) :
    Runs nk cm (ks bx nk cm x q) (bx x.1 q) x.2 x.2.L := fun F => by
  have e : AK.boxL x.2.L (.q q) = AK.low (.q q) fun a => .ret (.a a, x.2.L) := by
    cases q <;> first | exact hq.elim | rfl | exact absurd rfl (hv _ _ _ _)
  simp only [ks, ksA, E_bind, E_map, e, low_E hq, Prog.run, E_pure]; rfl
theorem Thru.echo {q : BQ K} (h : Thru q) : echoQ q = false := by
  cases q with
  | eval _ c => cases c <;> first | rfl | exact h.elim
  | check => exact h.elim
  | _ => rfl
theorem same_eq (h : Same x z) : z.x = (re x.1 z.x.1.τ z.x.1.pend, x.2) := h.rest
structure Res (x : SB K) (z : RW K) (Q : BA K → ISt K → List (Pend K) → Prop) (r r' : BA K × ISt K) : Prop where
  ans : r'.1 = r.1
  eq : r'.2 = re r.2 z.x.1.τ r'.2.pend
  fr : Fr x.1 r.2
  wk : Wk r.2
  due : r.2.due = []
  pend : r.2.pend.map blankP = r'.2.pend.map blankP
  fail : r.2.pend.filter (isFail ·.sk) = r'.2.pend.filter (isFail ·.sk)
  out : Q r.1 r.2 r'.2.pend
theorem tri_run {γ : Type} (hs : Same x z) (so : Sound x) {q q' : BQ K} {k : BA K → BP K γ} {Q : BA K → ISt K → List (Pend K) → Prop}
    (hk : ∀ a, k a = Prog.fail ∨ ∃ v, k a = .ret v) {T T' L} (e1 : Runs c.nk c.cm (c.st K x q) T x.2 L)
    (e2 : Runs c.nk c.cm (kst K c.cd c.nk c.cm z.x q') T' x.2 L)
    (e : locImpl c.cd c.nk c.cm σ.shown z.x q' = .coin (kst K c.cd c.nk c.cm z.x q') .ret) (lg : LGrow x.1.names.length x.2.L L)
    (lb : ∀ a b pd, Fr x.1 b → Q a b pd → Lbl (b, { x.2 with L := L })) (h : PC (Res x z Q) T T') :
    Tri c No (.ask q k) (loc c.cd c.nk c.cm σ (.ask q' k)) x z fun v y v' z' =>
      v' = v ∧ SealStep x z y z' ∧ y.2 = { x.2 with L := L } ∧ ∃ a, k a = .ret v ∧ Q a y.1 z'.x.1.pend := fun f g H _ H3 _ => by
  have r : (runR c (loc c.cd c.nk c.cm σ (.ask q' k)) z).E g = (kst K c.cd c.nk c.cm z.x q').E fun r =>
      (runR c (loc c.cd c.nk c.cm σ (k r.1)) { z with x := r.2 }).E g := by
    simp only [runR, loc, Prog.via, e, Prog.bind, Prog.run, E_map, E_bind]
  rw [r]
  simp only [Prog.run, E_bind]
  rw [e1, e2]
  refine h _ _ _ _ (fun a a' p => ?_) fun _ => E_nonneg _ H3
  dsimp only; rw [p.ans]
  rcases hk a.1 with e | ⟨v, e⟩ <;> rw [e]
  · simpa [Prog.fail, Prog.run] using E_nonneg _ H3
  · simp only [runR, loc, Prog.via, Prog.run, E_map, E_pure]
    have t : a.2.τ = x.1.τ := by rw [p.fr.eq]
    refine H (v, (a.2, { x.2 with L := L })) (v, { z with x := (a'.2, { x.2 with L := L }) })
      ⟨rfl, ⟨hs.step (t.trans hs.tau) ?_ p.pend p.fail rfl p.fr.hidE (by rw [p.fr.eq]), p.fr.growL _ _ lg,
      ⟨sound_of so p.fr p.wk p.due L, lb _ _ _ p.fr p.out⟩, rfl, t⟩, rfl, a.1, e, p.out⟩
    · have : a'.2.τ = z.x.1.τ := by rw [p.eq]; rfl
      dsimp only; rw [this]; exact Prod.ext p.eq rfl
theorem tri_call {γ : Type} (hs : Same x z) (so : Sound x) {q q' : BQ K} {k : BA K → BP K γ} {Q : BA K → ISt K → List (Pend K) → Prop}
    (hk : ∀ a, k a = Prog.fail ∨ ∃ v, k a = .ret v) (hq : (Thru q ∧ ∀ th i w l, q ≠ .vkey th i w l) ∧ Thru q' ∧ ∀ th i w l, q' ≠ .vkey th i w l)
    (e : locImpl c.cd c.nk c.cm σ.shown z.x q' = .coin (kst K c.cd c.nk c.cm z.x q') .ret)
    (lb : ∀ a b pd, Q a b pd → b.names = x.1.names ∧ ∀ e ∈ b.pend, e ∈ x.1.pend ∨ e.sk ∈ x.1.names)
    (h : PC (Res x z Q) (boxI c.cd true x.1 q) (boxI c.cd true (re x.1 z.x.1.τ z.x.1.pend) q')) :
    Tri c No (.ask q k) (loc c.cd c.nk c.cm σ (.ask q' k)) x z fun v y v' z' =>
      v' = v ∧ SealStep x z y z' ∧ y.2 = x.2 ∧ ∃ a, k a = .ret v ∧ Q a y.1 z'.x.1.pend := by
  refine tri_run (L := x.2.L) hs so hk ?_ ?_ e (.refl _ _) (fun a b pd F o => lbl_same so F (lb a b pd o).1 (lb a b pd o).2) h
  · have := runs_pass (bx := RO.early (boxI c.cd true)) (nk := c.nk) (cm := c.cm) hq.1.1 hq.1.2 x
    rwa [early_eq hq.1.1.echo] at this
  · have := runs_pass (bx := boxI c.cd true) (nk := c.nk) (cm := c.cm) hq.2.1 hq.2.2 (re x.1 z.x.1.τ z.x.1.pend, x.2)
    rwa [← same_eq hs, show z.x.2 = x.2 by rw [same_eq hs], show z.x.1 = re x.1 z.x.1.τ z.x.1.pend from congrArg (·.1) (same_eq hs)] at this
theorem res_of (hs : Same x z) {Q : BA K → ISt K → List (Pend K) → Prop} {a : BA K} (F : Fr x.1 b) (W : Wk b) (hd : b.due = [])
    (ep : b.pend = x.1.pend) (h : Q a b z.x.1.pend) : Res x z Q (a, b) (a, re b z.x.1.τ z.x.1.pend) :=
  ⟨rfl, rfl, F, W, hd, ep ▸ hs.pend, ep ▸ hs.fail, h⟩
theorem due_ro (e : b = { s with ro := b.ro }) : b.due = s.due := due_congr (by rw [e]) (fun _ _ _ _ _ => by rw [e]) fun _ => by rw [e]

theorem tri_vtag (hs : Same x z) (so : Sound x) (h : Nat) (i j : Id) (th : Y) (w : Wt)
    (hp : ∀ n ∈ dueAt x.1 (x.1.name h, .vtag i j th w), x.1.pend.filter (·.sk = n) = z.x.1.pend.filter (·.sk = n)) :
    Tri c No (getBig (.eval h (.vtag i j th w))) (loc c.cd c.nk c.cm σ (getBig (.eval h (.vtag i j th w)))) x z fun a y b v =>
      b = a ∧ SealStep x z y v ∧ VtagOut x z h (.vtag i j th w) y v := fun f g H D H3 H4 => by
  refine tri_call (Q := fun _ b pd => VtagOut x z h (.vtag i j th w) (b, x.2) { z with x := ({ z.x.1 with pend := pd }, z.x.2) }) hs so
    (fun a => by cases a <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩) (by exact ⟨⟨trivial, nofun⟩, trivial, nofun⟩) rfl
    (fun _ _ _ o => ⟨o.names, fun _ q => .inl (o.pend.1 ▸ q)⟩) ?_ f g (fun r r' ⟨a1, a2, _, _, _, o⟩ => H r r'
      ⟨a1, a2, o.names, o.pend, o.link, o.priv, o.sent, o.vk, o.opened⟩) D H3 H4
  simp only [boxI]
  rw [show (re x.1 z.x.1.τ z.x.1.pend).name h = x.1.name h from rfl]
  have sec : isVal (x.1.name h) = false → PC (Res x z fun _ b pd => VtagOut x z h (.vtag i j th w) (b, x.2)
      { z with x := ({ z.x.1 with pend := pd }, z.x.2) }) (x.1.send c.cd (x.1.name h) (.vtag i j th w) fun s u => .ret (.big u, s))
      ((re x.1 z.x.1.τ z.x.1.pend).send c.cd (x.1.name h) (.vtag i j th w) fun s u => .ret (.big u, s)) := fun nv =>
    pc_send c.cd _ _ (wk_of so) nv hp fun b a S => .ret (res_of hs S.fr S.wk (S.due so.due) (by rw [S.eq])
      ⟨by rw [S.eq], ⟨by rw [S.eq], rfl⟩, by rw [S.eq], S.priv, by rw [valAt_sec _ nv]; exact S.sent, S.vk, S.new⟩)
  cases e : x.1.name h with
  | val v =>
    have d0 : dueAt x.1 (x.1.name h, .vtag i j th w) = [] := if_neg fun q => by rw [e] at q; cases q.1
    exact PC.call _ _ rfl rfl rfl (wk_of so) fun b u F W eb q => .ret (res_of hs F W ((due_ro eb).trans so.due) (by rw [eb])
      ⟨by rw [eb], ⟨by rw [eb], rfl⟩, by rw [eb], fun _ _ q => .inl (by rw [eb] at q; exact q), by rw [e]; simp [valAt, q],
        fun _ _ _ _ _ => by rw [d0, eb]; simp, fun _ q _ => .inl (by rw [eb] at q; exact q)⟩)
  | _ => have := sec (by rw [e]; rfl); rw [e] at this; exact this

end E2E.AR.Se
