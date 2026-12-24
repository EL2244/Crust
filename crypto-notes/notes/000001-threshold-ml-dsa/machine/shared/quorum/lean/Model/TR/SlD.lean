import Model.TR.SlC
set_option linter.unusedSimpArgs false
namespace E2E.TR.Se
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist E2E.TR
variable {K : Kem1} [Tb K] {s b d : ISt K} {α β : Type} {R : α → β → Prop} {c : Cx} {x : SB K} {z : RW K} {σ : Sh K}
attribute [local irreducible] unifT ISt.send ISt.callG

theorem wk_of (so : Sound x) : Wk x.1 := ⟨so.opened, so.own, so.cls, so.tagop, so.hsec, so.sent⟩
theorem sound_of (so : Sound x) (F : Fr x.1 b) (W : Wk b) (hd : b.due = []) : Sound (b, x.2) := by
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
theorem tri_call {γ : Type} (hs : Same x z) (so : Sound x) {q q' : BQ K} {k : BA K → BP K γ} {Q : BA K → ISt K → List (Pend K) → Prop}
    (hk : ∀ a, k a = Prog.fail ∨ ∃ v, k a = .ret v) (hq : echoQ q = false)
    (e : locImpl c.cd c.nk c.cm σ.shown z.x q' = .coin (kst K c.cd c.nk c.cm z.x q') .ret)
    (h : PC (Res x z Q) (boxG c.cd true x.1 q) (boxG c.cd true (re x.1 z.x.1.τ z.x.1.pend) q')) :
    Tri c No (.ask q k) (loc c.cd c.nk c.cm σ (.ask q' k)) x z fun v y v' z' =>
      v' = v ∧ SealStep x z y z' ∧ y.2 = x.2 ∧ ∃ a, k a = .ret v ∧ Q a y.1 z'.x.1.pend := fun f g H _ H3 _ => by
  have st : ∀ (u : SB K) (q : BQ K) (F : BA K × SB K → Rat), (kst K c.cd c.nk c.cm u q).E F =
      ((boxG c.cd true u.1 q).run (kemSys K.toKem c.nk c.cm false).step u.2).E fun r => F (r.1.1, (r.1.2, r.2)) := fun _ _ _ => E_map _ _ _
  have r : (runR c (loc c.cd c.nk c.cm σ (.ask q' k)) z).E g = (kst K c.cd c.nk c.cm z.x q').E fun r =>
      (runR c (loc c.cd c.nk c.cm σ (k r.1)) { z with x := r.2 }).E g := by
    simp only [runR, loc, Prog.via, e, Prog.bind, Prog.run, E_map, E_bind]
  rw [r]
  simp only [Prog.run, E_bind]
  rw [show c.st K x q = kst K c.cd c.nk c.cm x q from kse_eq hq x, st, st, same_eq hs]
  refine h _ x.2 _ _ (fun a a' p => ?_) fun _ => E_nonneg _ H3
  dsimp only; rw [p.ans]
  rcases hk a.1 with e | ⟨v, e⟩ <;> rw [e]
  · simpa [Prog.fail, Prog.run] using E_nonneg _ H3
  · simp only [runR, loc, Prog.via, Prog.run, E_map, E_pure]
    have t : a.2.τ = x.1.τ := by rw [p.fr.eq]
    refine H (v, (a.2, x.2)) (v, { z with x := (a'.2, x.2) }) ⟨rfl, ⟨hs.step (t.trans hs.tau) ?_ p.pend p.fail rfl p.fr.hidE (by rw [p.fr.eq]), p.fr.grow _,
      sound_of so p.fr p.wk p.due, rfl, t⟩, rfl, a.1, e, p.out⟩
    · have : a'.2.τ = z.x.1.τ := by rw [p.eq]; rfl
      dsimp only; rw [this]; exact Prod.ext p.eq rfl
theorem res_of (hs : Same x z) {Q : BA K → ISt K → List (Pend K) → Prop} {a : BA K} (F : Fr x.1 b) (W : Wk b) (hd : b.due = [])
    (ep : b.pend = x.1.pend) (h : Q a b z.x.1.pend) : Res x z Q (a, b) (a, re b z.x.1.τ z.x.1.pend) :=
  ⟨rfl, rfl, F, W, hd, ep ▸ hs.pend, ep ▸ hs.fail, h⟩
theorem due_ro (e : b = { s with ro := b.ro }) : b.due = s.due := due_congr (by rw [e]) (fun _ _ _ _ _ => by rw [e]) fun _ => by rw [e]

theorem tri_vtag (hs : Same x z) (so : Sound x) (h : Nat) (i j : Id) (th : Y) (w : Wt)
    (hp : ∀ n ∈ dueAt x.1 (x.1.name h, .vtag i j th w), x.1.pend.filter (·.sk = n) = z.x.1.pend.filter (·.sk = n)) :
    Tri c No (getBig (.eval h (.vtag i j th w))) (loc c.cd c.nk c.cm σ (getBig (.eval h (.vtag i j th w)))) x z fun a y b v =>
      b = a ∧ SealStep x z y v ∧ VtagOut x z h (.vtag i j th w) y v := fun f g H D H3 H4 => by
  refine tri_call (Q := fun _ b pd => VtagOut x z h (.vtag i j th w) (b, x.2) { z with x := ({ z.x.1 with pend := pd }, z.x.2) }) hs so
    (fun a => by cases a <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩) rfl rfl ?_ f g (fun r r' ⟨a1, a2, _, _, _, o⟩ => H r r'
      ⟨a1, a2, o.names, o.pend, o.link, o.priv, o.sent, o.vk, o.opened⟩) D H3 H4
  simp only [boxG]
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

theorem pc_comps (th : Y) (i : Id) (w : Wt) (t pd) (k : KS K) : ∀ (l : List (Id × KN K)) (s : ISt K), Wk s →
    ∀ {f : ISt K → List (Id × KN K) → KP K α} {f' : ISt K → List (Id × KN K) → KP K β},
    (∀ b r, Fr s b → Wk b → b = { s with ro := b.ro } → r.length = l.length → (∀ e ∈ l.zip r, CompN (b, k) th i w e.1 e.2) →
      PC R (f b r) (f' (re b t pd) r)) → PC R (ISt.compsG th i w l s f) (ISt.compsG th i w l (re s t pd) f')
  | [], s, W, _, _, h => h s [] (.refl s) W rfl rfl fun _ q => nomatch q
  | (j, n) :: l, s, W, f, f', h => by
    have step : ∀ s₁ u, Fr s s₁ → Wk s₁ → s₁ = { s with ro := s₁.ro } → CompN (s₁, k) th i w (j, n) u →
        PC R (ISt.compsG th i w l s₁ fun s r => f s (u :: r)) (ISt.compsG th i w l (re s₁ t pd) fun s r => f' s (u :: r)) :=
      fun s₁ u F W₁ e c₁ => pc_comps th i w t pd k l s₁ W₁ fun b r F' W' e' hl hz => h b _ (F.trans F') W' (by rw [e', e]) (by simp [hl])
        fun a ha => (List.mem_cons.1 ha).elim (fun q => q ▸ c₁.grow (F'.grow k)) (hz a)
    cases n with
    | val v => exact PC.call t pd rfl rfl rfl W fun b u F W' e q => step b _ F W' e ⟨u, q, rfl⟩
    | _ => exact step s _ (.refl s) W rfl rfl
theorem comps_fn {y : SB K} {th i w} : ∀ {l r r' : List (Id × KN K)}, r.length = l.length → r'.length = l.length →
    (∀ e ∈ l.zip r, CompN y th i w e.1 e.2) → (∀ e ∈ l.zip r', CompN y th i w e.1 e.2) → r = r'
  | [], [], [], _, _, _, _ => rfl
  | a :: l, u :: r, u' :: r', h, h', g, g' => by
    rw [show u = u' from (g (a, u) List.mem_cons_self).fn (g' (a, u') List.mem_cons_self), comps_fn (by simpa using h) (by simpa using h')
      (fun e he => g e (List.mem_cons_of_mem _ he)) fun e he => g' e (List.mem_cons_of_mem _ he)]
theorem tri_vkey (hs : Same x z) (so : Sound x) (th : Y) (i : Id) (w : Wt) (l : List (Id × Nat))
    (one : ∀ ids u, .vk th i w ids u ∈ x.1.names → look x.1.opened (.vk th i w ids u) = none → ∃ r : List (Id × KN K),
      r.length = l.length ∧ (∀ e ∈ (l.map fun a => (a.1, x.1.name a.2)).zip r, CompN x th i w e.1 e.2) ∧
      ids = r.map (·.1) ∧ u = r.map (·.2)) :
    Tri c No (getH (.vkey th i w l)) (loc c.cd c.nk c.cm σ (getH (.vkey th i w l))) x z fun k y k' v =>
      k' = k ∧ SealStep x z y v ∧ VkeyOut x z th i w l k y v := fun f g H D H3 H4 => by
  refine tri_call (Q := fun a b pd => a = .h x.1.names.length ∧ VkeyOut x z th i w l x.1.names.length (b, x.2)
      { z with x := ({ z.x.1 with pend := pd }, z.x.2) }) hs so
    (fun a => by cases a <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩) rfl rfl ?_ f g (fun r r' ⟨a1, a2, a3, a, a4, a5, o⟩ => H r r' ?_) D H3 H4
  rotate_left
  · subst a5; injection a4 with a4
    obtain ⟨u, y1, y2⟩ := r; dsimp only at a3 a4 o; subst a3 a4
    exact ⟨a1, a2, rfl, o.names, o.name, o.priv, o.pend, o.link, o.opened⟩
  simp only [boxG]
  refine pc_comps th i w _ _ x.2 _ x.1 (wk_of so) fun b r F W e hl hz => ?_
  simp only [re_bytes, re_known, re_tagOf, show (re b z.x.1.τ z.x.1.pend).names = b.names from rfl]
  have en : b.names = x.1.names := by rw [e]
  have eo : b.opened = x.1.opened := by rw [e]
  have db := (due_ro e).trans so.due
  generalize hn : (KN.vk th i w (r.map (·.1)) (r.map (·.2)) : KN K) = n
  have nm : ∀ o, ISt.name { b with names := b.names ++ [n], opened := o } x.1.names.length = n := fun o => by simp [ISt.name, en]
  have cm : ∀ o, Fr b { b with names := b.names ++ [n], opened := o } → ∃ r : List (Id × KN K), r.length = l.length ∧
      (∀ e ∈ (l.map fun u => (u.1, x.1.name u.2)).zip r, CompN ({ b with names := b.names ++ [n], opened := o }, x.2) th i w e.1 e.2) ∧
      ISt.name { b with names := b.names ++ [n], opened := o } x.1.names.length = .vk th i w (r.map (·.1)) (r.map (·.2)) := fun o F' =>
    ⟨r, by simpa using hl, fun a ha => (hz a ha).grow (F'.grow _), (nm o).trans hn.symm⟩
  have bn : b.bytes n = look b.opened n := by rw [← hn]; rfl
  have zr : (r.map (·.1)).zip (r.map (·.2)) = r := by rw [List.zip_map', List.map_id']
  have Fs : Fr b { b with names := b.names ++ [n] } := Fr.shell b [n] (fun _ q => q) _
  split
  · rename_i hc
    have ho : look b.opened n = none := bn ▸ hc.1
    have F2 : Fr b { b with names := b.names ++ [n], opened := (n, sumOf (r.map (b.tagOf th i w))) :: b.opened } :=
      Fs.trans (.addOp (x := (n, _)) ho fun q => absurd (by rw [← hn]; rfl) q)
    refine .ret (res_of hs (b := { b with names := b.names ++ [n], opened := (n, sumOf (r.map (b.tagOf th i w))) :: b.opened }) (F.trans F2) ?_
      (due_nil.2 fun m ⟨d1, th', i', w', ids, u, q, o, d2⟩ => ?_) (by rw [e])
      ⟨by rw [en], rfl, by rw [nm, en], cm _ F2, by rw [e], ⟨by rw [e], rfl⟩, by rw [e],
        .inr (by rw [nm]; exact ⟨en ▸ hc.2.1, eo ▸ ho, _, by rw [eo]⟩)⟩)
    · subst hn; exact W.addVk _ ho [_] (by simp) fun u hu => hc.2.2 u (zr ▸ hu)
    · have ne : n ≠ m := fun q => by rw [← q, bx_self] at o; cases o
      exact due_nil.1 db m ⟨(List.mem_append.1 d1).resolve_right fun q => ne (List.mem_singleton.1 q).symm, th', i', w', ids, u, q,
        (bx_ne ne).symm.trans o, d2⟩
  rename_i hc
  have alone : n ∈ b.names ∨ b.waiting th i w = [] := byContradiction fun q => by
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ fun z => q (.inr z)
    have hm := List.mem_filter.1 (List.mem_eraseDups.1 hm)
    cases m with
    | vk th' i' w' ids u =>
      obtain ⟨rfl, rfl, rfl, o⟩ := _root_.of_decide_eq_true hm.2
      obtain ⟨r', a1, a2, rfl, rfl⟩ := one ids u (en ▸ hm.1) (eo ▸ o)
      have := comps_fn (y := (b, x.2)) hl (by simpa using a1) hz fun a ha => (a2 a ha).grow (F.grow x.2)
      exact q (.inl (by rw [← hn, this]; exact hm.1))
    | _ => simp at hm
  rw [if_pos alone, if_pos (show n ∈ b.names ∨ (re b z.x.1.τ z.x.1.pend).waiting th i w = [] from alone)]
  refine .ret (res_of hs (b := { b with names := b.names ++ [n] }) (F.trans Fs)
    ⟨fun m v q => (W.opened m v q).imp_right fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ => ⟨a1, a2, a3, a4, a5, a6, List.mem_append_left _ a7, a8⟩,
      W.own, W.cls, W.tagop, W.hsec, W.sent.push rfl rfl (fun _ _ q => q) fun _ _ _ _ _ m => by simp [← hn] at m⟩ (due_nil.2 fun m ⟨d1, th', i', w', ids, u, q, o, d2⟩ => ?_) (by rw [e])
    ⟨by rw [en], rfl, by rw [nm, en], cm _ Fs, by rw [e], ⟨by rw [e], rfl⟩, by rw [e], .inl eo⟩)
  by_cases hm : m ∈ b.names
  · exact due_nil.1 db m ⟨hm, th', i', w', ids, u, q, o, d2⟩
  · have : m = n := List.mem_singleton.1 ((List.mem_append.1 d1).resolve_left hm)
    subst this
    rw [← hn] at q; cases q
    exact hc ⟨bn ▸ o, hm, fun a ha => d2 a (zr.symm ▸ ha)⟩

end E2E.TR.Se
