import Model.AK.OneKemB
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {h : HA K} {s s' : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {κ : Nat → Made K} {r : D.RS K} {o : OSt K} {nk cm : Nat}

theorem enc_full {sv tk i j} {e : Made K} {l sh y} (H : Full1 h s t u κ r o) (hl : ∀ y ∈ l, y = (s.names.length, e))
    (hs : sv < s.names.length ∧ isTree (s.name sv) ∧ ncls (s.name sv) = some .sv ∧ Nm s (s.name sv) ∧ look s.lab (s.name sv) = none)
    (hp : e.p = partyAt tk.1 j) (h0 : look s.encs ((s.name sv, tk), i, j) = none) (hc : look s.cn (s.name sv, .coins tk i j y.1) = none)
    (hr : t (.row (s.name sv) (.coins tk i j y.1)) = none) (hj : t (.junk (s.name sv) (.coins tk i j y.1)) = none)
    (nd : ¬ (e.ct ∈ s.made.map (·.2.1) ∨ e.ct ∈ s.decd)) (ky : o.k.keys e.p = some y ∧ K.dec y.2 e.ct = e.k ∧ K.encI y.1 e.m = (e.ct, e.k))
    (h1 : ∀ y ∈ o.shut, y ∈ sh) (h2 : ∀ y ∈ sh, y ∈ o.shut ∨ (y = e ∧ l = [] ∧ (e.ct, bytesOf e.k) ∉ o.tests)) (h3 : l = [] → e ∈ sh) (z : Big) :
    Full1 ((.q (.enc sv tk i j e.p), .a (.ct e.ct s.names.length)) :: h) ((s.enc1 (s.name sv) tk i j y.1 e l).push (.base s.names.length))
      (setAt t (.junk (s.name sv) (.coins tk i j y.1)) (some z)) (.junk (s.name sv) (.coins tk i j y.1) :: u) (upd κ s.names.length e)
      ({ r.1 with ro := (.key (tv s t κ (s.name sv)) (.coins tk i j y.1), setCoins z e.m) :: r.1.ro, vals := r.1.vals ++ [bytesOf e.k] }, r.2)
      { o with shut := sh } := by
  have B := H.ledger; have W := H.drawn
  generalize hn : s.name sv = n at *
  obtain ⟨lk, C⟩ := H.core.newEnc (m := s.names.length) (e := e) hs.2.2.2.1 hs.2.2.2.2 (d := .coins tk i j y.1) hs.2.2.1 (fun w => w.elim id id) hc hr hj
    ⟨H.norow, B.noopn, fun x w => Nat.lt_irrefl _ (B.cn_lt w)⟩ z
  have M : More1 s (s.enc1 n tk i j y.1 e l) := ⟨fun _ => List.mem_cons_of_mem _, fun _ y => y,
    fun x y => (List.mem_cons.1 y).elim (fun z => .inr (z ▸ fun w => nd (.inr w))) .inl⟩
  have k0 : upd κ s.names.length e s.names.length = e := if_pos rfl
  have rw' : ∀ x c, setAt t (.junk n (.coins tk i j y.1)) (some z) (.row x c) = t (.row x c) := fun _ _ => setAt_ne _ _ nofun
  have hg : ∀ p, setAt t (.junk n (.coins tk i j y.1)) (some z) (.hedge p) = t (.hedge p) := fun _ => setAt_ne _ _ nofun
  have C1 := enc_core hl H (C.more (u' := .junk n (.coins tk i j y.1) :: u) fun _ a _ => List.mem_cons_of_mem _ a) k0 hs.2.2.2.2
    (fun c => (rw' _ c).trans (Classical.byContradiction fun w => H.norow c (W.wf.back _ c w))) h1
    fun x w => (h2 x w).elim (H.core.shut x) fun g => g.1 ▸ g.2.2
  have tv' : ∀ {x}, x ∈ s.names ∨ isVal x → tv (s.enc1 n tk i j y.1 e l) (setAt t (.junk n (.coins tk i j y.1)) (some z)) (upd κ s.names.length e) x =
      tv s t κ x := fun {x} hx => by
    rcases hx.elim (B.form x) .inl with w | ⟨m, _, _, rfl, w⟩ | w
    · cases x <;> first | rfl | exact w.elim
    · exact congrArg (fun a : Made K => bytesOf a.k) (if_neg (Nat.ne_of_lt (B.made _ _ _ w).2.2.1))
    · have a : Nm s x := ⟨.inl (hx.resolve_right fun g => by cases x <;> first | exact w.1 rfl | exact g), w.1⟩
      rw [tv_named w.1, enc_parts hl H a, ← tv_named (κ := κ) w.1, H.core.tv_set hj _ a]
  refine ⟨C1.pushOld fun w => absurd rfl w, enc_ledger hl B ⟨hs.1, hn, hs.2.1⟩ hp h0 hc (fun w => nd (.inr w)) ⟨ky.1, rfl, ky.2⟩ h1
      (fun x w => (h2 x w).imp id fun g => ⟨g.1, g.2.1⟩) h3,
    Drawn.push' (s := s.enc1 n tk i j y.1 e l) (q := .enc sv tk i j e.p)
      ⟨fun a b i j cx lo hi w => (W.wf.half a b i j cx lo hi w).imp (fun g v => g (enc_shut' v)) fun g v => g (enc_shut' v),
        fun m c w => W.wf.back m c (rw' _ c ▸ w)⟩
      ⟨fun c x w => (setAt_ne _ _ (show Slot.plain (.pub c) ≠ .junk _ _ from nofun)).trans (W.src.pub c x w),
        fun a i j cx lo hi w => (W.src.rows a i j cx lo hi w).more M, fun a ha b hb w => ?_⟩ rfl rfl
      (pushed_key (p := e.p) (c := e.ct) (.inl rfl) (.inl ⟨_, rfl, List.mem_cons_self⟩)
        (fun _ _ _ _ _ _ _ a b => by injection a with _ a1 _ a2 a3; injection b with b1 b2; exact ⟨a1 ▸ a2 ▸ a3 ▸ hp, a3.symm, b1.symm, b2.symm⟩)
        (fun _ _ _ _ _ _ _ a => by cases a) fun _ _ _ a => by cases a)
      (fun m c w => (W.row m c (rw' m c ▸ w)).imp id fun g => ⟨g.1, g.2.imp id fun v => ⟨fun a => List.mem_append_left _ (v.1 a),
        fun tk i j k a => let ⟨sv, b, c, d, f⟩ := v.2 tk i j k a; ⟨sv, b, c, d, List.mem_cons_of_mem _ f⟩⟩⟩)
      (fun m c w => ?_) (fun p w => Nm.push (s := s.enc1 n tk i j y.1 e l) (W.hedge p (hg p ▸ w))) (fun x a b c d => ?_)
      fun x a b => List.mem_cons_of_mem _ (W.rows x a (enc_shut' b)), fun a b i j cx lo hi m w => ?_, H.τ, ?_,
    fun p => by rw [hg]; exact H.hedges p, H.cnt, H.kem⟩
  · rcases List.mem_cons.1 ha with p | p <;> rcases List.mem_cons.1 hb with q | q
    · rw [p, q]
    · exact absurd (.inl (List.mem_map.2 ⟨b, q, by rw [← w, p]⟩)) nd
    · exact absurd (.inl (List.mem_map.2 ⟨a, p, by rw [w, q]⟩)) nd
    · exact W.src.uniq a p b q w
  · show Nm s m ∧ (look (_ :: s.cn) _ ≠ none ∨ _)
    rw [D.look_cons]; split
    · rename_i g; cases g; exact ⟨hs.2.2.2.1, .inl nofun⟩
    · rename_i g; exact W.junk m c (by rwa [setAt_ne _ _ fun v => g (by cases v; rfl)] at w)
  · rw [enc_parts hl H a] at c
    refine List.mem_cons_of_mem _ (W.cold x a b c ?_)
    cases b <;> first | exact d | skip
    exact d.imp (fun g => ⟨g.1, g.2.1, fun v => g.2.2 ((under_hot g.2.1).2 ((under_hot (s := s) g.2.1).1 v))⟩) enc_shut'
  · obtain ⟨p1, p2, p3, x, x', p4, p5, p6⟩ := H.memo a b i j cx lo hi m w
    exact ⟨List.mem_append_left _ p1, List.mem_append_left _ p2, p3.imp id (·.imp (List.mem_append_left _) id), x, x',
      (congrArg (fun v => look _ (Call.key v _)) (tv' (.inl p1))).trans (D.look_keep lk p4),
      (congrArg (fun v => look _ (Call.key v _)) (tv' (.inl p2))).trans (D.look_keep lk p5), (tv' (p3.symm.imp (·.1) id)).trans p6⟩
  · show r.1.vals ++ [_] = (s.names ++ [_]).map _
    rw [H.vals, List.map_append, List.map_congr_left fun x a => (tv' (.inl a)).symm]
    exact congrArg (fun a : Made K => _ ++ [bytesOf a.k]) k0.symm
theorem O_enc (p) (Ψ) : (ko K nk cm o (.enc p)).E Ψ = (D.wk nk o.k p).E fun y => if cm ≤ y.1.cnt p then 0 else (unifT Ky).E fun m =>
    Ψ (if K.dec y.2.2 (K.encI y.2.1 m).1 ≠ (K.encI y.2.1 m).2 ∨ (p ∉ o.corrupted ∧ ((K.encI y.2.1 m).1, bytesOf (K.encI y.2.1 m).2) ∈ o.tests) then
        (.won, { o with won := true })
      else if p ∈ o.corrupted then (.ct y.2.1 (K.encI y.2.1 m).1 (some ⟨p, (K.encI y.2.1 m).1, m, (K.encI y.2.1 m).2⟩), { o with k := D.bump y.1 p })
      else (.ct y.2.1 (K.encI y.2.1 m).1 none, { o with k := D.bump y.1 p, shut := ⟨p, (K.encI y.2.1 m).1, m, (K.encI y.2.1 m).2⟩ :: o.shut })) := by
  show (withKey K.toKem nk o.k p _).E Ψ = _; rw [D.E_withKey]
  refine E_congr _ fun y => ?_
  split
  · exact E_zero_dist _
  · rw [E_map]; rfl
theorem step1_enc (sv tk i j p) : Step1 K (.q (.enc sv tk i j p)) := fun cd nk cm h Φ F s t u κ r o C H => by
  obtain ⟨l, tr, nc, nm, _, nl⟩ := H.ledger.unlabelled C.fair (i := sv) rfl C.fair.1.1 rfl
  have hp : p = partyAt tk.1 j := C.fair.2.1
  rw [RA_q]; simp only [box, boxN]; rw [D.V_ask, D.K_ek]
  cases g : look s.encs ((s.name sv, tk), i, j) with
  | some c =>
    obtain ⟨m, y, rfl, a, b, d⟩ := H.ledger.encs _ _ _ _ _ g
    rw [← hp] at a b
    obtain ⟨_, _, _, ⟨x, k1, _, k2⟩, _⟩ := H.ledger.made _ _ _ a
    obtain rfl : y = x := Option.some.inj (b.symm.trans k1)
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 ((H.core.both _ _).1 (by rw [d]; nofun))
    have w := H.core.sec _ (.coins tk i j y.1) nm nc
    simp only [whole, d, hz, Option.map_some] at w
    rw [← H.val] at w
    rw [D.wk_some (x := y) (by rw [H.kem]; exact b)]
    simp only [w, Option.isSome_some, if_true, encOn]
    rw [D.roAt_some w, D.V_ret, V_ret, coins_set, k2, H.len]
    exact C.ih _ _ _ _ _ _ _ (H.push (q := .enc sv tk i j p) rfl rfl (pushed_key (.inl rfl) (.inl ⟨m, rfl, a⟩)
      (fun _ _ _ _ _ _ _ e e' => by cases e; cases e'; exact ⟨hp, rfl, rfl, rfl⟩) (fun _ _ _ _ _ _ _ e => by cases e) fun _ _ _ e => by cases e)
      (H.core.pushOld fun z => absurd rfl z) rfl)
  | none =>
    dsimp only; rw [V_kask, O_enc]
    refine key_step H p fun y H' ky => ?_
    have hc : look s.cn (s.name sv, .coins tk i j y.2.1) = none := Classical.byContradiction fun z => by
      obtain ⟨m, z⟩ := Option.ne_none_iff_exists'.1 z
      obtain ⟨_, _, _, _, _, _, _, b1, b2, _⟩ := H.ledger.cn _ _ _ z
      cases b1; rw [g] at b2; cases b2
    have hr : t (.row (s.name sv) (.coins tk i j y.2.1)) = none := Classical.byContradiction fun z => by
      rcases H.drawn.row _ _ z with w | ⟨_, w | w⟩
      · revert tr w; cases s.name sv <;> intro a b <;> first | exact a | exact b
      · exact w nl
      · obtain ⟨sv', a, b1, b2, b3⟩ := w.2 _ _ _ _ rfl
        exact C.fair.1.2.1 sv' _ a b3 (H.ledger.same_chain b1 l tr b2)
    have hj : t (.junk (s.name sv) (.coins tk i j y.2.1)) = none := Classical.byContradiction fun z =>
      (H.drawn.junk _ _ z).2.elim (fun w => w hc) fun w => w.elim id id
    have w := H.core.sec _ (.coins tk i j y.2.1) nm nc
    simp only [whole, hc, hr, Option.bind_none, ite_self] at w
    have cn : r.1.cnt = y.1.cnt := H'.cnt
    have vl := H.val sv
    simp only [vl, w, Option.isSome_none, Bool.false_eq_true, if_false, cn]
    split
    · exact le_of_eq' (D.V_fail ..)
    have H2 := H'.keyed (k := D.bump y.1 p) rfl fun _ _ z => z
    unfold encOn
    rw [D.roAt_none (by exact vl ▸ w), coins_twist]
    refine E_mono _ fun m => ?_
    simp only [D.V_ret, coins_set]
    have top : ∀ {f : Big → BAA K × D.RS K} {t u o}, (unifT Big).E (fun z => Φ (f z)) ≤ V nk cm F (.ret (.halt, s)) t u o :=
      Rat.le_trans (E_le_const _ (by decide) fun _ _ => C.le _) (C.halt ..)
    by_cases nw : K.dec y.2.2 (K.encI y.2.1 m).1 ≠ (K.encI y.2.1 m).2 ∨ (p ∉ o.corrupted ∧ ((K.encI y.2.1 m).1, bytesOf (K.encI y.2.1 m).2) ∈ o.tests)
    · rw [if_pos nw]; exact top
    rw [if_neg nw]
    have dk := Classical.not_not.1 fun z => nw (.inl z)
    show (unifT Big).E (fun z => Φ (.a (.ct _ r.1.vals.length), { r.1 with
      ro := (.key (r.1.val sv) _, _) :: r.1.ro, cnt := (D.bump y.1 p).cnt, vals := r.1.vals ++ [_] }, D.kOf (D.bump y.1 p))) ≤ _
    rw [vl, H.len]
    by_cases nd : (K.encI y.2.1 m).1 ∈ s.made.map (·.2.1) ∨ (K.encI y.2.1 m).1 ∈ s.decd
    · by_cases fl : p ∈ o.corrupted
      · rw [if_pos fl]; dsimp only; rw [if_pos nd]; exact top
      · rw [if_neg fl]; dsimp only; rw [if_pos nd]; exact top
    by_cases fl : p ∈ o.corrupted <;> first | rw [if_pos fl] | rw [if_neg fl]
    all_goals dsimp only; rw [if_neg nd, V_draw_none hj]; refine E_mono _ fun z => ?_; rw [V_draw_off, V_ret]
    · exact C.ih _ _ _ _ _ _ _ (enc_full (e := ⟨p, _, m, _⟩) (l := [(_, _)]) (sh := o.shut) H2 (fun _ => List.mem_singleton.1) ⟨l, tr, nc, nm, nl⟩
        hp g hc hr hj nd ⟨ky, dk, rfl⟩ (fun _ a => a) (fun _ => .inl) nofun z)
    · exact C.ih _ _ _ _ _ _ _ (enc_full (e := ⟨p, _, m, _⟩) (l := []) (sh := _ :: o.shut) H2 nofun ⟨l, tr, nc, nm, nl⟩
        hp g hc hr hj nd ⟨ky, dk, rfl⟩ (fun _ => List.mem_cons_of_mem _)
        (fun _ a => (List.mem_cons.1 a).symm.imp id fun b => ⟨b, rfl, fun c => nw (.inr ⟨fl, c⟩)⟩) (fun _ => List.mem_cons_self) z)

end E2E.AK
