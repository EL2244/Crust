import Coordinator.GFit
import Coordinator.LFormC
import Honest.FBatA
/-! The rounds 19 and 20. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

theorem ps_fit {F : Type} [Lean.Grind.Field F] {pt : Place → F} {G : List Place} {f m : Nat} {e : Place → List F} (d : MM.Distinct pt G) (l : f + 1 ≤ G.length)
    (h : FitAll pt f G e 0 m) (he : ∀ j ∈ G, (e j).length = m) (u : Nat) : MM.Fit pt f G (fun j => (e j).getD u 0) ((tab m (valAt pt G e)).getD u 0) := by
  rw [PB.Alg.tab_getD]
  split
  · next c =>
    obtain ⟨p, a, b⟩ := h u (Nat.zero_le _) c
    exact ⟨p, a, b, MM.Fit.eq_interp d l ⟨p, a, b, rfl⟩⟩
  · next c => exact (MM.Fit.const pt f G 0).congr fun j hj => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [he j hj]; omega)]; rfl
theorem ps_vec {G : List Place} {f : Nat} {e : Place → E2E.Vec} {len : Nat × Nat} (g : Grp G f) (h : FitV f G e len) (l : ∀ j ∈ G, (e j).Len len) :
    FitVec f G e (valV G e len) := have k : f + 1 ≤ G.length := by have := g.len; omega
  ⟨ps_fit (e := fun j => (e j).p) g.dp k h.1 fun j m => (l j m).1, ps_fit (e := fun j => (e j).q) g.dq k h.2 fun j m => (l j m).2⟩
theorem ps_len (G : List Place) (e : Place → E2E.Vec) (len : Nat × Nat) : (valV G e len).Len len := ⟨Hon.SF.ltab _ _, Hon.SF.ltab _ _⟩
/-- Shares that fit have symbols that fit, with the symbols of the values at 0. -/
theorem syms_of (g : Ctx o x) (r : Read o x 19) (e : x.Test o 19) (a : i ∈ x.c.R.S) : let v := fun j => (x.text o 19 j).m.ent
    let s := fun j => if j = i then syms x.c.R.f (v i) i else (x.got o 19 i).1.x.prv.sym j
    FitV x.c.R.f x.c.R.S s x.c.lens ∧ valV x.c.R.S s x.c.lens = syms x.c.R.f (valV x.c.R.S v (2816, 49152)) i := by
  intro v s
  have G := grp_S g.ok
  have e : FitV x.c.R.f x.c.R.S v (2816, 49152) := by unfold Mixed.Test at e; exact (if_pos rfl).mp e
  have ln : ∀ j ∈ x.c.R.S, (v j).Len (2816, 49152) := fun j hj => (post_len g hj).1 r
  have f' : FitVec x.c.R.f x.c.R.S s _ := fitVec_congr (fitVec_syms (ps_vec G e ln) ln (ps_len ..) i) fun j hj => by
    show (if j = i then _ else _) = _
    split
    · next q => rw [q]
    · next q => rw [(post_parts g (.inl rfl) a).2.1]; exact if_pos ⟨rfl, hj, q⟩
  exact ⟨(fitVec_open G f' _).1, fitVec_val G f' (syms_len _ (ps_len ..) i)⟩
theorem ps_judge {a : E2E.At} {nm} {pre : Prop} {ok e len} (hp : pre) (hf : FitV a.f a.G e len) (hC : ∀ j, a.C j = true) :
    a.judge [] nm pre ok e len = .ok e ∨ ∃ j ∈ a.G, j ≠ a.i ∧ ok j ≠ true ∧ a.judge [] nm pre ok e len = .complain j := by
  unfold At.judge
  rw [if_neg (not_not_intro hp)]
  split
  · next j _ q =>
    have m := List.mem_filter.1 (q ▸ List.mem_cons_self)
    have z := of_decide_eq_true m.2
    exact .inr ⟨j, m.1, z.1, fun u => z.2 ⟨u, .inl (hC j)⟩, rfl⟩
  · exact .inl (if_pos hf)
/-- The call of a holder after the engine, and a complaint. -/
theorem ps_call (g : Ctx o x) (h : n = 19 ∨ n = 20) (a : i ∈ x.c.R.S) (b : x.hon i) (s : Heard o x n i) {cs} (c : (proc o x n i).cs = some cs) {pl : Plan}
    (p : stepPlan x.c.U (proc o x n i) = some pl ∧ pl.roots = false) (f : Hon.Small pl ∧ pl.Fits (x.got o n i)) : let y := x.got o n i
    let r := Spec.batch o x.c.U (proc o x n i) cs y.1 y.2.1 y.2.2
    (proc o x (n + 1) i = r.2.1 ∧ x.msg o (n + 1) i = outOf r.1) ∧ ∀ j ∈ x.c.R.S, j ≠ i → r = refuse (proc o x n i) (some j) →
      checks o (proc o x n i) (proc o x n i).th (Mixed.label n) x.c.R.S (under o x n i) y.1.tags j ≠ true → Denied o x n i j := by
  intro y r
  have kb : (proc o x n i).hd.kind = .batch := by rw [s.1.hd]; exact g.kind
  have k := took (o := o) (by omega) ((g.hears n i).2 ((g.speaks _ i).2 (by rw [if_pos (by omega)]; exact a))) b
  have e : call o x.c.U (proc o x n i) (entryAt (n - 1)) ((x.run o n).2.2.2 i) [] = r := by
    rw [g.reply (by omega) p.2, entryAt, if_neg (by omega)]
    unfold call
    simp only [s.1.alive, Bool.false_eq_true, if_false, p.1, Option.bind_some, read_wire f.1 f.2]
    exact fb_reply s.1.rid c kb ..
  dsimp only at k
  rw [e] at k
  refine ⟨k, fun j m ne z ck => ⟨?_, ⟨a, ne, .inr ⟨by simpa using h, m⟩⟩, ?_, fun u => ck (decide_eq_true ⟨m, by rw [s.1.me]; exact ne, ?_⟩)⟩⟩
  · rw [k.2, z, Spec.refuse]; dsimp only; rw [if_pos kb]; rfl
  · rw [show x.told o (n + 1) i = outOf (call o x.c.U (proc o x (n + 1) i) .close [] []).1 from if_pos b, k.1, z]; rfl
  · rw [u, tag, s.1.pk, s.1.me, s.1.th]
theorem ps_at (g : Ctx o x) {P : SP} (h : P.hd = x.c.hd) : (P.at x.c.U).G = x.c.R.S ∧ (P.at x.c.U).f = x.c.R.f ∧ P.hd.K = 32 ∧ (x.c.U.par P.hd).k = 10 := by
  unfold SP.at
  simp only [h, g.kind, reduceCtorEq, if_false]
  exact ⟨rfl, rfl, g.par.2.2.2.2.1, g.par.2.2.2.1⟩
theorem load_step (g : Ctx o x) (r : Read o x 19) (e : x.Test o 19) (a : i ∈ x.c.R.S) (b : x.hon i) (s : Heard o x 19 i) :
    (∃ t, Sat o x 20 i (proc o x 20 i) t) ∨ ∃ j, Denied o x 19 i j := by
  obtain ⟨sent, cs, c, l⟩ := s.1.post (Nat.le_refl _)
  obtain ⟨a1, a2, a3, a4⟩ := ps_at g s.1.hd
  have l : cs.length = 17 := by omega
  have p : stepPlan x.c.U (proc o x 19 i) = some (x.c.spread i) := by
    simp only [stepPlan, s.1.rid, c, a2, a3, a4, l, if_true, spreadPlan, a1, s.1.me, s.1.round]
    simp only [s.1.hd, g.kind, g.listed]
    rfl
  obtain ⟨k, dn⟩ := ps_call g (.inl rfl) a b s c ⟨p, rfl⟩ (spread_fits g r a)
  obtain ⟨q1, q2, -⟩ := post_parts g (.inl rfl) a
  have ln := fun j hj => (post_len (j := j) g hj).1 r
  obtain ⟨f1, f2⟩ := syms_of g r e a
  have st := s.1
  have cl : Clean [] (x.got o 19 i).1.x.com := fun j _ => by rw [q1]; rfl
  rw [fb_spread a4 l (s.receive g (by decide) ((g.speaks _ i).2 a)), Spec.spreadIn, if_neg (not_not_intro cl), At.spread] at k dn
  generalize proc o x 19 i = P at *
  have ai : (P.at x.c.U).i = i := st.me
  dsimp only at k dn
  rw [sent, (ln i a).1, (ln i a).2] at k dn
  rcases ps_judge (a := P.at x.c.U) (nm := .load) (ok := checks o P P.th .load (P.at x.c.U).G (x.got o 19 i).1.x.prv.sym (x.got o 19 i).1.tags)
    (pre := (x.got o 19 i).1.x.com.sum.Len (0, 0) ∧ (x.got o 19 i).1.x.com.word = .none ∧ ∀ j ∈ (P.at x.c.U).G, j ≠ (P.at x.c.U).i →
      ((x.got o 19 i).1.x.prv.sym j).Len (MM.Share.groups (P.at x.c.U).f 2816, MM.Share.groups (P.at x.c.U).f 49152))
    (e := fun j => if j = (P.at x.c.U).i then syms (P.at x.c.U).f (x.text o 19 i).m.ent (P.at x.c.U).i else (x.got o 19 i).1.x.prv.sym j)
    (len := (MM.Share.groups (P.at x.c.U).f 2816, MM.Share.groups (P.at x.c.U).f 49152))
    ⟨by rw [q1]; exact nil_len, by rw [q1], fun j m ne => by
      rw [a1] at m; rw [ai] at ne; rw [q2, a2]; dsimp only; rw [if_pos ⟨rfl, m, ne⟩]; exact syms_len _ (ln j m) i⟩
    (by rw [a1, a2, ai]; exact f1) (fun _ => rfl) with z | ⟨j, m, ne, ck, z⟩
  case inr => exact .inr ⟨j, dn j (a1 ▸ m) (ai ▸ ne) (by rw [z]; rfl) (a1 ▸ ck)⟩
  rw [z, Spec.onOk] at k
  generalize hv : valV _ _ _ = v at k
  have vl : v.Len x.c.lens := by rw [← hv, a2, a3]; exact ps_len ..
  have vv : v = _ := (by rw [← hv, a1, a2, a3, ai]; rfl : v = _).trans f2
  generalize hQ : SP.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = Q at k
  have qh : Q.hd = x.c.hd := by rw [← hQ]; exact st.hd
  have qi : Q.i = i := by rw [← hQ]; exact st.me
  have qr : Q.round = 19 := by rw [← hQ]; exact st.round
  have qt : Q.th = (x.rs o 20).th := by rw [← hQ]
  have fm : formAt x.c.R 20 i = { ent := x.c.lens, to := x.c.R.S.filter (· ≠ i) } := by
    rw [g.form (by decide), Lot.form, if_neg (by decide)]
    unfold Hon.post
    rw [g.par.2.1, g.par.2.2.2.2.1]; rfl
  have tg := fc_mk (o := o) Q (x.rs o 20).th (x.c.R.S.filter (· ≠ i)) .loaded fun _ => v
  have lv : ¬ Spec.Leaves x.c.U Q := by
    rw [Spec.Leaves, qr, (ps_at g qh).2.2.2]; rintro (⟨-, u, -⟩ | ⟨-, u, -⟩) <;> cases u
  rw [Spec.tagsFor, (ps_at g qh).1, qi, Spec.emit] at k
  dsimp only at k
  rw [if_neg lv] at k
  have pe : peers x.c.U Q.hd Q.i (Q.round + 1) = x.mates 20 i := by rw [qh, qi, qr]; rfl
  rw [pe] at k
  have z := nil_len
  refine .inl ⟨⟨[], { ent := v }, mkTags o Q (x.rs o 20).th ((x.c.R.S.filter (· ≠ i)).map fun j => (.loaded, j, v))⟩, ?_⟩
  rw [show proc o x 20 i = _ from k.1]
  refine ⟨qh, qi, by rw [← hQ]; exact st.rid, by rw [← hQ]; exact st.pk, by rw [← hQ]; exact st.alive, congrArg (· + 1) qr, qt,
    fm ▸ ⟨rfl, nofun, z, vl, z, z, fun _ => ⟨z, z⟩, rfl, rfl, tg⟩, by rw [fm]; dsimp only; rw [qt]; rfl, ?_, by rw [← hQ]; exact st.run,
    by rw [← hQ]; exact st.binds, fun u => absurd u (by decide), fun _ => by rw [← hQ]; exact ⟨rfl, _, rfl, by rw [List.length_append, l]; rfl⟩,
    fun u => absurd u (by decide), fun _ => vv⟩
  rw [if_neg (by decide)]
  dsimp only
  rw [if_neg fun u => nomatch ((g.goes 20 i).1 u).1]
  exact ⟨k.2, rfl⟩
theorem last_step (g : Ctx o x) (r : Read o x 20) (e : x.Test o 20) (a : i ∈ x.c.R.S) (b : x.hon i) (s : Heard o x 20 i) :
    (x.msg o 21 i = [] ∧ x.told o 21 i = [] ∧ UpS x.c.U (proc o x 21 i) ∧ (proc o x 21 i).th = (x.rs o 21).th ∧
      (proc o x 21 i).rid = some (x.rs o 2).rid) ∨ ∃ j, Denied o x 20 i j := by
  obtain ⟨sent, cs, c, l⟩ := s.1.post (by decide)
  obtain ⟨a1, a2, a3, a4⟩ := ps_at g s.1.hd
  have l : cs.length = 18 := by omega
  have p : stepPlan x.c.U (proc o x 20 i) = some (echoPlan x.c.U (proc o x 20 i) x.c.lens 64 x.c.R.S.length) := by
    simp only [stepPlan, s.1.rid, c, a2, a3, a4, l, s.1.round]
    simp only [s.1.hd, g.kind, g.listed]
    rfl
  obtain ⟨k, dn⟩ := ps_call g (.inr rfl) a b s c ⟨p, rfl⟩ (echo_fits g r a ⟨s.1.hd, s.1.me⟩)
  obtain ⟨q1, -⟩ := post_parts g (.inr rfl) a
  have en : ∀ j ∈ x.c.R.S, (x.got o 20 i).1.x.com.ents j = (x.text o 20 j).m.ent := fun j m => by rw [q1]; exact if_pos ⟨rfl, m⟩
  have e : ∀ j ∈ x.c.R.S, (x.text o 20 j).m.ent = syms x.c.R.f (valV x.c.R.S (fun j => (x.text o 19 j).m.ent) (2816, 49152)) j := by
    unfold Mixed.Test at e; exact (if_pos rfl).mp ((if_neg (by decide)).mp e)
  obtain ⟨w, fw, -⟩ := syms_fit (G := x.c.R.S) (f := x.c.R.f) (valV x.c.R.S (fun j => (x.text o 19 j).m.ent) (2816, 49152))
  have st := s.1
  have cl : Clean ((proc o x 20 i).at x.c.U).G (x.got o 20 i).1.x.com := fun j m => by rw [q1]; exact if_neg fun u => m (a1 ▸ u.2)
  rw [fb_echo a4 l (s.receive g (by decide) ((g.speaks _ i).2 a)), Spec.echoIn, if_neg (not_not_intro cl), At.echo] at k dn
  have tl : x.told o 21 i = outOf (call o x.c.U (proc o x 21 i) .close [] []).1 := if_pos b
  generalize proc o x 20 i = P at *
  have ai : (P.at x.c.U).i = i := st.me
  dsimp only at k dn
  generalize hl : (MM.Share.groups (P.at x.c.U).f 2816, MM.Share.groups (P.at x.c.U).f (1536 * P.hd.K)) = len at k dn
  obtain rfl : len = x.c.lens := by rw [← hl, a2, a3]; rfl
  rcases ps_judge (a := P.at x.c.U) (nm := .loaded) (ok := checks o P P.th .loaded (P.at x.c.U).G (x.got o 20 i).1.x.com.ents (x.got o 20 i).1.tags)
    (pre := (x.got o 20 i).1.x.com.sum.Len (0, 0) ∧ (x.got o 20 i).1.x.com.word = .none ∧ (∀ j ∈ (P.at x.c.U).G, ((x.got o 20 i).1.x.com.ents j).Len x.c.lens) ∧
      (x.got o 20 i).1.x.com.ents (P.at x.c.U).i = P.sent) (e := (x.got o 20 i).1.x.com.ents) (len := x.c.lens)
    ⟨by rw [q1]; exact nil_len, by rw [q1], fun j m => by rw [a1] at m; rw [en j m]; exact (post_len g m).2 r, by rw [ai, en i a, sent]⟩
    (by rw [a1, a2]; exact (fitVec_open (grp_S g.ok) (fitVec_congr fw fun j m => (en j m).trans (e j m)) _).1) (fun _ => rfl) with z | ⟨j, m, ne, ck, z⟩
  case inr => exact .inr ⟨j, dn j (a1 ▸ m) (ai ▸ ne) (by rw [z]; rfl) (a1 ▸ ck)⟩
  rw [z, Spec.onOk] at k
  refine .inl ⟨k.2, ?_⟩
  rw [tl, show proc o x 21 i = _ from k.1]
  refine ⟨?_, ⟨st.alive, by rw [← g.kind, ← st.hd]; rfl, _, rfl, by rw [List.length_append, l]; exact congrArg (· + 9) a4.symm⟩, rfl, st.rid⟩
  unfold call
  simp only [Spec.still, st.alive, st.rid, Bool.false_eq_true, if_false]
  rfl
end Threshold.Moulin.Out.G
