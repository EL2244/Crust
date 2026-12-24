import Frm.AdEngAlg
namespace Frm.Ad.Eng
open Classical Lean.Grind
variable {K Pt Pb L X O : Type} [CommRing K] [Mod K X] [Mod K O] {S : Sch K Pt X O} {B : BoxPar Pt X O}

def Sch.tru (S : Sch K Pt X O) (z : Z Pt Pb L X O) (x : Ent Pt L X O) : Ent Pt L X O := (x.1, x.2.1, x.2.1.fn (S.share z · x.1))
/-- Each logged request passed the tests, reads fixed records, and has its true value. -/
def Logged (B : BoxPar Pt X O) (b : BSt Pt Pb L X O) : Prop :=
  ∀ x ∈ b.log, B.Q x.2.1.W ∧ B.adm x.2.1.G x.2.1.fn ∧ (∀ g ∈ x.2.1.G, (b.c g).isSome) ∧ x.2.2 = x.2.1.fn (b.c.val B.x0)
theorem Logged.cut (hS : S.Ok B) {b : BSt Pt Pb L X O} (h : Logged B b) {x} (hx : x ∈ b.log) :
    x.2.1.fn (S.cut (b.c.val 0)) = x.2.2 := by
  obtain ⟨_, a, s, e⟩ := h x hx
  rw [e]
  exact (hS.adm _ _ a).1.reads _ _ fun g hg => by rw [Sch.cut, if_pos ((hS.adm _ _ a).2 g hg)]; exact val_x0 _ _ (s g hg)
theorem Logged.ext (hS : S.Ok B) {b : BSt Pt Pb L X O} (h : Logged B b) {c' : Cache Pb X} (e : Ext b.c c') :
    Logged B { b with c := c' } := fun x hx => by
  obtain ⟨q, a, s, v⟩ := h x hx
  exact ⟨q, a, fun g hg => e.some (s g hg), v.trans ((hS.adm _ _ a).1.reads _ _ fun g hg => (e.val _ (s g hg)).symm)⟩

structure Inv (S : Sch K Pt X O) (B : BoxPar Pt X O) (z : Z Pt Pb L X O) (w : Hid Pt X) (b : BSt Pt Pb L X O) (c : List Pt) : Prop where
  zero : ∀ g, S.ZX (w g)
  cur : ∀ g i, S.share z g i = w g i + S.ell c i ⋆ S.cut (z.c.val 0) g
  fit : S.fit c
  cache : b.c = z.c
  log : Logged B b
  tags : z.tags = b.log.map (S.tru z)
  got : ∀ i r, look (z.got i) r = if (i, r) ∈ b.allowed then some (r.fn (b.c.val B.x0)) else none
  asked : ∀ i r, (i, r) ∈ b.allowed → b.Asked i r
variable {z : Z Pt Pb L X O} {w : Hid Pt X} {b : BSt Pt Pb L X O} {c : List Pt}

theorem Inv.start (hS : S.Ok B) {u : Hid Pt X} (hu : ∀ g, S.ZX (u g)) :
    Inv S B (⟨fun _ => none, fun _ => [], u, [], fun _ => []⟩ : Z Pt Pb L X O) u ⟨fun _ => none, [], []⟩ [] :=
  ⟨hu, fun _ _ => rfl, hS.start, rfl, fun _ h => (by cases h), rfl, fun _ _ => (by simp [look]), fun _ _ h => (by cases h)⟩
theorem Inv.tru (hS : S.Ok B) (h : Inv S B z w b c) {x} (hx : x ∈ b.log) (j : Pt) :
    x.2.1.fn (S.share z · j) = x.2.1.fn (w · j) + S.ell c j ⋆ x.2.2 := by
  rw [← h.log.cut hS hx, ← (hS.adm _ _ (h.log x hx).2.1).1.lin, h.cache]; simp only [h.cur]
theorem Inv.entries (hS : S.Ok B) (h : Inv S B z w b c) : b.log.map (S.entry c w) = z.tags := by
  rw [h.tags]; exact List.map_congr_left fun x hx => by simp only [Sch.entry, Sch.tru, h.tru hS hx]
theorem share_fix {c' : Cache Pb X} (e : Ext z.c c') {g} (hg : (z.c g).isSome) (i : Pt) : S.share (z.fix c c') g i = S.share z g i := by
  simp only [Sch.share, Z.fix, hg, if_true, Sch.cut, e.val _ hg]
theorem Inv.fix (hS : S.Ok B) (h : Inv S B z w b c) {c' : Cache Pb X} (e : Ext z.c c') : Inv S B (z.fix c c') w { b with c := c' } c := by
  have e' : Ext b.c c' := h.cache ▸ e
  refine ⟨h.zero, fun g i => ?_, h.fit, rfl, h.log.ext hS e', ?_, fun i r => ?_, h.asked⟩
  · by_cases hg : (z.c g).isSome
    · rw [share_fix e hg, h.cur]; simp only [Z.fix, Sch.cut, e.val _ hg]
    · have e0 : S.cut (z.c.val 0) g = 0 := by
        simp only [Sch.cut, Cache.val]; cases hh : z.c g with
        | none => simp
        | some _ => rw [hh] at hg; exact absurd rfl hg
      have := h.cur g i
      rw [Sch.share, e0, add_s0, add_s0] at this
      simp only [Sch.share, Z.fix, hg, Bool.false_eq_true, if_false, this]
  · show z.tags = _
    rw [h.tags]
    exact List.map_congr_left fun x hx => by
      obtain ⟨_, a, s, _⟩ := h.log x hx
      simp only [Sch.tru]
      rw [(hS.adm _ _ a).1.reads _ (S.share (z.fix c c') · x.1) fun g hg => (share_fix e (h.cache ▸ s g hg) _).symm]
  · show look (z.got i) r = _
    rw [h.got]; split
    · rename_i ha
      obtain ⟨v, hv⟩ := h.asked i r ha
      obtain ⟨_, a, s, _⟩ := h.log _ hv
      exact congrArg some ((hS.adm _ _ a).1.reads _ _ fun g hg => (e'.val _ (s g hg)).symm)
    · rfl
theorem Inv.opn (hS : S.Ok B) (h : Inv S B z w b c) {i : Pt} {r : Req Pt L X O} (q : B.Q r.W) (a : B.adm r.G r.fn)
    (s : ∀ g ∈ r.G, (b.c g).isSome) :
    Inv S B { z with tags := (i, r, r.fn fun g => if g ∈ r.G then S.share z g i else 0) :: z.tags } w
      { b with log := (i, r, r.fn (b.c.val B.x0)) :: b.log } c := by
  refine ⟨h.zero, h.cur, h.fit, h.cache, fun x hx => ?_, ?_, h.got, fun j r' ha => ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨q, a, s, rfl⟩
    · exact h.log x hx
  · show _ :: z.tags = _ :: _
    rw [h.tags, (hS.adm _ _ a).1.reads _ (S.share z · i) fun g hg => if_pos hg]; rfl
  · obtain ⟨v, hv⟩ := h.asked j r' ha; exact ⟨v, List.mem_cons_of_mem _ hv⟩
theorem Inv.fall (hS : S.Ok B) (h : Inv S B z w b c) {i : Pt} (hi : S.fit (i :: c)) :
    Inv S B z (S.mv c (i :: c) (z.c.val 0) w) b (i :: c) :=
  ⟨fun g => hS.move _ _ h.fit hi _ _ (h.zero g), fun g j => by
    rw [h.cur, Sch.mv, comb, show S.ell c j - S.ell (i :: c) j + S.ell (i :: c) j = S.ell c j by grind],
    hi, h.cache, h.log, h.tags, h.got, h.asked⟩
theorem Inv.peek (hS : S.Ok B) (h : Inv S B z w b c) {j} (hj : j ∈ c) (g : Nat) : S.share z g j = w g j := by
  rw [h.cur, hS.hid c h.fit j hj, add_zs]
theorem Inv.of_tag (hS : S.Ok B) (h : Inv S B z w b c) {j r y} (hy : (j, r, y) ∈ z.tags) :
    ∃ v, (j, r, v) ∈ b.log ∧ y = r.fn (w · j) + S.ell c j ⋆ r.fn (b.c.val B.x0) := by
  rw [h.tags] at hy
  obtain ⟨⟨j', r', v⟩, hx, e⟩ := List.mem_map.1 hy
  simp only [Sch.tru, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨v, hx, (h.tru hS hx j').trans (by rw [(h.log _ hx).2.2.2])⟩
theorem Inv.passes (hS : S.Ok B) (h : Inv S B z w b c) {i r e} (p : Passes S c z.tags i r e) :
    (b.Asked i r ∧ ∀ j ∈ r.W, mem c j = false → b.Asked j r) ∧ S.value r.W e = r.fn (b.c.val B.x0) := by
  obtain ⟨_, own, code, all⟩ := p
  obtain ⟨v, hv, _⟩ := h.of_tag hS own
  have hon : ∀ j ∈ r.W, j ∉ c → (j, r, e j) ∈ z.tags := fun j hj n => (all j hj).resolve_left n
  refine ⟨⟨⟨v, hv⟩, fun j hj n => ?_⟩, ?_⟩
  · obtain ⟨v', hv', _⟩ := h.of_tag hS (hon j hj (of_decide_eq_false n)); exact ⟨v', hv'⟩
  · obtain ⟨q, a, _, _⟩ := h.log _ hv
    rw [Sch.value, dif_pos code]
    obtain ⟨e', s', ee⟩ := choose_spec code
    refine hS.recover c h.fit _ q _ _ _ _ s' (hS.push c h.fit _ _ (hS.adm _ _ a).1 w _ h.zero) fun j hj n => ?_
    obtain ⟨_, _, e2⟩ := h.of_tag hS (hon j hj n)
    exact (ee j hj).symm.trans e2
theorem Inv.take (h : Inv S B z w b c) {i r} (a : b.Asked i r) :
    Inv S B { z with got := put z.got i ((r, r.fn (b.c.val B.x0)) :: z.got i) } w { b with allowed := (i, r) :: b.allowed } c := by
  refine ⟨h.zero, h.cur, h.fit, h.cache, h.log, h.tags, fun j r' => ?_, fun j r' ha => ?_⟩
  · by_cases e : j = i
    · subst e
      simp only [put_self, look, List.find?_cons, List.mem_cons, Prod.mk.injEq, true_and]
      by_cases e' : r = r'
      · subst e'; simp
      · have := h.got j r'
        simp only [look] at this
        simp only [e', decide_false, this, show ¬ r' = r from fun x => e' x.symm, false_or]
    · simp only [put_ne _ _ e, h.got, List.mem_cons, Prod.mk.injEq, e, false_and, false_or]
  · rcases List.mem_cons.1 ha with e | ha
    · cases e; exact a
    · exact h.asked _ _ ha

end Frm.Ad.Eng
