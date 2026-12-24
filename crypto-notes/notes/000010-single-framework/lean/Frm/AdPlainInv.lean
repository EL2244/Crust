import Frm.AdPlain
import Frm.AdEngIdeal
namespace Frm.Ad.Eng
open Skel Skel.Prog Skel.Dist Classical Lean.Grind
set_option linter.unusedSectionVars false
variable {K Pt Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {S : Sch K Pt X O} {B : BoxPar Pt X O}

def Agree (x : Nat → X) (c : Cache Pb X) : Prop := ∀ g z, c g = some z → z.2 = x g
theorem Agree.val {x : Nat → X} {c : Cache Pb X} (h : Agree x c) (x0 : X) {g} (hg : (c g).isSome) : c.val x0 g = x g := by
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 hg
  simp only [Cache.val, e, Option.map_some, Option.getD_some, h g z e]
section
variable {R : Src Pt Pb X A C} {val : R.σ → Nat → X} (hR : Fixed R val)
include hR
theorem read1_fix {c : Cache Pb X} {i g s r} (a : Agree (val s) c) (h : ((read1 c i g).run R.hon s).Supp r) :
    val r.2 = val s ∧ Agree (val s) r.1.2 := by
  obtain ⟨y, hy, h⟩ := supp_bind h
  have k := hR.hon _ _ _ hy
  cases e : y.1 with
  | none => rw [e] at h; cases supp_pure h; exact ⟨k.1, a⟩
  | some z =>
    rw [e] at h; cases supp_pure h
    refine ⟨k.1, fun g' z' h' => ?_⟩
    simp only [Cache.keep] at h'
    split at h'
    · exact a _ _ h'
    · by_cases q : g' = g
      · subst q; rw [put_self] at h'; cases h'; exact k.2 _ e
      · rw [put_ne _ _ q] at h'; exact a _ _ h'
theorem read1_le {c : Cache Pb X} {i g s} (a : Agree (val s) c) {G G' : (Option Pb × Cache Pb X) × R.σ → Rat}
    (h : ∀ r, Ext c r.1.2 → (r.1.1.isSome → (r.1.2 g).isSome) → val r.2 = val s → Agree (val s) r.1.2 → G r ≤ G' r) :
    ((read1 c i g).run R.hon s).E G ≤ ((read1 c i g).run R.hon s).E G' := E_mono_supp fun r hr =>
  have e := supp_of_mono (P := fun r : (Option Pb × Cache Pb X) × R.σ => Ext c r.1.2 ∧ (r.1.1.isSome → (r.1.2 g).isSome))
    (fun _ _ k => read1_mono _ c i g s fun r a b => k r ⟨a, b⟩) hr
  h r e.1 e.2 (read1_fix hR a hr).1 (read1_fix hR a hr).2
theorem readAll_le (i : Pt) (l : List Nat) : ∀ (c : Cache Pb X) (s : R.σ), Agree (val s) c → ∀ {G G' : (Bool × Cache Pb X) × R.σ → Rat},
    (∀ r, Ext c r.1.2 → (r.1.1 = true → ∀ g ∈ l, (r.1.2 g).isSome) → val r.2 = val s → Agree (val s) r.1.2 → G r ≤ G' r) →
    ((readAll i l c).run R.hon s).E G ≤ ((readAll i l c).run R.hon s).E G' := by
  induction l with
  | nil => intro c s a G G' h; simp only [readAll, Prog.run, E_pure]; exact h _ (Ext.refl _) (fun _ _ x => by cases x) rfl a
  | cons g l ih =>
    intro c s a G G' h
    simp only [readAll, E_run_bind]
    refine read1_le hR a fun r e hs v a' => ?_
    split
    · rename_i hr
      exact ih _ _ (v ▸ a') fun r' e' h' v' a'' => h _ (e.trans e') (fun t a ha => by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact e'.some (hs hr)
        · exact h' t a ha) (v'.trans v) (v ▸ a'')
    · simp only [Prog.run, E_pure]; exact h _ e (fun x => by cases x) v a'
end
theorem Logged.at (hS : S.Ok B) {b : BSt Pt Pb L X O} (h : Logged B b) {x : Nat → X} (a : Agree x b.c) {e} (he : e ∈ b.log) :
    e.2.1.fn (S.cut x) = e.2.2 := by
  obtain ⟨_, ad, s, v⟩ := h e he
  rw [v, cut_fn hS ad]
  exact (hS.adm _ _ ad).1.reads _ _ fun g hg => (a.val _ (s g hg)).symm

structure InvP (S : Sch K Pt X O) (B : BoxPar Pt X O) (x : Nat → X) (z : PZ Pt Pb L X O) (w : Hid Pt X) (b : BSt Pt Pb L X O)
    (c : List Pt) : Prop where
  zero : ∀ g, S.ZX (w g)
  cur : ∀ g i, z.sh g i = w g i + S.ell c i ⋆ S.cut x g
  fit : S.fit c
  cache : b.c = z.c
  agree : Agree x b.c
  log : Logged B b
  tags : z.tags = b.log.map fun e => (e.1, e.2.1, e.2.1.fn (z.sh · e.1))
  got : ∀ i r, look (z.got i) r = if (i, r) ∈ b.allowed then some (r.fn (b.c.val B.x0)) else none
  asked : ∀ i r, (i, r) ∈ b.allowed → b.Asked i r
variable {x : Nat → X} {z : PZ Pt Pb L X O} {w : Hid Pt X} {b : BSt Pt Pb L X O} {c : List Pt}

theorem InvP.start (hS : S.Ok B) {u : Hid Pt X} (hu : ∀ g, S.ZX (u g)) :
    InvP S B x ({ sh := S.deal x u } : PZ Pt Pb L X O) u ⟨fun _ => none, [], []⟩ [] :=
  ⟨hu, fun _ _ => rfl, hS.start, rfl, fun _ _ h => (by cases h), fun _ h => (by cases h), rfl, fun _ _ => (by simp [look]),
    fun _ _ h => (by cases h)⟩
theorem InvP.tru (hS : S.Ok B) (h : InvP S B x z w b c) {e} (he : e ∈ b.log) (j : Pt) :
    e.2.1.fn (z.sh · j) = e.2.1.fn (w · j) + S.ell c j ⋆ e.2.2 := by
  rw [← h.log.at hS h.agree he, ← (hS.adm _ _ (h.log e he).2.1).1.lin]; simp only [h.cur]
theorem InvP.entries (hS : S.Ok B) (h : InvP S B x z w b c) : b.log.map (S.entry c w) = z.tags := by
  rw [h.tags]; exact List.map_congr_left fun e he => by simp only [Sch.entry, h.tru hS he]
theorem InvP.ext (hS : S.Ok B) (h : InvP S B x z w b c) {c' : Cache Pb X} (e : Ext z.c c') (a : Agree x c') :
    InvP S B x { z with c := c' } w { b with c := c' } c := by
  have e' : Ext b.c c' := h.cache ▸ e
  refine ⟨h.zero, h.cur, h.fit, rfl, a, h.log.ext hS e', h.tags, fun i r => ?_, h.asked⟩
  show look (z.got i) r = _
  rw [h.got]; split
  · rename_i ha
    obtain ⟨v, hv⟩ := h.asked i r ha
    obtain ⟨_, a, s, _⟩ := h.log _ hv
    exact congrArg some ((hS.adm _ _ a).1.reads _ _ fun g hg => (e'.val _ (s g hg)).symm)
  · rfl
theorem InvP.opn (h : InvP S B x z w b c) {i : Pt} {r : Req Pt L X O} (q : B.Q r.W) (a : B.adm r.G r.fn)
    (s : ∀ g ∈ r.G, (b.c g).isSome) :
    InvP S B x { z with tags := (i, r, r.fn (z.sh · i)) :: z.tags } w { b with log := (i, r, r.fn (b.c.val B.x0)) :: b.log } c := by
  refine ⟨h.zero, h.cur, h.fit, h.cache, h.agree, fun e he => ?_, congrArg (_ :: ·) h.tags, h.got, fun j r' ha => ?_⟩
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨q, a, s, rfl⟩
    · exact h.log e he
  · obtain ⟨v, hv⟩ := h.asked j r' ha; exact ⟨v, List.mem_cons_of_mem _ hv⟩
theorem InvP.fall (hS : S.Ok B) (h : InvP S B x z w b c) {i : Pt} (hi : S.fit (i :: c)) :
    InvP S B x z (S.mv c (i :: c) x w) b (i :: c) :=
  ⟨fun g => hS.move _ _ h.fit hi _ _ (h.zero g), fun g j => by
    rw [h.cur, Sch.mv, comb, show S.ell c j - S.ell (i :: c) j + S.ell (i :: c) j = S.ell c j by grind],
    hi, h.cache, h.agree, h.log, h.tags, h.got, h.asked⟩
theorem InvP.peek (hS : S.Ok B) (h : InvP S B x z w b c) {j} (hj : j ∈ c) (g : Nat) : z.sh g j = w g j := by
  rw [h.cur, hS.hid c h.fit j hj, add_zs]
theorem InvP.of_tag (hS : S.Ok B) (h : InvP S B x z w b c) {j r y} (hy : (j, r, y) ∈ z.tags) :
    ∃ v, (j, r, v) ∈ b.log ∧ y = r.fn (w · j) + S.ell c j ⋆ r.fn (b.c.val B.x0) := by
  rw [h.tags] at hy
  obtain ⟨⟨j', r', v⟩, hx, e⟩ := List.mem_map.1 hy
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨v, hx, (h.tru hS hx j').trans (by rw [(h.log _ hx).2.2.2])⟩
theorem InvP.passes (hS : S.Ok B) (h : InvP S B x z w b c) {i r e} (p : Passes S c z.tags i r e) :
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
theorem InvP.take (h : InvP S B x z w b c) {i r} (a : b.Asked i r) :
    InvP S B x { z with got := put z.got i ((r, r.fn (b.c.val B.x0)) :: z.got i) } w { b with allowed := (i, r) :: b.allowed } c := by
  refine ⟨h.zero, h.cur, h.fit, h.cache, h.agree, h.log, h.tags, fun j r' => ?_, fun j r' ha => ?_⟩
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

theorem Gap.fallP {D : Dist (Hid Pt X)} (hS : S.Ok B) (hD : S.Fair D) {c0 c : List Pt} {l0 : List (Ent Pt L X O)} {d : Hid Pt X} {i : Pt}
    (h : Gap S B D c0 l0 d c) (h1 : S.fit c) (hf : S.fit (i :: c)) (hc : c0 ⊆ c) (hl : l0 ⊆ b.log) (lg : Logged B b)
    (ag : Agree x b.c) : Gap S B D c0 l0 (shift (K := K) (dm S c (i :: c) x) d) (i :: c) := fun y hy => by
  obtain ⟨p, _, k2, k3⟩ := h y hy
  have e : back S c0 (i :: c) y (shift (K := K) (dm S c (i :: c) x) d) =
      fun u => S.mv (i :: c) c y (S.mv c (i :: c) x (back S c0 c y d u)) := by
    funext u g k
    simp only [back, shift, dm, Sch.mv, ← Mod.add_assoc (K := K)]
    rw [swap K _ ((S.ell c k - S.ell c0 k) ⋆ S.cut y g), comb,
      show S.ell c k - S.ell c0 k + (S.ell (i :: c) k - S.ell c k) = S.ell (i :: c) k - S.ell c0 k by grind]
  refine ⟨by
      rw [e]
      exact fun G => (p fun u => G (S.mv (i :: c) c y (S.mv c (i :: c) x u))).trans
        ((hD.move _ _ h1 hf _ fun u => G (S.mv (i :: c) c y u)).trans (hD.move _ _ hf h1 _ G)),
    ⟨_, rfl⟩, fun a ha u => ?_, fun j hj u g => ?_⟩
  · have ad := (lg a (hl ha)).2.1
    rw [e, ← k2 a ha u]
    simp only [Sch.mv]
    rw [(hS.adm _ _ ad).1.lin, (hS.adm _ _ ad).1.lin, lg.at hS ag (hl ha), cut_fn hS ad, hy a ha, comb,
      show S.ell c a.1 - S.ell (i :: c) a.1 + (S.ell (i :: c) a.1 - S.ell c a.1) = 0 by grind, add_zs]
  · rw [e, ← k3 j hj u g]
    simp only [Sch.mv, hS.hid _ h1 j (hc hj), hS.hid _ hf j (List.mem_cons_of_mem _ (hc hj)), show (0 : K) - 0 = 0 by grind, add_zs]

end Frm.Ad.Eng
