import Model.PB.RBDef
import Model.PL.Z
namespace E2E.PB.Rr
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {α β : Type}

noncomputable def exF (E : Env) (cap : Caps) (k : FKey) (P : FP' β) (ps : FS) (τ : Tb) (F : β → FS → Tb → Rat) : Rat :=
  ex (P.via (funH E k cap.blk) ps) τ fun r τ' => F r.1 r.2 τ'
theorem exF_ret (x : β) (ps τ) (F : β → FS → Tb → Rat) : exF E cap k (.ret x) ps τ F = F x ps τ := ex_ret _ _ _
theorem exF_coin (d : Dist α) (c : α → FP' β) (ps τ) (F : β → FS → Tb → Rat) :
    exF E cap k (.coin d c) ps τ F = d.E fun x => exF E cap k (c x) ps τ F := ex_coin _ _ _ _
theorem exF_fail (ps τ) (F : β → FS → Tb → Rat) : exF E cap k Prog.fail ps τ F = 0 := by
  unfold Prog.fail; rw [exF_coin]; simp
theorem exF_ask (q : QH) (c : AH → FP' β) (ps τ) (F : β → FS → Tb → Rat) :
    exF E cap k (.ask q c) ps τ F = ex (funH E k cap.blk ps q) τ fun r τ' => exF E cap k (c r.1) r.2 τ' F := ex_bind _ _ _ _
theorem exF_bind (P : FP' α) (c : α → FP' β) (ps τ) (F : β → FS → Tb → Rat) :
    exF E cap k (P.bind c) ps τ F = exF E cap k P ps τ fun x ps' τ' => exF E cap k (c x) ps' τ' F := by
  induction P generalizing ps τ with
  | ret x => rw [exF_ret]; rfl
  | ask q c' ih =>
    show exF E cap k (.ask q fun a => (c' a).bind c) ps τ F = _
    rw [exF_ask, exF_ask]; exact congrArg _ (funext fun r => funext fun τ' => ih _ _ _)
  | coin d c' ih =>
    show exF E cap k (.coin d fun a => (c' a).bind c) ps τ F = _
    rw [exF_coin, exF_coin]; exact E_congr _ fun b => ih _ _ _
theorem exF_map (P : FP' α) (c : α → β) (ps τ) (F : β → FS → Tb → Rat) :
    exF E cap k (P.map c) ps τ F = exF E cap k P ps τ fun x ps' τ' => F (c x) ps' τ' := by
  unfold Prog.map; rw [exF_bind]; exact congrArg _ (funext fun x => funext fun _ => funext fun _ => exF_ret _ _ _ _)
theorem exF_liftH (T : PH β) (ps τ) (F : β → FS → Tb → Rat) :
    exF E cap k (liftHH T) ps τ F = ex T τ fun x τ' => F x ps τ' := by
  induction T generalizing τ with
  | ret x => rw [ex_ret]; exact exF_ret _ _ _ _
  | ask x c ih =>
    unfold liftHH; rw [exF_ask, ex_ask]
    show ex (.ask x fun y => .ret (AH.y y, ps)) τ _ = _
    rw [ex_ask]; exact E_congr _ fun r => by rw [ex_ret]; exact ih _ _
  | coin d c ih => unfold liftHH; rw [exF_coin, ex_coin]; exact E_congr _ fun b => ih _ _
theorem exF_nonneg (P : FP' β) (ps τ) {F : β → FS → Tb → Rat} (h : ∀ x ps τ, 0 ≤ F x ps τ) : 0 ≤ exF E cap k P ps τ F :=
  ex_nonneg _ _ fun _ _ => h _ _ _
theorem ex_coreF (s : SSt × FS) (q τ) (f : VA × (SSt × FS) → Tb → Rat) :
    ex (coreF E cap k j s q) τ f = exF E cap k (sim E j s.1 q) s.2 τ fun r ps τ' => f (r.1, (r.2, ps)) τ' := by
  unfold coreF; rw [ex_map]; rfl

theorem stuck_right {s : SSt} (ps : FS) (h : s.out.isSome) : Stuck (coreF E cap k j) (s, ps) := fun q => by
  unfold coreF sim; rw [if_pos h]
  exact congrArg (Prog.coin _) (funext fun e : Empty => e.elim)
theorem stuck_left {h : VH} (g : G2) (hh : (∃ x ∈ h, x.1.final) ∨ cap.blk < h.blocks) :
    Stuck (guarded E cap (core2 E k j)) (h, g) := fun q => by
  unfold guarded
  rw [if_neg]
  intro hl
  rcases hh with ⟨x, hx, hf⟩ | hb
  · exact hl.1 x hx hf
  · have := hl.2.1; dsimp only at this; omega

def Ext (τ τ' : Tb) : Prop := ∀ x y, look τ x = some y → look τ' x = some y
theorem Ext.refl (τ : Tb) : Ext τ τ := fun _ _ h => h
theorem run_ext (T : PH β) {τ : Tb} {r} (h : (T.run lz τ).Supp r) : Ext τ r.2 := by
  induction T generalizing τ with
  | ret x => rw [supp_pure h]; exact Ext.refl _
  | ask x c ih =>
    obtain ⟨a, ha, h⟩ := supp_bind h
    exact fun z y hz => ih _ h z y ((PL.lazy_supp ha).2 z y hz)
  | coin d c ih => obtain ⟨a, _, h⟩ := supp_bind h; exact ih _ h
theorem looks_ext {τ τ' : Tb} (h : Ext τ τ') {l : List Bytes} {ys : List Y} (e : l.map (look τ) = ys.map some) :
    l.map (look τ') = ys.map some := by
  induction l generalizing ys with
  | nil => exact e
  | cons x l ih =>
    cases ys with
    | nil => cases e
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at e ⊢
      exact ⟨h _ _ e.1, ih e.2⟩
theorem lz_const (τ : Tb) (x : Bytes) (c : Rat) : (lz τ x).E (fun _ => c) = c := by
  cases h : look τ x with
  | some y => rw [E_lazy_some h]
  | none => rw [E_lazy_none h, E_const, mass_unif univY_ne]; grind

theorem seedT_ext {τ τ' : Tb} (e : Ext τ τ') {A μ ψ ws o} (s : SeedT E τ A μ ψ ws o) : SeedT E τ' A μ ψ ws o :=
  ⟨s.1, fun j w y a b => let ⟨d, ys, c1, c2, c3⟩ := s.2 j w y a b; ⟨d, ys, e _ _ c1, looks_ext e c2, c3⟩⟩

/-- What the link reads of batch m is the same in g and g'. -/
structure Same (h : VH) (g g' : G2) (m : Nat) (R : Par) : Prop where
  bat : g'.bat R m = g.bat R m
  blk : g'.s.blk m = g.s.blk m
  yk : g'.s.yk m = g.s.yk m
  ka : g'.s.sd = g.s.sd
  out : ∀ i cs, h.Passed m i cs → g'.s.v.out m i = g.s.v.out m i ∧ g'.s.v.key m i = g.s.v.key m i

theorem Same.wTrue {h : VH} {g g' : G2} {m R} (s : Same h g g' m R) (cs I) : wTrue E k g' R cs m I = wTrue E k g R cs m I := by
  unfold PB.wTrue knAt SSt.rho; rw [s.bat, s.yk, s.ka]
theorem Same.vAt {h : VH} {g g' : G2} {m R} (s : Same h g g' m R) (hp : AllPassed h R m) {a cs}
    (x : VAt (R.hon R.S) a (viewsOf E g.s R cs m)) : VAt (R.hon R.S) a (viewsOf E g'.s R cs m) := by
  obtain ⟨x1, x2, x4, x5, x6, x7, x8⟩ := x
  refine ⟨x1, x2, x4, x5, x6, x7.trans ?_, fun i hi => ?_⟩
  · show knAt E g.s R cs m = knAt E g'.s R cs m
    unfold knAt SSt.rho; rw [s.yk, s.ka]
  · obtain ⟨c, p⟩ := hp i hi
    obtain ⟨e1, e2⟩ := s.out i c p
    exact ⟨(x8 i hi).1.trans e1.symm, (x8 i hi).2.trans (congrArg Vec.sec e2.symm)⟩
theorem covers_congr {l : List Nat} {ps ps' : FS} (p1 : ps'.phs = ps.phs) (p2 : ps'.ret = ps.ret) {n b v w}
    (c : Covers l ps n b v w) : Covers l ps' n b v w := by
  cases w <;> simp only [Covers, HasPh, p1, p2] at c ⊢ <;> exact c

theorem move {h h' : VH} {g g' : G2} {s s' : SSt} {ps ps' : FS} {τ τ' : Tb}
    (L : LinkB E cap k j (h, g) (s, ps) τ)
    (core : g'.s = coreOf s') (out : s'.out = none) (live : ∀ x ∈ h', ¬ x.1.final) (ext : Ext τ τ')
    (tbl : ∀ x y, (.hash x, .y y) ∈ h' → (.hash x, .y y) ∈ h ∨ look τ' x = some y)
    (form : ∀ n i w v, h'.Formed n i w v ↔ h.Formed n i w v) (sub : ∀ x ∈ h, x ∈ h')
    (c1 : s'.d2 = s.d2 ∧ s'.te = s.te) (c2 : s'.rdy = s.rdy) (c5 : s'.msgs = s.msgs)
    (p1 : ps'.phs = ps.phs) (p2 : ps'.ret = ps.ret) (p3 : ps'.msgs = ps.msgs) (p4 : ps'.vw = ps.vw)
    (kr : ps'.kr = if g'.s.nk ≤ j then {} else ⟨some g'.w, s'.te.map (·.1), s'.d2.isSome⟩)
    (hw : (s.d2 = none ∧ s.te = none) ∨ (g'.w = g.w ∧ g'.s.vq = g.s.vq))
    (lin1 : ∀ n ∈ g.s.lin, n ∈ g'.s.lin) (lin2 : ∀ n ∈ g'.s.lin, n ∈ g.s.lin ∨ ∀ i w v, ¬ h.Formed n i w v)
    (old : ∀ n R x, IsBat g n R x → IsBat g' n R x ∧ Same h g g' n R)
    (new : ∀ n R x, IsBat g' n R x → IsBat g n R x ∨ ∀ i w v, ¬ h.Formed n i w v)
    (blen : ps'.bats.length = g'.s.nb) (bsum : (ps'.bats.map (·.K / 4)).sum ≤ h'.blocks)
    (bat : ∀ n R x, IsBat g' n R x → ps'.bats[g'.s.blk n]? = some (g'.bat R n) ∧
      ∀ n' R' x', IsBat g' n' R' x' → g'.s.blk n' = g'.s.blk n → n' = n) :
    LinkB E cap k j (h', g') (s', ps') τ' := by
  refine ⟨core, out, live, fun x y hx => ?_, kr, fun hd n hn i ρ d v hf => ?_, fun y hd => ?_, fun hd n hn i V v hf => ?_, fun d hd => ?_, blen, bsum, bat,
    fun φ hφ => ?_, ?_, fun n hz => ?_, fun b hz => ?_, fun n R x hb i w v hf => ?_, fun M hM => ?_, fun M hM => ?_⟩
  · rcases tbl x y hx with a | a
    · exact ext _ _ (L.tbl x y a)
    · exact a
  · rcases lin2 n hn with a | a
    · exact L.ten (c1.2 ▸ hd) n a i ρ d v ((form ..).1 hf)
    · exact a i _ v ((form ..).1 hf)
  · have hd' : s.te = some y := c1.2 ▸ hd
    obtain ⟨n, hn, i, ρ, d, v, a, b⟩ := L.tes y hd'
    rcases hw with c | c
    · rw [c.2] at hd'; cases hd'
    · exact ⟨n, lin1 n hn, i, ρ, d, v, (form ..).2 a, by show y = (shiftOf g'.s.vq d, _); rw [c.2]; exact b⟩
  · rcases lin2 n hn with a | a
    · exact L.d2n (c1.1 ▸ hd) n a i V v ((form ..).1 hf)
    · exact a i _ v ((form ..).1 hf)
  · have hd' : s.d2 = some d := c1.1 ▸ hd
    obtain ⟨n, hn, i, V, v, a, b⟩ := L.d2s d hd'
    rcases hw with c | c
    · rw [c.1] at hd'; cases hd'
    · exact ⟨n, lin1 n hn, i, V, v, (form ..).2 a, by show d = d2Of k g'.w V; rw [c.1]; exact b⟩
  · have hφ : φ ∈ ps.phs := p1 ▸ hφ
    obtain ⟨n, R, x, b, a1, ⟨i, v, a2⟩, a3⟩ := L.phs φ hφ
    obtain ⟨b', S⟩ := old n R x b
    refine ⟨n, R, x, b', a1.trans S.blk.symm, ⟨i, v, (form ..).2 a2⟩, fun y e => ?_⟩
    obtain ⟨i', st, l, v', f, m⟩ := a3 y e; exact ⟨i', st, l, v', (form ..).2 f, m⟩
  · show ∀ (u u' : Nat) φ φ', ps'.phs[u]? = _ → ps'.phs[u']? = _ → _
    rw [p1]; exact L.one
  · obtain ⟨R, x, V, b, a1, a2, a3⟩ := L.rdy n (c2 ▸ hz)
    obtain ⟨b', S⟩ := old n R x b
    refine ⟨R, x, V, b', ?_, fun i hi => ?_, S.vAt a2 a3⟩
    · show ps'.vw (g'.s.blk n) = _; rw [p4, S.blk]; exact a1
    · obtain ⟨cs, y, o, f, p⟩ := a2 i hi; exact ⟨cs, y, o, f, sub _ p⟩
  · obtain ⟨n, hn, e⟩ := L.vw b (p4 ▸ hz)
    obtain ⟨R, x, V, b0, -⟩ := L.rdy n hn
    exact ⟨n, c2 ▸ hn, e.trans (old n R x b0).2.blk.symm⟩
  · have hf := (form ..).1 hf
    rcases new n R x hb with b | b
    · show Covers s'.rdy ps' n (g'.s.blk n) v w
      rw [c2, (old n R x b).2.blk]; exact covers_congr p1 p2 (L.cov n R x b i w v hf)
    · exact absurd hf (b _ _ _)
  · obtain ⟨n, hn, i, I, v, hf⟩ := L.msgs M (p3 ▸ hM)
    exact ⟨n, lin1 n hn, i, I, v, (form ..).2 hf⟩
  · show M ∈ s'.msgs; rw [c5]; exact L.sg M (p3 ▸ hM)

theorem neutral {h h' : VH} {g g' : G2} {s s' : SSt} {ps ps' : FS} {τ τ' : Tb}
    (L : LinkB E cap k j (h, g) (s, ps) τ)
    (core : g'.s = coreOf s') (out : s'.out = none) (live : ∀ x ∈ h', ¬ x.1.final) (ext : Ext τ τ')
    (tbl : ∀ x y, (.hash x, .y y) ∈ h' → (.hash x, .y y) ∈ h ∨ look τ' x = some y)
    (form : ∀ n i w v, h'.Formed n i w v ↔ h.Formed n i w v) (sub : ∀ x ∈ h, x ∈ h') (blocks : h.blocks ≤ h'.blocks)
    (c1 : s'.d2 = s.d2 ∧ s'.te = s.te) (c2 : s'.rdy = s.rdy) (c5 : s'.msgs = s.msgs)
    (p0 : ps'.bats = ps.bats) (p1 : ps'.phs = ps.phs) (p2 : ps'.ret = ps.ret) (p3 : ps'.msgs = ps.msgs) (p4 : ps'.vw = ps.vw)
    (kr : ps'.kr = if g'.s.nk ≤ j then {} else ⟨some g'.w, s'.te.map (·.1), s'.d2.isSome⟩)
    (hw : (s.d2 = none ∧ s.te = none) ∨ (g'.w = g.w ∧ g'.s.vq = g.s.vq))
    (lin1 : ∀ n ∈ g.s.lin, n ∈ g'.s.lin) (lin2 : ∀ n ∈ g'.s.lin, n ∈ g.s.lin ∨ ∀ i w v, ¬ h.Formed n i w v)
    (bat : ∀ n R x, IsBat g' n R x ↔ IsBat g n R x) (same : ∀ n R x, IsBat g n R x → Same h g g' n R) (e5 : g'.s.nb = g.s.nb) :
    LinkB E cap k j (h', g') (s', ps') τ' := by
  refine move L core out live ext tbl form sub c1 c2 c5 p1 p2 p3 p4 kr hw lin1 lin2
    (fun n R x b => ⟨(bat ..).2 b, same n R x b⟩) (fun n R x b => .inl ((bat ..).1 b)) ?_ ?_ fun n R x b => ?_
  · rw [p0, e5]; exact L.blen
  · rw [p0]; exact Nat.le_trans L.bsum blocks
  · have b := (bat ..).1 b
    have S := same n R x b
    rw [p0, S.blk, S.bat]
    refine ⟨(L.bat n R x b).1, fun n' R' x' b' e => ?_⟩
    have b' := (bat ..).1 b'
    rw [(same n' R' x' b').blk] at e
    exact (L.bat n R x b).2 n' R' x' b' e
theorem formed_cons {h : VH} {q : VQ} {a : VA} (hq : ∀ n i w, q ≠ .form n i w) (n i w v) :
    VH.Formed ((q, a) :: h) n i w v ↔ h.Formed n i w v := by
  unfold VH.Formed
  exact ⟨fun e => (List.mem_cons.1 e).resolve_left fun e => hq n i w (Prod.mk.inj e).1.symm, List.mem_cons_of_mem _⟩
theorem live_cons {h : VH} {q : VQ} {a : VA} (hl : ∀ x ∈ h, ¬ x.1.final) (hq : ¬ q.final) : ∀ x ∈ (q, a) :: h, ¬ x.1.final :=
  fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact hq; exact hl x hx
theorem hash_cons {h : VH} {q : VQ} {a : VA} {τ : Tb} (hq : ∀ x, q ≠ .hash x) (x y) (e : (VQ.hash x, VA.y y) ∈ (q, a) :: h) :
    (VQ.hash x, VA.y y) ∈ h ∨ look τ x = some y :=
  .inl ((List.mem_cons.1 e).resolve_left fun e => hq x (Prod.mk.inj e).1.symm)

theorem formed_passed {h : VH} (hl : AllLegal E cap h) {n i w v} (hf : h.Formed n i w v) : ∃ cs, h.Passed n i cs := by
  induction h with
  | nil => cases hf
  | cons x h ih =>
    have up : ∀ cs, VH.Passed h n i cs → VH.Passed (x :: h) n i cs :=
      fun cs ⟨a, b, c, d⟩ => ⟨a, b, c, List.mem_cons_of_mem _ d⟩
    rcases List.mem_cons.1 hf with e | e
    · have := hl.1; rw [← e] at this
      obtain ⟨R, cs, _, hp, _⟩ := this.2.2.2
      exact ⟨cs, up cs hp⟩
    · obtain ⟨cs, hp⟩ := ih hl.2 e; exact ⟨cs, up cs hp⟩
theorem stored_passed {h : VH} (hl : AllLegal E cap h) {n i p k' d} (hf : h.Stored n i p k' d) : ∃ cs, h.Passed n i cs := by
  induction h with
  | nil => obtain ⟨_, e⟩ := hf; cases e
  | cons x h ih =>
    have up : ∀ cs, VH.Passed h n i cs → VH.Passed (x :: h) n i cs :=
      fun cs ⟨a, b, c, d⟩ => ⟨a, b, c, List.mem_cons_of_mem _ d⟩
    obtain ⟨a, hf⟩ := hf
    rcases List.mem_cons.1 hf with e | e
    · have := hl.1; rw [← e] at this
      obtain ⟨R, cs, _, hp, _⟩ := this.2.2.2
      exact ⟨cs, up cs hp⟩
    · obtain ⟨cs, hp⟩ := ih hl.2 ⟨a, e⟩; exact ⟨cs, up cs hp⟩

end E2E.PB.Rr
