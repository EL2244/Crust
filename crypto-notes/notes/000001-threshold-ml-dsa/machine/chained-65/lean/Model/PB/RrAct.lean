import Model.PB.RrSimple
import Model.PB.Eng
namespace E2E.PB.Rr
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat}
attribute [local irreducible] Par.step Par.fresh Par.outAt Par.xkn Par.ykn Par.cand secOf Par.moved batchDraw

theorem keep_core (s : SSt) (n i R ω y) :
    (keep (coreOf s) n i R ω y).1 = (keep s n i R ω y).1 ∧ (keep (coreOf s) n i R ω y).2 = coreOf (keep s n i R ω y).2 := by
  obtain ⟨o, r⟩ := y; cases o <;> exact ⟨rfl, rfl⟩
theorem keep_fields (s : SSt) (n i R ω y) : let s' := (keep s n i R ω y).2
    s'.runs = s.runs.set n (R, ω, y.2) ∧ s'.d2 = s.d2 ∧ s'.pz = s.pz ∧ s'.gz = s.gz ∧ s'.cz = s.cz ∧ s'.msgs = s.msgs ∧
    s'.out = s.out ∧ s'.nk = s.nk ∧ s'.lin = s.lin ∧ s'.blk = s.blk ∧ s'.yk = s.yk ∧ s'.nb = s.nb ∧ s'.sd = s.sd ∧ s'.v.key = s.v.key ∧
    s'.te = s.te ∧ s'.vq = s.vq := by
  obtain ⟨o, r⟩ := y; cases o <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem keep_out (s : SSt) (n i R ω) (y : RunOut × RunSt × Option Fix) (m i') (c : IsPass y.1 → m = n → i' ≠ i) :
    (keep s n i R ω y).2.v.out m i' = s.v.out m i' := by
  obtain ⟨o, r⟩ := y
  cases o with
  | pass o cs f =>
    show upd2 s.v.out n i o m i' = _
    unfold upd2 E2E.upd
    by_cases e : m = n
    · rw [if_pos e, if_neg (c ⟨_, _, _, rfl⟩ e), e]
    · rw [if_neg e]
  | _ => rfl

theorem stepKB_fix {R : Par} {ω t law fx x y} (h : (R.stepKB ω t law fx x).Supp y) :
    y.2.2 = fx ∨ (fx = none ∧ ∃ o cs f z, (R.step ω t x).1 = .pass o cs f ∧ y.2.2 = some z ∧ z.cs = cs.take (R.k + 6)) := by
  unfold Par.stepKB at h
  dsimp only at h
  split at h
  · rename_i o cs f e
    split at h
    · obtain ⟨d, _, rfl⟩ := supp_map h; exact .inr ⟨rfl, o, cs, f, _, e, rfl, rfl⟩
    · obtain ⟨_, h, _⟩ := h; cases h
  · split at h
    · rw [supp_pure h]; exact .inl rfl
    · obtain ⟨_, h, _⟩ := h; cases h
  · rw [supp_pure h]; exact .inl rfl

theorem stepKB_pass {R : Par} {ω t law fx x y} (h : (R.stepKB ω t law fx x).Supp y) (p : IsPass y.1) : IsPass (R.step ω t x).1 := by
  unfold Par.stepKB at h
  dsimp only at h
  split at h
  · rename_i o cs f e; exact ⟨_, _, _, e⟩
  · rename_i o cs f z e; exact ⟨_, _, _, e⟩
  · rw [supp_pure h] at p; exact p

structure Plain (q : VQ) : Prop where
  fin : ¬ q.final
  hash : ∀ x, q ≠ .hash x
  form : ∀ n i w, q ≠ .form n i w

theorem isBat_set {g g' : G2} {n R ω t fx t' fx'} (hr : g.s.runs[n]? = some (R, ω, t, fx))
    (hs : g'.s.runs = g.s.runs.set n (R, ω, t', fx')) (hl : ∀ m, m ≠ n → (m ∈ g'.s.lin ↔ m ∈ g.s.lin))
    (hn : (fx' = fx ∧ (n ∈ g'.s.lin ↔ n ∈ g.s.lin)) ∨ (fx = none ∧ (R.kind ≠ .batch ∨ n ∉ g'.s.lin))) (m R' x) :
    IsBat g' m R' x ↔ IsBat g m R' x := by
  unfold IsBat
  by_cases c : m = n
  · subst c
    rw [hs, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hr).1, hr]
    rcases hn with ⟨rfl, a⟩ | ⟨rfl, a⟩
    · rw [a]
      refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩ <;> rintro ⟨_, _, e⟩ <;> cases e <;> exact ⟨_, _, rfl⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨a1, a2, _, _, e⟩; cases e; exact absurd a2 (a.resolve_right fun z => z a1)
      · rintro ⟨_, _, _, _, e⟩; cases e
  · rw [hl m c, hs, List.getElem?_set_ne (Ne.symm c)]

theorem link_keep {h : VH} {s s1 : SSt} {w w1 d xk lt} {ps ps1 : FS} {τ : Tb} {q : VQ} {a : VA}
    (L : LinkB E cap k j (h, ⟨coreOf s, w, d, xk, lt⟩) (s, ps) τ) (hl : AllLegal E cap h) (hq : Plain q) {n R ω t fx}
    (hr : s.runs[n]? = some (R, ω, t, fx)) (i) (y : RunOut × RunSt × Option Fix)
    (e : s1.runs = s.runs ∧ s1.d2 = s.d2 ∧ s1.pz = s.pz ∧ s1.gz = s.gz ∧ s1.cz = s.cz ∧ s1.msgs = s.msgs ∧ s1.out = s.out ∧
      s1.blk = s.blk ∧ s1.yk = s.yk ∧ s1.nb = s.nb ∧ s1.v = s.v ∧ s1.te = s.te)
    (p : ps1.bats = ps.bats ∧ ps1.phs = ps.phs ∧ ps1.ret = ps.ret ∧ ps1.msgs = ps.msgs)
    (kr : ps1.kr = if s1.nk ≤ j then {} else ⟨some w1, s1.te.map (·.1), s1.d2.isSome⟩)
    (hw : (s.d2 = none ∧ s.te = none) ∨ (w1 = w ∧ s1.vq = s.vq))
    (ka : s1.sd = s.sd ∨ s.lin = []) (once : R.kind = .batch → IsPass y.1 → ∀ cs, ¬ h.Passed n i cs)
    (lin : s1.lin = s.lin ∨ (s1.lin = n :: s.lin ∧ ∀ i w v, ¬ h.Formed n i w v))
    (hn : (y.2.2 = fx ∧ s1.lin = s.lin) ∨ (fx = none ∧ (R.kind ≠ .batch ∨ n ∉ s1.lin))) :
    LinkB E cap k j ((q, a) :: h, ⟨(keep (coreOf s1) n i R ω y).2, w1, d, xk, lt⟩) ((keep s1 n i R ω y).2, ps1) τ := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16⟩ := keep_fields s1 n i R ω y
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := e
  rw [(keep_core s1 n i R ω y).2]
  refine neutral L rfl (k7.trans (e7.trans L.out)) (live_cons L.live hq.fin) (Ext.refl _) (hash_cons hq.hash)
    (formed_cons hq.form) (fun _ => List.mem_cons_of_mem _) (blocks_le_cons hl _) ⟨k2.trans e2, k15.trans e12⟩ (k3.trans e3) (k4.trans e4)
    (k5.trans e5) (k6.trans e6) p.1 p.2.1 p.2.2.1 p.2.2.2 ?_ (hw.imp_right fun z => ⟨z.1, k16.trans z.2⟩) ?_ ?_ ?_ (fun m R' x b => ?_) (k12.trans e10)
  rotate_right
  · refine ⟨rfl, congrFun (k10.trans e8) m, congrFun (k11.trans e9) m, k13.trans (ka.resolve_right fun z => ?_), fun i' cs ps => ⟨?_, ?_⟩⟩
    · have : m ∈ s.lin := b.1
      rw [z] at this; cases this
    · show (keep s1 n i R ω y).2.v.out m i' = s.v.out m i'
      rw [keep_out, e11]
      rintro c rfl rfl
      obtain ⟨_, b2, _, _, b3⟩ := b
      have b3 : s.runs[m]? = _ := b3
      rw [hr] at b3; cases b3
      exact once b2 c cs ps
    · show (keep s1 n i R ω y).2.v.key m i' = s.v.key m i'
      rw [k14, e11]
  · show _ = if (keep s1 n i R ω y).2.nk ≤ j then _ else (⟨some w1, (keep s1 n i R ω y).2.te.map (·.1), (keep s1 n i R ω y).2.d2.isSome⟩ : KSt)
    rw [k8, k2, k15]; exact kr
  · intro m hm
    show m ∈ (keep s1 n i R ω y).2.lin
    rw [k9]; rcases lin with c | c
    · rw [c]; exact hm
    · rw [c.1]; exact List.mem_cons_of_mem _ hm
  · intro m hm
    have hm : m ∈ (keep s1 n i R ω y).2.lin := hm
    rw [k9] at hm; rcases lin with c | c
    · rw [c] at hm; exact .inl hm
    · rw [c.1] at hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr c.2
      · exact .inl hm
  · refine isBat_set (t' := y.2.1) (fx' := y.2.2) hr (k1.trans (by rw [e1]; rfl)) (fun m hm => ?_) ?_
    · show m ∈ (keep s1 n i R ω y).2.lin ↔ m ∈ s.lin
      rw [k9]; rcases lin with c | c
      · rw [c]
      · rw [c.1]; simp [hm]
    · show (_ ∧ (n ∈ (keep s1 n i R ω y).2.lin ↔ n ∈ s.lin)) ∨ (_ ∧ (_ ∨ n ∉ (keep s1 n i R ω y).2.lin))
      rw [k9]; rcases hn with c | c
      · exact .inl ⟨c.1, by rw [c.2]⟩
      · exact .inr c

theorem fin_le {f : VA × (VH × G2) → Tb → Rat} {f' : VA × (SSt × FS) → Tb → Rat}
    (le : ∀ a t t' τ, LinkB E cap k j t t' τ → f (a, t) τ ≤ f' (a, t') τ) {h : VH} {q : VQ} (s1 : SSt) (w1 d xk lt) (ps1 : FS) (τ : Tb)
    (n i R ω) (D : Dist (RunOut × RunSt × Option Fix))
    (hL : ∀ y a, D.Supp y → LinkB E cap k j ((q, a) :: h, ⟨(keep (coreOf s1) n i R ω y).2, w1, d, xk, lt⟩) ((keep s1 n i R ω y).2, ps1) τ) :
    (D.map fun y => ((keep (coreOf s1) n i R ω y).1, (⟨(keep (coreOf s1) n i R ω y).2, w1, d, xk, lt⟩ : G2))).E
      (fun r => f (r.1, ((q, r.1) :: h, r.2)) τ) ≤
    exF E cap k (.coin D fun y => .ret (keep s1 n i R ω y)) ps1 τ fun r ps τ' => f' (r.1, (r.2, ps)) τ' := by
  rw [E_map, exF_coin]
  refine E_mono_supp fun y hy => ?_
  rw [exF_ret, ← (keep_core s1 n i R ω y).1]
  exact le _ _ _ _ (hL y _ hy)

attribute [local irreducible] draws wideL Dist.map in
theorem kg_call {ps : FS} (hp : ps.kr = {}) (τ : Tb) {β : Type} (K : KA → FP' β) (F : β → FS → Tb → Rat) :
    exF E cap k (askK .first K) ps τ F =
      (draws wideL 0 2865).E fun w => exF E cap k (K (.masked (xOf k w) k.sd)) { ps with kr := ⟨some w, none, false⟩ } τ F := by
  unfold askK
  rw [exF_ask]
  obtain ⟨kr, b, ph, rt, ms⟩ := ps
  have hp : kr = {} := hp
  subst hp
  refine (ex_coin ((draws wideL 0 2865).map fun w => (KA.masked (xOf k w) k.sd, (⟨some w, none, false⟩ : KSt)))
    (fun r => .ret (A2.kg r.1, (⟨r.2, b, ph, rt, ms⟩ : FS))) τ _).trans ?_
  rw [E_map]
  exact E_congr _ fun w => ex_ret _ _ _

attribute [local irreducible] unifT wsOf in
theorem sample_call {ps : FS} {f K H xk} (c : 1 ≤ f ∧ f ≤ 63 ∧ K = 32 ∧ ps.kr.e.isSome ∧ List.Nodup H ∧ 2 ≤ H.length ∧
      (ps.bats.map (·.K / 4)).sum + K / 4 ≤ cap.blk) (τ : Tb) {β : Type} (N : A2 → FP' β) (F : β → FS → Tb → Rat) :
    exF E cap k (.ask (.sample f K H xk) N) ps τ F = (batchDraw f K).E fun d => (unifT (Ix → FP)).E fun lt =>
      exF E cap k (N (.drawn d.sh (wsOf E k ⟨f, K, H, xk, d, lt⟩))) { ps with bats := ps.bats ++ [⟨f, K, H, xk, d, lt⟩] } τ F := by
  rw [exF_ask]
  unfold fun2
  dsimp only
  rw [if_neg (not_not_intro c), ex_coin]
  refine E_congr _ fun d => ?_
  rw [ex_coin]
  refine E_congr _ fun lt => ?_
  rw [ex_ret]; unfold wsOf; rfl

end E2E.PB.Rr
