import Model.PB.RaAct
namespace E2E.PB.Ra
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

structure Pre (j : Nat) (Jp Pp : Nat → Id → Prop) (g : G2) (n : Nat) : Prop where
  run : ∀ R ω t fx, g.s.runs[n]? = some (R, ω, t, fx) → R.Ok ∧ EngOk R t ∧
    (∀ i J, t.join i = some J → J.key = g.s.v.key n i) ∧
    (R.kind = .reshare → ∀ i ∈ R.S, (t.join i).isSome → Jp n i ∧ (g.s.v.key n i).Len (3968, 1792)) ∧
    (fx = none → R.kind ≠ .reshare → ∀ i, ¬ Pp n i) ∧ (fx = none → R.kind = .keygen → n ∉ g.s.lin ∧ ∀ i, ¬ Jp n i) ∧
    ∀ i, Pp n i → (t.join i).isSome
  lin0 : g.s.nk = j → g.s.lin = []

def ActRel (k : FKey) (Jp Pp : Nat → Id → Prop) (n : Nat) (x : RunIn) (r : VA × SSt) (r' : VA × G2) : Prop :=
  r.1 = r'.1 ∧ (passA r'.1 → ∃ i z, x = .reply i z) ∧
    LinkS k Jp (fun m i' => Pp m i' ∨ (m = n ∧ i' = Par.actor x ∧ passA r'.1)) r.2 r'.2

theorem Cpl.bind_right {A B W : Type} {P : A → B → Prop} {d : Dist A} (D : Dist W) {u : W → Dist A} {v : W → Dist B}
    (e : ∀ f, d.E f = D.E fun w => (u w).E f) (h : ∀ w, Cpl P (u w) (v w)) : Cpl P d (D.bind v) := fun f f' hf h0 => by
  rw [e, Dist.E_bind]; exact Dist.E_mono _ fun w => h w f f' hf h0
theorem keys_of {t : RunSt} {u : RunSt} {x : RunIn} {key : Id → Vec} (h : KeyKept t u x)
    (a : ∀ i J, t.join i = some J → J.key = key i) (b : ∀ i J, x = .join i J → J.key = key i) :
    ∀ i J, u.join i = some J → J.key = key i := fun i J c => by
  rcases h i J c with ⟨J0, d, e⟩ | ⟨J0, d, e⟩
  · rw [← e]; exact a i J0 d
  · rw [← e]; exact b i J0 d
theorem cStore_kb {R : Par} (h : R.kind ≠ .reshare) : R.cStore = R.cOld := if_neg h

theorem act_link (E : Env) (k : FKey) (j : Nat) {Jp Pp : Nat → Id → Prop} {s : SSt} {g : G2} (L : LinkS k Jp Pp s g) {n : Nat}
    (P : Pre j Jp Pp g n) {x x' : RunIn} (hx : stripX x = stripX x') (hkx : ∀ i J, x = .join i J → J.key = s.v.key n i) :
    Cpl (ActRel k Jp Pp n x) (act1 (some k) j s n x) (act2 E k j g n x') := by
  unfold act1 act2
  cases hr : s.runs[n]? with
  | none => exact Cpl.zero _
  | some z =>
  obtain ⟨R, ω, t, fx⟩ := z
  obtain ⟨t', fx', l1, l2, l3, l4, l5, _⟩ := L.run n R ω t fx hr
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := P.run R ω t' fx' l1
  have hb0 : (if n ∈ g.s.lin then hidOf k g R fx' n else .zero) = bOf k g n := by unfold bOf; rw [hid_eq l1]
  rw [l1]
  simp only [← actor_strip hx]
  by_cases hk : R.kind = .reshare
  · rw [if_pos hk, if_pos hk]
    have kb : (∀ j ∈ R.hon R.places, (t'.join j).isSome) → KeysBy R t t' (bOf k g n) := by
      intro all
      have e : bOf k g n = if n ∈ g.s.lin then PB.hk k else .zero := by rw [← hb0]; simp only [hidOf, hk]
      refine ⟨fun m hm => ?_, fun m hm => ?_, fun i hi => ?_⟩
      · rw [e]; split
        · exact (hk_out k).1 m hm
        · rfl
      · rw [e]; split
        · exact (hk_out k).2 m hm
        · rfl
      · obtain ⟨a, c⟩ := List.mem_filter.1 hi
        have jn := all i (List.mem_filter.2 ⟨List.mem_append_left _ a, c⟩)
        obtain ⟨J', hJ'⟩ := Option.isSome_iff_exists.1 jn
        obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 ((strip_some l2 i).trans jn)
        have := p4 hk i a jn
        unfold Par.keyAt
        rw [hJ, hJ', e]
        show J.key.sec = J'.key.sec.add _
        rw [l3 i J hJ, p3 i J' hJ', l5 i]
        by_cases d : n ∈ g.s.lin
        · rw [if_pos ⟨d, this.1⟩, if_pos d]; exact (plus_sec this.2 k _ _).1
        · rw [if_neg fun c => d c.1, if_neg d, add_at_zero]
    refine (stepR_cpl p1 ω p2 l2 hx kb).map fun y y' c => ?_
    have cs : R.cStore = R.cNew := if_pos hk
    have ln : lOf g R n = none := if_neg fun c => by rw [hk] at c; cases c.2
    obtain ⟨a, b, d⟩ := keep_link (s0 := s) (g0 := g) (y := (y.1, y.2, fx)) (y' := (y'.1, y'.2, fx')) (l := none) L hr ⟨rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ L.nk (cs ▸ c.1) c.2.1 (keys_of c.2.2.1 l3 hkx) (ln ▸ l4) hb0 ln (fun _ _ => ⟨rfl, Iff.rfl, fun _ => rfl⟩)
      (fun _ => Iff.rfl) fun _ _ => ⟨rfl, by rw [ln]; rfl⟩
    exact ⟨a, fun h => c.2.2.2 (b.1 h), d⟩
  rw [if_neg hk, if_neg hk]
  obtain ⟨r1, r2⟩ := step_keys R ω (EngOk.of_strip l2 p2) l2 hx fun c => absurd c hk
  have plain : ∀ (s0 : SSt) (g0 : G2), s0.v = s.v ∧ s0.runs = s.runs → g0.s = { g.s with nk := s0.nk } → g0.w = g.w →
      g0.d = g.d → g0.xk = g.xk → g0.lt = g.lt → (fx'.isSome ∨ isPass (R.step ω t' x').1 = false ∨ n ∉ g.s.lin) →
      Cpl (ActRel k Jp Pp n x) ((R.stepKB ω t (R.fresh ω (R.step ω t x).2) fx x).map (keep s0 n (Par.actor x) R ω))
        ((R.stepKB ω t' (R.fresh ω (R.step ω t' x').2) fx' x').map fun y =>
          ((keep g0.s n (Par.actor x) R ω y).1, { g0 with s := (keep g0.s n (Par.actor x) R ω y).2 })) := by
    intro s0 g0 a1 a2 a3 a4 a5 a7 a6
    have gb : ∀ m, bOf k g0 m = bOf k g m := fun m => by unfold bOf G2.hid; simp only [a2, a3, a4, a5]
    refine (stepKB_cpl hk ω p2 l2 hx l4 fun o cs first h1 h2 => ?_).map fun y y' c => ?_
    · rw [fresh_strip R ω r2]
      have : n ∉ g.s.lin := by
        rcases a6 with a | a | a
        · rw [h2] at a; cases a
        · rw [h1] at a; cases a
        · exact a
      intro f f' hf _
      have ln : lOf g R n = none := if_neg fun c => this c.1
      exact Dist.E_mono _ fun d => hf d d ⟨by unfold bOf; rw [if_neg this, add_zero'], rfl, by rw [ln]; rfl,
        fun c => by rw [ln] at c; cases c⟩
    · obtain ⟨a, b, d⟩ := keep_link (s0 := s0) (g0 := g0) L hr a1 (by rw [a2]; exact ⟨rfl, rfl, rfl, rfl⟩) (by rw [a2])
        (cStore_kb hk ▸ c.1) c.2.1 (keys_of c.2.2.1 l3 hkx) c.2.2.2.1 (by
          rw [← hb0, a2]
          by_cases e : n ∈ g.s.lin
          · rw [c.2.2.2.2.2.1 (by rcases a6 with a | a | a; exact Or.inl a; exact Or.inr a; exact absurd e a)]
            simp only [e, if_true, hidOf, a3, a4, a5]
          · simp only [e, if_false])
        (by unfold lOf; simp only [a2, a7]) (fun m _ => ⟨gb m, by rw [a2], fun _ => by rw [a7]⟩) (fun _ => by rw [a2])
        fun i' c' => ⟨rfl, dOf_join R ω _ (c.2.2.2.2.2.2.2 i' ((strip_some l2 i').trans (p7 i' c')))⟩
      exact ⟨a, fun h => c.2.2.2.2.1 (b.1 h), d⟩
  rw [r1]
  cases ho : (R.step ω t' x').1 with
  | pass o cs first =>
    cases fx' with
    | some y =>
      obtain rfl : fx = some _ := l4.1
      exact plain s g ⟨rfl, rfl⟩ (by rw [L.nk]) rfl rfl rfl rfl (Or.inl rfl)
    | none =>
      obtain rfl : fx = none := l4.1
      have np := p5 rfl hk
      have ho1 : (R.step ω t x).1 = .pass o cs first := r1.trans ho
      have ea : a0 R ω (R.step ω t x).2 cs = a0 R ω (R.step ω t' x').2 cs := by unfold a0; rw [outAt_strip R ω r2]
      simp only []
      by_cases kg : R.kind = .keygen
      · rw [if_pos kg, if_pos kg, L.nk]
        obtain ⟨nl, nj⟩ := p6 rfl kg
        by_cases e : g.s.nk = j
        · rw [if_pos e, if_pos e]
          have l0 := P.lin0 e
          refine Cpl.bind_right _ (u := fun w => (R.stepKB ω t (fun _ _ => .pure
            (newK (a0 R ω (R.step ω t x).2 cs) (Par.wide (R.viewAt ω (R.step ω t x).2 R.i0)) ⟨k.s, k.sd, w⟩,
             leadK (a0 R ω (R.step ω t x).2 cs) (Par.wide (R.viewAt ω (R.step ω t x).2 R.i0)) ⟨k.s, k.sd, w⟩, fun _ => 0)) none x).map
              (keep { s with nk := g.s.nk + 1 } n (Par.actor x) R ω)) (fun f => ?_) fun w => ?_
          · simp only [Dist.E_map]
            exact stepKB_law ho1 _ _ (fun G => by unfold lawK; rw [Dist.E_map]) _
          · refine (stepKB_cpl (b := hidK k w) (l := none) hk ω p2 l2 hx ⟨rfl, fun c => nomatch c⟩ fun o' cs' first' h1 _ => ?_).map fun y y' c => ?_
            · rw [ho] at h1; cases h1
              rw [ea, viewAt_strip R ω r2]
              exact Cpl.pure ⟨(visK_add k _ _ w).1.symm, by rw [(visK_add k _ _ w).2], rfl, fun c => nomatch c⟩
            · obtain ⟨a, b, d⟩ := keep_link (s0 := { s with nk := g.s.nk + 1 })
                (g0 := { g with w := w, s := { g.s with
                  nk := g.s.nk + 1, sd := k.sd, lin := n :: g.s.lin
                  vq := (visK (a0 R ω (R.step ω t' x').2 cs) (Par.wide (R.viewAt ω (R.step ω t' x').2 R.i0)) (xOf k w) k.sd).1.q } }) L hr
                ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl (cStore_kb hk ▸ c.1) c.2.1 (keys_of c.2.2.1 l3 hkx) c.2.2.2.1
                (by simp only [List.mem_cons, true_or, if_true, hidOf, kg]) (if_neg fun c => by rw [kg] at c; cases c.2)
                (fun m hm => ⟨by unfold bOf; simp only [l0, List.mem_cons, hm, List.not_mem_nil, or_self, if_false],
                  by simp only [List.mem_cons, hm, false_or], fun _ => rfl⟩)
                (fun i => ⟨fun c => absurd c.2 (nj i), fun c => absurd c.2 (nj i)⟩) fun i c => absurd c (np i)
              exact ⟨a, fun h => c.2.2.2.2.1 (b.1 h), d⟩
        · rw [if_neg e, if_neg e]
          exact plain { s with nk := g.s.nk + 1 } { g with s := { g.s with nk := g.s.nk + 1 } } ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl
            (Or.inr (Or.inr nl))
      · rw [if_neg kg, if_neg kg]
        by_cases e : n ∈ g.s.lin
        · rw [if_pos e]
          have kb : R.kind = .batch := by cases c : R.kind <;> simp_all
          refine Cpl.bind_right _ (u := fun d => (unifT (Ix → FP)).bind fun lt => (R.stepKB ω t (fun _ _ => .pure
            (newB R.f R.K (liveOf R (cs.take (R.k + 6))) R.inX (R.xkn ω (R.step ω t x).2 (cs.take (R.k + 6)) (a0 R ω (R.step ω t x).2 cs))
              (R.ykn ω (R.step ω t x).2 (cs.take (R.k + 6)) (a0 R ω (R.step ω t x).2 cs)) (flip k d), fun _ => 0, lt)) none x).map
              (keep s n (Par.actor x) R ω)) (fun f => ?_) fun d => Cpl.bind_right _ (fun f => Dist.E_bind _ _ _) fun lt => ?_
          · simp only [Dist.E_map, Dist.E_bind]
            refine Eq.trans (stepKB_law ho1 ((batchDraw R.f R.K).bind fun d => (unifT (Ix → FP)).map fun lt => (d, lt))
              (fun z => (newB R.f R.K (liveOf R (cs.take (R.k + 6))) R.inX
                (R.xkn ω (R.step ω t x).2 (cs.take (R.k + 6)) (a0 R ω (R.step ω t x).2 cs))
                (R.ykn ω (R.step ω t x).2 (cs.take (R.k + 6)) (a0 R ω (R.step ω t x).2 cs)) (flip k z.1), fun _ => 0, z.2))
              (fun G => ?_) _) ?_
            · unfold Par.fresh
              rw [if_neg kg]
              simp only [Dist.E_map, Dist.E_bind]
              exact flip_law k R.f R.K R.f R.K _ _ _ _ fun z => (unifT (Ix → FP)).E fun lt => G (z, fun _ => 0, lt)
            · simp only [Dist.E_map, Dist.E_bind]
          · refine (stepKB_cpl (b := hidB k R.f R.K (liveOf R (cs.take (R.k + 6))) R.inX
              (R.xkn ω (R.step ω t' x').2 (cs.take (R.k + 6)) (a0 R ω (R.step ω t' x').2 cs)) d) (l := some lt) hk ω p2 l2 hx
              ⟨rfl, fun _ z c => by cases c⟩ fun o' cs' first' h1 _ => ?_).map fun y y' c => ?_
            · rw [ho] at h1; cases h1
              rw [ea, xkn_strip R ω r2, ykn_strip R ω r2]
              exact Cpl.pure ⟨(visB_add k _ _ _ _ _ _ d).symm, rfl, rfl, fun _ => rfl⟩
            · obtain ⟨z, z1, z2⟩ := c.2.2.2.2.2.2.1 _ _ _ ho rfl
              obtain ⟨a, b, d⟩ := keep_link (s0 := s) (g0 := { g with
                  d := upd g.d n d
                  xk := upd g.xk n (R.xkn ω (R.step ω t' x').2 (cs.take (R.k + 6)) (a0 R ω (R.step ω t' x').2 cs))
                  lt := upd g.lt n lt
                  s := { g.s with
                    nb := g.s.nb + 1, blk := upd g.s.blk n g.s.nb
                    yk := upd g.s.yk n (R.ykn ω (R.step ω t' x').2 (cs.take (R.k + 6)) (a0 R ω (R.step ω t' x').2 cs))
                    ws := upd g.s.ws n (wsOf E k ⟨R.f, R.K, R.hon R.S,
                      R.xkn ω (R.step ω t' x').2 (cs.take (R.k + 6)) (a0 R ω (R.step ω t' x').2 cs), d, lt⟩) } }) L hr
                ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ L.nk (cStore_kb hk ▸ c.1) c.2.1 (keys_of c.2.2.1 l3 hkx) c.2.2.2.1
                (by simp only [e, if_true, hidOf, kb, z1, z2, upd]) (by simp only [lOf, e, kb, and_self, if_true, upd])
                (fun m hm => ⟨by unfold bOf G2.hid; simp only [upd, hm, if_false], Iff.rfl, fun _ => by simp only [upd, hm, if_false]⟩)
                (fun i => Iff.rfl) fun i c => absurd c (np i)
              exact ⟨a, fun h => c.2.2.2.2.1 (b.1 h), d⟩
        · rw [if_neg e]
          exact plain s g ⟨rfl, rfl⟩ (by rw [L.nk]) rfl rfl rfl rfl (Or.inr (Or.inr e))
  | quiet => exact plain s g ⟨rfl, rfl⟩ (by rw [L.nk]) rfl rfl rfl rfl (Or.inr (Or.inl (by rw [ho]; rfl)))
  | msg m => exact plain s g ⟨rfl, rfl⟩ (by rw [L.nk]) rfl rfl rfl rfl (Or.inr (Or.inl (by rw [ho]; rfl)))
  | complaint c => exact plain s g ⟨rfl, rfl⟩ (by rw [L.nk]) rfl rfl rfl rfl (Or.inr (Or.inl (by rw [ho]; rfl)))
  | disclose v => exact plain s g ⟨rfl, rfl⟩ (by rw [L.nk]) rfl rfl rfl rfl (Or.inr (Or.inl (by rw [ho]; rfl)))

end E2E.PB.Ra
