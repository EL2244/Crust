import Model.PB.TrActR
import Model.PB.TrOnline
import Model.PB.BaseKeep
namespace E2E.PB.Tr
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PB
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab Par.send Par.out Par.conv Par.test Par.Form Par.Own Par.outK Par.step Par.stepKB
  Par.stepR keep Par.xkn Par.ykn Par.outAt Par.cand

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g g1 g' : G2}

theorem prodF_out {J Ev : Type} [DecidableEq J] {d : J → Dist Ev} {e₀ : J → Ev} {u : List J} {e : J → Ev}
    (s : (prodF d e₀ u).Supp e) {b : J} (hb : b ∉ u) : e b = e₀ b := by
  induction u generalizing e with
  | nil => rw [supp_pure s]
  | cons a u ih =>
    obtain ⟨x, -, s1⟩ := supp_bind s
    obtain ⟨e', s2, e2⟩ := supp_map s1
    rw [e2, setAt_ne _ _ fun c : b = a => hb (by rw [c]; exact List.mem_cons_self)]
    exact ih s2 fun c => hb (List.mem_cons_of_mem _ c)
theorem unifNat_lt {n x : Nat} (h : (unifNat n).Supp x) : x < n := by
  obtain ⟨w, hw, _⟩ := h
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hw
  cases e; exact List.mem_range.1 hy
theorem batch_r {f K : Nat} {d : BatchDraw} (s : (batchDraw f K).Supp d) (b u : Nat) : (d.nonceKit b).r u < 16291530649 := by
  obtain ⟨sh, -, s1⟩ := supp_bind s
  obtain ⟨x, -, s2⟩ := supp_bind s1
  obtain ⟨dt, -, s2⟩ := supp_bind s2
  obtain ⟨nonceKit, s3, s2'⟩ := supp_bind s2
  obtain ⟨ex, -, e3⟩ := supp_map s2'
  rw [e3]
  show (nonceKit b).r u < _
  by_cases c : b ∈ List.range (nKit K)
  · obtain ⟨w, -, s4⟩ := supp_bind (prodF_supp s3 b c)
    obtain ⟨e, -, s5⟩ := supp_bind s4
    obtain ⟨r, hr, e6⟩ := supp_map s5
    rw [e6]
    show r u < _
    by_cases c' : u ∈ List.range 2
    · exact unifNat_lt (prodF_supp hr u c')
    · rw [prodF_out hr c']; omega
  · rw [prodF_out s3 c]; show 0 < _; omega
theorem visK_ok (k : FKey) (a : Sec) (w0 x : Nat → Int) : let v := (visK a w0 x k.sd).1
    (∀ m, m < 5504 → v.p m = 0) ∧ v.p 5504 = 1 ∧ v.p 5505 = 1 ∧ (∀ m, m < 12 → v.p (5506 + m) = (k.sd m : FP)) ∧ v.q = v.q := by
  refine ⟨fun m c => if_pos c, rfl, rfl, fun m c => ?_, rfl⟩
  show (if _ then _ else _) = _
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 5506 + m - 5506 = m by omega]

theorem vis_act (hI : Inv E cap k j (h, g)) (hV : Vis E k h g1) {q} {n : Nat} {x} (A : Acts g g1 q n x) {a}
    (s : (act2 E k j g1 n x).Supp (a, g')) : Vis E k ((q, a) :: h) g' := by
  have hB : Base E cap k j h g := hI.1
  unfold act2 at s
  split at s
  · exact (supp_zero s).elim
  rename_i R ω t fx r
  dsimp only at s
  split at s
  · rename_i c
    obtain ⟨y, sy, e⟩ := supp_map s
    cases e
    exact vis_r hI hV A r c sy
  rename_i nr
  have plain : ∀ (s0 : SSt) {y}, s0.runs = g1.s.runs → s0.v = g1.s.v → s0.lin = g1.s.lin → s0.sd = g1.s.sd → s0.yk = g1.s.yk → s0.ws = g1.s.ws → s0.vq = g1.s.vq →
      (R.stepKB ω t (R.fresh ω (R.step ω t x).2) fx x).Supp y → (fx = none → n ∈ g1.s.lin → ¬ IsPass (R.step ω t x).1) →
      Vis E k ((q, (keep s0 n (Par.actor x) R ω y).1) :: h) { g1 with s := (keep s0 n (Par.actor x) R ω y).2 } :=
    fun s0 y e1 e2 e3 e4 e5 e6 e7 sy no => vis_kb hB hV A r nr { g1 with s := s0 } sy e1 e2 (fun m hm _ => e3 ▸ hm)
      (fun c => e4.trans (hV.ka (e3 ▸ c))) (fun m hm => e3 ▸ hm) (fun _ => e7) (fun m _ => ⟨congrFun e5 m, rfl, congrFun e6 m, rfl, rfl⟩)
      (fun _ hn => ⟨e3 ▸ hn, congrFun e5 n, rfl, congrFun e6 n, rfl, rfl⟩)
      fun e hn o cs f c => absurd ⟨o, cs, f, c⟩ (no e (e3 ▸ hn))
  split at s
  · rename_i o cs f c
    obtain ⟨i, y0, J, ex, -⟩ := step_pass c
    obtain ⟨-, rfl⟩ := A.rep i y0 ex
    split at s
    · rename_i kg
      split at s
      · rename_i nk
        obtain ⟨w, -, s⟩ := supp_bind s
        obtain ⟨y, sy, e⟩ := supp_map s
        cases e
        have nil : ∀ m, m ∉ g1.s.lin := fun m hm => by
          obtain ⟨n0, a, -⟩ := (hB.lin m).1 hm
          have := (List.getElem?_eq_some_iff.1 a).1
          have := hB.nk
          omega
        refine vis_kb hB hV A r nr
          { g1 with w := w, s := { g1.s with nk := g1.s.nk + 1, sd := k.sd, lin := n :: g1.s.lin, vq := _ } } sy rfl rfl
          (fun m hm e => (List.mem_cons.1 hm).resolve_left e) (fun _ => rfl) (fun m hm => List.mem_cons_of_mem _ hm)
          (fun z => let ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ z; absurd hm (nil m))
          (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun c => by cases c) fun _ _ o' cs' f' c' d sd => ?_
        rw [c] at c'; cases c'
        rw [supp_pure sd]
        exact ⟨⟨fun _ => visK_ok k _ _ _, fun c => by rw [kg] at c; cases c⟩, rfl⟩
      · obtain ⟨y, sy, e⟩ := supp_map s
        cases e
        refine plain _ rfl rfl rfl rfl rfl rfl rfl sy fun _ hn _ => ?_
        obtain ⟨n0, a, rt⟩ := (hB.lin n).1 hn
        obtain rfl := root_of_keygen hB.legal rt (par_of_run hB r) kg
        have := ((hB.fix n R ω t none r).2.1 nr).2 (mem_firsts.1 (List.mem_of_getElem? a)).1
        cases this
    · rename_i kg
      split at s
      · obtain ⟨d, sd, s⟩ := supp_bind s
        obtain ⟨lt, -, s⟩ := supp_bind s
        obtain ⟨y, sy, e⟩ := supp_map s
        cases e
        refine vis_kb hB hV A r nr
          ⟨{ g1.s with nb := g1.s.nb + 1, blk := E2E.upd g1.s.blk n g1.s.nb, yk := E2E.upd g1.s.yk n _, ws := E2E.upd g1.s.ws n _ }, g1.w,
            E2E.upd g1.d n d, E2E.upd g1.xk n _, E2E.upd g1.lt n lt⟩ sy rfl rfl (fun m hm _ => hm) hV.ka (fun _ a => a) (fun _ => rfl)
          (fun m e => ⟨upd_ne _ _ e, upd_ne _ _ e, upd_ne _ _ e, upd_ne _ _ e, upd_ne _ _ e⟩) (fun c => by cases c)
          fun _ _ o' cs' f' c' d' sd' => ?_
        rw [c] at c'; cases c'
        rw [supp_pure sd']
        refine ⟨⟨fun c => absurd c kg, fun _ => ?_⟩, rfl⟩
        unfold G2.bat
        simp only [upd_self]
        exact ⟨trivial, trivial, batch_r sd⟩
      · rename_i nl
        obtain ⟨y, sy, e⟩ := supp_map s
        cases e
        exact plain _ rfl rfl rfl rfl rfl rfl rfl sy fun _ hn => absurd hn nl
  · rename_i np
    obtain ⟨y, sy, e⟩ := supp_map s
    cases e
    exact plain _ rfl rfl rfl rfl rfl rfl rfl sy fun e _ ⟨o, cs, f, c⟩ => np o cs f c e

theorem vis_join (hI : Inv E cap k j (h, g)) {n i l kn src} (L : Legal E h cap (.join n i l kn src)) :
    Vis E k h { g with s := joinS g.s n i src } := by
  have hB : Base E cap k j h g := hI.1
  obtain ⟨-, -, -, R, e, pl, ho, nj, -⟩ := L
  obtain ⟨ω, t, fx, r⟩ := run_of_par hB e
  have np : ∀ i' cs, ¬ h.Passed n i' cs := fun i' cs p =>
    let ⟨s, a⟩ := (hB.join n R ω t fx r i).1.1 (passed_all hB r p i (mem_hon.2 ⟨pl, ho⟩)).1; nj s a
  have lin : ∀ m ∈ (joinS g.s n i src).lin, m = n ∨ m ∈ g.s.lin := fun m hm => by
    unfold joinS at hm; dsimp only at hm; split at hm
    · exact List.mem_cons.1 hm
    · exact .inr hm
  refine ⟨fun c => hI.2.ka ?_, fun m hm R1 ω1 t1 x r1 => ?_, fun m hm R1 ω1 t1 fx1 r1 c i' cs p => ?_, fun m hm i' p k' d s => ?_⟩
  · unfold joinS at c; dsimp only at c; split at c
    · rename_i a
      cases src with
      | none => cases a
      | some p =>
        obtain ⟨m, _, _, _, _, b⟩ := (hB.disks p).1 (by simpa using a)
        exact List.ne_nil_of_mem b
    · exact c
  · rcases lin m hm with rfl | hm
    · have nr : R1.kind ≠ .reshare := fun c => by cases (hB.fix m R1 ω1 t1 _ r1).1 c
      obtain ⟨i', cs, p⟩ := ((hB.fix m R1 ω1 t1 _ r1).2.1 nr).1 rfl
      exact absurd p (np i' cs)
    · exact hI.2.kb m hm R1 ω1 t1 x r1
  · rcases lin m hm with rfl | hm
    · exact absurd p (np i' cs)
    · exact hI.2.rs m hm R1 ω1 t1 fx1 r1 c i' cs p
  · rcases lin m hm with rfl | hm
    · obtain ⟨_, cs, _, p, _⟩ := stored_facts hB.legal s; exact absurd p (np i' cs)
    · obtain ⟨a, b⟩ := hI.2.key m hm i' p k' d s
      refine ⟨keyAt_mono a (fun m' hm' => ?_) rfl fun _ _ _ _ f => f, b⟩
      unfold joinS; dsimp only; split
      · exact List.mem_cons_of_mem _ hm'
      · exact hm'

theorem vis_same (hV : Vis E k h g) {q a} (nq : ∀ m i y, q ≠ .reply m i y) (e1 : g'.s.lin = g.s.lin) (e2 : g'.s.sd = g.s.sd)
    (e3 : g'.s.vq = g.s.vq) (e4 : g'.s.v.out = g.s.v.out) (e5 : ∀ m, Same g' g m)
    (run : ∀ (m : Nat) R ω t fx, g'.s.runs[m]? = some (R, ω, t, fx) → g.s.runs[m]? = some (R, ω, t, fx) ∨
      (fx = none ∧ ∀ i cs, ¬ h.Passed m i cs))
    (st : ∀ m ∈ g.s.lin, ∀ i p k' d, q = .store m i p k' d → KeyAt E k h g k' ∧ testSum k.s 0 = 1 ∧ testSum k.s 1 = 1) :
    Vis E k ((q, a) :: h) g' := by
  have ps : ∀ {m i cs}, VH.Passed ((q, a) :: h) m i cs → h.Passed m i cs := fun p =>
    (passed_cons.1 p).resolve_left fun ⟨_, _, _, e, _⟩ => nq _ _ _ e
  refine ⟨by rw [e1, e2]; exact hV.ka, fun m hm R ω t x r => ?_, fun m hm R ω t fx r c i cs p => ?_, fun m hm i p k' d s => ?_⟩
  · rcases run m R ω t _ r with r | ⟨e, -⟩
    · obtain ⟨b1, b0, a, b2, b3⟩ := hV.kb m (e1 ▸ hm) R ω t x r
      rw [e4]; exact ⟨fun i cs p => b1 i cs (ps p), b0, a, b2, SecOk.same (E := E) b3 (e5 m) e3⟩
    · cases e
  · rcases run m R ω t _ r with r | ⟨-, e⟩
    · rw [e4]; exact hV.rs m (e1 ▸ hm) R ω t fx r c i cs (ps p)
    · exact absurd (ps p) (e i cs)
  · have ⟨a, b⟩ : KeyAt E k h g k' ∧ testSum k.s 0 = 1 ∧ testSum k.s 1 = 1 := by
      rcases stored_cons.1 s with e | s
      · exact st m (e1 ▸ hm) i p k' d e
      · exact hV.key m (e1 ▸ hm) i p k' d s
    exact ⟨keyAt_mono a (fun _ z => e1 ▸ z) e3 fun _ _ _ _ f => List.mem_cons_of_mem _ f, b⟩

theorem vis_step (hI : Inv E cap k j (h, g)) {q τ y} (L : Legal E h cap q) (s : ((core2 E k j g q).run lz τ).Supp y) :
    Vis E k ((q, y.1.1) :: h) y.1.2 := by
  have same : ∀ a, (∀ m i y, q ≠ .reply m i y) → (∀ m i p k' d, q ≠ .store m i p k' d) → Vis E k ((q, a) :: h) g :=
    fun a a1 a2 => vis_same hI.2 a1 rfl rfl rfl rfl (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ _ _ _ r => .inl r) fun _ _ _ _ _ _ e => absurd e (a2 _ _ _ _ _)
  cases q with
  | hash x => obtain ⟨z, -, rfl⟩ := supp_pmap s; exact same _ nofun nofun
  | forge n k' M σ => obtain ⟨z, -, rfl⟩ := supp_pmap s; exact same _ nofun nofun
  | encResp n i I l c => obtain ⟨z, -, rfl⟩ := supp_pmap s; exact same _ nofun nofun
  | guess n p x => rw [supp_ret s]; exact same _ nofun nofun
  | form n i w => rw [supp_ret s]; exact same _ nofun nofun
  | new R =>
    obtain ⟨z, sz, e⟩ := supp_map (supp_ofD s).1
    obtain ⟨ω, -, rfl⟩ := supp_map sz
    rw [e]
    refine vis_same hI.2 nofun rfl rfl rfl rfl (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun m R1 ω1 t fx r => ?_) nofun
    by_cases c : m < g.s.runs.length
    · exact .inl (by rw [← r]; exact (List.getElem?_append_left c).symm)
    · refine .inr ⟨?_, fun i cs p => c ?_⟩
      · dsimp only at r
        rw [List.getElem?_append_right (by omega)] at r
        cases e : m - g.s.runs.length with
        | zero => rw [e] at r; cases r; rfl
        | succ u => rw [e] at r; cases r
      · have := hI.1.passRun m i cs p
        rwa [← hI.1.pars, List.length_map] at this
  | store n i p k' d =>
    rw [supp_ret s]
    refine vis_same hI.2 nofun rfl rfl rfl rfl (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ _ _ _ r => .inl r) fun m hm i' p' k'' d' e => ?_
    cases e
    obtain ⟨-, -, -, R, cs, e, -, -, ls⟩ := L
    by_cases c : R.kind = .keygen
    · exact store_key hI hm e c ls
    · unfold LegalStore at ls
      rw [if_neg c] at ls
      obtain ⟨-, -, m', d', pa⟩ := ls
      obtain ⟨_, q', j', -, st⟩ := id pa
      exact hI.2.key m' (lin_parent hI.1 hm pa) j' q' _ d' st
  | join n i l kn src =>
    exact vis_act hI (vis_join hI L) (q := .join n i l kn src) (x := .join i ⟨l, kn, loadKey g.s src⟩)
      ⟨rfl, fun _ _ e => (by cases e), fun _ _ _ _ _ e => by cases e⟩ (supp_ofD s).1
  | reply n i x =>
    exact vis_act hI hI.2 (q := .reply n i x) (x := .reply i x)
      ⟨rfl, fun _ _ e => (by cases e; exact ⟨rfl, rfl⟩), fun _ _ _ _ _ e => by cases e⟩ (supp_ofD s).1
  | fin n i =>
    exact vis_act hI hI.2 (q := .fin n i) (x := .fin i)
      ⟨rfl, fun _ _ e => (by cases e), fun _ _ _ _ _ e => by cases e⟩ (supp_ofD s).1
  | peek n i l kn =>
    exact vis_act hI hI.2 (q := .peek n i l kn) (x := .peek i ⟨l, kn, .nil⟩)
      ⟨rfl, fun _ _ e => (by cases e), fun _ _ _ _ _ e => by cases e⟩ (supp_ofD s).1

theorem keeps (E : Env) (cap : Caps) (k : FKey) (j : Nat) : Keeps (guarded E cap (core2 E k j)) (Inv E cap k j) := by
  rintro ⟨h, g⟩ q τ r hI s
  refine ⟨base_keeps E cap k j (h, g) q τ r hI.1 s, ?_⟩
  obtain ⟨L, y, sy, rfl⟩ := supp_guarded s
  exact vis_step hI L sy
theorem init (E : Env) (cap : Caps) (k : FKey) (j : Nat) : Inv E cap k j ([], {}) :=
  ⟨base_init E cap k j, fun c => absurd rfl c, nofun, nofun, nofun⟩

theorem won_pass (hI : Inv E cap k j (h, g)) (hs : Short k.s) (w : Won j h) : k.pass = true := by
  have hB : Base E cap k j h g := hI.1
  have key : ∀ {x h' n m i p k' d}, h = x :: h' → (VH.firsts h' .keygen)[j]? = some n → VH.Stored h' m i p k' d →
      VH.Root h' m n → k.pass = true := by
    rintro x h' n m i p k' d rfl a s rt
    have sf := List.suffix_cons x h'
    exact decide_eq_true ((sums_iff hs).1 (hI.2.key m ((hB.lin m).2 ⟨n, prefix_get (firsts_suffix hB.legal sf _) a, root_mono sf rt⟩) i p k' d
      (stored_mono sf s)).2)
  unfold Won at w
  split at w
  · obtain ⟨-, -, -, ⟨i, p, d, s⟩, rt, -⟩ := hB.legal.1; exact key rfl w s rt
  · obtain ⟨-, -, -, m, i, k', d, s, rt, -⟩ := hB.legal.1; exact key rfl w s rt
  · exact w.elim

end E2E.PB.Tr
