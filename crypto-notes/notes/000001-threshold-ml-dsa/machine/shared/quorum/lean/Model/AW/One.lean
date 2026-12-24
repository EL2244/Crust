import Model.AW.OnA
import Model.AW.OnJob
/-! The steps ready, key, load and corruption, and step L1. -/
namespace E2E.AW.Dl
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2 PW PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab phNo Tp.picked batchDraw draws PF2.wsOf PB.wsOf tOf Sig.sumTo fun3e form fakeB fakeK
variable {N : Nat} {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat} {u0 u : Us N} {r r' : StS} {s s' : SL}

theorem step_ready (b m d V) : StepAt O E k n u0 (.ready b m d V) := fun r s x h f f' hf h0 => by
  simp only [funL, funG, shareS, ev_ret]
  split
  case h_2 => rw [under_fail]; exact h0 _
  next B F e1 e2 =>
  split
  case isFalse => rw [under_fail]; exact h0 _
  next c =>
  rw [under_ret]
  have no : s.rd b = none := (h.sh.rd b).elim (·.2) fun ⟨_, _, _, _, _, q⟩ => by cases c.1.symm.trans q.l
  have up : ∀ {g : Nat → Option (Nat × Vec × Views)}, g b = none → ∀ a y, g a = some y → E2E.upd g b (some (m, d, V)) a = some y := fun e a y q =>
    (if_neg fun w => by rw [w, e] at q; cases q).trans q
  have fm : ∀ y G, s.fam y = some G → SL.fam { s with rd := E2E.upd s.rd b (some (m, d, V)) } y = some G := fun y G q => by
    obtain ⟨_ | _, a⟩ := y
    · exact q
    · obtain ⟨B, m, d, V, a, e, rfl⟩ := h.sh.fam1 q
      simp only [SL.fam, up no _ _ e.s, e.sbat h.sh]; rfl
  refine hf _ _ _ _ ⟨⟨h.sh.pass, h.sh.C, h.sh.len, h.sh.shs, fun a => ?_, h.sh.bats, h.sh.bat, h.sh.sd, h.sh.t, h.sh.d2,
    tru_grow h.sh.tru h.sh.tru.own (fun y G q => ?_) fun y q => ?_⟩,
    h.ps.grow ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨h.ps.kr, h.ps.msgs, h.ps.bats⟩ (fun _ _ => id) (up c.1) fun _ => id,
    fun o q => (h.log o q).mono fun y G q => ⟨⟨G.a, fm y G q⟩, fun _ => id,
      fun φ w => opened_mono (fun v q => by cases v <;> exact q) (by rfl) (by exact (fun _ _ => id)) (by exact (fun a y q => ⟨y, up no a y q, rfl⟩)) y φ w⟩⟩
  · by_cases w : a = b
    · subst w; exact .inr ⟨B, m, d, V, V.a, if_pos rfl, if_pos rfl, e1, c.2.1, c.2.2.1 ▸ List.suffix_refl _, F, e2, c.2.2.2⟩
    · exact (h.sh.rd a).imp (fun q => ⟨(if_neg w).trans q.1, (if_neg w).trans q.2⟩)
        fun ⟨B, m, d, V, a, q⟩ => ⟨B, m, d, V, a, (if_neg w).trans q.l, (if_neg w).trans q.s, q.bat, q.ok, q.sh⟩
  · obtain ⟨_ | _, a⟩ := y
    · exact .inl ⟨q, rfl, rfl, rfl⟩
    · by_cases w : a = b
      · subst w
        simp only [SL.fam, h.sh.bats, List.getElem?_map, e1, E2E.upd, if_true, Option.map_some, Option.bind_some, Option.some.injEq] at q
        subst q
        refine .inr ⟨by simp only [SL.fam, no, Option.map_none, Option.bind_fun_none], fun j => ?_⟩
        simp only [tru0, SL.hid, hidOf, e1, E2E.upd, if_true, h.sh.C, c.2.2.1]; rfl
      · simp only [SL.fam, E2E.upd, if_neg w] at q
        exact .inl ⟨q, by simp only [SL.hid, hidOf, E2E.upd, if_neg w], rfl, funext fun j => by simp only [tru0, E2E.upd, if_neg w]⟩
  · cases e : s.fam y with
    | none => rfl
    | some F => rw [fm y F e] at q; cases q
theorem Rel.see {x : RS N} (h : Rel O E k u0 r s x) {o} (e : Stable E k r s o) : Rel O E k u0 r s (x.1, x.2.1, o :: x.2.2) :=
  ⟨h.sh, h.ps, fun y m => (List.mem_cons.1 m).elim (· ▸ e) (h.log y)⟩
theorem step_key (i w) : StepAt O E k n u0 (.lin none i w) := fun r s x h f f' hf h0 => by
  simp only [funL, funG, shareS, ev_one]
  split
  case isFalse => rw [under_fail]; exact h0 _
  next c =>
  obtain ⟨-, -, -, a1, -, a, g⟩ := h.sh.shs 0 _ (List.getElem?_eq_getElem (List.length_pos_iff.2 c.2))
  have g : s.fam (false, 0) = _ := g
  have t := h.sh.tru.tru _ _ g i
  dsimp only at t; rw [a1] at t
  have v : w.flat ∧ form E (hidK k (r.h.kr.w.getD fun _ => 0)) .zero w = val s [] w := by
    have o := c.1
    cases w with
    | seed => exact ⟨rfl, hid_seed' ..⟩
    | tz ρ d => rw [o.1, hid_tz', val, (h.sh.t o.2).2]; exact ⟨rfl, rfl⟩
    | tee V => rw [hid_tee', val, (h.sh.d2 V o).2.2, h.sh.pass.1, h.sh.pass.2, show (1 : FP) - 1 = 0 by grind]; exact ⟨rfl, rfl⟩
    | _ => exact o.elim
  have e := form_plus E (s.vis x.2.1 (false, 0) i) .zero (hidK k (r.h.kr.w.getD fun _ => 0)) .zero (s.C 0) i w v.1
  rw [v.2, show Sec.zero.add (Sec.zero.at (s.C 0) i) = .zero from
    sec_ext (fun n => by simp only [Sec.add, Sec.at, Sec.zero]; grind) fun n => by simp only [Sec.add, Sec.at, Sec.zero]; grind,
    show (s.vis x.2.1 (false, 0) i).add _ = r.tru k u0 0 i by simp only [SL.vis, g, Option.map_some, Option.getD_some, a1]; exact t] at e
  rw [under_ret, e]
  exact hf _ _ _ _ (h.see (see_stable g (by dsimp only; rw [a1] at g ⊢; exact g) fun φ m => ⟨rfl, w, List.mem_singleton.1 m, c.1⟩))
theorem step_load (b i w) : StepAt O E k n u0 (.lin (some b) i w) := fun r s x h f f' hf h0 => by
  simp only [funL, funG]
  split
  case h_2 => rw [under_fail]; exact ev_nonneg _ _ h0
  next B m d V e1 e2 =>
  split
  case isFalse => rw [under_fail]; exact ev_nonneg _ _ h0
  next c =>
  obtain ⟨B', a, q⟩ := h.sh.rdy e2
  cases q.bat.symm.trans e1
  cases w with
  | load ρ K =>
    obtain ⟨rfl, rfl⟩ := c
    have v := hid_load' E k B V.live V.ins
    rw [show What.load k.rho B.K = .load k.rho 32 by rw [(h.sh.bat B (List.mem_of_getElem? e1)).2.1]] at v
    simp only [shareS, q.sbat h.sh, q.s, ev_one, under_ret, q.out h.sh, q.key h.sh, val]
    rw [form_plus _ _ _ _ _ _ _ _ rfl, v]
    exact hf _ _ _ _ (h.see (q.see h.sh fun φ m => .inl (List.mem_singleton.1 m)))
  | _ => exact c.elim
theorem low_zero : low .zero = .zero := sec_ext (fun n => ite_self _) fun _ => rfl
theorem step_corruption (m i) : StepAt O E k n u0 (.corruption m i) := fun r s x h f f' hf h0 => by
  simp only [funL, funG]
  split
  case h_2 => rw [under_fail]; exact ev_nonneg _ _ h0
  next F e =>
  split
  · rw [under_fail]; exact ev_nonneg _ _ h0
  next c =>
  have c := Classical.not_not.1 c
  obtain ⟨-, -, -, a1, -, a, g⟩ := h.sh.shs m F e
  have g : s.fam (false, m) = _ := g
  have lt : (s.C m).length < F.f := h.sh.C ▸ c.2.2.1
  have lk : ∀ (K : _ → SP N (AS × SL)), ev O E k n (.ask (.inl (.inr ())) K) x f' = ev O E k n (K (.inl (.inr (hidOf k r)))) x f' := fun K => by
    simp only [ev, run, E_bind, stP, wrap, rest, E_map, E_pure, h.ps.kr, h.ps.bats, hidOf]
  simp only [shareS, lk]
  rw [ev_askO _ _ _ (corruption_valid h.fine g lt i h.log), ev_ret, under_ret]
  have t := h.sh.tru.corruption h.fine g lt i
  generalize shiftU _ _ i x.2.1 = u at t ⊢
  have ff := fam_corruption (E := E) h.sh.tru.own m i
  have sf : ∀ a, r.C a <:+ E2E.upd r.C m (i :: r.C m) a := fun a => by
    unfold E2E.upd; split
    · next w => rw [w]; exact List.suffix_cons _ _
    · exact List.suffix_refl _
  have fm : ∀ y G, s.fam y = some G → ∃ a, (s.corruption E m i).fam y = some { G with a := a } := fun y G q => by
    rw [ff, q, Option.map_some]; split
    · exact ⟨_, rfl⟩
    · exact ⟨G.a, rfl⟩
  have rd : ∀ b m' d V, s.rd b = some (m', d, V) → ∃ a, (s.corruption E m i).rd b = some (m', d, { V with a := a }) := fun b m' d V q => by
    simp only [SL.corruption, q, Option.map_some]; split
    · exact ⟨_, rfl⟩
    · exact ⟨V.a, rfl⟩
  have eC : (s.corruption E m i).C = E2E.upd r.C m (i :: r.C m) := by rw [← h.sh.C]; rfl
  have mi : i ∈ (s.corruption E m i).C m := by simp [eC, E2E.upd]
  have H : Sh E k u0 { r with C := E2E.upd r.C m (i :: r.C m) } (s.corruption E m i) u := ⟨h.sh.pass, eC,
    ⟨by simp only [SL.corruption, List.length_map, List.length_zipIdx]; exact h.sh.len.1, h.sh.len.2⟩,
    fun b G q => let ⟨b1, b2, b3, b4, b5, _, b6⟩ := h.sh.shs b G q; ⟨b1, b2, b3.trans (sf b), b4, b5, let ⟨a, w⟩ := fm (false, b) _ b6; ⟨a, w⟩⟩,
    fun b => (h.sh.rd b).imp (fun q => ⟨q.1, by simp only [SL.corruption, q.2, Option.map_none]⟩) fun ⟨B, m', d, V, _, q⟩ =>
      let ⟨a, w⟩ := rd b _ _ _ q.s; ⟨B, m', d, V, a, q.l, w, q.bat, q.ok, q.sh.1.trans (sf m'), q.sh.2⟩,
    h.sh.bats, h.sh.bat, h.sh.sd, h.sh.t, h.sh.d2, ⟨t.own, fun y G q j => (t.tru y G q j).trans (by obtain ⟨_ | _, b⟩ := y <;> rfl), t.new⟩⟩
  have e1 : r.tru k u0 m i = ((s.corruption E m i).show m i u).2 (false, m) := by
    obtain ⟨a', q⟩ := fm _ _ g
    have := t.shown q (i := i) (by dsimp only; rw [a1]; exact mi)
    dsimp only at this; rw [a1] at this; exact this.symm
  have e3 : (r.h.bats.zipIdx.map fun B => if (r.rd B.2).map (·.1) = some m then slice i B.1.lt else fun _ => 0) = s.bats.map fun _ _ => 0 := by
    rw [List.map_congr_left (g := fun _ _ => 0) fun B q => by
      rw [(h.sh.bat B.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 q))).2.2.2]
      split
      · exact funext fun _ => ite_self _
      · rfl]
    simp only [List.map_const', h.sh.bats, List.length_map, List.length_zipIdx]
  rw [e1, e3]
  refine Rat.le_trans (le_of_eq' (congrArg (fun l => f (.opened _ l _, _)) (funext fun b => ?_))) (hf _ _ _ _ ⟨H,
    h.ps.grow ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨h.ps.kr, h.ps.msgs, h.ps.bats⟩ (fun _ _ => id) (fun _ _ => id) fun _ => id,
    fun o q => (List.mem_cons.1 q).elim (· ▸ show_stable mi) fun q => (h.log o q).mono fun y G w => ⟨fm y G w, by rw [eC, h.sh.C]; exact (sf _).subset,
      fun φ w => opened_mono (fun v q => by cases v <;> exact q) (by rfl) (by exact (fun _ _ => id)) (by exact (fun b y q => let ⟨_, w⟩ := rd b _ _ _ q; ⟨_, w, rfl⟩)) y φ w⟩⟩)
  rcases H.rd b with q | ⟨B, m', d, V, a', q⟩
  · have : (s.corruption E m i).fam (true, b) = none := by simp only [SL.fam, q.2, Option.map_none, Option.bind_fun_none]
    simp only [SL.show, SL.vis, this, Option.map_none, Option.getD_none, ite_self, low_zero, show r.rd b = none from q.1]
    cases r.h.bats[b]? <;> rfl
  · simp only [show r.rd b = _ from q.l, show r.h.bats[b]? = _ from q.bat]
    split
    · next w =>
      subst w
      refine congrArg low ((q.out H i).trans ?_)
      simp only [SL.show]
      rw [if_pos (by simp [SL.on, q.fam H, famB])]
      exact sec_ext (fun n => by simp only [Sec.add, Sec.at, ell_pt ptP mi]; grind) fun n => by simp only [Sec.add, Sec.at, ell_pt ptQ mi]; grind
    · next w =>
      simp only [SL.show]
      rw [if_neg (by simp [SL.on, q.fam H, famB, w]), low_zero]
theorem rel_init (p : testSum k.s 0 = 1 ∧ testSum k.s 1 = 1) : Rel O E k u0 {} {} (({}, {}, []), u0, []) :=
  ⟨⟨p, rfl, ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩, nofun, fun _ => .inl ⟨rfl, rfl⟩, rfl, nofun, nofun, nofun, nofun,
    ⟨nofun, fun x F e => (by obtain ⟨_ | _, b⟩ := x <;> cases e), fun _ _ => rfl⟩⟩,
    ⟨rfl, rfl, rfl, rfl, ⟨nofun, nofun, nofun, nofun⟩, [], rfl, rfl, rfl, nofun⟩, nofun⟩
theorem steps : ∀ q, StepAt O E k n u0 q
  | .hash x => step_hash x
  | .kg q => step_kg q
  | .share f C a => step_share f C a
  | .sample f H xk => step_sample f H xk
  | .ready b m d V => step_ready b m d V
  | .lin none i w => step_key i w
  | .lin (some b) i w => step_load b i w
  | .job b i w => step_job O E k n u0 b i w
  | .corruption m i => step_corruption m i
theorem whole {α : Type} (A : AdvS JL α) (f : α × StS → Rat) (f' : (α × SL) × RS N → Rat)
    (hf : ∀ a r s x, Rel O E k u0 r s x → f (a, r) ≤ f' ((a, s), x)) (h0 : ∀ y, 0 ≤ f' y) : ∀ r s x, Rel O E k u0 r s x →
    (under O (A.via (funL E k n u0) r)).E f ≤ ev O E k n (A.via (shareS E) s) x f' := by
  induction A with
  | ret a => intro r s x h; simp only [via, under_ret, ev_ret]; exact hf _ _ _ _ h
  | coin d c ih => intro r s x h; simp only [via, under_coin, ev, run, E_bind]; exact E_mono _ fun b => ih b r s x h
  | ask q c ih =>
    intro r s x h
    simp only [via, under_bind, ev, E_run_bind]
    exact steps q r s x h _ _ (fun a r' s' x' h' => ih a r' s' x' h') fun _ => E_nonneg _ h0
end E2E.AW.Dl

namespace E2E.AW
open Skel Skel.U Skel.Dist Skel.Prog Classical
theorem stL1 : StL1 := fun N α E k n fin O A u hs hp => by
  have a := E_run_via (rest E k n O) (peep (unifT (Us N)) true) (A.via (shareS E) {}) ({}, {}, []) (u, [])
    fun r => (under O (fin r.2.1.2.1 r.1.1 r.2.1.2.2)).E ind
  simp only [gameL, valP, under_bind, E_run_bind, run, E_bind, E_pure]
  refine Rat.le_trans (Dl.whole A _ _ (fun o r s x h => ?_) (fun _ => E_nonneg _ ind_nonneg) _ _ _
    (Dl.rel_init ((PB.sums_iff hs).2 (of_decide_eq_true hp)))) (le_of_eq' a.symm)
  simp only [h.ps.kr, h.ps.msgs]; exact Rat.le_refl

end E2E.AW
