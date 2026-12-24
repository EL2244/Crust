import Gyre.Records.Proof.GiversMark
/-! # The mark is set only if honest givers disagree -/
noncomputable section
namespace Gyre.Records.Givers
open Common Classical Finset Function
open Gyre.Circuit (nth)
open Gyre.Engine (Setup Party Suite Poly Members)
open Gyre.Reshare (slice pick)
open Gyre.Keyed (Key Nil Long)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {α : Type}
  {g : (x : In p π) → x.Out} {z : Seeds p.N π} {s s' : State p π} {b b' : Book p.N π} {gf : ℕ → Party p → Vec 5 Fq}

/-- A move other than `receive` stores a share under a first name alone. -/
theorem drive_born (mv : Move p π) (hm : ¬ mv matches .receive ..) (s : State p π) :
    Leaves (fun y => ∀ x ∈ y.2.disk, x ∈ s.disk ∨ x.2.1 matches .born ..) (drive enc Γ H E mv s) := by
  have same : ∀ x ∈ s.disk, x ∈ s.disk ∨ x.2.1 matches .born .. := fun _ h => .inl h
  have steps (h : mv.Steps) : Leaves (fun y => ∀ x ∈ y.2.disk, x ∈ s.disk ∨ x.2.1 matches .born ..) (drive enc Γ H E mv s) := by
    rw [drive_steps enc Γ H E h]
    cases s.procs[mv.proc]? with
    | none => exact same
    | some x =>
      rw [Option.elim_some]
      cases x.members with
      | none => exact same
      | some M =>
        refine lv_mono (step_disk enc Γ H E mv.proc x (x.job, M.1) M.2 mv s) fun y ⟨_, c⟩ => ?_
        rcases c with c | ⟨_, _, _, _, _, _, -, c⟩ <;> rw [c]
        · exact same
        · exact fun w hw => (List.mem_append.1 hw).imp_right fun e => by rw [List.mem_singleton.1 e]
  cases mv with
  | enrol => exact lv_map _ fun _ => same
  | draw =>
    rw [drive_draw]; split
    · exact lv_seq _ fun _ => lv_seq _ fun _ => same
    · exact same
  | start i job links =>
    rw [drive_start]
    cases hb : s.seeds.slot _ with
    | none => exact same
    | some b => exact lv_seq _ fun _ => lv_ite (fun h => lv_seq _ fun _ => lv_seq _ fun _ => same) fun _ => same
  | receive => simp at hm
  | status n => obtain ⟨o, e⟩ := drive_status enc Γ H E n s; rw [e]; exact same
  | deal n =>
    rw [drive_deal]
    cases s.procs[n]? with
    | none => exact same
    | some x => exact lv_map _ fun _ => same
  | _ => exact steps trivial
theorem receive_or (mv : Move p π) : ¬ (mv matches .receive ..) ∨ ∃ j sid V links gifts, mv = .receive j sid V links gifts := by cases mv <;> simp
theorem deal_or (mv : Move p π) : ¬ (mv matches .deal ..) ∨ ∃ n M e a c, mv = .deal n M e a c := by cases mv <;> simp
theorem lined_runs (G : Good (whole g z) enc s b) (L : Lined s) {mv o} (run : (whole g z).Runs (drive enc Γ H E mv s) b o b') : Lined o.2 := by
  rcases receive_or mv with hm | ⟨j, sid, V, links, gifts, rfl⟩
  · intro x hx old R r M V e
    rcases run.leaves (drive_born mv hm s) x hx with h | h
    · exact L x h _ _ _ _ _ e
    · simp [e] at h
  rw [drive_receive] at run
  obtain ⟨got, run', rfl⟩ := run.map
  clear run; have run := run'
  rcases settle_cases s j sid V got with e | ⟨got, old, R, r, v, rfl, hs, hp, e⟩ <;> rw [e]
  · exact L
  intro x hx o _ _ _ _ e
  rcases List.mem_append.1 hx with h | h
  · exact L x h _ _ _ _ _ e
  rw [List.mem_singleton.1 h] at e
  cases e
  obtain ⟨i, -, -, st, -⟩ := arrive_giver G run hs hp
  obtain ⟨_, _, _, -, e, -, -, -, -, fit, -⟩ := arrive_runs G run
  cases hs.symm.trans e
  exact L.fit st fit
theorem wrapped_runs (inj : Injective enc) (G : Good (whole g z) enc s b) (W : Wrapped g z enc gf b) {mv : Move p π} (hd : ¬ mv matches .deal ..)
    (hg : noted Γ H E s gf mv = gf) {o} (run : (whole g z).Runs (drive enc Γ H E mv s) b o b') : Wrapped g z enc gf b' := by
  rcases drive_giftless (Γ := Γ) (H := H) (E := E) inj mv hd s with h | ⟨n, x, M, V, w, k, old, R, r, rfl, hx, hM, hV, hh, hp, hj⟩
  · exact fun i sid V a m => W i sid V a (h.old run m)
  rw [drive_steps (mv := .release n) enc Γ H E trivial, show s.procs[(Move.release n).proc]? = some x from hx, Option.elim_some, hM, Option.elim_some,
    step_hand hV hh hp hj] at run
  obtain ⟨l, v, r1, run⟩ := run.bind
  have S : Wrapped g z enc gf v := fun i sid V a m => W i sid V a ((Quiet.reach ..).old r1 m)
  rcases l with _ | links
  · exact run.pure.2 ▸ S
  obtain ⟨o, r0, -⟩ := run.map
  rw [hand_eq] at r0
  obtain ⟨a, u, r2, r3⟩ := r0.bind
  obtain ⟨σ, r4, -⟩ := r3.map
  refine fun i sid U c m => (r4.sign i _ m).elim (fun m => S i sid U c
    ((Quiet.each fun _ => Quiet.elim (.pure _) fun _ => (Quiet.ask _).map _).old r2 m)) fun ⟨e1, e2⟩ j hj' y hy K hK => ?_
  cases inj e2; subst e1
  obtain ⟨_, _, -, e, -⟩ := r2.each j
  cases hc : links j with
  | none => rw [hc] at e; rw [e.pure.1] at hy; cases hy
  | some c =>
  rw [hc] at e
  obtain ⟨t, r5, e⟩ := e.map
  rw [e] at hy; cases hy
  have lk : secret z (Job.taker x.job j) c.1 = some c.2 := by rw [hj]; exact (reach_runs G hx hj r1 j).2 c hc hj'
  obtain rfl : c.2 = K := Option.some.inj (lk.symm.trans hK)
  have gn : gf n j = fun k : Fin (5 * 256) => (slice w j).getD k 0 := by rw [← hg, noted_tell hx hp hj, update_self]; simp only [if_neg hj']
  simp only [((G.procs n x hx).dealt M hM).1, Option.getD_some, gn, runs_ask r5]
/-- What holds of the parties and the service, with the shares noted in `gf`. -/
structure Sound (g : (x : In p π) → x.Out) (z : Seeds p.N π) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
    (s : State p π) (b : Book p.N π) (gf : ℕ → Party p → Vec 5 Fq) : Prop where
  good : Good (whole g z) enc s b
  lined : Lined s
  noted : Noted Γ H E s gf
  wrapped : Wrapped g z enc gf b
theorem sound_deal (inj : Injective enc) (S : Sound g z enc Γ H E s b gf) {n M e a c o}
    (run : (whole g z).Runs (drive enc Γ H E (.deal n M e a c) s) b o b') : Sound g z enc Γ H E o.2 b' gf ∧ s.Later o.2 := by
  have L := lined_runs S.good S.lined run
  rw [drive_deal] at run
  cases hx : s.procs[n]? with
  | none => rw [hx] at run; obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨S, .refl _⟩
  | some x =>
  rw [hx, Option.elim_some] at run
  obtain ⟨y, run', rfl⟩ := run.map
  clear run; have run := run'
  have e₀ : deal enc s.seeds n x M e a c = sample (unif ((Party p → Key) × (Party p → Key))) >>= fun k =>
      checkList enc s.seeds n x M e a c k.2 >>= fun o => o.elim (pure ({}, x)) fun links => dealRest enc x M e links k.2 k.1 :=
    congrArg (sample _ >>= ·) (funext fun k => congrArg (checkList enc s.seeds n x M e a c k.2 >>= ·) (funext fun o => by cases o <;> rfl))
  rw [e₀] at run
  obtain ⟨k, u, r0, run₁⟩ := run.bind
  obtain rfl : u = b := (mem_lawWith_sample.1 r0).2
  clear run run'
  obtain ⟨l, v, r1, run⟩ := run₁.bind
  have G := S.good.quiet (.checkList ..) r1
  have W : Wrapped g z enc gf v := fun i sid V a m => S.wrapped i sid V a ((Quiet.checkList ..).old r1 m)
  rcases l with _ | links
  · obtain ⟨rfl, rfl⟩ := run.pure
    have : s.procs.set n x = s.procs := by obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx; simp
    simp only [this]
    exact ⟨⟨G, S.lined, S.noted, W⟩, .refl _⟩
  obtain ⟨a1, a2, a3⟩ := admit_runs S.good hx r1
  obtain ⟨b1, b2, -⟩ := rest_runs inj G hx a1 a2 a3 run
  have keep : Leaves (fun y => y.2.said = x.said) (dealRest enc x M e links k.2 k.1) :=
    lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => rfl
  have said : y.2.said = x.said := run.leaves keep
  have less : Giftless enc (dealRest enc x M e links k.2 k.1) :=
    .bind (Quiet.each fun l => .ask (.kappa (k.1 l) _ _ l)).giftless fun _ =>
    .bind (Quiet.each fun l => (Quiet.ask (.stream (k.1 l) _ _ l)).map _).giftless fun _ =>
      .bind (Quiet.each fun _ => .elim (.pure _) fun _ => (Quiet.masked ..).map _).giftless fun _ => .bind (Quiet.ask _).giftless fun _ =>
        .bind (.sign inj _ nofun) fun _ => .pure _
  refine ⟨⟨b1, L, S.noted.same List.prefix_rfl (fun n x h => (S.good.procs n x h).holds) fun m w hw => ?_,
    fun i sid V a m => W i sid V a (less.old run m)⟩, b2⟩
  by_cases h : n = m
  · subst h; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hw; cases hw
    exact .inr (said.trans ((S.good.procs n x hx).idle a1).2.2.1)
  · rw [List.getElem?_set_ne h] at hw; exact .inl hw
/-- Each call keeps the invariant, and noted shares that disagree go on doing so. -/
theorem sound_answer (inj : Injective enc) (S : Sound g z enc Γ H E s b gf) {x o} (run : (whole g z).Runs (answer enc Γ H E x s) b o b') :
    ∃ gf', Sound g z enc Γ H E o.2 b' gf' ∧ (Parted s gf → Parted o.2 gf') := by
  rcases x with x | mv
  · obtain ⟨v, run', rfl⟩ := run.map
    clear run; have run := run'
    exact ⟨gf, ⟨S.good.quiet (.ask _) run, S.lined, S.noted, fun i sid V a m => S.wrapped i sid V a ((Quiet.ask _).old run m)⟩, id⟩
  rcases deal_or mv with hd | ⟨n, M, e, a, c, rfl⟩
  swap
  · obtain ⟨S', l⟩ := sound_deal inj S run
    exact ⟨gf, S', .later l fun _ _ _ _ _ _ _ _ => rfl⟩
  have hk : mv.kind ≠ 3 := fun h => by obtain ⟨_, _, _, _, _, rfl⟩ := Move.of_three h; exact hd rfl
  obtain ⟨G, l⟩ := drive_good inj S.good hk run
  refine ⟨noted Γ H E s gf mv, ⟨G, lined_runs S.good S.lined run, run.leaves (drive_noted (S.noted.note mv) hd (noted_noted ..)
    fun n x h => (S.good.procs n x h).holds) l.disk, wrapped_runs inj S.good (S.wrapped.note S.good S.noted mv) hd (noted_noted ..) run⟩,
    .later l fun _ _ _ _ _ _ _ => noted_gave S.noted mv⟩
/-- Without the mark, the marked parties are the parties. -/
theorem marked_abs (x) (u : (State p π × Prop) × Book p.N π) :
    (under (whole g z).g (marked enc Γ H E) x u).map (fun r => (r.1, r.2.1.1, r.2.2)) = under (whole g z).g (answer enc Γ H E) x (u.1.1, u.2) := by
  refine ext_mean fun φ => ?_
  simp only [under, marked, mean_map, mean_lawWith_seq, mean_lawWith_map]
  refine (mean_congr _ fun r hr => ?_).trans (mean_const _ _)
  rw [misread_book (b' := r.2) hr]
/-- On a whole table and link keys that differ, the mark adds nothing to the event on the last state. -/
theorem marked_le (inj : Injective enc) (ap : z.Apart) (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (W : α → State p π → Prop) :
    mean (fixed g (within z .empty (A.serve (marked enc Γ H E) (⟨[], [], [], []⟩, False))))
        (fun r => ind (W r.1.1 r.1.2.1 ∨ r.1.2.1.Disagree Γ H E ∨ r.1.2.2)) ≤
      mean (fixed g (within z .empty (A.serve (answer enc Γ H E) ⟨[], [], [], []⟩))) fun r => ind (W r.1.1 r.1.2 ∨ r.1.2.Disagree Γ H E) := by
  rw [fixed_within, fixed_within, mean_lawWith_serve, mean_lawWith_serve,
    ← lawWith_abs (fun u : (State p π × Prop) × Book p.N π => (u.1.1, u.2)) marked_abs A ((⟨[], [], [], []⟩, False), .empty), mean_map]
  refine mean_mono _ fun r hr => ind_mono fun h => h.imp_right fun h => h.elim id fun m => ?_
  obtain ⟨gf, S, P⟩ := lawWith_inv (Inv := fun u : (State p π × Prop) × Book p.N π => ∃ gf, Sound g z enc Γ H E u.1.1 u.2 gf ∧ (u.1.2 → Parted u.1.1 gf))
    (fun x u ⟨gf, S, P⟩ r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨a, v, r1, r2⟩ := Reader.Runs.bind (ρ := whole g z) (b := y.1) (t' := y.2) hy
      obtain rfl := misread_book r1
      obtain ⟨o, r2, e⟩ := r2.map
      obtain ⟨gf', S', P'⟩ := sound_answer inj S r2
      rw [e]
      exact ⟨gf', S', fun m => P' (m.elim P (misread_parted S.good S.lined S.wrapped r1))⟩) A
    ⟨0, ⟨good_start ap rfl, fun _ h => (by cases h), fun _ _ h => by simp at h, fun _ _ _ _ h => by cases h⟩, False.elim⟩ r hr
  exact (P m).disagree S.noted
end Gyre.Records.Givers
