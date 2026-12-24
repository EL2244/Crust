import Gyre.Records.Proof.InvLink
/-! # Every move keeps the invariant -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {τ : Type} {z : Seeds p.N π} {ρ : Reader z τ} {enc : Text p π → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

def Move.kind : Move p π → ℕ | .test .. => 1 | .attest .. => 2 | .deal .. => 3 | _ => 0
/-- A step other than the test leaves keys, objections and the dealers of the transcript alone. -/
def Mild (n : ℕ) (x : Proc p π) (s t : State p π) : Prop := t.procs = s.procs ∨ ∃ y, t.procs = s.procs.set n y ∧ x.Keeps y ∧
  y.keys = x.keys ∧ y.objected = x.objected ∧ y.script.map (·.D) = x.script.map (·.D)
theorem step_mild (n : ℕ) (x : Proc p π) (sid e mv) (s : State p π) (hm : mv.kind ≠ 1) :
    Leaves (fun y => Mild n x s y.2) (step enc Γ H E n x sid e mv s) := by
  have same {o : Sent p π} : Leaves (fun y : Sent p π × State p π => Mild n x s y.2) (pure (o, s) : Code p π _) := .inl rfl
  have k0 : ∀ {pt sc h} {t : State p π}, sc.map (·.D) = x.script.map (·.D) → t.procs = s.procs.set n
      ⟨x.party, x.job, x.slot, x.spare, x.members, x.out, x.coins, x.own, x.mine, x.objected, x.keys, pt, sc, h, x.said⟩ → Mild n x s t :=
    fun a b => .inr ⟨_, b, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩, rfl, rfl, a⟩
  have k1 : ∀ {pt sc h c} {t : State p π}, sc.map (·.D) = x.script.map (·.D) → t.procs = s.procs.set n
      ⟨x.party, x.job, x.slot, x.spare, x.members, x.out, x.coins, x.own, x.mine, x.objected, x.keys, pt, sc, h, c :: x.said⟩ → Mild n x s t :=
    fun a b => .inr ⟨_, b, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .tail _ h, rfl, rfl, rfl⟩, rfl, rfl, a⟩
  unfold step
  rcases place Γ H E s x with ⟨c, locked⟩
  dsimp only
  split
  · cases x.own.bind _ with
    | none => exact same
    | some w => exact lv_seq _ fun _ => lv_ite (fun _ => same) fun _ => lv_seq _ fun _ => .inl rfl
  · exact lv_ite (fun _ => lv_map _ fun _ => .inl rfl) fun _ => same
  · exact lv_ite (fun _ => same) fun _ => lv_map _ fun _ => k1 rfl rfl
  · exact lv_map _ fun _ => by split <;> exact .inl rfl
  · simp [Move.kind] at hm
  · split
    · next V _ hV =>
      have d (e) : (some (V.push e)).map (·.D) = x.script.map (·.D) := by rw [hV]; rfl
      split
      · exact lv_ite (fun _ => lv_map _ fun _ => .inl rfl) fun _ => same
      · refine lv_pure ?_; dsimp only; split; exacts [k0 (d _) rfl, .inl rfl]
      · exact lv_map _ fun _ => k0 (d _) rfl
      · exact lv_map _ fun _ => k1 rfl rfl
      · refine lv_map _ fun _ => ?_; dsimp only; split; exacts [k0 (d _) rfl, .inl rfl]
      · exact k0 (d _) rfl
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split <;> exact k1 rfl rfl
      · split
        · refine lv_seq _ fun o => ?_
          split
          · exact lv_seq _ fun _ => k1 (d _) rfl
          · exact same
        · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split <;> exact k1 (d _) rfl
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split
        · split <;> exact k0 (d _) rfl
        · exact .inl rfl
      · exact same
    · exact same
theorem step_quiet (n : ℕ) (x : Proc p π) (sid e mv) (s : State p π) (hm : mv.kind ≠ 1) (hm' : mv.kind ≠ 2)
    (hg : ¬ Handing Γ H E s x mv) : Quiet (step enc Γ H E n x sid e mv s) := by
  unfold step
  unfold Handing at hg
  generalize place Γ H E s x = c at hg ⊢
  obtain ⟨c, locked⟩ := c
  dsimp only
  split
  · refine .elim (.pure _) fun w => (Quiet.signedBy ..).bind fun _ => ?_
    split; exacts [.pure _, (Quiet.masked ..).bind fun _ => .pure _]
  · simp [Move.kind] at hm'
  · split; exacts [.pure _, (Quiet.tagsOn ..).map _]
  · exact (Quiet.valid ..).map _
  · simp [Move.kind] at hm
  · split
    · split
      · split
        · refine .map _ (.mapM (fun i => ?_) _)
          split
          · split; exacts [.part .., .pure _]
          · exact .pure _
        · exact .pure _
      · exact .pure _
      · exact (Quiet.ask _).map _
      · exact (Quiet.tagsOn ..).map _
      · exact (Quiet.valid ..).map _
      · exact .pure _
      · exact (Quiet.tagsOn ..).bind fun _ => .pure _
      · split
        · exact (hg ⟨_, _, _, _, _, _, _, rfl, ‹_›, ‹_›, rfl, ‹_›⟩).elim
        · exact (Quiet.pure _).bind fun _ => .pure _
      · exact (Quiet.valid ..).bind fun _ => .pure _
      · exact .pure _
    · exact .pure _
theorem Proc.Keeps.later {s s' : State p π} {n : ℕ} {x y} (k : Proc.Keeps x y) (hx : s.procs[n]? = some x) (e : s'.procs = s.procs.set n y)
    (a : s.seeds <+: s'.seeds := by exact List.prefix_rfl) (b : s.disk <+: s'.disk := by exact List.prefix_rfl) :
    s.Later s' := later_set hx e ⟨k.party, k.job, k.spare, k.said, fun _ => ⟨k.members, k.out, k.own⟩⟩ a b
theorem Fine.keeps {s s' : State p π} {t t' : τ} {n x y M} (f : Fine ρ s t n x) (h : s.Later s') (l : ρ.Le t t') (k : x.Keeps y)
    (hM : x.members = some M) (o : ∀ i ∈ y.objected, i ∈ p.C)
    (ks : y.keys = x.keys ∨ ∀ i ∉ p.C, ∀ k ∈ y.keys i, ∃ w ∈ s.dealer (x.job, M.1) i, k = w.2.out x.party)
    (sc : ∀ V ∈ y.script, ∀ i ∈ V.D, ((y.keys i).isSome ∨ i = x.party) ∧ (M.1 i).isSome) : Fine ρ s' t' n y := by
  have f' := f.later h l
  refine ⟨k.party ▸ f.honest, f.small, fun e => by simp [k.members, hM] at e, ?_, o, fun M' hM' i hi a ha => ?_,
    fun V hV i hi => k.party ▸ (sc V hV i hi).1, by rw [k.slot, k.party, k.job]; exact f'.slot, by rw [k.party, k.job]; exact f'.member,
    k.job ▸ f'.covers, k.job ▸ f'.fresh, by rw [k.party, k.job]; exact f'.holds, by rw [k.members, k.job]; exact f'.listed,
    fun M' hM' V hV i hi => ?_⟩
  on_goal 3 =>
    obtain rfl : M = M' := by simpa [k.members, hM] using hM'
    exact (sc V hV i hi).2
  · rw [k.members, k.party, k.own, k.job, k.out]; exact f'.dealt
  · obtain rfl : M = M' := by simpa [k.members, hM] using hM'
    rw [k.job, k.party]
    rcases ks with e | ks
    · exact f'.keys M hM i hi a (e ▸ ha)
    · obtain ⟨w, b, c⟩ := ks i hi a ha
      obtain ⟨w', d, -, e, -⟩ := h.dealer b
      exact ⟨w', d, e ▸ c⟩
theorem step_good (inj : Function.Injective enc) {s : State p π} {t} (g : Good ρ enc s t) {n : ℕ} {x M} (hx : s.procs[n]? = some x)
    (hM : x.members = some M) {mv r t'} (run : ρ.Runs (step enc Γ H E n x (x.job, M.1) M.2 mv s) t r t') :
    Good ρ enc r.2 t' ∧ s.Later r.2 := by
  have f := g.procs n x hx
  by_cases h1 : mv.kind = 1
  · obtain ⟨m, D, h, σ, a, rfl⟩ : ∃ m D h σ a, mv = .test m D h σ a := by cases mv <;> simp_all [Move.kind]
    simp only [step] at run
    split at run
    · obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨g, later_same rfl⟩
    · next hh =>
      obtain ⟨y, run', rfl⟩ := run.map
      clear run; have run := run'
      have k := run.leaves (test_keeps enc x ..)
      obtain ⟨a1, a2, a3, a4⟩ := test_runs g hx rfl run
      have later := k.later (s' := { s with procs := s.procs.set n y.2 }) hx rfl
      refine ⟨g.set run.le hx rfl later (f.keeps later run.le k hM a1 a2 fun V hV => ?_) fun i m e => ?_, later⟩
      · rcases a3 with ⟨b, -⟩ | ⟨V', b, c⟩
        · rw [b] at hV; simp_all
        · obtain rfl : V' = V := by simpa [show y.2.script = some V' from b] using hV
          exact c
      · exact (a4 i _ e).imp_right fun ⟨j, hj, e⟩ => inj e ▸ hj
  by_cases h2 : mv.kind = 2
  · obtain ⟨m, y, rfl⟩ : ∃ m y, mv = .attest m y := by cases mv <;> simp_all [Move.kind]
    simp only [step] at run
    split at run
    · obtain ⟨o, run', rfl⟩ := run.map
      clear run; have run := run'
      refine ⟨g.same run.le rfl fun i m e => (run.sign i _ e).imp_right fun ⟨a, b⟩ => ?_, later_same rfl⟩
      rw [inj b, a]
      exact ⟨(n, x), State.dealer_iff.2 ⟨(f.dealt M hM).1, hx, rfl, rfl, by simp [hM]⟩, ‹_›⟩
    · obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨g, later_same rfl⟩
  have q (i m) (e : ρ.Signed t' i (enc m)) : ρ.Signed t i (enc m) ∨ Sourced z r.2 i m := by
    by_cases hg : Handing Γ H E s x mv
    · obtain ⟨_, V, v, k, old, R, c, rfl, a1, a2, a3, a4⟩ := hg
      rw [step_gift enc Γ H E a1 a2 a3 a4] at run
      obtain ⟨_ | links, u, r1, run⟩ := run.bind
      · obtain ⟨rfl, rfl⟩ := run.pure
        exact .inl ((Quiet.reach ..).old r1 e)
      · obtain ⟨o, r2, rfl⟩ := run.map
        obtain ⟨b1, b2⟩ := hand_runs r2
        refine (b2 i _ e).imp ((Quiet.reach ..).old r1) fun ⟨a, b⟩ => ?_
        rw [inj b, a]
        refine ⟨(n, _), State.dealer_iff.2 ⟨(f.dealt M hM).1, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, rfl, rfl,
          by simp [hM]⟩, .head _, old, R, c, a4, fun j hj hc => ?_⟩
        obtain ⟨c1, c2⟩ := reach_runs g hx a4 r1 j
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (c1.2 hj)
        obtain ⟨w', d1, d2⟩ := Option.map_eq_some_iff.1 ((b1 j).trans (congrArg (Option.map _) hw))
        exact ⟨w', d1, by rw [d2, c2 w hw hc]; rfl⟩
    · exact .inl ((step_quiet n x _ _ mv s h1 h2 hg).old run e)
  obtain ⟨sd, dk⟩ := run.leaves (step_disk enc Γ H E n x _ _ mv s)
  have p1 : s.seeds <+: r.2.seeds := sd ▸ List.prefix_rfl
  have p2 : s.disk <+: r.2.disk := by
    rcases dk with b | ⟨_, _, _, _, _, _, -, b⟩ <;> rw [b]
    exact List.prefix_append ..
  have held (d) (hd : d ∈ r.2.disk) : d ∈ s.disk ∨ OnDisk r.2 d := by
    rcases dk with b | ⟨R, c, V, rho, k, v, hj, b⟩ <;> rw [b] at hd
    · exact .inl hd
    refine (List.mem_append.1 hd).imp_right fun hd => ?_
    obtain rfl := List.mem_singleton.1 hd
    have a1 := f.member; have a2 := f.covers; have a3 := List.mem_of_getElem? f.slot
    rw [hj] at a1 a2 a3
    exact ⟨f.honest, a1, sd ▸ a2, fun d b1 b2 =>
      ⟨(x.party, (none, R.label, R.com), R.keys x.party), by rw [sd]; exact a3, le_antisymm b1 b2⟩⟩
  rcases run.leaves (step_mild n x _ _ mv s h1) with e | ⟨y, e, k, a, b, c⟩
  · exact ⟨g.next run.le (later_same e p1 p2) (fun _ _ h => .inl (e ▸ h)) q sd held, later_same e p1 p2⟩
  · refine ⟨g.set run.le hx e (k.later hx e p1 p2)
      (f.keeps (k.later hx e p1 p2) run.le k hM (b ▸ f.objected) (.inl a) fun V hV i hi => ?_) q sd held, k.later hx e p1 p2⟩
    rw [show y.script = some V from hV] at c
    obtain ⟨V', d, e⟩ := Option.map_eq_some_iff.1 c.symm
    exact ⟨a ▸ f.script V' d i (e ▸ hi), f.dealers M hM V' d i (e ▸ hi)⟩
theorem admit_runs {s : State p π} {t} (g : Good ρ enc s t) {n : ℕ} {x} (hx : s.procs[n]? = some x) {M e a b c links t'}
    (run : ρ.Runs (checkList enc s.seeds n x M e a b c) t (some links) t') :
    x.members = none ∧ M x.party = some n ∧ Linked z x M links := by
  have f := g.procs n x hx
  unfold checkList at run
  obtain ⟨ok, t₁, r1, run⟩ := run.bind
  obtain ⟨ob, t₂, r2, run⟩ := run.bind
  obtain ⟨lk, t₃, r3, run⟩ := run.bind
  have q1 := fun i m => (Quiet.each fun i => Quiet.elim (.pure _) fun _ => .signedBy ..).old r1 (i := i) (m := m)
  have q2 := fun i m => (Quiet.each fun i => Quiet.signedBy ..).old r2 (i := i) (m := m)
  have e1 := run.pure.1
  split at e1
  · next hc =>
    obtain rfl := Option.some.inj e1
    refine ⟨hc.1, hc.2.1, fun l => ⟨?_, fun w hw hl => ?_⟩, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
    · have := hc.2.2.2.2.2.2 l
      by_cases l = x.party <;> cases h1 : M l <;> cases h2 : lk l <;> simp_all [Option.filter]
    · have no : ¬ ob l := fun h => by
        obtain ⟨u, u', -, e1, l2⟩ := r2.each l
        exact f.honest (g.signed l (.objection _ x.party) (q1 _ _ (q2 _ _ (l2.2 _ _ (e1.le.2 _ _ (e1.signedBy h hl))))))
      obtain ⟨u, u', -, e1, -⟩ := r3.each l
      obtain ⟨m, hm, hw⟩ := Option.bind_eq_some_iff.1 hw
      have hM : (M l).isSome := by rw [(Option.filter_eq_some_iff.1 hm).1]; rfl
      rw [if_neg no, if_pos hM] at e1
      obtain ⟨c, c1, rfl⟩ := Option.map_eq_some_iff.1 hw
      exact ⟨by simp [no], g.linkTo_runs (f.covers.2.2.2 l (hc.2.2.1 l hM) hl) (.inl rfl) e1 c c1⟩
  · cases e1
/-- Publishing a header keeps the invariant, for any items, challenge and `Σ`. -/
theorem publish_good (inj : Function.Injective enc) {s : State p π} {t} (g : Good ρ enc s t) {n : ℕ} {x} (hx : s.procs[n]? = some x)
    {M e links k coins mine κ item gamma sigma r t'} (h1 : x.members = none) (h2 : M x.party = some n)
    (h3 : Linked z x M links)
    (hκ : ∀ l, ρ.Val t (.kappa (k l) (x.job, M) x.party l) (κ l)) (hγ : ∀ w, Quiet (gamma w))
    (run : ρ.Runs (publish enc x M e links k coins mine κ item gamma sigma) t r t') :
    Good ρ enc { s with procs := s.procs.set n r.2 } t' ∧ s.Later { s with procs := s.procs.set n r.2 } ∧ r.2.out = k ∧
      r.2.members = some (M, e) := by
  have f := g.procs n x hx
  have le := run.le
  unfold publish at run
  obtain ⟨w, t₁, r1, run⟩ := run.bind
  obtain ⟨γ, t₂, r2, run⟩ := run.bind
  obtain ⟨σ, t₃, r3, run⟩ := run.bind
  obtain ⟨rfl, rfl⟩ := run.pure
  have q1 := fun i m => (Quiet.each fun i => Quiet.elim (.pure _) fun _ => (Quiet.masked ..).map _).old r1 (i := i) (m := m)
  obtain ⟨i1, i2, i3, i4⟩ := f.idle h1
  refine ⟨g.set le hx rfl ?later ⟨f.honest, f.small, by simp, fun M' hM => ?_, f.objected, by simp [i4], by simp [i2],
    f.slot, f.member, f.covers, f.fresh, f.holds, fun M' hM => by cases hM; exact h3.listed, by simp [i2]⟩
    fun i m hs => ?_, ?later, rfl, rfl⟩
  case later => exact later_set hx rfl ⟨rfl, rfl, rfl, fun _ h => h, by simp [h1]⟩
  · obtain rfl : (M, e) = M' := by simpa using hM
    refine ⟨h2, _, rfl, fun l => ?_⟩
    obtain ⟨u, u', l1, e1, l2⟩ := r1.each l
    cases hl : links l with
    | none =>
      simp only [hl] at e1
      have : w l = none := e1.pure.1
      exact ⟨(h3.each l).1.trans (by simp [hl, this]), by simp [this]⟩
    | some c =>
      simp only [hl, Option.elim] at e1
      obtain ⟨c', e1, e2⟩ := e1.map
      obtain ⟨m, e3, rfl⟩ := e1.map
      refine ⟨(h3.each l).1.trans (by simp [hl, e2]), fun w' hw => ?_⟩
      obtain rfl : _ = w' := Option.some.inj (e2.symm.trans hw)
      refine ⟨le.1 _ _ (hκ l), fun hc => ?_⟩
      obtain ⟨a, b⟩ := (h3.each l).2 c hl hc
      refine ⟨a, _, m, b, ?_, rfl⟩
      have := (l2.trans (r2.le.trans r3.le)).1 _ _ (e3.ask (x := .mask ..) trivial).1
      rwa [a] at this
  · refine (r3.sign i _ hs).imp (fun h => q1 _ _ ((hγ _).old r2 h)) fun ⟨a, b⟩ => ?_
    rw [inj b, a]
    exact ⟨(n, _), State.dealer_iff.2 ⟨h2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, rfl, rfl, rfl⟩, rfl⟩
theorem Good.quiet {α : Type} {s : State p π} {t t'} (g : Good ρ enc s t) {c : Code p π α} (q : Quiet c) {a} (run : ρ.Runs c t a t') :
    Good ρ enc s t' := g.same run.le rfl fun _ _ h => .inl (q.old run h)
theorem draw_good (inj : Function.Injective enc) {s : State p π} {t} (g : Good ρ enc s t) {i u r t'}
    (run : ρ.Runs (drive enc Γ H E (.draw i u) s) t r t') : Good ρ enc r.2 t' ∧ s.Later r.2 := by
  rw [drive_draw] at run
  split at run
  swap
  · obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨g, .refl _⟩
  next hc =>
  have le := run.le
  obtain ⟨ek, t₁, r1, run⟩ := run.bind
  obtain ⟨σ, t₂, r2, run⟩ := run.bind
  obtain ⟨rfl, rfl⟩ := run.pure
  have later : s.Later { s with seeds := s.seeds ++ [(i, u, ek)] } := later_same rfl (List.prefix_append ..)
  refine ⟨⟨fun m w hw => (g.procs m w hw).later later le, fun j m hs => ?_, g.apart, fun b x hx => ?_, ?_,
    fun x hx => (g.disk x hx).later later⟩, later⟩
  · rcases r2.sign j _ hs with h | ⟨a, b⟩
    · exact (g.signed j m ((Quiet.key _).old r1 h)).later later
    · rw [inj b, a]; exact List.mem_append_right _ (.head _)
  · by_cases hl : b < s.seeds.length
    · rw [List.getElem?_append_left hl] at hx
      obtain ⟨a, h, c, d⟩ := g.seeds b x hx
      exact ⟨a, h, c, le.shown _ d⟩
    · obtain ⟨rfl, rfl⟩ : b = s.seeds.length ∧ (i, u, ek) = x := by
        rw [List.getElem?_append_right (by omega)] at hx
        cases hk : b - s.seeds.length with
        | zero => exact ⟨by omega, by simpa [hk] using hx⟩
        | succ k => simp [hk] at hx
      exact ⟨hc.1, hc.2.2, r1.key.1.symm, r2.le.shown _ r1.key.2⟩
  · exact List.pairwise_append.2 ⟨g.once, List.pairwise_singleton .., fun a ha b hb => List.mem_singleton.1 hb ▸ hc.2.1 a ha⟩
theorem start_good (inj : Function.Injective enc) {s : State p π} {t} (g : Good ρ enc s t) {i job links r t'}
    (run : ρ.Runs (drive enc Γ H E (.start i job links) s) t r t') : Good ρ enc r.2 t' ∧ s.Later r.2 := by
  rw [drive_start] at run
  cases hb : s.seeds.slot (· = (i, job.purpose, job.record.keys i)) with
  | none => rw [hb] at run; obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨g, .refl _⟩
  | some b =>
  rw [hb] at run
  have le := run.le
  obtain ⟨ok, t₀, r0, run⟩ := run.bind
  have q0 : Quiet (job.fresh.elim (pure True) fun x => checkRecord enc x.1 x.2 links) := .elim (.pure _) fun _ => .checkRecord ..
  rcases Reader.Runs.ite run with ⟨hc, run⟩ | ⟨-, run⟩
  swap
  · obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨g.quiet q0 r0, .refl _⟩
  obtain ⟨e, t₁, r1, run⟩ := run.bind
  obtain ⟨σ, t₂, r2, run⟩ := run.bind
  obtain ⟨rfl, rfl⟩ := run.pure
  have later {y} : s.Later { s with procs := s.procs ++ [y] } := ⟨fun m w hw =>
    ⟨w, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hw).1, hw], rfl, rfl, rfl, fun _ h => h,
      fun _ => ⟨rfl, rfl, rfl⟩⟩, List.prefix_rfl, List.prefix_rfl⟩
  have fresh (y) (hy : y ∈ job.fresh) : s.seeds.Covers y.1 y.2 := by
    rw [show job.fresh = some y from hy] at r0
    exact checkRecord_runs g r0 hc.2.1
  have named (a) (ha : a ∈ job.name) : s.seeds.Covers a.purpose a.record :=
    let ⟨_, h⟩ := Option.isSome_iff_exists.1 (hc.2.2.2.2 a ha); (g.disk _ (stored_mem h)).covers
  refine ⟨g.next le later (fun m w hw => ?_) (fun j m hs => ?_) rfl fun _ h => .inl h, later⟩
  · by_cases hl : m < s.procs.length
    · rw [List.getElem?_append_left hl] at hw
      exact .inl hw
    · obtain ⟨rfl, rfl⟩ : m = s.procs.length ∧ _ = w := by
        rw [List.getElem?_append_right (by omega)] at hw
        cases hk : m - s.procs.length with
        | zero => exact ⟨by omega, by simpa [hk] using hw⟩
        | succ k => simp [hk] at hw
      refine .inr ⟨(g.seeds _ _ (Drawn.slot_eq hb)).1, hc.1, by simp, by simp, by simp, by simp, by simp, Drawn.slot_eq hb, hc.2.2.2.1,
        ?_, fresh, hc.2.2.2.2, by simp, by simp⟩
      cases job with
      | keygen R r => exact fresh (_, R) rfl
      | sign a => exact named a rfl
      | reshare a => exact named a rfl
  · refine (r2.sign j _ hs).imp (fun h => q0.old r0 ((Quiet.closed _).old r1 h)) fun ⟨a, b⟩ => ?_
    rw [inj b, a]; exact ⟨_, List.getElem?_concat_length, rfl, rfl, rfl⟩
theorem receive_good {s : State p π} {t} (g : Good ρ enc s t) {j sid V links gifts r t'}
    (run : ρ.Runs (drive enc Γ H E (.receive j sid V links gifts) s) t r t') : Good ρ enc r.2 t' ∧ s.Later r.2 := by
  rw [drive_receive] at run
  obtain ⟨o, run', rfl⟩ := run.map
  clear run; have run := run'
  rcases settle_cases s j sid V o with e | ⟨got, old, R, r, v, rfl, hs, hp, e⟩ <;> rw [e]
  · exact ⟨g.quiet (.arrive ..) run, .refl _⟩
  · have later : s.Later { s with disk := s.disk ++ [(j, .moved old R r sid.2 V, v)] } :=
      later_same rfl List.prefix_rfl (List.prefix_append ..)
    refine ⟨g.next run.le later (fun _ _ h => .inl h) (fun _ _ h => .inl ((Quiet.arrive ..).old run h)) rfl fun x hx => ?_, later⟩
    exact (List.mem_append.1 hx).imp_right fun hx => by
      rw [List.mem_singleton.1 hx]; exact (arrive_held g run hs hp v).later later
/-- Every move other than dealing keeps the invariant. -/
theorem drive_good (inj : Function.Injective enc) {s : State p π} {t} (g : Good ρ enc s t) {mv r t'} (hm : Move.kind mv ≠ 3)
    (run : ρ.Runs (drive enc Γ H E mv s) t r t') : Good ρ enc r.2 t' ∧ s.Later r.2 := by
  have steps (h : mv.Steps) : Good ρ enc r.2 t' ∧ s.Later r.2 := by
    rw [drive_steps enc Γ H E h] at run
    cases hx : s.procs[mv.proc]? with
    | none => rw [hx] at run; obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨g, .refl _⟩
    | some x =>
      rw [hx, Option.elim_some] at run
      cases hM : x.members with
      | none => rw [hM] at run; obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨g, .refl _⟩
      | some M => rw [hM] at run; exact step_good inj g hx hM run
  cases mv with
  | enrol => obtain ⟨o, run', rfl⟩ := run.map; exact ⟨g.quiet (.enrol ..) run', .refl _⟩
  | draw => exact draw_good inj g run
  | start => exact start_good inj g run
  | receive => exact receive_good g run
  | deal => exact (hm rfl).elim
  | status n =>
    obtain ⟨o, e⟩ := drive_status enc Γ H E n s
    rw [e] at run; obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨g, .refl _⟩
  | _ => exact steps trivial
end Gyre.Records
