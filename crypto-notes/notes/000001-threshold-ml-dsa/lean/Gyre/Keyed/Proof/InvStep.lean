import Gyre.Keyed.Proof.InvTest
/-! # Every move keeps the invariant -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical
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
      ⟨x.party, x.job, x.spare, x.members, x.out, x.coins, x.own, x.mine, x.objected, x.keys, pt, sc, h, x.said⟩ → Mild n x s t :=
    fun a b => .inr ⟨_, b, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl⟩, rfl, rfl, a⟩
  have k1 : ∀ {pt sc h c} {t : State p π}, sc.map (·.D) = x.script.map (·.D) → t.procs = s.procs.set n
      ⟨x.party, x.job, x.spare, x.members, x.out, x.coins, x.own, x.mine, x.objected, x.keys, pt, sc, h, c :: x.said⟩ → Mild n x s t :=
    fun a b => .inr ⟨_, b, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .tail _ h, rfl, rfl⟩, rfl, rfl, a⟩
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
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split <;> exact k1 (d _) rfl
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split
        · split <;> exact k0 (d _) rfl
        · exact .inl rfl
      · exact same
    · exact same
theorem step_quiet (n : ℕ) (x : Proc p π) (sid e mv) (s : State p π) (hm : mv.kind ≠ 1) (hm' : mv.kind ≠ 2) :
    Quiet (step enc Γ H E n x sid e mv s) := by
  unfold step
  rcases place Γ H E s x with ⟨c, locked⟩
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
      · exact (Quiet.pure _).bind fun _ => .pure _
      · exact (Quiet.valid ..).bind fun _ => .pure _
      · exact .pure _
    · exact .pure _
theorem Proc.Keeps.later {s s' : State p π} {n : ℕ} {x y} (k : Proc.Keeps x y) (hx : s.procs[n]? = some x) (e : s'.procs = s.procs.set n y) :
    s.Later s' := later_set hx e ⟨k.party, k.job, k.spare, k.said, fun _ => ⟨k.members, k.out, k.own⟩⟩
theorem Fine.keeps {s s' : State p π} {t t' : τ} {n x y M} (f : Fine ρ s t n x) (h : s.Later s') (l : ρ.Le t t') (k : x.Keeps y)
    (hM : x.members = some M) (o : ∀ i ∈ y.objected, i ∈ p.C)
    (ks : y.keys = x.keys ∨ ∀ i ∉ p.C, ∀ k ∈ y.keys i, ∃ w ∈ s.dealer (x.job, M.1) i, k = w.2.out x.party)
    (sc : ∀ V ∈ y.script, ∀ i ∈ V.D, (y.keys i).isSome ∨ i = x.party) : Fine ρ s' t' n y := by
  have f' := f.later h l
  refine ⟨k.party ▸ f.honest, f.small, fun e => by simp [k.members, hM] at e, ?_, o, fun M' hM' i hi a ha => ?_, k.party ▸ sc⟩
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
      obtain ⟨a1, a2, a3, a4⟩ := test_runs g hx run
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
  have q := fun i m e => Or.inl (b := Sourced r.2 i m) ((step_quiet n x _ _ mv s h1 h2).old run (i := i) (m := enc m) e)
  rcases run.leaves (step_mild n x _ _ mv s h1) with e | ⟨y, e, k, a, b, c⟩
  · exact ⟨g.same run.le e q, later_same e⟩
  · refine ⟨g.set run.le hx e (k.later hx e) (f.keeps (k.later hx e) run.le k hM (b ▸ f.objected) (.inl a) fun V hV i hi => ?_) q,
      k.later hx e⟩
    rw [show y.script = some V from hV] at c
    obtain ⟨V', d, e⟩ := Option.map_eq_some_iff.1 c.symm
    exact a ▸ f.script V' d i (e ▸ hi)
theorem admit_runs {s : State p π} {t} (g : Good ρ enc s t) {n : ℕ} {x} (hx : s.procs[n]? = some x) {M e a b c links t'}
    (run : ρ.Runs (checkList enc n x M e a b c) t (some links) t') : x.members = none ∧ M x.party = some n ∧ ∀ l,
      ((M l).isSome ∧ l ≠ x.party ↔ (links l).isSome) ∧ ∀ w ∈ links l, l ∉ p.C → w.1 = false ∧ uniformKey p.C True z l w.2.1 = some w.2.2 := by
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
    refine ⟨hc.1, hc.2.1, fun l => ⟨?_, fun w hw hl => ?_⟩⟩
    · have := hc.2.2.2.2.2 l
      by_cases l = x.party <;> cases h1 : M l <;> cases h2 : lk l <;> simp_all [Option.filter]
    · have no : ¬ ob l := fun h => by
        obtain ⟨u, u', -, e1, l2⟩ := r2.each l
        exact f.honest (g.signed l (.objection x.party) (q1 _ _ (q2 _ _ (l2.2 _ _ (e1.le.2 _ _ (e1.signedBy h hl))))))
      obtain ⟨u, u', -, e1, -⟩ := r3.each l
      rw [if_neg no] at e1
      have : lk l = some ((z.link x.party l).1, (uniformKey p.C True z l (z.link x.party l).1).getD (z.link x.party l).2) :=
        e1.use (P := fun r => r.1 = _) (by simp only [service, serveWith, if_neg f.honest, if_pos hl]; rfl)
      obtain ⟨K, hK⟩ : ∃ K, uniformKey p.C True z l (z.link x.party l).1 = some K := by
        rw [← Option.isSome_iff_exists, uniformKey, Option.isSome_map, List.find?_isSome]
        exact ⟨x.party, List.mem_finRange _, by simp [f.honest]⟩
      obtain ⟨_, -, hw⟩ := Option.bind_eq_some_iff.1 hw
      rw [this, hK] at hw
      obtain rfl := Option.some.inj hw
      exact ⟨by simp [no], hK⟩
  · cases e1
/-- Publishing a header keeps the invariant, for any items, challenge and `Σ`. -/
theorem publish_good (inj : Function.Injective enc) {s : State p π} {t} (g : Good ρ enc s t) {n : ℕ} {x} (hx : s.procs[n]? = some x)
    {M e links k coins mine κ item gamma sigma r t'} (h1 : x.members = none) (h2 : M x.party = some n)
    (h3 : ∀ l, ((M l).isSome ∧ l ≠ x.party ↔ (links l).isSome) ∧ ∀ w ∈ links l, l ∉ p.C → w.1 = false ∧ uniformKey p.C True z l w.2.1 = some w.2.2)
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
  refine ⟨g.set le hx rfl ?later ⟨f.honest, f.small, by simp, fun M' hM => ?_, f.objected, by simp [i4], by simp [i2]⟩
    fun i m hs => ?_, ?later, rfl, rfl⟩
  case later => exact later_set hx rfl ⟨rfl, rfl, rfl, fun _ h => h, by simp [h1]⟩
  · obtain rfl : (M, e) = M' := by simpa using hM
    refine ⟨h2, _, rfl, fun l => ?_⟩
    obtain ⟨u, u', l1, e1, l2⟩ := r1.each l
    cases hl : links l with
    | none =>
      simp only [hl] at e1
      have : w l = none := e1.pure.1
      exact ⟨(h3 l).1.trans (by simp [hl, this]), by simp [this]⟩
    | some c =>
      simp only [hl, Option.elim] at e1
      obtain ⟨c', e1, e2⟩ := e1.map
      obtain ⟨m, e3, rfl⟩ := e1.map
      refine ⟨(h3 l).1.trans (by simp [hl, e2]), fun w' hw => ?_⟩
      obtain rfl : _ = w' := Option.some.inj (e2.symm.trans hw)
      refine ⟨le.1 _ _ (hκ l), fun hc => ?_⟩
      obtain ⟨a, b⟩ := (h3 l).2 c hl hc
      refine ⟨a, _, m, b, ?_, rfl⟩
      have := (l2.trans (r2.le.trans r3.le)).1 _ _ (e3.ask (x := .mask ..) trivial).1
      rwa [a] at this
  · refine (r3.sign i _ hs).imp (fun h => q1 _ _ ((hγ _).old r2 h)) fun ⟨a, b⟩ => ?_
    rw [inj b, a]
    exact ⟨(n, _), State.dealer_iff.2 ⟨h2, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, rfl, rfl, rfl⟩, rfl⟩
theorem Good.quiet {α : Type} {s : State p π} {t t'} (g : Good ρ enc s t) {c : Code p π α} (q : Quiet c) {a} (run : ρ.Runs c t a t') :
    Good ρ enc s t' := g.same run.le rfl fun _ _ h => .inl (q.old run h)
/-- Every move other than dealing keeps the invariant. -/
theorem drive_good (inj : Function.Injective enc) {s : State p π} {t} (g : Good ρ enc s t) {mv r t'} (hm : Move.kind mv ≠ 3)
    (run : ρ.Runs (drive enc Γ H E mv s) t r t') : Good ρ enc r.2 t' ∧ s.Later r.2 := by
  unfold drive at run
  split at run
  · obtain ⟨o, run', rfl⟩ := run.map
    exact ⟨g.quiet (.enrol ..) run', later_same rfl⟩
  · next i job _ =>
    dsimp only at run
    rcases Reader.Runs.ite run with ⟨hc, run⟩ | ⟨-, run⟩
    · have le := run.le
      obtain ⟨e, t₁, r1, run⟩ := run.bind
      obtain ⟨σ, t₂, r2, run⟩ := run.bind
      obtain ⟨rfl, rfl⟩ := run.pure
      have later {y} : s.Later { s with procs := s.procs ++ [y] } := fun m w hw =>
        ⟨w, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hw).1, hw], rfl, rfl, rfl, fun _ h => h,
          fun _ => ⟨rfl, rfl, rfl⟩⟩
      refine ⟨⟨fun m w hw => ?_, fun j m hs => ?_⟩, later⟩
      · by_cases hl : m < s.procs.length
        · rw [List.getElem?_append_left hl] at hw
          exact (g.procs m w hw).later later le
        · obtain ⟨rfl, rfl⟩ : m = s.procs.length ∧ _ = w := by
            rw [List.getElem?_append_right (by omega)] at hw
            cases hk : m - s.procs.length with
            | zero => exact ⟨by omega, by simpa [hk] using hw⟩
            | succ k => simp [hk] at hw
          exact ⟨hc.1, hc.2.1, by simp, by simp, by simp, by simp, by simp⟩
      · rcases r2.sign j _ hs with h | ⟨a, b⟩
        · exact (g.signed j m ((Quiet.closed _).old r1 h)).later later
        · rw [inj b, a]; exact ⟨_, List.getElem?_concat_length, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨g, later_same rfl⟩
  · simp [Move.kind] at hm
  · obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨g, later_same rfl⟩
  · next x _ _ _ _ _ =>
    cases hM : x.members with
    | none => rw [hM] at run; obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨g, later_same rfl⟩
    | some M => rw [hM] at run; exact step_good inj g ‹_› hM run
  · obtain ⟨rfl, rfl⟩ := run.pure; exact ⟨g, later_same rfl⟩
end Gyre.Keyed
