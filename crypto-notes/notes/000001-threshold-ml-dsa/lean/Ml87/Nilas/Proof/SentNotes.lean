import Ml87.Nilas.Statement.Sent
import Ml87.Nilas.Proof.CountJoins
-- A copy of `Nilas.Proof.SentNotes` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # What the notes say of the runs, at fixed oracles -/
noncomputable section
namespace Nilas.Sent
open Common ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.LateSteps Nilas.Count
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {γ : (x : Point I.PK P.b) → x.Ans} {a : Rho × Mat}

/-! ## The effects of a move -/
/-- The move logs nothing and binds no nonce. -/
def Calm (g g' : State P I) : Prop := g'.log = g.log ∧ ∀ ℓ r', g'.runs ℓ = some r' →
  (∃ r, g.runs ℓ = some r ∧ Quiet r r') ∨ (ℓ = g.next ∧ ∀ mu n, ¬ BoundTo r' mu n)
theorem Calm.refl (g : State P I) : Calm g g := ⟨rfl, fun _ r e => .inl ⟨r, e, .refl r⟩⟩
theorem Calm.put {g : State P I} {ℓ r r'} (e : g.runs ℓ = some r) (q : Quiet r r') :
    Calm g { g with runs := update g.runs ℓ (some r') } := ⟨rfl, fun k x hx => by
  by_cases c : k = ℓ
  · subst c; cases (update_self ..).symm.trans hx; exact .inl ⟨r, e, q⟩
  · exact .inl ⟨x, (update_of_ne c ..).symm.trans hx, .refl x⟩⟩
theorem calm_onRun {α : Type} (g : State P I) (ℓ) {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
    (k : ∀ r, Leaves (Keeps P r) (f r)) (q : ∀ r, Leaves (fun x => (∀ mu n, BoundTo x.2 mu n → BoundTo r mu n) ∧
      (x.2.spent = r.spent ∨ ∃ n e, r.nonces n = some e ∧ x.2.nonces n = none ∧ x.2.spent = e :: r.spent)) (f r)) :
    Leaves (fun y => Calm g y.2) (onRun P I ℓ g f) :=
  (leaves_onRun (X := fun r x => Quiet r x.2) ℓ g fun r => ((k r).and (q r)).mono fun _ x => ⟨x.1.1, x.2⟩).mono fun y hy => by
    rcases hy with rfl | ⟨r, r', er, -, x, e⟩
    · exact .refl g
    · rw [e]; exact .put er x
theorem calm_host (g : State P I) (x : Move P I) (hx : ∀ ℓ n salt ds sum ctx M, x ≠ .reveal ℓ n salt ds sum ctx M) :
    Leaves (fun y => Calm g y.2) (Nilas.host P I a x g) := by
  have h := Calm.refl g
  cases x with
  | point x => exact Hop.leaves_map _ fun _ => h
  | offer p L i =>
    simp only [Nilas.host]; split
    · refine leaves_ite (fun _ => leaves_seq _ fun s => leaves_seq _ fun op => Leaves.bind
        (P := fun x : Run I.PK P.b × _ => x.1.spent = [] ∧ x.1.nonces = fun _ => none)
        (Nilas.leaves_via (fun _ _ => ⟨rfl, rfl⟩) _) fun x hx => ?_) fun _ => h
      refine ⟨rfl, fun ℓ r' e => ?_⟩
      by_cases c : ℓ = g.next
      · subst c; cases (update_self ..).symm.trans e
        exact .inr ⟨rfl, fun mu n ⟨_, _, k, _⟩ => by rw [hx.2] at k; cases k⟩
      · exact .inl ⟨r', (update_of_ne c ..).symm.trans e, .refl r'⟩
    · exact h
  | «open» ℓ S ds salt sum τ =>
    refine calm_onRun g ℓ (keeps_open S ds salt sum τ) fun r => ?_
    unfold «open»
    exact leaves_ite (fun _ => (Quiet.refl r).2) fun _ => leaves_ite (fun _ => (Quiet.refl r).2) fun _ =>
      leaves_ite (fun _ => (Quiet.refl r).2) fun _ => leaves_ite (fun _ => (Quiet.refl r).2) fun _ =>
        leaves_seq _ fun _ => leaves_seq _ fun _ => (Quiet.refl r).2
  | commit ℓ =>
    refine leaves_seq _ fun y => leaves_seq _ fun op => calm_onRun g ℓ (keeps_commit y op) fun r => ?_
    unfold commit
    split
    · refine leaves_ite (fun _ => leaves_seq _ fun _ => ⟨fun mu n ⟨e, β, h1, h2, h3⟩ => ?_, .inl rfl⟩) fun _ => (Quiet.refl r).2
      by_cases c : n = r.made
      · subst c; cases (update_self ..).symm.trans h1; cases h2
      · exact ⟨e, β, (update_of_ne c ..).symm.trans h1, h2, h3⟩
    · exact (Quiet.refl r).2
  | finish ℓ ops =>
    refine Leaves.bind (calm_onRun g ℓ (fun r => (keeps_finish ops r).mono fun _ k => k.1) fun r => ?_) fun y hy => ?_
    · unfold finish
      split
      · exact leaves_ite (fun _ => (Quiet.refl r).2) fun _ => leaves_seq _ fun _ =>
          leaves_ite (fun _ => (Quiet.refl r).2) fun _ => (Quiet.refl r).2
      · exact (Quiet.refl r).2
    · split
      · exact leaves_seq _ fun _ => hy
      · exact hy
  | reveal => exact (hx _ _ _ _ _ _ _ rfl).elim
  | answer ℓ n ops =>
    refine calm_onRun g ℓ (keeps_answer n ops) fun r => ?_
    unfold answer
    split
    next o y op cm β _ hn =>
      have k : (∀ mu k, (∃ e β, update r.nonces n none k = some e ∧ e.bound = some β ∧ β.mu = mu) → BoundTo r mu k) ∧
          ((⟨y, op, cm, some β⟩ :: r.spent = r.spent) ∨ ∃ m e, r.nonces m = some e ∧ update r.nonces n none m = none ∧
            ⟨y, op, cm, some β⟩ :: r.spent = e :: r.spent) :=
        ⟨fun mu k ⟨e, β, h1, h2⟩ => by
          by_cases c : k = n
          · subst c; cases (update_self ..).symm.trans h1
          · exact ⟨e, β, (update_of_ne c ..).symm.trans h1, h2⟩, .inr ⟨n, _, hn, update_self .., rfl⟩⟩
      exact leaves_ite (fun _ => (Quiet.refl r).2) fun _ => leaves_ite (fun _ => (Quiet.refl r).2) fun _ =>
        leaves_seq _ fun _ => leaves_ite (fun _ => k) fun _ => leaves_seq _ fun _ => leaves_ite (fun _ => k) fun _ => k
    · exact (Quiet.refl r).2
  | other p ctx M =>
    simp only [Nilas.host]; split
    · exact leaves_ite (fun _ => Hop.leaves_map _ fun _ => h) fun _ => h
    · exact h
  | corrupt p => simp only [Nilas.host]; split <;> exact h
theorem reveal_effect {K} (g : State P I) (ℓ n salt ds sum ctx M) :
    ∀ y ∈ (Leak.answers γ a K (.reveal ℓ n salt ds sum ctx M) g).support, (y.1.isOk = false ∧ Calm g y.2) ∨
      (y.1.isOk = true ∧ ∃ r r' v, g.runs ℓ = some r ∧ y.2.runs = update g.runs ℓ (some r') ∧
        y.2.log = (r.p, v, formatted ctx M) :: g.log ∧ r'.vouch a = some v ∧ r'.p = r.p ∧ r'.spent = r.spent ∧
        (∀ k ≠ n, r'.nonces k = r.nonces k) ∧ ∀ mu, BoundTo r' mu n → muAt γ v.pk (formatted ctx M) = mu) := by
  intro y hy
  simp only [Leak.answers, Nilas.host] at hy
  cases er : g.runs ℓ with
  | none => rw [Leak.onRun_none er] at hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact .inl ⟨rfl, .refl g⟩
  | some r =>
    by_cases c : r.p ∈ g.corrupt
    · rw [Leak.onRun_corrupt er c] at hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact .inl ⟨rfl, .refl g⟩
    rw [Common.via_bind, Leak.onRun_live er c, fixed_seq, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    cases (PMF.mem_support_pure_iff ..).1 hy
    rw [fixed_map, PMF.mem_support_map_iff] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have same : Calm g (Leak.stepped g ℓ r.p r []) := Calm.put er (.refl r)
    unfold reveal at hz
    split at hz
    swap
    · cases (PMF.mem_support_pure_iff ..).1 hz; exact .inl ⟨rfl, same⟩
    next o t e ho ht hn =>
    by_cases c1 : ds.length ≠ P.T
    · rw [if_pos c1] at hz; cases (PMF.mem_support_pure_iff ..).1 hz; exact .inl ⟨rfl, same⟩
    by_cases c2 : ¬ (e.bound = none ∧ ds[r.place o.S]? = some e.cm)
    · rw [if_neg c1, if_pos c2] at hz; cases (PMF.mem_support_pure_iff ..).1 hz; exact .inl ⟨rfl, same⟩
    by_cases c3 : P.cap ≤ r.count
    · rw [if_neg c1, if_neg c2, if_pos c3] at hz; cases (PMF.mem_support_pure_iff ..).1 hz; exact .inl ⟨rfl, same⟩
    by_cases c4 : 255 < ctx.length
    · rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4] at hz; cases (PMF.mem_support_pure_iff ..).1 hz; exact .inl ⟨rfl, same⟩
    rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4] at hz
    have hz' : z ∈ (PMF.pure (Except.ok e.op, { r with
        nonces := update r.nonces n (some { e with bound := some (Binding.mk (muAt γ (PK.of a t) (formatted ctx M)) salt ds sum
          (γ (.spin o.kid (muAt γ (PK.of a t) (formatted ctx M)) salt ds))) }), count := r.count + 1 })).support := by
      simpa only [fixed_seq, Hop.fixed_eval γ (noDraw_digest _ _), eval_mu, G, fixed_call, PMF.pure_bind, fixed_pure] using hz
    cases (PMF.mem_support_pure_iff ..).1 hz'
    simp only [Leak.stepped, update_self, Option.bind_eq_bind, Option.bind_some, Run.vouch, ho, ht, er, Option.elim]
    refine .inr ⟨rfl, r, _, _, rfl, rfl, rfl, rfl, rfl, rfl, fun k c => update_of_ne c .., fun mu ⟨x, β, h1, h2, h3⟩ => ?_⟩
    cases (update_self ..).symm.trans h1
    rw [← h3, ← Option.some.inj h2]
/-- An Answer that passes used up a bound nonce. -/
theorem answer_effect (g : State P I) (ℓ n ops) : Leaves (fun y => y.1.isOk = true → ∃ r r' e β, g.runs ℓ = some r ∧
    y.2.runs ℓ = some r' ∧ r.nonces n = some e ∧ e.bound = some β ∧ r'.spent = e :: r.spent)
    (Nilas.host P I a (.answer ℓ n ops) g) := by
  have k (r : Run I.PK P.b) : Leaves (fun x => x.1.isOk = true → ∃ e β, r.nonces n = some e ∧ e.bound = some β ∧
      x.2.spent = e :: r.spent) (answer P a n ops r) := by
    unfold answer
    split
    next o y op cm β _ hn =>
      exact leaves_ite (fun _ c => nomatch c) fun _ => leaves_ite (fun _ c => nomatch c) fun _ =>
        leaves_seq _ fun _ => leaves_ite (fun _ c => nomatch c) fun _ => leaves_seq _ fun _ =>
          leaves_ite (fun _ c => nomatch c) fun _ _ => ⟨_, β, hn, rfl, rfl⟩
    · exact fun c => nomatch c
  refine (leaves_onRun ℓ g k).mono fun y hy ok => ?_
  rcases hy with rfl | ⟨r, r', er, -, x, e⟩
  · cases ok
  · obtain ⟨z, β, h⟩ := x ok
    exact ⟨r, r', z, β, er, by rw [e]; exact update_self .., h⟩

/-! ## The notes -/
variable (γ a)
/-- Run `ℓ` finished, and its party logged a Reveal of `m` on its vouch, with the digest `mu`. -/
def Logged (g : State P I) (ℓ : ℕ) (mu m : Bytes) : Prop :=
  ∃ r v, g.runs ℓ = some r ∧ r.vouch a = some v ∧ (r.p, v, m) ∈ g.log ∧ muAt γ v.pk m = mu
structure True' (t : Noted P I) : Prop where
  good : t.1.1.Good
  took : ∀ ℓ r mu n, t.1.1.runs ℓ = some r → BoundTo r mu n → Logged γ a t.1.1 ℓ mu (t.2.took (ℓ, n))
  sent : ∀ ℓ m, t.2.sent.count (ℓ, m) = 0 ∨ ∃ r v, t.1.1.runs ℓ = some r ∧ r.vouch a = some v ∧
    t.2.sent.count (ℓ, m) ≤ tried r (muAt γ v.pk m)
def aboveN (K : List (I.PK × I.SK)) (x : Leak.Call P I) (t : Noted P I) : PMF (Leak.Reply P I x × Noted P I) :=
  (Leak.above γ a K x t.1).map fun r => (r.1, r.2, note x r.1 t.2)
variable {γ a}
theorem vouch_later {r r' : Run I.PK P.b} (l : r.Later r') {v} (h : r.vouch a = some v) : r'.vouch a = some v := by
  unfold Run.vouch at h ⊢
  split at h
  next o t ho ht => rw [l.opened o ho, l.key t ht, l.h]; exact h
  · cases h
theorem Logged.later {g g' : State P I} {ℓ mu m} (h : Logged γ a g ℓ mu m) (l : g.Later g') (s : ∀ e ∈ g.log, e ∈ g'.log) :
    Logged γ a g' ℓ mu m := by
  obtain ⟨r, v, hr, hv, lg, e⟩ := h
  obtain ⟨r', hr', k⟩ := l.runs ℓ r hr
  exact ⟨r', v, hr', vouch_later k hv, k.p ▸ s _ lg, e⟩
theorem tried_quiet {r r' : Run I.PK P.b} (q : Quiet r r') (mu) : tried r mu ≤ tried r' mu := by
  unfold tried
  rcases q.2.2 with e | ⟨_, _, -, -, e⟩ <;> rw [e]
  exact (List.sublist_cons_self ..).countP_le
theorem True'.calm {g g' : Leak.Seen P I} {N} (h : True' γ a (g, N)) (o : Onward g.1 g'.1) (c : Calm g.1 g'.1) :
    True' γ a (g', N) := by
  obtain ⟨l, good⟩ := o h.good
  refine ⟨good, fun ℓ r' mu n e b => ?_, fun ℓ m => (h.sent ℓ m).imp id fun ⟨r, v, hr, hv, le⟩ => ?_⟩
  · rcases c.2 ℓ r' e with ⟨r, hr, q⟩ | ⟨-, no⟩
    · exact (h.took ℓ r mu n hr (q.2.1 mu n b)).later l fun _ m => c.1 ▸ m
    · exact (no mu n b).elim
  · obtain ⟨r', hr', k⟩ := l.runs ℓ r hr
    rcases c.2 ℓ r' hr' with ⟨q, hq, z⟩ | ⟨e, -⟩
    · cases hr.symm.trans hq
      exact ⟨r', v, hr', vouch_later k hv, le.trans (tried_quiet z _)⟩
    · exact absurd (h.good ℓ r hr).1 (e ▸ lt_irrefl _)
/-- What one move keeps, and what it does to the log and the notes of responses. -/
theorem True'.step {K} {t : Noted P I} (h : True' γ a t) (x : Leak.Call P I) : ∀ y ∈ (Leak.above γ a K x t.1).support,
    True' γ a (y.2, note x y.1 t.2) ∧ t.1.1.Later y.2.1 ∧ (∀ e ∈ t.1.1.log, e ∈ y.2.1.log) := by
  intro y hy
  obtain ⟨g, N⟩ := t
  have o : Onward g.1 y.2.1 := fixed_leaves γ (Nilas.leaves_via (Leak.onward (a := a) x g) _) y hy
  have l := (o h.good).1
  rcases x with x | ℓ
  swap
  · cases (PMF.mem_support_pure_iff ..).1 hy
    exact ⟨h.calm o (.refl _), l, fun _ m => m⟩
  rw [Leak.above_inl, PMF.mem_support_map_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have calm (hx : ∀ ℓ n salt ds sum ctx M, x ≠ .reveal ℓ n salt ds sum ctx M) : Calm g.1 z.2 :=
    fixed_leaves γ (Nilas.leaves_via (calm_host g.1 x hx) _) z hz
  cases x with
  | reveal ℓ n salt ds sum ctx M =>
    rcases reveal_effect g.1 ℓ n salt ds sum ctx M z hz with ⟨no, c⟩ | ⟨ok, r, r', v, hr, e, lg, hv, hp, sp, rest, own⟩
    · simp only [note, no, Bool.false_eq_true, if_false]
      exact ⟨h.calm o c, l, fun _ m => c.1 ▸ m⟩
    have more : ∀ x ∈ g.1.log, x ∈ z.2.log := fun x m => lg ▸ List.mem_cons_of_mem _ m
    have here : z.2.runs ℓ = some r' := by rw [e]; exact update_self ..
    simp only [note, ok, if_true]
    refine ⟨⟨(o h.good).2, fun k q mu j hq b => ?_, fun k m => (h.sent k m).imp id fun ⟨q, w, hq, hw, le⟩ => ?_⟩, l, more⟩
    · by_cases c : (k, j) = (ℓ, n)
      · cases c
        cases here.symm.trans hq
        exact ⟨r', v, here, hv, by rw [lg, hp]; simp, by simp only [update_self]; exact own mu b⟩
      · show Logged γ a z.2 k mu (update N.took (ℓ, n) (formatted ctx M) (k, j))
        rw [update_of_ne c]
        refine Logged.later ?_ l more
        by_cases c' : k = ℓ
        · subst c'
          cases here.symm.trans hq
          obtain ⟨x, β, h1, h2⟩ := b
          exact h.took k r mu j hr ⟨x, β, (rest j fun e => c (e ▸ rfl)).symm.trans h1, h2⟩
        · exact h.took k q mu j (by have : z.2.runs k = some q := hq; rwa [e, update_of_ne c'] at this) b
    · obtain ⟨q', hq', k'⟩ := l.runs k q hq
      refine ⟨q', w, hq', vouch_later k' hw, le.trans_eq ?_⟩
      by_cases c' : k = ℓ
      · subst c'
        cases here.symm.trans hq'
        cases hr.symm.trans hq
        unfold tried; rw [sp]
      · have : z.2.runs k = some q' := hq'
        rw [e, update_of_ne c'] at this
        cases this.symm.trans hq; rfl
  | answer ℓ n ops =>
    have c := calm nofun
    have base := h.calm (g' := (z.2, g.2)) o c
    refine ⟨?_, l, fun _ m => c.1 ▸ m⟩
    simp only [note]
    split_ifs with ok
    swap
    · exact base
    obtain ⟨r, r', e, β, hr, hr', hn, hb, sp⟩ := fixed_leaves γ (Nilas.leaves_via (answer_effect g.1 ℓ n ops) _) z hz ok
    obtain ⟨q, v, hq, hv, -, mu⟩ := h.took ℓ r β.mu n hr ⟨e, β, hn, hb, rfl⟩
    cases hr.symm.trans hq
    refine ⟨base.good, base.took, fun k m => ?_⟩
    by_cases eq : (ℓ, N.took (ℓ, n)) = (k, m)
    swap
    · simpa only [List.count_cons, beq_iff_eq, if_neg eq, Nat.add_zero] using base.sent k m
    cases eq
    obtain ⟨q', hq', k'⟩ := l.runs ℓ r hr
    cases hr'.symm.trans hq'
    refine .inr ⟨r', v, hr', vouch_later k' hv, ?_⟩
    have up : tried r' (muAt γ v.pk (N.took (ℓ, n))) = tried r (muAt γ v.pk (N.took (ℓ, n))) + 1 := by
      unfold tried; rw [sp, List.countP_cons_of_pos (by simp [hb, mu.symm])]
    rw [List.count_cons_self, up]
    rcases h.sent ℓ (N.took (ℓ, n)) with z0 | ⟨q, w, hq, hw, le⟩
    · exact Nat.succ_le_succ (z0.trans_le (Nat.zero_le _))
    · cases hr.symm.trans hq
      cases hv.symm.trans hw
      exact Nat.succ_le_succ le
  | _ => exact ⟨h.calm o (calm nofun), l, fun _ m => (calm nofun).1 ▸ m⟩
theorem true_start (K : List (I.PK × I.SK)) : True' γ a ((⟨K, [], fun _ => none, 0, []⟩, []), ⟨fun _ => [], []⟩) :=
  ⟨good_start K, fun _ _ _ _ e => (nomatch e), fun _ _ => .inl rfl⟩
end Nilas.Sent
