import Ml87.Nilas.Proof.CountDigests
-- A copy of `Nilas.Proof.CountJoins` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A win when Reveals are counted is a win when Answers are counted, or a clash -/
noncomputable section
namespace Nilas.Count
open Common ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.LateSteps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) (a : Rho × Mat)

/-- The logged Reveals of the run's party on the run's vouch whose message has the digest `mu`. -/
def logged (log : List (ℕ × Vouch × Bytes)) (r : Run I.PK P.b) (mu : Bytes) : ℕ :=
  log.countP fun e => e.1 = r.p ∧ r.vouch a = some e.2.1 ∧ muAt γ e.2.1.pk e.2.2 = mu
def BoundTo (r : Run I.PK P.b) (mu : Bytes) (n : ℕ) : Prop := ∃ e β, r.nonces n = some e ∧ e.bound = some β ∧ β.mu = mu
/-- Each nonce that is bound or used up has a logged Reveal of its own. -/
def Paid (log : List (ℕ × Vouch × Bytes)) (r : Run I.PK P.b) : Prop :=
  ∀ mu (B : Finset ℕ), (∀ n ∈ B, BoundTo r mu n) → tried r mu + B.card ≤ logged γ a log r mu
def AllPaid (g : State P I) : Prop := ∀ ℓ r, g.runs ℓ = some r → Paid γ a g.log r
variable {γ a}
theorem logged_later {log} {r r' : Run I.PK P.b} (l : r.Later r') (mu) : logged γ a log r mu ≤ logged γ a log r' mu :=
  List.countP_mono_left fun e _ h => by
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
    refine decide_eq_true ⟨h1.trans l.p.symm, ?_, h3⟩
    unfold Run.vouch at h2 ⊢
    split at h2
    next o t ho ht => rw [l.opened o ho, l.key t ht, l.h]; exact h2
    · cases h2
theorem Paid.cons {log} {r : Run I.PK P.b} (h : Paid γ a log r) (e) : Paid γ a (e :: log) r := fun mu B hB =>
  (h mu B hB).trans (by unfold logged; rw [List.countP_cons]; omega)
/-- A step that binds nothing new, and moves a nonce to the used ones or none. -/
def Quiet (r r' : Run I.PK P.b) : Prop := r.Later r' ∧ (∀ mu n, BoundTo r' mu n → BoundTo r mu n) ∧
  (r'.spent = r.spent ∨ ∃ n e, r.nonces n = some e ∧ r'.nonces n = none ∧ r'.spent = e :: r.spent)
theorem Quiet.refl (r : Run I.PK P.b) : Quiet r r := ⟨.refl r, fun _ _ h => h, .inl rfl⟩
theorem Paid.quiet {log} {r r' : Run I.PK P.b} (h : Paid γ a log r) (q : Quiet r r') : Paid γ a log r' := fun mu B hB => by
  refine le_trans ?_ (logged_later q.1 mu)
  have old : ∀ n ∈ B, BoundTo r mu n := fun n hn => q.2.1 mu n (hB n hn)
  rcases q.2.2 with e | ⟨n, e, hn, hn', e'⟩
  · unfold tried; rw [e]; exact h mu B old
  · unfold tried; rw [e', List.countP_cons]
    split_ifs with c
    · have out : n ∉ B := fun m => by obtain ⟨_, _, x, _⟩ := hB n m; rw [hn'] at x; cases x
      obtain ⟨β, hβ, hm⟩ := Option.map_eq_some_iff.1 (of_decide_eq_true c)
      have := h mu (insert n B) fun k hk => (Finset.mem_insert.1 hk).elim (fun x => x ▸ ⟨e, β, hn, hβ, hm⟩) (old k)
      rw [Finset.card_insert_of_notMem out] at this
      unfold tried at this; omega
    · exact h mu B old
theorem Paid.binds {log} {r r' : Run I.PK P.b} (h : Paid γ a log r) (l : r.Later r') {v msg n} (hv : r'.vouch a = some v)
    (sp : r'.spent = r.spent) (rest : ∀ k ≠ n, r'.nonces k = r.nonces k) (own : ∀ mu, BoundTo r' mu n → muAt γ v.pk msg = mu) :
    Paid γ a ((r.p, v, msg) :: log) r' := fun mu B hB => by
  have base := (h mu (B.erase n) fun k hk => by
    obtain ⟨x, β, h1, h2⟩ := hB k (Finset.mem_of_mem_erase hk)
    exact ⟨x, β, (rest k (Finset.ne_of_mem_erase hk)).symm.trans h1, h2⟩).trans (logged_later l mu)
  unfold logged tried at *
  rw [List.countP_cons, sp]
  by_cases m : n ∈ B
  · rw [Finset.card_erase_of_mem m] at base
    have := Finset.card_pos.2 ⟨n, m⟩
    rw [if_pos (decide_eq_true ⟨l.p.symm, hv, own mu (hB n m)⟩)]
    omega
  · rw [Finset.erase_eq_of_notMem m] at base; omega
theorem AllPaid.put {g : State P I} (h : AllPaid γ a g) {ℓ r'} {log} (more : ∀ r, Paid γ a g.log r → Paid γ a log r)
    (new : Paid γ a log r') {g' : State P I} (e : g'.runs = update g.runs ℓ (some r')) (e' : g'.log = log) : AllPaid γ a g' :=
  fun k q hq => by
    rw [e] at hq; rw [e']
    by_cases c : k = ℓ
    · subst c; rw [update_self] at hq; cases hq; exact new
    · exact more q (h k q ((update_of_ne c ..).symm.trans hq))
theorem paid_onRun {α : Type} {g : State P I} (h : AllPaid γ a g) (ℓ) {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
    (k : ∀ r, Leaves (Keeps P r) (f r)) (q : ∀ r, Leaves (fun x => (∀ mu n, BoundTo x.2 mu n → BoundTo r mu n) ∧
      (x.2.spent = r.spent ∨ ∃ n e, r.nonces n = some e ∧ x.2.nonces n = none ∧ x.2.spent = e :: r.spent)) (f r)) :
    Leaves (fun y => AllPaid γ a y.2) (onRun P I ℓ g f) :=
  (leaves_onRun (X := fun r x => Quiet r x.2) ℓ g fun r => ((k r).and (q r)).mono fun _ x => ⟨x.1.1, x.2⟩).mono fun y hy => by
    rcases hy with rfl | ⟨r, r', er, -, x, e⟩
    · exact h
    · rw [e]; exact h.put (fun _ p => p) ((h ℓ r er).quiet x) rfl rfl
theorem paid_reveal {K} {g : State P I} (h : AllPaid γ a g) (ℓ n salt ds sum ctx M) :
    ∀ y ∈ (Leak.answers γ a K (.reveal ℓ n salt ds sum ctx M) g).support, AllPaid γ a y.2 := by
  intro y hy
  simp only [Leak.answers, host] at hy
  cases er : g.runs ℓ with
  | none => rw [Leak.onRun_none er] at hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact h
  | some r =>
    by_cases c : r.p ∈ g.corrupt
    · rw [Leak.onRun_corrupt er c] at hy; cases (PMF.mem_support_pure_iff ..).1 hy; exact h
    rw [Common.via_bind, Leak.onRun_live er c, fixed_seq, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    cases (PMF.mem_support_pure_iff ..).1 hy
    rw [fixed_map, PMF.mem_support_map_iff] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have same : AllPaid γ a (Leak.stepped g ℓ r.p r []) := h.put (fun _ p => p) (h ℓ r er) rfl rfl
    unfold reveal at hz
    split at hz
    swap
    · cases (PMF.mem_support_pure_iff ..).1 hz; exact same
    next o t e ho ht hn =>
    by_cases c1 : ds.length ≠ P.T
    · rw [if_pos c1] at hz; cases (PMF.mem_support_pure_iff ..).1 hz; exact same
    by_cases c2 : ¬ (e.bound = none ∧ ds[r.place o.S]? = some e.cm)
    · rw [if_neg c1, if_pos c2] at hz; cases (PMF.mem_support_pure_iff ..).1 hz; exact same
    by_cases c3 : P.cap ≤ r.count
    · rw [if_neg c1, if_neg c2, if_pos c3] at hz; cases (PMF.mem_support_pure_iff ..).1 hz; exact same
    by_cases c4 : 255 < ctx.length
    · rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4] at hz; cases (PMF.mem_support_pure_iff ..).1 hz; exact same
    rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4] at hz
    have hz' : z ∈ (PMF.pure (Except.ok e.op, { r with
        nonces := update r.nonces n (some { e with bound := some (Binding.mk (muAt γ (PK.of a t) (formatted ctx M)) salt ds sum
          (γ (.spin o.kid (muAt γ (PK.of a t) (formatted ctx M)) salt ds))) }), count := r.count + 1 })).support := by
      simpa only [fixed_seq, Hop.fixed_eval γ (noDraw_digest _ _), eval_mu, G, fixed_call, PMF.pure_bind, fixed_pure] using hz
    cases (PMF.mem_support_pure_iff ..).1 hz'
    simp only [Leak.stepped, update_self, Option.bind_eq_bind, Option.bind_some, Run.vouch, ho, ht, er, Option.elim]
    refine h.put (fun _ p => p.cons _) ?_ rfl rfl
    refine Paid.binds (n := n) (h ℓ r er) (by exact ⟨rfl, rfl, rfl, rfl, fun _ x => ho.symm.trans x, fun _ x => ht.symm.trans x⟩)
      (by rfl) (by rfl) (fun k c => by exact update_of_ne c ..) fun mu ⟨x, β, h1, h2, h3⟩ => ?_
    cases (update_self ..).symm.trans h1
    rw [← h3, ← Option.some.inj h2]
theorem paid_host {g : State P I} (h : AllPaid γ a g) (x : Move P I) (hx : ∀ ℓ n salt ds sum ctx M, x ≠ .reveal ℓ n salt ds sum ctx M) :
    Leaves (fun y => AllPaid γ a y.2) (host P I a x g) := by
  cases x with
  | point x => exact Hop.leaves_map _ fun _ => h
  | offer p L i =>
    simp only [host]; split
    · refine leaves_ite (fun _ => leaves_seq _ fun s => leaves_seq _ fun op => Leaves.bind
        (P := fun x : Run I.PK P.b × _ => x.1.spent = [] ∧ x.1.nonces = fun _ => none)
        (Nilas.leaves_via (fun _ _ => ⟨rfl, rfl⟩) _) fun x hx => ?_) fun _ => h
      refine h.put (fun _ p => p) (fun mu B hB => ?_) rfl rfl
      have : B = ∅ := Finset.eq_empty_of_forall_notMem fun n m => by
        obtain ⟨_, _, e, _⟩ := hB n m; rw [hx.2] at e; cases e
      simp [this, tried, hx.1]
    · exact h
  | «open» ℓ S ds salt sum τ =>
    refine paid_onRun h ℓ (keeps_open S ds salt sum τ) fun r => ?_
    unfold «open»
    exact leaves_ite (fun _ => (Quiet.refl r).2) fun _ => leaves_ite (fun _ => (Quiet.refl r).2) fun _ =>
      leaves_ite (fun _ => (Quiet.refl r).2) fun _ => leaves_ite (fun _ => (Quiet.refl r).2) fun _ =>
        leaves_seq _ fun _ => leaves_seq _ fun _ => (Quiet.refl r).2
  | commit ℓ =>
    refine leaves_seq _ fun y => leaves_seq _ fun op => paid_onRun h ℓ (keeps_commit y op) fun r => ?_
    unfold commit
    split
    · refine leaves_ite (fun _ => leaves_seq _ fun _ => ⟨fun mu n ⟨e, β, h1, h2, h3⟩ => ?_, .inl rfl⟩) fun _ => (Quiet.refl r).2
      by_cases c : n = r.made
      · subst c; cases (update_self ..).symm.trans h1; cases h2
      · exact ⟨e, β, (update_of_ne c ..).symm.trans h1, h2, h3⟩
    · exact (Quiet.refl r).2
  | finish ℓ ops =>
    refine Leaves.bind (paid_onRun h ℓ (fun r => (keeps_finish ops r).mono fun _ k => k.1) fun r => ?_) fun y hy => ?_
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
    refine paid_onRun h ℓ (keeps_answer n ops) fun r => ?_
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
    simp only [host]; split
    · exact leaves_ite (fun _ => Hop.leaves_map _ fun _ => h) fun _ => h
    · exact h
  | corrupt p => simp only [host]; split <;> exact h
theorem paid_run (n : ℕ) (𝒜 : Leak.Adversary P I) : ∀ x ∈ (fixed γ (Leak.run P I n 𝒜)).support, AllPaid γ x.1 x.2.2.1 := by
  intro x hx
  simp only [Leak.run, fixed_seq, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff] at hx
  obtain ⟨a, -, ks, -, r, hr, rfl⟩ := hx
  rw [Common.via_serve, Split.fixed_serve] at hr
  refine lawWith_inv (h := Leak.above γ a (List.ofFn ks)) (Inv := fun g => AllPaid γ a g.1) (fun x g h y hy => ?_) _
    (fun _ _ e => by cases e) r hr
  rcases x with x | ℓ
  · rw [Leak.above_inl, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    by_cases c : ∃ ℓ n salt ds sum ctx M, x = .reveal ℓ n salt ds sum ctx M
    · obtain ⟨ℓ, n, salt, ds, sum, ctx, M, rfl⟩ := c
      exact paid_reveal h ℓ n salt ds sum ctx M z hz
    · exact fixed_leaves γ (Nilas.leaves_via (paid_host h x fun _ _ _ _ _ _ _ e => c ⟨_, _, _, _, _, _, _, e⟩) _) z hz
  · cases (PMF.mem_support_pure_iff ..).1 hy; exact h
theorem fixed_clashes (out : Output I) (g : Leak.Seen P I) : fixed γ (clashes P I a out g) True =
    ind (∃ e ∈ g.1.log, e.2.1 = vouchOf γ a out ∧ e.2.2 ≠ formatted out.ctx out.M ∧ muAt γ (out.c.pk a) e.2.2 = muF γ a out) := by
  have nd : NoDraw (clashes P I a out g) := by
    unfold clashes
    refine Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (noDraw_digest _ _) fun _ => ?_
    exact Hop.noDraw_bind (noDraw_mapM fun _ => noDraw_digest _ _) fun _ => by exact trivial
  rw [← mean_ind_true, Hop.fixed_eval γ nd, mean_pure]
  refine ind_congr ?_
  simp only [clashes, Hop.eval_bind, eval_mapM, Hop.eval_pure, eval_mu, G, Hop.eval_call, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨e, ⟨m, h⟩, rfl⟩, h3⟩
    have h := of_decide_eq_true h
    exact ⟨e, m, h.1, h.2, h3⟩
  · rintro ⟨e, m, h1, h2, h3⟩
    exact ⟨_, ⟨e, ⟨m, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩, h3⟩
theorem joins_end {out : Output I} {g : Leak.Seen P I} (h : AllPaid γ a g.1) :
    fixed γ (Nilas.wins P I a out (Leak.exposed a g (vouchOf γ a out))) True ≤
      fixed γ (wins P I a out g) True + fixed γ (clashes P I a out g) True := by
  rw [fixed_jwins, fixed_cwins, fixed_clashes]
  by_cases c : ∃ e ∈ g.1.log, e.2.1 = vouchOf γ a out ∧ e.2.2 ≠ formatted out.ctx out.M ∧ muAt γ (out.c.pk a) e.2.2 = muF γ a out
  · rw [ind_pos c]; exact (mean_ind_le_one _ _).trans le_add_self
  refine le_trans (mean_ind_mono _ fun vs _ ⟨T, nd, p, k, hk, hc, hp, few⟩ => ⟨T, nd,
    List.length_pos_iff.1 (Nat.zero_lt_of_lt few), p, k, hk, fun m => hc (List.mem_append_right _ m), hp,
    fun ⟨ℓ, r, hr, rp, rv⟩ => ?_⟩) le_self_add
  obtain ⟨j, nl, q, hq, qp, qv⟩ : ∃ j ∉ g.2, ∃ q, g.1.runs j = some q ∧ q.p = p ∧ q.vouch a = some (vouchOf γ a out) := by
    by_contra no
    have all (k r') (e : g.1.runs k = some r') (ep : r'.p = p) (ev : r'.vouch a = some (vouchOf γ a out)) : k ∈ g.2 :=
      not_not.1 fun m => no ⟨k, m, r', e, ep, ev⟩
    refine hc (List.mem_append_left _ (List.mem_filterMap.2 ⟨ℓ, all ℓ r hr rp rv, ?_⟩))
    rw [hr, Option.filter_some, if_pos (decide_eq_true ⟨rv, fun k r' e ep => all k r' e (ep.trans rp)⟩), Option.map_some, rp]
  refine ⟨j, nl, q, hq, qp, qv, lt_of_le_of_lt ((h j q hq _ ∅ nofun).trans ?_) few⟩
  refine List.countP_mono_left fun e he x => ?_
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true x
  have ev : e.2.1 = vouchOf γ a out := Option.some.inj (h2.symm.trans qv)
  have em : e.2.2 = formatted out.ctx out.M := not_not.1 fun ne => c ⟨e, he, ev, ne, by rw [ev] at h3; exact h3⟩
  exact beq_iff_eq.2 (Prod.ext (h1.trans qp) (Prod.ext ev em))
theorem joins_all : Joins := fun P I n 𝒜 => by
  let q : Bool → Code I.PK P.b Prop := fun b => Late.gameOf P I (if b then wins P I else clashes P I) n 𝒜
  have := le_sum_of_fixed Point.law Finset.univ (Leak.gameOf P I (Nilas.wins P I) n 𝒜) q fun γ => by
    simp only [Fintype.sum_bool, q, if_true, Bool.false_eq_true, if_false]
    rw [Leak.fixed_gameOf, Leak.fixed_gameOfL, Leak.fixed_gameOfL, ← mean_add]
    exact mean_mono _ fun x hx => joins_end (paid_run n 𝒜 x hx)
  simp only [Fintype.sum_bool, q, if_true, Bool.false_eq_true, if_false] at this
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) this).trans_eq
    (ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
end Nilas.Count
