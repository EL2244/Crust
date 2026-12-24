import Gyre.Engine.Proof.ProgressVal
import Gyre.Engine.Proof.Invariant
import Gyre.Engine.Proof.Luck
import Gyre.Engine.Proof.Sum
/-! # Single moves and loops over members; the claims Opens and Closes -/
noncomputable section
namespace Gyre.Engine.Progress
open Common Gyre.Circuit Classical Finset Polynomial Witness
variable {p : Setup} {α β : Type} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p} {n : ℕ} {x : Proc p} {M : Members p}

section Acts
variable (A : Acts s n x M)
include A
theorem host_step (mv : Move p) (hn : mv.proc = n)
    (hm : match mv with | .hash _ | .pad _ | .start .. | .deal .. => False | _ => True) :
    host H E ω mv (s, ()) = step gyre H E realHook ω n x (x.task, M) mv s () := answer_step A mv hn hm
theorem host_vote (h : (node gyre H E ω s (x.task, M) x.party x.view).2 = false) :
    host H E ω (.vote n) (s, ()) = pure ([], (s.halt n x).say x.party (x.task, M) .vote, ()) := by
  rw [host_step A _ rfl trivial]
  rcases hn : node gyre H E ω s (x.task, M) x.party x.view with ⟨c, l⟩
  obtain rfl : l = false := by simpa [hn] using h
  simp only [step, hn, Bool.false_eq_true, if_false]; rfl
theorem host_disclose (h1 : (x.party, (x.task, M), .vote) ∈ s.said) (h2 : p.T ≤ s.count (x.task, M) .vote) :
    host H E ω (.disclose n) (s, ()) =
      pure ((List.ofFn (ω.of n)).flatMap List.ofFn, { s with disclosed := (x.party, (x.task, M)) :: s.disclosed }, ()) := by
  rw [host_step A _ rfl trivial]
  simp only [step, h1, h2, and_self, if_true]
variable (h0 : x.halted = false)
include h0
theorem host_sums {v k b} (o) (hn : node gyre H E ω s (x.task, M) x.party x.view = (.sum v k, b)) (ho : o.length = v.length) :
    host H E ω (.sums n o) (s, ()) = pure ([], s.next n x (.sums o), ()) := by
  rw [host_step A _ rfl trivial]
  simp only [step, hn, h0, ho, Bool.false_eq_true, if_false, if_true, State.next]
theorem host_coin {k b} (hn : node gyre H E ω s (x.task, M) x.party x.view = (.coin k, b)) :
    host H E ω (.coin n) (s, ()) = (fun r => ([], s.next n x (.coin r), ())) <$> hashG ((x.task, M), .inr x.view) := by
  rw [host_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false, State.next]
theorem host_vouch {k b} (hn : node gyre H E ω s (x.task, M) x.party x.view = (.echo k, b)) :
    host H E ω (.vouch n) (s, ()) = pure ([], s.say x.party (x.task, M) (.vouch x.view), ()) := by
  rw [host_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false, State.say]
theorem host_pass {k b} (hn : node gyre H E ω s (x.task, M) x.party x.view = (.echo k, b))
    (h1 : (x.party, (x.task, M), .vouch x.view) ∈ s.said) (h2 : p.T ≤ s.count (x.task, M) (.vouch x.view)) :
    host H E ω (.pass n) (s, ()) = pure ([], s.next n x .echoed, ()) := by
  rw [host_step A _ rfl trivial]
  simp only [step, hn, h0, h1, h2, Bool.false_eq_true, if_false, and_self, if_true, State.next]
theorem host_message {k b} (m) (hn : node gyre H E ω s (x.task, M) x.party x.view = (.ask k, b)) :
    host H E ω (.message n m) (s, ()) = pure ([], s.next n x (.message m), ()) := by
  rw [host_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false, State.next]
theorem host_show {v note k b} (hn : node gyre H E ω s (x.task, M) x.party x.view = (.show v note k, b)) :
    host H E ω (.release n) (s, ()) =
      pure (v, (if b then s.mark (x.task, M) x.view note.length else s).say x.party (x.task, M) (.shares x.view v), ()) := by
  rw [host_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  cases b <;> rfl
theorem host_tell {v k} (hn : node gyre H E ω s (x.task, M) x.party x.view = (.tell v k, true)) :
    host H E ω (.release n) (s, ()) =
      pure (v, ((s.next n x .told).mark (x.task, M) x.view 0).say x.party (x.task, M) (.shares x.view v), ()) := by
  rw [host_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false, if_true, State.next, State.mark, State.say]; rfl
theorem host_take {v note k b} (P) (hn : node gyre H E ω s (x.task, M) x.party x.view = (.show v note k, b))
    (hT : Takes s (x.task, M) x.party x.view v P) :
    host H E ω (.take n P) (s, ()) = pure ([], match k (P.map (· 0)) with
      | .store rho t s1 => (s.next n x (.shown (P.map (· 0)))).keep x.party ⟨M, x.view ++ [.shown (P.map (· 0))], rho, t⟩ s1
      | _ => s.next n x (.shown (P.map (· 0))), ()) := by
  rw [host_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false]
  rw [if_pos ⟨hT.length, hT.own, hT.many⟩]
  cases k (P.map (· 0)) <;> simp only [State.next, State.keep, h0]
end Acts

variable (H E ω) in
/-- A program of moves on fixed oracles: its result and the last state. -/
def go (g : Oracle p) (c : Lead p α) (s : State p) : α × State p :=
  let y := val g (c.serve (host H E ω) (s, ())); (y.1, y.2.1)
variable {g : Oracle p}
theorem go_pure (a : α) : go H E ω g (pure a) s = (a, s) := rfl
theorem go_bind (c : Lead p α) (f : α → Lead p β) :
    go H E ω g (c >>= f) s = go H E ω g (f (go H E ω g c s).1) (go H E ω g c s).2 := by
  simp only [go, serve_seq, val_bind]
theorem go_map (f : α → β) (c : Lead p α) : go H E ω g (f <$> c) s = (f (go H E ω g c s).1, (go H E ω g c s).2) := go_bind c _
theorem go_call (mv : Move p) : go H E ω g (call mv) s = ((val g (host H E ω mv (s, ()))).1, (val g (host H E ω mv (s, ()))).2.1) := by
  simp only [go, serve_call]
theorem go_of {mv : Move p} {r s'} (h : host H E ω mv (s, ()) = pure (r, s', ())) : go H E ω g (call mv) s = (r, s') := by
  rw [go_call, h]; rfl
theorem go_hash (y : HashIn p) : go H E ω g (call (.hash y)) s = (List.ofFn (hashVal g y), s) := rfl
theorem each_inv {n : ℕ} (f : Fin n → Lead p β) (I : ℕ → State p → Prop) (Rp : Fin n → β → Prop)
    (h : ∀ i s, I i.val s → I (i.val + 1) (go H E ω g (f i) s).2 ∧ Rp i (go H E ω g (f i) s).1) (s) (h0 : I 0 s) :
    I n (go H E ω g (each n f) s).2 ∧ ∀ i, Rp i ((go H E ω g (each n f) s).1 i) := by
  induction n generalizing I s with
  | zero => exact ⟨h0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := h 0 s h0
    obtain ⟨h3, h4⟩ := ih (fun i => f i.succ) (fun k => I (k + 1)) (fun i => Rp i.succ) (fun i s => h i.succ s) _ h1
    unfold each
    simp only [go_bind, go_pure]
    exact ⟨h3, fun i => Fin.cases h2 h4 i⟩
/-- A loop over the members of J, each of which moves from a j to b j. X is kept. -/
theorem every_spec {s₀ : State p} {J : Finset (Party p)} {a b : Party p → Proc p} {Q : Party p → State p → Prop}
    {Rp : Party p → List Fq → Prop} {X : State p → Prop} (mv : ℕ → Move p) (hb : ∀ j, (b j).party = j)
    (hQ : ∀ j s s', Mono gyre H E ω s s' → Q j s → Q j s')
    (one : ∀ s, ∀ j ∈ J, ∀ n, Mono gyre H E ω s₀ s → X s → (∀ i ∈ J, ∃ m ∈ M i, ∃ y ∈ s.procs[m]?, y = a i ∨ y = b i) → M j = some n →
      s.procs[n]? = some (a j) → let y := go H E ω g (call (mv n)) s
      Mono gyre H E ω s y.2 ∧ X y.2 ∧ Q j y.2 ∧ y.2.procs = s.procs.set n (b j) ∧ Rp j y.1) (h : At M s₀ J a) (hX : X s₀) :
    let y := go H E ω g (every J M mv) s₀
    Mono gyre H E ω s₀ y.2 ∧ X y.2 ∧ Frame M J s₀ y.2 ∧ At M y.2 J b ∧ (∀ j ∈ J, Q j y.2) ∧ ∀ j ∈ J, Rp j (y.1 j) := by
  have key := each_inv (H := H) (E := E) (ω := ω) (g := g) (fun j : Party p => if j ∈ J then call (mv ((M j).getD 0)) else pure [])
    (fun k s => Mono gyre H E ω s₀ s ∧ X s ∧ Frame M {j ∈ J | j.val < k} s₀ s ∧ At M s {j ∈ J | j.val < k} b ∧
      ∀ j ∈ J, j.val < k → Q j s) (fun j r => j ∈ J → Rp j r) (fun i s ⟨m, xs, f, t, q⟩ => ?_) s₀
    ⟨.refl _, hX, ⟨rfl, fun _ _ => rfl⟩, by simp [At], by simp⟩
  · have e : ({j ∈ J | j.val < p.N} : Finset (Party p)) = J := filter_true_of_mem fun j _ => j.isLt
    obtain ⟨⟨m, xs, f, t, q⟩, r⟩ := key
    rw [e] at f t
    exact ⟨m, xs, f, t, fun j hj => q j hj j.isLt, fun j hj => r j hj⟩
  by_cases hi : i ∈ J
  swap
  · have e : ({j ∈ J | j.val < i.val + 1} : Finset (Party p)) = {j ∈ J | j.val < i.val} := filter_congr fun j hj =>
      ⟨fun x => lt_of_le_of_ne (Nat.lt_succ_iff.1 x) fun y => hi (Fin.ext y ▸ hj), fun x => by omega⟩
    rw [if_neg hi, go_pure, e]
    exact ⟨⟨m, xs, f, t, fun j hj x => q j hj (lt_of_le_of_ne (Nat.lt_succ_iff.1 x) fun y => hi (Fin.ext y ▸ hj))⟩, fun x => (hi x).elim⟩
  have old {j} (hj : j ∈ J) (hl : ¬ j.val < i.val) : At M s {j} a := At.frame (s := s₀) (J' := {j ∈ J | j.val < i.val}) (b := a)
    (fun y hy => h y (by rwa [mem_singleton.1 hy])) (fun y hy => h y (mem_filter.1 hy).1) (by simpa using fun _ => not_lt.1 hl) f
  obtain ⟨n, e, hn, -⟩ := old hi (lt_irrefl _) i (mem_singleton_self i)
  obtain ⟨m', x', q', e', r'⟩ := one s i hi n m xs (fun j hj => by
    by_cases hl : j.val < i.val
    · obtain ⟨k, e, hk, -⟩ := t j (mem_filter.2 ⟨hj, hl⟩); exact ⟨k, e, _, hk, .inr rfl⟩
    · obtain ⟨k, e, hk, -⟩ := old hj hl j (mem_singleton_self j); exact ⟨k, e, _, hk, .inl rfl⟩) e hn
  rw [if_pos hi, e, Option.getD_some]
  have f' : Frame M {i} s (go H E ω g (call (mv n)) s).2 := ⟨by simp [e'], fun k hk => by
    rw [e', List.getElem?_set_ne]; intro x; exact hk i (mem_singleton_self i) (x ▸ e)⟩
  refine ⟨⟨m.trans m', x', ⟨f'.1.trans f.1, fun k hk => (f'.2 k fun j hj => hk j (by simp_all)).trans
    (f.2 k fun j hj => hk j (mem_filter.2 ⟨(mem_filter.1 hj).1, by have := (mem_filter.1 hj).2; omega⟩))⟩, fun j hj => ?_,
    fun j hj hl => ?_⟩, fun _ => r'⟩
  · obtain ⟨hj, hl⟩ := mem_filter.1 hj
    by_cases hji : j = i
    · subst hji
      refine ⟨n, e, ?_, hb _⟩
      rw [e', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hn).1]
    · exact t.frame (old hi (lt_irrefl _)) (by simp) f' j (mem_filter.2 ⟨hj, by have := Fin.val_ne_of_ne hji; omega⟩)
  · by_cases hji : j = i
    · exact hji ▸ q'
    · exact hQ j _ _ m' (q j hj (by have := Fin.val_ne_of_ne hji; omega))

theorem sample_mean {Ω γ δ : Type} (l : PMF Ω) (F : Ω → Prog Empty (fun _ => Unit) γ) (f : Ω → γ → δ) (φ : δ → Prop) :
    Env.closed.law ((sample l >>= fun ω => f ω <$> F ω) >>= fun x => pure (φ x)) True =
      mean l fun ω => mean (Env.closed.law (F ω)) fun y => Common.ind (φ (f ω y)) := by
  rw [← mean_ind_true]
  refine (congrArg (mean · Common.ind) (Env.closed.law_map φ _)).trans ?_
  rw [mean_map, Env.law_sample_seq]
  simp only [mean_bind, Env.law_map, mean_map]
theorem outcome_mean (c : Lead p α) (φ : Coins p × α × State p → Prop) :
    Env.closed.law (outcome H E c >>= fun x => pure (φ x)) True = mean (unif (Coins p)) fun ω =>
      mean (Env.closed.law (aside Ask.law (c.serve (host H E ω) (⟨[], [], [], [], []⟩, ())))) fun y => Common.ind (φ (ω, y.1, y.2.1)) :=
  sample_mean (unif (Coins p)) (fun ω => aside Ask.law (c.serve (host H E ω) (⟨[], [], [], [], []⟩, ())))
    (fun ω y => (ω, y.1, y.2.1)) φ
theorem takes (hp : p.Ok) {s : State p} (hr : Reached gyre H E ω s) (hL : ¬ Lucky gyre H E ω s) (sid : Sid p) (W : View p)
    (hc : 2 * p.f + 1 ≤ #{j | ∃ v, (j, sid, .shares W v) ∈ s.said}) : ∃ P, ∀ n, ∀ x ∈ s.procs[n]?, x.task = sid.1 →
      x.members = some sid.2 → x.view = W → ¬ x.halted → (∃ v, (x.party, sid, .shares W v) ∈ s.said) →
      (node gyre H E ω s sid x.party W).1 matches .show .. →
      Leaves (fun y => (y.2.1.procs[n]?).map (·.view) = some (W ++ [.shown (P.map (· 0))])) (host H E ω (.take n P) (s, ())) := by
  have B := (reaches p gyre gyreGood H E ω hp).2 _ hr
  obtain ⟨P, hP⟩ := shares_fit gyreGood hp hr hL sid W
  refine ⟨P, fun n x hx h1 h2 h3 h4 ⟨v, hv⟩ h5 => ?_⟩
  obtain ⟨task, M⟩ := sid
  dsimp only at h1 h2
  subst h1 h3
  have val' {j u} (hu : (j, (x.task, M), Statement.shares x.view u) ∈ s.said) :
      s.valid (x.task, M) (.shares x.view (P.map (·.at j))) j := by
    obtain ⟨z, hz, -⟩ := B.said _ _ _ hu
    obtain ⟨m, hm, -⟩ := member_iff.1 hz
    exact ⟨by rw [hm]; rfl, .inr (hP j u hu ▸ hu)⟩
  obtain ⟨z, -, -, -, hz⟩ := B.said _ _ _ hv
  rcases hn : node gyre H E ω s (x.task, M) x.party x.view with ⟨c, b⟩
  rw [hn] at h5 hz
  cases c <;> simp only [Bool.false_eq_true] at h5
  rename_i u note k
  rw [host_take ⟨hx, h2⟩ (by simpa using h4) P hn ⟨by rw [show u = v from hz.symm, hP _ _ hv, List.length_map], val' hv,
    hc.trans (card_le_card fun j hj => by obtain ⟨u, hu⟩ := (mem_filter.1 hj).2; exact mem_filter.2 ⟨mem_univ _, val' hu⟩)⟩]
  have hl := (List.getElem?_eq_some_iff.1 hx).1
  show Option.map _ _ = _
  cases k (P.map (· 0)) <;> simp [State.next, State.keep, List.getElem?_set_self hl]
theorem outcome_luck (hp : p.Ok) (𝒜 : Adversary p) {qG a : ℕ} (hb : Bounded 𝒜 qG a) (φ : Coins p × (Name p × Bytes × Sig) × State p → Prop)
    (h : ∀ ω y s, Reached gyre H E ω s → φ (ω, y, s) → Lucky gyre H E ω s) :
    Env.closed.Pr (outcome H E 𝒜 >>= fun x => pure (φ x)) ≤ (qG + p.N * a) * luck p := by
  refine le_trans ?_ (luckChance_le (Γ := gyre) (H := H) (E := E) luckBound 𝒜 hp hb)
  refine Env.closed.pr_le_ofReal (Env.pr_nonneg _ _) ?_
  have luck_eq : ENNReal.ofReal (luckChance gyre H E 𝒜) =
      mean (unif (Coins p)) fun ω => mean (Env.closed.law (real gyre H E 𝒜 ω)) fun y => Common.ind (Lucky gyre H E ω y.2.1) := by
    rw [luckChance, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
    simp only [Env.law_map, mean_map]
  rw [luck_eq, outcome_mean]
  refine mean_mono _ fun ω _ => ?_
  rw [show aside Ask.law (𝒜.serve (host H E ω) (⟨[], [], [], [], []⟩, ())) = real gyre H E 𝒜 ω from rfl]
  exact mean_mono _ fun y hy => ind_mono (h ω _ _ (real_reached 𝒜 ω y hy))
attribute [local irreducible] outcome host node in
theorem closes : Closes := fun _ _ _ 𝒜 _ _ hp hb =>
  outcome_luck hp 𝒜 hb _ fun _ _ _ hr ⟨sid, W, hc, h⟩ => by_contra fun hL => h (takes hp hr hL sid W hc)

/-- The program draws nothing, and each of its moves meets o. -/
def Only (o : Move p → Prop) : Lead p α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask x k => o x ∧ ∀ r, Only o (k r)
theorem Only.bind {o} {c : Lead p α} {f : α → Lead p β} (h : Only o c) (h' : ∀ a, Only o (f a)) : Only o (c >>= f) := by
  induction c with
  | ret a => exact h' a
  | draw => exact h.elim
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_each {o : Move p → Prop} {n : ℕ} {f : Fin n → Lead p α} (h : ∀ i, Only o (f i)) : Only o (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun a => (ih fun i => h i.succ).bind fun _ => trivial
theorem only_every {o : Move p → Prop} (J M) {mv : ℕ → Move p} (h : ∀ n, o (mv n)) : Only o (every J M mv) :=
  only_each fun j => by split; exacts [⟨h _, fun _ => trivial⟩, trivial]
theorem Only.noDraw {o} {c : Lead p α} (h : Only o c) : NoDraw c := by
  induction c with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih => exact fun r => ih r (h.2 r)
theorem Only.pure {c : Lead p α} (h : Only (fun mv => ∀ s, ∃ y, host H E ω mv s = pure y) c) (s) :
    ∃ y, c.serve (host H E ω) s = pure y := by
  induction c generalizing s with
  | ret a => exact ⟨_, rfl⟩
  | draw => exact h.elim
  | ask x k ih =>
    obtain ⟨y, hy⟩ := h.1 s
    obtain ⟨z, hz⟩ := ih y.1 (h.2 _) y.2
    refine ⟨z, ?_⟩
    show (host H E ω x s >>= fun y : List Fq × State p × Unit => (k y.1).serve (host H E ω) y.2) = _
    rw [hy]; exact hz
theorem vote_pure (n) (s : State p × Unit) : (∃ y, host H E ω (.vote n) s = pure y) ∧ ∃ y, host H E ω (.disclose n) s = pure y := by
  obtain ⟨s, ⟨⟩⟩ := s
  simp only [host, answer, Move.proc]
  rcases s.procs[n]? with _ | x
  · exact ⟨⟨_, rfl⟩, _, rfl⟩
  · dsimp only
    cases x.members
    · exact ⟨⟨_, rfl⟩, _, rfl⟩
    · exact ⟨⟨_, rfl⟩, _, rfl⟩
theorem opens : Opens := by
  intro p H E ω s sid J hT h
  have K := skel_of_natural (p := p) (H := H) (E := E) natural gyreGood
  obtain ⟨y, hy⟩ := Only.pure (H := H) (E := E) (ω := ω) ((only_every J sid.2 fun n s => (vote_pure n s).1).bind
    fun _ => only_every J sid.2 fun n s => (vote_pure n s).2) (s, ())
  let g : Oracle p := fun | .inl e => e.elim | .inr (.inl _) => 0 | .inr (.inr _) => 0
  have e : y.2.1 = (go H E ω g (every J sid.2 .vote >>= fun _ => every J sid.2 .disclose) s).2 := by simp only [go, hy, val_pure]
  rw [hy]
  show ∀ j ∈ J, (j, sid) ∈ y.2.1.disclosed
  rw [e, go_bind]
  let Here (s : State p) := ∀ j ∈ J, ∃ n ∈ sid.2 j, ∃ x ∈ s.procs[n]?, x.party = j ∧ x.task = sid.1 ∧ x.members = some sid.2 ∧
    (skeleton gyre H E sid x.view).2 = false
  obtain ⟨⟨h1, h2⟩, -⟩ := each_inv (H := H) (E := E) (ω := ω) (g := g) (fun j : Party p => if j ∈ J then call (.vote ((sid.2 j).getD 0)) else pure [])
    (fun k s => Here s ∧ ∀ j ∈ J, j.val < k → (j, sid, .vote) ∈ s.said) (fun _ _ => True) (fun i s ⟨a, b⟩ => by
      refine ⟨?_, trivial⟩
      split
      · rename_i hi
        obtain ⟨n, hn, x, hx, rfl, e1, e2, e3⟩ := a i hi
        obtain ⟨task, M⟩ := sid
        obtain rfl : x.task = task := e1
        rw [Option.mem_def.1 hn, Option.getD_some, go_of (host_vote ⟨hx, e2⟩ (by rw [← K.locked]; exact e3))]
        refine ⟨fun j hj => ?_, fun j hj hl => ?_⟩
        · obtain ⟨m, hm, z, hz, r⟩ := a j hj
          by_cases hmn : n = m
          · subst hmn
            obtain rfl : z = x := Option.some.inj ((Option.mem_def.1 hz).symm.trans hx)
            exact ⟨n, hm, _, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1, r⟩
          · exact ⟨m, hm, z, (List.getElem?_set_ne hmn).trans hz, r⟩
        · by_cases hji : j = x.party
          · exact hji ▸ List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (b j hj (by have := Fin.val_ne_of_ne hji; omega))
      · rename_i hi
        exact ⟨a, fun j hj hl => b j hj (lt_of_le_of_ne (Nat.lt_succ_iff.1 hl) fun y => hi (Fin.ext y ▸ hj))⟩) s
    ⟨fun j hj => by
      obtain ⟨n, hn, x, hx, a, b, c, d⟩ := h j hj
      exact ⟨n, hn, x, hx, a, b, c, (K.locked ω s sid j _).trans d⟩, by simp⟩
  set s₁ := (go H E ω g (every J sid.2 .vote) s).2
  obtain ⟨⟨-, -, h3⟩, -⟩ := each_inv (H := H) (E := E) (ω := ω) (g := g)
    (fun j : Party p => if j ∈ J then call (.disclose ((sid.2 j).getD 0)) else pure [])
    (fun k s => s.procs = s₁.procs ∧ s.said = s₁.said ∧ ∀ j ∈ J, j.val < k → (j, sid) ∈ s.disclosed) (fun _ _ => True)
    (fun i s ⟨a, b, c⟩ => by
      refine ⟨?_, trivial⟩
      split
      · rename_i hi
        obtain ⟨n, hn, x, hx, rfl, e1, e2, -⟩ := h1 i hi
        obtain ⟨task, M⟩ := sid
        obtain rfl : x.task = task := e1
        rw [Option.mem_def.1 hn, Option.getD_some, go_of (host_disclose ⟨a ▸ hx, e2⟩ (b ▸ h2 _ hi x.party.isLt)
          (hT.trans (card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, by
            obtain ⟨m, hm, -⟩ := h1 j hj; rw [Option.mem_def.1 hm]; rfl, .inr (b ▸ h2 j hj j.isLt)⟩)))]
        refine ⟨a, b, fun j hj hl => ?_⟩
        by_cases hji : j = x.party
        · exact hji ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (c j hj (by have := Fin.val_ne_of_ne hji; omega))
      · rename_i hi
        exact ⟨a, b, fun j hj hl => c j hj (lt_of_le_of_ne (Nat.lt_succ_iff.1 hl) fun y => hi (Fin.ext y ▸ hj))⟩) s₁
    ⟨rfl, rfl, by simp⟩
  exact fun j hj => h3 j hj j.isLt
end Gyre.Engine.Progress
