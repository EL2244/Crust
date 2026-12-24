import Sylvanite.Spec.Uc.JkxClaims
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Uc.Jkx
import Sylvanite.Proof.Math.Final.AverageRom
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Spec.Final.Correct
/-! The server of the Fig. 3 protocol fails only if the liveness game is lost at a fixed input, or
if it has a value at one input and none at another of the same length. -/
open ENNReal
namespace Sylvanite.Final.Uc.Jkx
open _root_.Sylvanite.Comp hiding pure
open Model Privacy
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {Leak : Type} (S : Scheme Q R Leak) (lim : ℕ∞) (tag : Bytes) (shown : Bool) {len : ℕ}
  {free : Q → Prop} {α : Type}

/-- The scheme whose generator returns the seed `σ`. -/
noncomputable abbrev seeded (σ : Bytes) : Scheme Q R Leak := { S with seed := PMF.pure σ }

abbrev Both := Parties × S.Servers × S.Clients

noncomputable def low : ∀ q : ((rom Q R).E ⊕ Q) ⊕ Uc.Call free, S.Servers × S.Clients →
    Comp Q R (SumR (SumR (rom Q R).RE R) (Uc.Call.Ans R Leak) q × (S.Servers × S.Clients))
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), s => (·, s) <$> Comp.ask q
  | .inr q, s => parties S lim q s

/-- The protocol and the parties in one handler. -/
noncomputable def joint : ∀ q : ((rom Q R).E ⊕ Q) ⊕ Call free len, Both S →
    Comp Q R (SumR (SumR (rom Q R).RE R) (Call.Ans R Leak) q × Both S)
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), s => (·, s) <$> Comp.ask q
  | .inr (.hash q _), s => (·, s) <$> Comp.ask q
  | .inr (.party .init), (p, a, b) => if p.inited then pure (([], [], []), p, a, b) else
    (fun o => (([], o.1.1, o.1.2.toList.flatMap fun k => [k.1, k.2]), { p with
      inited := true, ref := o.1.2.elim [] Prod.snd, failed := p.failed || o.1.2.isNone }, o.2, b)) <$>
      S.servers (.key none) a
  | .inr (.party (.offline x)), (p, a, b) => if !p.inited then pure (([], [], []), p, a, b) else
    (fun o => ((o.1.2.toList.map .offline, if shown then o.1.1 else [], []),
      { p with failed := p.failed || o.1.2.isNone }, o.2, b)) <$> S.servers (.value 0 tag x.1) a
  | .inr (.party (.eval n _ x)), (p, s) => pure (([], [], []), if p.user n ≠ .idle then p else
      { p with user := Function.update p.user n (.waiting x.1) }, s)
  | .inr (.party (.sndr n)), (p, s) => pure (([], [], []), if !p.inited ∨ p.sender n ≠ .idle then p else
      { p with sender := Function.update p.sender n .waiting }, s)
  | .inr (.adv .compromise), (p, a, b) => if !p.inited then pure (([], [], []), p, a, b) else
    (fun o => (([], [], o.1.toList), p, o.2, b)) <$> S.servers (.corrupt 0) a
  | .inr (.adv (.key n pk)), (p, a, b) =>
    match p.user n with
    | .waiting x => do
      let k ← S.clients lim (.load (.full pk none)) b
      let r ← S.clients lim (.start p.count tag [x]) k.2
      pure ((r.1.2.toList.map fun req => .prefixU n (.inl (k.1.2.getD [], S.reqId req)), k.1.1 ++ r.1.1,
        r.1.2.toList), { p with user := Function.update p.user n (.running p.count), count := p.count + 1 },
        a, r.2)
    | _ => pure (([], [], []), p, a, b)
  | .inr (.adv (.req n req)), (p, a, b) => if p.sender n ≠ .waiting then pure (([], [], []), p, a, b) else
    (fun o => ((o.1.2.toList.map fun _ => .prefixS n (.inl (p.ref, S.reqId req)), o.1.1, o.1.2.toList),
      { p with sender := Function.update p.sender n .done }, o.2, b)) <$> S.servers (.eval 0 tag req) a
  | .inr (.adv (.resp n resp)), (p, a, b) =>
    match p.user n with
    | .running j => (fun o => (((o.1.2.getD []).map (.eval n), o.1.1, []), p, a, o.2)) <$>
        S.clients lim (.finish j resp) b
    | _ => pure (([], [], []), p, a, b)

/-- The input of a direct evaluation that returned nothing. -/
def lost : ∀ q : ((rom Q R).E ⊕ Q) ⊕ Call free len, Bool →
    SumR (SumR (rom Q R).RE R) (Call.Ans R Leak) q → Option (Input len)
  | .inr (.party (.offline x)), b, r => if b ∧ r.1.isEmpty then some x else none
  | _, _, _ => none

noncomputable def noting (q : ((rom Q R).E ⊕ Q) ⊕ Call free len) (s : Both S × Option (Input len)) :
    Comp Q R (SumR (SumR (rom Q R).RE R) (Call.Ans R Leak) q × (Both S × Option (Input len))) :=
  (fun o => (o.1, o.2, (lost q s.1.1.inited o.1).or s.2)) <$> joint S lim tag shown q s.1

/-- Runs everything on the given seed and names that input. -/
noncomputable def pick (Z : Env (rom Q R) free len Leak α) (σ : Bytes) : Comp Q R (Option Bytes) :=
  (fun o => o.2.2.map Subtype.val) <$>
    Z.sim (noting (seeded S σ) lim tag shown) (({}, {}, {}), none)

/-- `A`, given the seed, names an input of the length of `x₀` without a value, though `x₀` has one. -/
noncomputable def misses (x₀ : Bytes) (A : Bytes → Comp Q R (Option Bytes)) : Comp Q R Bool := do
  let σ ← coin S.seed
  let some k := (← S.keyGen σ).2 | pure false
  let some x ← A σ | pure false
  let a ← Prod.snd <$> S.evaluate k.1 tag x₀
  let b ← Prod.snd <$> S.evaluate k.1 tag x
  pure (decide (x.length = x₀.length) && a.isSome && b.isNone)

theorem serve_low (c : Uc.Env (rom Q R) free Leak α) (s) :
    serve (parties S lim) c s = hon (c.sim (low S lim) s) := by
  induction c generalizing s with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)
  | query q k ih =>
    rcases q with (e | q) | q
    · exact e.elim
    · exact congrArg (Comp.query _) (funext fun b => ih b s)
    · rw [sim_query, hon_bind]
      exact congrArg (hon (parties S lim q s) >>= ·) (funext fun o => ih _ _)

theorem ask_low (q : Uc.Call free) (s) :
    (ask (M := rom Q R) q).sim (low S lim) s = parties S lim q s := sim_ask ..

theorem joint_eq (q : ((rom Q R).E ⊕ Q) ⊕ Call free len) (s : Both S) :
    (fun o => (o.1.1, o.1.2, o.2)) <$> (wrapH (protocol S.reqId tag shown) q s.1).sim (low S lim) s.2 =
      joint S lim tag shown q s := by
  obtain ⟨p, a, b⟩ := s
  rcases q with (e | q) | _ | (_ | _ | _ | _) | (_ | n | _ | n) <;>
    simp only [joint, wrapH, protocol] <;> (try exact e.elim) <;> (try rfl)
  case inr.adv.key =>
    rcases p.user n with _ | _ | _ <;> try rfl
    simp only [sim_bind]; erw [ask_low]
    simp only [parties, map_bind, bind_map_left]
    congr 1; funext k; erw [ask_low]
    simp only [parties, bind_map_left]; rfl
  case inr.adv.resp =>
    rcases p.user n with _ | _ | _ <;> try rfl
    rw [sim_map]; erw [ask_low]; simp only [parties, Functor.map_map]
  all_goals
    split
    · rfl
    · rw [sim_map]; erw [ask_low]; simp only [parties, Functor.map_map]

theorem real_under (Z : Env (rom Q R) free len Leak α) :
    real S lim (under S.reqId tag shown Z) = out (unif R) ((fun o => (o.1, o.2.1.failed)) <$>
      Z.sim (joint S lim tag shown) ({}, {}, {})) [] := by
  rw [real, serve_low, ← hon_map, under, wrap_eq, sim_map, sim_sim]
  simp only [Functor.map_map, joint_eq]
  exact (PMF.pure_bind ..).trans (congrArg _ (Model.run_hon ..))

theorem fst_noting (Z : Env (rom Q R) free len Leak α) (s w) :
    (fun o => (o.1, o.2.1)) <$> Z.sim (noting S lim tag shown) (s, w) = Z.sim (joint S lim tag shown) s := by
  induction Z generalizing s w with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s w)
  | query q k ih => simp only [sim_query, noting, map_bind, bind_map_left, ih]

variable {S lim tag shown}

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem servers_key (a : S.Servers) : S.servers (.key none) a = coin S.seed >>= fun σ =>
    (fun o => (([o.1], o.2.map fun k => (k.2, S.ref k.1)), { a with keys := a.keys ++ [o.2] })) <$>
      S.keyGen σ := rfl

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem seeded_clients (σ q b) : (seeded S σ).clients lim q b = S.clients lim q b := by
  rcases q with (_ | _) | ⟨k, _, _⟩ | ⟨j, _⟩ <;> simp only [Scheme.clients]
  · rcases b.keys[k]? with _ | _ | _ <;> rfl
  · rcases b.sessions[j]? with _ | _ | _ <;> rfl

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem seeded_onKey {β} (σ a i) (d : β) (c) : (seeded S σ).onKey a i d c = S.onKey a i d c := by
  unfold Scheme.onKey; rcases a.keys[i]? with _ | _ | _ <;> rfl

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem on_state {H β} {a : S.Servers} {d : β} {c o} (ho : o ∈ ((S.onKey a 0 d c).eval H).support) :
    o.2.keys = a.keys := by
  unfold Scheme.onKey at ho
  split at ho <;> simp only [eval_map, PMF.support_map, pure_def, eval_pure, PMF.mem_support_pure_iff] at ho
  · obtain ⟨_, -, rfl⟩ := ho; rfl
  · rw [ho]

theorem joint_seed (σ) (q : ((rom Q R).E ⊕ Q) ⊕ Call free len) (s : Both S)
    (h : s.1.inited ∨ q ≠ .inr (.party .init)) :
    joint S lim tag shown q s = joint (seeded S σ) lim tag shown q s := by
  rcases q with (e | q) | _ | (_ | _ | _ | _) | (_ | n | _ | n) <;> (try exact e.elim) <;> (try rfl)
  · have := h.resolve_right fun e => e rfl
    simp only [joint, this, if_true]
  all_goals simp only [joint, seeded_clients, Scheme.servers, seeded_onKey]

/-- What one step does to the server's keys and to the flags. -/
theorem joint_step (q : ((rom Q R).E ⊕ Q) ⊕ Call free len) (s : Both S) (H) :
    ∀ o ∈ ((joint S lim tag shown q s).eval H).support,
      (¬ s.1.inited ∧ q = .inr (.party .init) ∧ o.2.1.inited ∧ ∃ σ ∈ S.seed.support, ∃ l k,
        May H (S.keyGen σ) (l, k) ∧ o.2.2.1.keys = s.2.1.keys ++ [k] ∧
        o.2.1.failed = (s.1.failed || k.isNone)) ∨
      (s.1.inited ∨ q ≠ .inr (.party .init)) ∧ o.2.1.inited = s.1.inited ∧
        o.2.2.1.keys = s.2.1.keys ∧ (o.2.1.failed → s.1.failed ∨ (lost q s.1.inited o.1).isSome) ∧
        ∀ x ∈ lost q s.1.inited o.1, ∀ k, s.2.1.keys = [some k] →
          ∃ l, May H (S.evaluate k.1 tag x.1) (l, none) := by
  obtain ⟨p, a, b⟩ := s
  intro o ho
  rcases q with (e | q) | _ | (_ | x | _ | _) | (_ | n | _ | n) <;> (try exact e.elim) <;>
    simp only [joint] at ho <;> (try split at ho) <;>
    simp only [eval_map, eval_bind, PMF.support_map, pure_def, eval_pure, PMF.mem_support_pure_iff,
      PMF.mem_support_bind_iff, Set.mem_image] at ho
  case inr.party.init.isFalse hi =>
    obtain ⟨o, ho, rfl⟩ := ho
    simp only [servers_key, eval_map, eval_bind, eval_coin, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff] at ho
    obtain ⟨σ, hσ, ⟨l, k⟩, hk, rfl⟩ := ho
    exact .inl ⟨hi, rfl, rfl, σ, hσ, l, k, hk, rfl, by cases k <;> rfl⟩
  case inr.party.offline.isFalse hi =>
    obtain ⟨o, ho, rfl⟩ := ho
    have hi : p.inited := by simpa using hi
    refine .inr ⟨.inl hi, rfl, on_state (by simpa only [Scheme.servers] using ho), ?_, fun y hy k hk => ?_⟩
    · cases o.1.2 <;> simp [lost, hi]
    · simp only [Scheme.servers, Scheme.onKey, show a.keys = _ from hk, List.getElem?_cons_zero, eval_map,
        PMF.mem_support_map_iff] at ho
      obtain ⟨_, ⟨⟨l, v⟩, hv, rfl⟩, rfl⟩ := ho
      cases v <;> simp [lost, hi] at hy
      exact ⟨l, hy ▸ hv⟩
  case inr.adv.compromise.isFalse =>
    obtain ⟨o, ho, rfl⟩ := ho
    exact .inr ⟨by simp, rfl, on_state (by simpa only [Scheme.servers] using ho), .inl, by simp [lost]⟩
  case inr.adv.req.isFalse =>
    obtain ⟨o, ho, rfl⟩ := ho
    exact .inr ⟨by simp, rfl, on_state (by simpa only [Scheme.servers] using ho), .inl, by simp [lost]⟩
  case inr.party.init.isTrue hi => subst ho; exact .inr ⟨.inl hi, rfl, rfl, .inl, by simp [lost]⟩
  case inr.party.offline.isTrue hi =>
    subst ho; exact .inr ⟨by simp, rfl, rfl, .inl, by simp [lost, show p.inited = false by simpa using hi]⟩
  all_goals first
    | (subst ho; exact .inr ⟨by simp, rfl, rfl, .inl, by simp [lost]⟩)
    | (obtain ⟨_, -, rfl⟩ := ho; exact .inr ⟨by simp, rfl, rfl, .inl, by simp [lost]⟩)
    | (obtain ⟨_, -, _, -, rfl⟩ := ho; exact .inr ⟨by simp, rfl, rfl, .inl, by simp [lost]⟩)

theorem inited_stays (q : ((rom Q R).E ⊕ Q) ⊕ Call free len) (s : Both S) (H)
    (h : s.1.inited ∨ q = .inr (.party .init)) :
    ∀ o ∈ ((joint S lim tag shown q s).eval H).support, o.2.1.inited := fun o ho => by
  rcases joint_step q s H o ho with e | e
  · exact e.2.2.1
  · rw [e.2.1]; tauto

theorem eval_seed_of (H) (σ) (Z : Env (rom Q R) free len Leak α) (s : Both S) (h : s.1.inited) :
    (Z.sim (joint S lim tag shown) s).eval H = (Z.sim (joint (seeded S σ) lim tag shown) s).eval H := by
  induction Z generalizing s with
  | pure a => rfl
  | sample p k ih => exact congrArg p.bind (funext fun b => ih b s h)
  | query q k ih =>
    simp only [sim_query, eval_bind, ← joint_seed σ q s (.inl h)]
    exact bind_congr_support _ fun o ho => ih _ _ (inited_stays q s H (.inl h) o ho)

theorem eval_seed (H) (Z : Env (rom Q R) free len Leak α) (s : Both S) :
    (Z.sim (joint S lim tag shown) s).eval H =
      S.seed.bind fun σ => (Z.sim (joint (seeded S σ) lim tag shown) s).eval H := by
  induction Z generalizing s with
  | pure a => exact (PMF.bind_const ..).symm
  | sample p k ih => simp only [sim_sample, eval_sample, ih]; exact PMF.bind_comm ..
  | query q k ih =>
    simp only [sim_query, eval_bind]
    by_cases h : s.1.inited ∨ q ≠ .inr (.party .init)
    · simp only [← joint_seed _ q s h, ih]; exact PMF.bind_comm ..
    · obtain ⟨hi, rfl⟩ : ¬ s.1.inited ∧ q = .inr (.party .init) := by simpa using h
      have : (joint (free := free) (len := len) S lim tag shown (.inr (.party .init)) s).eval H =
          S.seed.bind fun σ => (joint (seeded S σ) lim tag shown (.inr (.party .init)) s).eval H := by
        obtain ⟨p, a, b⟩ := s
        simp only [joint, if_neg hi, servers_key, eval_map, eval_bind, eval_coin, PMF.pure_bind,
          PMF.map_bind]
      rw [this, PMF.bind_bind]
      exact congrArg _ (funext fun σ => bind_congr_support _ fun o ho =>
        eval_seed_of H σ _ _ (inited_stays (S := seeded S σ) _ s H (.inr rfl) o ho))

/-- The server holds the key of the seed, and a failure has left its input. -/
def Kept (H : ∀ q, R q) (S : Scheme Q R Leak) (tag : Bytes) (k : S.SK × Bytes)
    (s : Both S × Option (Input len)) : Prop :=
  s.1.2.1.keys = (if s.1.1.inited then [some k] else []) ∧
    (s.1.1.failed → s.2.isSome) ∧ ∀ x ∈ s.2, ∃ l, May H (S.evaluate k.1 tag x.1) (l, none)

theorem kept_step {H σ l k} (hk : Gives H (S.keyGen σ) (l, some k))
    (q : ((rom Q R).E ⊕ Q) ⊕ Call free len) (s) (h : Kept H (seeded S σ) tag k s) :
    ∀ o ∈ ((noting (seeded S σ) lim tag shown q s).eval H).support, Kept H (seeded S σ) tag k o.2 := by
  simp only [noting, eval_map, PMF.support_map]
  rintro _ ⟨o, ho, rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := h
  rcases joint_step q s.1 H o ho with ⟨hi, rfl, hi', τ, hτ, l', k', e, e₁, e₂⟩ | ⟨-, e₀, e₁, e₂, e₃⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hτ
    rw [May, show (seeded S τ).keyGen τ = S.keyGen τ from rfl, hk] at e
    cases (PMF.mem_support_pure_iff ..).1 e
    exact ⟨by simp [e₁, h₁, hi, hi'], by simpa [e₂, lost] using h₂, by simpa [lost] using h₃⟩
  · refine ⟨by simp only [e₀, e₁, h₁], fun hf => ?_, fun x hx => ?_⟩
    · rcases e₂ hf with e | e <;> simp [e, h₂]
    · rcases e : lost q s.1.1.inited o.1 with _ | y <;> simp only [e, Option.none_or, Option.some_or] at hx
      · exact h₃ x hx
      · refine e₃ x (e ▸ hx) k (h₁.trans (if_pos ?_))
        rcases q with _ | _ | (_ | _ | _ | _) | _ <;> simp [lost] at e
        exact e.1.1

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem checked_none {H sk pk x l} (hy : Gives H (S.evaluate sk tag x) (l, none)) :
    Pr ((S.checked sk pk tag [x]).eval H) (· = false) = 1 := by
  refine le_antisymm (Pr_le_one ..) ?_
  rw [← Pr_true (Comp.eval H (S.checked sk pk tag [x]))]
  refine Pr_mono _ fun b hb _ => ?_
  simp only [Scheme.checked, eval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨r, -, hb⟩ := hb
  split at hb
  · simp only [List.mapM_cons, List.mapM_nil, eval_bind, eval_map, hy, PMF.pure_map, PMF.pure_bind,
      pure_def, eval_pure, PMF.mem_support_pure_iff] at hb
    subst hb
    rename_i ys _
    rcases ys with _ | ⟨_, _⟩ <;> simp
  · simpa using hb

theorem failed_le {ok : Bytes → List Bytes → Prop} (x₀ : Input len) (hok : ok tag [x₀.1])
    (hk : ∀ H, ∀ σ ∈ S.seed.support, ∃ k, Gives H (S.keyGen σ) k)
    (hv : ∀ H sk t x, ∃ y, Gives H (S.evaluate sk t x) y) (Z : Env (rom Q R) free len Leak α) :
    Pr (real S lim (under S.reqId tag shown Z)) (·.2 = true) ≤
      Pr (out (unif R) (S.honest ok fun _ _ => pure (tag, [x₀.1])) []) (· = false) +
      Pr (out (unif R) (misses S tag x₀.1 (pick S lim tag shown Z)) []) (· = true) := by
  rw [real_under]
  refine (out_le_add _ (ε := 0) fun F _ => ?_).trans_eq (add_zero _)
  generalize Log.overlay ([] : Log Q R) F = H
  rw [add_zero, eval_map, eval_seed, Scheme.honest, misses, PMF.map_bind, coin_bind, coin_bind, eval_sample,
    eval_sample, pr_bind_ex, pr_bind_ex, pr_bind_ex, ← ex_add]
  refine ex_mono _ fun σ hσ => ?_
  obtain ⟨⟨l, k⟩, e⟩ := hk H σ hσ
  rw [eval_bind, eval_bind, e, PMF.pure_bind, PMF.pure_bind]
  rcases k with _ | ⟨sk, pk⟩
  · exact (Pr_le_one ..).trans (le_add_right (by simp))
  obtain ⟨⟨l₀, _ | y₀⟩, h₀⟩ := hv H sk tag x₀.1
  · refine (Pr_le_one ..).trans (le_add_right ?_)
    simp only [pure_bind, if_pos hok, checked_none h₀, le_refl]
  refine le_add_left ?_
  rw [← fst_noting _ _ _ _ _ _ none]
  simp only [pick, eval_bind, eval_map, Pr_map, PMF.bind_map, pr_eq_ex (Comp.eval ..), pr_bind_ex]
  refine ex_mono _ fun o ho => ?_
  have inv : Kept H (seeded S σ) tag (sk, pk) o.2 := by
    rw [eval_sim] at ho
    exact run_inv _ _ (fun q s h => kept_step e q s h) Z _ ⟨rfl, by simp, by simp⟩ o ho
  split_ifs with hf
  swap; · exact zero_le
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (inv.2.1 hf)
  obtain ⟨l', hl⟩ := inv.2.2 x hx
  obtain ⟨y, hy⟩ := hv H sk tag x.1
  rw [May, show (seeded S σ).evaluate sk tag x.1 = S.evaluate sk tag x.1 from rfl, hy] at hl
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hl
  simp [Function.comp, hx, show eval H _ = _ from h₀, show eval H _ = _ from hy, PMF.pure_map, x.2, x₀.2]

theorem cost_pick {X : S.ClientSim} {cKey cLoad cBlind cEval cFin cVal}
    (hc : S.Costs X cKey cLoad cBlind cEval cFin cVal) {Z : Env (rom Q R) free len Leak α} {n}
    (hZ : Bounded Z n) (σ) : (pick S lim tag shown Z σ).QBound (n.hash + (n.free + cKey +
      cVal * n.offline + (cLoad + cBlind) * n.key + cEval * n.req + cFin * n.resp)) := by
  have h := Cost.add hZ.hash (((((hZ.free.add (hZ.init.smul cKey)).add (hZ.offline.smul cVal)).add
    (hZ.key.smul (cLoad + cBlind))).add (hZ.req.smul cEval)).add (hZ.resp.smul cFin))
  rw [mul_one] at h
  refine (Cost.sim ?_ h _).map _
  have on : ∀ {β} (a : S.Servers) (d : β) {c m}, (∀ sk pk, (c sk pk).QBound m) →
      (S.onKey a 0 d c).QBound m := fun a d c m hc => by
    unfold Scheme.onKey; split; exacts [(hc ..).map _, .pure ..]
  rintro q ⟨⟨p, a, b⟩, w⟩
  refine Cost.map ?_ _
  rcases q with (e | q) | _ | (_ | x | _ | _) | (_ | n | _ | n) <;> (try exact e.elim) <;>
    simp only [joint, seeded_clients, Scheme.servers, seeded_onKey]
  · exact ((Cost.ask ..).map _).mono (by simp)
  · exact ((Cost.ask ..).map _).mono (by simp [Call.wFree, Call.wInit, Call.wOffline, Call.wKey, Call.wReq, Call.wResp])
  · split; · exact .pure ..
    exact ((Cost.bind (Cost.coin _ 0) fun _ => (hc.keyGen _).map _).map _).mono (by simp [Call.wFree, Call.wInit, Call.wOffline, Call.wKey, Call.wReq, Call.wResp])
  · split; · exact .pure ..
    exact ((on _ _ fun _ _ => (hc.evaluate ..).map _).map _).mono (by simp [Call.wFree, Call.wInit, Call.wOffline, Call.wKey, Call.wReq, Call.wResp])
  · exact .pure ..
  · exact .pure ..
  · split; · exact .pure ..
    exact ((on _ _ (m := 0) fun _ _ => .pure ..).map _).mono (by simp)
  · split; swap; · exact .pure ..
    simp only [Scheme.clients]
    refine (Cost.bind (Cost.bind (hc.validate ..) fun _ => .pure _ 0) fun k =>
      Cost.bind (n := cBlind) ?_ fun _ => .pure _ 0).mono (by simp [Call.wFree, Call.wInit, Call.wOffline, Call.wKey, Call.wReq, Call.wResp])
    split; exacts [(Cost.bind (hc.blind ..) fun _ => .pure _ 0), .pure ..]
  · split; · exact .pure ..
    exact ((on _ _ fun _ _ => (hc.blindEval ..).map _).map _).mono (by simp [Call.wFree, Call.wInit, Call.wOffline, Call.wKey, Call.wReq, Call.wResp])
  · split; swap; · exact .pure ..
    refine (Cost.map (n := cFin) ?_ _).mono (by simp [Call.wFree, Call.wInit, Call.wOffline, Call.wKey, Call.wReq, Call.wResp])
    simp only [Scheme.clients]
    split; swap; · exact .pure ..
    split; exacts [.pure .., (Cost.bind (hc.finalize ..) fun _ => .pure _ 0)]

/-- A miss is a zero at a permitted input. -/
theorem misses_le {L : S.Last} {ε} (hz : S.ZeroCore (rom Q R) L ε) {cKey q x₀ A}
    (hc : ∀ σ, (S.keyGen σ).QBound cKey) (hA : ∀ σ, (A σ).QBound q)
    (hk : ∀ H, ∀ σ ∈ S.seed.support, ∃ k, Gives H (S.keyGen σ) k) (hL : ∀ H, S.LastLaws L H)
    (hC : ∀ H, S.Consistent H) (loads : ∀ H, ∀ s ∈ S.seed.support, ∀ l sk pk,
      May H (S.keyGen s) (l, some (sk, pk)) →
      ∃ l' ck, Gives H (S.validate pk (some (S.ref sk))) (l', some ck) ∧ S.cref ck = S.ref sk) :
    Pr (out (unif R) (misses S tag x₀ A) []) (· = true) ≤ ε (cKey + q) 1 1 := by
  let c : Comp Q R (List ((Bytes × Bytes) × List (Bytes × Bytes))) := coin S.seed >>= fun σ =>
    S.keyGen σ >>= fun k => (fun x => k.2.elim [] fun k => x.elim [] fun x =>
      [((k.2, S.ref k.1), [(tag, x)])]) <$> A σ
  refine le_trans ?_ (hz (alone (hon c)) _ 1 1 (Hashes.hon ((Cost.bind (Cost.coin _ 0) fun σ =>
    Cost.bind (hc σ) fun _ => (hA σ).map _).mono (by omega))))
  have k : ∀ (p : Prop) [Decidable p] (c : Comp Q R Bool),
      (if p then hon c else pure true : (rom Q R).Prog Bool) = hon (if p then c else .pure true) :=
    fun p _ c => by split <;> rfl
  simp only [serve_alone, k, bind_map_left, ← hon_bind]
  rw [show (rom Q R).run (hon _) = out (unif _) _ [] from
    (PMF.pure_bind ..).trans (congrArg _ (Model.run_hon ..))]
  refine ro_le_of_eval _ fun H _ => ?_
  simp only [misses, c, coin_bind, sample_bind, bind_assoc, eval_sample, pr_bind_ex]
  refine ex_mono _ fun σ hσ => ?_
  obtain ⟨⟨l, k⟩, e⟩ := hk H σ hσ
  rw [eval_bind, eval_bind, e, PMF.pure_bind, PMF.pure_bind]
  rcases k with _ | ⟨sk, pk⟩
  · simp
  simp only [eval_bind, bind_map_left, pr_bind_ex]
  refine ex_mono _ fun x _ => ?_
  rcases x with _ | x
  · simp
  obtain ⟨o₀, -, -, l₀, p₀, ok₀, a₀, b₀, c₀, -⟩ := (hL H).point sk tag x₀
  obtain ⟨o, -, -, l₁, -, -, a₁, -⟩ := (hL H).point sk tag x
  have m : May H (S.keyGen σ) (l, some (sk, pk)) := by rw [May, e]; simp
  obtain ⟨l', ck, v, r⟩ := loads H σ hσ _ _ _ m
  have fn := hC H σ hσ _ _ _ m tag x
  rw [a₁, PMF.pure_map] at fn
  by_cases hx : x.length = x₀.length ∧ o₀.isSome ∧ o = none
  · obtain ⟨h₁, h₂, rfl⟩ := hx
    refine (Pr_le_one ..).trans (le_of_eq ?_)
    simp [Scheme.undefined, every, show eval H _ = _ from v, r, h₁, show eval H _ = _ from b₀, c₀ h₂, fn,
      PMF.pure_map]
  · refine le_trans (le_of_eq ?_) zero_le
    cases o₀ <;> cases o <;>
      simp_all [show eval H _ = _ from a₀, show eval H _ = _ from a₁, PMF.pure_map]

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem mapLeak_misses {Leak'} (f : Leak → Leak') (x₀ A) :
    misses (S.mapLeak f) tag x₀ A = misses S tag x₀ A := by
  simp only [misses, bind_map_left]
  congr 1; funext s; congr 1; funext ⟨l, o⟩
  cases o <;> rfl

end Sylvanite.Final.Uc.Jkx
