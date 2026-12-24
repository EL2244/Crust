import Aggregate.Statement.Threshold
import Aggregate.Proof.Lazy
import Aggregate.Proof.Extract
import Common.Tools.Law
/-! A threshold forgery holds a fresh pair. -/
noncomputable section
namespace Aggregate.Silent.Proof
open Classical Common Common.Threshold Finset Function Form
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}

theorem mem_signers {o : F.Sub} {k : Γ.PK} (h : k ∈ signers F o) : ∃ e ∈ F.asserts o, e.1 = k := by
  simpa [signers] using h

theorem forged_le (P : Policy F) (M : F.Machine U) (bad : F.Stmt → F.proof.Wit → Prop)
    (h : ∀ T s o w, ¬ bad (F.stmt T s o) w → P.seen o = P.weight o) :
    P.forged M ≤ Form.failure M (fun _ => unif D.Table) bad + advantage M := by
  have top : ∀ f : _ → _ → _ → F.Run U → Prop, onTables M (fun _ => unif D.Table) (fun k T s r => ind (f k T s r)) ≠ ⊤ :=
    fun f => ne_top_of_le_ne_top ENNReal.one_ne_top (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _)
  rw [Policy.forged, chance_eq, failure_eq, advantage_eq, ← ENNReal.toReal_add (top _) (top _), ← onTables_add]
  refine ENNReal.toReal_mono (by rw [onTables_add]; exact ENNReal.add_ne_top.2 ⟨top _, top _⟩) ?_
  simp only [bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw]
  refine wp_mono _ fun keys => ENNReal.tsum_le_tsum fun T => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (wp_mono _ fun r => ?_) _) _
  by_cases hb : bad (F.stmt T s r.sub) r.wit
  · exact (ind_mono fun hr => ⟨hr.1, hb⟩).trans le_self_add
  refine (ind_mono ?_).trans le_add_self
  rintro ⟨h1, h2, h3, h4, h5⟩
  rw [h T s _ _ hb] at h4
  by_contra hn
  refine absurd (h4.trans (sum_le_sum_of_subset fun k hk => mem_filter.2 ⟨h3 hk, fun u hu => ?_⟩)) (not_le.2 h5)
  obtain ⟨e, he, rfl⟩ := mem_signers hk
  by_contra hc
  push Not at hc
  exact hn ⟨u, e, h1, he, hu.symm, hc.1, h2 e he ▸ hc.2⟩

theorem tallied : Tallied F U := by
  intro P M h
  have top : ∀ f : _ → _ → _ → F.Run U → Prop, onTables M (fun _ => unif D.Table) (fun k T s r => ind (f k T s r)) ≠ ⊤ :=
    fun f => ne_top_of_le_ne_top ENNReal.one_ne_top (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _)
  rw [Tally.forged, chance_eq, unextracted, failure_eq, advantage_eq, ← ENNReal.toReal_add (top _) (top _), ← onTables_add]
  refine ENNReal.toReal_mono (by rw [onTables_add]; exact ENNReal.add_ne_top.2 ⟨top _, top _⟩) ?_
  simp only [bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw]
  refine wp_mono _ fun keys => ENNReal.tsum_le_tsum fun T => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (wp_leaves
      (P := fun r => r.accepted → F.admitted T r.view.lists r.sub) (leaves_map _ _ _ fun _ h => h.2) fun r ha => ?_) _) _
  by_cases hb : F.proof.rel (F.stmt T s r.sub) r.wit
  swap
  · exact (ind_mono fun hr => ⟨hr.1, hb⟩).trans le_self_add
  refine (ind_mono ?_).trans le_add_self
  rintro ⟨h1, h2, h4, h5⟩
  by_contra hn
  refine absurd ((h4.trans (h T s _ _ _ (ha h1) hb)).trans (sum_le_sum_of_subset fun k hk =>
    mem_filter.2 ⟨(mem_inter.1 hk).2, fun u hu => ?_⟩)) (not_le.2 h5)
  obtain ⟨e, he, rfl⟩ := mem_signers (mem_inter.1 hk).1
  by_contra hc
  push Not at hc
  exact hn ⟨u, e, h1, he, hu.symm, hc.1, h2 e he ▸ hc.2⟩
/-- A sum over positions with distinct keys is at most the sum over these keys. -/
theorem sum_signed (o : F.Sub) {J : Finset ℕ} (key : ℕ → Γ.PK) {v : ℕ → ℕ} {w : Γ.PK → ℕ} {M : Finset Γ.PK}
    (inj : Set.InjOn key J) (h : ∀ j ∈ J, v j = w (key j) ∧ key j ∈ M ∧ ∃ e ∈ F.asserts o, e.1 = key j) :
    ∑ j ∈ J, v j ≤ ∑ k ∈ signers F o ∩ M, w k := by
  rw [sum_congr rfl fun j hj => (h j hj).1, ← sum_image inj]
  refine sum_le_sum_of_subset fun k hk => ?_
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hk
  exact mem_inter.2 ⟨List.mem_toFinset.2 (List.mem_map.2 (h j hj).2.2), (h j hj).2.1⟩

theorem weighted : Weighted F U := fun P M =>
  ⟨fun h => (forged_le P M (fun _ _ => False) fun _ _ o _ _ => congrFun h o).trans_eq (by
      rw [failure_eq]; simp [onTables, ind, wp_const]),
    fun h => forged_le P M _ fun T s o w hw => h T s o w (not_not.1 hw)⟩

/-- The random oracle of the common library is the oracle with a log. -/
theorem random_eq {St : Type} (S : ProofSystem St) (p : Prog S.In (fun _ => S.Out) Prop) :
    (Env.random fun _ => unif S.Out).Pr p = (wp (p.serve S.oracle fun _ => none) fun r => ind r.1).toReal := by
  have : ∀ T : S.In → Option S.Out, lazy (fun _ => unif S.Out) p T True =
      wp (p.serve S.oracle T) fun r => ind r.1 := by
    induction p with
    | ret a => intro T; simp [lazy, ind, eq_comm]
    | draw μ k ih => intro T; simp only [lazy, PMF.bind_apply, ih, serve_draw, wp_draw]
    | ask x k ih =>
      intro T
      simp only [lazy, serve_ask, wp_bind, ProofSystem.oracle, keeps]
      cases T x with
      | some v => exact ih v T
      | none => simp only [PMF.bind_apply, ih, map_eq, sample_bind, wp_draw, wp_ret]
  rw [Env.Pr, Env.law_random, this]

variable {encode : (ℕ × Finset Γ.PK) × Finset Γ.PK × Bytes → Bytes} {whole : Bool} (keys : Fin U → Γ.PK × Γ.SK)

theorem seize_eq (sign salt) (l : List (Fin U)) (log) (v : F.View U) (f) :
    wp (((seize (pub keys) l).serve (keeps fun _ => unif F.proof.Out) log).serve
      (host (Q := Empty) (R := fun _ => Unit) (fun u => (keys u).2) sign salt) v) f =
    f ((fun i => if i ∈ l then some (keys i) else none, log), { v with corrupt := l.reverse ++ v.corrupt }) := by
  induction l generalizing v f with
  | nil => simp [seize]
  | cons i l ih =>
    simp only [seize, party, bind_eq, pure_eq, ask_bind, ret_bind, serve_ask, keeps, map_eq, serve_bind, serve_call,
      serve_ret, host, wp_bind, wp_ret, ih]
    congr 3
    · funext j
      by_cases h : j = i <;> simp [h]
    · simp

section Logs
variable {P O : Type} {RO : O → Type} {value : PMF P} {accepts : P → F.Sub × F.proof.Pf → Prog O RO Prop}
  (M : Model (signing F U encode whole value accepts))
/-- What ties the reduction's log to the record of the aggregate's game. -/
structure Tied (w : Log (signing F U encode whole value accepts)) (v : F.View U) : Prop where
  corrupt : ∀ i ∈ v.corrupt, w.Corrupt i
  signed : ∀ y ∈ v.signed, ∃ run r o, .step y.1 run (.inl (.sign r)) o [.release ()] ∈ w.events ∧ Given r.share ∧
    y.2 = text encode whole r.share.key r.signers r.msg
  notes : ∀ i run x o n, .step i run x o n ∈ w.events → n = [] ∨ (∃ s, n = [.signature s] ∧ x = .inr s) ∨
    ∃ r, n = [.release ()] ∧ x = .inl (.sign r) ∧ (keys i).1 ∈ r.signers
  once : ∀ i run t t', w.Started i run t → w.Started i run t' → t = t'

variable {keys} in
theorem Tied.step {w : Log (signing F U encode whole value accepts)} {v v' : F.View U} (h : Tied keys w v) {i run x o n}
    (hx : x.isLeft → ∀ t, ¬ w.Started i run t) (h1 : v'.corrupt = v.corrupt)
    (h3 : ∀ y ∈ v'.signed, y ∈ v.signed ∨ ∃ r, y.1 = i ∧ x = .inl (.sign r) ∧ n = [.release ()] ∧ Given r.share ∧
      y.2 = text encode whole r.share.key r.signers r.msg)
    (h4 : n = [] ∨ (∃ s, n = [.signature s] ∧ x = .inr s) ∨
      ∃ r, n = [.release ()] ∧ x = .inl (.sign r) ∧ (keys i).1 ∈ r.signers) :
    Tied keys (w.add (.step i run x o n)) v' := by
  refine ⟨fun j hj => List.mem_cons_of_mem _ (h.corrupt j (h1 ▸ hj)), fun y hy => ?_, ?_, ?_⟩
  · rcases h3 y hy with h5 | ⟨r, rfl, rfl, rfl, h6, h7⟩
    · obtain ⟨a, r, b, h5, h6⟩ := h.signed y h5
      exact ⟨a, r, b, List.mem_cons_of_mem _ h5, h6⟩
    · exact ⟨run, r, o, List.mem_cons_self, h6, h7⟩
  · intro i' run' x' o' n' hm
    rcases List.mem_cons.1 hm with e | e
    · cases e; exact h4
    · exact h.notes _ _ _ _ _ e
  · rintro j a t t' ⟨o₁, n₁, e₁⟩ ⟨o₂, n₂, e₂⟩
    rcases List.mem_cons.1 e₁ with a₁ | a₁ <;> rcases List.mem_cons.1 e₂ with a₂ | a₂
    · cases a₁; cases a₂; rfl
    · cases a₁; exact (hx rfl _ ⟨_, _, a₂⟩).elim
    · cases a₂; exact (hx rfl _ ⟨_, _, a₁⟩).elim
    · exact h.once _ _ _ _ ⟨_, _, a₁⟩ ⟨_, _, a₂⟩

variable {keys} in
theorem Tied.seize {w : Log (signing F U encode whole value accepts)} {v : F.View U} (h : Tied keys w v) (i : Fin U) :
    Tied keys (w.add (.corrupt i)) { v with corrupt := i :: v.corrupt } := by
  have back : ∀ {j run x o n}, Event.step j run x o n ∈ (w.add (.corrupt i)).events → .step j run x o n ∈ w.events :=
    fun e => (List.mem_cons.1 e).resolve_left nofun
  refine ⟨fun j hj => ?_, fun y hy => ?_, fun _ _ _ _ _ e => h.notes _ _ _ _ _ (back e),
    fun _ _ _ _ ⟨_, _, e₁⟩ ⟨_, _, e₂⟩ => h.once _ _ _ _ ⟨_, _, back e₁⟩ ⟨_, _, back e₂⟩⟩
  · rcases List.mem_cons.1 hj with rfl | hj
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.corrupt j hj)
  · obtain ⟨a, r, b, h5, h6⟩ := h.signed y hy
    exact ⟨a, r, b, List.mem_cons_of_mem _ h5, h6⟩

/-- A valid signature that no holding excuses names an honest signer that did not sign. -/
theorem fresh {w : Log (signing F U encode whole value accepts)} {v : F.View U} (h : Tied keys w v)
    (hp : w.pub.1 = pub keys) (f : Forgery (types F U P))
    (he : ∀ i run r o n, .step i run (.inl (.sign r)) o n ∈ w.events →
      text encode whole f.origin.key (signers F f.sig.1) f.msg = text encode whole r.share.key r.signers r.msg →
      (f.origin.key, if whole then signers F f.sig.1 else ∅, f.msg) = (r.share.key, if whole then r.signers else ∅, r.msg))
    (hm : Meets encode whole f.origin.key f.msg f.sig.1) (h4 : w.Born f.origin) (h5 : ¬ M.Trivial w w.Answered true f.origin f.msg (if whole then 4 else 1)) :
    ∃ u, ∃ e ∈ F.asserts f.sig.1, e.1 = pub keys u ∧ u ∉ v.corrupt ∧ (u, e.2) ∉ v.signed := by
  obtain ⟨h1, h2, h3⟩ := hm
  have hg : Given f.origin := by
    rcases h4 with h4 | ⟨c, -, i, -, run, aux, -, x, o, n, e, hn⟩
    · exact h4
    · rcases h.notes _ _ _ _ _ e with rfl | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ <;> simp at hn
  by_contra hn
  push Not at hn
  -- each honest signer answered a request for this holding and message, with these signers if they are signed too
  have did : ∀ c ∈ signers F f.sig.1, M.Honest w f.origin c → ∃ r : Request (types F U P), r.share = f.origin ∧
      r.msg = f.msg ∧ (whole → r.signers = signers F f.sig.1) ∧ w.Answered c r := by
    rintro c hc ⟨⟨i, hi, -⟩, hc'⟩
    obtain ⟨e, hea, rfl⟩ := mem_signers hc
    have hi' : e.1 = pub keys i := by rw [← hp]; exact hi.symm
    have hnc : i ∉ v.corrupt := fun hv => hc' ⟨i, hi, h.corrupt i hv, fun ⟨_, run, x, o, n, e, hn⟩ => by
      rcases h.notes _ _ _ _ _ e with rfl | ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ <;> simp at hn⟩
    obtain ⟨run, r, o, hev, hr, ht⟩ := h.signed _ (hn i e hea hi' hnc)
    have := he _ _ _ _ _ hev ((h3 e hea).symm.trans ht)
    simp only [Prod.mk.injEq] at this
    obtain ⟨k1, k2, k3⟩ := this
    refine ⟨r, ?_, k3.symm, fun hw => by simpa [hw] using k2.symm, (), i, hi, run, ⟨_, _, hev⟩, _, _, _, hev, by simp⟩
    obtain ⟨⟨k, T, P, l⟩, _, _, _⟩ := r
    obtain ⟨⟨k', T', P', l'⟩, _, _⟩ := f
    simp only [Given] at hg hr k1
    cases hg; cases hr; cases k1; rfl
  have enough : ∀ P : Γ.PK → Prop, (∀ c ∈ signers F f.sig.1, M.Honest w f.origin c → P c) → M.Enough w f.origin P := by
    intro P hP
    rw [Given] at hg
    rw [hg] at h1 h2
    refine h2.trans (card_le_card fun c hc => mem_filter.2 ⟨h1 hc, ?_⟩)
    by_cases hh : M.Honest w f.origin c
    · exact .inl (hP c hc hh)
    · exact .inr hh
  cases whole with
  | false => exact h5 (enough _ fun c hc hh => let ⟨r, a, b, _, d⟩ := did c hc hh; ⟨r, ⟨a, b⟩, d⟩)
  | true =>
    have all : ∀ c ∈ signers F f.sig.1, M.Honest w f.origin c →
        w.Answered c ⟨f.origin, signers F f.sig.1, f.msg, ()⟩ := fun c hc hh => by
      obtain ⟨⟨a, b, c', d⟩, rfl, rfl, e, g⟩ := did c hc hh
      cases e rfl
      exact g
    refine h5 ⟨⟨f.origin, signers F f.sig.1, f.msg, ()⟩, ⟨rfl, rfl⟩, enough _ all, all, fun _ c _ hc => ⟨?_, nofun⟩⟩
    obtain ⟨_, i, hi, run, hs, x, o, n, e, hn⟩ := hc
    rcases h.notes _ _ _ _ _ e with rfl | ⟨_, rfl, -⟩ | ⟨r, rfl, rfl, hr⟩
    · simp at hn
    · simp at hn
    · cases h.once _ _ _ _ hs ⟨_, _, e⟩
      have : c = (keys i).1 := hi.symm.trans (congrFun hp i)
      exact this ▸ hr

end Logs

theorem respond_calls {P Q : Type} {R : Q → Type} {o : Q → Bool} {pk} {sign : Bytes → Prog Q R (Option Γ.Sig)}
    (h : ∀ m, (sign m).Calls o 0) (x) : (respond (F := F) (U := U) (P := P) encode whole pk sign x).Calls o 0 := by
  rcases x with (_ | _ | r | _ | _) | s <;> try trivial
  simp only [respond]
  split_ifs
  · exact calls_bind (a := 0) (b := 0) (h _) fun _ => trivial
  · trivial

theorem seize_calls (pk) (l : List (Fin U)) : (seize (F := F) pk l).Calls (·.isRight) 0 := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    simp only [seize, party, bind_eq, ask_bind, ret_bind]
    exact ⟨le_rfl, fun _ => calls_bind (a := 0) (b := 0) ih fun _ => trivial⟩

theorem same {α β : Type} (f : α → β) (a : α) : update f a (f a) = f := update_eq_self _ _

theorem party_sign (salt) (i : Fin U) (m : Bytes) (log) (v : F.View U) {β : Type} (k : Option Γ.Sig → β) (f) :
    wp (((party (.sign i m)).bind fun a => .ret (k a)).serve (behind (keeps fun _ => unif F.proof.Out) (host (Q := Empty) (R := fun _ => Unit)
      (fun u => (keys u).2) (fun u m => Γ.sign (keys u).2 m) salt)) (log, v)) f =
    wp (Γ.sign (keys i).2 m) fun a => f (k a, log, { v with signed := (i, m) :: v.signed }) := by
  show wp (Prog.bind (Prog.bind (Prog.bind (Prog.bind (Γ.sign (keys i).2 m) _) _) _) _) f = _
  simp only [wp_bind]
  rfl

/-- What the relay calls, for any mark that leaves corruptions out. -/
theorem relay_marks (M : Model (scheme F U encode whole)) {o : F.Call U ⊕ F.proof.In → Bool} {mark : Move (scheme F U encode whole) → Bool}
    (h0 : ∀ i, o (.inl (.corrupt i)) = false) (h1 : ∀ x, (o (.inr x)).toNat ≤ (mark (.oracle x)).toNat)
    (h2 : ∀ i m run x, (o (.inl (.sign i m))).toNat ≤ (mark (.step i run x)).toNat) (pk x w) :
    (relay M pk x w).Calls o (mark x).toNat := by
  cases x with
  | oracle x => exact ⟨h1 x, fun _ => trivial⟩
  | step i run x =>
    simp only [relay]
    split_ifs
    · refine calls_bind (b := 0) ?_ fun _ => trivial
      rcases x with (_ | _ | r | _ | _) | s <;> try trivial
      simp only [respond]
      split_ifs
      · exact ⟨h2 .., fun _ => trivial⟩
      · trivial
    · trivial
  | corrupt i =>
    simp only [relay]
    split_ifs
    · exact ⟨by simp [h0], fun _ => trivial⟩
    · trivial
  | ideal c x => exact x.elim

theorem calls_none {Q α : Type} {R : Q → Type} (p : Prog Q R α) : p.Calls (fun _ => false) 0 := by
  induction p with
  | ret a => trivial
  | draw μ k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩

theorem unforgeable : Unforgeable F U := by
  intro encode whole M C A he
  refine ⟨?_, fun n hn pk T s => ?_⟩
  swap
  · refine calls_mono (calls_bind (b := n + 0) (seize_calls pk _) fun st => calls_bind (b := 0)
      (calls_serve (fun x w => ?_) (hn _) _) fun _ => trivial) (by omega)
    cases x with
    | oracle x => exact ⟨le_rfl, fun _ => trivial⟩
    | step i run x =>
      simp only [relay]
      split_ifs
      · refine calls_bind (a := 0) (b := 0) (respond_calls (fun _ => ?_) x) fun _ => trivial
        exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
    | corrupt i =>
      simp only [relay]
      split_ifs
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
    | ideal c x => exact x.elim
  rw [Model.adv, random_eq, advantage_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _)) ?_
  simp only [Model.game, Model.play, onTables, bind_eq, pure_eq, serve_bind, serve_inside, inside_closed, wp_bind,
    wp_ret, sample_bind, serve_draw, wp_draw, serve_ret, Lazy.Proof.unif_prod]
  refine wp_mono _ fun keys => ENNReal.tsum_le_tsum fun T => mul_le_mul_right
    (ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _) _
  simp only [play, Adversary.machine, reduce, bind_eq, pure_eq, wp_bind, wp_ret, serve_bind, serve_ret, oracle_behind,
    seize_eq, Finset.mem_toList]
  rw [serve_serve, serve_serve, serve_serve, wp_bind, wp_bind, wp_bind]
  refine serve_le (Rel := fun (a : Config (scheme F U encode whole) × (F.proof.In → Option F.proof.Out))
      (b : Log (scheme F U encode whole) × (F.proof.In → Option F.proof.Out) × F.View U) =>
      a.1.log = b.1 ∧ a.1.state = keys ∧ a.2 = b.2.1 ∧ a.1.log.pub = (pub keys, T, s) ∧ Tied keys b.1 b.2.2 ∧ b.2.2.lists = [])
    (Bad := fun _ => False) (fun _ _ h => h.elim) ?_ _ (fun _ _ h => h.elim) ?_ _ _
    ⟨rfl, rfl, rfl, rfl, ⟨fun i hi => by simpa [Log.Corrupt] using hi, by simp, by simp, by simp [Log.Started]⟩, rfl⟩
  · rintro x ⟨⟨w, st, z⟩, log⟩ ⟨_, _, v⟩ ⟨rfl, rfl, rfl, hp, ht⟩ g g' - hg
    cases x with
    | oracle c =>
      simp only [behind, Model.answer, relay, map_eq, serve_bind, serve_call, serve_ret, serve_ask, pure_eq,
        ProofSystem.oracle, keeps]
      cases log c with
      | some y => exact hg _ _ _ ⟨rfl, rfl, rfl, hp, ht⟩
      | none =>
        simp only [sample_bind, serve_draw, serve_ret, draw_bind, ret_bind, wp_draw, wp_ret]
        exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right
          (hg _ (_, update log c (some a)) (_, _, _) ⟨rfl, rfl, rfl, hp, ht⟩) _
    | step i run x =>
      simp only [behind, Model.answer, relay]
      split_ifs with hc
      swap
      · exact hg _ _ _ ⟨rfl, rfl, rfl, hp, ht⟩
      have keep : ∀ x' o n st', st' = st → x = x' → (n = [] ∨ ∃ s, n = [.signature s] ∧ x = .inr s) →
          g (some (o, n), ⟨w.add (.step i run x' o n), st', z⟩, log) ≤
            g' (some (o, n), w.add (.step i run x' o n), log, v) := fun _ o n _ hs e hn => e ▸
        hg _ _ _ ⟨rfl, hs, rfl, hp, ht.1.step hc.2.2 rfl (fun _ h => .inl h) (hn.imp_right .inl), ht.2⟩
      have one : ∀ f : Unit → ℝ≥0∞, ∑' b, (pure () : PMF Unit) b * f b = f () := fun f => by
        rw [show (pure () : PMF Unit) = .pure () from rfl]; simp
      simp only [bind_eq, sample_bind, serve_draw, draw_bind, wp_draw, one]
      rcases x with (_ | _ | r | _ | _) | s
      any_goals
        simp only [respond, map_eq, pure_eq, ret_bind, serve_ret, wp_ret]
        first
          | exact keep _ none [] _ (same _ _) rfl (.inl rfl)
          | exact keep _ none _ _ (same _ _) rfl (.inr ⟨_, rfl, rfl⟩)
          | skip
      split_ifs with hr
      swap
      · simp only [ret_bind, serve_ret, wp_ret]
        exact keep _ none [] _ (same _ _) rfl (.inl rfl)
      simp only [serve_bind, serve_inside, serve_ret, ret_bind, inside_closed, wp_bind, wp_ret, bind_assoc']
      refine le_of_le_of_eq ?_ (party_sign st (fun _ => sample (unif F.Salt)) i
        (text encode whole r.share.key r.signers r.msg) log v (·, [Note.release (τ := types F U) ()])
        fun a => g' (some a.1, w.add (.step i run (.inl (.sign r)) a.1.1 a.1.2), a.2)).symm
      refine wp_mono _ fun a => hg _ _ (_, _, _) ⟨rfl, same _ _, rfl, hp, ht.1.step hc.2.2 rfl (fun y hy => ?_)
        (.inr (.inr ⟨r, rfl, rfl, hr.2⟩)), ht.2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .inr ⟨r, rfl, rfl, rfl, hr.1, rfl⟩
      · exact .inl hy
    | corrupt i =>
      simp only [behind, Model.answer, relay]
      split_ifs with hc
      · exact hg _ _ _ ⟨rfl, rfl, rfl, hp, ht.1.seize i, ht.2⟩
      · exact hg _ _ _ ⟨rfl, rfl, rfl, hp, ht⟩
    | ideal c x => exact x.elim
  · rintro f ⟨⟨w, st, z⟩, log⟩ ⟨_, _, v⟩ ⟨rfl, rfl, rfl, hp, ht⟩
    simp only [Model.unanswered, Model.forged, Model.valid, bind_eq, pure_eq, serve_bind, serve_ret, wp_bind, wp_ret]
    rw [show w.pub = _ from hp]
    refine wp_mono _ fun r => ind_mono ?_
    rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h5, -⟩, h6⟩
    obtain ⟨u, e, a, b, c, d⟩ := fresh _ M ht.1 (congrArg Prod.fst hp) f (fun _ _ _ _ _ _ h => he h) h2 h5 (h6 _ .first)
    exact ⟨u, e, ⟨h0, ht.2 ▸ h1⟩, a, b, c, d⟩
end Aggregate.Silent.Proof
