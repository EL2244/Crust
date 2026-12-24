import Refine.QuorumLock.Statement.Game
import Refine.QuorumLock.Proof.Quorum
import Refine.QuorumLock.Proof.Hash
import Common.Tools.Law
import Common.Tools.Calls
import Common.Tools.StatDistBind
/-! # The game on the code is the model's game behind the reduction -/
namespace Refine.QuorumLock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Function Polynomial Rust
open quorum_lock (Params Ext)
open quorum_lock.share (Share)
open _root_.QuorumLock hiding Params Vote
open scoped Classical

/-- Two hosts that answer unmarked calls alike from related states, on a common draw, give one law of results to a program
that makes no marked call. -/
theorem lawWith_related {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (Rel : σ → τ → Prop) (o : Q → Bool) (hh : ∀ x, o x = false → ∀ s t, Rel s t → ∃ (β : Type) (μ : PMF β) (f : β → R x × σ) (g : β → R x × τ),
      h x s = μ.map f ∧ h' x t = μ.map g ∧ ∀ b, (f b).1 = (g b).1 ∧ Rel (f b).2 (g b).2) (p : Prog Q R α) :
    p.Calls o 0 → ∀ s t, Rel s t → (lawWith h p s).map Prod.fst = (lawWith h' p t).map Prod.fst := by
  induction p with
  | ret a => intros; simp only [lawWith, PMF.pure_map]
  | draw l k ih => intro c s t r; simp only [lawWith, PMF.map_bind, fun b => ih b (c b) s t r]
  | ask x k ih =>
    intro c s t r
    obtain ⟨β, μ, f, g, e1, e2, e3⟩ := hh x (Bool.toNat_eq_zero.1 (Nat.le_zero.1 c.1)) s t r
    simp only [lawWith, e1, e2, PMF.bind_map, PMF.map_bind]
    refine congrArg μ.bind (funext fun b => ?_)
    simp only [comp_apply, ← (e3 b).1]
    exact ih _ (Nat.zero_sub _ ▸ c.2 _) _ _ (e3 b).2

/-- The union bound on the chance that some value of a uniform function falls in a set. -/
theorem some_in {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] [Fintype (ι → β)] (Z : Set β) :
    (unif (ι → β)).toOuterMeasure {σ | ∃ i, σ i ∈ Z} ≤ Fintype.card ι * (Z.ncard / Fintype.card β) := by
  have one (i : ι) : mean (unif (ι → β)) (fun σ => ind (σ i ∈ Z)) ≤ Z.ncard / Fintype.card β := by
    have := mean_unif_congr (Equiv.funSplitAt i β) fun x => ind (x.1 ∈ Z)
    rw [mean_unif_prod] at this
    simp only [mean_const] at this
    exact this.le.trans (mean_unif_set Z _ Z.toFinite.cast_ncard_eq.ge)
  have := (mean_ind_exists_le Finset.univ (unif (ι → β)) fun i σ => σ i ∈ Z).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => one i)
  simpa only [Finset.mem_univ, true_and, mean_ind, nsmul_eq_mul, Finset.card_univ] using this

theorem chunks_ext {α : Type} {a b : List α} {k n : ℕ} (ha : a.length = k * n) (hb : b.length = k * n)
    (h : ∀ j < n, (a.drop (j * k)).take k = (b.drop (j * k)).take k) : a = b := by
  refine List.ext_getElem? fun m => ?_
  by_cases c : m < k * n
  · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at c)
    simpa only [List.getElem?_take, Nat.mod_lt _ hk, if_true, List.getElem?_drop, Nat.div_add_mod'] using
      congrArg (·[m % k]?) (h (m / k) (Nat.div_lt_of_lt_mul c))
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem poly_coeff {F : Type} [Field F] (U : F) (l : List Elem) {e : ℕ} (he : e < l.length) :
    (poly U l).coeff e = elem U l[e]! := by
  simp [poly, finsetSum_coeff, coeff_C_mul_X_pow, he]

variable {P : _root_.QuorumLock.Params}

/-- One string at most shows a vote with its tags. -/
theorem Shows.unique {U : P.F} {R : Reading P} {p : Params} {b b' M t} (hU : Root U) (v : Valid p)
    (hn : Set.range R.index = Set.Iio p.n.val) (h : Shows U R p b M t) (h' : Shows U R p b' M t) : b = b' := by
  obtain ⟨x, ⟨a1, a2, -, a3⟩, a4, a5, a6, a7, a8⟩ := h
  obtain ⟨y, ⟨b1, b2, -, b3⟩, b4, b5, b6, b7, b8⟩ := h'
  have := v.most; have := v.f_lt
  have same : poly U x.row.val = poly U y.row.val :=
    eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin p.n.val => (pt i.val : P.F))
      (fun i j h => Fin.ext (hU.pt_inj (by omega) (by omega) h)) (fun _ => (a5 _).trans (b5 _).symm) (by
        have := poly_degree (U := U) a1.1; have := poly_degree (U := U) b1.1
        rw [Fintype.card_fin]; omega)
  have row : x.row.val = y.row.val := List.ext_getElem (a1.1.trans b1.1.symm) fun e h1 h2 =>
    elem_inj hU (a1.2 _ (List.getElem_mem _)) (b1.2 _ (List.getElem_mem _)) (by
      have := congrArg (·.coeff e) same
      simpa only [poly_coeff U _ h1, poly_coeff U _ h2, getElem!_pos, h1, h2] using this)
  have tags : x.tags.val = y.tags.val := chunks_ext a2 b2 fun j hj => by
    obtain ⟨i, rfl⟩ : j ∈ Set.range R.index := hn ▸ hj
    exact (a8 i).trans (b8 i).symm
  exact bytes_injective (by rw [a3, b3, a4, b4, a6, b6, a7, b7, row, tags])

theorem value_ok {α : Type} (a : α) : value (ok a) = some a := by
  have h : ∃ b, (ok a : Result α) = ok b := ⟨a, rfl⟩
  rw [value, dif_pos h, ← Result.ok_injective h.choose_spec]

variable {S : Stage P}

theorem Stage.Good.index_lt (G : S.Good) (j : P.Party) : S.R.index j < S.p.n.val :=
  (G.parties ▸ Set.mem_range_self j : S.R.index j ∈ Set.Iio _)

theorem Stage.Good.dealt (G : S.Good) (w : World P) (s : P.Slot) (Φ : Polys P) (i : P.Honest) : ∃ share, S.dealt w s Φ i = some share ∧
    share.params = S.p ∧ share.instance = S.R.inst s ∧ share.index.val = S.R.index i ∧ Holds S.U share Φ := by
  obtain ⟨l, e, h1, h2⟩ := spec_imp_exists (@deal_refines' P.F _ S.U
    { S.X w with hash_coefficients := fun _ _ _ => ok (S.words Φ) } _ _ _ S.p (S.R.inst s) (.repeat _ 0#u8) _ G.root G.sized
    (fun _ _ => rfl) (G.words Φ).1)
  have hi := List.getElem?_eq_getElem ((G.index_lt i).trans_eq h1.symm)
  refine ⟨_, by rw [Stage.dealt, e, value_ok]; exact hi, ?_⟩
  simpa only [← (G.words Φ).2] using h2 _ _ hi

/-- The lock on a dealt share, under a seed that is not zero, sends the string that shows the model's answers. -/
theorem Stage.Good.locked (G : S.Good) {w : World P} {st : State P} {s Φ} {i : P.Honest} {m payload : Slice U8} {x}
    (h : S.R.Fills S.p x payload.val) (named : (S.R.names (S.digest (S.R.inst s) m.val)).1 = s) (hφ : w.φ = 0) (hψ : st.ψ s = some (asFunctions Φ)) (hv : st.voted s i = none)
    (nz : ∃ y ∈ (S.R.seed (w.seed i)).val, y ≠ 0#u8) :
    let r := w.step st (.lock s i (S.R.names (S.digest (S.R.inst s) m.val)).2 x)
    ∃ b M, (S.dealt w s Φ i).bind (S.locked w i m payload) = some b ∧ r.1.vote = some M ∧
      Shows S.U S.R S.p b M fun j => (w.step r.2 (.tag s i j)).1.out := by
  obtain ⟨share, e, h1, h2, h3, h4⟩ := G.dealt w s Φ i
  obtain ⟨H, a1, a2, a3⟩ := G.reads w
  obtain ⟨_, e', b, M, rfl, b1, b2⟩ := spec_imp_exists (@lock_is_step' P S.U (S.X w) H S.R w st Φ s i _ x share m payload G.root
    (h1 ▸ a1) h4 h2 h3 (h1 ▸ G.index_lt) (h1 ▸ h) hφ hψ hv nz (Prod.ext (a2 ▸ named) rfl) (h1 ▸ a3 _))
  rw [a2] at b1 b2
  exact ⟨b.val, M, by rw [e, Option.bind_some, Stage.locked, e', value_ok], b1, h1 ▸ b2⟩

abbrev Held (P : _root_.QuorumLock.Params) := P.Slot → Option (P.Honest → Option Share)
/-- The hosts of the two games, on their states as products. -/
noncomputable def model (x : DealtQuery P) (t : World P × State P) : PMF (Answer P × World P × State P) := (realDealt P).answer x t
noncomputable def code (S : Stage P) (x : Ask S) (c : World P × Held P) : PMF (Reply P × World P × Held P) := (played S).answer x c

theorem model_step {q : Query P} (h : ∀ s ψ, q ≠ .deal s ψ) (w : World P) (st : State P) :
    model (.inl q) (w, st) = .pure ((w.step st q).1, w, (w.step st q).2) := by
  cases q <;> first | rfl | exact absurd rfl (h _ _)

theorem tags_law (w : World P) (st : State P) (s i) : ∀ (n : ℕ) (j : Fin n → P.Party),
    lawWith (R := fun _ => Answer P) model (each n fun k => call (.inl (.tag s i (j k)))) (w, st) =
      .pure (fun k => (w.step st (.tag s i (j k))).1, w, st)
  | 0, _ => congrArg (fun f => PMF.pure (f, w, st)) (funext fun k => k.elim0)
  | n + 1, j => by
    have keep : (w.step st (.tag s i (j 0))).2 = st := by simp only [World.step]; split <;> rfl
    rw [each, lawWith_call_seq, model_step (by simp), PMF.pure_bind]
    dsimp only
    rw [keep, lawWith_seq, tags_law w st s i n, PMF.pure_bind]
    exact congrArg (fun f => PMF.pure (f, w, st)) (funext fun k => Fin.cases rfl (fun _ => rfl) k)

/-- The shares that are left are those of the parties that have not voted. -/
def Tracks (S : Stage P) (L : World P → Prop) (c : World P × Held P) (t : World P × State P) : Prop :=
  c.1 = t.1 ∧ (t.1.φ = 0 ∧ L t.1) ∧ ∀ s, (c.2 s = none ∧ t.2.ψ s = none ∧ ∀ i, t.2.voted s i = none) ∨
    ∃ Φ, t.2.ψ s = some (asFunctions Φ) ∧ c.2 s = some fun i => if t.2.voted s i = none then S.dealt t.1 s Φ i else none

theorem steps (G : S.Good) (L : World P → Prop) (q : Ask S)
    (live : q.isMult → ∀ w, L w → ∀ i, ∃ y ∈ (S.R.seed (w.seed i)).val, y ≠ 0#u8) (c t) (r : Tracks S L c t) :
    ∃ (β : Type) (μ : PMF β) (f : β → Reply P × _) (g : β → Reply P × _), code S q c = μ.map f ∧
      lawWith (R := fun _ => Answer P) model (toModel S q) t = μ.map g ∧ ∀ b, (f b).1 = (g b).1 ∧ Tracks S L (f b).2 (g b).2 := by
  obtain ⟨w, held⟩ := c
  obtain ⟨w', st⟩ := t
  obtain ⟨rfl, hφ, r⟩ : w = w' ∧ _ := r
  dsimp only at hφ r
  cases q with
  | hash q h =>
    refine ⟨Unit, .pure (), fun _ => (((w.step {} q).1, none), w, held), fun _ => (((w.step {} q).1, none), w, st),
      by rw [PMF.pure_map]; rfl, ?_, fun _ => ⟨rfl, rfl, hφ, r⟩⟩
    rw [toModel, lawWith_map, lawWith_call, PMF.pure_map]
    rcases h with h | ⟨s, g, rfl⟩
    · cases q <;> first | cases h; done | (rw [model_step (by simp), PMF.pure_map]; rfl)
    · rw [model_step (by simp), PMF.pure_map]; rfl
  | deal s Ψ =>
    rw [toModel, lawWith_map, lawWith_call]
    rcases r s with ⟨a1, a2, a3⟩ | ⟨Φ, a1, a2⟩
    · refine ⟨_, unif {Φ : Polys P // Same Ψ Φ}, fun Φ => (({}, none), w, update held s (some (S.dealt w s Φ.1))),
        fun Φ => (({}, none), w, { st with ψ := update st.ψ s (some (asFunctions Φ.1)) }), if_pos a1, ?_, fun Φ => ⟨rfl, rfl, hφ, fun s' => ?_⟩⟩
      · rw [show model (.inr (s, Ψ)) (w, st) = _ from if_pos a2, PMF.map_comp]; rfl
      · by_cases c : s' = s
        · subst c
          exact .inr ⟨Φ.1, update_self .., by simp [a3]⟩
        · simpa only [update_of_ne c] using r s'
    · refine ⟨Unit, .pure (), fun _ => (({}, none), w, held), fun _ => (({}, none), w, st), ?_, ?_, fun _ => ⟨rfl, rfl, hφ, r⟩⟩
      · rw [PMF.pure_map]; exact if_neg (by simp [a2])
      · rw [show model (.inr (s, Ψ)) (w, st) = _ from if_neg (by simp [a1]), PMF.pure_map, PMF.pure_map]
  | lock s i m payload x h named =>
    let z := w.step st (.lock s i (S.R.names (S.digest (S.R.inst s) m.val)).2 x)
    refine ⟨Unit, .pure (), fun _ => (({}, ((held s).bind (· i)).bind (S.locked w i m payload)), w,
      update held s ((held s).map (update · i none))), fun _ => (({}, z.1.vote.map fun M => Classical.epsilon fun b =>
        Shows S.U S.R S.p b M fun j => (w.step z.2 (.tag s i j)).1.out), w, z.2), by rw [PMF.pure_map]; rfl, ?_, fun _ => ?_⟩
    · rw [toModel, lawWith_call_seq, model_step (by simp), PMF.pure_bind]
      dsimp only
      rw [lawWith_seq, tags_law, PMF.pure_bind, PMF.pure_map]
      simp only [Equiv.symm_apply_apply]
      rfl
    dsimp only
    rcases r s with ⟨a1, a2, a3⟩ | ⟨Φ, a1, a2⟩
    · have : z = ({}, st) := by simp only [z, World.step, a2]
      rw [this, show (held s).map (update · i none) = held s by rw [a1]; rfl, update_eq_self, a1]
      exact ⟨rfl, rfl, hφ, r⟩
    cases hv : st.voted s i with
    | some v =>
      have : z = ({}, st) := by simp only [z, World.step, a1, hv]
      rw [this, show (held s).map (update · i none) = held s by rw [a2]; simp [hv], update_eq_self, a2]
      exact ⟨by simp [hv], rfl, hφ, r⟩
    | none =>
      obtain ⟨b, M, b1, b2, b3⟩ := G.locked h named hφ.1 a1 hv (live rfl w hφ.2 i)
      refine ⟨?_, rfl, hφ, fun s' => ?_⟩
      · simp only [a2, Option.bind_some, if_pos hv, b1, z, b2, Option.map_some]
        exact congrArg (fun b => (({} : Answer P), some b)) (b3.unique G.root G.sized.1 G.parties
          (Classical.epsilon_spec (p := fun b => Shows S.U S.R S.p b M _) ⟨b, b3⟩))
      · simp only [z, World.step, a1, hv]
        by_cases c : s' = s
        · subst c
          refine .inr ⟨Φ, a1, ?_⟩
          rw [update_self, update_self, a2, Option.map_some]
          refine congrArg some (funext fun j => ?_)
          by_cases d : j = i
          · subst d; simp
          · simp only [update_of_ne d]
        · simpa only [update_of_ne c] using r s'

/-- The two games differ by at most the chance of a set of seeds, if seeds outside it are not zero or no lock is asked. -/
theorem near (G : S.Good) (A : Prog (Ask S) (fun _ => Reply P) Prop) (B : Set (P.Honest → P.Seed)) (o : Ask S → Bool)
    (hA : A.Calls o 0) (live : ∀ q, o q = false → q.isMult → ∀ σ ∉ B, ∀ i, ∃ y ∈ (S.R.seed (σ i)).val, y ≠ 0#u8) :
    |(played S).Pr A - (realDealt P).Pr (A.via (toModel S))| ≤ ((unif _).toOuterMeasure B).toReal := by
  refine (abs_apply_sub_le _ _ True).trans ?_
  change statDist (PMF.bind (PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.pure _)
      (fun c => (lawWith (code S) A c).map Prod.fst))
    (PMF.bind (PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.pure _)
      fun t => (lawWith (R := fun _ => Answer P) model (A.via (toModel S)) t).map Prod.fst) ≤ _
  simp only [PMF.bind_bind, PMF.pure_bind, lawWith_via]
  iterate 2 refine statDist_bind_right _ fun _ _ => ?_
  exact statDist_bind_of_bad _ B fun σ _ good => lawWith_related (Tracks S (·.seed ∉ B)) o
    (fun q hq => steps G _ q fun m w hw => live q hq m _ hw) A hA _ _ ⟨rfl, ⟨rfl, good⟩, fun _ => .inl ⟨rfl, rfl, fun _ => rfl⟩⟩

theorem no_lock (G : S.Good) (A : Prog (Ask S) (fun _ => Reply P) Prop) (hA : A.Calls (Ask.isMult S) 0) :
    (played S).Pr A = (realDealt P).Pr (A.via (toModel S)) := by
  simpa [sub_eq_zero] using near G A ∅ _ hA fun q a b => absurd (a.symm.trans b) (by simp)

theorem near_erased (G : S.Good) (A : Prog (Ask S) (fun _ => Reply P) Prop) :
    |(played S).Pr A - (realDealt P).Pr (A.via (toModel S))| ≤ S.erased := by
  let Z := {σ | ∀ y ∈ (S.R.seed σ).val, y = 0#u8}
  refine (near G A {σ | ∃ i, σ i ∈ Z} _ (Prog.Calls.none A 0) fun _ _ _ σ good i => ?_).trans ?_
  · by_contra c
    exact good ⟨i, fun y m => by_contra fun ne => c ⟨y, m, ne⟩⟩
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (by simp))) (some_in Z)).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Fintype.card_subtype_le _)) (by positivity)

theorem model_hides (A : Prog (Ask S) (fun _ => Reply P) Prop) (Qh Qm : ℕ) (v : P.Valid) (h1 : A.Calls (Ask.isHash S) Qh)
    (h2 : A.Calls (Ask.isMult S) Qm) :
    |(realDealt P).Pr (A.via (toModel S)) - (idealDealt P).Pr (A.via (toModel S))| ≤ loss P Qh Qm := by
  have calls : ∀ (o : Query P → Bool) (o' : Ask S → Bool), (∀ q h, o' (.hash q h) = o q) → (∀ s i j, o (.tag s i j) = false) →
      (∀ s i g x m y h h', o' (.lock s i m y x h h') = o (.lock s i g x)) → ∀ n, A.Calls o' n →
      (A.via (toModel S)).Calls (Sum.elim o fun _ => false) n := fun o o' e1 e2 e3 n h => by
    refine Nat.one_mul n ▸ Prog.Calls.via (fun q => ?_) h
    rw [Nat.one_mul]
    cases q with
    | hash q _ => rw [e1]; exact (Prog.Calls.call _).map
    | deal => exact (Prog.Calls.call_zero rfl _).map
    | lock =>
      rw [e3, toModel]
      refine (Prog.Calls.call _).bind (b := 0) fun _ => ?_
      refine Prog.Calls.bind_le (Prog.Calls.each (a := 0) fun _ => .call_zero (by exact e2 ..) 0) (fun _ => .pure _ 0) (by simp)
  exact lock_hides_dealt P _ Qh Qm v
    (calls _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl) _ h1)
    (calls _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl) _ h2)

theorem code_hides' : CodeHides := fun _ _ A G => ⟨near_erased G A, fun Qh Qm v h1 h2 =>
  (abs_sub_le _ _ _).trans ((add_le_add (near_erased G A) (model_hides A Qh Qm v h1 h2)).trans (add_comm _ _).le)⟩

theorem same_iff (Ψ Δ : Polys P) : Same Ψ (Ψ + Δ) ↔ Same 0 Δ := by
  simp [Same, evalAt, add_mul, Finset.sum_add_distrib]

theorem dealer_draws' : DealerDraws := by
  refine ⟨fun P => ?_, fun F _ U K T f Φ hU onto => ?_⟩
  · have shift : ∀ Ψ : Polys P, (unif {Φ : Polys P // Same Ψ Φ}).map (·.1) =
        (unif {Δ : Polys P // Same 0 Δ}).map fun Δ => Δ.1 + Ψ := fun Ψ => by
      rw [← unif_map_equiv ((Equiv.addLeft Ψ).subtypeEquiv fun Δ => (same_iff Ψ Δ).symm), PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun Δ => add_comm _ _)
    have swap := PMF.bind_comm (unif (Polys P)) (unif {Δ : Polys P // Same 0 Δ}) fun Ψ Δ => PMF.pure (Δ.1 + Ψ)
    have hide : ∀ Δ : Polys P, ((unif (Polys P)).bind fun Ψ => PMF.pure (Δ + Ψ)) = unif (Polys P) := unif_map_add
    simp only [hide, PMF.bind_const] at swap
    simp only [shift]
    exact swap
  choose word hw hw' using onto
  let E : (Fin (K + 1) × Fin T) × Fin (f + 1) ≃ Fin ((K + 1) * T * (f + 1)) :=
    (finProdFinEquiv.prodCongr (.refl _)).trans finProdFinEquiv
  have hE : ∀ k l e, (k.val * T + l.val) * (f + 1) + e.val = (E ((k, l), e)).val := fun k l e => by simp [E]; ring
  refine existsUnique_of_exists_of_unique ⟨List.ofFn fun m => word (Φ (E.symm m).1.1 (E.symm m).1.2 (E.symm m).2),
    ⟨by simp, by simp [List.mem_ofFn', hw]⟩, fun k l e => ?_⟩ fun c c' ⟨a1, a2⟩ ⟨b1, b2⟩ => ?_
  · rw [hE, getElem!_pos _ _ (by simp), List.getElem_ofFn, Fin.eta, E.symm_apply_apply, hw']
  · refine List.ext_getElem (a1.1.trans b1.1.symm) fun m h1 h2 =>
      elem_inj hU (a1.2 _ (List.getElem_mem _)) (b1.2 _ (List.getElem_mem _)) ?_
    obtain ⟨⟨⟨k, l⟩, e⟩, h⟩ := E.surjective ⟨m, a1.1 ▸ h1⟩
    have := (a2 k l e).symm.trans (b2 k l e)
    rwa [hE, h, getElem!_pos c m h1, getElem!_pos c' m h2] at this

end Refine.QuorumLock
