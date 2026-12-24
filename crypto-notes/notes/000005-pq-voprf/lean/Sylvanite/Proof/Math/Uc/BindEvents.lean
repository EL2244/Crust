import Sylvanite.Proof.Math.Uc.BindDefs
import Sylvanite.Proof.Math.Protocol.Bytes.Kid
/-! The rare events on the log of typed queries. -/
open ENNReal PMF
namespace Sylvanite.Seeding
open _root_.Sylvanite.Comp Privacy
variable {S : Suite} {Z : Seeding S} {β : Type}

/-- The seed expansions in a log. -/
def expPart : Log Z.Q Z.R → Log S.H.Seed fun _ => S.H.RA
  | [] => []
  | ⟨.inl (.inl (.expA s)), r⟩ :: L => ⟨s, r⟩ :: expPart L
  | _ :: L => expPart L

theorem expPart_cons {q : Z.Q} (h : ∀ s, q ≠ .inl (.inl (.expA s))) (r L) :
    expPart (⟨q, r⟩ :: L) = expPart L := by
  rcases q with (q | q) | q
  · cases q with
    | expA s => exact absurd rfl (h s)
    | _ => rfl
  all_goals rfl

theorem get_expPart (L : Log Z.Q Z.R) (s) : (expPart L).get s = L.get (.inl (.inl (.expA s))) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨q, r⟩ := e
    by_cases h : ∀ s, q ≠ .inl (.inl (.expA s))
    · rw [expPart_cons h, ih, Log.get_cons_ne (h s).symm]
    · obtain ⟨s', rfl⟩ : ∃ s, q = .inl (.inl (.expA s)) := by simpa using h
      by_cases e : s = s'
      · subst e; rw [expPart, Log.get_cons_self, Log.get_cons_self]
      · rw [expPart, Log.get_cons_ne e, Log.get_cons_ne (by simpa using e), ih]

def pkPart (L : Log Z.Q Z.R) : S.pk.L := L.left.right.right

theorem get_pkPart (L : Log Z.Q Z.R) (q) : (pkPart L).get q = L.get (.inl (.inr (.inr q))) := by
  rw [pkPart, Log.get_right, Log.get_right, Log.get_left]

theorem pkPart_cons {q : Z.Q} (h : ∀ x, q ≠ .inl (.inr (.inr x))) (r L) :
    pkPart (⟨q, r⟩ :: L) = pkPart L := by
  rcases q with (q | q | q) | q
  exacts [rfl, rfl, absurd rfl (h q), rfl]

theorem pkPart_suffix {L L' : Log Z.Q Z.R} (h : L <:+ L') : pkPart L <:+ pkPart L' := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact List.suffix_refl _
  | cons e t ih =>
    rcases e with ⟨(q | q | q) | q, r⟩
    exacts [ih, ih, ih.trans (List.suffix_cons _ _), ih]

noncomputable def add (q : Z.Q) (r : Z.R q) (L : Log Z.Q Z.R) : Log Z.Q Z.R :=
  if L.get q = none then ⟨q, r⟩ :: L else L

abbrev AP (S : Suite) := Comp (S.H.Seed ⊕ S.pk.Q) (SumR (fun _ => S.H.RA) S.pk.R)

/-- Passes on seed expansions and the key proof's queries, answers the rest, and logs all. -/
noncomputable def route : ∀ q : Z.Q, Log Z.Q Z.R → AP S (Z.R q × Log Z.Q Z.R)
  | .inl (.inl (.expA s)), L => (fun r => (r, add (.inl (.inl (.expA s))) r L)) <$>
      ask (Q := S.H.Seed ⊕ S.pk.Q) (R := SumR (fun _ => S.H.RA) S.pk.R) (.inl s)
  | .inl (.inr (.inr x)), L => (fun r => (r, add (.inl (.inr (.inr x))) r L)) <$>
      ask (Q := S.H.Seed ⊕ S.pk.Q) (R := SumR (fun _ => S.H.RA) S.pk.R) (.inr x)
  | q, L => coin (ro (unif Z.R) q L)

theorem route_of {q : Z.Q} (h : ∀ s, q ≠ .inl (.inl (.expA s))) (h' : ∀ x, q ≠ .inl (.inr (.inr x)))
    (L) : route q L = coin (ro (unif Z.R) q L) := by
  rcases q with (q | q | q) | q
  · cases q with
    | expA s => exact absurd rfl (h s)
    | _ => rfl
  exacts [rfl, absurd rfl (h' q), rfl]

theorem cases_q (q : Z.Q) : (∃ s, q = .inl (.inl (.expA s))) ∨ (∃ x, q = .inl (.inr (.inr x))) ∨
    ((∀ s, q ≠ .inl (.inl (.expA s))) ∧ ∀ x, q ≠ .inl (.inr (.inr x))) := by
  by_cases a : ∃ s, q = .inl (.inl (.expA s))
  · exact .inl a
  by_cases b : ∃ x, q = .inl (.inr (.inr x))
  · exact .inr (.inl b)
  · exact .inr (.inr ⟨by simpa using a, by simpa using b⟩)

theorem run_route (c : Z.M β) :
    (c.run (ro (unif Z.R)) []).map (fun o => (o.1, o.2, expPart o.2, pkPart o.2)) =
      c.run (compose route (prodH (ro (unif fun _ => S.H.RA)) S.pk.ro)) ([], [], []) := by
  refine run_map_state' (fun L => (L, expPart L, pkPart L)) (fun q L => ?_) c []
  rcases cases_q q with ⟨s, rfl⟩ | ⟨x, rfl⟩ | ⟨a, b⟩
  · simp only [compose, route, run_map, run_ask, prodH, PMF.map_comp]
    cases h : L.get (.inl (.inl (.expA s))) with
    | some r =>
      rw [ro_of_some _ h, ro_of_some _ ((get_expPart L s).trans h), PMF.pure_map, PMF.pure_map]
      simp [add, h]
    | none =>
      rw [ro_of_none _ h, ro_of_none _ ((get_expPart L s).trans h), PMF.map_comp, PMF.map_comp]
      simp only [Function.comp_def, add, h, if_true]; rfl
  · simp only [compose, route, run_map, run_ask, prodH, PMF.map_comp]
    cases h : L.get (.inl (.inr (.inr x))) with
    | some r =>
      rw [ro_of_some _ h, ProofSys.ro, ro_of_some _ ((get_pkPart L x).trans h), PMF.pure_map,
        PMF.pure_map]
      simp [add, h]
    | none =>
      rw [ro_of_none _ h, ProofSys.ro, ro_of_none _ ((get_pkPart L x).trans h), PMF.map_comp,
        PMF.map_comp]
      simp only [Function.comp_def, add, h, if_true]; rfl
  · simp only [compose, route_of a b, run_coin, PMF.map_comp]
    refine map_congr_support _ fun o ho => ?_
    rcases mem_support_ro _ ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;>
      simp only [Function.comp_def, e, expPart_cons a, pkPart_cons b]

/-- Seed expansions answered by `g`. -/
def fixG (g : S.H.Seed → S.H.RA) : ∀ q : S.H.Seed ⊕ S.pk.Q,
    Comp S.pk.Q S.pk.R (SumR (fun _ => S.H.RA) S.pk.R q)
  | .inl s => .pure (g s)
  | .inr x => ask x

/-- **Extraction at all times**, with each matrix expanded by the oracle. -/
theorem extracts_log {Rel ext ε} (hx : S.pk.Extracts Rel ext ε) {c : Z.M β} {n : ℕ} (hc : c.QBound n) :
    Pr (c.run (ro (unif Z.R)) []) (fun o => ∃ L, L <:+ o.2 ∧ ∃ pk π r A,
      Log.get L (.inl (.inl (.expA pk.seed))) = some r ∧ S.H.toA r = some A ∧
      Log.evalLog (pkPart L) (S.pk.verify pk A π) = some true ∧
      ¬ Rel pk A (ext (pkPart L) pk A π)) ≤ ε n := by
  let E : Log Z.Q Z.R → Prop := fun T => ∃ L, L <:+ T ∧ ∃ pk π r A,
      Log.get L (.inl (.inl (.expA pk.seed))) = some r ∧ S.H.toA r = some A ∧
      Log.evalLog (pkPart L) (S.pk.verify pk A π) = some true ∧ ¬ Rel pk A (ext (pkPart L) pk A π)
  have h1 := congrArg (Pr · fun o => E o.2.1) (run_route c)
  have h2 := congrArg (Pr · fun o => E o.1.2)
    (lazy_eq_eager_left (unif fun _ : S.H.Seed => S.H.RA) S.pk.ro (c.sim route []) [] [])
  simp only [Pr_map, run_compose] at h1 h2
  refine (h1.trans h2).trans_le (Pr_bind_le _ _ _ fun g _ => ?_)
  have e : ((c.sim route []).subst (fixG g)).run S.pk.ro [] =
      (c.sim route []).run (fixL g S.pk.ro) [] := by
    rw [run_subst]; congr 1; funext q t
    rcases q with s | x
    exacts [rfl, run_ask ..]
  have hb : ((c.sim route []).subst (fixG g)).QBound n := by
    refine Cost.subst (w := fun _ => 1) ?_ (Cost.sim (fun q L => ?_) hc _)
    · rintro (s | x)
      exacts [.pure _ _, Cost.ask _]
    · rcases cases_q q with ⟨s, rfl⟩ | ⟨x, rfl⟩ | ⟨a, b⟩
      exacts [(Cost.ask _).map _, (Cost.ask _).map _, route_of a b L ▸ Cost.coin _ _]
  refine le_trans ?_ (hx (fun pk => (S.H.toA (g pk.seed)).getD 0) _ _ _ hb)
  rw [e]
  refine Pr_mono _ fun o ho ⟨L, hL, pk, π, r, A, h1, h2, h3, h4⟩ => ?_
  have inv := run_inv (compose route (fixL g S.pk.ro))
    (fun u => u.1.NodupKeys ∧ pkPart u.1 = u.2 ∧
      ∀ s r, u.1.get (.inl (.inl (.expA s))) = some r → r = g s) ?_ c ([], [])
    ⟨List.nodupKeys_nil, rfl, by simp⟩ (o.1.1, o.1.2, o.2)
    (by rw [run_compose]; exact (mem_support_map_iff _ _ _).2 ⟨o, ho, rfl⟩)
  · obtain ⟨i1, i2, i3⟩ := inv
    obtain rfl := i3 _ _ (Log.Le.of_suffix hL i1 _ _ h1)
    exact ⟨_, i2 ▸ pkPart_suffix hL, pk, π, by simpa [h2] using h3, by simpa [h2] using h4⟩
  rintro q ⟨L, Lp⟩ ⟨i1, i2, i3⟩ o ho
  dsimp only at i1 i2 i3
  subst i2
  have nd : ∀ q r, L.get q = none → List.NodupKeys (⟨q, r⟩ :: L) := fun q r h =>
    List.nodupKeys_cons.2 ⟨Log.get_eq_none.1 h, i1⟩
  rcases cases_q q with ⟨s, rfl⟩ | ⟨x, rfl⟩ | ⟨a, b⟩
  · simp only [compose, route, run_map, run_ask, fixL, PMF.pure_map, mem_support_pure_iff] at ho
    subst ho
    simp only [add]
    split_ifs with h
    · refine ⟨nd _ _ h, rfl, fun s' r e => ?_⟩
      by_cases es : s' = s
      · subst es; rw [Log.get_cons_self] at e; exact (Option.some.inj e).symm
      · exact i3 _ _ ((Log.get_cons_ne (by simpa using es) _ _).symm.trans e)
    · exact ⟨i1, rfl, i3⟩
  · simp only [compose, route, run_map, run_ask, fixL, PMF.map_comp, mem_support_map_iff] at ho
    obtain ⟨a, ha, rfl⟩ := ho
    simp only [Function.comp_def, add, ← get_pkPart]
    rcases mem_support_ro _ ha with ⟨h, e⟩ | ⟨h, -, e⟩
    · rw [if_neg (by simp [h])]; exact ⟨i1, e.symm, i3⟩
    · rw [if_pos h]
      exact ⟨nd _ _ (get_pkPart L x ▸ h), e.symm,
        fun s r e => i3 _ _ ((Log.get_cons_ne (by simp) _ _).symm.trans e)⟩
  · simp only [compose, route_of a b, run_coin, PMF.map_comp, mem_support_map_iff] at ho
    obtain ⟨u, hu, rfl⟩ := ho
    rcases mem_support_ro _ hu with ⟨-, e⟩ | ⟨h, -, e⟩ <;> simp only [Function.comp_def, e]
    · exact ⟨i1, trivial, i3⟩
    · exact ⟨nd _ _ h, pkPart_cons b _ _,
        fun s r e => i3 _ _ ((Log.get_cons_ne (a s).symm _ _).symm.trans e)⟩

end Sylvanite.Seeding

namespace Sylvanite.Final.Uc.Bind
open Nizk Consts Bridge _root_.Sylvanite.Comp Privacy
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (T : Final.Setting C (proofs C.hashes c k)) {α : Type}
  {lam a : ℕ} (ok : k.Ok lam a) {Nice : P.MatA → Prop} {εA : ℝ≥0∞} {n : ℕ} {p : LProg C c k α}

/-- The program on typed queries alone, with at most one query for each call of `p`. -/
noncomputable def once : ∀ x : TQ' C c k ⊕ Unit, TLog C c k × T.β.Tab →
    Comp (ZQ C c k) (ZR C c k) (SumR (TR' C c k) (fun _ => TLog C c k) x × (TLog C c k × T.β.Tab))
  | .inl (.inl b), s =>
    match T.β.dec b with
    | some x => .query x.1 fun r => .sample (ro (unif T.β.Rest) x.1 s.2.1) fun o =>
        .pure ((T.β.split x.1).symm (r, o.1) x.2, note x.1 r s.1, o.2, s.2.2)
    | none => .sample (ro (unif (RB Bytes Block)) b s.2.2) fun o => .pure (o.1, s.1, s.2.1, o.2)
  | .inl (.inr q), s => .query q fun r => .pure (r, note q r s.1, s.2)
  | .inr _, s => .pure (s.1, s)

theorem note_ro {q} {L : TLog C c k} {o} (h : o ∈ (ro (unif (ZR C c k)) q L).support) :
    note q o.1 L = o.2 := by
  rcases mem_support_ro _ h with ⟨h, e⟩ | ⟨h, -, e⟩ <;> simp [note, h, e]

/-- The ghost log has the law of the table of a typed oracle. -/
theorem law_log (hp : p.Cost wL n) : ∃ (γ : Type) (d : Comp (ZQ C c k) (ZR C c k) γ), d.QBound n ∧
    (law T p).map Prod.snd = (d.run (ro (unif (ZR C c k))) []).map Prod.snd := by
  refine ⟨_, p.sim (once T) ([], [], []), Cost.sim (fun x s => ?_) hp _, ?_⟩
  · rcases x with (b | q) | u
    · simp only [once]; split
      exacts [.query _ _ 0 fun _ => .sample _ _ _ fun _ => .pure _ _, .sample _ _ _ fun _ => .pure _ _]
    exacts [.query _ _ 0 fun _ => .pure _ _, .pure _ _]
  have step : ∀ x (s : TLog C c k × T.β.Tab) L,
      ((fun o => (o.1.1, o.1.2, o.2)) <$> (full T x s.1).sim T.β.raise s.2).run
        (ro (unif (ZR C c k))) L = (once T x s).run (ro (unif (ZR C c k))) L := by
    rintro ((b | q) | u) s L
    · simp only [full, once]
      cases h : T.β.dec b with
      | none => simp [raise, h, map_def, ask]
      | some x =>
        simp only [askT, sim_bind, sim_ask, sim_map, raise, h, run_map, Comp.run_bind, run_query,
          run_pure, run_sample, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
        refine bind_congr_support _ fun o ho => ?_
        rw [ro_of_some _ (ro_get _ ho)]
        simp [PMF.pure_map]
    · simp [full, once, askT, raise, PMF.map_bind, PMF.pure_map]
    · rfl
  have hh : compose (fun x (s : TLog C c k × T.β.Tab) => (fun o => (o.1.1, o.1.2, o.2)) <$>
      (full T x s.1).sim T.β.raise s.2) (ro (unif (ZR C c k))) =
      compose (once T) (ro (unif (ZR C c k))) := by
    funext x s; simp only [compose, step]
  rw [law, romT_run, flat_hon, T.β.law, sim_sim, run_map, run_sim, run_sim, hh]
  simp only [PMF.map_comp]
  refine map_congr_support _ fun o ho => ?_
  refine run_inv _ (fun u : (TLog C c k × T.β.Tab) × TLog C c k => u.1.1 = u.2) ?_ p _ rfl o ho
  rintro ((b | q) | u) ⟨⟨L, t⟩, L'⟩ e o ho <;> dsimp only at e <;> subst e <;>
    simp only [compose, once, mem_support_map_iff] at ho <;> obtain ⟨a, ha, rfl⟩ := ho
  · split at ha <;> simp only [run_query, run_sample, run_pure, mem_support_bind_iff,
      mem_support_pure_iff] at ha
    · obtain ⟨u, hu, _, -, rfl⟩ := ha; exact note_ro hu
    · obtain ⟨_, -, rfl⟩ := ha; rfl
  · simp only [run_query, run_pure, mem_support_bind_iff, mem_support_pure_iff] at ha
    obtain ⟨u, hu, rfl⟩ := ha; exact note_ro hu
  · obtain rfl := (mem_support_pure_iff _ _).1 ha; rfl

theorem pr_law (hp : p.Cost wL n) {E : TLog C c k → Prop} {ε}
    (h : ∀ (γ : Type) (d : Comp (ZQ C c k) (ZR C c k) γ), d.QBound n →
      Pr (d.run (ro (unif (ZR C c k))) []) (fun o => E o.2) ≤ ε) :
    Pr (law T p) (fun o => E o.2) ≤ ε := by
  obtain ⟨γ, d, hd, e⟩ := law_log T hp
  rw [← Pr_map _ Prod.snd E, e, Pr_map]; exact h γ d hd

theorem extBad_le (hp : p.Cost wL n) :
    Pr (law T p) (fun o => ExtBad ok o.2) ≤ n * (2 ^ lam)⁻¹ + 3 * n ^ 2 / 2 ^ num(digestBits) :=
  pr_law T hp fun _ _ hd => Seeding.extracts_log (Z := C.seeding (proofs C.hashes c k))
    (KeyCfg.sys_extracts ok C.hashes) hd

theorem notNice_le (h : (C.suite (proofs C.hashes c k)).KeyBound T.Good Nice εA) (hp : p.Cost wL n) :
    Pr (law T p) (fun o => NotNice Nice o.2) ≤ n * εA := by
  refine pr_law T hp fun _ _ hd => le_trans (Pr_mono _ fun o _ e => ⟨_, List.suffix_refl _, e⟩)
    (hazard_nil _ (NotNice Nice) εA n (fun L q _ hL _ => ?_) hd (by simp [NotNice]))
  by_cases hq : ∃ s, q = .inl (.inl (.expA s))
  · obtain ⟨s, rfl⟩ := hq
    refine le_trans (Pr_mono _ fun r _ ⟨ρ, r', A, h1, h2, h3⟩ => ?_) h.rare
    by_cases e : ρ = s
    · subst e; rw [Log.get_cons_self] at h1; cases h1; exact ⟨A, h2, h3⟩
    · exact absurd ⟨ρ, r', A, (Log.get_cons_ne (by simpa using e) _ _).symm.trans h1, h2, h3⟩ hL
  · refine (pr_eq_zero fun r _ ⟨ρ, r', A, h1, h2, h3⟩ => hL ⟨ρ, r', A, ?_, h2, h3⟩).le.trans zero_le
    exact (Log.get_cons_ne (fun e => hq ⟨ρ, e.symm⟩) _ _).symm.trans h1

theorem length_refs (q : ZQ C c k) : (refs q).length ≤ 2 := by
  unfold refs; split
  exacts [le_rfl, one_le_two, one_le_two, one_le_two, zero_le_two]

theorem pr_digest (l : List Digest) {B : Type} (i : Fintype B) (j : Nonempty B) (f : B → Digest)
    (h : (@uniformOfFintype B i j).map f = uniformOfFintype Digest) :
    Pr (@uniformOfFintype B i j) (fun r => ∃ d ∈ some (f r), d ∈ l) ≤ l.length / 2 ^ num(digestBits) := by
  have := Seeding.pr_mem_le l
  rw [KeyCfg.card_digest, ← h, Pr_map] at this
  exact (Pr_mono _ fun r _ ⟨d, e, hd⟩ => by cases e; exact hd).trans this

theorem unif_id (i : Fintype Digest) (j : Nonempty Digest) :
    (@uniformOfFintype Digest i j).map _root_.id = uniformOfFintype Digest := by
  rw [PMF.map_id]

theorem unif_fst {B : Type} [Fintype B] [Nonempty B] (i : Fintype (Digest × B)) (j) :
    (@uniformOfFintype _ i j).map Prod.fst = uniformOfFintype Digest := by
  obtain rfl : i = instFintypeProd _ _ := Subsingleton.elim _ _
  rw [Sylvanite.uniform_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  exact (congrArg _ (funext fun d => PMF.map_const ..)).trans (PMF.bind_pure _)

theorem length_mentions (L : TLog C c k) :
    (L.flatMap fun e => refs e.1 ++ (out e).toList).length ≤ 3 * L.length := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have a := length_refs e.1
    have b : (out e).toList.length ≤ 1 := by cases out e <;> simp
    rw [List.flatMap_cons, List.length_append, List.length_append, List.length_cons]; omega

theorem pr_out (q : ZQ C c k) (l : List Digest) :
    Pr (unif (ZR C c k) q) (fun r => ∃ d ∈ out ⟨q, r⟩, d ∈ l) ≤ l.length / 2 ^ num(digestBits) := by
  have no : (∀ r, out ⟨q, r⟩ = none) →
      Pr (unif (ZR C c k) q) (fun r => ∃ d ∈ out ⟨q, r⟩, d ∈ l) ≤ l.length / 2 ^ num(digestBits) :=
    fun h => (pr_eq_zero fun r _ => by simp [h]).le.trans zero_le
  rcases q with (q | q | q | q) | q
  · exact no fun _ => rfl
  · exact no fun _ => rfl
  · exact pr_digest l _ _ _root_.id (unif_id _ _)
  · exact no fun _ => rfl
  · cases q with
    | ktape σ => exact pr_digest l _ _ Prod.fst (unif_fst (B := KeyId P → Strm C.B) _ _)
    | hedge => exact no fun _ => rfl
    | bseed => exact no fun _ => rfl
    | btape => exact no fun _ => rfl
    | _ => exact pr_digest l _ _ _root_.id (unif_id _ _)

theorem late_le (hp : p.Cost wL n) :
    Pr (law T p) (fun o => Late o.2) ≤ 3 * n * (n + 1) / 2 ^ num(digestBits) := by
  refine pr_law T hp fun _ _ hd => le_trans (Pr_mono _ fun o _ e => ⟨_, List.suffix_refl _, e⟩)
    ((hazard_nil _ Late ((3 * (n + 1) : ℕ) / 2 ^ num(digestBits)) n (fun L q hl hL _ => ?_) hd _root_.id).trans_eq ?_)
  · refine le_trans (Pr_mono _ fun r _ e => e.resolve_left hL)
      ((pr_out q (refs q ++ L.flatMap fun e => refs e.1 ++ (out e).toList)).trans ?_)
    have a := length_refs q
    have := length_mentions L
    gcongr; rw [List.length_append]; omega
  · push_cast; simp only [div_eq_mul_inv]; ring

end Sylvanite.Final.Uc.Bind
