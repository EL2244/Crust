import SeedEngine.Keyed.Main
import SeedEngine.Proof.Game.MendFew
/-! # The engine in query form on hidden streams and a named table, against the engine on tables -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.ToReal
open Classical Finset Function Common
open SeedEngine (Setting)
open SeedEngine.Setting
open SeedEngine.Keyed (answering mixing)
open SeedEngine.Keyed.Proof
open scoped ENNReal

variable {E : Setting} [E.Chosen] (K : E.Keying) (X : E.Profile)

/-- The same streams, with no labels of other steps. -/
def paired : E.Keying where
  Key := Unit
  Raw := K.Raw
  read := K.read
  Other := Empty
  Out _ := Unit
theorem paired_reads {δ apart} (h : K.Reads X δ apart) : (paired K).Reads X δ apart := ⟨h.pos, h.near, h.one⟩
/-- The tables that streams give. -/
abbrev form (r : (u : E.Use) → K.Raw u) : E.Program → E.Table := fun P => Answers.table fun u => K.read P u (r u)
def Formed (t : E.Program → E.Table) : Prop := ∃ r, t = form K r
def rawOf (t : E.Program → E.Table) : (u : E.Use) → K.Raw u := if h : Formed K t then h.choose else Classical.arbitrary _
theorem read_rawOf {t} (h : Formed K t) (P u) : K.read P u (rawOf K t u) = entries (t P) u := by
  rw [rawOf, dif_pos h]
  conv_rhs => rw [h.choose_spec]
  rw [entries_table]
/-- The call names tables that no streams give. -/
def unformed : E.Call → Bool
  | .fix t => decide (¬ Formed K t)
  | _ => false
theorem serve_abs_quiet {Q Q' σ τ α : Type} {R : Q → Type} {R' : Q' → Type} (abs : σ → τ) {I : σ → Prop} {o : Q → Bool}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, o x = false → I s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    (keep : ∀ x s, o x = false → I s → Leaves (fun r => I r.2) (h x s)) {p : Prog Q R α} (hp : p.Calls o 0) {s : σ} (hs : I s) :
    (fun r => (r.1, abs r.2)) <$> p.serve h s = p.serve h' (abs s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b) hs)
  | ask x k ih =>
    have q : o x = false := by have := hp.1; cases ox : o x <;> simp_all
    simp only [Prog.ask_eq, serve_seq, serve_call, map_bind, ← e x s q hs, bind_map_left]
    exact Ends.congr (keep x s q hs) fun r hr => ih r.1 (by simpa using hp.2 r.1) hr
/-- The streams under the labels of the engine. -/
def own (g : (paired K).Streams) (u : E.Use) : K.Raw u := g (.inl u)
/-- Tables as named streams. -/
def named (t : E.Program → E.Table) : (paired K).Named := fun _ => .inr fun
  | .inl u => rawOf K t u
  | .inr _ => ()
def toK : (c : E.Call) → (paired K).Holder (Call.Ans E c)
  | .fix t => call (R := KCall.Ans _) (.fix (named K t))
  | c => call (R := KCall.Ans _) (.run c)
theorem toK_step {c : E.Call} (hc : ¬ IsFix c) : toK K c = call (R := KCall.Ans (paired K)) (.run c) := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc

/-! ## The query form -/

abbrev Reading := Prog (E.Hash ⊕ E.Use) (Two (Hash.Ans E) K.Raw)
def routeQ (t : E.Program → E.Table) : (c : E.Ask) → Reading K (Ask.Ans E c)
  | .inl z => call (R := Two (Hash.Ans E) K.Raw) (.inl z)
  | .inr (_, P, u) =>
    if u.key ∈ hiddenKeys {E.plus} then K.read P u <$> call (R := Two (Hash.Ans E) K.Raw) (.inr u) else pure (entries (t P) u)
def openQ (t₀ : E.Program → E.Table) : (c : E.Call) → E.Real × Option (E.Program → E.Table) →
    Reading K (Call.Ans E c × E.Real × Option (E.Program → E.Table))
  | .fix t, s => pure ((), { s.1 with known := some fun _ => s.1.hid }, some (s.2.getD t))
  | c, s => (fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via (routeQ K (s.2.getD t₀))
theorem openQ_step (t₀) {c : E.Call} (hc : ¬ IsFix c) (s) :
    openQ K X t₀ c s = (fun o => (o.1, o.2, s.2)) <$> (asks X c s.1).via (routeQ K (s.2.getD t₀)) := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
/-- The oracle, and hidden streams that are drawn at the first read. -/
def lazily : (c : E.Hash ⊕ E.Use) → ((u : E.Use) → Option (K.Raw u)) × E.oracle.σ →
    PMF (Two (Hash.Ans E) K.Raw c × ((u : E.Use) → Option (K.Raw u)) × E.oracle.σ) :=
  under E.oracle.answer (mixing (K := Unit) (fun _ _ => Classical.arbitrary _) (fun _ => ()) univ fun _ => ())
abbrev Query := (E.Real × Option (E.Program → E.Table)) × ((u : E.Use) → Option (K.Raw u)) × E.oracle.σ
def hostQ (t₀ : E.Program → E.Table) : (c : E.Call) → Query K → PMF (Call.Ans E c × Query K) := under (lazily K) (openQ K X t₀)
def Query.start : Query K := ((.first (Classical.arbitrary _), none), fun _ => none, fun _ => none)

variable {K X}
/-- Before the known streams are named, a step reads no stream and leaves the tables as they are. -/
theorem before {s : E.Real} (hs : Inv X s) (hk : s.known = none) {c : E.Call} (hc : ¬ IsFix c) :
    ∃ p, asks X c s = hashOnly p ∧ Leaves (fun r => r.2.hid = s.hid ∧ r.2.known = none) p := by
  have no {P : Prop} (h : s.known.isSome) : P := by simp [hk] at h
  cases c with
  | fix t => exact absurd ⟨_, rfl⟩ hc
  | hash z => exact ⟨_, rfl, fun _ => ⟨rfl, hk⟩⟩
  | store => exact ⟨_, rfl, rfl, hk⟩
  | result => exact ⟨_, rfl, rfl, hk⟩
  | draw i => exact ⟨_, rfl, by simp only [engine, hk]; rw [if_neg (by simp)]; exact ⟨rfl, hk⟩⟩
  | aside i n p y =>
    refine ⟨_, rfl, ?_⟩
    simp only [engine]
    split <;> exact ⟨rfl, hk⟩
  | start i x priv =>
    have e : engine X (.start i x priv) s = pure (none, s) := by
      simp only [engine]
      split
      · rfl
      · exact if_neg fun f => no (hs.salt i (by rw [f.2.1]; rfl)).2
    exact ⟨pure (none, s), by simp only [asks, e]; rfl, rfl, hk⟩
  | join i n y e =>
    refine ⟨pure (.stop, s), ?_, rfl, hk⟩
    simp only [asks]
    split
    · exact no (hs.runs _ _ _ (.inl ‹_›)).2.1
    · rfl
  | reply i n y e =>
    refine ⟨pure (.stop, s), ?_, rfl, hk⟩
    simp only [asks]
    split
    · exact no (hs.runs _ _ _ (.inr ‹_›)).2.1
    · rfl
  | verdict i n y =>
    refine ⟨pure ((), s), ?_, rfl, hk⟩
    simp only [asks]
    split
    · exact no (hs.runs _ _ _ (.inr ‹_›)).2.1
    · rfl
  | peek i n l =>
    refine ⟨pure (none, s), ?_, rfl, hk⟩
    simp only [asks]
    split
    · exact no (hs.joined _ _ _ ‹_›).2.1
    · rfl

variable {α : Type} (F : (paired K).Fn)
theorem exposed_eq (t₀) {A : Prog E.Call (Call.Ans E) α} (hA : A.Calls (unformed K) 0) (g : (paired K).Streams) :
    (exposed X {E.plus} F (A.via (toK K))).via (answering g) =
      (Prod.fst <$> A.serve (openQ K X t₀) (.first (Classical.arbitrary _), none)).via (answering (own K g)) := by
  have r {t} (ht : Formed K t) (c : E.Ask) : (route {E.plus} F (named K t) c).via (answering g) =
      (routeQ K t c).via (answering (own K g)) := by
    rcases c with z | ⟨j, P, u⟩
    · rfl
    · by_cases q : u.key ∈ hiddenKeys {E.plus}
      · simp only [route, routeQ, if_pos q, via_map, via_call, answering, map_pure, paired]; rfl
      · simp only [route, routeQ, if_neg q, via_map, via_pure, map_pure, ← read_rawOf K ht]; rfl
  have key := serve_abs_quiet (fun s : E.Real × Option (E.Program → E.Table) => (s.1, s.2.map (named K)))
    (I := fun s => Inv X s.1 ∧ s.2.isSome = s.1.known.isSome ∧ ∀ t ∈ s.2, Formed K t)
    (h := fun c s => (openQ K X t₀ c s).via (answering (own K g)))
    (h' := fun c s => ((toK K c).serve (opened X {E.plus} F) s).via (answering g)) ?_ ?_ hA
    (s := (.first (Classical.arbitrary _), none)) ⟨Inv.first _, rfl, nofun⟩
  · rw [exposed, serve_via, via_map, via_map, via_serve, via_serve]
    exact (congrArg (Prod.fst <$> ·) key).symm.trans (by simp only [Functor.map_map])
  · rintro c ⟨s, ko⟩ - ⟨hs, hk, hf⟩
    by_cases hc : IsFix c
    · obtain ⟨t, rfl⟩ := hc; cases ko <;> rfl
    · rw [toK_step K hc, serve_call, opened_step F hc, openQ_step K X t₀ hc, via_map, via_map, via_via, via_via, Functor.map_map]
      cases ko with
      | some t => simp only [Option.map_some, Option.getD_some, r (hf t rfl)]
      | none =>
        obtain ⟨p, e, -⟩ := before hs (by simpa using hk.symm) hc
        simp only [e, hashOnly, via_via, via_call]; rfl
  · rintro c ⟨s, ko⟩ q ⟨hs, hk, hf⟩
    by_cases hc : IsFix c
    · obtain ⟨t, rfl⟩ := hc
      refine ⟨hs.dressed s.hid (k := some fun _ => s.hid) fun _ => rfl, rfl, fun t' e => ?_⟩
      cases ko with
      | some t₁ => exact hf t' e
      | none => cases e; simpa [unformed] using q
    · rw [openQ_step K X t₀ hc]
      exact Ends.via (Ends.map' (Ends.via (Ends.and (inv_asks hs c) (known_asks s hc)) _)
        fun a ha => ⟨ha.1, hk.trans ha.2.symm, hf⟩) _

theorem mean_first (φ : ((u : E.Use) → K.Raw u) → ℝ≥0∞) :
    mean (unif (paired K).Streams) (fun g => φ (own K g)) = mean (unif ((u : E.Use) → K.Raw u)) φ := by
  let e : (paired K).Streams ≃ ((u : E.Use) → K.Raw u) :=
    ⟨own K, fun z l => match l with | .inl u => (z u : K.Raw u) | .inr _ => (),
      fun g => by funext l; rcases l with u | ⟨_, ⟨⟩⟩; rfl, fun _ => rfl⟩
  have := congrArg (mean · φ) (unif_map_equiv e)
  simp only [mean_map] at this
  exact this

theorem query_unkeyed (t₀) {A : Prog E.Call (Call.Ans E) α} (hA : A.Calls (unformed K) 0) (φ : α → ℝ≥0∞) :
    mean (lawWith (hostQ K X t₀) A (Query.start K)) (fun r => φ r.1) = mean (unkeyed X {E.plus} F (A.via (toK K))) φ := by
  have e := mixing_eager (K := Unit) (fun _ (u : E.Use) => (Classical.arbitrary _ : K.Raw u)) (fun _ => ()) univ (fun _ => ())
    E.oracle.answer (Prod.fst <$> A.serve (openQ K X t₀) (.first (Classical.arbitrary _), none)) (fun _ => none) (fun _ => none)
    fun r => φ r.1
  simp only [mem_univ, if_true, Option.getD_none] at e
  rw [unkeyed, mean_bind]
  simp only [runOn, exposed_eq F t₀ hA, mean_oracle]
  rw [mean_first (K := K) fun r => mean (lawWith E.oracle.answer ((Prod.fst <$> A.serve (openQ K X t₀)
    (.first (Classical.arbitrary _), none)).via (answering r)) fun _ => none) fun o => φ o.1, ← e]
  refine Eq.trans ?_ (mean_lawWith_serve _ _ _ _ _ _).symm
  refine Eq.trans ?_ (mean_lawWith_map _ _ _ _ _).symm
  exact (mean_lawWith_serve (lazily K) (openQ K X t₀) A _ _ fun r => φ r.1.1).symm

/-- The engine reads no entry of a named table at a hidden key. -/
theorem streamed_real (hX : X.Shaped) {A : Prog E.Call (Call.Ans E) α} (hA : A.Calls (unformed K) 0) :
    streamed {E.plus} F (real X) (A.via (toK K)) = (real X).law A := by
  rw [streamed, ← PMF.bind_const (unif (paired K).Streams) ((real X).law A)]
  refine congrArg _ (funext fun g => ?_)
  rw [SeedEngine.Keyed.sameGame, SeedEngine.Keyed.sameGame]
  refine congrArg _ (funext fun h => congrArg _ ?_)
  let f (t : E.Program → E.Table) (P : E.Program) : E.Table := Answers.table fun u =>
    (paired K).read P u (if u.key ∈ hiddenKeys {E.plus} then g (.inl u) else (named K t).at F (.inl u))
  have key := serve_abs_quiet (fun s : E.Real => dressed s h (s.known.map f))
    (I := fun s => Inv X s ∧ s.hid = h ∧ ∀ t ∈ s.known, Formed K t) (h := engine X)
    (h' := fun c s => ((toK K c).via (dress {E.plus} F g)).serve (engine X) s) ?_ ?_ hA (s := .first h) ⟨Inv.first _, rfl, nofun⟩
  · rw [via_via, serve_via]
    exact (congrArg (Prod.fst <$> ·) key).symm.trans (by simp only [Functor.map_map])
  all_goals rintro c s o ⟨hs, rfl, hf⟩
  all_goals by_cases hc : IsFix c
  · obtain ⟨t, rfl⟩ := hc
    show _ = engine X (.fix (f t)) _ >>= Prog.ret
    simp only [engine]
    cases hk : s.known <;> simp only [dressed, hk] <;> rfl
  · rw [toK_step K hc, via_call, dress_step F g hc, serve_call]
    have a := step hX hs hc (fun P => entries (s.table P)) s.hid s.known rfl fun _ _ _ _ _ _ _ => rfl
    have b := step hX hs hc (fun P => entries (s.table P)) s.hid (s.known.map f) (by simp) fun q P j u _ _ hj => by
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 q
      simp only [Real.table, hk, Option.map_some, Option.getD_some, entries_mix]
      split
      · rfl
      · have v : u.key ∉ hiddenKeys {E.plus} := fun v => ‹¬ _› ((veiled_iff hj).2 v)
        have e : (if u.key ∈ hiddenKeys {E.plus} then g (.inl u) else (named K k).at F (.inl u)) = (named K k).at F (.inl u) :=
          if_neg v
        simp only [f, entries_table, e]
        exact read_rawOf K (hf k hk) P u
    rw [← b, show engine X c s = _ from a.symm, Functor.map_map]; rfl
  · obtain ⟨t, rfl⟩ := hc
    refine ⟨inv_engine hs (.fix t), rfl, fun t' e => ?_⟩
    cases hk : s.known with
    | some t₁ => simp only [hk, Option.getD_some, Option.mem_def, Option.some.injEq] at e; exact e ▸ hf t₁ hk
    | none => simp only [hk, Option.getD_none, Option.mem_def, Option.some.injEq] at e; subst e; simpa [unformed] using o
  · refine Ends.and (inv_engine hs c) ?_
    rw [show engine X c s = _ from (step hX hs hc (fun P => entries (s.table P)) s.hid s.known rfl fun _ _ _ _ _ _ _ => rfl).symm]
    exact Ends.map _ fun _ => ⟨rfl, hf⟩

theorem calls_toK {o : E.Call → Bool} {A : Prog E.Call (Call.Ans E) α} {n : ℕ} (h : A.Calls o n) :
    (A.via (toK K)).Calls (KCall.mark o) n :=
  (Prog.Calls.via (k := 1) (fun c => by
    by_cases hc : IsFix c
    · obtain ⟨t, rfl⟩ := hc; exact .call_zero rfl _
    · rw [toK_step K hc]; exact (Prog.Calls.call _).mono (Nat.one_mul _).ge) h).mono (Nat.one_mul _).le
theorem few_toK {m : ℕ} {A : Prog E.Call (Call.Ans E) α} {S} (h : Few Call.taken m A S) : Few KCall.taken m (A.via (toK K)) S := by
  induction A generalizing S with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => cases c <;> exact fun r => ih r (h r)

/-- **From the query form to tables.** -/
theorem query_le (hX : X.Shaped) {δ apart} (hK : K.Reads X δ apart) (t₀) (A : Prog E.Call (Call.Ans E) α)
    (hA : A.Calls (unformed K) 0) {N : Counts} {m : ℕ}
    (hN : N.Bound A) (hm : A.Calls Call.reads m) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) :
    mean (lawWith (hostQ K X t₀) A (Query.start K)) (fun r => φ r.1) ≤ mean ((real X).law A) φ + .ofReal (E.readCost N m δ apart) := by
  let F : (paired K).Fn := fun _ => Classical.arbitrary _
  rw [query_unkeyed F t₀ hA, ← streamed_real F hX hA]
  refine (mean_le_add_excess _ _ hφ).trans (add_le_add le_rfl (excess_le_ofReal ?_))
  exact SeedEngine.Keyed.toValues E X hX _ δ apart (paired_reads K X hK) F _ (mem_singleton_self _) _ _ N m
    ⟨calls_toK hN.1, calls_toK hN.2.1, calls_toK hN.2.2.1, calls_toK hN.2.2.2.1, few_toK hN.2.2.2.2⟩ (calls_toK hm)
end ExactSeeds.SlotBatch.Joined.Proof.Whole.ToReal
