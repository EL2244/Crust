import Sylvanite.Proof.Math.Uc.QMixTab
import Sylvanite.Proof.Math.Final.Basic
/-! The wrapper may answer foreign inputs from its table: nobody outside reads them. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q G σ α β Leak : Type} {R : Q → Type} {RG : G → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] {M : Reg Q}

theorem Deaf.map {p : Q → Prop} {c : Comp Q R α} (h : Deaf p c) (f : α → β) : Deaf p (f <$> c) :=
  fun H H' e => by rw [eval_map, eval_map, h H H' e]
theorem Deaf.pure {p : Q → Prop} (a : α) : Deaf p (.pure a : Comp Q R α) := fun _ _ _ => rfl
theorem Deaf.bind {p : Q → Prop} {c : Comp Q R α} {k : α → Comp Q R β} (h : Deaf p c)
    (hk : ∀ a, Deaf p (k a)) : Deaf p (c >>= k) :=
  fun H H' e => by rw [eval_bind, eval_bind, h H H' e]; exact congrArg _ (funext fun a => hk a H H' e)
theorem Deaf.coin {p : Q → Prop} (d : PMF α) : Deaf p (coin d : Comp Q R α) :=
  fun _ _ _ => by simp

open Classical in
/-- The handler where it is deaf, and the handler under a fixed function elsewhere. -/
noncomputable def masked (p : Q → Prop) (h : ∀ g, σ → Comp Q R (RG g × σ)) (g : G) (s : σ) :
    Comp Q R (RG g × σ) :=
  if Deaf p (h g s) then h g s else coin ((h g s).eval fun _ => Classical.arbitrary _)

theorem deaf_masked (p : Q → Prop) (h : ∀ g, σ → Comp Q R (RG g × σ)) (g s) :
    Deaf p (masked p h g s) := by
  unfold masked; split_ifs with e
  exacts [e, .coin _]

open Classical in
/-- Weight one on calls outside `Adm`. -/
noncomputable def wOff (Adm : G → Prop) : (Op R M ⊕ Q) ⊕ G → ℕ :=
  Sum.elim (fun _ => 0) fun g => if Adm g then 0 else 1

theorem den_masked {p : Q → Prop} {h : ∀ g, σ → Comp Q R (RG g × σ)} {Adm : G → Prop} {J : σ → Prop}
    (hJ : ∀ g s, Adm g → J s → Deaf p (h g s) ∧ ∀ H o, May H (h g s) o → J o.2)
    {A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α} (hA : A.Cost (wOff Adm) 0) {s} (hs : J s)
    (L) : Sylvanite.out (unif R) (den ask (A.sim (serveStep h) s)) L =
      Sylvanite.out (unif R) (den ask (A.sim (serveStep (masked p h)) s)) L := by
  refine out_congr_eval fun H => ?_
  rw [eval_den, eval_den, evalAt_serve, evalAt_serve]
  congr 1
  generalize M.init = ψ
  induction A generalizing s ψ with
  | pure a => rfl
  | sample d k ih => simp only [run_sample]; exact congrArg _ (funext fun b => ih b (hA.of_sample b) hs ψ)
  | query x k ih =>
    obtain ⟨h0, hk⟩ := hA.of_query
    rw [run_query, run_query]
    rcases x with (o | q) | g
    · simp only [Local.both, PMF.bind_map]
      exact congrArg _ (funext fun r => ih _ (hk _) hs _)
    · simp only [Local.both, PMF.pure_bind]
      exact ih _ (hk _) hs _
    · have ha : Adm g := by by_contra e; simp [wOff, e] at h0
      obtain ⟨d, j⟩ := hJ g s ha hs
      simp only [Local.both, PMF.bind_map, masked, if_pos d]
      exact bind_congr_support _ fun o ho => ih _ ((hk _).mono (by omega)) (j _ o ho) _

theorem cost_tab (f : Q → Bool) (Adm : G → Prop) (x : (Op R M ⊕ Q) ⊕ G) (T) :
    (tab (RG := RG) f x T).Cost (wOff Adm) (wOff Adm x) := by
  rcases x with ((I | q) | q) | g
  · exact (Cost.ask _).map _
  · exact .sample _ _ _ fun _ => (Cost.ask _).map _
  · simp only [tab]; split_ifs
    exacts [Cost.coin _ _, (Cost.ask _).map _]
  · exact (Cost.ask _).map _

theorem out_tab' (f : Q → Bool) {h : ∀ g, σ → Comp Q R (RG g × σ)} {Adm : G → Prop} {J : σ → Prop}
    (hJ : ∀ g s, Adm g → J s → Deaf (f ·) (h g s) ∧ ∀ H o, May H (h g s) o → J o.2)
    {A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α} (hA : A.Cost (wOff Adm) 0) {s} (hs : J s)
    {L : Log Q R} (hL : ∀ q, f q → L.get q = none) :
    Sylvanite.out (unif R) (den ask ((Prod.fst <$> A.sim (tab f) []).sim (serveStep h) s)) L =
      Sylvanite.out (unif R) (den ask (A.sim (serveStep h) s)) L := by
  rw [den_masked hJ hA hs, den_masked hJ ((Cost.sim (cost_tab f Adm) hA []).map _) hs]
  exact out_tab f _ (deaf_masked _ _) A s hL

/-! ### The wrapper is the plain wrapper under the table -/

variable {S : Scheme Q R Leak} (I : Inside S) (made : List (Scheme.Given Leak))
abbrev NoFree (Q : Type) : Q → Prop := fun _ => False
abbrev E (M : Reg Q) (R : Q → Type) (Leak : Type) :=
  Comp ((Op R M ⊕ Q) ⊕ Call (NoFree Q)) (SumR (SumR OpR R) (Call.Ans R Leak))

def Inside.part (o : β × I.State) : (β × I.plain.State) × Log Q R := ((o.1, I.drop o.2), o.2.table)

theorem Inside.run_tab (c : Comp Q R β) (s : I.State) :
    Comp.sim (tab (I.foreign (refs made))) (I.plain.run (M := M) (free := NoFree Q) made c (I.drop s)) s.table =
      I.part <$> (I.run (M := M) (free := NoFree Q) made c s) := by
  have key : ∀ T, Comp.sim (tab (I.foreign (refs made)))
      (alone (hon (c.sim (I.plain.look made s.patch) [])) : Env (qrom R M) (NoFree Q) Leak _) T =
      (fun o => ((o.1, []), o.2)) <$>
        (alone (hon (c.sim (I.look made s.patch) T)) : Env (qrom R M) (NoFree Q) Leak _) := by
    induction c with
    | pure a => intro T; rfl
    | sample p k ih => intro T; exact congrArg (Comp.sample p) (funext fun b => ih b T)
    | query q k ih =>
      intro T
      simp only [sim_query, look]
      cases s.patch.get q with
      | some r => exact ih r T
      | none =>
        by_cases e : I.foreign (refs made) q
        · simp only [e, if_true, Bool.false_eq_true, if_false]
          refine Eq.trans (?_ : _ = tab (I.foreign (refs made)) (.inl (.inr q)) T >>= fun o =>
            Comp.sim (tab (I.foreign (refs made))) (alone (hon ((k o.1).sim (I.plain.look made s.patch) [])) :
              Env (qrom R M) (NoFree Q) Leak _) o.2) ?_
          · rfl
          simp only [tab, e, if_true]
          exact congrArg (Comp.sample _) (funext fun b => ih _ _)
        · simp only [e, Bool.false_eq_true, if_false]
          refine Eq.trans (?_ : _ = tab (I.foreign (refs made)) (.inl (.inr q)) T >>= fun o =>
            Comp.sim (tab (I.foreign (refs made))) (alone (hon ((k o.1).sim (I.plain.look made s.patch) [])) :
              Env (qrom R M) (NoFree Q) Leak _) o.2) ?_
          · rfl
          simp only [tab, e, Bool.false_eq_true, if_false]
          exact congrArg (Comp.query _) (funext fun b => ih _ _)
  unfold Inside.run
  erw [sim_map, key, Functor.map_map, Functor.map_map]
  rfl

theorem ite_both {c : Prop} [Decidable c] {A B X : Type _} (F : A → X) (G : B → X) {a a' b b'}
    (h : F a = G b) (h' : F a' = G b') : F (if c then a else a') = G (if c then b else b') := by
  split_ifs; exacts [h, h']

theorem Inside.answer_tab (lim : ℕ∞) (q : Call (NoFree Q)) (s : I.State) :
    Comp.sim (tab (I.foreign (refs made))) (I.plain.answer (M := M) made lim q (I.drop s)) s.table =
      I.part <$> (I.answer (M := M) made lim q s) := by
  have live : ∀ i (q : Call (NoFree Q)) d, Comp.sim (tab (I.foreign (refs made)))
      (I.plain.onLive (M := M) (I.drop s) i q d) s.table = I.part <$> (I.onLive (M := M) s i q d) := by
    intro i q d
    by_cases e : (s.live.getD i none).isSome
    · rw [onLive, onLive, if_pos e, if_pos (by exact e)]; rfl
    · rw [onLive, onLive, if_neg e, if_neg (by exact e)]; rfl
  rcases q with ⟨q, h⟩ | src | i | i | ⟨i, t, r⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact h.elim
  · rfl
  iterate 5 exact live ..
  · simp only [answer]
    erw [sim_bind, run_tab, bind_map_left, map_bind]
    congr 1; funext o
    simp only [part, sort]
    cases o.1.2 with
    | none => rfl
    | some ck =>
      exact ite_both (fun c => Comp.sim (tab (I.foreign (refs made))) c _) (I.part <$> ·) rfl (ite_both (fun c => Comp.sim (tab (I.foreign (refs made))) c _) (I.part <$> ·) rfl rfl)
  · simp only [answer]
    refine ite_both (fun c => Comp.sim (tab (I.foreign (refs made))) c _) (I.part <$> ·) rfl (ite_both (fun c => Comp.sim (tab (I.foreign (refs made))) c _) (I.part <$> ·) rfl ?_)
    erw [sim_bind, run_tab, bind_map_left, map_bind]; rfl
  · simp only [answer]
    dsimp only [drop]
    rcases s.held[k]?.join with _ | k' | ck
    · rfl
    · rfl
    · dsimp only
      erw [sim_map, I.run_tab made _ s]
      generalize I.run (M := M) (free := NoFree Q) made _ s = c
      induction c with
      | pure a => rfl
      | query q k ih => exact congrArg (Comp.query q) (funext ih)
      | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  · simp only [answer]
    dsimp only [drop]
    rcases s.sessions[j]?.join with _ | e
    · rfl
    refine ite_both (fun c => Comp.sim (tab (I.foreign (refs made))) c _) (I.part <$> ·) rfl ?_
    rcases e with j' | st
    · rfl
    · dsimp only
      erw [sim_map, sim_map, I.run_tab made _ s]
      generalize I.run (M := M) (free := NoFree Q) made _ s = c
      induction c with
      | pure a => rfl
      | query q k ih => exact congrArg (Comp.query q) (funext ih)
      | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem overQuery_append (P T : Log Q R) (q : Query R M) :
    overQuery T (overQuery (P ++ []) q) = overQuery (P ++ T) q := by
  have g : ∀ c, Log.get (P ++ T) c = (P.get c).or (T.get c) := fun c => List.dlookup_append ..
  unfold overQuery
  congr 1
  · funext w
    dsimp only
    cases q.at' w with
    | none => rfl
    | some c => cases e : P.get c <;> cases e' : T.get c <;> simp [g, e, e', Option.filter]
  · funext H
    refine congrArg q.σ (funext fun c => ?_)
    cases e : P.get c <;> simp [g, e]

theorem Inside.step_tab {τ} (g : ∀ x, τ → PMF (SumR (SumR OpR R) (Call.Ans R Leak) x × τ)) (lim : ℕ∞)
    (x : (Op R M ⊕ Q) ⊕ Call (NoFree Q)) (s : I.State) (t : τ) :
    (Comp.sim (tab (I.foreign (refs made))) (I.plain.step (M := M) made lim x (I.drop s)) s.table).run g t =
      Comp.run g (I.part <$> (I.step (M := M) made lim x s)) t := by
  rcases x with ((J | q) | q) | c
  · rfl
  · have e : List.filter (I.plain.foreign (refs made)) M.D.toList = [] := by simp
    simp only [step, e]
    refine (PMF.pure_bind _ _).trans ?_
    refine congrArg (Comp.run g · t) (congrArg (Comp.sample _) (funext fun o => ?_))
    exact congrArg (fun z => Comp.query (R := SumR (SumR OpR R) (Call.Ans R Leak)) (.inl (.inl (.query z)))
      fun r => .pure (I.part (r, { s with table := o.2 }))) (overQuery_append s.patch o.2 q)
  · exact congrArg (Comp.run g · t) (I.run_tab made _ s)
  · exact congrArg (Comp.run g · t) (I.answer_tab made lim c s)

theorem Inside.sim_tab {τ} (g : ∀ x, τ → PMF (SumR (SumR OpR R) (Call.Ans R Leak) x × τ)) (lim : ℕ∞)
    (Z : E M R Leak α) (s : I.State) (t : τ) :
    ((Z.sim (I.plain.step (M := M) made lim) (I.drop s)).sim (tab (I.foreign (refs made))) s.table).run g t =
      Comp.run g (I.part <$> Z.sim (I.step (M := M) made lim) s) t := by
  induction Z generalizing s t with
  | pure a => rfl
  | sample p k ih => exact congrArg (PMF.bind p) (funext fun b => ih b s t)
  | query x k ih =>
    erw [sim_query, sim_query, sim_bind, run_bind, I.step_tab, run_map, PMF.bind_map, map_bind, run_bind]
    exact congrArg _ (funext fun o => ih _ _ _)

/-! ### The parties outside -/

/-- The calls that the wrapper makes once it has its keys. -/
def Adm (l : List Bytes) : Call (NoFree Q) → Prop
  | .key _ => False
  | .cli (.load (.full _ r)) => ∃ r' ∈ l, r = some r'
  | .cli (.load (.short _ r)) => r ∈ l
  | _ => True

def Listed (Ok : List Bytes → S.St → Prop) (l : List Bytes) (s : S.Servers × S.Clients) : Prop :=
  (∀ k, some k ∈ s.1.keys → S.ref k.1 ∈ l) ∧ (∀ k, some k ∈ s.2.keys → S.cref k ∈ l) ∧
    ∀ e, some e ∈ s.2.sessions → Ok l e.2

theorem Inside.cost_step (lim : ℕ∞) (x : (Op R M ⊕ Q) ⊕ Call (NoFree Q)) (s : I.State) :
    Comp.Cost (wOff (Adm (refs made))) (I.step (M := M) made lim x s) 0 := by
  have out : ∀ q : Call (NoFree Q), Adm (refs made) q →
      Comp.Cost (wOff (R := R) (M := M) (Adm (refs made))) (Inside.out (R := R) (M := M) (Leak := Leak) q) 0 :=
    fun q h => (Cost.ask _).mono (if_pos h).le
  have run : ∀ {β} (c : Comp Q R β) s, Comp.Cost (wOff (Adm (refs made)))
      (I.run (M := M) (free := NoFree Q) made c s) 0 := fun c s =>
    Cost.map (Cost.subst (w := fun _ => 0) (w' := wOff (R := R) (M := M) (Adm (refs made)))
      (fun q => Cost.ask (Sum.inl q)) (Cost.zero _)) _
  have live : ∀ i q d, Adm (refs made) q →
      Comp.Cost (wOff (Adm (refs made))) (I.onLive (M := M) s i q d) 0 := fun i q d h => by
    unfold onLive; split_ifs
    exacts [(out q h).map _, .pure ..]
  rcases x with ((J | q) | q) | c
  · exact (Cost.ask _).map _
  · exact .sample _ _ _ fun _ => (Cost.ask _).map _
  · exact run ..
  rcases c with ⟨q, h⟩ | src | i | i | ⟨i, t, r⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact h.elim
  · exact .pure ..
  · exact live i (.corrupt i) none trivial
  · exact live i (.upkeep i) ([], none) trivial
  · exact live i (.eval i t r) ([], none) trivial
  · exact live i (.value i t x) ([], none) trivial
  · exact live i (.check i t x y) ([], false) trivial
  · refine Cost.bind (n := 0) (m := 0) (run ..) fun o => ?_
    simp only [sort]
    cases o.1.2 with
    | none => exact .pure ..
    | some ck =>
      dsimp only
      split_ifs with h
      exacts [(out (.cli (.load (.full pk (some _)))) ⟨_, h, rfl⟩).map _, .pure .., .pure ..]
  · simp only [step, answer]
    split_ifs with h
    exacts [(out (.cli (.load (.short sh r))) h).map _,
      Cost.bind (n := 0) (m := 0) (run ..) fun _ => .pure .., .pure ..]
  · simp only [step, answer]
    rcases s.held[k]?.join with _ | k' | ck
    exacts [.pure .., (out (.cli (.start k' t xs)) trivial).map _, (run ..).map _]
  · simp only [step, answer]
    rcases s.sessions[j]?.join with _ | e
    · exact .pure ..
    dsimp only
    split_ifs
    · exact .pure ..
    rcases e with j' | st
    exacts [((out (.cli (.finish j' r)) trivial).map _).map _, ((run ..).map _).map _]

variable {fgn : List Bytes → Q → Bool} {Ok : List Bytes → S.St → Prop}

private theorem may_map {H : ∀ q, R q} {c : Comp Q R α} {f : α → β} {b} (h : May H (f <$> c) b) :
    ∃ a, May H c a ∧ f a = b := by
  rw [May, eval_map] at h; exact (PMF.mem_support_map_iff _ _ _).1 h
private theorem may_bind {H : ∀ q, R q} {c : Comp Q R α} {f : α → Comp Q R β} {b} (h : May H (c >>= f) b) :
    ∃ a, May H c a ∧ May H (f a) b := by
  rw [May, eval_bind] at h; exact (PMF.mem_support_bind_iff _ _ _).1 h
private theorem may_pure {H : ∀ q, R q} {a b : α} (h : May H (Comp.pure a : Comp Q R α) b) : b = a :=
  (PMF.mem_support_pure_iff _ _).1 h

theorem Avoid.parties (h : Avoid S fgn Ok) (l : List Bytes) (g : Call (NoFree Q)) (s) (ha : Adm l g)
    (hs : Listed Ok l s) : Deaf (fgn l ·) (parties S ⊤ g s) ∧
      ∀ H o, May H (parties S ⊤ g s) o → Listed Ok l o.2 := by
  have key : ∀ {β} i (d : β) c, (∀ sk pk, S.ref sk ∈ l → Deaf (fgn l ·) (c sk pk)) →
      Deaf (fgn l ·) ((fun o => (o.1, o.2, s.2)) <$> S.onKey s.1 i d c) ∧
      ∀ H o, May H ((fun o => (o.1, o.2, s.2)) <$> S.onKey s.1 i d c) o → Listed Ok l o.2 := by
    intro β i d c hc
    unfold Scheme.onKey
    split
    · rename_i k e
      refine ⟨((hc k.1 k.2 (hs.1 _ (List.mem_of_getElem? e))).map _).map _, fun H o ho => ?_⟩
      obtain ⟨a, ha, rfl⟩ := may_map ho
      obtain ⟨a, -, rfl⟩ := may_map ha
      exact hs
    · exact ⟨.pure _, fun H o ho => by cases may_pure ho; exact hs⟩
  have same : ∀ {β} (a : β), Deaf (fgn l ·) (Comp.pure (a, s) : Comp Q R _) ∧
      ∀ H o, May H (Comp.pure (a, s) : Comp Q R _) o → Listed Ok l o.2 :=
    fun a => ⟨.pure _, fun H o ho => by cases may_pure ho; exact hs⟩
  obtain ⟨h1, h2, h3⟩ := hs
  rcases g with ⟨q, e⟩ | src | i | i | ⟨i, t, r⟩ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact e.elim
  · exact ha.elim
  · exact key i none (fun sk _ => pure (some (S.secret sk))) fun _ _ _ => .pure _
  · exact key _ _ _ fun _ _ e => (h.upkeep _ _ e).map _
  · exact key _ _ _ fun _ _ e => (h.blindEval _ _ _ _ e).map _
  · exact key _ _ _ fun _ _ e => (h.evaluate _ _ _ _ e).map _
  · exact key _ _ _ fun _ _ e => (h.verify _ _ _ _ _ e).map _
  · obtain ⟨r, hr, rfl⟩ := ha
    refine ⟨((h.validate l pk _).bind fun _ => .pure _).map _, fun H o ho => ?_⟩
    obtain ⟨a, ha, rfl⟩ := may_map ho
    obtain ⟨⟨b, ck⟩, hb, ha⟩ := may_bind ha
    cases may_pure ha
    refine ⟨h1, fun k hk => ?_, h3⟩
    rcases List.mem_append.1 hk with e | e
    · exact h2 _ e
    · cases List.mem_singleton.1 e; exact h.pinned _ _ _ _ _ hb ▸ hr
  · simp only [Uc.parties, Scheme.clients]
    split_ifs
    swap
    · refine ⟨.pure _, fun H o ho => ?_⟩
      cases may_pure ho
      exact ⟨h1, fun k hk => h2 k (by simpa using hk), h3⟩
    refine ⟨((h.stored l sh r).bind fun _ => .pure _).map _, fun H o ho => ?_⟩
    obtain ⟨a, ha', rfl⟩ := may_map ho
    obtain ⟨⟨b, ck⟩, hb, ha'⟩ := may_bind ha'
    cases may_pure ha'
    refine ⟨h1, fun k hk => ?_, h3⟩
    rcases List.mem_append.1 hk with e | e
    · exact h2 _ e
    · cases List.mem_singleton.1 e; exact h.pinnedShort _ _ _ _ _ hb ▸ ha
  · simp only [Uc.parties, Scheme.clients]
    split
    · rename_i ck e
      have := h.blind l ck t xs (h2 _ (List.mem_of_getElem? e))
      refine ⟨(this.1.bind fun _ => .pure _).map _, fun H o ho => ?_⟩
      obtain ⟨a, ha', rfl⟩ := may_map ho
      obtain ⟨⟨b, o⟩, hb, ha'⟩ := may_bind ha'
      cases may_pure ha'
      refine ⟨h1, h2, fun k hk => ?_⟩
      rcases List.mem_append.1 hk with e | e
      · exact h3 _ e
      · cases o with
        | none => simp at e
        | some o => cases List.mem_singleton.1 e; exact this.2 _ _ _ hb
    · refine ⟨.pure _, fun H o ho => ?_⟩
      cases may_pure ho
      exact ⟨h1, h2, fun k hk => h3 k (by simpa using hk)⟩
  · simp only [Uc.parties, Scheme.clients]
    split
    · rename_i a st e
      have := h.finalize l st r (h3 _ (List.mem_of_getElem? e))
      split_ifs
      · exact same _
      refine ⟨(this.1.bind fun _ => .pure _).map _, fun H o ho => ?_⟩
      obtain ⟨a, ha', rfl⟩ := may_map ho
      obtain ⟨⟨⟨b, y⟩, o⟩, hb, ha'⟩ := may_bind ha'
      cases may_pure ha'
      refine ⟨h1, h2, fun k hk => ?_⟩
      rcases List.mem_or_eq_of_mem_set hk with e | e
      · exact h3 _ e
      · cases e; exact this.2 _ _ hb
    · exact same _

/-! ### The keys phase -/

variable (S) in
/-- The keys, as the parties make them. -/
noncomputable def keyPhase : ℕ → S.Servers × S.Clients →
    Comp Q R (List (Scheme.Given Leak) × (S.Servers × S.Clients))
  | 0, s => .pure ([], s)
  | u + 1, s => keyPhase u s >>= fun o =>
      (fun r => (o.1 ++ [r.1], r.2)) <$> parties (free := NoFree Q) S ⊤ (.key none) o.2

theorem serve_keys (u : ℕ) (s) : Comp.sim (serveStep (parties S ⊤))
    (Inside.keys (M := M) (free := NoFree Q) (Leak := Leak) u) s = liftR (keyPhase S u s) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Inside.keys, keyPhase]
    erw [sim_bind, ih, liftR, liftR, subst_bind]
    congr 1; funext o
    erw [sim_map, subst_map, sim_ask]; rfl

theorem Avoid.deaf_keys (h : Avoid S fgn Ok) (u s) : Deaf (fun q => ∃ l, fgn l q) (keyPhase S u s) := by
  induction u with
  | zero => exact .pure _
  | succ u ih =>
    refine ih.bind fun o => .map (.map (.bind (.map (.coin _) _) fun a => ?_) _) _
    obtain ⟨_ | a, s⟩ := a
    exacts [.pure _, (h.keyGen _).bind fun _ => .pure _]

theorem listed_keys {H u o} (ho : May H (keyPhase S u ({}, {})) o) :
    (∀ k, some k ∈ o.2.1.keys → S.ref k.1 ∈ Inside.refs o.1) ∧ o.2.2 = {} := by
  induction u generalizing o with
  | zero => cases may_pure ho; exact ⟨by simp, rfl⟩
  | succ u ih =>
    obtain ⟨a, ha, ho⟩ := may_bind ho
    obtain ⟨b, hb, rfl⟩ := may_map ho
    obtain ⟨c, hc, rfl⟩ := may_map hb
    obtain ⟨d, hd, hc⟩ := may_bind hc
    obtain ⟨e, -, rfl⟩ := may_map hd
    obtain ⟨⟨l, k⟩, -, hc⟩ := may_bind hc
    cases may_pure hc
    refine ⟨fun k' hk => ?_, (ih ha).2⟩
    rcases List.mem_append.1 hk with e | e
    · simpa [Inside.refs] using Or.inl (by simpa [Inside.refs] using (ih ha).1 _ e)
    · cases List.mem_singleton.1 e; simp [Inside.refs]

theorem den_liftR_bind {Y : Type} {RY : Y → Type} (hash : ∀ q, Comp Y RY (R q)) (c : Comp Y RY α)
    (k : α → Prog R M Y RY β) : den hash (liftR c >>= k) = c >>= fun a => den hash (k a) := by
  simp only [den, sim_bind, sim_step_liftR, bind_map_left, map_bind]

open Classical in
/-- The program with a fixed answer in `p`. -/
noncomputable def mute (p : Q → Prop) (c : Comp Q R α) : Comp Q R α :=
  c.subst fun q => if p q then .pure (Classical.arbitrary _) else ask q

theorem Deaf.mute {p : Q → Prop} {c : Comp Q R α} (h : Deaf p c) (H) : (mute p c).eval H = c.eval H := by
  classical
  rw [Uc.mute, eval_subst_of (H := fun q => if p q then Classical.arbitrary _ else H q) _ _ fun q => by
    split_ifs <;> simp]
  exact h _ _ fun q hq => if_neg hq

theorem mute_none (p : Q → Prop) (c : Comp Q R α) {o} (ho : o ∈ ((mute p c).run (ro (unif R)) []).support)
    {q} (hq : p q) : o.2.get q = none := by
  rw [mute, run_subst] at ho
  refine run_inv _ (fun L : Log Q R => L.get q = none) (fun x L hL o ho => ?_) c [] rfl o ho
  split_ifs at ho with e
  · cases (PMF.mem_support_pure_iff _ _).1 ho; exact hL
  · rw [run_ask] at ho
    exact ((ro_facts ho).2 q (by rintro rfl; exact e hq)).trans hL

/-- **Localisation.** -/
theorem Inside.local_law (h : Avoid S I.foreign Ok) (u : ℕ) (lim : ℕ∞)
    (Z : Env (qrom R M) (NoFree Q) Leak α) :
    (Uc.real S ⊤ (I.env u lim Z)).map (Prod.map id I.drop) = Uc.real S ⊤ (I.plain.env u lim Z) := by
  have open' : ∀ {γ} (f : List (Scheme.Given Leak) → E M R Leak γ),
      Uc.real S ⊤ (Inside.keys (M := M) (free := NoFree Q) u >>= f) =
      ((mute (fun q => ∃ l, I.foreign l q) (keyPhase S u ({}, {}))).run (ro (unif R)) []).bind fun o =>
        (Sylvanite.out (unif R) (den ask ((f o.1.1).sim (serveStep (parties S ⊤)) o.1.2)) o.2).map Prod.fst := by
    intro γ f
    rw [Uc.real, run_map', Local.serve_eq]
    erw [qrom_run, sim_bind, serve_keys, den_liftR_bind]
    rw [out_congr_eval (L' := []) (c' := mute (fun q => ∃ l, I.foreign l q) (keyPhase S u ({}, {})) >>= fun o =>
      den ask ((f o.1).sim (serveStep (parties S ⊤)) o.2)) fun H => by
        rw [eval_bind, eval_bind, (h.deaf_keys u _).mute]]
    simp only [Sylvanite.out, run_bind, PMF.map_bind]
  erw [open', open', PMF.map_bind]
  refine bind_congr_support _ fun o ho => ?_
  obtain ⟨H, hH⟩ : ∃ H, May H (keyPhase S u ({}, {})) o.1 :=
    ⟨o.2.overlay fun _ => Classical.arbitrary _, by
      rw [May, ← (h.deaf_keys u _).mute]
      exact mem_eval_of_run _ _ _ o ho _ fun q r e => by simp [Log.overlay, e]⟩
  obtain ⟨h1, h2⟩ := listed_keys hH
  erw [← out_tab' (I.foreign (refs o.1.1)) (h.parties _) (Cost.sim (w := fun _ => 0) (I.plain.cost_step _ lim)
    (Cost.zero Z) {}) (s := o.1.2) ⟨h1, by simp [h2], by simp [h2]⟩ fun q hq => mute_none _ _ ho ⟨_, hq⟩,
    PMF.map_comp]
  have := out_congr_eval (L := o.2) (L' := o.2)
    (c := den ask ((Prod.fst <$> (Z.sim (I.plain.step (M := M) o.1.1 lim) {}).sim (tab (I.foreign (refs o.1.1))) []).sim
      (serveStep (parties S ⊤)) o.1.2))
    (c' := Prod.map (Prod.map id I.drop) id <$>
      den ask ((Z.sim (I.step (M := M) o.1.1 lim) {}).sim (serveStep (parties S ⊤)) o.1.2)) fun H => by
    rw [eval_map, eval_den, eval_den, evalAt_serve, run_map]
    erw [evalAt_serve, I.sim_tab o.1.1 _ lim Z {}, run_map]
    simp only [PMF.map_comp]; rfl
  erw [this]
  simp only [Sylvanite.out, run_map, PMF.map_comp]; rfl

/-- For events that do not mention the table. -/
theorem Inside.local_pr (h : Avoid S I.foreign Ok) (u : ℕ) (lim : ℕ∞)
    (Z : Env (qrom R M) (NoFree Q) Leak α) (E : α × I.plain.State → Prop) :
    Pr (Uc.real S ⊤ (I.plain.env u lim Z)) E =
      Pr (Uc.real S ⊤ (I.env u lim Z)) fun o => E (o.1, I.drop o.2) := by
  rw [← I.local_law h, Privacy.Pr_map]; rfl

end Sylvanite.Final.Uc
