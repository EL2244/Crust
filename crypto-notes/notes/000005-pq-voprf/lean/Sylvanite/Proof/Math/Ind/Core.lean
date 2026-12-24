import Sylvanite.Proof.Math.Ind.Tie
import Sylvanite.Proof.Math.Final.ClientLim
import Sylvanite.Proof.Math.Tokens.Bis
import Sylvanite.Proof.Math.Sponge.Transfer
/-! The clients of the OPRF against `core`, from simulation and key binding. -/
open ENNReal
namespace Sylvanite.Ind
open Final Final.Model Final.Scheme Final.Cl Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M M' : Model Q R} {ok : (∀ q, R q) → Prop}

/-- Starts every session under the first key that was validated with its reference. -/
def first : ∀ q : Cli (List Bytes), Refs × List (Bytes × ℕ) → Env M Leak (q.Ans Leak × Refs × List (Bytes × ℕ))
  | .load (.full pk ref), s => (fun o => (o, s.1 ++ [o.2], s.2 ++ o.2.toList.map (·, s.1.length))) <$>
      call (RG := Cli.Ans Leak) (.load (.full pk ref))
  | .load (.short sh ref), s => (fun o => ((o.1, o.2.filter (· = ref)), s.1 ++ [o.2.filter (· = ref)], s.2)) <$>
      call (RG := Cli.Ans Leak) (.load (.short sh ref))
  | .start k t xs, s => (·, s) <$> call (RG := Cli.Ans Leak)
      (.start (((s.1.getD k none).bind (s.2.lookup ·)).getD s.1.length) t xs)
  | .finish j r, s => (·, s) <$> call (RG := Cli.Ans Leak) (.finish j r)

def firstly (A : Env M Leak α) : Env M Leak α := Prod.fst <$> wrap first A ([], [])

/-- `firstly` costs nothing, for weights that do not depend on the key's number. -/
theorem cost_firstly {u : M.E ⊕ Q → ℕ} {w : Cli (List Bytes) → ℕ}
    (hs : ∀ k k' t x, w (.start k t x) = w (.start k' t x)) {A : Env M Leak α} {n}
    (h : A.Cost (Sum.elim u w) n) : (firstly A).Cost (Sum.elim u w) n := by
  rw [firstly, wrap_eq]
  refine Cost.map (Cost.sim ?_ h _) _
  rintro (q | ((⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩)) s
  · exact Cost.map (Cost.ask ..) _
  · exact Cost.map (Cost.ask ..) _
  · exact Cost.map (Cost.ask ..) _
  · exact Cost.mono (Cost.map (Cost.ask ..) _) (hs ..).le
  · exact Cost.map (Cost.ask ..) _

theorem cost_limit {u : M.E ⊕ Q → ℕ} {w : Cli (List Bytes) → ℕ} (lim) {A : Env M Leak α} {n}
    (h : A.Cost (Sum.elim u w) n) : (Prod.fst <$> wrap (limit lim) A 0).Cost (Sum.elim u w) n := by
  rw [wrap_eq]
  refine Cost.map (Cost.sim ?_ h _) _
  rintro (q | (l | ⟨k, t, x⟩ | ⟨j, r⟩)) s
  · exact Cost.map (Cost.ask ..) _
  · exact Cost.map (Cost.ask ..) _
  · exact Cost.map (Cost.ask ..) _
  · simp only [wrapH, limit]
    split_ifs
    exacts [.pure .., Cost.map (Cost.ask ..) _]

variable (T : Scheme Q R Leak)

/-- `first` in front of the clients. -/
def firsted (lim : ℕ∞) : ∀ q : Cli (List Bytes), (Refs × List (Bytes × ℕ)) × T.Clients →
    Comp Q R (q.Ans Leak × (Refs × List (Bytes × ℕ)) × T.Clients)
  | .load (.full pk ref), (s, c) => (fun o => (o.1,
      (s.1 ++ [o.1.2], s.2 ++ o.1.2.toList.map (·, s.1.length)), o.2)) <$> T.clients lim (.load (.full pk ref)) c
  | .load (.short sh ref), (s, c) => (fun o => ((o.1.1, o.1.2.filter (· = ref)),
      (s.1 ++ [o.1.2.filter (· = ref)], s.2), o.2)) <$> T.clients lim (.load (.short sh ref)) c
  | .start k t xs, (s, c) => (fun o => (o.1, s, o.2)) <$>
      T.clients lim (.start (((s.1.getD k none).bind (s.2.lookup ·)).getD s.1.length) t xs) c
  | .finish j r, (s, c) => (fun o => (o.1, s, o.2)) <$> T.clients lim (.finish j r) c

def Firsted (s : (Refs × List (Bytes × ℕ)) × T.Clients) (c : Canon T.CK T.St) : Prop :=
  s.1.1 = c.refs ∧ s.1.1.length = s.2.keys.length ∧ s.2.sessions = c.sessions ∧
    s.2.rejected = c.rejected ∧ s.2.valid.map Prod.fst = c.tbl.map Prod.fst ∧ List.Forall₂
      (fun x y => x.1 = y.1 ∧ s.2.keys[x.2]? = some (some y.2.2)) s.1.2 c.tbl

theorem firsted_step {lim} (q s c) (h : Firsted T s c) :
    Tok.Bis (fun o o' => o.1 = o'.1 ∧ Firsted T o.2 o'.2) (firsted T lim q s) (T.canon lim q c) := by
  obtain ⟨⟨refs, tbl⟩, s⟩ := s
  obtain ⟨hf, hn, hs, hr, hv, hT⟩ := h
  dsimp only at hf hn hs hr hv hT
  subst hf
  have grow : ∀ l, List.Forall₂ (fun x y => x.1 = y.1 ∧ (s.keys ++ l)[x.2]? = some (some y.2.2)) tbl c.tbl :=
    fun l => hT.imp fun a b e => ⟨e.1, by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e.2).1, e.2]⟩
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [firsted, clients, canon]
  · simp only [map_bind, map_pure]
    refine Tok.Bis.same _ fun o => .pure ⟨rfl, rfl, by simp [hn], hs, hr, ?_, List.rel_append (grow _) ?_⟩
    · obtain ⟨l, _ | k⟩ := o <;> simp [hv]
    · obtain ⟨l, _ | k⟩ := o <;> simp [hn]
  · rw [hv]
    split_ifs
    · simp only [map_bind, map_pure]
      exact Tok.Bis.same _ fun o => .pure ⟨rfl, rfl, by simp [hn], hs, hr, hv, grow _⟩
    · exact .pure ⟨rfl, rfl, by simp [hn], hs, hr, hv, grow _⟩
  · have : s.keys[((c.refs.getD k none).bind (tbl.lookup ·)).getD c.refs.length]? =
        (c.key k).map some := by
      unfold Canon.key
      cases c.refs.getD k none with
      | none => simp [hn]
      | some ρ =>
        have := lookup_rel (r := fun i (y : Bytes × T.CK) => s.keys[i]? = some (some y.2)) hT ρ
        simp only [Option.bind_some]
        generalize tbl.lookup ρ = a, c.tbl.lookup ρ = b at this
        cases this with
        | none => simp [hn]
        | some e => simpa using e
    rw [this]
    cases c.key k with
    | none => exact .pure ⟨rfl, rfl, hn, by simp [hs], hr, hv, hT⟩
    | some ck =>
      simp only [Option.map_some, map_bind, map_pure]
      exact Tok.Bis.same _ fun o => .pure ⟨rfl, rfl, hn, by simp [hs], hr, hv, hT⟩
  · rw [← hs, ← hr]
    rcases s.sessions[j]? with _ | _ | ⟨a, st⟩
    · exact .pure ⟨rfl, rfl, hn, hs, hr, hv, hT⟩
    · exact .pure ⟨rfl, rfl, hn, hs, hr, hv, hT⟩
    · dsimp only
      split_ifs
      · exact .pure ⟨rfl, rfl, hn, hs, hr, hv, hT⟩
      · simp only [map_bind, map_pure]
        exact Tok.Bis.same _ fun o => .pure ⟨rfl, rfl, hn, rfl, rfl, hv, hT⟩

theorem bis_hon {β : Type} {Φ : α → β → Prop} {c : Comp Q R α} {c' : Comp Q R β} (h : Tok.Bis Φ c c') :
    Tok.Bis Φ (hon c : M.Prog α) (hon c') := by
  induction h with
  | pure h => exact .pure h
  | query q _ ih => exact .query (R := SumR M.RE R) (.inr q) ih
  | sample p _ ih => exact .sample p ih

/-- Parties that ask the same and answer the same. -/
theorem serve_bis {G σ τ : Type} {RG : G → Type} {h : ∀ q, σ → Comp Q R (RG q × σ)}
    {h' : ∀ q, τ → Comp Q R (RG q × τ)} (I : σ → τ → Prop)
    (step : ∀ q s t, I s t → Tok.Bis (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (h q s) (h' q t))
    (A : M.Adv G RG α) {s t} (hs : I s t) : Prod.fst <$> serve h A s = Prod.fst <$> serve h' A t := by
  refine (Tok.Bis.map (Φ := fun o o' => o.1 = o'.1) ?_ fun _ _ e => e).eq
  induction A generalizing s t with
  | pure a => exact .pure rfl
  | query q f ih =>
    rcases q with q | q
    · exact .query _ fun r => ih r hs
    · exact (bis_hon (step q s t hs)).bind fun a b e => e.1 ▸ ih a.1 e.2
  | sample p f ih => exact .sample p fun r => ih r hs

theorem withCanon_first (lim : ℕ∞) (A : Env M Leak α) : T.withCanon lim A = T.withClients lim (firstly A) := by
  rw [withClients, firstly, serve_map, serve_wrap_of _ _ (firsted T lim), Functor.map_map, Functor.map_map]
  · exact congrArg _ (serve_bis (Firsted T) (firsted_step T) A ⟨rfl, rfl, rfl, rfl, rfl, .nil⟩).symm
  · rintro ((⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩) ⟨s, c⟩ <;> simp [first, firsted]

theorem keyBad_limit (good) (lim : ℕ∞) (A : Env M Leak α) :
    T.keyBad good lim A = T.keyAdv good (Prod.fst <$> wrap (limit lim) A 0) := by
  have := drive_map_state (M := M) (g := fun q s => hon (T.clients lim q s))
    (g' := through (limit lim) fun q s => hon (T.clients ⊤ q s)) (fun s => (s.rejected, s)) ?_ A {}
  · rw [keyAdv_eq, keyBad, keyBad, serve_map, serve_wrap, this, serve_eq_drive]
    simp only [bind_map_left]
  intro q s
  rw [through_serve]
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [limit]
  · simp [clients]
  · simp only [serve_map, serve_call, clients]; split_ifs <;> simp
  · simp only [serve_map, serve_call, clients]; split <;> simp
  · by_cases c : lim ≤ s.rejected
    · simp only [if_pos c, clients]; split <;> simp
    · simp only [if_neg c, serve_map, serve_call, clients]; split <;> simp

/-! ### `core` -/

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {S : Scheme Q R Leak} (X : S.ClientSim) (e : Bool)

def Backed (c : SimCanon X) (s : Back X) : Prop :=
  c.refs = s.1.1 ∧ s.2.keys = c.tbl.map (fun x => (x.1, x.2.2)) ∧ c.rejected = s.2.rejected ∧
    s.2.sessions = c.sessions.map (Option.map (·.2.2)) ∧ s.1.2.length = c.sessions.length ∧
    ∀ (j : ℕ) x, c.sessions[j]? = some (some x) →
      ∃ ρ, s.1.2[j]? = some (ρ, x.2.1.2) ∧ s.2.keys.lookup ρ = some x.2.1.1

theorem flat_values {lim ρ t ck} {c : Blinded S.CK X.St} (h : c.keys.lookup ρ = some ck) (l : List (Bytes × X.Dev)) :
    flat (core X e lim) (l.mapM fun xd => call (RG := Core.Ans Leak) (.value ρ t xd.2 xd.1)) c =
      (·, c) <$> l.mapM fun xd => (·.getD []) <$> X.fn ck xd.2 t xd.1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, flat_bind, flat_call, core, h, bind_map_left, ih, map_bind,
      flat_pure', map_pure]

theorem backed_step {lim} (q c s) (h : Backed X c s) :
    Tok.Bis (fun o o' => o.1 = o'.1 ∧ Backed X o.2 o'.2) (simCanon X e lim q c) (back X e lim q s) := by
  obtain ⟨⟨refs, ss⟩, b⟩ := s
  obtain ⟨hf, hk, hr, hs, hl, hx⟩ := h
  dsimp only at hf hk hr hs hl hx
  subst hf
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · simp only [back_load, simCanon, canon, core, Functor.map_map]
    refine (Tok.Bis.refl _).map ?_
    rintro o _ rfl
    refine ⟨rfl, rfl, by simp [hk], hr, hs, hl, fun j x e => ?_⟩
    obtain ⟨ρ, a, b⟩ := hx j x e
    exact ⟨ρ, a, lookup_append_of b⟩
  · simp only [back_load, simCanon, canon, core, hk, List.map_map, Function.comp_def]
    split_ifs
    · rw [Functor.map_map]
      exact (Tok.Bis.refl _).map (by rintro o _ rfl; exact ⟨rfl, rfl, hk, hr, hs, hl, hx⟩)
    · exact .pure ⟨rfl, rfl, hk, hr, hs, hl, hx⟩
  · have key : (c.refs.getD k none).bind (b.keys.lookup ·) = c.key k := by
      rw [hk, Canon.key]; cases c.refs.getD k none <;> simp [lookup_map (fun x : Bytes × S.CK => x.2)]
    have snoc : ∀ (u : Option ((Bytes × Bytes × List Bytes) × Info S × X.St)),
        (∀ x, u = some x → x.2.1.2 = (t, xs) ∧ c.key k = some x.2.1.1) → ∀ (j : ℕ) x,
        (c.sessions ++ [u])[j]? = some (some x) → ∃ ρ, (ss ++ [((c.refs.getD k none).getD [], t, xs)])[j]? =
          some (ρ, x.2.1.2) ∧ b.keys.lookup ρ = some x.2.1.1 := fun u hu j x e => by
      by_cases g : j < c.sessions.length
      · rw [List.getElem?_append_left g] at e
        rw [List.getElem?_append_left (hl ▸ g)]; exact hx j x e
      · rw [List.getElem?_append_right (not_lt.1 g)] at e
        rw [List.getElem?_append_right (hl ▸ not_lt.1 g), hl]
        cases z : j - c.sessions.length <;> simp only [z] at e ⊢ <;> simp at e
        obtain ⟨a, a'⟩ := hu x e
        rw [← key] at a'
        refine ⟨_, by rw [a]; rfl, ?_⟩
        cases z : c.refs.getD k none <;> simp_all
    simp only [back_start, simCanon, canon, core, key]
    cases z : c.key k with
    | none => exact .pure ⟨rfl, rfl, hk, hr, by simp [hs], by simp [hl], snoc none (by simp)⟩
    | some ck =>
      simp only [simBl, simulated, Functor.map_map]
      refine (Tok.Bis.refl _).map ?_
      rintro ⟨l, o⟩ _ rfl
      refine ⟨by cases o <;> rfl, rfl, hk, hr, by cases o <;> simp [hs], by simp [hl], snoc _ ?_⟩
      cases o <;> simp [z]
  · simp only [back, stack, eager, flat_bind, flat_call, simCanon, canon, core, hs, List.getElem?_map, ← hr]
    rcases z : c.sessions[j]? with _ | _ | ⟨a, ⟨ck, t, xs⟩, st⟩
    · exact .pure ⟨rfl, rfl, hk, hr, hs, hl, hx⟩
    · exact .pure ⟨rfl, rfl, hk, hr, hs, hl, hx⟩
    · obtain ⟨ρ, a1, a2⟩ := hx j _ z
      have keep : ∀ st' (i : ℕ) x, (c.sessions.set j (some (a, (ck, t, xs), st')))[i]? = some (some x) →
          ∃ ρ, ss[i]? = some (ρ, x.2.1.2) ∧ b.keys.lookup ρ = some x.2.1.1 := fun st' i x e => by
        rw [List.getElem?_set] at e
        split_ifs at e with g
        · cases e; exact g ▸ ⟨ρ, a1, a2⟩
        · exact hx i x e
      simp only [Option.map_some]
      by_cases g : lim ≤ c.rejected
      · simp only [if_pos g]; exact .pure ⟨rfl, rfl, hk, hr, hs, hl, hx⟩
      · simp only [if_neg g, simFin, simulated, map_bind, bind_map_left, List.getD_eq_getElem?_getD, a1, Option.getD_some]
        refine Tok.Bis.same _ ?_
        rintro ⟨⟨l, _ | d⟩, st'⟩
        · exact .pure ⟨rfl, rfl, hk, rfl, by simp, by simp [hl], keep _⟩
        · have a3 : ss.getD j default = (ρ, t, xs) := by rw [List.getD_eq_getElem?_getD, a1]; rfl
          simp only [Option.map_some, Option.elim, flat_map]
          erw [a3, flat_values X e (ck := ck) (by exact a2)]
          simp only [Functor.map_map, map_bind, map_pure, List.zip_map_right, List.mapM_map]
          refine Tok.Bis.same (List.mapM (fun xd : Bytes × X.Dev =>
            (·.getD []) <$> X.fn ck (if e then X.one else xd.2) t xd.1) (xs.zip d)) fun ys => .pure ?_
          exact ⟨rfl, rfl, hk, rfl, by simp, by simp [hl], keep _⟩

theorem withCanon_core (lim) (A : Env M Leak α) :
    (S.simulated X e).withCanon lim A = withCore X e lim (overCore A) :=
  (congrArg M.run (serve_bis (Backed X) (backed_step X e) A ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => by cases h⟩)).trans
    (withCore_over ..).symm

theorem gap_trans (a b c : ℝ≥0∞) : gap a c ≤ gap a b + gap b c :=
  sup_le (tsub_le_tsub_add_tsub.trans (add_le_add le_sup_left le_sup_left))
    ((tsub_le_tsub_add_tsub (b := b)).trans ((add_comm _ _).le.trans (add_le_add le_sup_right le_sup_right)))

/-- **The OPRF against `core`**: key binding, then simulation. -/
theorem gap_core (hM : M.Pointwise ok) (hl : ∀ H, ok H → S.LoadLaws H) (good lim) (A : Env M Leak Bool) :
    gap (S.withClients lim A true) (withCore X e lim (overCore A) true) ≤
      S.simAdv X e lim (firstly A) + S.keyAdv good (Prod.fst <$> wrap (limit lim) A 0) := by
  rw [← withCanon_core, withCanon_first, ← keyBad_limit, add_comm]
  refine (gap_trans _ (S.withClients lim (firstly A) true) _).trans (add_le_add ?_ le_rfl)
  rw [← withCanon_first]
  exact adv_le_of_close (close_canon hM hl good lim A)

/-! ### The limit -/

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Stops.limit {A : Env M Leak α} {r n : ℕ} (h : Stops A r) :
    Prod.fst <$> wrap (limit (n + r : ℕ)) A n = A := by
  induction A generalizing r n with
  | pure a => rfl
  | query q k ih =>
    rcases q with q | l | ⟨i, t, x⟩ | ⟨j, y⟩
    · exact congrArg (Comp.query _) (funext fun a => ih a (h a))
    · exact congrArg (Comp.query _) (funext fun a => ih a (h a))
    · exact congrArg (Comp.query _) (funext fun a => ih a (h a))
    · rw [wrap_eq, sim_query]
      simp only [wrapH, Scheme.limit, if_neg (show ¬ ((n + r : ℕ) : ℕ∞) ≤ n by have := h.1; norm_cast; omega), ← wrap_eq]
      refine congrArg (Comp.query _) (funext fun a => ?_)
      have := h.2 a
      show Prod.fst <$> wrap (Scheme.limit _) (k a) (n + if (a.1.isEmpty || a.2.isSome) = true then 0 else 1) = _
      by_cases g : a.1.isEmpty ∨ a.2.isSome <;> simp only [g, if_true, if_false] at this
      · have g' : (a.1.isEmpty || a.2.isSome) = true := by simpa using g
        simpa only [g', if_true, add_zero] using ih a (n := n) this
      · have g' : ¬ (a.1.isEmpty || a.2.isSome) = true := by simpa using g
        have e : n + r = n + 1 + (r - 1) := by have := h.1; omega
        simpa only [if_neg g', e] using ih a (n := n + 1) this
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (h b))

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem withCanon_limit (lim : ℕ∞) (A : Env M Leak α) :
    T.withCanon lim A = T.withCanon ⊤ (Prod.fst <$> wrap (limit lim) A 0) := by
  have := drive_map_state (M := M) (g := fun q s => hon (T.canon lim q s))
    (g' := through (limit lim) fun q s => hon (T.canon ⊤ q s)) (fun s => (s.rejected, s)) ?_ A {}
  · unfold withCanon
    rw [serve_map, serve_wrap, this, serve_eq_drive]
    simp only [Functor.map_map]
  intro q s
  rw [through_serve]
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, x⟩ | ⟨j, r⟩ <;> simp only [limit]
  · simp [canon]
  · simp only [serve_map, serve_call, canon]; split_ifs <;> simp
  · simp only [serve_map, serve_call, canon]; split <;> simp
  · by_cases c : lim ≤ s.rejected
    · simp only [if_pos c, canon]; split <;> simp
    · simp only [if_neg c, serve_map, serve_call, canon]; split <;> simp

/-- The limit `r` changes nothing. -/
def Halts (A : Env M Leak α) (r : ℕ) : Prop := Prod.fst <$> wrap (limit r) A 0 = A

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Stops.halts {A : Env M Leak α} {r : ℕ} (h : Stops A r) : Halts A r := by
  simpa only [zero_add, Halts] using h.limit (n := 0)

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Halts.clients {A : Env M Leak α} {r : ℕ} (h : Halts A r) : T.withClients r A = T.withClients ⊤ A := by
  rw [withClients_limit, h]

theorem Halts.core {A : Env M Leak α} {r : ℕ} (h : Halts A r) :
    withCore X e r (overCore A) = withCore X e ⊤ (overCore A) := by
  rw [← withCanon_core, ← withCanon_core, withCanon_limit, h]

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Halts.adv (E : Emul M M') {A : Env M Leak α} {r : ℕ} (h : Halts A r) : Halts (E.adv A) r := by
  rw [Halts, ← Emul.adv_wrap_fst (k := limit r), h]
  rintro (l | ⟨k, t, x⟩ | ⟨j, y⟩) s
  exacts [(Emul.Pass.call _).map _, (Emul.Pass.call _).map _, .ite (.pure _) ((Emul.Pass.call _).map _)]

end Sylvanite.Ind
