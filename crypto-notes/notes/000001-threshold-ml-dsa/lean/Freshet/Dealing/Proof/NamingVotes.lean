import Freshet.Dealing.Proof.NamingTables
/-! # The relation across the second layer, and the votes

Between moves the two games have equal states and related tables, and each `tab` of an honest party is noted under the
session of its key (`Inv`). So the renamed input of a vote's digest is the one that the views game hashes. -/
set_option exponentiation.threshold 600
noncomputable section
namespace Freshet.Dealing.Naming
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {α β : Type}
/-! ## Tools -/
theorem leaves_bind {Q : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β}
    (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
/-- The left values lie among those that the program can give. -/
theorem with_leaves {σ γ : Type} {Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {s : σ}
    {q : PMF γ} {Rel : α × σ → γ → Prop} {ε : ℝ≥0∞} {P : α → Prop} (c : Coupled Rel 1 ε (lawWith h p s) q) (hp : Leaves P p) :
    Coupled (fun r r' => Rel r r' ∧ P r.1) 1 ε (lawWith h p s) q := by
  intro F F' h1 hF
  have e : mean (lawWith h p s) F = mean (lawWith h p s) fun r => if P r.1 then F r else 0 :=
    mean_congr _ fun r hr => (if_pos (lawWith_leaves hp s r hr)).symm
  rw [e]
  refine c _ _ (fun r => by split_ifs; exacts [h1 r, zero_le]) fun r r' e => ?_
  split_ifs with c
  exacts [hF r r' ⟨e, c⟩, zero_le]

/-! ## States -/
abbrev VS (G : Setting) := Views.State G.views
/-- Keys and nonces exist for the `U K` keys alone. -/
def Shape (s : VS G) : Prop := (∀ j, s.keys j ≠ none → j < G.U * G.K) ∧ ∀ j k, s.nonces j k ≠ none → j < G.U * G.K
/-- Each `tab` of an honest party is in use, and noted under the session of its key if the key has an entry. -/
def Held (s : VS G) (names : Bytes → ℕ) (T : TV G) : Prop := ∀ i j tab ent, s.tabs i j = some (tab, ent) →
  j < G.U * G.K ∧ tab ∈ Used T ∧ ∀ k, ent k ≠ none → names (List.ofFn tab) = j / G.K
/-- A step that keeps the tables of the parties and the shape. -/
def Keeps (s : VS G) (r : α × VS G) : Prop := r.2.tabs = s.tabs ∧ (Shape s → Shape r.2)
/-- The relation between moves. -/
structure Inv (n m : ℕ) (u : VS G × TV G) (u' : (Bytes → ℕ) × VS G × TV G) : Prop where
  same : u.1 = u'.2.1
  tabs : Tabs n m u'.1 u.2 u'.2.2
  shape : Shape u.1
  held : Held u.1 u'.1 u.2

variable {n m : ℕ} {names : Bytes → ℕ} {s : VS G} {T T' : TV G} {a : Rho × Mat}
/-- What two steps give that leave the names alone. -/
abbrev Even (n m : ℕ) (names : Bytes → ℕ) (T : TV G) (r r' : α × TV G) : Prop :=
  r.1 = r'.1 ∧ Tabs n m names r.2 r'.2 ∧ Used T ⊆ Used r.2
abbrev hV (a : Rho × Mat) := under roV (Views.step G.views a)
abbrev After (n m : ℕ) (r : α × VS G × TV G) (r' : α × (Bytes → ℕ) × VS G × TV G) : Prop := r.1 = r'.1 ∧ Inv n m r.2 r'.2
/-- A move that the second layer passes on as the move `y`. -/
theorem passed {y : VMove G} {p : Views.O G.views (y.Reply × VS G)} {m' : ℕ} (h : Inv n m (s, T) (names, s, T'))
    (c : Coupled (Even n m' names T) 1 0 (lawWith roV p T) (lawWith roV (Views.step G.views a y s) T'))
    (hp : Leaves (Keeps s) p) :
    Coupled (After n m') 1 0 ((lawWith roV p T).map fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (hV a) ((·, names) <$> vcall y) (s, T')).map fun r => (r.1.1, r.1.2, r.2)) := by
  rw [lawWith_map, vcall, lawWith_call, PMF.map_comp, hV, under, PMF.map_comp]
  refine Coupled.map ((with_leaves c hp).mono (fun r r' ⟨⟨e1, e2, e3⟩, e4, e5⟩ => ?_) le_rfl le_rfl)
  refine ⟨congrArg Prod.fst e1, congrArg Prod.snd e1, e2, e5 h.shape, fun i j tab ent e => ?_⟩
  obtain ⟨b1, b2, b3⟩ := h.held i j tab ent (e4 ▸ e)
  exact ⟨b1, e3 b2, b3⟩
theorem even_quiet (h : Tabs n m names T T') {p : Views.O G.views α} (hp : p.Calls marked 0) :
    Coupled (Even n m names T) 1 0 (lawWith roV p T) (lawWith roV p T') :=
  (run_quiet h hp).mono (fun _ _ e => ⟨e.1, e.2.1, e.2.2.ge⟩) le_rfl le_rfl
theorem even_digest (h : Tabs n m names T T') (hm : 1 ≤ m) {x y : Bytes} (e : namedInput names x = y)
    {K : Dig → Views.O G.views α} (hK : ∀ d, (K d).Calls marked 0) :
    Coupled (Even n (m - 1) names T) 1 0 (lawWith roV (Views.hashG (.digest x) >>= K) T)
      (lawWith roV (Views.hashG (.digest y) >>= K) T') := by
  subst e
  have := (call_digest h hm x).bind (Rel₂ := Even n (m - 1) names T) (f := fun r => lawWith roV (K r.1) r.2)
    (f' := fun r => lawWith roV (K r.1) r.2) fun r r' e => by
      rw [← e.1]
      exact (even_quiet e.2.1 (hK r.1)).mono (fun _ _ c => ⟨c.1, c.2.1, e.2.2.trans c.2.2⟩) le_rfl le_rfl
  rwa [one_mul, add_zero] at this

/-! ## Votes -/
/-- The renamed input of an honest vote's digest is the one that the views game hashes. -/
theorem namedInput_vote (h : Held s names T) {i : Party G} {v : ℕ} {M : Bytes} {tab : Dig}
    {ent : Fin G.views.L → Option (Fin G.views.L × Vec 6 (ZMod 16))} (h1 : s.tabs i (v / G.views.L) = some (tab, ent))
    (h2 : G.views.view M = v) (h3 : Views.entAt ent v ≠ none) :
    namedInput names (List.ofFn tab ++ G.views.body M) = List.ofFn tab ++ M := by
  obtain ⟨b1, -, b3⟩ := h i _ tab ent h1
  unfold Views.entAt at h3
  split_ifs at h3 with c
  · have e : Names.block G.U G.K G.L (v / G.views.L) (G.views.body M) = M := h2 ▸ G.views.block_body M
    rw [Names.block, if_pos ⟨b1, lt_of_le_of_lt (Nat.zero_le _) c⟩] at e
    rw [namedInput_tab, b3 _ h3, e]
  · exact absurd rfl h3
theorem hashH_quiet (x : Bytes) : (Views.hashH x : Views.O G.views Out).Calls marked 0 := Prog.Calls.call_zero rfl 0
theorem hashG_quiet {z : Views.GIn G.views} (h : marked (.g z) = false) : (Views.hashG z).Calls marked 0 :=
  Prog.Calls.call_zero h 0
theorem bind0 {p : Views.O G.views α} {f : α → Views.O G.views β} (hp : p.Calls marked 0) (hf : ∀ x, (f x).Calls marked 0) :
    (p >>= f).Calls marked 0 := hp.bind hf
theorem each0 {k : ℕ} {f : Fin k → Views.O G.views α} (hf : ∀ i, (f i).Calls marked 0) : (each k f).Calls marked 0 :=
  Prog.Calls.each hf
theorem keeps_refl (x : α) : Keeps s (x, s) := ⟨rfl, id⟩

theorem notarize_even (h : Inv n m (s, T) (names, s, T')) (hm : 1 ≤ m) (i : Party G) (v : ℕ) (M : Bytes) :
    Coupled (Even n (m - 1) names T) 1 0 (lawWith roV (notarizeAt (G.views.body M) i v M s) T)
      (lawWith roV (notarizeAt M i v M s) T') := by
  have refuse := even_quiet (h.tabs.mono (Nat.sub_le m 1))
    (p := (pure (none, s) : Views.O G.views (Option (Views.Vote1 G.views) × VS G))) (Prog.Calls.pure _ 0)
  rcases h1 : s.locks v with _ | P
  · simp only [notarizeAt, h1]; exact refuse
  rcases h2 : s.tabs i (v / G.views.L) with _ | ⟨tab, ent⟩
  · simp only [notarizeAt, h1, h2]; exact refuse
  simp only [notarizeAt, h1, h2]
  split_ifs with c
  · exact even_digest h.tabs hm (namedInput_vote h.held h2 c.2.1 (Option.isSome_iff_ne_none.1 c.2.2.2)) fun d =>
      bind0 (hashG_quiet rfl) fun _ => bind0 (each0 fun _ => hashG_quiet rfl) fun _ =>
        bind0 (hashG_quiet rfl) fun _ => Prog.Calls.pure _ 0
  · exact refuse
theorem notarize_keeps (x : Bytes) (i : Party G) (v : ℕ) (M : Bytes) : Leaves (Keeps s) (notarizeAt x i v M s) := by
  unfold notarizeAt
  repeat' first | exact keeps_refl _ | exact ⟨rfl, id⟩ | (refine leaves_bind _ fun _ => ?_) | split
theorem finalize_even (h : Inv n m (s, T) (names, s, T')) (hm : 1 ≤ m) (i : Party G) (v : ℕ) (M : Bytes) (φ : Row G)
    (listed : Finset (Party G)) (chks : Party G → Fin 32 → Fin 256) :
    Coupled (Even n (m - 1) names T) 1 0 (lawWith roV (finalizeAt (G.views.body M) a i v M φ listed chks s) T)
      (lawWith roV (finalizeAt M a i v M φ listed chks s) T') := by
  have refuse := even_quiet (h.tabs.mono (Nat.sub_le m 1))
    (p := (pure (none, s) : Views.O G.views (Option (Views.Vote3 G.views) × VS G))) (Prog.Calls.pure _ 0)
  rcases h1 : s.locks v with _ | P
  · simp only [finalizeAt, h1]; exact refuse
  rcases h0 : s.keys (v / G.views.L) with _ | k
  · simp only [finalizeAt, h1, h0]; exact refuse
  rcases h2 : s.tabs i (v / G.views.L) with _ | ⟨tab, ent⟩
  · simp only [finalizeAt, h1, h0, h2]; exact refuse
  rcases h3 : Views.entAt ent v with _ | ⟨c, w1⟩
  · simp only [finalizeAt, h1, h0, h2, h3]; exact refuse
  rcases h4 : s.nonces (v / G.views.L) c with _ | ⟨ny, ng, ncoins⟩
  · simp only [finalizeAt, h1, h0, h2, h3, h4]; exact refuse
  simp only [finalizeAt, h1, h0, h2, h3, h4]
  split_ifs with hc
  · refine even_digest h.tabs hm (namedInput_vote h.held h2 hc.2.1 (h3 ▸ Option.some_ne_none _)) fun d =>
      bind0 (bind0 (each0 fun _ => bind0 (hashG_quiet rfl) fun _ => Prog.Calls.pure _ 0) fun _ => Prog.Calls.pure _ 0)
        fun ok => Prog.Calls.ite ?_ (Prog.Calls.pure _ 0)
    exact bind0 (hashG_quiet rfl) fun _ => bind0 (Prog.Calls.digest hashH_quiet _ _) fun _ =>
      bind0 (Prog.Calls.challengeOf hashH_quiet _ _) fun _ => bind0 (each0 fun _ => hashG_quiet rfl) fun _ =>
        bind0 (hashG_quiet rfl) fun _ => bind0 (hashG_quiet rfl) fun _ => Prog.Calls.pure _ 0
  · exact refuse
theorem finalize_keeps (x : Bytes) (i : Party G) (v : ℕ) (M : Bytes) (φ : Row G) (listed : Finset (Party G))
    (chks : Party G → Fin 32 → Fin 256) : Leaves (Keeps s) (finalizeAt x a i v M φ listed chks s) := by
  unfold finalizeAt
  repeat' first | exact keeps_refl _ | exact ⟨rfl, id⟩ | (refine leaves_bind _ fun _ => ?_) | split
end Freshet.Dealing.Naming
