import NunatakCores.Entries.Proof.Couple
/-! # The whole run -/
noncomputable section
namespace NunatakCores.Entries
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {e : Extra Γ}
variable {N : Notes p Γ} {X : Full p Γ} {c : Name → PMF High} {B : Book p Γ} {W : Side p Γ} {s : Seen p} {V : Vault p}

set_option maxRecDepth 8000 in
/-- The last act shows nothing, or calls the release. -/
theorem finish_cases (B : Book p Γ) (n i j ψ) : (∃ o B', Book.step Q (.act n (.finish i j ψ)) B = pure (o, B') ∧ (o = none ∨ o = some none)) ∨
    ∃ r B', B.At n r ∧ Book.step Q (.act n (.finish i j ψ)) B = (·.elim (none, B) fun o => (some o, B')) <$> vault (.release (n, i)) := by
  simp only [Book.step]
  split
  next k r _ hr =>
    simp only [Book.act]
    split
    · split_ifs
      exacts [.inr ⟨r, _, hr, rfl⟩, .inl ⟨_, _, rfl, .inr rfl⟩, .inl ⟨_, _, rfl, .inr rfl⟩, .inl ⟨_, _, rfl, .inl rfl⟩]
    · exact .inl ⟨_, _, rfl, .inl rfl⟩
  next => exact .inl ⟨_, _, rfl, .inl rfl⟩
theorem only_all {x : Call p Γ} (h : Stays x) (B : Book p Γ) :
    Only (fun y => Fit (topName x B) y ∨ ∃ a, y = .inr (.release a)) (Book.step Q x B) := by
  by_cases f : Finishes x
  · match x, f with
    | .act n (.finish i j ψ), _ =>
      rcases finish_cases (Q := Q) B n i j ψ with ⟨o, B', z, -⟩ | ⟨r, B', -, z⟩ <;> rw [z]
      exacts [trivial, ⟨.inr ⟨_, rfl⟩, fun _ => trivial⟩]
  · have mono {α} {P P' : Bytes ⊕ Ask p → Prop} (i : ∀ y, P y → P' y) {c : Adversary p α} (o : Only P c) : Only P' c := by
      induction c with
      | ret => trivial
      | draw l k ih => exact fun b hb => ih b (o b hb)
      | ask y k ih => exact ⟨i y o.1, fun r => ih r (o.2 r)⟩
    exact mono (fun _ => .inl) (only_step h f B)

variable (e Q key) in
def front : (x : Bytes ⊕ Move p Γ) → State p Γ → P (Two (fun _ => Out) Move.Reply x × State p Γ)
  | .inl x, s => (·, s) <$> call x
  | .inr x, s => move e Q key x s
variable (Q) in
def kind : Bytes ⊕ Move p Γ → Notes p Γ × Book p Γ × Full p Γ → Touch Name
  | .inl _, _ => .idle
  | .inr (.old x _), t => (topName x t.2.1).elim .idle .read
  | .inr (.step n x), t => match t.2.1.key, t.2.1.requests[n]? with
    | some _, some r => if t.1.Admits Q t.2.1 n r x then stepKind n r t.1 x else .idle
    | _, _ => .idle
variable (e Q g key) in
def core (x : Bytes ⊕ Move p Γ) (t : Notes p Γ × Book p Γ × Full p Γ) (u : High) :
    PMF (Two (fun _ => Out) Move.Reply x × Notes p Γ × Book p Γ × Full p Γ) :=
  (fixed (V := fun _ => Out) g (front Q key e x (t.1, t.2.1, t.2.2, fun _ => u))).map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1)
theorem core_step {n x k r} (hk : B.key = some k) (hr : B.requests[n]? = some r) (ad : N.Admits Q B n r x) (u) :
    core Q g key e (.inr (.step n x)) (N, B, X) u = (ans e key.1.2 n r N x B X u).map fun o => (some o.1, N.note n x o.1, o.2) := by
  simp only [core, front, move, hk, hr, if_pos ad, fixed_fmap, fixed_draw, ans, PMF.map_comp, comp_def]

theorem front_early (x : Bytes ⊕ Move p Γ) (t : State p Γ) :
    (fixed (V := fun _ => Out) g (front Q key e x t)).map (fun r => (r.1, (r.2.1, r.2.2.1, r.2.2.2.1), r.2.2.2.2)) =
      early (unif High) 0 (kind Q) (core Q g key e) x ((t.1, t.2.1, t.2.2.1), t.2.2.2) := by
  obtain ⟨N, B, X, U⟩ := t
  rcases x with x | x | ⟨n, x⟩
  · simp only [early, kind, core, front, fixed_fmap, fixed_ask, PMF.pure_map]
  · rename_i h
    have d (u) := deep_dithers (g := g) (key := key) (only_all (Q := Q) h B) X (U := U) (U' := fun _ => u)
    simp only [early, kind, core, front, move, fixed_fmap]
    cases z : topName x B with
    | none => simp only [Option.elim]; rw [d 0 (by simp [z])]; simp only [PMF.map_comp, comp_def]
    | some a => simp only [Option.elim]; rw [d (U a) (by simp [z])]; simp only [PMF.map_comp, comp_def]
  · simp only [early, kind]
    rcases hk : B.key with _ | k
    · simp only [core, front, move, hk, fixed_ret, PMF.pure_map]
    rcases hr : B.requests[n]? with _ | r
    · simp only [core, front, move, hk, hr, fixed_ret, PMF.pure_map]
    by_cases ad : N.Admits Q B n r x
    · have := congrArg (PMF.map fun o => ((some o.1.1 : Option x.Shows), (N.note n x o.1.1, o.1.2), o.2))
        (answers_er (e := e) (n := n) (r := r) (N := N) (B := B) (X := X) key.1.2 x U)
      simp only [core_step hk hr ad, if_pos ad]
      simp only [front, move, hk, hr, if_pos ad, fixed_fmap, fixed_draw, PMF.map_comp, comp_def] at this ⊢
      rw [this]
      cases stepKind n r N x <;> simp only [er, PMF.map_bind, PMF.map_comp, comp_def]
    · simp only [core, front, move, hk, hr, if_neg ad, fixed_ret, PMF.pure_map]

variable (e Q) in
def outer : (x : Bytes ⊕ Move p Γ) → Notes p Γ × Book p Γ × Side p Γ →
    Adversary p (Two (fun _ => Out) Move.Reply x × Notes p Γ × Book p Γ × Side p Γ)
  | .inl x, s => (·, s) <$> hash x
  | .inr x, s => relay e Q x s
variable (Q g key) in
def Both (t : (Notes p Γ × Book p Γ × Full p Γ) × (Name → PMF High)) (u : (Notes p Γ × Book p Γ × Side p Γ) × Seen p × Vault p) : Prop :=
  t.1.1 = u.1.1 ∧ t.1.2.1 = plain u.1.2.1 ∧ Rel Q g key u.1.1 t.1.2.2 t.2 u.1.2.1 u.1.2.2 u.2.1 u.2.2

theorem couple_old (ok : e.Ok) (h : Rel Q g key N X c B W s V) {x : Call p Γ} (st : Stays x) {u : High}
    (hu : ∀ a, some a = topName x B → V.dithers a = u) :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ Both Q g key (r.2, c) (r'.1.2, r'.2)) 1 0 (core Q g key e (.inr (.old x st)) (N, plain B, X) u)
      (run Q g key (relay e Q (.old x st) (N, B, W)) s V) := by
  have runs := h.inv.step ok.parties x
  have lv := grows_step (Q := Q) st B
  simp only [core, front, move, relay, step_plain st, serve_map, fixed_fmap, run_map, PMF.map_comp, comp_def]
  by_cases f : Finishes x
  · match x, f with
    | .act n (.finish i j ψ), _ =>
      rcases finish_cases (Q := Q) B n i j ψ with ⟨o, B', z, ho⟩ | ⟨r, B', hr, z⟩ <;> rw [z] at runs lv ⊢
      · refine Coupled.map (.pure ⟨?_, rfl, rfl, h.old lv runs h.agree (.refl ..)⟩)
        rcases ho with rfl | rfl <;> rfl
      · obtain ⟨c', ch, -⟩ := runs.1.1
        have en : B.entered (n, i) ≠ none := fun k => h.inv.wf.numbered (by simp [ch]) ((h.inv.linked.number _).2 k)
        have test := runs.1.2 _ rfl
        have i' := runs.2
        rw [Vault.settled] at test
        rw [truly, direct_release, Draw.outcome, if_pos test] at i'
        rw [run_map, run_vault runs.1.1, truly, direct_release, Draw.outcome, if_pos test, serve_map, vault, serve_call]
        simp only [deep, fixed_fmap, fixed_ret, PMF.pure_map, Option.elim]
        refine .pure ⟨?_, rfl, rfl, h.old (lv (some none)) (i' _ ((PMF.mem_support_pure_iff _ _).2 rfl)) h.agree (.refl ..)⟩
        simp only [complete, show B.requests[n]? = some r from hr, Option.map_some, Option.elim, h.released ok hr en]
  · refine Coupled.map ((agree_run (only_step st f B) lv runs h.inv.wf h.inv.exact.copies h.agree hu).mono ?_ le_rfl le_rfl)
    rintro ⟨o, X', U⟩ ⟨o', s', V'⟩ ⟨rfl, x1, x2, x3, x4⟩
    refine ⟨?_, rfl, rfl, h.old x1 x2 x3 x4⟩
    have (o : x.Reply) : complete B W x o = o := by
      cases x with
      | act n y => cases y <;> first | rfl | exact (f trivial).elim
      | _ => rfl
    exact (this _).symm

theorem couple (ok : e.Ok) (x : Bytes ⊕ Move p Γ) (t) (u : (Notes p Γ × Book p Γ × Side p Γ) × Seen p × Vault p) (h : Both Q g key t u) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Both Q g key r.2 r'.2) 1 0 (lazily (unif High) 0 (kind Q) (core Q g key e) x t)
      ((run Q g key (outer Q e x u.1) u.2.1 u.2.2).map fun r => (r.1.1, r.1.2, r.2)) := by
  obtain ⟨⟨N', B', X⟩, c⟩ := t
  obtain ⟨⟨N, B, W⟩, s, V⟩ := u
  obtain ⟨rfl, rfl, h⟩ : N' = N ∧ B' = plain B ∧ Rel Q g key N X c B W s V := h
  rename' N' => N
  have stay {R : Type} (o : R) : Coupled (fun r r' => r.1 = r'.1 ∧ Both Q g key r.2 r'.2) 1 0 (.pure (o, (N, plain B, X), c))
      (.pure (o, (N, B, W), s, V)) := .pure ⟨rfl, rfl, rfl, h⟩
  rcases x with x | x | ⟨n, x⟩
  · simp only [lazily, kind, core, front, fixed_fmap, fixed_ask, PMF.pure_map]
    have : run Q g key (outer Q e (.inl x) (N, B, W)) s V = .pure ((g x, N, B, W), s, V) := rfl
    rw [this, PMF.pure_map]; exact stay _
  · rename_i st
    have tn : topName x (plain B) = topName x B := by unfold topName; split <;> rfl
    simp only [lazily, kind, tn, outer]
    cases z : topName x B with
    | none => exact Coupled.map (couple_old ok h st (by simp [z]))
    | some a =>
      have : c a = .pure (V.dithers a) := by
        have : B.rounds a ≠ none := by
          unfold topName at z; split at z
          · split_ifs at z with k; cases z; exact k
          · cases z
        obtain ⟨⟨ρ, v⟩, k⟩ := Option.ne_none_iff_exists'.1 this
        have en : B.entered a ≠ none := by rcases (h.inv.sound.rounds a ρ v k).2 with k | k <;> simp [k]
        obtain ⟨r, hr, -⟩ := h.inv.sound.entered a en
        exact (h.entered a r en hr).1
      simp only [Option.elim, this, PMF.pure_bind]
      rw [← this, update_eq_self]
      exact Coupled.map (couple_old ok h st (by simp [z]))
  · simp only [lazily, kind, outer, relay, show (plain B).key = B.key from rfl, show (plain B).requests = B.requests from rfl]
    rcases hk : B.key with _ | k
    · simp only [core, front, move, show (plain B).key = none from hk, fixed_ret, PMF.pure_map, run_pure]; exact stay _
    rcases hr : B.requests[n]? with _ | r
    · simp only [core, front, move, show (plain B).key = some k from hk, show (plain B).requests[n]? = none from hr, fixed_ret,
        PMF.pure_map, run_pure]; exact stay _
    have eq : N.Admits Q B n r x = N.Admits Q (plain B) n r x := by cases x <;> rfl
    by_cases ad : N.Admits Q (plain B) n r x
    · simp only [eq, if_pos ad, core_step (B := plain B) hk hr ad, run_map, PMF.map_comp, h.inv.pub k hk]
      have := Coupled.map (f := fun o => ((some o.1.1 : Option x.Shows), (N.note n x o.1.1, o.1.2), o.2))
        (g := fun o => (o.1.1, (o.1.1.elim N (N.note n x), o.1.2), o.2))
        (Rel := fun r r' => r.1 = r'.1 ∧ Both Q g key r.2 r'.2)
        ((couple_step ok h hk hr ad).mono (fun o o' z => ⟨z.1, by rw [← z.1]; exact ⟨rfl, z.2⟩⟩) le_rfl le_rfl)
      convert this using 1
      · cases stepKind n r N x <;> simp only [lz, PMF.map_bind, PMF.map_comp, comp_def]
      · rfl
    · simp only [eq, if_neg ad, core, front, move, show (plain B).key = some k from hk, show (plain B).requests[n]? = some r from hr,
        fixed_ret, PMF.pure_map, run_pure]; exact stay _

theorem Rel.begin : Rel Q g key ({} : Notes p Γ) {} (fun _ => .pure 0) {} {} {} {} := by
  refine ⟨.start, ⟨fun _ => ⟨rfl, rfl⟩, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp
theorem fixed_le (ok : e.Ok) (A : Network p Γ (Bytes × Sig)) (g : Bytes → Out) :
    fixed (V := fun _ => Out) g (signing e Q A) True ≤ fixed (V := fun _ => Out) g (game Q (hide e Q A)) True := by
  simp only [signing, game, play, fixed_seq, fixed_draw, ← mean_ind_true, mean_bind]
  refine mean_mono _ fun key _ => ?_
  let φ (a : Bytes × Sig) (l : List Bytes) := mean (fixed (V := fun _ => Out) g (accepts call 55 key.pub.pk a.1 a.2)) fun b => ind (b ∧ a.1 ∉ l)
  have e1 := congrArg (mean · fun r => φ r.1 r.2.1.2.1.signed) (lawWith_abs (h := fun x s => fixed (V := fun _ => Out) g (front Q key e x s))
    (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2)) front_early A ({}, {}, {}, 0))
  have e2 := early_lazily (unif High) 0 (kind Q) (core Q g key e) A (fun r => φ r.1 r.2.2.1.signed) ({}, {}, {}) 0
  have e3 := mean_le_until (Doom := fun _ => False) (F := fun r => φ r.1 r.2.1.2.1.signed) (F' := fun r => φ r.1 r.2.2.1.signed)
    (fun _ _ d => d.elim) (fun x t u h _ => (couple (g := g) (key := key) (Q := Q) ok x t u h).mono (fun _ _ => .inr) le_rfl le_rfl)
    (fun _ => mean_ind_le_one _ _) (fun _ _ d => d.elim)
    (fun a t u h => by rw [h.2.1, h.2.2.inv.linked.signed]; exact le_rfl) A (s := (({}, {}, {}), fun _ => .pure 0)) (t := (({}, {}, {}), {}, {})) ⟨rfl, rfl, Rel.begin⟩
  simp only [mean_map] at e1
  refine Eq.trans_le ?_ (e1.trans_le (e2.trans_le (e3.trans_eq ?_)))
  · rw [← fixed_serve]; simp only [fixed_ret, mean_pure]; rfl
  · have := mean_lawWith_serve (fun x s => fixed (V := fun _ => Out) g (host Q key (fun _ => trueEntry key.1.2) x s)) (outer Q e) A
      ({}, {}, {}) ({}, {}) fun r => φ r.1.1 r.2.1.signed
    rw [← fixed_serve] at this
    rw [hide, serve_map, fixed_fmap, mean_map]
    simp only [fixed_ret, mean_pure, and_true]
    refine Eq.trans ?_ this.symm
    congr 2
    funext x u
    rw [under, ← fixed_serve]; rfl
end NunatakCores.Entries
