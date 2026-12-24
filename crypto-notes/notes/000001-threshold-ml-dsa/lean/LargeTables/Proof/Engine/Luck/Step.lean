import LargeTables.Proof.Engine.Plan

/-! One call of the environment, by the one value that it draws. -/
noncomputable section
namespace LargeTables.Engine.Luck
open Finset Function Classical Common SeedEngine Setting
open scoped ENNReal

/-- A potential with two budgets of calls. -/
theorem budget {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {o o' : Q → Bool} (Ψ : ℕ → ℕ → σ → ℝ≥0∞) (φ : σ → ℝ≥0∞)
    (hh : ∀ x s m n, (o x).toNat ≤ m → (o' x).toNat ≤ n → mean (h x s) (fun r => Ψ (m - (o x).toNat) (n - (o' x).toNat) r.2) ≤ Ψ m n s)
    (e : ∀ m n s, φ s ≤ Ψ m n s) {p : Prog Q R α} {m n : ℕ} (hp : p.Calls o m) (hp' : p.Calls o' n) (s : σ) :
    mean (lawWith h p s) (fun r => φ r.2) ≤ Ψ m n s := by
  induction p generalizing s m n with
  | ret a => exact (mean_pure _ _).le.trans (e ..)
  | draw l k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (hp b) (hp' b) s)
  | ask x k ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun r _ => ih r.1 (hp.2 _) (hp'.2 _) r.2).trans (hh x s m n hp.1 hp'.1))
theorem calls_or {Q α : Type} {R : Q → Type} {o o' o'' : Q → Bool} (h : ∀ x, (o'' x).toNat = (o x).toNat + (o' x).toNat) {p : Prog Q R α} {m n : ℕ}
    (hp : p.Calls o m) (hp' : p.Calls o' n) : p.Calls o'' (m + n) := by
  induction p generalizing m n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) (hp' b)
  | ask x k ih =>
    have := hp.1; have := hp'.1
    refine ⟨by rw [h]; omega, fun r => ?_⟩
    rw [h, show m + n - ((o x).toNat + (o' x).toNat) = (m - (o x).toNat) + (n - (o' x).toNat) by omega]
    exact ih r (hp.2 r) (hp'.2 r)
theorem ends_support {Q α Ω : Type} {R : Q → Type} (W : Peeks.World R Ω) (ω : Ω) {I : α → Peeks.Log R → Prop} {p : Prog Q R α} {τ : Peeks.Log R}
    (h : Peeks.Ends I p τ) : ∀ r ∈ (lawWith (W.host ω) p τ).support, I r.1 r.2 := by
  induction p generalizing τ with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact h
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b hb) r hr
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact ih a (h a) r hr

variable {G : Setting} (C C' : Finset G.H) (X : G.Profile)
/-- Calls that may hash, and calls that draw a salt. -/
def hashes : G.Call → Bool | .hash _ | .start .. | .reply .. => true | _ => false
def salts : G.Call → Bool | .draw _ => true | _ => false
theorem calls_hashes {α : Type} {A : Prog G.Call (Call.Ans G) α} {N : Setting.Counts} (h : N.Bound A) : A.Calls hashes N.calls :=
  calls_or (fun x => by cases x <;> rfl) h.1 h.2.1
theorem calls_salts {α : Type} {A : Prog G.Call (Call.Ans G) α} {N : Setting.Counts} (h : N.Bound A) : A.Calls salts N.salts := by
  convert h.2.2.1 using 2 with x; cases x <;> rfl

/-- The host of the environment's calls, for one hidden value. -/
def host (fake moved : Bool) (ω : Omega G) : (c : G.Call) → Pub G × Log G → PMF (Call.Ans G c × Pub G × Log G) :=
  under ((world C C' fake moved).host ω) (whole C C' X)
theorem avg_le {fake moved : Bool} {α : Type} (A : Prog G.Call (Call.Ans G) α) (φ : Omega G → Pub G → ℝ≥0∞) {b : ℝ≥0∞}
    (h : ∀ ω, mean (lawWith (host C C' X fake moved ω) A ({}, [])) (fun r => φ ω r.2.1) ≤ b) :
    avg C C' X fake moved A (fun ω _ z _ => φ ω z) ≤ b := by
  simp only [avg, Peeks.World.run, mean_bind, mean_map]
  refine mean_le _ fun ω _ => le_trans (le_of_eq ?_) (h ω)
  exact mean_lawWith_serve _ _ A {} [] fun r => φ ω r.1.2
theorem reach_host {fake moved : Bool} {ω : Omega G} {c : G.Call} {s : Pub G × Log G} (h : Reach C C' X s.1 s.2) :
    ∀ r ∈ (host C C' X fake moved ω c s).support, Reach C C' X r.2.1 r.2.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact .step c (r := y.1) h fun e => ends_support _ ω e y hy ⟨rfl, rfl⟩

variable (G) in
/-- The value that a call draws. -/
inductive Draw | quiet | hash (z : G.Hash) (a : Hash.Ans G z) | salt (a : G.Dg) | note (i : G.H) (n : ℕ) (a : G.Mac)
/-- The call of the hash that a reply makes. -/
def hashOf (L : G.Live) : G.Reply → Option G.Hash
  | .notes n => some (.chain L.seen.length L.now (.notes n)) | .level e => some (.chain L.seen.length L.now (.level e))
  | .echo _ => some (.form L.now) | .form _ y o => some (.chain L.seen.length L.now (.opened (L.computed G.f' y) o))
  | .blind e => some (.chain L.seen.length L.now (.blind e)) | _ => none
/-- The table, the salts and the flag of clashes after a draw. -/
def Low (s s' : Pub G) : Draw G → Prop
  | .hash z a => s'.tab = update s.tab z (some a) ∧ (∀ b, s.tab z = some b → a = b) ∧ s'.drawn = s.drawn ∧ (s'.clash ↔ s.clash ∨ Clash X s.tab z a)
  | .salt a => s'.tab = s.tab ∧ s'.drawn = insert a s.drawn ∧ (s'.clash ↔ s.clash ∨ a ∈ s.drawn ∨ ∃ z, s.tab z ≠ none ∧ a ∈ holds X z)
  | _ => s'.tab = s.tab ∧ s'.drawn = s.drawn ∧ (s'.clash ↔ s.clash)
/-- A run moves on by one reply. -/
structure Took (i : G.H) (n : ℕ) (p p' : Past G) (d : Draw G) : Prop where
  fixed : p'.L.prog = p.L.prog ∧ p'.L.rid = p.L.rid ∧ p'.L.priv = p.L.priv ∧ p'.L.given = p.L.given ∧ p'.L.taken = p.L.taken + 1
  late : p.L.prog.depth ≤ p.L.taken → p'.L.slices = p.L.slices ∧ p'.L.note = p.L.note
  note : p'.L.taken = p.L.prog.depth → d = .note i n p'.L.note
  noted : ∀ i' n' a, d = .note i' n' a → p'.L.taken = p.L.prog.depth
  fake : p'.fake = p.fake
/-- The runs after a call. -/
inductive High (s s' : Pub G) (d : Draw G) : Prop
  | same : s'.run = s.run → (∀ j n, (s'.runs j n).map (·.1) = (s.runs j n).map (·.1)) → (s'.early ↔ s.early) → (∀ i n a, d ≠ .note i n a) →
      (s'.salts = s.salts ∨ ∃ i a, s'.salts = s.salts.draw i a) → High s s' d
  | start (i : G.H) (p : Past G) : s.salts.newest i ≠ none → p.L.taken = 0 → s'.salts = s.salts.spend i →
      s'.run = update s.run p.L.rid (update (s.run p.L.rid) i (some (s.salts.count i))) → s'.runs = put s.runs i (s.salts.count i) (some (p, .live)) →
      (s'.early ↔ s.early) → (∀ i n a, d ≠ .note i n a) → High s s' d
  | took (i n) (p p' : Past G) (a : Status) : s.runs i n = some (p, .live) → Took i n p p' d → s'.salts = s.salts → s'.run = s.run →
      s'.runs = put s.runs i n (some (p', a)) → (s'.early ↔ s.early ∨ (p'.L.taken = p.L.prog.depth ∧ s'.Early C p.L.rid)) → High s s' d
/-- One step. -/
def Step (s s' : Pub G) (d : Draw G) : Prop := Low X s s' d ∧ High C s s' d ∧ (s.known.isSome → s'.known = s.known)
/-- The laws that a draw may have. -/
def Laws (c : G.Call) (s : Pub G) (Φ : Draw G → ℝ≥0∞) (B : ℝ≥0∞) : Prop :=
  Φ .quiet ≤ B ∧ (hashes c → ∀ z, mean (ro (Hash.law G) z s.tab) (fun r => Φ (.hash z r.1)) ≤ B) ∧
  (salts c → mean (unif G.Dg) (fun a => Φ (.salt a)) ≤ B) ∧ (hashes c → ∀ i n, mean (unif G.Mac) (fun a => Φ (.note i n a)) ≤ B)

variable {C C' X}
theorem put_self {β : Type} (s : G.H → ℕ → β) (i n b) : put s i n b i n = b := by simp [Setting.put]
theorem put_map {β γ : Type} (s : G.H → ℕ → Option β) (f : β → γ) {i n b b'} (h : s i n = some b) (e : f b' = f b) (j m) :
    (put s i n (some b') j m).map f = (s j m).map f := by
  unfold Setting.put
  by_cases hj : j = i
  · subst hj; by_cases hm : m = n
    · subst hm; simp [h, e]
    · simp [update_of_ne hm]
  · simp [update_of_ne hj]
/-- The state changes in what no potential reads. -/
structure Like (s s' : Pub G) : Prop where
  (tab : s'.tab = s.tab) (drawn : s'.drawn = s.drawn) (clash : s'.clash = s.clash) (early : s'.early = s.early) (known : s'.known = s.known)
  (salts : s'.salts = s.salts) (runs : s'.runs = s.runs) (run : s'.run = s.run)
theorem leaves_sends (i n p) (s : Pub G) : Leaves (fun r => Like s r.2) (sends i n p s) := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem leaves_passes (i n p) (s : Pub G) : Leaves (fun r => Like s r) (passes i n p s) := by
  unfold passes
  split_ifs
  exacts [fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
theorem Like.early_iff {s s' : Pub G} (h : Like s s') (rid) : s'.Early C rid ↔ s.Early C rid := by
  simp only [Pub.Early, Pub.past, h.tab, h.runs, h.run]
theorem Step.like {s s' s'' : Pub G} {d} (h : Step C X s s' d) (l : Like s' s'') : Step C X s s'' d := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, ?_, by rwa [l.known]⟩
  · cases d <;> simpa only [Low, l.tab, l.drawn, l.clash] using a
  · cases b with
    | same a b c d e => exact .same (l.run ▸ a) (l.runs ▸ b) (l.early ▸ c) d (l.salts ▸ e)
    | start i p a b c d e f g => exact .start i p a b (l.salts ▸ c) (l.run ▸ d) (l.runs ▸ e) (l.early ▸ f) g
    | took i n p p' a b c d e f g => exact .took i n p p' a b c (l.salts ▸ d) (l.run ▸ e) (l.runs ▸ f) (by rw [l.early, l.early_iff]; exact g)
section
variable {Ω : Type} (W : Peeks.World (Peek.Ans (G := G)) Ω) (ω : Ω)
theorem le_of_leaves {α : Type} {P : α → Prop} {p : Looks G α} (h : Leaves P p) (τ) {Ψ : α × Log G → ℝ≥0∞} {B} (b : ∀ r, P r.1 → Ψ r ≤ B) :
    mean (lawWith (W.host ω) p τ) Ψ ≤ B := mean_le _ fun r hr => b r (lawWith_leaves h τ r hr)
theorem mean_ask (z) (s : Pub G) (τ) (Ψ : (Hash.Ans G z × Pub G) × Log G → ℝ≥0∞) : mean (lawWith (W.host ω) (ask X z s) τ) Ψ =
    mean (ro (Hash.law G) z s.tab) fun r => Ψ ((r.1, { s with tab := r.2, clash := s.clash ∨ Clash X s.tab z r.1 }), τ) := by
  rw [ask, mean_lawWith_map, mean_lawWith_sample]
end
theorem low_ask {z} {s s' : Pub G} {r} (hr : r ∈ (ro (Hash.law G) z s.tab).support) (t : s'.tab = r.2) (d : s'.drawn = s.drawn)
    (c : s'.clash = (s.clash ∨ Clash X s.tab z r.1)) : Low X s s' (.hash z r.1) :=
  ⟨t.trans (mem_ro _ hr).1, (mem_ro _ hr).2, d, c ▸ Iff.rfl⟩

end LargeTables.Engine.Luck
