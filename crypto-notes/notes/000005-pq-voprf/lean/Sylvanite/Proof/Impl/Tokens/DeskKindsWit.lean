import Sylvanite.Proof.Impl.Tokens.DeskKinds
import Sylvanite.Proof.Impl.Tokens.ClientWitness
import Sylvanite.Proof.Impl.Tokens.Lists
import Sylvanite.Proof.Impl.Tokens.DeskRealCode
/-! A run of the ideal client in which two clients fill a cell, under a simulator that always goes on. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk.KindsWit
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Impl.Tok.Cl.Wit

def entry : directory.Entry := ⟨0x5303#u16, vec (List.replicate num(digestBytes + 1) 3#u8) (by simp), 0#u64, 200000#u64⟩
def dir : directory.Directory := ⟨vec [], vec [entry] (by simp)⟩
def K : Kind := Tok.kinds[0]
def lim : Gate.Limits := ⟨9, 9, 0, 1, 0⟩
def lists : Keys.Lists := ⟨Unit, Unit, (), fun _ _ _ => (), fun _ d _ => d = dir, fun _ e => e = entry⟩
def feed : Feed lists := ⟨none, fun _ _ _ => True⟩
def C : accept.Config := { cfg with window := 604800#u64, period := 86400#u64, failures := 8#usize }
def fine : Reply := ⟨.Flag true, none, none, 0, none⟩
def succ : Phase → Phase
  | .marks => .list | .list => .peek | .peek => .hold | .hold => .unbar | .unbar => .mark | .mark => .key | .key => .shelf
  | .shelf => .barred | .barred => .add | _ => .idle

variable {Q : Type} {R : Q → Type} (M : Model Q R)
def sim : Simulation M Empty Empty.elim :=
  ⟨Unit, (), fun _ u => (true, u), fun _ _ u => pure ([], u), fun _ _ j _ _ _ u => pure (.count 0, succ j.2.1, vV entry.key, u)⟩

theorem selects : Selects (Λ := lists) 86400 K () 0 (vV entry.key) := by
  refine ⟨dir, 0, entry, 0#u64, rfl, rfl, rfl, ?_, by decide, rfl⟩
  obtain ⟨x, p, v⟩ := WP.spec_imp_exists (current_spec ⟨dir⟩ (typ K) 0#u64)
  have : Dir.current (consistentV ⟨dir⟩) (typ K).val (0#u64 : U64).val = some (entryV entry) := by decide +kernel
  rw [Keys.picks, p, Option.map_injective entryV_inj (v.trans this : _ = (some entry).map entryV)]

abbrev St := Scene lists (sim M)
/-- What the moves of client `n` keep. -/
def Kept (n : ℕ) (I : St M → Prop) : Prop := ∀ s q s', I s → Moves feed lim 0 86400 K (sim M) s q s' →
  (∀ h j, Writes 86400 s.1 q h j → j.owner = n) → (∀ g ≠ n, (s.1.jobs g = none → s'.1.jobs g = none) ∧
    ∃ κ : Bool → Bool, s'.1.clients g = (s.1.clients g).map fun c => (c.1, { c.2 with kept := κ c.2.kept })) → I s'

def At (n : ℕ) (I : St M → Prop) (p : Phase) (s : St M) : Prop := Reached feed lim 0 86400 K (sim M) s ∧ s.1.now.1 = 3600 ∧ I s ∧ ∃ j m,
  s.1.jobs n = some j ∧ s.1.clients n = some (C, m) ∧ j.owner = n ∧ j.op = 1#u8 ∧ j.began = 3600 ∧ j.cell = 0 ∧ j.phase = p ∧
  (p = .marks → m.tried 0 = false) ∧ (p.ctorIdx ≤ 8 → m.lease = 0) ∧ (6 < p.ctorIdx → j.fresh .marks) ∧ (8 < p.ctorIdx → j.fresh .lease) ∧
  (10 < p.ctorIdx → j.fresh .bar) ∧ (18 < p.ctorIdx → j.fresh .wallet) ∧ (7 < p.ctorIdx → (s.1.issued 1).isSome)

def New (n : ℕ) (s : St M) : Prop := s.1.jobs n = none ∧ ∃ m, s.1.clients n = some (C, m) ∧ m.tried 0 = false ∧ m.lease = 0 ∧ m.lead = 0

theorem mv (s : St M) (q) {a u} (e : ideal feed lim 0 86400 K (sim M) q s = pure (a, u)) : Moves feed lim 0 86400 K (sim M) s q u :=
  ⟨a, e ▸ .pure _⟩

theorem both : ∃ s, Reached feed lim 0 86400 K (sim M) s ∧ s.1.now.1 = 3600 ∧ New M 0 s ∧ New M 1 s := by
  let s₁ : Ideal lists := { now := (0, ()), clients := update (fun _ => none) 0 (some (C, {})) }
  let s₂ : Ideal lists := { s₁ with clients := update s₁.clients 1 (some (C, {})) }
  let s₃ : Ideal lists := { s₂ with now := (3600, ()), clients := fun n => (s₂.clients n).map fun c => (c.1, c.2.later 86400 0 3600) }
  refine ⟨(s₃, ()), .tail (.tail (.single ⟨_, mv M _ (.setup 0 C 0) (a := true) (u := (s₁, ())) ?_⟩)
    ⟨_, mv M _ (.setup 1 C 0) (a := true) (u := (s₂, ())) ?_⟩) ⟨_, mv M _ (.ask (.inl 3600)) (u := (s₃, ())) rfl⟩, rfl,
    ⟨rfl, _, rfl, rfl, rfl, rfl⟩, rfl, _, rfl, rfl, rfl, rfl⟩
  · simp [ideal, sim, s₁]; rfl
  · simp [ideal, sim, s₁, s₂]

variable {M} {n : ℕ} {I : St M → Prop} (hI : Kept M n I)
include hI

theorem first {s} (r : Reached feed lim 0 86400 K (sim M) s) (t : s.1.now.1 = 3600) (i : I s) (w : New M n s) : ∃ s, At M n I .marks s := by
  obtain ⟨e, m, f, a₁, a₂, a₃⟩ := w
  obtain ⟨s, ⟨⟩⟩ := s
  dsimp only at *
  have fr (s : Ideal lists) (j) : ∀ g ≠ n, (s.jobs g = none → (s.set n j).jobs g = none) ∧
      ∃ κ : Bool → Bool, (s.set n j).clients g = (s.clients g).map fun c => (c.1, { c.2 with kept := κ c.2.kept }) :=
    fun g ne => ⟨fun x => (update_of_ne ne ..).trans x, id, by simp [Ideal.set]⟩
  let s₂ := s.set n { owner := n, op := 1#u8, site := .new _ }
  have m₁ := mv M (s, ()) (.make n n 1#u8 (.new _)) (a := true) (u := (s₂, ())) (by simp [ideal, e, f, s₂, Ideal.set])
  have m₂ := mv M (s₂, ()) (.start n (vec [0#u8]).deref 0) (a := some (.read 0))
    (u := (s₂.set n { owner := n, op := 1#u8, site := .new _, used := true, phase := .marks, began := 3600, shelf := 1 }, ())) (by
    have a : (vec [0#u8]).deref.length = 1 := by decide +kernel
    have b : ((Engine.bv (vec [0#u8]).deref).headD 0).toNat = 0 := by decide +kernel
    have c : C.cells.length = 1 := by decide +kernel
    have w : Within lim 0 3600 := by unfold Within; decide
    simp only [ideal, s₂, Ideal.set, update_self, Option.bind_some, Option.map_some, Job.start, a, b, c, f, t, a₃, w]
    rw [if_pos (by decide)]; rfl)
  exact ⟨_, (r.moves m₁).moves m₂, t, hI _ _ _ (hI _ _ _ i m₁ (fun _ _ ⟨_, _, x, _⟩ => nomatch x) (fr _ _)) m₂ (fun _ _ ⟨_, _, x, _⟩ => nomatch x) (fr _ _),
    _, m, update_self .., f, by simp [Phase.ctorIdx, a₁, a₂]⟩

theorem move {p s j m} (i : I s) (t : s.1.now.1 = 3600) (e : s.1.jobs n = some j) (f : s.1.clients n = some (C, m)) (o : j.owner = n) (op : j.op = 1#u8)
    (bg : j.began = 3600) (ph : j.phase = p) (h : 6 ≤ p.ctorIdx)
    (nx : p.Next (succ p) (Good 86400 m j s.1.now.1 fine ∧ (p = .mark → (s.1.issued (era 86400 s.1.now.1 + 1)).isSome))) :
    let u : St M := (s.1.fin 86400 K n j (C, m) fine (succ p) (vV entry.key), ())
    Moves feed lim 0 86400 K (sim M) s (.go n fine) u ∧ I u := by
  intro u
  have mv : Moves feed lim 0 86400 K (sim M) s (.go n fine) u := by
    refine ⟨some (.count 0), ?_⟩
    have n₁ : ¬ (j.phase = .idle ∨ 300 < fine.jitter ∨ j.phase = .list ∧ ¬ feed.Admits s.1.now fine) := by
      rintro (v | v | v)
      · rw [← ph, v] at h; cases h
      · simp [fine] at v
      · exact v.2 (by simp [Feed.Admits, feed])
    have n₂ : ¬ j.began + (if j.op = 1#u8 then 3600 else 300) < s.1.now.1 + fine.jitter := by simp [bg, op, t, fine]
    obtain ⟨s, ⟨⟩⟩ := s
    dsimp only [u] at *
    simp only [ideal, e, o, f, Option.bind_some, Option.map_some, if_neg n₁, if_neg n₂, Ideal.fin]
    subst ph
    split <;> try (rename_i v; simp [v, Phase.ctorIdx] at h; done)
    simp only [sim, map_pure]
    erw [if_pos nx]
    exact .pure _
  obtain ⟨-, -, jo, κ, -, cl⟩ := wf_fin (s := s.1) (P := 86400) (k := K) (h := n) (j := j) (c := (C, m)) (x := fine) (p' := succ p)
    (key := some (vV entry.key))
  refine ⟨mv, hI _ _ _ i mv (fun _ _ ⟨_, _, x, y, _⟩ => ?_) fun g ne => ⟨fun x => by rw [jo g ne, x]; rfl, κ, by rw [cl, if_neg (o ▸ ne)]⟩⟩
  cases x; cases e.symm.trans y; exact o

theorem onward {p s} (a : At M n I p s) (h : succ p ≠ .idle) : ∃ s, At M n I (succ p) s := by
  obtain ⟨r, t, i, j, m, e, f, o, op, bg, ce, ph, z⟩ := a
  obtain ⟨mv, i'⟩ := move hI i t e f o op bg ph (by revert h; cases p <;> simp [succ, Phase.ctorIdx]) (by
    subst ph; revert h z; simp only [Good, bit, ce, t, era, fine]
    cases j.phase <;> simp +contextual [succ, Phase.Next, Phase.ctorIdx, Phase.wants, Phase.swaps])
  obtain ⟨nw, jh, -, κ, -, cl⟩ := wf_fin (s := s.1) (P := 86400) (k := K) (h := n) (j := j) (c := (C, m)) (x := fine) (p' := succ p)
    (key := some (vV entry.key))
  refine ⟨_, r.moves mv, nw ▸ t, i', _, _, jh, by rw [cl, if_pos o.symm]; rfl, o, op, bg, ce, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun v => ?_⟩
  iterate 6
    subst ph; revert h z; simp only [Mem.after, Mem.write]
    cases j.phase <;> simp +contextual [succ, Phase.ctorIdx, Phase.reads]
  by_cases w : (s.1.issued 1).isSome
  · obtain ⟨x, w⟩ := Option.isSome_iff_exists.1 w
    rw [mv.step.issued w]; rfl
  · have : p = .list := by revert h v w z; cases p <;> simp +contextual [succ, Phase.ctorIdx]
    have er : era 86400 s.1.now.1 = 0 := by rw [t]; rfl
    simp only [Ideal.fin, ph, this, if_true, Option.elim_some, Ideal.issue, Ideal.effect, er]
    rw [if_pos ⟨er ▸ selects, by simpa [er] using w⟩]; rfl

theorem fill {s} (r : Reached feed lim 0 86400 K (sim M) s) (t : s.1.now.1 = 3600) (i : I s) (w : New M n s) :
    ∃ s, Reached feed lim 0 86400 K (sim M) s ∧ s.1.now.1 = 3600 ∧ I s ∧ Served feed lim 0 86400 K (sim M) n 0 1 s ∧
      (∃ m, s.1.clients n = some (C, m)) ∧ (s.1.issued 1).isSome := by
  obtain ⟨_, a⟩ := first hI r t i w
  iterate 9 obtain ⟨_, a⟩ := onward hI a (by decide)
  obtain ⟨r, t, i, j, m, e, f, o, op, bg, ce, ph, z⟩ := a
  rename_i s
  have ph : j.phase = .add := ph
  have w : Writes 86400 s.1 (.go n fine) n j := ⟨fine, _, rfl, e, o ▸ f, by decide, by simp [t, bg, op, fine], by simp [fine],
    fun _ => by simpa [bit, ph] using z.2.2.2.2.2.1 (by decide)⟩
  obtain ⟨y, i'⟩ := move hI i t e f o op bg ph (by decide) (.inl rfl)
  obtain ⟨nw, -, -, κ, -, cl⟩ := wf_fin (s := s.1) (P := 86400) (k := K) (h := n) (j := j) (c := (C, m)) (x := fine) (p' := succ .add)
    (key := some (vV entry.key))
  obtain ⟨x, v⟩ := Option.isSome_iff_exists.1 (z.2.2.2.2.2.2 (by decide))
  exact ⟨_, r.moves y, nw ▸ t, i', .fill r w ph o ce (by rw [t]; rfl) y, ⟨_, by rw [cl, if_pos o.symm]; rfl⟩, by rw [y.step.issued v]; rfl⟩

omit hI
variable (M)

/-- Two clients with one cell, under settings that desk.rs accepts, have been served for the next period, under an issued key. -/
theorem served : ∃ s a a', Reached feed lim 0 86400 K (sim M) s ∧ s.1.clients 0 = some (C, a) ∧ s.1.clients 1 = some (C, a') ∧
    (∀ n ∈ [0, 1], Served feed lim 0 86400 K (sim M) n 0 (era 86400 s.1.now.1 + 1) s) ∧ C.cells.length = 1 ∧ (s.1.issued 1).isSome ∧
    desk.roomy C = .ok true ∧ accept.config_ok C = .ok true := by
  obtain ⟨s, r, t, a, b⟩ := both M
  obtain ⟨s, r, t, b, v, c, -⟩ := fill (n := 0) (I := New M 1) (fun s q s' ⟨x, m, y, z⟩ _ _ f =>
    let ⟨f, κ, g⟩ := f 1 (by decide); ⟨f x, { m with kept := κ m.kept }, by rw [g, y]; rfl, z⟩) r t b a
  obtain ⟨s, r, t, ⟨v, a, c⟩, v', ⟨a', c'⟩, k⟩ := fill (n := 1) (I := fun s => Served feed lim 0 86400 K (sim M) 0 0 1 s ∧ ∃ m, s.1.clients 0 = some (C, m))
    (fun s q s' ⟨x, m, y⟩ mv w f => let ⟨_, κ, g⟩ := f 0 (by decide)
      ⟨.next x (fun h j u o => nomatch (w h j u).symm.trans o) mv, _, by rw [g, y]; rfl⟩) r t ⟨v, c⟩ b
  refine ⟨s, a, a', r, c, c', by rw [t]; simpa using ⟨v, v'⟩, by decide +kernel, k, ?_, ?_⟩
  · obtain ⟨x, e, q⟩ := WP.spec_imp_exists (roomy_spec C)
    rw [e, q.2 (by decide +kernel)]
  · refine config_ok_complete _ ⟨by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [C, cfgV, cfg, cellV, vec, bytesV, kindV]

end Sylvanite.Tok.Desk.KindsWit
