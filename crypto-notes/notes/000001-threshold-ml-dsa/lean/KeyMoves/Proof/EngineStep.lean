import KeyMoves.Proof.EngineOne
import SeedEngine.Keyed.Proof.Local
import MoulinCores.Proof.Cells

/-! # A step of the engine on own reads and own points is a step on the whole table and store -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Keyed.Proof
open MoulinCores (coupled_binds coupled_seq coupled_maps)

section General
variable {Y α β σ τ : Type} {A : Y → Type}
/-- Hosts that agree on the calls which a program makes. -/
theorem sim_within {o : Y → Bool} {R : σ → τ → Prop} {h : (x : Y) → σ → PMF (A x × σ)} {h' : (x : Y) → τ → PMF (A x × τ)}
    (e : ∀ x s t, o x = false → R s t → Coupled (fun r r' => r.1 = r'.1 ∧ R r.2 r'.2) 1 0 (h x s) (h' x t)) {p : Prog Y A α} (c : p.Calls o 0) {s t} (r : R s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ R r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact .pure ⟨rfl, r⟩
  | draw l k ih => exact coupled_binds l fun a _ => ih a (c a) r
  | ask x k ih =>
    have hx : o x = false := by have := c.1; cases d : o x <;> simp_all
    refine coupled_seq (e x s t hx r) ?_
    rintro ⟨a, s'⟩ ⟨_, t'⟩ ⟨rfl, r'⟩
    exact ih a (by simpa [hx] using c.2 a) r'
theorem fixed_leaves (g : (x : Y) → A x) {P : α → Prop} {p : Prog Y A α} (l : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b e; exact (PMF.mem_support_pure_iff ..).1 e ▸ l
  | draw μ k ih => intro b e; obtain ⟨c, -, e⟩ := (PMF.mem_support_bind_iff ..).1 e; exact ih c (l c) b e
  | ask x k ih => exact ih _ (l _)
theorem coupled_image (g : (x : Y) → A x) {P : α → Prop} {R : α → β → Prop} {p : Prog Y A α} (l : Leaves P p) (f : α → β) (i : ∀ a, P a → R a (f a)) :
    Coupled R 1 0 (fixed g p) (fixed g (f <$> p)) := by
  have := coupled_maps (Rel := R) (fixed g p) (f := id) (g := f) fun a e => i a (fixed_leaves g l a e)
  rwa [PMF.map_id, ← KeyOnly.fixed_map] at this
end General

variable {G : SeedEngine.Setting} [G.Chosen] {X : G.Profile}
/-- The calls that party `j` makes in a move, or the hash alone. -/
def Mover (o : Option G.H) : G.Call → Prop
  | .hash _ => True
  | .draw i | .start i .. | .join i .. | .reply i .. | .verdict i .. | .result i _ => o = some i
  | _ => False
/-- The state with another store. -/
def restore (s : G.Real) (st : G.Store) (so : G.H → G.Store) : G.Real := { s with store := st, stood := so }
def Marks (a b : G.Store) : Prop := ∀ k l, (a k l).isSome = (b k l).isSome
theorem engine_restore {o : Option G.H} {c : G.Call} (hc : Mover o c) (s : G.Real) (st so) (m : ∀ i, Marks (so i) (s.stood i))
    (e : ∀ j ∈ o, st.at (some j) = s.store.at (some j) ∧ Marks st s.store) : ∃ f : Call.Ans G c × G.Real → G.H → G.Store,
      engine X c (restore s st so) = (fun r => (r.1, restore r.2 st (f r))) <$> engine X c s ∧
      Leaves (fun r => r.2.store = s.store ∧ ∀ i, Marks (f r i) (r.2.stood i)) (engine X c s) := by
  have keep {c : G.Call} (a : engine X c (restore s st so) = (fun r => (r.1, restore r.2 st so)) <$> engine X c s)
      (b : Leaves (fun r => r.2.store = s.store ∧ r.2.stood = s.stood) (engine X c s)) : ∃ f : Call.Ans G c × G.Real → G.H → G.Store,
      engine X c (restore s st so) = (fun r => (r.1, restore r.2 st (f r))) <$> engine X c s ∧
      Leaves (fun r => r.2.store = s.store ∧ ∀ i, Marks (f r i) (r.2.stood i)) (engine X c s) :=
    ⟨fun _ => so, a, Ends.mono b fun r d => ⟨d.1, fun i => d.2 ▸ m i⟩⟩
  cases c <;> try exact hc.elim
  case hash z => exact keep (by simp only [engine, Functor.map_map]) (Ends.map _ fun _ => ⟨rfl, rfl⟩)
  case draw i =>
    by_cases d : i ∉ G.corrupt ∧ s.known.isSome
    · refine ⟨fun _ => update so i st, (if_pos d).trans (by simp only [engine, if_pos d, Functor.map_map]; rfl), ?_⟩
      simp only [engine, if_pos d]
      refine Ends.map _ fun _ => ⟨rfl, fun l => ?_⟩
      by_cases a : l = i
      · subst a; simpa using (e l hc).2
      · simpa only [update_of_ne a] using m l
    · exact keep ((if_neg d).trans (by simp only [engine, if_neg d]; rfl)) (by simp only [engine, if_neg d]; exact ⟨rfl, rfl⟩)
  case start i x priv =>
    refine keep ?_ ?_ <;> simp only [engine] <;> split
    · rfl
    · rename_i y _
      have f : y.Fits i (s.salt i) priv (fun g k o => (s.memory i g k o).bind (·.address)) (so i) ↔
          y.Fits i (s.salt i) priv (fun g k o => (s.memory i g k o).bind (·.address)) (s.stood i) := by simp only [Request.Fits, m i _ _]
      simp only [restore, f, (e i hc).1]
      split_ifs
      · simp only [map_bind, map_pure]; rfl
      · rfl
    · exact ⟨rfl, rfl⟩
    · split_ifs
      exacts [Ends.seq _ fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
  case join i n y entry =>
    refine keep ?_ ?_ <;> simp only [engine, restore] <;> split
    · rw [apply_ite (Functor.map _)]
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      simp only [map_bind, map_pure]; rfl
    · rfl
    · split_ifs
      exacts [Ends.seq _ fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
    · exact ⟨rfl, rfl⟩
  case reply i n x entry =>
    refine keep ?_ ?_ <;> simp only [engine, restore] <;> split
    · split_ifs
      · simp only [map_bind]
        refine congrArg _ (funext fun v => ?_)
        cases v
        · rfl
        · simp only [map_bind, map_pure]; rfl
      · rfl
    · rfl
    · split_ifs
      · refine Ends.seq _ fun v => ?_
        cases v
        exacts [⟨rfl, rfl⟩, Ends.seq _ fun _ => ⟨rfl, rfl⟩]
      · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  case verdict i n y =>
    refine keep ?_ ?_ <;> simp only [engine, restore] <;> split
    · rw [apply_ite (Functor.map _)]
      exact ite_congr rfl (fun _ => rfl) fun _ => rfl
    · rfl
    · split_ifs <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  case result i n => exact keep rfl ⟨rfl, rfl⟩

variable (X) in
/-- The state of the engine in query form, and the one with tables and the whole store. -/
def Dressed (hid : G.Table) (k : G.Program → G.Table) (st : G.Store) (s s' : G.Real) : Prop :=
  Inv X s ∧ s.known.isSome ∧ ∃ so, s' = restore (dressed s hid (some k)) st so ∧ ∀ i, Marks (so i) (s.stood i)
theorem asks_engine (hX : X.Shaped) (g : (z : G.Hash) → Hash.Ans G z) {o : Option G.H} {c : G.Call} (hc : Mover o c) {hid k st s s'} (ρ : G.Answers)
    (d : Dressed X hid k st s s') (e : ∀ j ∈ o, st.at (some j) = s.store.at (some j) ∧ Marks st s.store)
    (reads : ∀ j ∈ o, ∀ P u, Has j u.key → entries (hid.mix (k P)) u = ρ u) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Dressed X hid k st r.2 r'.2 ∧ r.2.store = s.store) 1 0
      (fixed g ((asks X c s).via (give fun _ => ρ))) (fixed g (engine X c s')) := by
  obtain ⟨inv, kn, so, rfl, m⟩ := d
  have nf : ¬ IsFix c := by rintro ⟨_, rfl⟩; exact hc
  obtain ⟨f, a, b⟩ := engine_restore (X := X) hc (dressed s hid (some k)) st so m e
  have h := core (X := X) (s := s) nf (fun _ => ρ) hid (some k) kn.symm fun i P mv => by
    obtain ⟨-, -, x, y, hy, rfl⟩ := inv.moves mv
    refine ⟨hX x y hy, fun u hu => reads i ?_ _ u hu⟩
    cases c <;> first | exact mv.elim | exact hc.elim | exact mv.1 ▸ hc
  rw [a, ← h, Functor.map_map]
  rw [← h] at b
  refine coupled_image g (P := fun r => (Inv X r.2 ∧ r.2.known.isSome = s.known.isSome) ∧ r.2.store = s.store ∧
    ∀ i, Marks (f (r.1, dressed r.2 hid (some k)) i) (r.2.stood i)) (Ends.and (Ends.via (Ends.and (inv_asks inv c) (known_asks s nf)) _) ?_) _
    fun r ⟨⟨p₁, p₂⟩, p₃, p₄⟩ => ⟨rfl, ⟨p₁, p₂.trans kn, _, rfl, p₄⟩, p₃⟩
  generalize (asks X c s).via (give fun _ => ρ) = p at b
  induction p with
  | ret a => exact b
  | draw l k ih => exact fun a => ih a (b a)
  | ask x k ih => exact fun a => ih a (b a)

end KeyMoves.OnEngine
