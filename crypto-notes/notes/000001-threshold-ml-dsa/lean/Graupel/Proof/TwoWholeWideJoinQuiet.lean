import Graupel.Proof.TwoWholeWideJoinOne
import Graupel.Proof.UpJoinQuiet
open Common Graupel.Proof.Commit
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Listed Stem handle seals)
export Graupel (Party)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole.Wide.Ground
export Graupel.Proof.Whole.Wide.Ground (Firm)
end Graupel.Proof.Two.Whole.Wide.Ground
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Ground (handle_kind)
variable {E : Engine} {S : Up.Setup E} {C : Caps} {G : Ground C S} {s s' : Memory S} {w w' : World C S}
  {ℓ ℓ' ℓ'' : State (seals C E)} {B : Fixed S} {a : At S} {i : Fin 56} {j k : Graupel.Party} {r n : ℕ}
  {U : Task} {L : Listed Dig} {h : Handle (seals C E)} {h₀ : Option (Handle (seals C E))} {st : Stem} {c : Dig}

theorem put_tries (y : Try S) (r' i') : (s.put r i y).tries r' i' = if r' = r ∧ i' = i then y else s.tries r' i' := by
  by_cases u : r' = r <;> by_cases v : i' = i <;> simp [Memory.put, u, v]
theorem put_self (y : Try S) : (s.put r i y).tries r i = y := by simp [put_tries]
theorem later_put {y : Try S} (l : (s.tries r i).rank ≤ y.rank) : Later s (s.put r i y) :=
  ⟨fun _ _ _ => id, fun r' i' => by rw [put_tries]; split_ifs with u; exacts [u.1 ▸ u.2 ▸ l, le_rfl], List.Subset.refl _, fun _ _ => id⟩
theorem later_run {R : Run S} (n : ∀ k B, s.Holds r k B → R = .fixed k B ∨ ∃ x, R = .ready k B x)
    (t : ∀ U, (s.run r).task = some U → R.task = some U) (m : ℕ) (f) :
    Later s { s with run := update s.run r R, next := m, toward := f } :=
  ⟨fun r' k B e => by
    by_cases u : r' = r
    · subst u; simpa [Memory.Holds] using n k B e
    · simpa [Memory.Holds, u] using e, fun _ _ => le_rfl, List.Subset.refl _, fun r' U e => by
    by_cases u : r' = r
    · subst u; simpa using t U e
    · simpa [u] using e⟩
theorem Inv.quiet (z : G.Inv s w) (g : G.Grow h₀ s s' w w') (a : G.Alive s' w') (b : G.Sealed s' w') (c : G.Ran s' w')
    (d : G.Based w') (e1 : w'.t.stage = w.t.stage) (e2 : w'.t.used = w.t.used) (e3 : w'.t.mus = w.t.mus)
    (e4 : ∀ U L, G.Agreed w U L → w'.base U L = w.base U L) (e5 : w'.sent = w.sent) (e6 : w'.memo = w.memo)
    (e7 : w'.content = w.content) (e8 : w'.read = w.read) (e9 : G.Stored w') : G.Inv s' w' :=
  ⟨a, b, c, d, g.padded z.padded e5 e6 e7, g.boxed z.boxed e1 e2 e3 e4 (fun _ _ _ f => by simpa only [Full, e7] using f)
    (fun _ _ _ _ => e5 ▸ id), g.drawn z.drawn e8, e9⟩
theorem Ran.put (z : G.Ran s w) {y : Try S} (g : G.Grow h₀ s (s.put r i y) w w') (t : G.Trying (s.put r i y) w' r i y)
    (f : ∀ a c, y = .fixed a c → ∀ j B x, s.run r ≠ .ready j B x) (e : w'.made = w.made) (n : ∀ h, h₀ = some h → h.1 ≠ none ∧
      ∀ a B c, G.Awaits w a B c → a.handle = some h → a.run = r ∧ a.i = i) : G.Ran (s.put r i y) w' := by
  refine ⟨fun r' => g.running (z.runs r') (fun _ _ _ R u => ?_) fun j B x R i' a c e => ?_, fun r' i' => ?_, z.fresh, z.cap,
    e ▸ z.room, z.errors, z.tasks, fun _ m => g.toLater.logged (z.logged _ m)⟩
  · obtain ⟨-, -, h, v, -⟩ := show G.Running s w r' (.sealed ..) from R ▸ z.runs r'
    exact (n h (u.symm.trans v)).1 (handle_kind v).1
  · rw [put_tries] at e; split_ifs at e with u
    exacts [(f a c e j B x (u.1 ▸ R)).elim, e]
  · rw [put_tries]; split_ifs with u
    · obtain ⟨rfl, rfl⟩ := u; exact t
    · exact g.trying (z.tries r' i') fun a B c e1 e2 v x => by
        obtain ⟨h, y, -⟩ := v.2; have := (n h (x.symm.trans y)).2 a B c v y; exact u ⟨e1 ▸ this.1, e2 ▸ this.2⟩
theorem Grow.self (m : Later s s') : G.Grow none s s' w w :=
  ⟨m, .refl, List.Subset.refl _, List.Subset.refl _, fun _ _ _ e => ⟨e, rfl⟩, fun _ _ _ _ => id,
    fun _ _ _ e _ => ⟨e, rfl, rfl⟩, fun _ _ _ => id⟩
theorem Inv.memory (z : G.Inv s w) (m : Later s s') (a : G.Alive s' w) (c : G.Ran s' w) : G.Inv s' w :=
  z.quiet (.self m) a ((Grow.self m).sealed z.sealed z.sealed.apart (fun _ _ _ => .inl) rfl) c z.based rfl rfl rfl
    (fun _ _ _ => rfl) rfl rfl rfl rfl z.stored

structure Quiet (G : Ground C S) (ℓ ℓ' : State (seals C E)) : Prop where
  (keeps : G.Keeps ℓ ℓ') (stage : ℓ'.stage = ℓ.stage) (drawn : ℓ'.drawn = ℓ.drawn) (clash : ℓ'.clash = ℓ.clash)
theorem Quiet.apart (q : G.Quiet ℓ ℓ') (a : Apart ℓ) : Apart ℓ' := by simpa only [Apart, q.stage, q.drawn] using a
theorem Quiet.trans (q : G.Quiet ℓ ℓ') (q' : G.Quiet ℓ' ℓ'') : G.Quiet ℓ ℓ'' :=
  ⟨⟨fun _ _ _ e => q'.keeps.opened _ _ _ (q.keeps.opened _ _ _ e), fun _ _ f => let u := q.keeps.firm _ _ f
    ⟨(q'.keeps.firm _ _ u.1).1, (q'.keeps.firm _ _ u.1).2.trans u.2⟩⟩, q'.stage.trans q.stage, q'.drawn.trans q.drawn,
    q'.clash.trans q.clash⟩
theorem Inv.tested (z : G.Inv s w) (q : G.Quiet w.lots ℓ') : G.Inv s { w with lots := ℓ' } := by
  have g : G.Grow none s s w { w with lots := ℓ' } := ⟨.refl, q.keeps,
    List.Subset.refl _, List.Subset.refl _, fun _ _ _ e => ⟨e, rfl⟩, fun _ _ _ _ => id, fun _ _ _ e _ => ⟨q.stage ▸ e, rfl, rfl⟩,
    fun _ _ _ => id⟩
  have none' {o : Option (Handle (seals C E))} {P : _ → Prop} (u : ∃ h, o = some h ∧ P h) : o ≠ none := by
    obtain ⟨h, rfl, -⟩ := u; nofun
  exact z.quiet g ⟨z.alive.1, q.clash ▸ z.alive.2.1, z.alive.2.2⟩
    (g.sealed z.sealed (q.apart z.sealed.apart) (fun _ _ _ e => .inl (q.stage ▸ e)) rfl)
    ⟨fun r => g.running (z.ran.runs r) (fun _ _ _ e => none' (show G.Running s w r (.sealed ..) from e ▸ z.ran.runs r).2.2)
      fun _ _ _ _ _ _ _ => id, fun r i => g.trying (z.ran.tries r i) fun _ _ _ _ _ v => none' v.2, z.ran.fresh, z.ran.cap,
      z.ran.room, z.ran.errors, z.ran.tasks, z.ran.logged⟩
    (g.based z.sealed z.based rfl rfl rfl fun _ _ => id) rfl rfl rfl (fun _ _ _ => rfl) rfl rfl rfl rfl z.stored
theorem sim_tests {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (st : Fin n → Stem) (c : Fin n → Dig) (x : Fin n → Seed) (a : Apart w.lots) :
    G.Sim w (each n fun k => if p k then op (.test (st k) (c k) (x k)) else pure none) fun y w' => ∃ ℓ', w' = { w with lots := ℓ' } ∧
      G.Quiet w.lots ℓ' ∧ ∀ k v, y k = some v → Firm ℓ' (st k) (c k) ∧ v = G.look ℓ' (st k) (c k) := by
  induction n generalizing w with
  | zero => exact .pure ⟨w.lots, rfl, ⟨.refl, rfl, rfl, rfl⟩, fun k => k.elim0⟩
  | succ n ih =>
    refine Sim.bind (P := fun y w' => ∃ ℓ', w' = { w with lots := ℓ' } ∧ G.Quiet w.lots ℓ' ∧
      ∀ v, y = some v → Firm ℓ' (st 0) (c 0) ∧ v = G.look ℓ' (st 0) (c 0)) ?_ ?_
    · beta_reduce; split_ifs
      · exact fun F F' e => sim_test a _ F F' fun y w' ⟨ℓ', u, t⟩ => e _ _ ⟨ℓ', u, ⟨t.keeps, t.stage, t.drawn, t.clash⟩, t.passed⟩
      · exact .pure ⟨w.lots, rfl, ⟨.refl, rfl, rfl, rfl⟩, nofun⟩
    · rintro y _ ⟨ℓ', rfl, q, t⟩
      refine (ih _ _ _ _ (q.apart a)).bind ?_
      rintro y' _ ⟨ℓ'', rfl, q', t'⟩
      refine .pure ⟨ℓ'', rfl, q.trans q', fun k => Fin.cases (fun v e => ?_) t' k⟩
      exact ⟨(q'.keeps.firm _ _ (t v e).1).1, (t v e).2.trans (q'.keeps.firm _ _ (t v e).1).2.symm⟩
theorem sim_tested (z : G.Inv s w) (P st L x) : G.Sim w (Wide.tested P st L x) fun y w' => G.Inv s w' ∧ ∀ v, y = some v →
    ∀ k ∈ P, Firm w'.lots (st k) ((L k).getD 0) ∧ v k = G.look w'.lots (st k) ((L k).getD 0) :=
  (sim_tests _ _ _ _ z.sealed.apart).map fun y _ ⟨_, e, q, t⟩ => e ▸ ⟨z.tested q, fun v u k m => by
    split_ifs at u with all
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (all k m)
    cases u; simpa [e] using t k x e⟩

theorem grow_seal (z : G.Inv s w) (m : Later s s') (e : w.lots.stage h = .new) {f f'}
    (n : ¬ (w.lots.sealAt h st c).clash) (u : ∀ h', h' ≠ h → f h' = w.kept h' ∧ f' h' = w.body h') :
    let w' : World C S := { w with lots := w.lots.sealAt h st c, kept := f, body := f' }
    G.Grow none s s' w w' ∧ G.Sealed s' w' ∧ G.Based w' := by
  obtain ⟨k, a⟩ := keeps_seal (G := G) z.sealed.apart e n
  intro w'
  have g : G.Grow none s s' w w' := ⟨m, k, List.Subset.refl _, List.Subset.refl _, fun _ _ _ e => ⟨e, rfl⟩,
    fun _ _ _ _ => id, fun h' _ _ v _ =>
      have ne : h' ≠ h := fun x => by simp [x, e] at v
      ⟨by simpa [w', State.sealAt, ne] using v, u h' ne⟩, fun _ _ _ => id⟩
  refine ⟨g, g.sealed z.sealed a (fun h' st' y v => .inl ?_) rfl, g.based z.sealed z.based rfl rfl rfl fun _ _ => id⟩
  by_cases x : h' = h
  · simp [w', State.sealAt, x] at v
  · simpa [w', State.sealAt, x] using v
theorem sum_run (R : Run S) (u : r < C.blocks) : ∑ r' ∈ range C.blocks, (update s.run r R r').size + (s.run r).size =
    ∑ r' ∈ range C.blocks, (s.run r').size + R.size := by
  rw [← add_sum_erase _ _ (mem_range.2 u), ← add_sum_erase _ (fun r' => (s.run r').size) (mem_range.2 u), update_self,
    sum_congr rfl fun r' m => by rw [update_of_ne (ne_of_mem_erase m)]]
  omega
theorem Ran.run (z : G.Ran s w) {R : Run S} {m : ℕ} {f}
    (g : G.Grow h₀ s { s with run := update s.run r R, next := m, toward := f } w w')
    (t : G.Running { s with run := update s.run r R, next := m, toward := f } w' r R) (n : ∀ h, h₀ = some h → handle none r = some h)
    (u : r < m ∧ s.next ≤ m ∧ m ≤ C.blocks) (v : w'.made + R.size + s.next ≤ w.made + (s.run r).size + m)
    (k : R.task = (s.run r).task ∨ ∀ U ∈ R.task, ∀ r', ∀ U' ∈ (s.run r').task, G.N.hash (.task U') = G.N.hash (.task U) → U' = U) :
    G.Ran { s with run := update s.run r R, next := m, toward := f } w' := by
  refine ⟨fun r' => ?_, fun r' i' => g.trying (z.tries r' i') fun a B c _ _ v x => ?_, fun r' l => ?_, u.2.2, ?_,
    z.errors, fun r₁ r₂ U₁ U₂ e₁ e₂ e => ?_, fun _ m => g.toLater.logged (z.logged _ m)⟩
  · by_cases e : r' = r
    · subst e; simpa using t
    · simp only [update_of_ne e]
      refine g.running (z.runs r') (fun _ _ _ R x => ?_) fun _ _ _ _ _ _ _ => id
      obtain ⟨-, -, h, y, -⟩ := show G.Running s w r' (.sealed ..) from R ▸ z.runs r'
      exact e ((handle_kind y).2.1.symm.trans (handle_kind (n h (x.symm.trans y))).2.1)
  · obtain ⟨h, y, -⟩ := v.2
    exact absurd ((handle_kind y).1.symm.trans (handle_kind (n h (x.symm.trans y))).1) nofun
  · have : r' ≠ r := by have : m ≤ r' := l; omega
    exact (update_of_ne this ..).trans (z.fresh r' (u.2.1.trans l))
  · have := sum_run (s := s) R (u.1.trans_le u.2.2); have := z.room; show _ + ∑ r' ∈ _, (update s.run r R r').size ≤ m; omega
  · replace k := k.elim (fun k U a r' U' b => z.tasks r' r U' U b (k ▸ a)) id
    by_cases a : r₁ = r <;> by_cases b : r₂ = r <;> simp only [a, b, update_self, update_of_ne, ne_eq, not_false_eq_true] at e₁ e₂
    exacts [Option.some.inj (e₁.symm.trans e₂), (k _ e₁ _ _ e₂ e.symm).symm, k _ e₂ _ _ e₁ e, z.tasks _ _ _ _ e₁ e₂ e]
end Graupel.Proof.Two.Whole.Wide.Ground
