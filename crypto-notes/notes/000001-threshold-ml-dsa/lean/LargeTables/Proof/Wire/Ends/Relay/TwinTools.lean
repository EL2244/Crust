import LargeTables.Proof.Wire.Ends.Relay.Sem

/-! # Twins: the rules by which they are built -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Shares)
open MoulinCores.Wire.Relay (both)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {α α' β β' : Type}

theorem map_same {γ : Type} {Rel : α → β → Prop} (μ : PMF γ) {f : γ → α} {f' : γ → β} (h : ∀ a, Rel (f a) (f' a)) : Coupled Rel 1 0 (μ.map f) (μ.map f') :=
  bind_same μ fun a _ => .pure (h a)
/-- One read of a table, in the cells and in the table. -/
theorem read_same (z : Table R) {T : Cells R} {T' : Tbl R} (h : Same T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Same r.2 r'.2) 1 0 (ro Cell.law (.table z) T) (ro Table.law z T') := by
  cases e : T' z with
  | some v => rw [ro_some _ e, ro_some _ ((h z).trans e)]; exact .pure ⟨rfl, h⟩
  | none =>
    rw [ro_none _ e, ro_none _ ((h z).trans e)]
    refine map_same _ fun v => ⟨rfl, fun y => ?_⟩
    by_cases a : y = z
    · subst a; simp
    · dsimp only; rw [update_of_ne a, update_of_ne (by simpa using a), h y]
theorem above_look (g Q ν key) (z : Table R) (T' : Tbl R) (u) :
    lawWith (above g C Q ν key) (look z) (T', u) = (ro Table.law z T').map fun r => (r.1, r.2, u) := lawWith_call ..
theorem low_op (x : Op R) (S : Side R) (T : Cells R) :
    lawWith (low C C') (op x) (S, T) = (lawWith (ro Cell.law) (first C C' x S) T).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
/-- Plain code, as code of the translator. -/
def up (q : Plain R α) : Relay R α := q.via fun | .inr z => look z
theorem tables_up (g Q ν key) (q : Plain R α) (u) {T : Cells R} {T' : Tbl R} (h : Same T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Same r.2 r'.2.1 ∧ r'.2.2 = u) 1 0 (lawWith (ro Cell.law) (onTables q) T) (lawWith (above g C Q ν key) (up q) (T', u)) := by
  induction q using Prog.induction_do generalizing T T' with
  | hp a => exact .pure ⟨rfl, h, rfl⟩
  | hs γ l k ih =>
    simp only [onTables, up, via_bind, via_sample, lawWith_sample_seq]
    exact bind_same _ fun b _ => ih b h
  | hc z k ih =>
    rcases z with z | z
    · exact z.elim
    simp only [onTables, up, via_bind, via_call, lawWith_seq, above_look, cell, lawWith_call, PMF.bind_map]
    exact bind_rel (read_same z h) fun ⟨a, U⟩ ⟨_, U'⟩ ⟨e, s⟩ => by cases e; exact ih a s

namespace Twin
variable {Rel : α → α' → Prop} {Rel' : β → β' → Prop}
theorem pure {a a'} (h : Rel a a') : Twin (R := R) C C' Rel (Pure.pure a) (Pure.pure a') := fun _ _ _ _ _ _ _ _ s => .pure ⟨h, s, rfl⟩
theorem bind {c : Ops R α} {c' : Relay R α'} {f : α → Ops R β} {f' : α' → Relay R β'} (h : Twin C C' Rel c c')
    (hf : ∀ a a', Rel a a' → Twin C C' Rel' (f a) (f' a')) : Twin C C' Rel' (c >>= f) (c' >>= f') := fun g Q ν key S T T' u s => by
  rw [lawWith_seq, lawWith_seq]
  refine bind_rel (h g Q ν key S T T' u s) fun ⟨a, S₁, T₁⟩ ⟨a', T₁', u'⟩ ⟨e, s₁, eu⟩ => ?_
  obtain rfl : u' = u := eu
  exact hf a a' e g Q ν key S₁ T₁ T₁' u' s₁
theorem same {c : Ops R α} {c' : Relay R α} {f : α → Ops R β} {f' : α → Relay R β'} (h : Twin C C' Eq c c')
    (hf : ∀ a, Twin C C' Rel' (f a) (f' a)) : Twin C C' Rel' (c >>= f) (c' >>= f') := h.bind fun a _ e => e ▸ hf a
theorem map {c : Ops R α} {c' : Relay R α'} {f : α → β} {f' : α' → β'} (h : Twin C C' Rel c c') (hf : ∀ a a', Rel a a' → Rel' (f a) (f' a')) :
    Twin C C' Rel' (f <$> c) (f' <$> c') := h.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f' a)) fun _ _ e => pure (hf _ _ e)
theorem mono {Rel₂ : α → α' → Prop} {c : Ops R α} {c' : Relay R α'} (h : Twin C C' Rel c c') (e : ∀ a a', Rel a a' → Rel₂ a a') : Twin C C' Rel₂ c c' :=
  fun g Q ν key S T T' u s => (h g Q ν key S T T' u s).mono (fun _ _ r => ⟨e _ _ r.1, r.2⟩) le_rfl le_rfl
theorem sample (μ : PMF α) : Twin (R := R) C C' Eq (sample μ) (sample μ) := fun _ _ _ _ _ _ _ _ s => by
  rw [lawWith_sample, lawWith_sample]; exact map_same μ fun _ => ⟨rfl, s, rfl⟩
theorem look (z : Table R) : Twin C C' Eq (op (.cell (.table z))) (look z) := fun g Q ν key S T T' u s => by
  rw [low_op, above_look]
  simp only [first, lawWith_map, cell, lawWith_call, PMF.map_comp]
  exact Coupled.map ((read_same z s).mono (fun _ _ r => ⟨r.1, r.2, rfl⟩) le_rfl le_rfl)
theorem hash (z : Hash R) : Twin C C' Eq (op (.hash z)) (Wire.look (.hash z)) := fun g Q ν key S T T' u s => by
  rw [low_op, above_look]
  simp only [first, lawWith_map, cell, lawWith_call, PMF.map_comp]
  exact Coupled.map ((read_same (.hash z) s).mono (fun _ _ r => ⟨r.1, r.2, rfl⟩) le_rfl le_rfl)
theorem own (y : Spot p) : Twin (R := R) C C' Eq (op (.own y)) (up y.read) := fun g Q ν key S T T' u s => by
  rw [low_op]
  simp only [first, lawWith_map, PMF.map_comp]
  rw [← PMF.map_id (lawWith (above g C Q ν key) _ _)]
  exact Coupled.map (tables_up g Q ν key y.read u s)
theorem each {n : ℕ} {f : Fin n → Ops R α} {f' : Fin n → Relay R α} (h : ∀ i, Twin C C' Eq (f i) (f' i)) : Twin C C' Eq (each n f) (each n f') := by
  induction n with
  | zero => exact pure rfl
  | succ n ih => exact (h 0).same fun _ => (ih fun i => h i.succ).same fun _ => pure rfl
theorem ite {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {c d : Ops R α} {c' d' : Relay R α'} (e : P ↔ P') (h : P → Twin C C' Rel c c')
    (h' : ¬ P → Twin C C' Rel d d') : Twin C C' Rel (if P then c else d) (if P' then c' else d') := by
  by_cases a : P
  · rw [if_pos a, if_pos (e.1 a)]; exact h a
  · rw [if_neg a, if_neg (mt e.2 a)]; exact h' a
/-- A loop, with a relation that reads the items that were met. -/
theorem foldlM {γ : Type} {Rel : List γ → α → α' → Prop} {f : α → γ → Ops R α} {f' : α' → γ → Relay R α'} (l : List γ)
    (h : ∀ k x a a', Rel k a a' → Twin C C' (Rel (k ++ [x])) (f a x) (f' a' x)) {k a a'} (e : Rel k a a') :
    Twin C C' (Rel (k ++ l)) (l.foldlM f a) (l.foldlM f' a') := by
  induction l generalizing k a a' with
  | nil => exact pure (by rwa [List.append_nil])
  | cons x l ih => rw [List.append_cons]; exact (h k x _ _ e).bind fun _ _ e => ih e
theorem ops (q : Plain R α) : Twin C C' Eq (ops q) (up q) := by
  induction q using Prog.induction_do with
  | hp a => exact pure rfl
  | hs γ l k ih => simp only [Wire.ops, up, via_bind, via_sample]; exact (sample l).same ih
  | hc z k ih =>
    rcases z with z | z
    · exact z.elim
    simp only [Wire.ops, up, via_bind, via_call]
    cases z with
    | hash z => exact (hash z).same ih
    | _ => exact (look _).same ih
end Twin

theorem up_macs (v : View p) (j y) : up (macs (R := R) C v j y) = macs C v j y := by
  simp only [up, macs, via_each, via_ite, via_pure, Wire.look, via_call]
theorem up_holds (π : Proof R) (v j y) : up (π.holds C v j y) = π.holds C v j y := by
  simp only [up, Proof.holds, via_bind, via_each, via_ite, via_pure, Wire.look, via_call]
theorem up_mapM (v : View p) (j : p.Party) (l : List ℕ) :
    up (R := R) (l.mapM fun n => Wire.look (.key .next (home v n) n j)) = l.mapM fun n => Wire.look (.key .next (home v n) n j) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [up, List.mapM_cons, via_bind, via_pure, Wire.look, via_call] at ih ⊢; rw [ih]
theorem up_body (v : View p) (i j) : up (Spot.read (R := R) (.body v i j)) = (do Wire.look (.hash (.body v i j (← chain v i j)))) := by
  have := up_mapM (R := R) v j (List.range i)
  simp only [up, Spot.read, chain, via_bind, via_pure, Wire.look, via_call] at this ⊢
  rw [this]
theorem twin_keys (S u) (v : View p) (i) : Twin (R := R) C C' Eq (keysO C S u v i) (keysOf C S u v i) :=
  Twin.each fun l => .ite Iff.rfl (fun _ => Twin.look (.key u v i l)) fun _ => .pure rfl
theorem twin_macs (v : View p) (j y) : Twin (R := R) C C' Eq (ops (macs C v j y)) (macs C v j y) := up_macs (R := R) v j y ▸ Twin.ops _
theorem twin_bodies (j : p.Party) (l : Label p) : Twin (R := R) C C' Eq (bodiesO j l) (bodies j l) := by
  cases l with
  | release v =>
    exact Twin.map (Twin.each fun i => .ite Iff.rfl (fun _ => up_body (R := R) v i j ▸ Twin.own (.body v i j)) fun _ => .pure rfl) fun _ _ e => e ▸ rfl
  | _ => exact .pure rfl

end LargeTables.Wire.Ends.Relay
