import Rime.Turns.Proof.Late.Extra
/-! # Rime in turns: waiting states open, and new states wait -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Masked (setting Wraps Session Values)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {t : Lo ρ W} {ts : Si ρ W T} {form : Form} {pts : Pts ρ W T} {S S' : Sh ρ W T}
  {a a' : Above ρ W T} {d : DS ρ W} {g : Group (setting ρ W)} {L : Place ρ → Link ρ W T} {C' : PieceSet (setting ρ W)}
def Above.as (s : Above ρ W T) (ws : List (Place ρ × Held ρ W T × Seed)) (lg : Log ρ W) : Above ρ W T := { s with waiting := ws, log := lg }
theorem Still.trans {d d' d'' : DS ρ W} (h : Still d d') (h' : Still d' d'') : Still d d'' := by rw [h', h]; rfl
theorem Base.seated (h : Base t ts L a d) {i k} (st : Seat d g i k) : i ∉ W.C := h.honest i (by obtain ⟨-, E, e⟩ := st; simp [e])
theorem release_run (lg : Log ρ W) (ws) : ∀ pre (s : Above ρ W T) (d : DS ρ W), s.waiting = [] → Base t ts L (s.as (pre ++ ws) lg) d →
    Loose t ts form pts S (s.as (pre ++ ws) lg) d S' → (∀ w ∈ pre, ¬ SentAll ts s.sent w.2.1.x) →
    ∃ s' d', lawWith (semR C' t ts) (release ws s) (d, S') = .pure (s', d', S') ∧ Base t ts L (s'.as (pre ++ s'.waiting) lg) d' ∧
      Extra t ts form pts S (s'.as (pre ++ s'.waiting) lg) d' S' ∧ Still d d' ∧ s'.sent = s.sent := by
  induction ws with
  | nil => exact fun pre s d e B X n => ⟨s, d, rfl, e ▸ B, ⟨e ▸ X, by rw [e, List.append_nil]; exact n⟩, rfl, rfl⟩
  | cons w ws ih =>
    intro pre s d e B X n
    have mem : w ∈ (s.as (pre ++ w :: ws) lg).waiting := by simp [Above.as]
    obtain ⟨g₀, k₀, salt₀, -, G₀, -⟩ := B.wait w mem
    rw [release]
    split_ifs with c
    · replace c := (G₀.sent (a := s)).1 c
      obtain ⟨f, -, g', k', salt', st', o', v, -, nt⟩ := X.wait w mem
      obtain ⟨g, k, salt, st, G, o, m, r, B'⟩ := B.release (a' := Above.as { s with gates := update s.gates w.2.1.x (S w.2.1.x) } (pre ++ ws) lg)
        rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
      obtain ⟨rfl, rfl⟩ := st'.eq st
      rw [o] at o'; cases (Prod.mk.inj (Prod.mk.inj (Option.some.inj o')).1).2
      rw [law_then (run_opened st G o r S'), ← v]
      have once : ((pre ++ w :: ws).map (·.1)).Nodup := B.once
      rw [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append] at once
      have sub : ∀ y ∈ pre ++ ws, y ∈ pre ++ w :: ws := fun y hy => by simp at hy ⊢; tauto
      refine (ih pre { s with gates := update s.gates w.2.1.x (S w.2.1.x) } _ e B' ?_ n).imp fun s' => Exists.imp
        fun d' ⟨e₁, e₂, e₃, e₄, e₅⟩ => ⟨e₁, e₂, e₃, (still_after ..).trans e₄, e₅⟩
      refine ⟨X.early, X.sent, X.held, fun y hy => (X.wait y (sub y hy)).imp_right fun z => z.mono (fun _ => id) (fun _ _ _ => id)
          (after_keep d _ _ fun q => once.1 (q ▸ List.mem_map_of_mem hy)), fun x => ?_, fun j Wk ct msg z => ?_, fun f' => by cases f.symm.trans f'⟩
      · by_cases q : x = w.2.1.x
        · subst q; exact .inr (.inl ⟨_, by simp [Above.as, v], v, c⟩)
        · simp only [Above.as, update_of_ne q]
          refine (X.shade x).imp_left fun ⟨y, hy, z⟩ => ⟨y, ?_, z⟩
          have : y ≠ w := fun u => q (u ▸ z.symm)
          simp [Above.as] at hy ⊢; tauto
      · rcases List.mem_cons.1 z with z | z
        · cases (Prod.mk.inj z).1
          exact ⟨_, w.2.1, st.1, ⟨_, _, G, m, nt, B.seated st⟩, (Prod.mk.inj z).2.symm, fun _ => c⟩
        · exact X.binds j Wk ct msg z
    · obtain ⟨s', d', e₁, e₂, e₃, e₄, e₅⟩ := ih (pre ++ [w]) s d e (by simpa using B) (by simpa using X) fun y hy => by
        rcases List.mem_append.1 hy with hy | hy
        · exact n y hy
        · cases List.mem_singleton.1 hy; exact mt (G₀.sent (a := s)).2 c
      exact ⟨_, d', law_then_map e₁ _, by simpa [Above.as] using e₂, by simpa [Above.as] using e₃, e₄, e₅⟩
/-- A new state waits: its reply is the cell of shade on the right, and sd xor the cell on the left. -/
theorem Extra.waits (h : Extra t ts form pts S a d S') (f : form = .gates) {x k b salt r S₁ S₁'} (st : Seat d g x.1 k)
    (o : (d.links x).other = some ((b.u, salt), none)) (n : ¬ SentAll ts a.sent b.x) {pts'} (m : pts ⊆ pts')
    (cm : .inl (.s (.commit g.gid x.1 (vals t g x.1 k b.u salt).sd)) ∈ pts') (nt : Noted t g pts' b)
    (e : S₁ b.x = some (xor r (vals t g x.1 k b.u salt).sd)) (e' : S₁' b.x = some r)
    (tables : (S₁ = S ∧ S₁' = S') ∨ (∀ w ∈ a.waiting, w.2.1.x ≠ b.x) ∧ (∀ y ≠ b.x, S₁ y = S y) ∧ ∀ y ≠ b.x, S₁' y = S' y)
    (same : a' = { a with slots := update a.slots x ⟨true, none, some b⟩, log := (x.1, b.note) :: a.log, waiting := (x, b, r) :: a.waiting }) :
    Extra t ts form pts' S₁ a' d S₁' := by
  have X := h.1.step (a' := { a with slots := update a.slots x ⟨true, none, some b⟩, log := (x.1, b.note) :: a.log }) (d' := d) m
    (List.subset_cons_self ..) h.1.early (fun _ => id) (fun _ => .inl) rfl rfl (fun _ => id) (fun _ _ _ => id) (fun _ _ => rfl)
    (fun y b' q g' hg => by
      by_cases c : y = x
      · subst c; simp only [update_self, Option.some.injEq] at q; subst q; cases st.1.symm.trans hg; exact nt
      · simp only [update_of_ne c] at q; exact (h.1.held y b' q g' hg).mono m) (fun _ _ _ _ => .inl) fun _ _ _ _ => .inl
  subst same
  refine ⟨{ X with wait := fun w hw => ?_, shade := fun y => ?_ }, fun w hw => ?_⟩
  · rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨f, e', g, k, salt, st, o, e, cm, nt⟩
    · obtain ⟨f, p, g, k, salt, q₁, q₂, q₃, q₄⟩ := X.wait w hw
      rcases tables with ⟨rfl, rfl⟩ | ⟨ne, z, z'⟩
      · exact ⟨f, p, g, k, salt, q₁, q₂, q₃, q₄⟩
      · exact ⟨f, (z' _ (ne w hw)).trans p, g, k, salt, q₁, q₂, (z _ (ne w hw)).trans q₃, q₄⟩
  · by_cases c : y = b.x
    · exact .inl ⟨_, List.mem_cons_self, c.symm⟩
    · have z : S₁ y = S y ∧ S₁' y = S' y := tables.elim (fun ⟨p, q⟩ => by rw [p, q]; exact ⟨rfl, rfl⟩) fun ⟨_, p, q⟩ => ⟨p y c, q y c⟩
      rw [z.1, z.2]
      exact (X.shade y).imp_left fun ⟨w, hw, q⟩ => ⟨w, List.mem_cons_of_mem _ hw, q⟩
  · rcases List.mem_cons.1 hw with rfl | hw
    exacts [n, h.2 w hw]
end Rime.Turns
