import Graupel.Flat.Proof.Last.Good
/-! # The last lock secret: the solver's acts against the games' acts -/
noncomputable section
namespace Graupel.Flat.Signer.Fifth
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Sign (Caps Held Fine placed)
open Graupel.Lock (told coin joined)
open scoped ENNReal
variable (C : Caps) (k : Holder) (G : Values) (D : LockSecret) (p : Prog (Call Inner (Fin 8)) InReply Output)
theorem streams_put (s : Late) (z : Point) (y : LastStream × Option Halves) :
    Late.streams { s with read := update s.read z (some y) } = update s.streams z (some y.1) := by
  funext z'
  by_cases c : z' = z
  · subst c; simp only [Late.streams, update_self, Option.map_some]
  · simp only [Late.streams, update_of_ne c]
theorem peek_look (s : Late) (z : Point) : peek s.streams z = (s.look z).map fun y => (y.1.1, y.2.streams) := by
  unfold peek Late.look
  cases e : s.read z with
  | some y => simp only [Late.streams, e, Option.map_some, Option.elim, PMF.pure_map]
  | none =>
    rw [show s.streams z = none by simp only [Late.streams, e, Option.map_none], ← first_fst (s.keys z.1) z]
    simp only [Option.elim, PMF.map_comp, comp_def, streams_put]
/-- The act on the lock agrees, if the samples that a read finds give the symbols of the game. -/
theorem lock_proj (b : Bool) (s : Late) (x : Close) (d : Try) (h : Held)
    (use : Shut x d h → ∀ y ∈ (s.look (spot d)).support, (y.1.2.elim (unif _) fun a => (rests C b).bind fun w =>
      symbols C x d h (firstTerms k G x d h) (paired C b D a w)) = led C b D x d h (firstTerms k G x d h) y.1.1) :
    kept C k G b D (.lock x d h) s.streams = (deferred C k G b D (.lock x d h) s).map fun r => (r.1, r.2.streams) := by
  simp only [kept, deferred]
  split_ifs with c
  · rw [peek_look, PMF.bind_map, PMF.map_bind]
    refine bind_congr_on fun y hy => ?_
    have e : (y.2.spend (spot d) y.1.1).streams = y.2.streams := (streams_put ..).trans (update_eq_self_iff.2 (by
      simp only [Late.streams, (mem_look (t := .start) hy).1, Option.map_some]))
    rw [use c y hy, PMF.map_comp]
    simp only [comp_def, e]
  · rw [PMF.map_comp]; rfl
theorem step_streams (b : Bool) (t : Trials) (s : Late) (x : Call Inner (Fin 8))
    (lock : ∀ x μ d h, t.stage x.τ = .told μ d → kept C k G b D (.lock x d h) s.streams =
      (deferred C k G b D (.lock x d h) s).map fun r => (r.1, r.2.streams)) :
    step C k G (kept C k G b D) x (t, s.streams) =
      (step C k G (deferred C k G b D) x (t, s)).map fun r => (r.1, r.2.1, r.2.2.streams) :=
  step_proj C k G _ t _ Late.streams s x (fun z => by simp only [kept, deferred, peek_look, PMF.map_comp, comp_def])
    (fun _ => by simp only [kept, deferred, PMF.pure_map]; rfl) lock
theorem lock_false (grid : 11 ≤ C.bits) (s : Late) (x : Close) (d : Try) (h : Held) :
    kept C k G false D (.lock x d h) s.streams = (deferred C k G false D (.lock x d h) s).map fun r => (r.1, r.2.streams) := by
  refine lock_proj C k G D false s x d h fun _ y _ => ?_
  rw [led, if_neg Bool.false_ne_true]
  cases y.1.2 with
  | none => rw [Option.elim]
  | some a => rw [Option.elim]; exact use_false D x d h _ a grid
theorem late_false (grid : 11 ≤ C.bits) (t : Trials) (s : Late) :
    worth C k G (kept C k G false D) p t s.streams = worth C k G (deferred C k G false D) p t s :=
  Lock.val_proj (h := step C k G (kept C k G false D)) (h' := step C k G (deferred C k G false D))
    (fin := fun o s => verdict k G o s.1) (fin' := fun o s => verdict k G o s.1)
    (fun s : Trials × Late => (s.1, s.2.streams)) (fun _ _ => rfl)
    (fun x s => step_streams C k G D false s.1 s.2 x fun x _ d h _ => lock_false C k G D grid s.2 x d h) p (t, s)

/-- No identifier has repeated, and m more oracle calls keep the named identifiers within N and the number of blocks. -/
def Sound (N m : ℕ) (s : Trials × Late) : Prop := Good s.1 s.2 ∧ ∃ F, Covers F s.2 ∧ #F + m ≤ N + s.1.blocks.length
theorem sound_step {N m : ℕ} {t : Trials} {s : Late} (inv : Sound N m (t, s)) (x : Call Inner (Fin 8))
    (calm : ∀ nb, x ≠ .more nb) (room : x.isOra.toNat ≤ m) : ∀ r ∈ (step C k G (deferred C k G true D) x (t, s)).support,
      Sound N (m - x.isOra.toNat) r.2 ∧ r.2.1.blocks = t.blocks := by
  obtain ⟨g, F, c, le⟩ := inv
  have still {t' : Trials} {s' : Late} {j : ℕ} (g' : Good t' s') (c' : Covers F s') (e : t'.blocks = t.blocks) :
      Sound N (m - j) (t', s') ∧ t'.blocks = t.blocks := ⟨⟨g', F, c', by rw [e]; dsimp only at le; omega⟩, e⟩
  intro r hr
  rcases x with ((y | ⟨id, p, v⟩) | z) | nb | u
  · rw [step_hash, PMF.mem_support_pure_iff] at hr; subst hr; exact still g c rfl
  · rw [step_last, PMF.mem_support_map_iff] at hr
    obtain ⟨_, hy, rfl⟩ := hr
    obtain ⟨y, hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨-, -, good, cov⟩ := mem_look (t := t) hy'
    refine ⟨⟨good g, insert id F, cov _ (c.mono (subset_insert ..)) (mem_insert_self ..), ?_⟩, rfl⟩
    have := card_insert_le id F
    change 1 ≤ m at room
    change _ + (m - 1) ≤ N + t.blocks.length
    dsimp only at le; omega
  · rw [step_cell, PMF.mem_support_pure_iff] at hr; subst hr; exact still g c rfl
  · exact (calm nb rfl).elim
  by_cases quiet : ∀ x, u ≠ .close x
  · rw [step_quiet _ _ _ _ _ _ _ quiet, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    obtain h | h := mem_told _ (leaves_quiet C k u t quiet) y hy
    · exact still (g.shrinks h) c h.blocks
    · exact still (g.starts h) c h.1
  obtain ⟨x, rfl⟩ : ∃ x, u = .close x := by simpa using quiet
  by_cases h : ∀ μ d, t.stage x.τ ≠ .told μ d
  · rw [step_idle _ _ _ _ _ _ h, PMF.mem_support_pure_iff] at hr; subst hr; exact still g c rfl
  obtain ⟨μ, d, h⟩ : ∃ μ d, t.stage x.τ = .told μ d := by simpa using h
  have shut := g.shrinks (shrinks_closed t x μ d)
  rw [step_close _ _ _ _ _ _ h] at hr
  cases e : d.held with
  | none => rw [e] at hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact still shut c rfl
  | some a =>
    rw [e] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    split_ifs at hy
    swap; · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact still shut c rfl
    simp only [deferred] at hy
    split_ifs at hy
    swap; · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact still shut c rfl
    obtain ⟨w, hw, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨-, -, good, cov⟩ := mem_look (t := t) hw
    obtain ⟨gk, eK, -⟩ := (g.held x.τ d (by rw [h]; rfl)).1
    have m : (spot d).1 ∈ F := c.1 d.id (by simp [show s.keys d.id = _ from eK])
    exact still ((good g).spend h _) ((cov F c m).put m _) rfl
theorem sound_more {N m : ℕ} {t : Trials} {s : Late} (inv : Sound N m (t, s)) (nb : Fin 8) {δ : ℝ≥0∞}
    (hδ : δ = (N + C.blocks : ℕ) / 2 ^ 384) : mean (step C k G (deferred C k G true D) (.more nb) (t, s))
      (fun r => ind (¬ Sound N m r.2) + (C.blocks - r.2.1.blocks.length : ℕ) * δ) ≤ (C.blocks - t.blocks.length : ℕ) * δ := by
  rw [step_more]
  split_ifs with room
  swap; · rw [mean_pure, ind_neg (not_not.2 inv), zero_add]
  obtain ⟨g, F, c, le⟩ := inv
  dsimp only at le
  simp only [deferred, PMF.pure_map, mean_bind, mean_pure]
  refine (mean_mono _ (g' := fun ids => ind (¬ (Injective (fun b : Fin (nb + 1) => ids (b.castLE nb.2)) ∧
    ∀ b : Fin (nb + 1), ids (b.castLE nb.2) ∉ F)) + (C.blocks - (t.blocks.length + (nb + 1)) : ℕ) * δ)
    fun ids _ => mean_le _ fun b hb => add_le_add (ind_mono (mt fun new => ?_)) (by simp [grown])).trans ?_
  · have named (i) : (b i).1 = ids (i.castLE nb.2) := by
      rw [PMF.mem_support_iff, newBlocks, each_apply, prod_ne_zero_iff] at hb
      obtain ⟨v, -, e⟩ := (PMF.mem_support_map_iff ..).1 (hb i (mem_univ i))
      exact (congrArg Prod.fst e).symm
    have list : (List.ofFn b).map (·.1) = List.ofFn fun i : Fin (nb + 1) => ids (i.castLE nb.2) := by
      rw [List.map_ofFn]; exact congrArg _ (funext named)
    refine ⟨g.grown c (list ▸ List.nodup_ofFn.2 new.1) fun v hv => ?_, _, c.grown _, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
      exact named i ▸ new.2 i
    · have := (card_union_le F _).trans (Nat.add_le_add_left (List.toFinset_card_le ((List.ofFn b).map (·.1))) _)
      simp only [grown, List.length_append, List.length_map] at this ⊢
      omega
  · rw [mean_add_const, show C.blocks - t.blocks.length = nb + 1 + (C.blocks - (t.blocks.length + (nb + 1))) by omega,
      Nat.cast_add (nb + 1 : ℕ), add_mul]
    refine add_le_add_left ((clash F nb).trans ?_) _
    rw [hδ]
    exact mul_le_mul_right (ENNReal.div_le_div_right (Nat.cast_le.2 (by omega)) _) _
theorem late_true {n : ℕ} (few : Law.Calls Call.isOra p n) :
    worth C k G (kept C k G true D) p .start (fun _ => none) ≤
      worth C k G (deferred C k G true D) p .start ⟨fun _ => none, fun _ => none⟩ +
        C.blocks * ((n + C.blocks : ℕ) / 2 ^ 384) := by
  refine val_le_proj (fin := fun o s => verdict k G o s.1) Call.isOra (fun s : Trials × Late => (s.1, s.2.streams)) (Sound n)
    (fun s => (C.blocks - s.1.blocks.length : ℕ) * ((n + C.blocks : ℕ) / 2 ^ 384)) (fun _ _ => PMF.coe_le_one ..) (fun _ _ => rfl)
    (fun x m s inv => step_streams C k G D true s.1 s.2 x fun x μ d h e => lock_proj C k G D true s.2 x d h fun c y hy => ?_)
    (fun x m s inv room => ?_) p n (.start, ⟨fun _ => none, fun _ => none⟩) few ⟨?_, ∅, ?_, by simp⟩
  · obtain ⟨read, -, good, -⟩ := mem_look (t := s.1) hy
    obtain ⟨a, ea, fit⟩ := (good inv.1).ready e read
    rw [ea]
    exact use_true D x d h _ a _ fit c (inv.1.told _ μ d e)
  · by_cases calm : ∀ nb, x ≠ .more nb
    · refine mean_le _ fun r hr => ?_
      obtain ⟨a, b⟩ := sound_step C k G D inv x calm room r hr
      rw [ind_neg (not_not.2 a), zero_add, b]
    · obtain ⟨nb, rfl⟩ : ∃ nb, x = .more nb := by simpa using calm
      exact sound_more C k G D inv nb rfl
  · exact ⟨fun _ h => (nomatch h), List.nodup_nil, fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h),
      fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ h => nomatch h⟩
  · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
end Graupel.Flat.Signer.Fifth
