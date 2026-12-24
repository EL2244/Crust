import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreRel
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Rounds
import MoulinHelped.Sealed.OnBytes.Proof.CoreGame
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Approvals.Core (μ₀)
open MoulinHelped.Sealed.OnBytes.Core (Plain Heard' Loaded Flows entries)
variable {g : Fix G} {K : Keys G} {o : Origin G} {H : Path G} {i : Party G} {d d' : Dict G} {z z' : GameState G} {u : Shelf G} {used : Used G}

/-! ## Programs over deeds -/
theorem rights_pure (a : α) (σ : Under G) : rights g (pure a) σ = .pure (a, σ) := PMF.pure_map ..
theorem rights_bind (p : Deeds G α) (f : α → Deeds G β) (σ) : rights g (p >>= f) σ = (rights g p σ).bind fun r => rights g (f r.1) r.2 := by
  unfold rights
  rw [serve_bind', serve_bind', fixed_bind, PMF.map_bind, PMF.bind_map]; rfl
theorem rights_then {p : Deeds G α} {a σ σ'} (f : α → Deeds G β) (h : rights g p σ = .pure (a, σ')) : rights g (p >>= f) σ = rights g (f a) σ' := by
  rw [rights_bind, h, PMF.pure_bind]
theorem rights_map {p : Deeds G α} {a σ σ'} (f : α → β) (h : rights g p σ = .pure (a, σ')) : rights g (f <$> p) σ = .pure (f a, σ') :=
  (rights_then _ h).trans (rights_pure ..)
theorem rights_cell (c : Cell G) (σ : Under G) : rights g (cell c) σ = .pure (cellAt g c, σ) := PMF.pure_map ..
theorem rights_extra (c : Extra G) (σ : Under G) : rights g (extra c) σ = .pure (extraAt g c, σ) := PMF.pure_map ..
theorem rights_mapM {f : α → Deeds G β} {v : α → β} {σ} (l : List α) (h : ∀ a ∈ l, rights g (f a) σ = .pure (v a, σ)) :
    rights g (l.mapM f) σ = .pure (l.map v, σ) := by
  induction l with
  | nil => exact rights_pure ..
  | cons a l ih => rw [List.mapM_cons, rights_then _ (h a (.head _)), rights_then _ (ih fun b m => h b (.tail _ m))]; exact rights_pure ..
theorem rights_each {n : ℕ} {f : Fin n → Deeds G β} {v : Fin n → β} {σ} (h : ∀ a, rights g (f a) σ = .pure (v a, σ)) :
    rights g (each n f) σ = .pure (v, σ) := by
  induction n with
  | zero => exact (rights_pure ..).trans (congrArg (fun v => PMF.pure (v, σ)) (funext fun j => j.elim0))
  | succ n ih => rw [each, rights_then _ (h 0), rights_then _ (ih fun j => h j.succ)]; exact (rights_pure ..).trans (congrArg (fun v => PMF.pure (v, σ)) (Fin.cons_self_tail v))
theorem acts_pure (a : α) (b : Books W) (σ) : acts g (pure a) b σ = .pure ((a, b), σ) := rights_pure ..
theorem acts_then {p : Act W α} {a b b' σ σ'} (f : α → Act W β) (h : acts g p b σ = .pure ((a, b'), σ')) : acts g (p >>= f) b σ = acts g (f a) b' σ' :=
  rights_then (p := p.run b) (fun r => (f r.1).run r.2) h
theorem acts_lift {p : Deeds G α} {a σ σ'} (b : Books W) (h : rights g p σ = .pure (a, σ')) : acts g (monadLift p : Act W α) b σ = .pure ((a, b), σ') :=
  (rights_then (fun a => pure (a, b)) h).trans (rights_pure ..)
theorem acts_get (b : Books W) (σ) : acts g get b σ = .pure ((b, b), σ) := rights_pure ..
theorem acts_set (b b' : Books W) (σ) : acts g (set b') b σ = .pure ((⟨⟩, b'), σ) := rights_pure ..
theorem acts_modify (f : Books W → Books W) (b σ) : acts g (modify f) b σ = .pure ((⟨⟩, f b), σ) := rights_pure ..
/-- A call of the shelf. -/
theorem rights_aid (x : Aid G) : rights g (aid x) (d, z, u, used) = (fixed g (up (x.under false u))).map fun r => (r.1, d, z, r.2, used) := by
  show (fixed g ((_ <$> _) >>= _)).map _ = _
  rw [bind_map_left, fixed_bind, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun r => PMF.pure_map ..)

/-! ## What a move leaves alone -/
/-- The move touches the early run c and the late run c', and may add late runs. -/
structure Shifted (c c' : Option ℕ) (z z' : GameState G) : Prop where
  (len : z'.1.runs.length = z.1.runs.length) (leads : ∀ k, leaders z'.1 k ≤ leaders z.1 k)
  (early : ∀ e, some e ≠ c → z'.1.runs[e]? = z.1.runs[e]?) (late : ∀ e < z.2.runs.length, some e ≠ c' → z'.2.runs[e]? = z.2.runs[e]?)
  (grow : z.2.runs.length ≤ z'.2.runs.length) (tags : z.1.tags ⊆ z'.1.tags) (tags' : z.2.tags ⊆ z'.2.tags)
  (tables : ∀ I T, z.1.tables.lookup I = some T → z'.1.tables.lookup I = some T)
/-- The same, for a move outside four rounds. -/
structure Moved (c c' : Option ℕ) (z z' : GameState G) : Prop extends Shifted c c' z z' where
  fast : z'.2.fast = z.2.fast
theorem Shifted.refl {c c'} : Shifted c c' z z :=
  ⟨rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, le_rfl, List.Subset.refl _, List.Subset.refl _, fun _ _ => id⟩
theorem Moved.refl {c c'} : Moved c c' z z := ⟨.refl, rfl⟩
theorem Mirror.shifted {c c' r₁ t κ spent p} {m : Memory G} (h : Mirror z r₁ t κ spent p m) (mv : Shifted c c' z z') (e : m.phases 0 = none → some p.no ≠ c)
    (e' : ∀ n ∈ p.load, some n ≠ c') : Mirror z' r₁ t κ spent p m := by
  unfold Mirror OnBytes.Core.Mirror at h ⊢
  split at h
  · rename_i u _
    obtain ⟨ld, a', ha, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 h₆
    obtain ⟨I, hI, tI⟩ := Option.bind_eq_some_iff.1 hT
    refine ⟨ld, a', (mv.early _ (e u)).trans ha, h₁, h₂, h₃, h₄, ?_, by simp [hI, mv.tables I T tI]⟩
    rw [← h₅, own_eq hI tI, own_eq hI (mv.tables I T tI)]
  · obtain ⟨n, ld, a', ha, lt⟩ := h
    exact ⟨n, ld, a', (mv.late _ (List.getElem?_eq_some_iff.1 ha).1 (e' n ld)).trans ha, lt⟩
  · exact h
theorem Mirror.moved {c c' r₁ t κ spent p} {m : Memory G} (h : Mirror z r₁ t κ spent p m) (mv : Moved c c' z z') (e : m.phases 0 = none → some p.no ≠ c)
    (e' : ∀ n ∈ p.load, some n ≠ c') : Mirror z' r₁ t κ spent p m := h.shifted mv.toShifted e e'
theorem Copy.shifted {c c' r₁ p} {m : Memory G} (h : Copy z r₁ p m) (mv : Shifted c c' z z') (e : m.phases 0 = none → some p.no ≠ c)
    (e' : ∀ n ∈ p.load, some n ≠ c') : Copy z' r₁ p m := by
  unfold Copy at h ⊢
  split at h
  · rename_i u _
    obtain ⟨ld, a', ha, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 h₆
    obtain ⟨I, hI, tI⟩ := Option.bind_eq_some_iff.1 hT
    refine ⟨ld, a', (mv.early _ (e u)).trans ha, h₁, h₂, h₃, h₄, ?_, by simp [hI, mv.tables I T tI]⟩
    rw [← h₅, own_eq hI tI, own_eq hI (mv.tables I T tI)]
  · obtain ⟨n, ld, a', ha, lt⟩ := h
    exact ⟨n, ld, a', (mv.late _ (List.getElem?_eq_some_iff.1 ha).1 (e' n ld)).trans ha, lt⟩
  · exact h
theorem Copy.moved {c c' r₁ p} {m : Memory G} (h : Copy z r₁ p m) (mv : Moved c c' z z') (e : m.phases 0 = none → some p.no ≠ c)
    (e' : ∀ n ∈ p.load, some n ≠ c') : Copy z' r₁ p m := h.shifted mv.toShifted e e'
theorem tagAt.shifted {c c' r₁ j y} {m : Memory G} (h : tagAt z r₁ m j y) (mv : Shifted c c' z z') : tagAt z' r₁ m j y := by
  unfold tagAt OnBytes.Core.tagAt at h ⊢
  split at h
  exacts [mv.tags' h, mv.tags h, h]
theorem tagAt.moved {c c' r₁ j y} {m : Memory G} (h : tagAt z r₁ m j y) (mv : Moved c c' z z') : tagAt z' r₁ m j y := h.shifted mv.toShifted
theorem Dealt.shifted {c c' root p} (h : Dealt g o z root p) (mv : Shifted c c' z z') (e : some p.no ≠ c) (e' : ∀ n ∈ p.load, some n ≠ c') : Dealt g o z' root p :=
  ⟨h.1.shifted mv (fun _ => e) e', fun a ha => h.2 a ((mv.early _ e).symm.trans ha)⟩
theorem Dealt.moved {c c' root p} (h : Dealt g o z root p) (mv : Moved c c' z z') (e : some p.no ≠ c) (e' : ∀ n ∈ p.load, some n ≠ c') : Dealt g o z' root p :=
  h.shifted mv.toShifted e e'
/-- A move outside four rounds leaves a waiting run alone. -/
theorem Waits.moved {c c' r₁ b n v y} (h : Waits z r₁ b n v y) (mv : Moved c c' z z') (e : some n ≠ c') : Waits z' r₁ b n v y := by
  obtain ⟨a', ha, h⟩ := h
  exact ⟨a', (mv.late _ (List.getElem?_eq_some_iff.1 ha).1 e).trans ha, mv.fast ▸ h⟩
theorem tidy_init : Tidy ({} : Dict G) GameState.init :=
  ⟨nofun, nofun, nofun, nofun, fun c a e => by simp [GameState.init] at e, rfl, nofun, nofun, fun _ _ => rfl, nofun,
    fun _ => ⟨fun _ => rfl, fun a e => by simp [GameState.init] at e⟩, nofun⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
