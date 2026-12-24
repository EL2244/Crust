import Ogive.Proof.Three.HalvesSends
import Ogive.Proof.Three.KeysAlgebra
import Common.Ladder.Proof.Convolve
/-! # The law of the keys that a Release sends -/
noncomputable section
namespace Ogive.Three.Proof.KeysStep
open Classical Finset Function Common Common.Hop Three.Front CoreTie BareStep HalvesStep
open scoped ENNReal
variable {Γ : Setting} {A : Mat} {w : Written Γ} {S : Seats Γ} {pid lb : Hash} {p l : Fin 3}

theorem le_unmap {α β γ : Type} {μ : PMF α} {ν : PMF β} {f : β → γ} {r : α → γ → Prop} (h : Le μ (ν.map f) r) : Le μ ν fun a b => r a (f b) := fun F G e => by
  refine (h F (fun c => ⨅ (b) (_ : f b = c), G b) fun a c x => le_iInf₂ fun b hb => e a b (by subst hb; exact x)).trans ?_
  rw [avg_map]; exact avg_le_avg fun b _ => iInf₂_le (f := fun b' (_ : f b' = f b) => G b') b rfl
/-- The cells of a seal and of a cover, and the code that reads a cover. -/
abbrev sealCell (a b : Γ.Party) (lb : Hash) : Cell Γ := .ora (ky (.seal a b lb))
abbrev coverCell (pid : Hash) (S : Seats Γ) (g : Fin 3) (lb : Hash) : Cell Γ := .str pid (S.group g) (.cover lb)
def cover (A : Mat) (w : Written Γ) (pid : Hash) (S : Seats Γ) (g : Fin 3) (lb : Hash) : L Γ Key := low .late A w (stream pid S g (.cover lb))
theorem cover_hidden {g} (h : Hidden S g) : cover A w pid S g lb = cell (coverCell pid S g lb) := by
  simp only [cover, low, stream, F, H, Common.via_bind, via_call]
  rw [look_pool, if_neg h]
  show look .late A w (pt (.stream 0 pid (S.group g) (.cover lb))) = _
  rw [look_stream, if_neg h, hidden_late]
theorem cover_known {g} (h : ¬ Hidden S g) : Only (¬ Loud ·) (cover A w pid S g lb) := HalvesStep.only_low (only_stream ⟨trivial, fun _ => not_not.1 h⟩)
def keyCode (A : Mat) (w : Written Γ) (pid : Hash) (S : Seats Γ) (p : Fin 3) (lb : Hash) (l : Fin 3) : L Γ Key :=
  cell (sealCell (S l) (S p) lb) >>= fun s : Key => (s + ·) <$> cover A w pid S (l + 1) lb
theorem low_covered : low .late A w (covered pid S p lb) = each 3 fun l => if l = p then pure 0 else keyCode A w pid S p lb l := by
  simp only [low, covered, via_each, via_ite, Common.via_bind, Common.via_pure, F, via_call]; rfl
theorem low_sealOf : low .late A w (sealOf S l lb) = cell (sealCell (S l) (S (l + 1)) lb) >>= fun s : Key => (s + ·) <$> cell (sealCell (S l) (S (l + 2)) lb) := by
  simp only [low, sealOf, Common.via_bind, Common.via_pure, F, via_call]; rfl
/-- The special cells that a Release at the place p reads for its keys. -/
def ForKeys (S : Seats Γ) (p : Fin 3) (lb : Hash) (z : Cell Γ) : Prop := Loud z → (∃ a, z = sealCell a (S p) lb) ∨ ∃ pid G, z = .str pid G (.cover lb)
theorem only_cover {g} {U : Cell Γ → Prop} (h : ∀ z, ¬ Loud z → U z) (h' : U (coverCell pid S g lb)) : Only U (cover A w pid S g lb) := by
  by_cases c : Hidden S g
  · rw [cover_hidden c]; exact only_call h'
  · exact (cover_known c).mono h
theorem only_keys : Only (ForKeys S p lb) (low .late A w (covered pid S p lb)) := by
  rw [low_covered]
  exact only_each fun l => only_ite (fun _ => trivial) fun _ => only_bind (only_call fun _ => .inl ⟨_, rfl⟩) fun _ =>
    only_map _ (only_cover (fun _ n h => (n h).elim) fun _ => .inr ⟨_, _, rfl⟩)
theorem group_inj (s : Seated .three S) {g g' : Fin 3} (h : S.group g = S.group g') : g = g' := by
  have a := (group_mem (S := S) (g := g') (i := S g)).1 (h ▸ group_mem.2 (.inl rfl))
  have b := (group_mem (S := S) (g := g') (i := S (g + 1))).1 (h ▸ group_mem.2 (.inr rfl))
  simp only [(seated_inj s).eq_iff] at a b
  clear h; revert g g'; decide
variable {sp : Cell Γ → Prop} {g : Table Γ}
theorem once_keys (s : Seated .three S) (n : ∀ z, sp z → Loud z) : ∃ U, Once sp g (low .late A w (covered pid S p lb)) U fun _ => True := by
  rw [low_covered]
  refine ⟨_, Once.each' (U := fun l => {sealCell (S l) (S p) lb} ∪ {coverCell pid S (l + 1) lb}) (fun l => ?_) fun l l' ne => ?_⟩
  · split_ifs
    · trivial
    · refine (once_call _).bind (fun _ _ => Once.map ?_) (by simp)
      by_cases c : Hidden S (l + 1)
      · rw [cover_hidden c]; exact once_call _
      · exact (once_off ((cover_known c).mono fun z h h' => h (n z h'))).mono (by simp) fun _ => id
  · have a : S l ≠ S l' := (seated_inj s).ne ne
    have b : S.group (l + 1) ≠ S.group (l' + 1) := fun h => ne (add_right_cancel (group_inj s h))
    simp [onFun, a.symm, b.symm]
theorem add_unif (μ : PMF Key) : ((unif Key).bind fun s => μ.map (s + ·)) = unif Key := by
  have (s : Key) : μ.map (s + ·) = μ.bind fun c => PMF.pure (c + s) := congrArg _ (funext fun c => congrArg _ (add_comm ..))
  simp only [this]
  rw [PMF.bind_comm]
  exact (congrArg _ (funext fun c => unif_map_add c)).trans (PMF.bind_const ..)
variable {ν : (z : Cell Γ) → PMF z.Ans}
theorem anew_seal (h : sp (sealCell (S l) (S p) lb)) : anew (Cell.law true) sp g (keyCode A w pid S p lb l) = unif Key := by
  simp only [keyCode, anew_bind, anew_map, cell, anew_call, if_pos h]; exact add_unif _
theorem anew_cover (h : ¬ sp (sealCell (S l) (S p) lb)) (c : Hidden S (l + 1)) (h' : sp (coverCell pid S (l + 1) lb)) :
    anew (Cell.law true) sp g (keyCode A w pid S p lb l) = unif Key := by
  simp only [keyCode, cover_hidden c, anew_bind, anew_map, cell, anew_call, if_neg h, if_pos h', PMF.pure_bind]; exact unif_map_add _
/-- The law of all keys from the law of each. -/
theorem anew_keys (φ : Fin 3 → Key → Key) (h : ∀ l, anew ν sp g (if l = p then pure 0 else keyCode A w pid S p lb l) = (unif Key).map (φ l)) :
    anew ν sp g (low .late A w (covered pid S p lb)) = (unif (Fin 3 → Key)).map fun k l => φ l (k l) := by
  rw [low_covered, anew_each, funext h, Ladder.each_map, Ladder.each_unif]
theorem unif_swap {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α × β → PMF γ) :
    (unif (α × β)).bind f = (unif β).bind fun b => (unif α).bind fun a => f (a, b) := by
  rw [unif_prod, PMF.bind_bind, PMF.bind_comm]; simp only [PMF.bind_map]; rfl
end Ogive.Three.Proof.KeysStep
