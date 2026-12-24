import KeyMoves.Proof.EngineManyKeeps

/-! # The hosts below the front: one system for each working key, and books with one cap -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_maps)
open MoulinTables (Book Vault Call KeyTest keeper)

theorem keeps_left {Y Z τ : Type} {A : Y → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (G : (x : Y) → τ → PMF (A x × τ)) (x : Y) (T s) :
    under G (keeps ν) (.inl x) (T, s) = (G x s).map fun r => (r.1, T, r.2) := by
  show (lawWith G ((·, T) <$> call x) s).map _ = _
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem keeps_right {Y Z τ : Type} {A : Y → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (G : (x : Y) → τ → PMF (A x × τ)) (z : Z) (T s) :
    under G (keeps ν) (.inr z) (T, s) = (ro ν z T).map fun r => (r.1, r.2, s) := by
  rcases h : T z with _ | v
  · rw [ro_none ν h, PMF.map_comp]
    simp only [under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [ro_some ν h, PMF.pure_map]
    simp only [under, keeps, h]; exact PMF.pure_map ..
theorem fixed_hosted {Y α σ : Type} {A : Y → Type} (H : Bytes → Out) (k : (x : Y) → σ → P (A x × σ)) (p : Prog Y A α) (s : σ) :
    fixed (V := fun _ => Out) H (p.serve k s) = lawWith (fun x s => fixed (V := fun _ => Out) H (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih =>
    show fixed H (k x s >>= fun r => (f r.1).serve k r.2) = _
    rw [fixed_bind]; exact congrArg (PMF.bind _) (funext fun r => ih r.1 r.2)

section Books
variable {ι : Type} (s : ι → Crew) (Q : ℕ) (key : KeyOnly.Key) (H : Bytes → Out)
abbrev Vaults := (i : ι) → Vault (s i).p
def vaults : (c : Bytes ⊕ VaultCalls s) → Vaults s → P (Two (fun _ => Out) (VaultCalls.Reply s) c × Vaults s)
  | .inl x, V => (·, V) <$> call x
  | .inr ⟨i, x⟩, V => (fun r => (r.1, update V i r.2)) <$> sample (Vault.answer key x (V i))
def toVault (i : ι) : (z : Bytes ⊕ MoulinTables.Ask (s i).p) → Prog (Bytes ⊕ VaultCalls s) (Two (fun _ => Out) (VaultCalls.Reply s))
    (Two (fun _ => Out) MoulinTables.Ask.Reply z)
  | .inl y => call (R := Two (fun _ => Out) (VaultCalls.Reply s)) (.inl y) | .inr y => call (R := Two (fun _ => Out) (VaultCalls.Reply s)) (.inr ⟨i, y⟩)
def booksAll : (c : Bytes ⊕ CrewCalls s) → Books s → Prog (Bytes ⊕ VaultCalls s) (Two (fun _ => Out) (VaultCalls.Reply s))
    (Two (fun _ => Out) (CrewCalls.Reply s) c × Books s)
  | .inl x, B => (·, B) <$> call (R := Two (fun _ => Out) (VaultCalls.Reply s)) (.inl x)
  | .inr ⟨i, x⟩, B => (fun r => (r.1, update B.1 i r.2, B.2 + r.2.tries - (B.1 i).tries)) <$>
      (Book.step (s i).C (s i).C' (Q - B.2 + (B.1 i).tries) x (B.1 i)).via (toVault s i)
/-- Books and vaults under the fixed hash. -/
def crews : (c : Bytes ⊕ CrewCalls s) → Books s × Vaults s → PMF (Two (fun _ => Out) (CrewCalls.Reply s) c × Books s × Vaults s) :=
  under (fun c V => fixed (V := fun _ => Out) H (vaults s key c V)) (booksAll s Q)
theorem crews_hash (z B) : crews s Q key H (.inl z) B = .pure (H z, B) := by
  simp only [crews, under, booksAll, vaults, lawWith_map, lawWith_call, fixed_map, fixed_call, PMF.pure_map]
theorem crews_book (i y B) : crews s Q key H (.inr ⟨i, y⟩) B = (bookAt (s i).C (s i).C' (Q - B.1.2 + (B.1.1 i).tries) key H y (B.1.1 i, B.2 i)).map
    fun r => (r.1, (update B.1.1 i r.2.1, B.1.2 + r.2.1.tries - (B.1.1 i).tries), update B.2 i r.2.2) := by
  have e := lawWith_abs (update B.2 i) (h := fun z v => fixed (V := fun _ => Out) H (keeper key z v))
    (h' := fun z V => lawWith (fun c V => fixed (V := fun _ => Out) H (vaults s key c V)) (toVault s i z) V) (fun z v => by
      cases z <;> simp only [toVault, lawWith_call, vaults, keeper, fixed_map, fixed_call, fixed_sample, PMF.pure_map, update_self, update_idem])
    (Book.step (s i).C (s i).C' (Q - B.1.2 + (B.1.1 i).tries) y (B.1.1 i)) (B.2 i)
  rw [update_eq_self] at e
  simp only [crews, under, booksAll, lawWith_map, lawWith_via, ← e, bookAt, fixed_hosted, PMF.map_comp]; rfl
theorem many_eq (A : Forger s (Bytes × Sig)) : fixed (V := fun _ => Out) H (gameMany s Q A) True = mean (KeyOnly.ideal Stock.key) fun key =>
    mean (lawWith (crews s Q key H) A ((fun _ => {}, 0), fun _ => {})) fun r =>
      ind (acc H key.pub.pk r.1.1 r.1.2 ∧ (∃ i, (r.2.1.1 i).key ≠ none) ∧ ∀ i, r.1.1 ∉ (r.2.1.1 i).signed) := by
  have e : gameMany s Q A = sample (KeyOnly.ideal Stock.key) >>= fun key => (A.serve (booksAll s Q) (fun _ => {}, 0)).serve (vaults s key) (fun _ => {}) >>= fun r =>
      (fun b => b ∧ (∃ i, (r.1.2.1 i).key ≠ none) ∧ ∀ i, r.1.1.1 ∉ (r.1.2.1 i).signed) <$> accepts call 55 key.pub.pk r.1.1.1 r.1.1.2 := by
    unfold gameMany aroundAll
    refine congrArg _ (funext fun key => congrArg₂ _ ?_ (funext fun r => (bind_pure_comp ..)))
    congr 2
  rw [e, ← mean_ind_true, fixed_bind, fixed_sample, mean_bind]
  refine congrArg _ (funext fun key => ?_)
  rw [fixed_bind, mean_bind, fixed_hosted, mean_lawWith_serve]
  refine congrArg _ (funext fun r => ?_)
  rw [fixed_map, fixed_accepts (f := H) fun _ => rfl, PMF.pure_map, mean_pure]
end Books

variable {T : Sorts} {D : Design T} {g : ℕ} (π : Plan D g) (Q : ℕ) (key : KeyOnly.Key) (H : Bytes → Out)
namespace Plan
abbrev Sides := (w : Serving D g) → Option ((π.at' w).envIdeal Q key H).σ
abbrev LeftLow := Common.Tab (fun _ : Pos T => Val T) × π.Sides Q key H
def lowL : (c : π.Sys ⊕ Pos T) → π.LeftLow Q key H → PMF (Two (Sys.Reply π) (fun _ => Val T) c × π.LeftLow Q key H) :=
  under (sideBy fun w => (π.at' w).envIdeal Q key H) (keeps fun _ => unif (Val T))
abbrev RightLow := Common.Tab (Two (fun _ : Pos T => Val T) (Own.Val π)) × Books π.crew × Vaults π.crew
def law' : (z : Pos T ⊕ π.Own) → PMF (Two (fun _ : Pos T => Val T) (Own.Val π) z) | .inl _ => unif (Val T) | .inr z => Team.Own.law _ z.2
def lowR : (c : (Bytes ⊕ CrewCalls π.crew) ⊕ Pos T ⊕ π.Own) → π.RightLow →
    PMF (Two (Two (fun _ => Out) (CrewCalls.Reply π.crew)) (Two (fun _ => Val T) (Own.Val π)) c × π.RightLow) :=
  under (crews π.crew Q key H) (keeps π.law')
variable {π Q key H}
/-- The state of a system, which is the first one if it has not started. -/
def got (σ : π.Sides Q key H) (w : Serving D g) : ((π.at' w).Below × Book (π.at' w).p × Vault (π.at' w).p) × Common.Tab (Team.Own.Val (π.at' w)) :=
  (σ w).getD (((π.at' w).start, {}, {}), fun _ => none)
theorem lowL_sys (w x) (l : π.LeftLow Q key H) : π.lowL Q key H (.inl ⟨w, .inr x⟩) l =
    (lawWith ((π.at' w).lawDown Q key H) ((π.at' w).down Q x (got l.2 w).1.1) ((got l.2 w).1.2, (got l.2 w).2)).map
      fun r => (r.1.1, l.1, update l.2 w (some ((r.1.2, r.2.1), r.2.2))) := by
  have e : sideBy (fun w => (π.at' w).envIdeal Q key H) ⟨w, .inr x⟩ l.2 =
      (((π.at' w).envIdeal Q key H).answer (.inr x) (got l.2 w)).map fun r => (r.1, update l.2 w (some r.2)) := by
    unfold sideBy got
    cases l.2 w <;> simp only [Option.elim, PMF.pure_bind, Option.getD] <;> congr!
  have e' := (π.at' w).ideal_answer Q key H x (got l.2 w).1.1 ((got l.2 w).1.2, (got l.2 w).2)
  rw [lowL, keeps_left, e]
  erw [e']
  simp only [PMF.map_comp]; rfl
end Plan

/-- One cell in two tables. -/
theorem coupled_cell {Z Z' : Type} {V : Z' → Type} (ν : (z : Z') → PMF (V z)) (e : Z → Z') (inj : Injective e) {T : Common.Tab fun z => V (e z)} {T'}
    (h : ∀ z, T z = T' (e z)) (z : Z) : Coupled (fun r r' => r.1 = r'.1 ∧ (∀ y, r.2 y = r'.2 (e y)) ∧ ∀ y, y ≠ e z → r'.2 y = T' y) 1 0
      (ro (fun z => ν (e z)) z T) (ro ν (e z) T') := by
  rcases c : T' (e z) with _ | v
  · rw [ro_none ν c, ro_none _ ((h z).trans c)]
    refine coupled_maps _ fun v _ => ⟨rfl, fun y => ?_, fun y d => update_of_ne d ..⟩
    by_cases d : y = z
    · subst d; simp
    · simp only [update_of_ne d, update_of_ne (inj.ne d), h]
  · rw [ro_some ν c, ro_some _ ((h z).trans c)]
    exact Coupled.pure ⟨rfl, h, fun _ _ => rfl⟩

end KeyMoves.OnEngine
