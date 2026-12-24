import LargeTables.Proof.Wire.Ends.Real.Same

/-! # Code of the game and of the board, on cells -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name)
variable {p : Profile} {R : Rings p} {α β : Type} (g : Bytes → Out) (C C' : Finset p.Party)

theorem toCells_pure (a : α) : toCells (R := R) g (pure a) = pure a := rfl
theorem toCells_bind (c : With R Bytes (fun _ => Out) α) (f : α → With R Bytes (fun _ => Out) β) :
    toCells g (c >>= f) = toCells g c >>= fun a => toCells g (f a) := via_bind ..
theorem toCells_map (f : α → β) (c : With R Bytes (fun _ => Out) α) : toCells g (f <$> c) = f <$> toCells g c := via_map ..
theorem toCells_look (z : Table R) : toCells g (look z) = cell (.table z) := via_call ..
theorem toCells_sample (l : PMF α) : toCells (R := R) g (sample l) = sample l := via_sample ..
theorem toCells_each {n : ℕ} (f : Fin n → With R Bytes (fun _ => Out) α) : toCells g (each n f) = each n fun i => toCells g (f i) := via_each ..
theorem toCells_ite (P : Prop) {_ : Decidable P} (c d : With R Bytes (fun _ => Out) α) :
    toCells g (if P then c else d) = if P then toCells g c else toCells g d := by split_ifs <;> rfl
theorem toCells_mapM (f : β → With R Bytes (fun _ => Out) α) (l : List β) : toCells g (l.mapM f) = l.mapM fun b => toCells g (f b) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.mapM_cons, toCells_bind, ih, toCells_pure]

theorem onTables_pure (a : α) : onTables (R := R) (pure a) = pure a := rfl
theorem onTables_bind (c : Plain R α) (f : α → Plain R β) : onTables (c >>= f) = onTables c >>= fun a => onTables (f a) := via_bind ..
theorem onTables_map (f : α → β) (c : Plain R α) : onTables (f <$> c) = f <$> onTables c := via_map ..
theorem onTables_look (z : Table R) : onTables (look z) = cell (.table z) := via_call ..
theorem onTables_each {n : ℕ} (f : Fin n → Plain R α) : onTables (each n f) = each n fun i => onTables (f i) := via_each ..
theorem onTables_ite (P : Prop) {_ : Decidable P} (c d : Plain R α) : onTables (if P then c else d) = if P then onTables c else onTables d := by
  split_ifs <;> rfl
theorem onTables_mapM (f : β → Plain R α) (l : List β) : onTables (l.mapM f) = l.mapM fun b => onTables (f b) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.mapM_cons, onTables_bind, ih, onTables_pure]

theorem runOps_pure (a : α) : runOps (R := R) C C' (pure a) = pure a := rfl
theorem runOps_bind (c : Ops R α) (f : α → Ops R β) : runOps C C' (c >>= f) = runOps C C' c >>= fun a => runOps C C' (f a) := via_bind ..
theorem runOps_map (f : α → β) (c : Ops R α) : runOps C C' (f <$> c) = f <$> runOps C C' c := via_map ..
theorem runOps_sample (l : PMF α) : runOps (R := R) C C' (sample l) = sample l := via_sample ..
theorem runOps_each {n : ℕ} (f : Fin n → Ops R α) : runOps C C' (each n f) = each n fun i => runOps C C' (f i) := via_each ..
theorem runOps_ite (P : Prop) {_ : Decidable P} (c d : Ops R α) : runOps C C' (if P then c else d) = if P then runOps C C' c else runOps C C' d := by
  split_ifs <;> rfl
theorem runOps_op (x : Op R) : runOps C C' (op x) = Prod.fst <$> first C C' x {} := via_call ..
theorem runOps_cell (c : Cell R) : runOps C C' (op (.cell c)) = cell c := by
  rw [runOps_op]; simp only [first, Functor.map_map]; exact id_map _
theorem runOps_own (y : Spot p) : runOps (R := R) C C' (op (.own y)) = onTables y.read := by
  rw [runOps_op]; simp only [first, Functor.map_map]; exact id_map _
theorem runOps_hash (z : Hash R) : runOps C C' (op (.hash z)) = cell (.table (.hash z)) := by
  rw [runOps_op]; simp only [first, Functor.map_map]; exact id_map _
theorem runOps_opens (U : Set (KeyAt p)) : runOps (R := R) C C' (op (.opens U)) = pure () := by rw [runOps_op]; rfl
theorem runOps_probe (ok : Prop) (q : Probe R) : runOps C C' (op (.probe ok q)) = q.check C C' := by
  rw [runOps_op]; simp only [first, Functor.map_map]; exact id_map _
theorem runOps_ops (q : Plain R α) : runOps C C' (ops q) = onTables q := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih =>
    rcases x with x | z
    · exact x.elim
    · have e : ∀ z : Table R, runOps C C' (ops (look z)) = cell (.table z) := fun z => by
        cases z <;> simp only [ops, look, via_call] <;> first | exact runOps_hash .. | exact runOps_cell ..
      have a : (Prog.ask (.inr z) k : Plain R α) = look z >>= k := rfl
      have b : ops (look z >>= k) = ops (look z) >>= fun r => ops (k r) := via_bind ..
      rw [a, b, runOps_bind, onTables_bind, e, onTables_look]
      exact congrArg _ (funext ih)

theorem keyed_eq (j : p.Party) (l : Label p) : toCells (R := R) g (keyed j l) = onTables (keyed j l) := by
  cases l <;> simp only [keyed, toCells_pure, onTables_pure, toCells_map, onTables_map, toCells_each, onTables_each, toCells_bind, onTables_bind] <;>
    rfl
theorem macs_eq (v : View p) (j : p.Party) (y : Numbers R) : toCells g (macs C v j y) = onTables (macs C v j y) := by
  simp only [macs, toCells_each, onTables_each, toCells_ite, onTables_ite, toCells_pure, onTables_pure]
  exact congrArg _ (funext fun _ => if_congr Iff.rfl ((toCells_look g (.mac ..)).trans (onTables_look (.mac ..)).symm) rfl)
theorem holds_eq (π : Proof R) (v : View p) (j : p.Party) (y : Numbers R) : toCells g (π.holds C v j y) = onTables (π.holds C v j y) := by
  simp only [Proof.holds, toCells_bind, onTables_bind, toCells_each, onTables_each, toCells_ite, onTables_ite, toCells_pure, onTables_pure]
  exact congrArg (· >>= _) (congrArg _ (funext fun _ => if_congr Iff.rfl ((toCells_look g (.mac ..)).trans (onTables_look (.mac ..)).symm) rfl))
theorem key_eq (u v i j) : toCells (R := R) g (look (.key u v i j)) = onTables (look (.key u v i j)) := (toCells_look ..).trans (onTables_look _).symm
theorem chain_eq (v : View p) (i : ℕ) (j : p.Party) : toCells (R := R) g (chain v i j) = onTables (chain v i j) := by
  simp only [chain, toCells_bind, onTables_bind, toCells_mapM, onTables_mapM, toCells_pure, onTables_pure]
  erw [key_eq]
  exact congrArg _ (funext fun _ => congrArg (· >>= _) (congrArg (List.mapM · _) (funext fun n => key_eq g ..)))
theorem bodies_eq (j : p.Party) (l : Label p) : toCells (R := R) g (bodies j l) = runOps C C' (bodiesO j l) := by
  cases l with
  | release v =>
    simp only [bodies, bodiesO, toCells_map, runOps_map, toCells_each, runOps_each, toCells_ite, runOps_ite, toCells_pure, runOps_pure]
    refine congrArg _ (congrArg _ (funext fun i => if_congr Iff.rfl ?_ rfl))
    erw [runOps_own]
    simp only [Spot.read, toCells_bind, onTables_bind, chain_eq]
    exact congrArg _ (funext fun k => (toCells_look g (.hash (.body ..))).trans (onTables_look (.hash (.body ..))).symm)
  | _ => rfl

end LargeTables.Wire.Ends.Real
