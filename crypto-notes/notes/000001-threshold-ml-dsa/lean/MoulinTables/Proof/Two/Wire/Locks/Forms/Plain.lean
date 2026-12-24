import MoulinTables.Proof.Two.Wire.Locks.Defs
import MoulinTables.Proof.Two.Wire.Sums
import MoulinTables.Proof.Wire.Locks.Forms

/-! # The first host under a fixed function, as plain code on cells -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Form
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables.Wire.Locks (all_bind all_pure all_map all_sample all_call all_each all_foldlM all_serve all_ite via_foldlM)
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (ω : Kept R) {α β : Type}
attribute [local irreducible] each List.finRange

abbrev Names (R : Rings p) := Name → Option (Named R)
def cellAt' (c : Slot R) : Code R c.Val := call c
/-- A call of a table as code on cells and kept tables. -/
def toWide : (z : Table R) → Wide R z.Val
  | .hash z => slot (.plain z)
  | .rows a g => if Apart C' (R.garblers a) g then slot (.rows a g) else look (.rows a g)
  | .tables a g => slot (.tables a g)
  | z => look z
/-- The same under `ω`. -/
def tb (z : Table R) : Code R z.Val := fix ω (toWide C' z)
/-- Code on tables under `ω`, where `e` answers the other calls. -/
def onCells {Q : Type} {A : Q → Type} (e : (x : Q) → Code R (A x)) (c : With R Q A α) : Code R α := c.via fun | .inl x => e x | .inr z => tb C' ω z
/-- The operations that keep the names. -/
def still (N : Names R) : (x : Op R) → Code R x.Val
  | .kept z => pure (ω z) | .rows a g => cellAt' (.rows a g) | .tables a g => cellAt' (.tables a g) | .name .. | .open _ => pure ()
  | .own y => let S : Side R := { named := N }
    if S.Ready y then fix ω (do let z ← S.point C C' y; z.2 <$> slot (.plain z.1)) else pure y.zero
  | .hash z => cellAt' (.plain z)
  | .test a j k => pure (N a ≠ none ∧ k = ((N a).getD {}).bunch C C' (ω (.keys a), ω (.deltas (R.batch a))) a j true)
def named : (x : Op R) → Names R → Code R (x.Val × Names R)
  | .name a m, N => pure ((), update N a (some ((N a).getD m)))
  | x, N => (·, N) <$> still C C' ω N x

variable {C C' ω}
theorem fix_pure (a : α) : fix ω (pure a : Wide R α) = pure a := rfl
theorem fix_bind (c : Wide R α) (f : α → Wide R β) : fix ω (c >>= f) = fix ω c >>= fun a => fix ω (f a) := via_bind _ _ _
theorem fix_map (f : α → β) (c : Wide R α) : fix ω (f <$> c) = f <$> fix ω c := via_map _ _ _
theorem fix_look (z : Table R) : fix (α := no_index z.Val) ω (look z) = pure (ω z) := via_call _ _
theorem fix_slot (c : Slot R) : fix (α := no_index c.Val) ω (slot c) = cellAt' c := via_call _ _
theorem fix_hidden (a : Name) : fix ω (hidden a : Wide R _) = pure (ω (.keys a), ω (.deltas (R.batch a))) := by
  simp only [hidden, fix_bind, fix_look, pure_bind, fix_pure]
theorem host_named (x : Op R) (S : Side R) :
    (fun r => (r.1, r.2.named)) <$> fix ω (host C C' false x S) = named C C' ω x S.named := by
  cases x with
  | kept z => simp only [host, fix_map, fix_look, named, still, map_pure]
  | rows a g | tables a g => simp only [host, fix_map, fix_slot, named, still, Functor.map_map]
  | name a m | «open» U => rfl
  | own y =>
    have e : S.point C C' y = ({ named := S.named } : Side R).point C C' y := by cases y <;> rfl
    have r : S.Ready y = ({ named := S.named } : Side R).Ready y := by cases y <;> rfl
    simp only [host, fix_map, named, still, Functor.map_map, Bool.false_eq_true, if_false, e, r]
    split_ifs <;> rfl
  | hash z => simp only [host, Bool.false_eq_true, false_and, if_false, fix_map, fix_slot, named, still, Functor.map_map]
  | test a j k =>
    simp only [host, Bool.false_eq_true, false_and, if_false, fix_map, Side.bunch, fix_hidden, named, still, map_pure]
/-- The operation names nothing. -/
def Calm : Op R → Prop | .name .. => False | _ => True
theorem serve_calm {c : Ops R α} (h : Reads Calm c) (N : Names R) : c.serve (named C C' ω) N = (·, N) <$> c.via (still C C' ω N) := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih =>
    have : named C C' ω x N = (·, N) <$> still C C' ω N x := by cases x <;> first | rfl | exact h.1.elim
    show named C C' ω x N >>= (fun r => (k r.1).serve _ r.2) = _ <$> (still C C' ω N x >>= fun r => (k r).via _)
    rw [this, bind_map_left, map_bind]
    exact congrArg _ (funext fun r => ih r (h.2 r))

/-! ## Code on tables -/
section
variable {Q : Type} {A : Q → Type} {e : (x : Q) → Code R (A x)}
theorem on_pure (a : α) : onCells C' ω e (pure a : With R Q A α) = pure a := rfl
theorem on_bind (c : With R Q A α) (f : α → With R Q A β) : onCells C' ω e (c >>= f) = onCells C' ω e c >>= fun a => onCells C' ω e (f a) :=
  via_bind _ _ _
theorem on_map (f : α → β) (c : With R Q A α) : onCells C' ω e (f <$> c) = f <$> onCells C' ω e c := via_map _ _ _
theorem on_look (z : Table R) : onCells (α := no_index z.Val) C' ω e (look z : With R Q A _) = tb C' ω z := via_call _ _
theorem on_sample (μ : PMF α) : onCells C' ω e (sample μ : With R Q A α) = sample μ := via_sample _ _
theorem on_each {n : ℕ} (f : Fin n → With R Q A α) : onCells C' ω e (each n f) = each n fun i => onCells C' ω e (f i) := via_each _ _
theorem on_ite (c : Prop) [Decidable c] (a b : With R Q A α) : onCells C' ω e (if c then a else b) = if c then onCells C' ω e a else onCells C' ω e b :=
  via_ite _ _ _ _
theorem on_foldlM (f : α → β → With R Q A α) (l : List β) (a : α) :
    onCells C' ω e (l.foldlM f a) = l.foldlM (fun a b => onCells C' ω e (f a b)) a := via_foldlM _ _ _ _
/-- One step for each element of a finite type. -/
def allCode {ι : Type} [Fintype ι] (f : ι → Code R β) : Code R (ι → β) :=
  (fun y x => y (Fintype.equivFin ι x)) <$> each _ fun n => f ((Fintype.equivFin ι).symm n)
theorem on_all {ι : Type} [Fintype ι] (f : ι → With R Q A β) : onCells C' ω e (all f) = allCode fun i => onCells C' ω e (f i) := by
  simp only [all, on_map, on_each, allCode]
theorem tb_hash (z : Hash R) : tb C' ω (.hash z) = cellAt' (.plain z) := fix_slot _
/-- Reads of points, with types that do not read the key. -/
def atBody (v : View p) (i : Fin 16) (j : p.Party) (k : Chain R) : Code R (Body R × Vec 5 Fq) := cellAt' (.plain (.body v i j k))
def atLock (v : View p) (i : Fin 16) (j : p.Party) (k : Bunch R) : Code R (Vec 5 Fq) := cellAt' (.plain (.lock v i j k))
def atFirst (a : Name) (g : p.Party) (i : Fin 5) (x : Res p i) (k : Fin (R.len i) → Res p i) : Code R (Exit R) := cellAt' (.plain (.first a g i x k))
def atLast (a : Name) (g : p.Party) (d : R.Digit) (k : Exit R) : Code R R.K := cellAt' (.plain (.last a g d k))
def atRow (a : Name) (g : p.Party) (t : Cell p) (o : p.Party) (k : R.K) : Code R R.K := cellAt' (.plain (.row a g t o k))
def atBundle (a : Name) (g : p.Party) (b : Bool) (k : R.K) : Code R (Bunch R) := cellAt' (.plain (.bundle a g b k))
theorem tb_body (v i j k) : tb C' ω (.hash (.body v i j k)) = atBody v i j k := tb_hash _
theorem tb_lock (v i j k) : tb C' ω (.hash (.lock v i j k)) = atLock v i j k := tb_hash _
theorem tb_first (a g i x k) : tb C' ω (.hash (.first a g i x k)) = atFirst a g i x k := tb_hash _
theorem tb_last (a g d k) : tb C' ω (.hash (.last a g d k)) = atLast a g d k := tb_hash _
theorem tb_row (a g t o k) : tb C' ω (.hash (.row a g t o k)) = atRow a g t o k := tb_hash _
theorem tb_bundle (a g b k) : tb C' ω (.hash (.bundle a g b k)) = atBundle a g b k := tb_hash _
theorem tb_keys (a : Name) : tb C' ω (.keys a) = pure (ω (.keys a)) := fix_look _
theorem tb_deltas (a : ℕ) : tb C' ω (.deltas a) = pure (ω (.deltas a)) := fix_look _
theorem tb_coin (a : Name) : tb C' ω (.coinKeys a) = pure (ω (.coinKeys a)) := fix_look _
theorem tb_tables (a g) : tb C' ω (.tables a g) = cellAt' (.tables a g) := fix_slot _
variable (ω) in
def hid (a : Name) : Hidden R := (ω (.keys a), ω (.deltas (R.batch a)))
variable (ω) in
def sec : Label p → Secrets R
  | .commit a => (0, fun _ => hid ω a) | .list _ => 0 | .step v => (ω (.coinKeys v.list.coin), fun i => hid ω (attemptAt v i))
theorem on_hidden (a : Name) : onCells C' ω e (hidden a : With R Q A _) = pure (hid ω a) := by
  simp only [hidden, on_bind, on_look, tb_keys, tb_deltas, pure_bind, on_pure, hid]
theorem on_secrets (l : Label p) : onCells C' ω e (secretsOf l : With R Q A _) = pure (sec ω l) := by
  cases l with
  | commit a => simp only [secretsOf, on_map, on_hidden, map_pure, sec]
  | list l => rfl
  | step v => simp only [secretsOf, on_bind, on_look, tb_coin, on_each, on_hidden, each_pure, pure_bind, on_pure, sec]
variable {Q' : Type} {A' : Q' → Type} {e' : (x : Q') → Code R (A' x)}
theorem on_garble (m : Named R) (s a g) : onCells C' ω e (garble C C' m s a g : With R Q A _) = onCells C' ω e' (garble C C' m s a g) := by
  simp only [garble, on_bind, on_all, on_map, on_look, on_pure]
theorem on_bare (σ : Setting R) (o s j l) : onCells C' ω e (bare C C' σ o s j l : With R Q A _) = onCells C' ω e' (bare C C' σ o s j l) := by
  cases l with
  | commit a => simp only [bare, on_ite, on_map, on_pure, on_garble (e := e) (e' := e')]
  | list l => rfl
  | step v => simp only [bare, on_map, on_each, on_ite, on_look, on_pure]
theorem on_streams (σ : Setting R) (s j l) : onCells C' ω e (streams C C' σ s j l : With R Q A _) = onCells C' ω e' (streams C C' σ s j l) := by
  cases l with
  | commit a => simp only [streams, on_ite, on_map, on_all, on_look, on_pure]
  | list l => rfl
  | step v => simp only [streams, on_map, on_each, on_ite, on_look, on_pure]
end

/-! ## Operations -/
variable {N : Names R}
theorem via_op (x : Op R) : Prog.via (α := no_index x.Val) (still C C' ω N) (op x) = still C C' ω N x := via_call _ _
theorem via_toOp (z : Table R) : Prog.via (α := no_index z.Val) (still C C' ω N) (toOp C' z) = tb C' ω z := by
  cases z with
  | rows a g => simp only [toOp, tb, toWide]; split_ifs <;> simp only [via_op, still, fix_slot, fix_look]
  | hash z | tables a g => exact (via_op _).trans (fix_slot _).symm
  | _ => exact (via_op _).trans (fix_look _).symm
theorem via_lift (c : With R Empty Nothing α) : (lift C' c).via (still C C' ω N) = onCells C' ω (fun x => x.elim) c := by
  rw [lift, via_via]
  exact congrArg c.via (funext fun x => match x with | .inl x => x.elim | .inr z => via_toOp z)
theorem via_every {ι : Type} [Fintype ι] (f : ι → Ops R β) : (every f).via (still C C' ω N) = allCode fun i => (f i).via (still C C' ω N) := by
  simp only [every, via_map, via_each, allCode]

/-! ## Own points -/
theorem own_first (a g i x) : still C C' ω N (.own (.first a g i x)) =
    atFirst a g i x fun e => ((hid ω a).1 g).2.1 i e + x * (hid ω a).2 g i e := by
  simp only [still, Side.Ready, if_true, Side.point, Key.read, fix_bind, fix_map, fix_hidden, map_pure, pure_bind, fix_slot, id_map, hid]
  rfl
theorem own_last (a g d) : still C C' ω N (.own (.last a g d)) = atLast a g d (((hid ω a).1 g).2.2.2.exit d) := by
  simp only [still, Side.Ready, if_true, Side.point, Key.read, fix_bind, fix_map, fix_look, map_pure, pure_bind, fix_slot, id_map, hid]
  rfl
theorem own_row (a g t k) : still C C' ω N (.own (.row a g t k)) = atRow a g t k (((hid ω a).1 g).2.2.2.2.2 t) := by
  simp only [still, Side.Ready, if_true, Side.point, Key.read, fix_bind, fix_map, fix_look, map_pure, pure_bind, fix_slot, id_map, hid]
  rfl
theorem own_bundle (a g b) : still C C' ω N (.own (.bundle a g b)) =
    atBundle a g b (((hid ω a).1 g).1.1 + if b then ((hid ω a).1 g).1.2 else 0) := by
  simp only [still, Side.Ready, if_true, Side.point, Key.read, fix_bind, fix_map, fix_look, map_pure, pure_bind, fix_slot, id_map, hid]
  rfl
/-- The names agree with the setting at the positions up to `n`. -/
def Agree (N : Names R) (σ : Setting R) (v : View p) (n : ℕ) : Prop := ∀ i < n, N (attemptAt v i) = some (σ.attempt v i)
theorem own_lock {σ : Setting R} {v : View p} {n} (h : Agree N σ v n) {i : Fin 16} (hi : i.val < n) (j) :
    still C C' ω N (.own (.lock v i j)) = atLock v i j (σ.bunch C C' v (sec ω (.step v)) i j true) := by
  have e : (Fin.ofNat 16 i.val) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  simp only [still, Side.Ready, h i hi, ne_eq, reduceCtorEq, not_false_eq_true, if_true, Side.point, Side.bunch, fix_bind, fix_map, fix_hidden,
    map_pure, pure_bind, fix_slot, id_map, Option.getD_some, Setting.bunch, sec, hid]
  erw [e]; rfl
theorem fix_mapM (l : List β) {f : β → Wide R α} {g : β → α} (h : ∀ b ∈ l, fix ω (f b) = pure (g b)) : fix ω (l.mapM f) = pure (l.map g) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.mapM_cons, fix_bind, h b (by simp), pure_bind, fix_bind, ih fun b hb => h b (by simp [hb]), pure_bind]; rfl
theorem own_body {σ : Setting R} {v : View p} {n} (h : Agree N σ v n) {i : Fin 16} (hi : i.val < n) {j} (hj : j ∉ C') :
    still C C' ω N (.own (.body v i j)) = atBody v i j (σ.chain C C' v (sec ω (.step v)) i j) := by
  have r : ({ named := N } : Side R).Ready (.body v i j) := fun k hk => by simp [h k (hk.trans hi)]
  have m : fix ω ((List.range i).mapM fun k => ({ named := N } : Side R).bunch C C' (attemptAt v k) j false) =
      pure ((List.range i).map fun k => σ.bunch C C' v (sec ω (.step v)) k j false) := fix_mapM _ fun k hk => by
    have lt := List.mem_range.1 hk
    have e : (Fin.ofNat 16 k).val = k := Nat.mod_eq_of_lt (lt.trans i.2)
    simp only [Side.bunch, fix_map, fix_hidden, map_pure, h k (lt.trans hi), Option.getD_some, Setting.bunch, sec, hid]
    erw [e]
  simp only [still, r, if_true, Side.point, Key.read, fix_bind, fix_map, fix_look, map_pure, pure_bind, m, fix_pure, fix_slot, id_map,
    Setting.chain, Named.gateKey, hj, if_false]
  rfl

end MoulinTables.Two.Wire.Locks.Form
