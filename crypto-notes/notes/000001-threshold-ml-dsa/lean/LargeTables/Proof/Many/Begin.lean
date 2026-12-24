import LargeTables.Proof.Many.Start

/-! # Forms of a start -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}

variable (M : Fin k → Mat) (key : KeyOnly.Key) (j : p.Party) (y : F.Order × (p.Party → F.Dg))
def Tests (f : F.setting.Func) (P : F.setting.Program) : Prop := f.salts.newest j = some (y.2 j) ∧ ∀ ρ x, (P.given j f.store (f.held j) ρ x).isSome
def recordAt (f : F.setting.Func) (P : F.setting.Program) (rid : F.Dg) : F.setting.Record := (f.records rid).getD { x := .inl y, prog := P }
def Takes (f : F.setting.Func) (P : F.setting.Program) (rid : F.Dg) : Prop := (recordAt y f P rid).x = .inl y ∧ (recordAt y f P rid).priv j = none
def named' (f : F.setting.Func) (P : F.setting.Program) (a : F.setting.Priv) (rid : F.Dg) : Option (F.Dg × ℕ) × F.setting.Func :=
  if Takes j y f P rid then (some (rid, f.salts.count j), join f j rid (recordAt y f P rid) a) else (none, spend f j)
def nameOf : PU F k F.Dg := primed (call (Hash.name (G := F.setting) (.inl y)))
/-- The start of an honest party, at the functionality. -/
def begun (f : F.setting.Func) (a : F.setting.Priv) : PU F k (Option (F.Dg × ℕ) × F.setting.Func) :=
  (X.program y.1).elim (pure (none, f)) fun P => if Tests j y f P then named' j y f P a <$> nameOf y else pure (none, f)
theorem user_start (f a) : primed (k := k) (user C X.profile (.start j (.inl y) a) f) = begun X j y f a := by
  simp only [user, Rules.profile, begun]
  cases X.program y.1 with
  | none => rfl
  | some P =>
    simp only [Option.map_some, Option.elim, primed_ite, primed_map]
    exact ite_congr rfl (fun _ => congrArg (· <$> nameOf y) (funext fun _ => ite_congr rfl (fun _ => rfl) fun _ => rfl)) fun _ => rfl
def privLaw : PMF F.setting.Priv := if y.1 = .first then masks else .pure 0
def drawn' {Q : Type} {R : Q → Type} : Prog Q R F.setting.Priv := if y.1 = .first then sample masks else pure 0
theorem val_drawn (K : F.setting.Priv → PU F k Prop) (T) : val (drawn' y >>= K) T = mean (privLaw y) fun a => val (K a) T := by
  unfold drawn' privLaw
  split
  exacts [val_sample .., (mean_pure 0 fun a => val (K a) T).symm]
theorem val_named {rid T} (h : T (.inl (.inl (.inl (.inl (.inl (.name (.inl y))))))) = some rid) (K : F.Dg → PU F k Prop) : val (nameOf y >>= K) T = val (K rid) T := by
  rw [val_seq]
  erw [lawWith_call, ro_some _ h, mean_pure]
/-- The start of a holder with memory h, on the functionality f. -/
def starts (h : F.Home) (f : F.setting.Func) : PU F k ((Option (F.Dg × ℕ) × F.Home) × F.setting.Func) :=
  ((h.stage j).next y.1).elim (pure ((none, h), f)) fun next =>
    drawn' y >>= fun a => (fun b => ((b.1, started h j y.1 next b.1.isSome), b.2)) <$> begun X j y f a
variable (l : F.Homes k × F.setting.Func) (u : Right F k)
theorem goL_start (r) : goL C C' N X ν i M key l r (.start j y) = starts X j y (homeL l r) l.2 := by
  rw [goL, within, start_eq, starts]
  cases ((homeL l r).stage j).next y.1 with
  | none => rfl
  | some next =>
    have one (a) : (tag r ((fun b => (b, started (homeL l r) j y.1 next b.isSome)) <$> port (F.runPorts.start j y a))).serve (codeL C C' X i) l.2 =
        (fun b => ((b.1, started (homeL l r) j y.1 next b.1.isSome), b.2)) <$> begun X j y l.2 a := by
      rw [tag_map, serve_map, ← user_start C]
      exact congrArg _ (left_port C C' r (.inl (.start j (.inl y) a)) _)
    simp only [Option.elim, drawn']
    split
    · rw [tag_bind, serve_seq]; exact congrArg _ (funext one)
    · exact one 0
theorem left_start (s : F.Home × F.setting.Func) : up (k := k) (Over.left C C' N X ν false key (.start j y) s) =
    (fun o => (o.1.1, o.1.2, o.2)) <$> starts X j y s.1 s.2 := by
  rw [left_eq, up, via_map, ← up, start_eq, starts]
  refine congrArg _ ?_
  cases (s.1.stage j).next y.1 with
  | none => rfl
  | some next =>
    have one (a) : up (k := k) (served ((fun b => (b, started s.1 j y.1 next b.isSome)) <$> port (F.runPorts.start j y a)) (engineL C C' X) onWire s.2) =
        (fun b => ((b.1, started s.1 j y.1 next b.1.isSome), b.2)) <$> begun X j y s.2 a := by
      rw [← user_start C]
      simp only [Normal.served_eq, serve_map, port, runPorts, via_call, serve_call, Normal.codeOf, engineL, up, via_map, primed]
    simp only [Option.elim, drawn']
    split
    · rw [Normal.served_eq, serve_seq, up, via_bind]; exact congrArg _ (funext one)
    · exact one 0
theorem goR_start_other {r} (hr : r ≠ i) : goR C C' N X ν i M key u r (.start j y) = (·, u.2) <$> starts X j y (homeR u r) u.1.2 := by
  rw [goR_other _ _ _ _ _ _ _ _ _ (.start j y) fun h => hr h.1, start_eq, starts]
  cases ((homeR u r).stage j).next y.1 with
  | none => rfl
  | some next =>
    have one (a) : ((tag r ((fun b => (b, started (homeR u r) j y.1 next b.isSome)) <$> port (F.innerPorts.start j y a))).serve
        (Frame.shadow C C' X (Ours i u.1.1)) u.1.2).serve (outer C C' N X ν key) u.2 =
        (·, u.2) <$> (fun b => ((b.1, started (homeR u r) j y.1 next b.1.isSome), b.2)) <$> begun X j y u.1.2 a := by
      rw [tag_map, serve_map, serve_map, ← user_start C]
      simp only [innerPorts, runPorts, via_call]
      rw [right_port]
      simp only [Frame.shadow]
      rw [own_eq, Functor.map_map, Functor.map_map]
    simp only [Option.elim, drawn']
    split
    · rw [tag_bind, serve_seq, serve_seq, _root_.map_bind]; exact congrArg _ (funext one)
    · exact one 0
theorem goR_start_own : goR C C' N X ν i M key u i (.start j y) = nameOf y >>= fun rid =>
    if ∃ R ∈ u.1.2.records rid, R.x ≠ .inl y then pure (((none, homeR u i), u.1.2), u.2) else starts X j y u.2.1 u.2.2 >>= fun b =>
      if b.1.1.isSome then (fun o => (((b.1.1, homeR u i), o.2), b.1.2, b.2)) <$> begun X j y u.1.2 0 else pure (((b.1.1, homeR u i), u.1.2), b.1.2, b.2) := by
  rw [goR, runR, if_pos ⟨rfl, trivial⟩, serve_map, serve_call, serve_map]
  simp only [Frame.shadow, serve_seq, _root_.map_bind]
  erw [handed_eq, left_engine]
  simp only [adversary, primed_map, Functor.map_map, bind_map_left]
  refine congrArg _ (funext fun rid => ?_)
  split
  · rfl
  · rw [serve_seq, _root_.map_bind]
    erw [handed_eq, left_start]
    rw [bind_map_left]
    refine congrArg _ (funext fun b => ?_)
    dsimp only
    split
    · rw [serve_map, own_eq, user_start, Functor.map_map, Functor.map_map]
    · rfl
/-- The homes after a start that was admitted. -/
def admitted (s : F.Homes k) (r : Fin k) (b : Option (F.Dg × ℕ)) (h : F.Home) : F.Homes k :=
  { setHome s r h with ready := s.ready \ {j}, owner := if b.isSome then update s.owner y (some r) else s.owner }
theorem hostL_start (r) : hostL C C' N X ν i (update M i key.1.2) (.inr (r, .start j y)) l = if j ∈ l.1.ready ∧ ∀ r' ∈ l.1.owner y, r' = r then
    (fun o => (o.1.1, admitted j y l.1 r o.1.1 o.1.2, o.2)) <$> goL C C' N X ν i M key l r (.start j y) else pure (none, l) := by
  simp only [hostL, Homes.move]
  split
  · simp only [serve_map, Functor.map_map]; rfl
  · rfl
theorem hostR_start (r) : hostR C C' N X ν i M key (.inr (r, .start j y)) u = if j ∈ u.1.1.ready ∧ ∀ r' ∈ u.1.1.owner y, r' = r then
    (fun o => (o.1.1.1, (admitted j y u.1.1 r o.1.1.1 o.1.1.2, o.1.2), o.2)) <$> goR C C' N X ν i M key u r (.start j y) else pure (none, u) := by
  simp only [hostR, relay, Homes.move]
  split
  · simp only [serve_map, Functor.map_map]; rfl
  · rfl

end LargeTables.Run.Many
