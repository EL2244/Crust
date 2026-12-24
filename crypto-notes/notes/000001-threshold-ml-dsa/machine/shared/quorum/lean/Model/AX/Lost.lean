import Model.AX.Game
import Model.SK.Cuts
import Model.PA.Open2
import Model.PA.Open1
/-! What persists under adaptive corruption. -/
namespace E2E.AX
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.AK E2E.SK
variable {K : Kem1} {α : Type} {U U' U'' : Setup}

/-- U' is U with more corrupt parties. -/
def More (U U' : Setup) : Prop := ∃ g h, U' = U.recor g h ∧ ∀ d i, (U.com d).cor i = true → g d i = true
theorem More.refl (U : Setup) : More U U := ⟨fun d => (U.com d).cor, fun d => (U.fit d).2.2.2, rfl, fun _ _ h => h⟩
theorem More.trans (a : More U U') (b : More U' U'') : More U U'' := by
  obtain ⟨g, h, rfl, m⟩ := a
  obtain ⟨g', h', rfl, m'⟩ := b
  exact ⟨g', h', rfl, fun d i x => m' d i (m d i x)⟩
theorem more_addOn (U : Setup) (D : Nat → Prop) (i : Fin 128) : More U (U.addOn D i) :=
  ⟨_, _, rfl, fun _ _ x => by rw [x]; rfl⟩
theorem more_add (U : Setup) (p : Party) : More U (U.add p) := more_addOn ..
theorem ok_recor {g h hd} (a : (U.par hd).Ok) : ((U.recor g h).par hd).Ok :=
  ⟨a.1, a.2, a.3, a.4, a.5, Nat.le_trans (PA.cor_len oldId (fun j hj => PA.exists_old (by simpa using hj)) (PA.par_C_old _ hd))
    ((U.recor g h).fit _).2.2.2, a.7, a.8, a.9, fun k => let x := a.10 k; ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1,
      Nat.le_trans (PA.cor_len newId (fun j hj => PA.exists_new (by simpa using hj)) (PA.par_C_new _ hd)) ((U.recor g h).fit _).2.2.2⟩⟩
theorem More.ok (m : More U U') {hd} (a : (U.par hd).Ok) : (U'.par hd).Ok := by
  obtain ⟨g, h, rfl, _⟩ := m; exact ok_recor a
theorem More.C (m : More U U') {hd j} (c : (U.par hd).C j = true) : (U'.par hd).C j = true := by
  obtain ⟨g, h, rfl, m⟩ := m
  revert c; simp only [Setup.par, Cmt.bad, Setup.recor]
  split <;> simp only [Bool.and_eq_true] <;> exact fun w => ⟨w.1, m _ _ w.2⟩
theorem More.hon (m : More U U') {hd l i} (q : i ∈ (U'.par hd).hon l) : i ∈ (U.par hd).hon l :=
  PA.mem_hon.2 ⟨(PA.mem_hon.1 q).1, Bool.eq_false_iff.2 fun w => Bool.eq_false_iff.1 (PA.mem_hon.1 q).2 (m.C w)⟩
theorem hon_places {R : Par} (ok : R.Ok) : R.hon R.places ≠ [] := fun e => by
  have a := PA.hon_len ok
  rw [Par.places, Par.hon, List.filter_append, List.append_eq_nil_iff] at e
  rw [Par.hon, e.1] at a; exact Nat.not_succ_le_zero _ a
theorem borneA_back {s t : RWorld K} (m : More U U') (h : s.log ⊆ t.log) (b : BorneA U' t) : BorneA U s := fun hd rid L ok o e => by
  have sub := fun l i => m.hon (hd := hd) (l := l) (i := i)
  have ok' := m.ok ok
  obtain ⟨g, hg, rfl, -⟩ := m
  obtain ⟨i, q, a1, a2, a3⟩ := b hd rid L ok' ⟨hon_places ok', o.2.imp (fun ⟨r, th, x⟩ => ⟨r, th, fun i q => h (x i (sub _ i q))⟩)
    fun x i q => h (x i (sub _ i q))⟩ e
  exact ⟨i, sub _ i q, fun _ _ _ _ _ x y => a1 _ _ _ _ _ (h x) (h y), fun _ _ _ x y => a2 _ _ _ (h x) (h y),
    fun _ _ _ x y => a3 _ _ _ (h x) (h y)⟩

def Later (z z' : ZA K) : Prop := More z.U z'.U ∧ z.s.log ⊆ z'.s.log
theorem Later.refl (z : ZA K) : Later z z := ⟨.refl _, List.Subset.refl _⟩
theorem Later.trans {a b c : ZA K} (x : Later a b) (y : Later b c) : Later a c := ⟨x.1.trans y.1, List.Subset.trans x.2 y.2⟩
theorem Later.borne {z z' : ZA K} (l : Later z z') (b : BorneA z'.U z'.s) : BorneA z.U z.s := borneA_back l.1 l.2 b
theorem free_cases (z : ZA K) (p : Party) : z.free p = z ∨ (p ∈ z.gone ∧ Unread z.s p.1) ∧
    z.free p = { z with gone := z.gone.filter (· ≠ p), s := { z.s with eks := upd z.s.eks p none } } := by
  unfold ZA.free; split
  · next c => exact .inr ⟨c, rfl⟩
  · exact .inl rfl
theorem later_free (z : ZA K) (p : Party) : Later z (z.free p) := by
  rcases free_cases z p with e | ⟨-, e⟩ <;> rw [e] <;> exact ⟨.refl _, List.Subset.refl _⟩
theorem all_up {p : α → Prop} {T : BP K α} (h : All p T) : All p (up T) := by
  induction T with
  | ret x => exact h
  | ask q k ih => rw [up]; intro a; cases a <;> first | exact ih _ (h _) | exact All.fail _
  | coin d k ih => exact fun b => ih b (h b)

variable (cap : Caps) (E : Env) (np : Nat) (named : Bool) (z : ZA K)
noncomputable def goA (U : Setup) (x : RCmd K) (l : List Party) : AP K (RAnsA K × ZA K) :=
  (up (rctrl U cap E np named z.s x)).map fun r => (RAnsA.a r.1, { z with s := r.2, met := l ++ z.met })
def advA (c : Call K) : AP K (RAnsA K × ZA K) := .ask (.adv c) fun a => match a with | .adv b _ => .ret (.a (.big b), z) | _ => Prog.fail
attribute [local irreducible] rctrl in
theorem ctrl_cases (x : RCmd K) : rctrlA cap E np named z (.c x) = .ret (.a .quiet, z) ∨
    (∃ c, x = .ro c ∧ rctrlA cap E np named z (.c x) = advA z c) ∨ ∃ U l, rctrlA cap E np named z (.c x) = goA cap E np named z U x l := by
  unfold rctrlA; dsimp only
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl ⟨_, rfl, rfl⟩)
    · exact .inr (.inr ⟨_, _, rfl⟩)
    · split
      · exact .inr (.inr ⟨_, _, rfl⟩)
      · exact .inl rfl
    · split
      · exact .inr (.inr ⟨_, _, rfl⟩)
      · exact .inl rfl
    · exact .inr (.inr ⟨_, _, rfl⟩)
attribute [local irreducible] rctrl in
theorem rctrlA_later (q : RCmdA K) : All (fun r => Later z r.2) (rctrlA cap E np named z q) := by
  cases q with
  | c x =>
    rcases ctrl_cases cap E np named z x with e | ⟨c, -, e⟩ | ⟨U, l, e⟩ <;> rw [e]
    · exact .refl z
    · intro a; cases a <;> first | exact All.fail _ | exact Later.refl z
    · exact (all_up (T.log_sub U cap E np named z.s x)).bind fun r h => ⟨.refl _, h⟩
  | corrupt p =>
    unfold rctrlA; dsimp only
    split
    · exact later_free z p
    · split
      · intro a; cases a <;> first | exact All.fail _ | exact ⟨more_add _ p, List.Subset.refl _⟩
      · exact ⟨more_add _ p, List.Subset.refl _⟩
theorem via_later (T : Prog (RCmdA K) (RAnsA K) α) : All (fun r => Later z r.2) (T.via (rctrlA cap E np named) z) :=
  All.via (I := Later z) (fun t q l => (rctrlA_later cap E np named t q).mono fun _ h => l.trans h) T z (.refl z)

end E2E.AX
