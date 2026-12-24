import MoulinTables.Proof.Two.Wire.Locks.Rare.BlindValues
import MoulinTables.Proof.Two.Wire.Locks.Steps

/-! # Messages under the mask: bare parts, streams and late values -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Rare
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {O : Offs R} {ω : Kept R} {j : p.Party} {ε : ℝ} {α : Type} {S : Side R}

/-- The calls that read no key. -/
def Keyless : Empty ⊕ Table R → Prop | .inr (.coinKeys _) | .inr (.keys _) | .inr (.deltas _) => False | _ => True
def Plain : Op R → Prop | .kept z => Keyless (.inr z) | _ => True
theorem via_mask {x : Ops R α} (h : Reads Plain x) : x.via (still ω S) = x.via (still (mask C' O ω) S) := by
  induction x with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask z k ih =>
    have : still ω S z = still (mask C' O ω) S z := by
      cases z with
      | kept z => cases z <;> first | exact h.1.elim | rfl
      | _ => rfl
    show still ω S z >>= _ = still (mask C' O ω) S z >>= _
    rw [this]; exact congrArg _ (funext fun r => ih r (h.2 r))
theorem plain_toOp {z : Table R} (h : Keyless (.inr z)) : Reads Plain (toOp C' z) := by
  cases z with
  | rows a g => exact reads_ite (fun _ => reads_op trivial) fun _ => reads_op trivial
  | coinKeys | keys | deltas => exact h.elim
  | _ => exact reads_op trivial
theorem plain_rows (a g) : Reads Plain (toOp (R := R) C' (.rows a g)) := plain_toOp trivial
theorem plain_lift {x : With R Empty Nothing α} (h : Reads Keyless x) : Reads Plain (lift C' x) :=
  reads_via (fun | .inl e, _ => e.elim | .inr _, h => plain_toOp h) h
theorem keyless_hash (z : Hash R) : Reads Keyless (look (.hash z) : With R Empty Nothing _) := reads_look trivial
theorem reads_pure {Q : Type} {A : Q → Type} {o : Q → Prop} (a : α) : Reads o (pure a : Prog Q A α) := trivial
theorem keyless_bare (σ : Setting R) (o s) (l : Label p) : Reads Keyless (bare (A := Nothing) C C' σ o s j l) := by
  cases l with
  | commit a =>
    exact reads_ite (fun _ => Reads.map _ ((reads_all fun _ => Reads.map _ (keyless_hash _)).bind fun _ =>
      (reads_all fun _ => Reads.map _ (keyless_hash _)).bind fun _ => (reads_all fun _ => Reads.map _ (keyless_hash _)).bind fun _ => reads_pure _))
      fun _ => reads_pure _
  | list l => trivial
  | step v => exact Reads.map _ (reads_each fun _ => reads_ite (fun _ => Reads.map _ (keyless_hash _)) fun _ => reads_pure _)
theorem plain_streams (σ : Setting R) (s) (l : Label p) : Reads Plain (streamsO C C' σ s j l) := by
  cases l with
  | commit a =>
    exact reads_ite (fun _ => Reads.map _ (reads_every fun _ => reads_op trivial)) fun _ =>
      plain_lift (reads_ite (fun _ => Reads.map _ (reads_all fun _ => keyless_hash _)) fun _ => reads_pure _)
  | list l => trivial
  | step v =>
    exact reads_ite (fun _ => plain_lift (Reads.map _ (reads_each fun _ => reads_ite (fun _ => keyless_hash _) fun _ => reads_pure _)))
      fun _ => Reads.map _ (reads_each fun _ => reads_ite (fun _ => reads_op trivial) fun _ => reads_pure _)
theorem plain_dress (J : Job R) (s w l m) : Reads Plain (dress C C' ⟨true, true, true⟩ J s w j l m) := by
  cases l with
  | commit a =>
    simp only [dress, if_true]
    refine Reads.bind (reads_ite (fun _ => plain_lift (keyless_bare ..)) fun _ => reads_pure _) fun _ => Reads.bind (plain_rows ..) fun _ => ?_
    refine Reads.bind (reads_ite (fun _ => reads_pure _) fun _ => plain_streams ..) fun _ => ?_
    exact Reads.bind (reads_ite (fun _ => Reads.map _ (reads_op trivial)) fun _ => reads_pure _) fun _ => reads_pure _
  | list l => trivial
  | step v =>
    simp only [dress, if_true]
    exact Reads.bind (reads_ite (fun _ => plain_lift (keyless_bare ..)) fun _ => reads_pure _) fun _ => Reads.bind (plain_streams ..) fun _ => reads_pure _

theorem garble_mask (h : j ∈ C') (m : Named R) (a : Name) :
    (garble C C' m (hid (mask C' O ω) a) a j : With R Empty Nothing _) = garble C C' m (hid ω a) a j := by
  have e : ((hid (mask C' O ω) a).1 j).2.2.2 = ((hid ω a).1 j).2.2.2 := own_mask h
  have e' : m.seedAt C' (hid (mask C' O ω) a) j = m.seedAt C' (hid ω a) j := funext fun _ => seedAt_mask (.inl h)
  have e'' : m.rho C C' (hid (mask C' O ω) a) j = m.rho C C' (hid ω a) j := funext₂ fun _ _ => rho_mask (.inl h)
  unfold garble
  rw [e, e', e'', labels_mask h _ (hid ω a)]
theorem bare_mask (h : j ∈ C') (σ : Setting R) (o) (l : Label p) :
    (bare C C' σ o (secs (mask C' O ω) l) j l : With R Empty Nothing _) = bare C C' σ o (secs ω l) j l := by
  cases l with
  | commit a => simp only [bare, secs, garble_mask h]
  | list l => rfl
  | step v =>
    have e : (fun i => σ.bunch C C' v (secs (mask C' O ω) (.step v)) i j true) = fun i => σ.bunch C C' v (secs ω (.step v)) i j true :=
      funext fun _ => bunch_mask (.inl h)
    exact congrArg (fun k : ℕ → Bunch R => ((·, 0) <$> each 16 fun i => if Released v i then
      (σ.response C' v o i j + ·) <$> look (.hash (.lock v i j (k i))) else pure 0 : With R Empty Nothing (Bare R))) e
theorem streams_mask (σ : Setting R) (l : Label p) (h : ∀ a, l = .commit a → ¬ Apart C' (R.garblers a) j) :
    streamsO C C' σ (secs (mask C' O ω) l) j l = streamsO C C' σ (secs ω l) j l := by
  cases l with
  | commit a =>
    have e : (((secs (mask C' O ω) (.commit a)).2 0).1 j).2.2.2.2.2 = (((secs ω (.commit a)).2 0).1 j).2.2.2.2.2 :=
      funext fun _ => turn_mask (.inl (h a rfl))
    unfold streamsO streams
    dsimp only
    rw [e]
  | list l => rfl
  | step v =>
    simp only [streamsO]
    split_ifs with c
    · have e : (fun i => σ.chain C C' v (secs (mask C' O ω) (.step v)) i j) = fun i => σ.chain C C' v (secs ω (.step v)) i j := funext fun i => by
        simp only [Setting.chain, Named.gateKey, if_pos c, Setting.bunch, secs, bunch_mask (.inl c)]
      exact congrArg (fun k : Fin 16 → Chain R => lift C' ((fun b => (Label.gather j (.step v) fun _ => (0, fun i => (b i).1), fun i => (b i).2, 0)) <$>
        each 16 fun i => if Released v i then look (.hash (.body v i j (k i))) else pure 0 :
          With R Empty Nothing ((Label.step v).Msg R × Bare R))) e
    · rfl
theorem dress_mask (J : Job R) (w l m) : dress C C' ⟨true, true, true⟩ J (secs (mask C' O ω) l) w j l m = dress C C' ⟨true, true, true⟩ J (secs ω l) w j l m := by
  have b : (if j ∈ C' then lift C' (bare C C' J.setting {} (secs (mask C' O ω) l) j l) else pure 0) =
      if j ∈ C' then lift C' (bare C C' J.setting {} (secs ω l) j l) else pure 0 := by
    split_ifs with c; exacts [by rw [bare_mask c], rfl]
  cases l with
  | commit a =>
    have s : (if Apart C' (R.garblers a) j then pure 0 else streamsO C C' J.setting (secs (mask C' O ω) (.commit a)) j (.commit a)) =
        if Apart C' (R.garblers a) j then pure 0 else streamsO C C' J.setting (secs ω (.commit a)) j (.commit a) := by
      split_ifs with c; exacts [rfl, streams_mask _ _ fun _ e => by cases e; exact c]
    simp only [dress, if_true, b, s]
  | list l => rfl
  | step v =>
    simp only [dress, if_true, streams_mask (C := C) (O := O) (ω := ω) J.setting (.step v) nofun]
    split_ifs with c
    · rw [bare_mask c]
    · rfl

theorem path_mask {a x b} (h : O.xs a = some (x, b)) (M : Notes R) (m : Named R) (g y) :
    M.path C C' m (hid (mask C' O ω) a) a x b g y = M.path C C' m (hid ω a) a x b g y := by
  have e₁ (i) : ((hid (mask C' O ω) a).1 g).2.2.2.step i (x i) = ((hid ω a).1 g).2.2.2.step i (x i) := step_mask h i
  have e₂ : ((hid (mask C' O ω) a).1 g).2.2.2.exit (∑ n, stride R n (x n)) = ((hid ω a).1 g).2.2.2.exit (∑ n, stride R n (x n)) := exit_mask h
  have e₃ : ((hid (mask C' O ω) a).1 g).2.2.2.2.2 (cellAt R (∑ n, stride R n (x n))) = ((hid ω a).1 g).2.2.2.2.2 (cellAt R (∑ n, stride R n (x n))) :=
    turn_mask (.inr ⟨_, h, rfl⟩)
  have gave : O.Gave a b := ⟨_, h, rfl⟩
  simp only [Notes.path, e₁, e₃, rho_mask (.inr (.inr gave))]
  rw [e₂, labelAt_mask h, seedAt_mask (.inr gave)]
theorem unlock_mask (hR : R.Ok ε) (sub : C ⊆ C') (σ : Setting R) (v : View p) (i : Fin 16) (x z) (M : Notes R)
    (h : O.xs (attemptAt v i) = some (residues x, z.isSome)) :
    (unlockO C C' ⟨true, true, true⟩ σ v i x z M).via (still ω S) = (unlockO C C' ⟨true, true, true⟩ σ v i x z M).via (still (mask C' O ω) S) := by
  have gave : O.Gave (attemptAt v i) z.isSome := ⟨_, h, rfl⟩
  have e₃ : (fun g => ((hid (mask C' O ω) (attemptAt v i)).1 g).2.2.2.2.2 (cellAt R (∑ n, stride R n (residues x n)))) =
      fun g => ((hid ω (attemptAt v i)).1 g).2.2.2.2.2 (cellAt R (∑ n, stride R n (residues x n))) := funext fun _ => turn_mask (.inr ⟨_, h, rfl⟩)
  have e₄ (t : z.isSome) : (fun k => σ.bunch C C' v (secs (mask C' O ω) (.step v)) i k true) = fun k => σ.bunch C C' v (secs ω (.step v)) i k true :=
    funext fun k => by simp only [Setting.bunch, secs, Fin.ofNat_val_eq_self]; exact bunch_mask (.inr (t ▸ gave))
  simp only [unlockO, via_bind, still_secrets, pure_bind, if_true, via_pure, bind_assoc]
  rw [via_mask (C' := C') (O := O) (x := every fun n => toOp C' (.rows (attemptAt v i) n)) (reads_every fun _ => plain_rows ..)]
  refine congrArg _ (funext fun rows => ?_)
  rw [via_mask (C' := C') (O := O) (x := every fun n => op (.tables (attemptAt v i) n)) (reads_every fun n => reads_op trivial)]
  refine congrArg _ (funext fun tables => congrArg pure ?_)
  have rowsEq (M : Notes R) (f : p.Party × p.Party → R.K) (L : List (p.Party × p.Party)) (t) :=
    congrArg (fun k : p.Party → R.K => L.foldl (fun (M : Notes R) y => M.put (.row (attemptAt v i) y.1 t y.2 (k y.1)) (f y)) M) e₃
  have locksEq (t : z.isSome) (M : Notes R) (f : Notes R → p.Party → Vec 5 Fq) (L : List p.Party) :=
    congrArg (fun k : p.Party → Bunch R => L.foldl (fun (M : Notes R) y => M.put (.lock v i y (k y)) (f M y)) M) (e₄ t)
  have s₂ (ω : Kept R) : (secs ω (.step v)).2 i = hid ω (attemptAt v i) := rfl
  simp only [s₂, path_mask h, seedAt_mask (.inr gave),
    known_mem hR sub σ (0, fun _ => hid (mask C' O ω) (attemptAt v i)) (0, fun _ => hid ω (attemptAt v i))]
  cases z with
  | none => exact (rowsEq ..).symm
  | some z =>
    simp only [Option.elim_some]
    refine Eq.trans ?_ (locksEq rfl _ (fun M y => M.points (.step v) y i - σ.response C' v { μ := fun _ => z } i y) _).symm
    refine congrArg (fun M : Notes R => List.foldl _ { M with passed := insert (attemptAt v i) M.passed } _) ?_
    exact (rowsEq ..).symm

end MoulinTables.Two.Wire.Locks.Rare
