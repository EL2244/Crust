import Rime.BoundSessions.Proof.KeyGeneration.TossTwin
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Toss
export Rime.Keygen.Toss (Data Kept Uses data kept_same setX skip uses_bind uses_call uses_each uses_map uses_mono via_congr)
end Rime.BoundSessions.Keygen.Toss
noncomputable section
namespace Rime.BoundSessions.Keygen.Toss
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} (C' : PieceSet G) (ld : Party G) (y : Key × Dig × Mat) {lv : ℕ}
def ok (d : Option (Data G)) : Ora T ⊕ Cell G → Prop | .inr (.toss ..) => False | .inr (.rho _ k) => d.isSome ∧ k G.W.h = 0 | _ => True
theorem ok_plain (d : Option (Data G)) (z : Ora T ⊕ Cell G) (h : plain z) : ok d z := by
  rcases z with z | z
  · trivial
  · cases z <;> trivial
theorem ask_ok (s : Box' T) (z : Ora T) : Uses (ok (data s)) (ask C' ld 10 s z) := by
  cases z with
  | h x =>
    cases x with
    | image V j x => exact uses_mono (image_plain C' ld s V j x) (ok_plain _)
    | rho V c =>
      simp only [ask, read, Nat.reduceLeDiff, false_and, if_false]
      split
      · split_ifs
        · exact uses_call (by simp [ok, data, *])
        · exact uses_call trivial
      · exact uses_call trivial
    | coin | dealDigest | pieceKey => simp only [ask, read]; (repeat' split) <;> exact uses_call trivial
    | _ => exact uses_call trivial
  | a rho => simp only [ask, Nat.reduceLeDiff, false_and, if_false]; exact uses_call trivial
  | _ => exact uses_call trivial
def vo (ρ : (z : Ora T ⊕ Cell G) → Low T (Below T z)) (p : Act T α) : Act T α := OptionT.mk (p.run.via ρ)
variable {ρ : (z : Ora T ⊕ Cell G) → Low T (Below T z)}
theorem vo_bind (p : Act T α) (f : α → Act T β) : vo ρ (p >>= f) = vo ρ p >>= fun a => vo ρ (f a) :=
  (Common.via_bind ..).trans (congrArg _ (funext fun | some _ => rfl | none => rfl))
theorem vo_pure (a : α) : vo ρ (pure a) = pure a := rfl
theorem vo_got (o : Option α) : vo ρ (got o) = got o := rfl
theorem vo_must (c : Prop) : vo ρ (must c) = must c := by unfold must; split <;> rfl
theorem vo_up (p : Low T α) : vo ρ (up p) = up (p.via ρ) := Common.via_bind ..
theorem via_plain (hρ : ∀ z, plain z → ρ z = call z) {p : Low T α} (h : Uses plain p) : p.via ρ = p :=
  (via_congr h hρ).trans (via_self p)
theorem digests_plain (pid : Dig) (c : Party G → Key) :
    Uses plain (each G.n fun j => if Honest j then pure 0 else base (T := T) (.h (.coin pid j (c j)))) :=
  uses_each fun _ => by split; exacts [trivial, uses_call trivial]
variable (s : Box' T)
theorem act_eq (hl : lv = 10 ∨ lv = 11) (hρ : ∀ z, plain z → ρ z = call z)
    (ha : ∀ z, ask C' ld lv (setX y s) z = (ask C' ld 10 s z).via ρ) (x : Op T) (hx : ¬ x.isOra) :
    (act C' ld lv (setX y s) x).run = Option.map (fun r => (r.1, setX y r.2)) <$> (act C' ld 10 s x).run.via ρ := by
  by_cases r : Op.reads x
  · cases x <;> first | exact r.elim | exact (hx rfl).elim | skip
    rename_i c
    have h1 (V) : read C' ld lv (setX y s) (.rho V c) = (read C' ld 10 s (.rho V c)).via ρ := ha (.h (.rho V c))
    have e : act C' ld lv (setX y s) (.seen c) = vo ρ (act C' ld 10 s (.seen c)) >>= fun r => pure (r.1, setX y r.2) := by
      simp only [act, hash, discard_eq, vo_bind, vo_pure, vo_got, vo_must, vo_up, via_plain hρ (digests_plain ..), h1, ha,
        LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    rw [e]; exact congrArg (Prog.bind _) (funext fun | some _ => rfl | none => rfl)
  · have := (act_both C' ld s y hl x r).out (g := Option.map fun r => (r.1, setX y r.2)) (L := fun _ => True) <| by
      rintro a b (⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl, -⟩) <;> exact ⟨rfl, trivial⟩
    rw [this.1, via_plain hρ this.2.1]
theorem act_ok (x : Op T) (hx : ¬ x.isOra) :
    Uses (ok (data s)) (act C' ld 10 s x).run ∧ Leaves (fun o => ∀ r ∈ o, Kept s r.2) (act C' ld 10 s x).run := by
  by_cases r : Op.reads x
  · cases x <;> first | exact r.elim | exact (hx rfl).elim | skip
    rename_i c
    have b {α β : Type} {L : Option β → Prop} {p : Act T α} {f : α → Act T β} (n : L none) (h : Uses (ok (data s)) p.run)
        (h' : ∀ a, Uses (ok (data s)) (f a).run ∧ Leaves L (f a).run) : Uses (ok (data s)) (p >>= f).run ∧ Leaves L (p >>= f).run :=
      ⟨uses_bind (p := p.run) h fun | some a => (h' a).1 | none => trivial,
        leaves_bind (p := p.run) (leaves_true _) fun | some a, _ => (h' a).2 | none, _ => n⟩
    have m {α : Type} {p : Act T α} (h : Calm p) : Uses (ok (data s)) p.run := uses_mono h (ok_plain _)
    simp only [act, discard_eq, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine b (by simp) (m (calm_got _)) fun _ => b (by simp) (m (calm_got _)) fun _ => b (by simp) (m (calm_got _)) fun _ =>
      b (by simp) (m (calm_up (digests_plain ..))) fun _ => b (by simp) (m (calm_must _)) fun _ =>
      b (by simp) (uses_bind (ask_ok C' ld s (.h (.rho ..))) fun _ => trivial) fun _ =>
      b (by simp) (uses_bind (ask_ok C' ld s _) fun _ => trivial) fun _ => ⟨trivial, ?_⟩
    rintro _ ⟨⟩; exact kept_same rfl rfl rfl
  · have := (act_both C' ld s 0 (.inl rfl) x r).out (g := Option.map fun r => (r.1, setX 0 r.2)) (L := fun o => ∀ r ∈ o, Kept s r.2) <| by
      rintro a b (⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl, k⟩)
      exacts [⟨rfl, by simp⟩, ⟨rfl, by rintro _ ⟨⟩; exact k⟩]
    exact ⟨uses_mono this.2.1 (ok_plain _), this.2.2⟩
theorem refuse_eq (hl : lv = 10 ∨ lv = 11) (hρ : ∀ z, plain z → ρ z = call z)
    (ha : ∀ z, ask C' ld lv (setX y s) z = (ask C' ld 10 s z).via ρ) (x : Op T) (hx : ¬ x.isOra) :
    refuse C' ld lv (setX y s) x = (fun r => (r.1, setX y r.2)) <$> (refuse C' ld 10 s x).via ρ := by
  unfold refuse
  by_cases h : s.lost ∨ s.won
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, act_eq C' ld y s hl hρ ha x hx, Common.via_map, Functor.map_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun | some _ => rfl | none => rfl)
theorem refuse_ok (x : Op T) (hx : ¬ x.isOra) :
    Uses (ok (data s)) (refuse C' ld 10 s x) ∧ Leaves (fun r => Kept s r.2) (refuse C' ld 10 s x) := by
  unfold refuse; split
  · exact ⟨trivial, kept_same rfl rfl rfl⟩
  · refine ⟨uses_map _ (act_ok C' ld s x hx).1, leaves_bind (act_ok C' ld s x hx).2 ?_⟩
    rintro (_ | r) h
    exacts [kept_same rfl rfl rfl, h r rfl]
theorem answer_eq (hl : lv = 10 ∨ lv = 11) (hρ : ∀ z, plain z → ρ z = call z)
    (ha : ∀ z, ask C' ld lv (setX y s) z = (ask C' ld 10 s z).via ρ) (x : Op T) :
    answer C' ld lv x (setX y s) = (fun r => (r.1, setX y r.2)) <$> (answer C' ld 10 x s).via ρ := by
  cases x <;> first | exact refuse_eq C' ld y s hl hρ ha _ (by simp [Op.isOra]) | skip
  simp only [answer, ha, Common.via_map, Functor.map_map]
theorem answer_ok (x : Op T) :
    Uses (ok (data s)) (answer C' ld 10 x s) ∧ Leaves (fun r => Kept s r.2) (answer C' ld 10 x s) := by
  cases x <;> first | exact refuse_ok C' ld s _ (by simp [Op.isOra]) | skip
  exact ⟨uses_map _ (ask_ok ..), leaves_map _ fun _ => kept_same rfl rfl rfl⟩
end Rime.BoundSessions.Keygen.Toss
