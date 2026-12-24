import Ml87.Pingo.ReadsOn.Statement
import Ml87.Fips204.ReadsOn.Proof.Threshold
import Ml87.Glaze.Common.Tools.Law
noncomputable section
namespace Ml87.Pingo.ReadsOn
open Classical Common Common.KeyOnly _root_.ReadsOn

theorem calls_list {Z α β : Type} {V : Z → Type} {c : Z → Bool} {f : α → Prog Z V β} (h : ∀ a, Law.Calls c (f a) 1) (l : List α) :
    Law.Calls c (l.mapM f) l.length := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact calls_le (h a) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp; omega)
def isBall {S : Type} : Ask S → Bool | .ball _ => true | _ => false
theorem calls_answer (n ε) {S : Type} (pk) (y : Ask S) (l) : Law.Calls (fun _ => true) (answerAll ⟨n, 64, ε⟩ pk y l) (if isBall y then 1 else 66) := by
  rcases y with ct | ⟨msg, p⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · rw [answerAll]
    refine calls_ite (calls_le (Prog.Calls.digest (k := 1) .call_one pk msg).law (m := 64) (fun mu z _ => Law.calls_map.2 ?_) le_rfl) trivial
    exact Law.calls_mono (calls_list (fun _ => Law.calls_map.2 (calls_one _)) _) (List.length_take_le ..)
theorem calls_act (T : Test) (κ k x z) {c : _ → Bool} {a b : ℕ} (ha : ∀ msg p, (c (.attempt msg p)).toNat ≤ a) (hb : ∀ ct, (c (.ball ct)).toNat ≤ b) :
    Law.Calls c (T.act κ k x z) (a + 64 * b) := by
  cases x with
  | last i tw msg shift =>
    refine calls_add (calls_call _ (ha ..)) fun | none => trivial | some (o, d) => ?_
    exact calls_add (m := 0) (calls_each fun _ => Law.calls_map.2 (calls_call _ (hb _))) fun _ => trivial
  | score i c =>
    rw [Test.act]; split
    · trivial
    · exact fun _ _ => calls_ite (fun _ _ => trivial) trivial
  | toss | draw => exact fun _ _ => trivial
  | start | release => trivial
theorem calls_step (T : Test) (κ o N key k x s) {c : _ → Bool} {a b : ℕ} (ha : ∀ msg p, (c (.attempt msg p)).toNat ≤ a)
    (hb : ∀ ct, (c (.ball ct)).toNat ≤ b) : Law.Calls c ((T.signer κ o N key).step k x s) (a + 64 * b) := by
  rcases x with _ | x
  · trivial
  · show Law.Calls c (T.route ..) _
    obtain ⟨j, x⟩ := x
    unfold Test.route
    cases s.1 j with
    | none => cases x <;> trivial
    | some z => cases x <;> exact calls_ite (Law.calls_map.2 (calls_act T _ _ _ _ ha hb)) trivial
theorem step : Step := by
  intro T N deal A q m h
  refine within_random alone ?_ (World.rom_pr _).le
  unfold run Test.play
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine fun a _ d _ => Law.calls_mono (calls_serve' (o := Sum.isLeft) (k := 1) (w := 130) (t := 4) (m := m) (fun x s => ?_) (h _).1 ?_ _ fun y =>
    calls_add (m := 0) (Prog.Calls.accepts (k := 1) .call_one ..).law fun _ => trivial) (by omega)
  · rcases x with y | x
    · exact Law.calls_map.2 (calls_one y)
    · have := calls_serve' (o := isBall) (t := 0) (f := .ret) (calls_answer N.a 0 (Key.pub (a, d.2)).pk)
        (calls_step T d.1 (T.seen d.1) N (pure (a, d.2)) (a, d.2) x s.1 (a := 0) (b := 1) (fun _ _ => le_rfl) fun _ => le_rfl)
        (calls_step T d.1 (T.seen d.1) N (pure (a, d.2)) (a, d.2) x s.1 (a := 1) (b := 0) (fun _ _ => le_rfl) fun _ => le_rfl) s.2 fun _ => trivial
      exact Law.calls_map.2 (Law.calls_map.1 this)
  · convert (h _).2 using 2 with x; cases x <;> rfl
theorem carries : Carries := fun _ _ _ _ _ _ e a s q m pass R α A h1 h2 h3 h4 h5 h6 =>
  (step _ _ _ A q m h6).mono (add_le_add (e a s q m pass R α A h1 h2 h3 h4 h5 h6) le_rfl)
theorem back : Back := fun _ _ _ _ _ _ e a s q m pass R α A h1 h2 h3 h4 h5 h6 =>
  (World.rom_pr _).ge.trans (e a s q m pass R α A h1 h2 h3 h4 h5 h6 _ ((Until.refl _).mono fun _ _ e => e ▸ id))
theorem lead_of (h : OnRamp) : Lead := @fun _ ρ b ϱ shape C U h1 h2 h3 => carries _ _ _ _ _ _ (h ρ b ϱ shape C U h1 h2 h3).2
end Ml87.Pingo.ReadsOn
