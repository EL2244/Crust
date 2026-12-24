import Sylvanite.Proof.Math.Passwords.RaidDrift
import Sylvanite.Witness.Passwords.Raid
import Sylvanite.Witness.Passwords.HardenToy
/-!
A toy scheme, verifiable or plain, meets the hypotheses of the witnesses. Its honest run succeeds and one guess meets the
bound. It loses the games `sealed`, `guessing` and `forging`, and loses `failing` once its client refuses every response.
-/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Model Recover Harden
variable [Channel]
variable (ver : Bool) (fin : Bytes → Option Bytes) (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes)

def toyV : Works Unit Unit Unit := { toyW false f hard with shape := ⟨ver, 0, num(digestBytes), 1⟩ }

theorem toyV_live (q r) (h : Toy false fin f hard q r) :
    Live' (toyV ver f hard) [] (fun _ _ => True) (fin [0] = some [0]) q r := by
  have := toy_live false fin f hard q r h
  rcases q with s | n | _ | (_ | _ | _ | _ | _ | ⟨_, y⟩) <;> exact this

theorem toy_lives : Lives (toy false some) hard f (toyV ver f hard) [] fun _ _ => True :=
  ⟨fun q l o ho => by
    have := toyV_live ver some f hard q _ (toy_obeys false some f hard q l o ho)
    rw [eq_self] at this
    exact this, by decide⟩

/-- The plain toy enrols and checks with three requests in all, and the check gives the data key. -/
theorem toy_plain (D : PMF Bytes) (b : Bool) :
    (raid (shOf (toyV false f hard)) rates₀ b fun (ok : Bool) s => ok ∧
      s.opened.map (·.secret) = [if b then Harden.ones else Harden.zeros] ∧ ¬ s.failed ∧ s.guesses false = 0 ∧ s.asked.length = 3).play
      (toy false some) hard ((honestPlan (S := toy false some) D).adv hard f) = PMF.pure true :=
  by simpa only [toyV, Bool.false_eq_true, if_false] using honest_run (toy_lives false f hard) D b

theorem toy_tells {w₀ w₁ : Bytes} (l₀ : w₀.length = num(digestBytes)) (l₁ : w₁.length = num(digestBytes)) (ne : w₀ ≠ w₁) :
    ∃ f, Tells (toyV ver f hard) [] w₀ w₁ := exists_tells false hard l₀ l₁ ne

/-- One guess at the web server meets the bound. -/
theorem toy_door {off} {w₀ w₁ : Bytes} {s : Finset Bytes} (l₀ : w₀.length = num(digestBytes)) (l₁ : w₁.length = num(digestBytes)) (h₀ : w₀ ∈ s)
    (h₁ : w₁ ∈ s) (ne : w₀ ≠ w₁) : ∃ (f : Bytes → Block) (A : Adv (fixed (R := H) f) Unit Op Op.Ans Bytes),
    (guessing (shOf (toyV ver f hard)) rates₀ off 1 ((2 : ℕ) / s.card)).play (toy false some) hard A true =
      (2 : ℕ) / s.card :=
  (toy_tells ver hard l₀ l₁ ne).imp fun f t => ⟨_, door_tight (toy_lives ver f hard) (hs := ⟨_, h₀⟩) h₀ h₁ ne t⟩

/-- The output needs no key, so the data key is read with no guess. -/
theorem toy_sealed (off) (w : Bytes) : ∃ A : Adv (fixed (R := H) f) Unit Op Op.Ans Bool,
    adv ((sealed (shOf (toyV ver f hard)) rates₀ off 0 0 false).play (toy false some) hard A)
      ((sealed (shOf (toyV ver f hard)) rates₀ off 0 0 true).play (toy false some) hard A) = 1 :=
  ⟨_, sealed_weak_adv (toy_lives ver f hard) (φ := fun _ _ => [0]) (fun _ => rfl) w⟩

/-- One of two passwords is named with certainty and no guess. -/
theorem toy_guessing {off p D} {w₀ w₁ : Bytes} (l₀ : w₀.length = num(digestBytes)) (l₁ : w₁.length = num(digestBytes)) (ne : w₀ ≠ w₁)
    (hD : Dict 1 p D) (hs : D.support ⊆ {w₀, w₁}) : ∃ (f : Bytes → Block) (A : Adv (fixed (R := H) f) Unit Op Op.Ans Bytes),
    (guessing (shOf (toyV ver f hard)) rates₀ off 0 p).play (toy false some) hard A = PMF.pure true :=
  (toy_tells ver hard l₀ l₁ ne).imp fun f t =>
    ⟨_, guessing_weak (toy_lives ver f hard) (φ := fun _ _ => [0]) (fun _ => rfl) hD hs t⟩

/-- Under a hash function for which the envelope's tag depends on its key alone, a changed record opens. -/
theorem toy_forging {off p D} (hD : Dict 0 p D) :
    ∃ (f : Bytes → Block) (A : Adv (fixed (R := H) f) Unit Op Op.Ans Unit),
    (forging (shOf (toyV ver f hard)) rates₀ off 0 p).play (toy false some) hard A = PMF.pure true :=
  (exists_echo 4).imp fun f E => ⟨_, forging_weak (toy_lives ver f hard) hD fun _ _ _ => (E.tag ..).trans (E.tag ..).symm⟩

/-- A client that refuses the honest response. -/
theorem toy_failing (D : PMF Bytes) : (failing (shOf (toyV ver f hard)) rates₀).play (toy false fun _ => none) hard
    ((setup (S := toy false fun _ => none) D fun _ => pure ()).adv hard f) = PMF.pure true := by
  rw [failing_eq]
  have lift {α} {Φ : α → Prop} {c : Hon Unit Unit Unit α}
      (h : Always (Live' (toyV ver f hard) [] (fun _ _ => True) _) Φ c) :
      Always (Toy false (fun _ => none) f hard) Φ c := weaken h (toyV_live ver _ f hard)
  rw [play_from (s := ({} : Site Unit Unit Unit)) rfl]
  refine (from_draw (S := toy false fun _ => none) (W := toyV ver f hard) _).trans ?_
  rw [← PMF.bind_const D (PMF.pure true)]
  refine congrArg _ (funext fun w => from_eq (toy_obeys _ _ _ _) ?_)
  refine stepR (S := toy false fun _ => none) (W := toyV ver f hard) (lift (key_ok rfl rfl)) ?_
  rintro _ _ ⟨_, pk, _, -, -, e⟩
  cases e
  refine stepR (S := toy false fun _ => none) (W := toyV ver f hard) (lift (enrol_ok (by decide) (by rfl) (by rfl) rfl rfl)) ?_
  rintro _ _ ⟨hd, L, l, a, n, e⟩
  cases e
  refine stepR (S := toy false fun _ => none) (W := toyV ver f hard) (deliver_ok (sk := ()) (m := 0) (by decide) (toyV_live ver _ f hard) (by exact ⟨rfl, rfl, trivial, small₀⟩)
    (by decide) l a (by rfl) (Ψ := fun o => o.2.failed) fun rs q c cl r _ => ?_)
    fun _ _ ⟨_, _, _, e⟩ => .pure (@decide_eq_true _ (_) e)
  refine Always.bind (Φ := (· = .error .badServer)) ?_ (by rintro _ rfl; exact .pure _ rfl)
  rcases r with _ | ⟨⟨rfl, -⟩, -⟩
  · simpa using a.len
  · exact .query _ _ (by rintro _ rfl; exact .pure _ rfl)

end Sylvanite.Pw.Raid
