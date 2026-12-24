import Sylvanite.Proof.Math.Passwords.Aided.Raid
import Sylvanite.Witness.Passwords.RaidToy
import Sylvanite.Proof.Math.Passwords.Aided.Kit
/-!
Lemmas for offline search after the theft of a record and of the key: runs that count hash queries (`Hashing`,
`Reaches`), the four or five hashes of an opener, and a toy scheme that meets `Lives` and `Tells`.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Recover Harden
open Sylvanite.Comp hiding pure
variable {n : ℕ} {Leak G α β : Type} {RG : G → Type} {K St SK : Type}

/-! ### Runs that count hash queries -/

/-- Under `f` and `hard` the program only hashes; `Φ` reads the result and the number of hashes. -/
inductive Hashing (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes) (Φ : α → ℕ → Prop) :
    Hon K St SK α → ℕ → Prop
  | pure {a n} : Φ a n → Hashing f hard Φ (.pure a) n
  | block {s k n} : Hashing f hard Φ (k (f s)) (n + 1) → Hashing f hard Φ (.query (.block s) k) n
  | hard {c a y k n} : Hashing f hard Φ (k (hard c a y)) n → Hashing f hard Φ (.query (.hard c a y) k) n

variable {S : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes} {f : Bytes → Block}

def Reaches (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes) (f : Bytes → Block) (g : Game G RG β) (Φ : α → g.σ S.CK S.St S.SK → Prop)
    (c : Script S.CK S.St S.SK G RG α) (s : g.σ S.CK S.St S.SK) : Prop :=
  ∀ l t, ∀ o ∈ (((Script.adv S hard (M := fixed (R := H) f) c).sim (g.handle S hard) (s, l)).run
    (atStep (M := fixed (R := H) f) (τ := (fixed (R := H) f).σ) f fun x => x.elim) t).support, Φ o.1.1 o.1.2.1

variable {g : Game G RG β}

theorem Reaches.bind {γ} {Φ : α → _ → Prop} {Ψ : γ → _ → Prop} {c s k} (h : Reaches S hard f g Φ c s)
    (hk : ∀ a t, Φ a t → Reaches S hard f g Ψ (k a) t) : Reaches S hard f g Ψ (c >>= k) s := fun l t o ho => by
  simp only [Script.adv, subst_bind, sim_bind, run_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨a, ha, ho⟩ := ho
  exact hk _ _ (h l t a ha) _ _ o ho

theorem Reaches.of {P} (hP : Obeys S hard f P) {Φ : α → _ → Prop} {c s} (h : Runs g P Φ c s) : Reaches S hard f g Φ c s :=
  h.sound hP _

theorem Reaches.from {g : Game G RG α} {c s v} (h : Reaches S hard f g (fun a t => g.judge a t = v) c s) :
    from' S hard f g c s = PMF.pure v := by
  suffices ∀ b ∈ (from' S hard f g c s).support, b = v from
    (PMF.map_id _).symm.trans ((map_congr_support _ this).trans (PMF.map_const ..))
  intro b hb
  have e : (fixed (R := H) f).step = atStep (M := fixed (R := H) f) f fun x => x.elim := by
    funext q; rcases q with x | q; exacts [x.elim, rfl]
  simp only [from', Model.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Comp.run_map, e] at hb
  obtain ⟨t, -, _, ⟨o, ho, rfl⟩, rfl⟩ := hb
  exact h [] t o ho

theorem Reaches.hashing {Φ : Except Err α → ℕ → Prop} {c : Party S.CK S.St S.SK α} {k} (tk : ℕ → g.σ S.CK S.St S.SK)
    (ht : ∀ k, g.tick 1 (tk k) = tk (k + 1)) (h : Hashing (fun s => f (domain ++ s)) hard Φ c.run k) :
    Reaches S hard f g (fun a t => ∃ m, Φ a m ∧ t = tk m) (Script.own (RG := RG) c).run (tk k) := by
  change Reaches _ _ _ _ _ (Comp.subst _ c.run) _
  generalize c.run = c at h
  induction h with
  | pure h => intro l t o ho; simp [Script.adv] at ho; exact ho ▸ ⟨_, h, rfl⟩
  | block _ ih =>
    intro l t o ho
    obtain ⟨_, e, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    cases (PMF.mem_support_pure_iff ..).1 e
    exact ih l _ o (ht _ ▸ ho)
  | hard _ ih => exact ih

namespace Raid
variable [Channel] {W : Works S.CK S.St S.SK} {kref : Bytes} {Mk : S.SK → Bytes → Prop}

omit [Channel] in
theorem opener_counts {f'} (hk : kref.length < 256) (φ w) {hd e : Bytes} (l : hd.length = 32) (le : e.length = num(64 + digestBytes)) :
    let x := hashF f' num(digestBytes) "input" [w]
    Hashing (K := K) (St := St) (SK := SK) f' hard (fun r m =>
      r = discloseF f' (rwF f' hard Harden.costs kref (tagOf hd) x (φ (tagOf hd) x)) (ctx []) e ∧ 4 ≤ m ∧ m ≤ 5)
      (Harden.opener φ w (recOf kref hd e)).run 0 := by
  intro x
  unfold Harden.opener
  rw [read_rec hk l le]
  refine .block (.block (.hard (.block ?_)))
  change Hashing _ _ _ (disclose (rwF f' hard Harden.costs kref (tagOf hd) x (φ (tagOf hd) x)) (ctx []) e : Party K St SK _).run 3
  generalize rwF f' hard Harden.costs kref (tagOf hd) x (φ (tagOf hd) x) = k
  unfold Pw.disclose discloseF
  simp only [le, decide_true, true_and]
  refine .block ?_
  by_cases b : hashF f' num(digestBytes) "envelope tag" (k :: e.take 64 :: ctx []) = e.drop 64
  · rw [if_pos b]
    change Hashing _ _ _ ((check .denied (decide (hashF f' num(digestBytes) "envelope tag" _ = _)) >>= fun _ => mask ..) : Party K St SK _).run _
    erw [decide_eq_true b]
    have : ((e.drop 32).take 32).length = 32 := by simp [le]
    simp only [mask, maskF, padF, this]
    exact .block (.pure ⟨rfl, by decide, by decide⟩)
  · rw [if_neg b]
    change Hashing _ _ _ ((check .denied (decide (hashF f' num(digestBytes) "envelope tag" _ = _)) >>= fun _ => mask ..) : Party K St SK _).run _
    erw [decide_eq_false b]
    exact .pure ⟨rfl, by decide, by decide⟩

/-- The hypotheses can be met. -/
theorem toy_search (ver : Bool) (hard) {w₀ w₁ : Bytes} (l₀ : w₀.length = num(digestBytes)) (l₁ : w₁.length = num(digestBytes)) (ne : w₀ ≠ w₁) :
    ∃ f, ∃ φ : Bytes → Bytes → Bytes → Bytes, Lives (toy false some) hard f (toyV ver f hard) [] (fun _ _ => True) ∧ Tells (toyV ver f hard) [] w₀ w₁ ∧
      ∀ k sk, (toyV ver f hard).Pair k sk → (toyV ver f hard).F k = φ ((toy false some).secret sk) :=
  (toy_tells ver hard l₀ l₁ ne).imp fun f t => ⟨fun _ _ _ => [0], toy_lives ver f hard, t, fun _ _ _ => rfl⟩

end Raid
end Sylvanite.Pw
