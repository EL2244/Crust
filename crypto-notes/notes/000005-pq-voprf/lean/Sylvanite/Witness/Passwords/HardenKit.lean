import Sylvanite.Proof.Math.Passwords.Login.Script
import Sylvanite.Proof.Math.Passwords.EncRun
import Sylvanite.Proof.Math.Passwords.Enc
import Sylvanite.Proof.Math.Passwords.Thief
/-! Rules for runs of the hardening games on a scheme whose calls work. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Model Recover
variable {Leak G α β : Type} {RG : G → Type} {S : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes}

/-- The rest of a game under a fixed function, from the state `s`. -/
noncomputable def from' (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes) (f : Bytes → Block) (g : Game G RG α)
    (c : Script S.CK S.St S.SK G RG α) (s : g.σ S.CK S.St S.SK) : PMF Bool :=
  (fixed (R := H) f).run ((fun o => g.judge o.1 o.2.1) <$>
    (Script.adv S hard (M := fixed (R := H) f) c).sim (g.handle S hard) (s, []))

theorem from_eq {f P} (hP : Obeys S hard f P) {g : Game G RG α} {c s v}
    (h : Runs g P (fun a t => g.judge a t = v) c s) : from' S hard f g c s = PMF.pure v := by
  suffices ∀ b ∈ (from' S hard f g c s).support, b = v from
    (PMF.map_id _).symm.trans ((map_congr_support _ this).trans (PMF.map_const ..))
  intro b hb
  have e : (fixed (R := H) f).step = atStep (M := fixed (R := H) f) f fun x => x.elim := by
    funext q; rcases q with x | q; exacts [x.elim, rfl]
  simp only [from', Model.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Comp.run_map, e] at hb
  obtain ⟨t, -, _, ⟨o, ho, rfl⟩, rfl⟩ := hb
  exact h.sound hP _ [] t o ho

theorem play_from {f} {g : Game G RG α} {s} (h : g.init = pure s) (c) :
    g.play S hard (Script.adv S hard (M := fixed (R := H) f) c) = from' S hard f g c s := by
  rw [Game.play_eq, h]; rfl

theorem weaken {Q α} {R : Q → Type} {G G' : ∀ q : Q, R q → Prop} {Φ : α → Prop} {c : Comp Q R α} (h : Always G Φ c)
    (e : ∀ q r, G' q r → G q r) : Always G' Φ c := by
  induction h with
  | pure a h => exact .pure _ h
  | query q k _ ih => exact .query _ _ fun r hr => ih r (e _ _ hr)
  | sample p k _ ih => exact .sample _ _ ih

/-- A game that starts with coins has the value `v` if every start lies in `I` and every run from `I` is judged `v`. -/
theorem play_pure {f P} (hP : Obeys S hard f P) {g : Game G RG α} {c v I} (h₀ : Always P I g.init)
    (h : ∀ s, I s → Runs g P (fun a t => g.judge a t = v) c s) :
    g.play S hard (Script.adv S hard (M := fixed (R := H) f) c) = PMF.pure v := by
  rw [Game.play_eq]
  refine close_zero (Close.of_eq ((PMF.map_id _).symm.trans ((map_congr_support _ ?_).trans (PMF.map_const ..))))
  intro b hb
  have e : (fixed (R := H) f).step = atStep (M := fixed (R := H) f) f fun x => x.elim := by
    funext q; rcases q with x | q; exacts [x.elim, rfl]
  simp only [Model.run, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Comp.run_map, Comp.run_bind, e,
    run_hon_at] at hb
  obtain ⟨t, -, _, ⟨_, ⟨s, hs, rfl⟩, o, ho, rfl⟩, rfl⟩ := hb
  exact (h _ (hP.always h₀ _ s hs)).sound hP _ _ t o ho

variable {K St SK : Type} (P : ∀ q : Call K St SK, q.Ans → Prop)

/-- The program succeeds with a result in `Φ`. -/
def Ok (c : Party K St SK α) (Φ : α → Prop) : Prop := Always P (fun r => ∃ a, r = .ok a ∧ Φ a) c.run
/-- The program of a server succeeds from the log `l`, with a result and a log in `Φ`. -/
def OkL (c : Party K St (Key SK) α) (l : List Ask) (Φ : α → List Ask → Prop) : Prop :=
  Always P (fun o => ∃ a, o.1 = .ok a ∧ Φ a o.2) (c.run.sim logged l)

variable {P} {Φ : α → Prop} {Ψ : β → Prop}
namespace Ok
theorem pure {a : α} (h : Φ a) : Ok P (Pure.pure a) Φ := Always.pure _ ⟨a, rfl, h⟩
theorem bind {c : Party K St SK α} {k : α → Party K St SK β} (h : Ok P c Φ) (hf : ∀ a, Φ a → Ok P (k a) Ψ) :
    Ok P (c >>= k) Ψ := Always.bind h (by rintro _ ⟨a, rfl, ha⟩; exact hf a ha)
theorem mono {c : Party K St SK α} {Φ' : α → Prop} (h : Ok P c Φ) (hm : ∀ a, Φ a → Φ' a) : Ok P c Φ' :=
  Always.mono h (by rintro _ ⟨a, rfl, ha⟩; exact ⟨a, rfl, hm a ha⟩)
theorem map {c : Party K St SK α} {k : α → β} (h : Ok P c fun a => Ψ (k a)) : Ok P (k <$> c) Ψ := by
  rw [← bind_pure_comp]; exact h.bind fun _ => pure
theorem call (q : Call K St SK) : Ok P (Pw.call q) (P q) := Always.query _ _ fun r h => .pure _ ⟨r, rfl, h⟩
theorem step {c : Party K St SK α} {a : α} {k : α → Party K St SK β} (h : Ok P c (· = a)) (hf : Ok P (k a) Ψ) :
    Ok P (c >>= k) Ψ := h.bind (by rintro _ rfl; exact hf)
theorem need {e} {o : Option α} {a} (h : o = some a) : Ok P (Pw.need e o) (· = a) := h ▸ pure rfl
theorem check {e} {p : Bool} (h : p = true) : Ok P (Pw.check e p) (· = ()) := h ▸ pure rfl
theorem lift {e : Except Err α} {a} (h : e = .ok a) : Ok P (Pw.lift e) (· = a) := h ▸ Always.pure _ ⟨a, rfl, rfl⟩
end Ok

namespace OkL
variable {l : List Ask} {Φ : α → List Ask → Prop} {Ψ : β → List Ask → Prop}
theorem pure {a : α} (h : Φ a l) : OkL P (Pure.pure a) l Φ := Always.pure _ ⟨a, rfl, h⟩
theorem bind {c : Party K St (Key SK) α} {k : α → Party K St (Key SK) β} (h : OkL P c l Φ)
    (hf : ∀ a l', Φ a l' → OkL P (k a) l' Ψ) : OkL P (c >>= k) l Ψ := by
  unfold OkL
  rw [ExceptT.run_bind, Comp.sim_bind]
  exact Always.bind h (by rintro ⟨_, l'⟩ ⟨a, rfl, ha⟩; exact hf a l' ha)
theorem step {c : Party K St (Key SK) α} {a : α} {k : α → Party K St (Key SK) β}
    (h : OkL P c l fun b l' => b = a ∧ l' = l) (hf : OkL P (k a) l Ψ) : OkL P (c >>= k) l Ψ :=
  h.bind (by rintro _ _ ⟨rfl, rfl⟩; exact hf)
theorem need {e} {o : Option α} {a} (h : o = some a) : OkL P (Pw.need e o) l fun b l' => b = a ∧ l' = l :=
  h ▸ pure ⟨rfl, rfl⟩
theorem check {e} {p : Bool} (h : p = true) : OkL P (Pw.check e p) l fun b l' => b = () ∧ l' = l :=
  h ▸ pure ⟨rfl, rfl⟩
theorem lift {e : Except Err α} {a} (h : e = .ok a) : OkL P (Pw.lift e) l fun b l' => b = a ∧ l' = l :=
  h ▸ Always.pure _ ⟨a, rfl, rfl, rfl⟩
end OkL

/-- The answers follow `f` and `hard`, and random strings have the length asked for. -/
structure Base (P : ∀ q : Call K St SK, q.Ans → Prop) (f : Bytes → Block) (hard : Stretch → Bytes → Bytes → Bytes) : Prop where
  block : ∀ s r, P (.block s) r → r = f s
  rand : ∀ n r, P (.rand n) r → r.length = n
  hard : ∀ c a y r, P (.hard c a y) r → r = hard c a y

namespace Base
variable {f : Bytes → Block} (B : Base P f hard)
include B
theorem hash (n l fs) : Ok P (hash n l fs) (· = hashF f n l fs) :=
  .map ((Ok.call (.block _)).mono fun _ h => congrArg _ (B.block _ _ h))
theorem hashL (n lb fs) {l} : OkL P (Pw.hash n lb fs) l fun b l' => b = hashF f n lb fs ∧ l' = l :=
  Always.query _ _ fun _ h => .pure _ ⟨_, rfl, congrArg _ (B.block _ _ h), rfl⟩
theorem rand' (n) : Ok P (Pw.rand n) (·.length = n) := (Ok.call (.rand n)).mono (B.rand _)
theorem mask32 (l fs) {d : Bytes} (h : d.length = 32) : Ok P (mask l fs d) (· = maskF f l fs d) := by
  simp only [mask, maskF, padF, h]
  exact .step (.step (B.hash ..) (.step (.pure rfl) (.pure rfl))) (.pure rfl)
theorem rw (c k t x y) : Ok P (rw c k t x y) (· = rwF f hard c k t x y) :=
  .step (B.hash ..) (.step ((Ok.call (.hard ..)).mono (B.hard _ _ _)) (B.hash ..))
theorem enclose (k c) {s : Bytes} (h : s.length = 32) :
    Ok P (enclose k c s) fun e => ∃ n : Bytes, n.length = 32 ∧ e = encloseF f k c s n :=
  (B.rand' 32).bind fun n hn => .step (B.mask32 _ _ h) (.step (B.hash ..) (.pure ⟨n, hn, rfl⟩))
theorem disclose (k c e) : Always P (· = discloseF f k c e) (disclose k c e : Party K St SK _).run := by
  unfold Pw.disclose discloseF
  by_cases a : e.length = num(64 + digestBytes)
  · simp only [a, decide_true, true_and]
    refine Always.query _ _ fun r h => ?_
    cases B.block _ _ h
    by_cases b : hashF f num(digestBytes) "envelope tag" (k :: e.take 64 :: c) = e.drop 64
    · rw [if_pos b]
      change Always P _ ((check .denied (decide (hashF f num(digestBytes) "envelope tag" _ = _)) >>= fun _ => mask ..) : Party K St SK _).run
      erw [decide_eq_true b]
      exact Always.mono (B.mask32 _ _ (by rw [List.length_take, List.length_drop, a]; rfl)) (by rintro _ ⟨_, rfl, rfl⟩; rfl)
    · rw [if_neg b]
      change Always P _ ((check .denied (decide (hashF f num(digestBytes) "envelope tag" _ = _)) >>= fun _ => mask ..) : Party K St SK _).run
      erw [decide_eq_false b]
      exact .pure _ rfl
  · simp only [a, decide_false, false_and, if_false]
    exact .pure _ rfl
end Base

end Sylvanite.Pw.Harden
