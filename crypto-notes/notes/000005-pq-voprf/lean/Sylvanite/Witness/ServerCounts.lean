import Meta.Num
import Sylvanite.Witness.Fields
import Sylvanite.Proof.Math.Final.Secure
import Sylvanite.Witness.ServerSuites
import Sylvanite.Witness.BlindState
import Sylvanite.Witness.Pop1
import Sylvanite.Witness.ClientFinal
/-!
The server-side attackers meet the resource predicates of the claims, with one key and few calls,
and at these counts the bounds are small once the assumption terms are zero.
-/
open ENNReal
namespace Sylvanite.Witness.Counts
open Final Final.Model Final.Scheme Bridge
open Sylvanite.Comp hiding pure

/-- One key, `h` hash calls, `e` requests, `v` direct evaluations and `s` honest sessions. -/
abbrev few (h e v s : ℕ) : Count := ⟨h, 1, 0, e, v, 0, s, 0, 0, 0, 0⟩

section generic
variable {Q : Type} {R : Q → Type} {Leak α : Type} {M : Model Q R} (S : Scheme Q R Leak)

/-- `A` calls `key` once, `eval` at most `e` times and `value` at most `v` times. -/
def Does (A : M.Adv Srv (Srv.Ans Leak) α) (e v : ℕ) : Prop :=
  ∀ (w : Srv → ℕ) b c, (∀ t r, w (.eval 0 t r) ≤ b) → (∀ i t x, w (.value i t x) ≤ c) →
    Calls A w (w (.key none) + e * b + v * c)

theorem does_client (t t' xss k) : Does (Omu.client S M t t' xss k) xss.length 0 :=
  fun w _ _ h _ => by simpa using Omu.client_calls w h t t' xss k

theorem does_solver (t x) : Does (Omu.solver S M t x) 0 0 :=
  fun w _ _ _ _ => by simpa using Omu.solver_calls w t x

theorem does_prober (t rs F xs) : Does (Prober.prober S M t rs F xs) rs.length 0 := by
  intro w b _ h _
  refine (Cost.ask _).bind' (m := rs.length * b) (fun ⟨_, o⟩ => ?_) (by simp)
  rcases o with _ | ⟨pk, ref⟩; · exact .pure _ _
  refine Cost.bind' (n := rs.length * b) (m := 0)
    (Prober.each_cost (fun r => ((Cost.ask (Sum.inr (Srv.eval 0 t r))).map _).mono (h t r)) rs)
    (fun _ => ?_) (by simp)
  exact (Omu.calls_alone ..).bind' (m := 0) (fun _ => .pure _ _) le_rfl

theorem does_offline (g : Bytes → Bytes → Comp Q R (Option Bytes)) :
    Does (offline (M := M) (Leak := Leak) g) 0 0 := by
  intro w _ _ _ _
  refine (Cost.ask _).bind' (m := 0) (fun ⟨_, o⟩ => ?_) (by simp)
  cases o; exacts [.pure _ _, Omu.calls_alone ..]

theorem does_viaTag {τ} (t) (start : Bytes → Bytes → Comp Q R (Option (Bytes × τ))) (fin) :
    Does (viaTag (M := M) (Leak := Leak) t start fin) 1 0 := by
  intro w b _ h _
  refine (Cost.ask _).bind' (m := b) (fun ⟨_, o⟩ => ?_) (by simp)
  cases o; · exact .pure _ _
  refine (Omu.calls_alone ..).bind' (m := b) (fun o => ?_) (by simp)
  cases o; · exact .pure _ _
  refine ((Cost.ask (Sum.inr (Srv.eval 0 t _))).mono (h ..)).bind' (m := 0) (fun ⟨_, o⟩ => ?_) le_rfl
  cases o; exacts [.pure _ _, Omu.calls_alone ..]

theorem Does.thenValue {c : M.Adv Srv (Srv.Ans Leak) (Option Bytes)} {e v} (h : Does c e v) (p) :
    Does (predict c p) e (v + 1) := fun w b c h1 h2 =>
  (h w b c h1 h2).bind' (m := c)
    (fun _ => ((Cost.ask (Sum.inr (Srv.value p.1 p.2.1 p.2.2))).mono (h2 ..)).bind' (m := 0) (fun _ => .pure _ _) le_rfl)
    (by rw [Nat.succ_mul]; omega)

theorem hashes_predict {c : M.Adv Srv (Srv.Ans Leak) (Option Bytes)} {n} (h : Model.Hashes c n) (p) :
    Model.Hashes (predict c p) n :=
  h.bind' (m := 0) (fun _ => (Cost.ask _).bind' (m := 0) (fun _ => .pure _ _) le_rfl) le_rfl

theorem hashes_offline {g : Bytes → Bytes → Comp Q R (Option Bytes)} {n}
    (h : ∀ pk ref, (g pk ref).QBound n) : Model.Hashes (offline (M := M) (Leak := Leak) g) n := by
  refine (Cost.ask _).bind' (m := n) (fun ⟨_, o⟩ => ?_) (by simp)
  cases o; exacts [.pure _ _, Omu.cost_alone (h ..)]

theorem hashes_viaTag {τ} (t) {start : Bytes → Bytes → Comp Q R (Option (Bytes × τ))} {fin} {a b}
    (h : ∀ pk ref, (start pk ref).QBound a) (h' : ∀ st r, (fin st r).QBound b) :
    Model.Hashes (viaTag (M := M) (Leak := Leak) t start fin) (a + b) := by
  refine (Cost.ask _).bind' (m := a + b) (fun ⟨_, o⟩ => ?_) (by simp)
  cases o; · exact .pure _ _
  refine (Omu.cost_alone (h ..)).bind fun o => ?_
  cases o; · exact .pure _ _
  refine (Cost.ask _).bind' (m := b) (fun ⟨_, o⟩ => ?_) (by simp)
  cases o; exacts [.pure _ _, Omu.cost_alone (h' ..)]

theorem hashes_solver {n} (h : ∀ pk r t x, (S.fn pk r t x).QBound n) (t x) :
    Model.Hashes (Omu.solver S M t x) n := by
  refine (Cost.ask _).bind' (m := n) (fun ⟨_, o⟩ => ?_) (by simp)
  rcases o with _ | ⟨pk, ref⟩; · exact .pure _ _
  exact (Omu.cost_alone (h ..)).bind' (m := 0) (fun _ => .pure _ _) le_rfl

/-- Bounds on the hash calls of a client. -/
structure Client (a b f : ℕ) : Prop where
  validate : ∀ pk r, (S.validate pk r).QBound a
  blind : ∀ ck t xs, (S.blind ck t xs).QBound b
  finalize : ∀ st r, (S.finalize st r).QBound f

variable {S} {a b f : ℕ} (h : Client S a b f)
include h

theorem Client.start (t xs pk ref) : (clientStart S t xs pk ref).QBound (a + b) := by
  refine (h.validate ..).bind fun ⟨_, o⟩ => ?_
  cases o; exacts [.pure _ _, (h.blind ..).map _]

theorem Client.reqOfCost (pk ref t xs) : (Pop1.reqOf S pk ref t xs).QBound (a + b) := by
  refine (h.validate ..).bind fun ⟨_, o⟩ => ?_
  cases o; exacts [.pure _ _, (h.blind ..).map _]

theorem Client.requestsCost (pk ref t l) : (requests S pk ref t l).QBound (l.length * (a + b)) := by
  induction l with
  | nil => exact .pure _ _
  | cons x l ih =>
    refine Cost.bind' (n := a + b) ?_ (fun _ => ih.map _) (by simp [Nat.succ_mul]; omega)
    refine (h.validate ..).bind fun ⟨_, o⟩ => ?_
    cases o; exacts [.pure _ _, (h.blind ..).map _]

theorem Client.watcherHashes (D t l) : Model.Hashes (watcher (M := M) S D t l) (l.length * (a + b)) := by
  refine (Cost.ask _).bind' (m := l.length * (a + b)) (fun ⟨_, o⟩ => ?_) (by simp)
  cases o; · exact .pure _ _
  refine (Cost.ask _).bind' (m := l.length * (a + b)) (fun _ => ?_) (by simp)
  refine (Cost.ask _).bind' (m := l.length * (a + b)) (fun _ => ?_) (by simp)
  exact (Omu.cost_alone (h.requestsCost ..)).map _

omit h in
theorem cost_stuck {w : Q → ℕ} {c : Comp Q R α} {n} (h : c.Cost w n) : (stuck c).Cost w n := by
  induction h with
  | pure a n => exact .pure _ _
  | query q k n _ ih => exact .query _ _ _ ih
  | sample p k n _ ih => exact ih _

theorem Client.stuckClient : Client (stuckRnd S) a b f :=
  ⟨h.validate, fun _ _ _ => cost_stuck (h.blind ..), h.finalize⟩

omit h in
theorem ownAll_cost {v : (M.E ⊕ Q) ⊕ Pw → ℕ} {e : ℕ}
    (ha : ∀ pk r, (alone (RG := Pw.Ans Leak) (hon (M := M) (S.validate pk r))).Cost v a)
    (hb : ∀ ck t xs, (alone (RG := Pw.Ans Leak) (hon (M := M) (S.blind ck t xs))).Cost v b)
    (hf : ∀ st r, (alone (RG := Pw.Ans Leak) (hon (M := M) (S.finalize st r))).Cost v f)
    (he : ∀ t r, v (.inr (.srv (.eval 0 t r))) ≤ e) (pk ref t l) :
    (ownAll (M := M) S pk ref t l).Cost v (l.length * (a + (b + (e + f)))) := by
  induction l with
  | nil => exact .pure _ _
  | cons xs l ih =>
    refine Cost.bind' (n := a + (b + (e + f))) ?_ (fun _ => ih.map _) (by simp [Nat.succ_mul]; omega)
    refine (ha ..).bind fun ⟨_, o⟩ => ?_
    cases o; · exact .pure _ _
    refine (hb ..).bind fun ⟨_, o⟩ => ?_
    rcases o with _ | ⟨req, st⟩; · exact .pure _ _
    refine ((Cost.ask _).mono (he t req)).bind fun ⟨_, o⟩ => ?_
    cases o; exacts [.pure _ _, (hf ..).map _]

omit h in
theorem guesser_cost {v : (M.E ⊕ Q) ⊕ Pw → ℕ} {e : ℕ}
    (ha : ∀ pk r, (alone (RG := Pw.Ans Leak) (hon (M := M) (S.validate pk r))).Cost v a)
    (hb : ∀ ck t xs, (alone (RG := Pw.Ans Leak) (hon (M := M) (S.blind ck t xs))).Cost v b)
    (hf : ∀ st r, (alone (RG := Pw.Ans Leak) (hon (M := M) (S.finalize st r))).Cost v f)
    (he : ∀ t r, v (.inr (.srv (.eval 0 t r))) ≤ e) (D t l) :
    (guesser (M := M) S D t l).Cost v (v (.inr (.srv (.key none))) + (v (.inr (.enrol D)) +
      (v (.inr (.steal 0 t)) + l.length * (a + (b + (e + f)))))) := by
  refine (Cost.ask _).bind fun ⟨_, o⟩ => ?_
  cases o; · exact .pure _ _
  exact (Cost.ask _).bind fun _ => (Cost.ask _).bind fun _ => (ownAll_cost ha hb hf he ..).map _

omit h in
theorem watcher_calls (w : Pw → ℕ) (D t l) : Calls (watcher (M := M) S D t l) w
    (w (.srv (.key none)) + (w (.enrol D) + w (.watch 0 t))) := by
  refine (Cost.ask _).bind fun ⟨_, o⟩ => ?_
  cases o; · exact .pure _ _
  exact (Cost.ask _).bind fun _ =>
    (Cost.ask _).bind' (m := 0) (fun _ => (Omu.calls_alone ..).map _) le_rfl
end generic

/-! ### The predicates of the claims -/

section within
variable {Leak α : Type} {S : Scheme Bytes (RB Bytes Block) Leak}

theorem Does.atServers {A : Rom.Adv Srv (Srv.Ans Leak) α} {e v h h'} (d : Does A e v)
    (hh : Model.Hashes A h) (hl : h ≤ h') : AtServers A (few h' e v 0) where
  hash := hh.mono hl
  key := (d _ 0 0 (fun _ _ => le_rfl) fun _ _ _ => le_rfl).mono (by simp [Srv.wKey])
  upkeep := (d _ 0 0 (fun _ _ => le_rfl) fun _ _ _ => le_rfl).mono (by simp [Srv.wUpkeep])
  eval := (d _ 1 0 (fun _ _ => le_rfl) fun _ _ _ => le_rfl).mono (by simp [Srv.wEval])
  value := (d _ 0 1 (fun _ _ => le_rfl) fun _ _ _ => le_rfl).mono (by simp [Srv.wValue])
  check := (d _ 0 0 (fun _ _ => le_rfl) fun _ _ _ => le_rfl).mono (by simp [Srv.wCheck])
  session := (d _ 0 0 (fun _ _ => le_rfl) fun _ _ _ => le_rfl).mono (by simp [Srv.wSession])
  close := (d _ 0 0 (fun _ _ => le_rfl) fun _ _ _ => le_rfl).mono (by simp [Srv.wFinish])
  load := (d _ 0 0 (fun _ _ => le_rfl) fun _ _ _ => le_rfl).mono (by simp)
  start := (d _ 0 0 (fun _ _ => le_rfl) fun _ _ _ => le_rfl).mono (by simp)
  finish := (d _ 0 0 (fun _ _ => le_rfl) fun _ _ _ => le_rfl).mono (by simp)

theorem within_looker {t x₀ x₁ test n} (h : ∀ pk ref r, (test pk ref r).QBound n) :
    Within (Pop1.looker (M := Rom) (Leak := Leak) t x₀ x₁ test) Pop1.calls (fun _ => []) (few n 0 0 2) :=
  ⟨Pop1.looker_hashes h, Pop1.looker_calls _, Pop1.looker_calls _, Pop1.looker_calls _,
    Pop1.looker_calls _, Pop1.looker_calls _, Pop1.looker_calls _, Pop1.looker_calls _,
    Pop1.looker_calls _, Pop1.looker_calls _, Pop1.looker_calls _⟩

variable {a b f : ℕ} (h : Client S a b f)
include h

theorem Client.within_watcher (D t l) :
    Within (watcher (M := Rom) S D t l) Pw.srvCalls Pw.cliCalls (few (l.length * (a + b)) 0 0 1) :=
  ⟨h.watcherHashes .., watcher_calls .., watcher_calls .., watcher_calls .., watcher_calls ..,
    watcher_calls .., watcher_calls .., watcher_calls .., watcher_calls .., watcher_calls ..,
    watcher_calls ..⟩

theorem Client.within_guesser (D t l) : Within (guesser (M := Rom) S D t l) Pw.srvCalls Pw.cliCalls
    (few (l.length * (a + (b + f))) l.length 1 0) := by
  have k := fun (w : Pw → ℕ) e he => guesser_cost (M := Rom) (S := S) (v := Sum.elim (fun _ => 0) w)
    (e := e) (fun _ _ => Omu.calls_alone ..) (fun _ _ _ => Omu.calls_alone ..)
    (fun _ _ => Omu.calls_alone ..) he D t l
  refine ⟨(guesser_cost (e := 0) (fun _ _ => Omu.cost_alone (h.validate ..))
      (fun _ _ _ => Omu.cost_alone (h.blind ..)) (fun _ _ => Omu.cost_alone (h.finalize ..))
      (fun _ _ => le_rfl) D t l).mono (by simp),
    (k _ 0 fun _ _ => le_rfl).mono ?_, (k _ 0 fun _ _ => le_rfl).mono ?_,
    (k _ 1 fun _ _ => le_rfl).mono ?_, (k _ 0 fun _ _ => le_rfl).mono ?_,
    (k _ 0 fun _ _ => le_rfl).mono ?_, (k _ 0 fun _ _ => le_rfl).mono ?_,
    (k _ 0 fun _ _ => le_rfl).mono ?_, (k _ 0 fun _ _ => le_rfl).mono ?_,
    (k _ 0 fun _ _ => le_rfl).mono ?_, (k _ 0 fun _ _ => le_rfl).mono ?_⟩ <;>
  simp [Pw.srvCalls, Pw.cliCalls, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck,
    Srv.wSession, Srv.wFinish]
end within

/-! ### Sylvanite on strings -/

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N)

/-- What the counts need of a suite. -/
structure Ready (k : Numbers) : Prop where
  card : ∀ q, Fintype.card (T.β.I q) ≤ 2 ^ 32
  costs : ∃ cF ≤ 32, T.sch.Costs T.sim (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF 3
  main : 0 < P.nMain ∧ P.nMain ≤ 31
  loss : k.K ≤ 35
  bits : 90 ≤ k.b

variable {T} {k : Numbers} (h : Ready T k)
include h

theorem Ready.lower {α n} {c : Comp (TQ C N) (TR C N) α} (hc : c.QBound n) :
    (c.subst T.β.lower).QBound (2 ^ 32 * n) := by
  refine Cost.subst (fun q => ?_) (hc.smul _)
  rcases q with b | q
  · exact (Cost.ask _).mono (by norm_num)
  · exact (read_cost T.β q).mono (by simpa using h.card q)

theorem Ready.client : Client (Live.spec T) (2 ^ 41) (2 ^ 70) (2 ^ 37) := by
  obtain ⟨cF, hF, c⟩ := h.costs
  exact ⟨fun _ _ => h.lower (c.validate ..), fun _ _ _ => h.lower (c.blind ..),
    fun _ _ => (h.lower (c.finalize ..)).mono (by omega)⟩

theorem Ready.fn (pk r t x) : ((Live.spec T).fn pk r t x).QBound (2 ^ 42) := by
  obtain ⟨cF, hF, c⟩ := h.costs
  exact (h.lower (c.fn ..)).mono (by norm_num)

omit h in
theorem work_le {h e v s : ℕ} (h1 : h ≤ 2 ^ 78) (h2 : e ≤ 2 ^ 22) (h3 : v ≤ 1) (h4 : s ≤ 2) :
    (few h e v s).work + 16 * (few h e v s).hash ≤ 2 ^ 84 := by
  simp only [Count.work]; omega

set_option exponentiation.threshold 500 in
theorem Ready.client_le {q} (hq : q ≤ 2) : k.client q (2 ^ 84) ≤ 1 / 2 ^ 88 := by
  refine le_trans (b := ((2 : ℕ) / 2 ^ 90 + 4 * (2 ^ 84 : ℕ) / 2 ^ num(level) +
    (2 ^ 84 : ℕ) ^ 2 / 2 ^ num(digestBits - 8) : ℝ≥0∞)) ?_ ?_
  · have := h.bits
    unfold Numbers.client; gcongr; norm_num
  · rw [← toReal_le_toReal (by finiteness) (by finiteness)]
    repeat rw [toReal_add (by finiteness) (by finiteness)]
    simp; norm_num

set_option exponentiation.threshold 500 in
theorem Ready.server_le {Z : Suite} [Nonempty (Fin Z.P.m)] (c : Z.Setup) :
    k.server c 1 (2 ^ 84) ≤ k.K * assumed c + 1 / 2 ^ 100 := by
  have := h.loss
  simp only [Numbers.server, Nat.cast_one, one_mul, mul_add, add_assoc]
  gcongr
  refine le_trans (b := (35 * ((2 ^ 84 : ℕ) / 2 ^ num(level)) +
    ((2 ^ 84 : ℕ) ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 200) : ℝ≥0∞)) (by gcongr) ?_
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]
  repeat rw [toReal_add (by finiteness) (by finiteness)]
  simp; norm_num

/-- All the terms of a server-side bound, at these counts. -/
theorem Ready.all_le {Z : Suite} [Nonempty (Fin Z.P.m)] (c : Z.Setup) {q q'} (hq : q ≤ 2) (hq' : q' ≤ 2) :
    k.server c 1 (2 ^ 84) + k.client q (2 ^ 84) + k.client q' (2 ^ 84) ≤ k.K * assumed c + 1 / 2 ^ 80 := by
  refine (add_le_add (add_le_add (h.server_le c) (h.client_le hq)) (h.client_le hq')).trans ?_
  simp only [add_assoc]; gcongr
  rw [← toReal_le_toReal (by finiteness) (by finiteness)]
  repeat rw [toReal_add (by finiteness) (by finiteness)]
  simp; norm_num

end Sylvanite.Witness.Counts
