import Moulin.Proof.Gauss.Share.SplitBase
import MoulinUnaided.Proof.Box.Base
import MoulinUnaided.Proof.Signer.G.TopCalls
open Common.Hop
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Common.Hop (Tools Apart logger)
open Common (Gains Sends)
open Shared.Gauss.Share (leaves_logger calls_lower mass_dig)
open Common.Hop.Tools (collide_le)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def Clash (s : State G) (key : StoredShare) (m mu : Bytes) : Prop := Unsigned s key m mu ∧ ¬ Unmet s key m mu
def clash : Claim → State G → X Bool
  | .forged no m σ, s => verdict Clash (.forged no m σ) s
  | .found .., _ => pure false
theorem verdict_le (O : Table) (o : Claim) (s : State G) : fixed O (verdict Unsigned o s) true ≤
    fixed O (verdict Unmet o s) true + fixed O (clash o s) true := by
  cases o with
  | found no k => exact le_self_add
  | forged no m σ =>
    simp only [clash, verdict]
    cases s.stored[no]? with
    | none => exact le_self_add
    | some x =>
      simp only [Option.elim, fixed_bind, fixed_call, PMF.pure_bind, fixed_digest, fixed_pure, bind_true, ← mean_add]
      refine mean_mono _ fun ok _ => ?_
      by_cases a : Unmet s x.2 m (O.mu (x.2.pk (O (.a x.2.rho))) m) <;>
        by_cases b : Unsigned s x.2 m (O.mu (x.2.pk (O (.a x.2.rho))) m) <;> by_cases ok <;> simp [Clash, *]
theorem split (T : Tools) (A : Attacker G Claim) :
    (game (verdict Unsigned)).chance A ≤ (game (verdict Unmet)).chance A + (game clash).chance A := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have := (T.fixes _ _ _ _ _ _ _ Ora.law (pure ((), State.init)) answer (verdict Unsigned) A).2.2
    (play (pure ((), .init)) answer (verdict Unsigned) A) (play (pure ((), .init)) answer (verdict Unmet) A)
    (play (pure ((), .init)) answer clash A) 1 0 ENNReal.one_ne_top ENNReal.zero_ne_top fun O => by
      simp only [play, pure_bind, fixed_run, one_mul, add_zero, Hop.val, ← mean_add]
      exact mean_mono _ fun r _ => verdict_le O r.1 r.2
  simpa only [game, chance_on, ENNReal.toReal_one, one_mul, ENNReal.toReal_zero, add_zero] using this

def watched : Ora → Bool | .h _ => true | _ => false
def mark : (z : Ora) → z.Ans → Bytes | .h _, o => take 64 o | _, _ => []
def Logged (s : State G) (L : Hop.Seen Ora.Ans) : Prop :=
  ∀ a ∈ s.requests, ∃ tr o, tr.length = 64 ∧ ⟨.h (tr ++ a.m), o⟩ ∈ L ∧ a.mu = take 64 o
def Older (s s' : State G) : Prop := ∀ a ∈ s'.requests, ∃ b ∈ s.requests, a.m = b.m ∧ a.mu = b.mu
theorem older_of {s s' : State G} (h : s'.requests = s.requests) : Older s s' := fun a ha => ⟨a, h ▸ ha, rfl, rfl⟩
theorem older_set {s s' : State G} {c : ℕ} {a b : Request G} (ha : s.requests[c]? = some a) (h : s'.requests = s.requests.set c b)
    (e : b.m = a.m ∧ b.mu = a.mu) : Older s s' := fun x hx => by
  rcases List.mem_or_eq_of_mem_set (h ▸ hx) with hx | rfl
  exacts [⟨x, hx, rfl, rfl⟩, ⟨a, List.mem_of_getElem? ha, e⟩]
theorem Logged.older {s s' : State G} {L L'} (h : Logged s L) (o : Older s s') (l : L ⊆ L') : Logged s' L' := fun a ha =>
  let ⟨b, hb, e, e'⟩ := o a ha; let ⟨tr, x, p, q, r⟩ := h b hb; ⟨tr, x, p, e ▸ l q, e'.trans r⟩
abbrev Steps (P : State G → Prop) (p : X (Option (Msg × State G))) : Prop := Leaves (fun o => ∀ x ∈ o, P x.2) p
theorem steps_none {P : State G → Prop} : Steps P (pure none) := nofun
theorem steps_if {P : State G → Prop} {e : Prop} [Decidable e] {x : Msg × State G} (h : P x.2) :
    Steps P (pure (if e then some x else none)) := by split_ifs; exacts [by rintro _ ⟨⟩; exact h, nofun]
theorem steps_some {P : State G → Prop} {x : Msg × State G} (h : P x.2) : Steps P (pure (some x)) := by rintro _ ⟨⟩; exact h
theorem after_older (s : State G) (r j u L y yq k) : Steps (Older s) (s.after r j u L y yq k) := by
  cases k with
  | rho => exact fun _ _ => steps_some (older_of rfl)
  | weights => exact fun _ => steps_some (older_of rfl)
  | serve => exact steps_some (older_of rfl)
  | _ => exact steps_if (older_of rfl)
theorem tried_keeps {s : State G} {P : State G → Prop} (h : P s) {p} (hp : Steps P p) : Leaves (P ·.2) (s.tried p) :=
  leaves_bind hp fun | none, _ => h | some x, e => e x rfl
theorem inRun_keeps {s : State G} {P : State G → Prop} (h : P s) {r f} (hf : ∀ u, Steps P (f u)) : Leaves (P ·.2) (s.inRun r f) := by
  refine tried_keeps h ?_
  cases s.runs[r]?; exacts [steps_none, hf _]
theorem inWave_older {s : State G} {c f} (hf : ∀ u a, s.requests[c]? = some a → Steps (Older s) (f u a)) :
    Leaves (Older s ·.2) (s.inRequest c f) := by
  unfold State.inRequest
  cases e : s.requests[c]?; exacts [older_of rfl, inRun_keeps (older_of rfl) fun u => hf u _ e]
theorem answer_older (x : Call G) (s : State G) (hx : ∀ r j ts m, x ≠ .net r j (.request ts m)) : Leaves (Older s ·.2) (answer x s) := by
  cases x with
  | ora z => exact fun _ => older_of rfl
  | toss ρ v => simp only [answer, State.toss]; split_ifs; exacts [fun _ => older_of rfl, older_of rfl]
  | look => exact older_of rfl
  | keygen N => simp only [answer]; split; exacts [fun _ _ => older_of rfl, older_of rfl]
  | batch P key nb x => simp only [answer]; split; exacts [fun _ _ _ _ => older_of rfl, older_of rfl]
  | reshare P key N => simp only [answer]; split; exacts [fun _ _ _ => older_of rfl, older_of rfl]
  | net r j x =>
    refine inRun_keeps (older_of rfl) fun u => ?_
    unfold State.step
    dsimp only
    split <;> first | exact steps_none | exact steps_some (older_of rfl) | exact steps_if (older_of rfl) | skip
    · split_ifs; exacts [after_older .., steps_none]
    · exact (hx _ _ _ _ rfl).elim
  | relay r j L =>
    refine inRun_keeps (older_of rfl) fun u => ?_
    unfold State.follow
    split <;> first | exact steps_none | exact steps_if (older_of rfl) | skip
    split_ifs; exacts [fun _ => steps_some (older_of rfl), steps_none]
  | turn c x =>
    refine inWave_older fun u a e => ?_
    unfold State.turn
    dsimp only
    split <;> first | exact steps_none | exact steps_some (older_set e rfl ⟨rfl, rfl⟩) | skip
    refine leaves_bind (leaves_true _) fun _ _ => ?_
    split_ifs <;> exact steps_some (older_set e rfl ⟨rfl, rfl⟩)
  | unpad c =>
    refine inWave_older fun u a e => ?_
    unfold State.unpad
    split <;> first | exact steps_none | exact steps_if (older_set e rfl ⟨rfl, rfl⟩)
theorem step_logged (x : Call G) (s : State G) (L) (h : Logged s L) :
    Leaves (fun r => Logged r.1.2 r.2) ((answer x s).serve (logger watched) L) := by
  by_cases hx : ∀ r j ts m, x ≠ .net r j (.request ts m)
  · exact leaves_imp (leaves_logger watched (answer_older x s hx) L) fun r e => h.older e.1 e.2
  push Not at hx
  obtain ⟨r, j, ts, m, rfl⟩ := hx
  simp only [answer, State.inRun, State.tried]
  cases s.runs[r]? with
  | none => exact h
  | some u =>
    simp only [Option.elim, State.step]
    split <;> try contradiction
    · rename_i e _ _
      cases e
      unfold State.begin
      dsimp only
      split_ifs
      all_goals first | exact h | skip
      all_goals
        intro o o' a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact h.older (older_of rfl) (fun _ e => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)) a ha
        · cases List.mem_singleton.1 ha
          refine ⟨take 64 o, o', length_take64 o, List.mem_cons_self, ?_⟩
          dsimp only
    · exact h
theorem last_logged (o : Claim) (s : State G) (L) (h : Logged s L) :
    Leaves (fun r => r.1 → ¬ Apart mark r.2) ((clash o s).serve (logger watched) L) := by
  cases o with
  | found no k => exact nofun
  | forged no m σ =>
    simp only [clash, verdict]
    cases s.stored[no]? with
    | none => exact nofun
    | some x =>
      simp only [Option.elim, serve_bind]
      refine leaves_bind (leaves_logger watched (leaves_true _) L) fun A hA => leaves_bind
        (leaves_logger watched (leaves_true _) A.2) fun ok hok o o' e ap => ?_
      obtain ⟨-, un, met⟩ := of_decide_eq_true e
      simp only [Unmet, not_forall, not_not] at met
      obtain ⟨a, ha, sg, eq⟩ := met
      obtain ⟨tr, y, len, mem, e'⟩ := h a ha
      have := ap ⟨.h (tr ++ a.m), y⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hok.2 (hA.2 mem))))
        ⟨.h (take 64 o ++ m), o'⟩ List.mem_cons_self (e'.symm.trans eq)
      exact un a ha sg (List.append_inj (Ora.h.inj this) (len.trans (length_take64 o).symm)).2
theorem take_mass (d : Bytes) : (unif Out).toOuterMeasure {o | take 64 o = d} ≤ .ofReal (1 / 2 ^ 512) := by
  let f : Out →+ Dig := ⟨⟨fun o i => o (i.castLE (by decide)), rfl⟩, fun _ _ => rfl⟩
  have onto : Surjective f := fun y => ⟨fun i => if h : i.val < 64 then y ⟨i, h⟩ else 0, funext fun i => dif_pos i.2⟩
  refine le_trans (PMF.toOuterMeasure_mono _ fun o h => ?_)
    (mass_dig (unif Out) f (ext_mean fun g => (avg_map ..).trans (mean_unif_onto f onto g)) fun i => d.getD i 0)
  funext i
  have l : i.val < (take 64 o).length := by rw [length_take64]; exact i.2
  rw [← h.1, List.getD_eq_getElem _ _ l]
  simp only [take, List.getElem_take, List.getElem_ofFn]
  rfl
theorem clash_le (T : Tools) (A : Attacker G Claim) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOra A) (hM : Sends Call.isOra A M) :
    (game clash).chance A ≤ v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  refine Tools.collide_le Ora.law _ _ A watched T Call.isOra clash mark Logged (fun _ h => nomatch h) (fun x s L o h => ?_)
    (fun x s L _ => step_logged x s L) last_logged v 1 _ _ (by positivity) (fun x s o => ?_) hv (fun z z' y a b _ => ?_)
    ((T.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 (fun _ => True) 1024 ⟨fun _ => trivial, fun x s _ _ =>
      Moulin.Proof.Chain.spends_any (calls_lower _ (calls_answer ..)), fun o s _ => calls_lower _ ?_⟩)
  · cases x <;> first | exact fun _ => h | cases o
  · cases x <;> first | exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | cases o
  · cases z <;> first | exact take_mass _ | cases a
  · cases o; exacts [calls_verdict Clash (.forged ..) s, trivial]
end MoulinUnaided.Box
