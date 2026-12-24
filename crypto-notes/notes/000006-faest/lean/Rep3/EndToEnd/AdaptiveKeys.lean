import Rep3.Spec.AdaptiveGame
import Rep3.EndToEnd.KeysLazy
/-! One table of keys against two, and what the honest parties do once all keys are fixed. -/
namespace Faest.Rep3.E2E.Adaptive
open Prog hiding pure bind
open Keys (Mean patch)
variable {N α β σ : Type} {n : Nat} {S : Sig}

def mix (P : N → Bool) (a b : N → BitVec n) : N → BitVec n := fun x => if P x then a x else b x

theorem mean_over (L : List N) {Φ : (N → BitVec n) → (N → BitVec n) → Rat} {r} (h : ∀ a, Mean (Φ a) (r a)) :
    Mean (fun b => Keys.over L fun a => Φ a b) (Keys.over L r) := by
  induction L generalizing Φ r with
  | nil => exact h _
  | cons x L ih => exact .average fun v => ih (Φ := fun a => Φ (upd a x v)) fun _ => h _

theorem over_mix (P : N → Bool) (L L' : List N) (Ψ : (N → BitVec n) → Rat) :
    (Keys.over L' fun b => Keys.over L fun a => Ψ (mix P a b)) = Keys.over (L'.filter (!P ·) ++ L.filter P) Ψ := by
  have l (a b : N → BitVec n) (x v) : mix P (upd a x v) b = if P x then upd (mix P a b) x v else mix P a b := by
    funext y; split <;> simp only [mix, upd] <;> grind
  have r (a b : N → BitVec n) (x v) : mix P a (upd b x v) = if P x then mix P a b else upd (mix P a b) x v := by
    funext y; split <;> simp only [mix, upd] <;> grind
  induction L' generalizing Ψ with
  | nil =>
    simp only [Keys.over, List.filter_nil, List.nil_append]
    induction L generalizing Ψ with
    | nil => exact congrArg Ψ (funext fun _ => ite_self _)
    | cons x L ih => cases e : P x <;> simp only [Keys.over, List.filter_cons, l, e, Bool.false_eq_true, ite_true, ite_false, ← ih, avg_const]
  | cons x L' ih =>
    cases e : P x <;> simp only [Keys.over, List.filter_cons, r, e, Bool.false_eq_true, ite_true, ite_false, ← ih, avg_const,
      Bool.not_true, Bool.not_false, List.cons_append]

theorem mean_mix (P : N → Bool) {Ψ r : (N → BitVec n) → Rat} {Φ : (N → BitVec n) → (N → BitVec n) → Rat} {x y}
    (hx : Mean Ψ x) (hy : Mean r y) (h : ∀ a, Mean (Φ a) (r a)) (le : ∀ a b, Ψ (mix P a b) ≤ Φ a b) : x ≤ y := by
  obtain ⟨L, hx⟩ := hx
  obtain ⟨L₁, hy⟩ := hy
  obtain ⟨L₂, h⟩ := mean_over (L ++ L₁) h
  rw [← hy (L ++ L₁) (by simp), ← h (L ++ L₂) (by simp),
    ← hx ((L ++ L₂).filter (!P ·) ++ (L ++ L₁).filter P) fun z hz => by cases e : P z <;> simp [hz, e], ← over_mix]
  exact Keys.over_mono _ fun b => Keys.over_mono _ fun a => le a b

def pin {C : Ctx} (κ : KeyFn C) : (q : (Keyed C S).Q) → Prog S ((Keyed C S).R q)
  | .inl q => ask q
  | .inr name => .pure (κ name)

theorem mean_drawKeys {C : Ctx} (h : Handler S Sig.empty σ) (f : α → σ → Rat) (p : Prog (Keyed C S) α) (c s) :
    Mean (fun κ : KeyFn C => ((p.lift (pin (patch c κ))).simulate h s).expect fun r => f r.1 r.2)
      (((p.simulate (drawKeys C S) c).simulate h s).expect fun r => f r.1.1 r.2) := by
  induction p generalizing c s with
  | pure a => exact .const (f a s)
  | unif m k ih => simp only [lift_unif, simulate_unif, expect_unif]; exact .average fun i => ih i c s
  | query q k ih =>
    cases q with
    | inl m =>
      simp only [lift_query, simulate_query, pin, drawKeys, ask, query_bind, pure_eq, pure_bind', expect_bind]
      exact .expected _ fun r => ih r.1 c r.2
    | inr x =>
      simp only [lift_query, simulate_query, pin, drawKeys, pure_bind', simulate_bind, Keys.lazily_simulate, expect_bind, expect_pure]
      exact Mean.lazy (fun v κ => (((k v).lift (pin κ)).simulate h s).expect fun r => f r.1 r.2) x c fun v c => ih v c s

/-! ## The parties, in closed form -/
variable (D : Scenario) (κ : KeyFn D.C) (c : Option Party) (owner : Option (Owner D.C))

def coinsAt (pk : PK D.C.P) (ses : Session) (i : Party) : (trio D.C).Coins :=
  D.prf.coins (κ (D.seedLabel (ses.sid D.C), [i])) (withHash D.H (D.C.label pk), ses.sid D.C, i)

def held (mem : Memory D.C) (i : Party) : Option (Holding D.C) := (D.corrupting c).holding owner mem i
def readyAt (mem : Memory D.C) (ses : Session) (i : Party) : Option (PK D.C.P × D.C.Ch2) := (D.corrupting c).ready owner mem ses i

/-- The `pk` and the input with which a party would join. -/
def offer (mem : Memory D.C) (i : Party) : Job → Option (PK D.C.P × Bits)
  | .keyGen => if c = some i ∨ owner.isSome then none else some (⟨0, 0⟩, [])
  | .presign b nonce => (held D c owner mem i).map fun h =>
    (h.1, signerInput b i h.2 ((if i ∈ b.signers then List.range b.size else []).map fun j => coinsAt D κ h.1 ⟨b, nonce, j⟩ i))

def allowed (l : List (Batch × Bits)) (i : Party) : Job → Option (List (Batch × Bits))
  | .keyGen => some l
  | .presign b nonce => D.starting l b nonce i

def pairName (ses : Session) (i j : Party) : Static.KeyName (trio D.C) :=
  (D.pairLabel (ses.sid D.C), [((trio D.C).pair i j).1, ((trio D.C).pair i j).2])

def answer1 (mem : Memory D.C) (ses : Session) (i : Party) (Q : (trio D.C).Quorum) (msg : Bits) (key : (trio D.C).Seed) :
    Option (List D.C.K × (trio D.C).Request) :=
  (readyAt D c owner mem ses i).bind fun x => if ¬ Q[i] ∨ ¬ (trio D.C).isQuorum (ses.sid D.C) Q then none else
    let r : (trio D.C).Request := ⟨ses.sid D.C, Q, withHash D.H (D.C.digest x.1 msg)⟩
    some (wordPart ses.batch ((trio D.C).round1 (coinsAt D κ x.1 ses i) i Q r.mu ((((trio D.C).members Q).filter (· ≠ i)).map fun j =>
      D.prf.mask (if c = some j then key else κ (pairName D ses i j)) (withHash D.H (D.C.label x.1), r, (trio D.C).pair i j))), r)

def answer2 (mem : Memory D.C) (ses : Session) (i : Party) (msg : Bits) (a : Vector D.C.K 7) (m : D.C.K) : (trio D.C).Reply :=
  (readyAt D c owner mem ses i).elim .refused fun x =>
    if m ≠ (trio D.C).mac (coinsAt D κ x.1 ses i) a (withHash D.H (D.C.digest x.1 msg)) then .badMac else
    (withHash D.H (D.C.challenge x.2 a (withHash D.H (D.C.digest x.1 msg)))).elim .noCounter fun ch =>
      .pads ch ((ses.batch.code D.C).release ch.1 (coinsAt D κ x.1 ses i).pad)

def moved {C : Ctx} (mem : Memory C) (l : List (Batch × Bits)) (job : Job) (v : View Result) : Memory C :=
  { mem with started := l, output := update mem.output job (outputs v) }

def closed (box : Move D.C → σ → Prog S (View Result × σ)) (mem : Memory D.C) (s : σ) :
    (q : Call D.C) → Prog S (((Api D.C).R q × Memory D.C) × σ)
  | .join job i ident =>
    (offer D κ c owner mem i job).elim (.pure ((none, mem), s)) fun x => (allowed D mem.started i job).elim (.pure ((none, mem), s)) fun l =>
      (box ⟨job, .join i ident x.2, x.1⟩ s).bind fun r => .pure ((some (shown r.1), moved mem l job r.1), r.2)
  | .send job j m => (box { job, action := .send j m } s).bind fun r => .pure ((shown r.1, moved mem mem.started job r.1), r.2)
  | .deliver job i j => (box { job, action := .deliver i j } s).bind fun r => .pure ((shown r.1, moved mem mem.started job r.1), r.2)
  | .round1 ses i Q msg key => .pure (((answer1 D κ c owner mem ses i Q msg key).map (·.1),
    { mem with votes := (answer1 D κ c owner mem ses i Q msg key).elim mem.votes fun x => ⟨x.2, i, msg⟩ :: mem.votes }), s)
  | .round2 ses i msg a m => .pure ((answer2 D κ c owner mem ses i msg a m, mem), s)
  | .sign msg rho => .pure ((owner.bind fun o => withHash D.H (D.C.sign' o.k o.pk msg rho),
    { mem with signed := owner.elim mem.signed fun o => (msg, withHash D.H (D.C.sign' o.k o.pk msg rho)) :: mem.signed }), s)

theorem mapList_quiet {S' : Sig} {h : Handler S' S σ} {p : α → Prog S' β} {f : α → β} {s} (e : ∀ a, (p a).simulate h s = .pure (f a, s)) (l) :
    (mapList p l).simulate h s = .pure (l.map f, s) := by
  induction l <;> simp [mapList, *]

theorem parties_closed' {h : Handler (Needs D.C) S σ} (hk : ∀ name s, h (.key name) s = .pure (κ name, s)) (q mem s) :
    (D.parties owner q mem).simulate h s = closed D κ D.corrupt owner (fun m => h (.box m)) mem s q := by
  have ex (pk ses i) : (D.expand pk ses i).simulate h s = .pure (coinsAt D κ pk ses i, s) := by
    simp only [Scenario.expand, simulate_query, hk]; rfl
  have mk (pk ses Q mu key i j) : (D.mask pk ⟨Session.sid ses D.C, Q, mu⟩ key i j).simulate h s =
      .pure (D.prf.mask (if D.corrupt = some j then key else κ (pairName D ses i j))
        (withHash D.H (D.C.label pk), ⟨ses.sid D.C, Q, mu⟩, (trio D.C).pair i j), s) := by
    unfold Scenario.mask; split
    · rfl
    · simp only [simulate_query, hk]; rfl
  have r : readyAt D D.corrupt = D.ready := rfl
  cases q with
  | send | deliver => rfl
  | sign => cases owner <;> rfl
  | join job i ident =>
    cases job with
    | keyGen => simp only [Scenario.parties, closed, offer]; split <;> rfl
    | presign b nonce =>
      simp only [Scenario.parties, closed, offer, allowed, show held D D.corrupt = D.holding from rfl]
      cases D.holding owner mem i
      · rfl
      cases D.starting mem.started b nonce i
      · rfl
      simp only [bind_eq]
      rw [simulate_bind, mapList_quiet fun _ => ex ..]; rfl
  | round1 ses i Q msg key =>
    simp only [Scenario.parties, closed, answer1, r]
    cases D.ready owner mem ses i
    · rfl
    simp only [Option.bind_some]; split
    · rfl
    simp only [bind_eq, simulate_bind, ex, pure_bind', mapList_quiet (mk _ _ _ _ _ _)]; rfl
  | round2 ses i msg a m =>
    simp only [Scenario.parties, closed, answer2, r]
    cases D.ready owner mem ses i
    · rfl
    simp only [bind_eq, simulate_bind, ex, pure_bind', Option.elim_some]; split <;> rfl

theorem parties_closed {h : Handler (Needs D.C) S σ} (hk : ∀ name s, h (.key name) s = .pure (κ name, s)) (q mem s) :
    ((D.corrupting c).parties owner q mem).simulate h s = closed D κ c owner (fun m => h (.box m)) mem s q :=
  (parties_closed' (D.corrupting c) κ owner hk q mem s).trans (by
    cases q with
    | join job => cases job <;> rfl
    | _ => rfl)

end Faest.Rep3.E2E.Adaptive
