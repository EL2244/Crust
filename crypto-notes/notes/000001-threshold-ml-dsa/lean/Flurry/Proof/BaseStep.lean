import Flurry.Proof.BaseRel
import Common.MLDSA
import Common.Basic
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # Each step as an act on the code's state alone, with the history that it leaves -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' Z Z' σ τ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## The history after each step -/
namespace Mem
variable (m : Mem G)
def afterName (i : Party G) (p : Party G → PairKey) : Mem G := { m with named := update m.named i p }
def afterOffer (grp : Bytes) (i : Party G) (sent : Dig × Cover) : Mem G :=
  { m with next := m.next + 1, offers := update m.offers m.next (some ⟨grp, i, sent⟩) }
def afterOpen (o : ℕ) (k : Key G) : Mem G :=
  { m with
    offers := update m.offers o none, keys := update m.keys o k
    opened := (k.i, k.kid, k.toOpening) :: m.opened, sums := (k.i, k.kid, k.sum) :: m.sums }
def afterAgree (k : Key G) (j : Party G) : Mem G := { m with given := (k.kid, k.i, j, .agree k.sum) :: m.given }
def afterFinish (κ : ℕ) (k : Key G) (pk : Bytes) (v : Tag) : Mem G := { m with
  keys := update m.keys κ (some { k with done := some (pk, v) }), finished := (k.i, k.grp, k.vouch pk, k.ds) :: m.finished }
def afterVouch (k : Key G) (pk : Bytes) : Mem G := { m with vouched := (k.i, k.vouch pk) :: m.vouched }
def afterCheck (κ : ℕ) (k : Key G) : Mem G := { m with keys := update m.keys κ (some { k with checked := true }) }
def afterCommit (κ : ℕ) (out : Dig × Cover) : Mem G :=
  { m with next := m.next + 1, tokens := update m.tokens m.next (some ⟨κ, out.1, out.2, none⟩) }
def afterReveal (κ τ : ℕ) (k : Key G) (pk : Bytes) (a : Token G) (msg : Bytes) (ct : Request G) : Mem G := { m with
  keys := update m.keys κ (some { k with budget := fun j => k.budget j - charge (G.P * 2 ^ 32) (#ct.S - G.T + 1) })
  tokens := update m.tokens τ (some { a with bound := some ct })
  revealed := (k.i, k.vouch pk, msg, ct) :: m.revealed
  loose := m.loose ∨ ∃ j ∈ k.D \ G.C, ¬ m.Opened k.kid j }
def taken (τ : ℕ) : Mem G := { m with tokens := update m.tokens τ none }
def afterAnswer (τ κ : ℕ) (k : Key G) (ct : Request G) (e : Fin 256 → ℤ) : Mem G := { m with
  keys := update m.keys κ (some { k with
    budget := fun j => k.budget j + (charge (G.P * 2 ^ 32) (#ct.S - G.T + 1) - charge (G.load e j) (#ct.S - G.T + 1)) })
  tokens := update m.tokens τ none, answered := (k.i, ct) :: m.answered, charged := (k.i, ct, e) :: m.charged }
def afterEnter (k : Key G) (nu : Dig) : Mem G :=
  { m with next := m.next + 1, keys := update m.keys m.next (some { k with nu := nu }), invited := nu :: m.invited }
def afterGive (κ : ℕ) (k : Key G) (j : Party G) (nu : Dig) (γ : ℕ) : Mem G := { m with
  keys := update m.keys κ (some { k with budget := fun l => k.budget l - γ })
  given := (k.kid, k.i, j, .gift nu γ) :: m.given }
def afterTake (κ : ℕ) (k : Key G) (room : Fin 128 → ℕ) : Mem G :=
  { m with keys := update m.keys κ (some { k with budget := room, nu := none }) }
/-- The history after a refusal: Answer takes a bound token for good, and no other step changes them. -/
def refused : Call G → Mem G
  | .answer τ _ => if ∃ a ct k, m.tokens τ = some a ∧ a.bound = some ct ∧ m.keys a.key = some k then m.taken τ else m
  | _ => m
end Mem
/-- The key that Open makes, and the key that Enter makes before it has its invitation. -/
def newKey (e : Opening G) (a : Offer G) (sum : Cover) (kid : Dig) : Key G :=
  ⟨e, a.i, kid, true, a.sent.2, sum, none, false, fun _ => initial G.T (G.row #e.D).B #e.D, none⟩
def entered (grp : Bytes) (i : Party G) (r : Vouch G) (ds : Party G → Dig) (v : Tag) : Key G :=
  ⟨⟨grp, r.D, ds, [], r.terms⟩, i, r.kid, false, 0, 0, some (r.pk, v), true, 0, none⟩
def pkOf (rho : Rho) (A : Mat) (k : Key G) (r : Party G → ZMod 512) (pad : Party G → Cover) : Bytes :=
  PK.encode ⟨rho, A, high (plain (k.sum - ∑ j ∈ k.D, rot (r j) (pad j)))⟩
def OpenOk (m : Mem G) (a : Offer G) (e : Opening G) : Prop :=
  a.grp = e.grp ∧ a.i ∈ e.D ∧ G.T ≤ #e.D ∧ a.sent.1 = e.ds a.i ∧ m.opened.length < G.U
def RevealOk (κ : ℕ) (k : Key G) (a : Token G) (S : Finset (Party G)) (L : Party G → Dig) : Prop :=
  k.checked ∧ G.T ≤ #S ∧ S ⊆ k.D ∧ k.i ∈ S ∧ a.key = κ ∧ a.bound = none ∧ a.cm = L k.i ∧
    ∀ j, charge (G.P * 2 ^ 32) (#S - G.T + 1) ≤ k.budget j
def Code.takes (c : Code G σ R) (m : Mem G) (k : Key G) (nu : Dig) (J : Finset (Party G)) (γ : Party G → ℕ)
    (tag : Party G → Tag) : Act σ R (Party G → Prop) :=
  each G.N fun j => if j ∈ J then c.take m k j (.gift nu (γ j)) (tag j) else pure False
def Code.checks (c : Code G σ R) (m : Mem G) (k : Key G) (tag : Party G → Tag) : Act σ R (Party G → Prop) :=
  each G.N fun j => if j ∈ k.D.erase k.i then c.take m k j (.agree k.sum) (tag j) else pure True
def roomAfter (k : Key G) (γ : Party G → ℕ) (ok : Party G → Prop) : Fin 128 → ℕ :=
  fun l => k.budget l + gain G.T k.i {j | ok j} γ
/-- The reply of Answer. -/
def shown (e : Fin 256 → ℤ) (z : Share) : Option Share := if G.Peak e then some z else none

variable (c : Code G σ R) (rho : Rho) (A : Mat) (m : Mem G)
/-- The step from the history m, as an act on the code's state that gives the value and the new history. -/
def inner : (x : Call G) → Act σ R (x.Value × Mem G)
  | .g x => OptionT.mk fun s => (fun v => (some (v, m), s)) <$> c.g x s
  | .h y => OptionT.mk fun s => (fun o => (some (o, m), s)) <$> c.h y s
  | .name i p => pure ((), m.afterName i p)
  | .peek => pure (m, m)
  | .offer grp i => test (i ∉ G.C) >>= fun _ => c.offer m grp i >>= fun out => pure (out, m.afterOffer grp i out.1)
  | .open o e sum => need (m.offers o) >>= fun a => test (OpenOk m a e) >>= fun _ => c.callG (.key e) >>= fun kid =>
      c.open m o (newKey e a sum kid) >>= fun sp => pure (sp, m.afterOpen o (newKey e a sum kid))
  | .agree κ j => need (m.keys κ) >>= fun k => test k.made >>= fun _ => c.give m k j (.agree k.sum) >>= fun tag =>
      pure (tag, m.afterAgree k j)
  | .finish κ sp sum => need (m.keys κ) >>= fun k => k.done.elim
      (c.pads k.D (.piece k.grp) sp k.ds >>= fun pad => c.turns k >>= fun r =>
        c.keep m κ k (k.vouch (pkOf rho A k r pad)) r sum >>= fun v => pure (v, m.afterFinish κ k (pkOf rho A k r pad) v))
      fun d => pure (d.2, m)
  | .check κ tag => need (m.keys κ) >>= fun k => need k.done >>= fun _ => test k.made >>= fun _ => c.checks m k tag >>= fun ok =>
      test (∀ j, ok j) >>= fun _ => pure ((), m.afterCheck κ k)
  | .vouch κ => need (m.keys κ) >>= fun k => need k.done >>= fun d => test (k.made ∧ k.checked) >>= fun _ =>
      pure ((), m.afterVouch k d.1)
  | .commit κ => need (m.keys κ) >>= fun k => c.commit m k >>= fun out => pure (out, m.afterCommit κ out)
  | .reveal κ τ salt S L sum msg => need (m.keys κ) >>= fun k => need k.done >>= fun d => need (m.tokens τ) >>= fun a =>
      test (RevealOk κ k a S L) >>= fun _ => liftM (muOf c.callH d.1 msg) >>= fun mu =>
      c.reveal m τ k a ⟨k.kid, mu, salt, S, L, sum⟩ >>= fun sd =>
      pure (sd, m.afterReveal κ τ k d.1 a msg ⟨k.kid, mu, salt, S, L, sum⟩)
  | .answer τ sd => need (m.tokens τ) >>= fun a => need a.bound >>= fun ct => need (m.keys a.key) >>= fun k =>
      c.pads ct.S k.token sd ct.L >>= fun pad => c.spins ct >>= fun g =>
      liftM (c.callH (point A k.row ct g pad)) >>= fun out => liftM (c.callH (take 48 out)) >>= fun o =>
      c.callG (.bind k.row.b ct (take 48 out)) >>= fun β => c.answer m τ k a ct g (G.clip (sampleInBall o)) β >>= fun z =>
      pure ((shown (G := G) (sampleInBall o) z, β), m.afterAnswer τ a.key k ct (sampleInBall o))
  | .enter grp i r ds sum v => test (i ∉ G.C ∧ i ∈ r.D ∧ G.T ≤ #r.D) >>= fun _ => c.turns (entered grp i r ds v) >>= fun w =>
      c.enter m m.next (entered grp i r ds v) r w sum v >>= fun nu => pure (nu, m.afterEnter (entered grp i r ds v) nu)
  | .give κ j nu γ => need (m.keys κ) >>= fun k => test (k.checked ∧ ∀ l, γ ≤ k.budget l) >>= fun _ =>
      c.give m k j (.gift nu γ) >>= fun tag => pure (tag, m.afterGive κ k j nu γ)
  | .take κ J γ tag => need (m.keys κ) >>= fun k => need k.nu >>= fun nu => c.takes m k nu J γ tag >>= fun ok =>
      pure (roomAfter k γ ok, m.afterTake κ k (roomAfter k γ ok))

/-- p from the history m is q, whose refusal leaves the history m0. -/
def Form (m0 : Mem G) (p : Act (Mem G × σ) R α) (m : Mem G) (q : Act σ R (α × Mem G)) : Prop :=
  ∀ s, p.run (m, s) = (fun r => (r.1.map (·.1), r.1.elim m0 (·.2), r.2)) <$> q.run s
section
variable {m} {m0 m' : Mem G} {q : Act σ R (β × Mem G)}
theorem Form.mem {f : Mem G → Act (Mem G × σ) R β} (h : Form m0 (f m) m q) : Form m0 (mem >>= f) m q := fun s => by
  rw [act_run_bind, mem_run, pure_bind]; exact h s
theorem Form.put {f : Unit → Act (Mem G × σ) R β} (h : Form m0 (f ()) m' q) : Form m0 (put m' >>= f) m q := fun s => by
  rw [act_run_bind, put_run, pure_bind]; exact h s
theorem Form.pure (a : β) : Form (σ := σ) (R := R) m0 (pure a) m (pure (a, m)) := fun _ => rfl
theorem Form.last : Form (σ := σ) (R := R) m0 (Flurry.put m') m (Pure.pure ((), m')) := fun _ => rfl
theorem Form.need (o : Option α) {f : α → Act (Mem G × σ) R β} {q : α → Act σ R (β × Mem G)} (hn : o = none → m0 = m)
    (h : ∀ a, o = some a → Form m0 (f a) m (q a)) : Form m0 (need o >>= f) m (need o >>= q) := fun s => by
  rw [act_run_bind, act_run_bind, need_run, need_run, pure_bind, pure_bind]
  cases o with
  | none => rw [hn rfl]; rfl
  | some a => exact h a rfl s
theorem Form.sec (p : Act σ R α) {f : α → Act (Mem G × σ) R β} {q : α → Act σ R (β × Mem G)}
    (h : ∀ a, Form m (f a) m (q a)) : Form m (sec p >>= f) m (p >>= q) := fun s => by
  rw [act_run_bind, act_run_bind, sec_run, bind_map_left, _root_.map_bind]
  congr 1; funext r
  rcases r with ⟨_ | a, s'⟩
  · rfl
  · exact h a s'
end
/-- Each step is inner, with the new history put in place. -/
theorem step_run (x : Call G) (s : σ) : (step c rho A x).run (m, s) =
    (fun r => (r.1.map (·.1), r.1.elim (m.refused x) (·.2), r.2)) <$> (inner c rho A m x).run s := by
  revert s
  show Form (m.refused x) (step c rho A x) m (inner c rho A m x)
  cases x with
  | g x => intro s; show _ <$> c.g x s = _ <$> _ <$> c.g x s; rw [Functor.map_map]; rfl
  | h y => intro s; show _ <$> c.h y s = _ <$> _ <$> c.h y s; rw [Functor.map_map]; rfl
  | name i p => exact .mem .last
  | peek => exact fun _ => rfl
  | offer grp i => exact .mem (.need _ (fun _ => rfl) fun _ _ => .sec _ fun _ => .put (.pure _))
  | «open» o e sum =>
    exact .mem (.need _ (fun _ => rfl) fun _ _ => .need _ (fun _ => rfl) fun _ _ => .sec _ fun _ => .sec _ fun _ => .put (.pure _))
  | finish κ sp sum =>
    refine .mem (.need _ (fun _ => rfl) fun k _ => ?_)
    cases k.done with
    | none => exact .sec _ fun _ => .sec _ fun _ => .sec _ fun _ => .put (.pure _)
    | some d => exact .pure _
  | agree κ j => exact .mem (.need _ (fun _ => rfl) fun _ _ => .need _ (fun _ => rfl) fun _ _ => .sec _ fun _ => .put (.pure _))
  | vouch κ =>
    exact .mem (.need _ (fun _ => rfl) fun _ _ => .need _ (fun _ => rfl) fun _ _ => .need _ (fun _ => rfl) fun _ _ => .last)
  | check κ tag =>
    exact .mem (.need _ (fun _ => rfl) fun _ _ => .need _ (fun _ => rfl) fun _ _ => .need _ (fun _ => rfl) fun _ _ =>
      .sec _ fun _ => .need _ (fun _ => rfl) fun _ _ => .last)
  | commit κ => exact .mem (.need _ (fun _ => rfl) fun _ _ => .sec _ fun _ => .put (.pure _))
  | reveal κ τ salt S L sum msg =>
    exact .mem (.need _ (fun _ => rfl) fun _ _ => .need _ (fun _ => rfl) fun _ _ => .need _ (fun _ => rfl) fun _ _ =>
      .need _ (fun _ => rfl) fun _ _ => .sec _ fun _ => .sec _ fun _ => .put (.pure _))
  | answer τ sd =>
    refine .mem (.need _ (fun h => if_neg (by simp [h])) fun a ha => .need _ (fun h => if_neg (by simp [ha, h])) fun ct hc =>
      .need _ (fun h => if_neg (by simp [ha, h])) fun k hk => .put ?_)
    rw [show m.refused (.answer τ sd) = m.taken τ from if_pos ⟨a, ct, k, ha, hc, hk⟩]
    exact .sec _ fun _ => .sec _ fun _ => .sec _ fun _ => .sec _ fun _ => .sec _ fun _ => .sec _ fun _ => .put (.pure _)
  | enter grp i r ds sum v => exact .mem (.need _ (fun _ => rfl) fun _ _ => .sec _ fun _ => .sec _ fun _ => .put (.pure _))
  | give κ j nu γ =>
    exact .mem (.need _ (fun _ => rfl) fun _ _ => .need _ (fun _ => rfl) fun _ _ => .sec _ fun _ => .put (.pure _))
  | take κ J γ tag =>
    exact .mem (.need _ (fun _ => rfl) fun _ _ => .need _ (fun _ => rfl) fun _ _ => .sec _ fun _ => .put (.pure _))
end Flurry
