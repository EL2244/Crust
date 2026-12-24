import Ml87.Nilas.Proof.Strings
import Ml87.Common.Threshold.Proof.Simulate
-- A copy of `Nilas.Proof.Runs` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # What the steps keep of a run, and of the game's state -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Function
variable {IK : Type} {P : Params} {a : Rho × Mat}

/-- The later run has the party, committee, hash and place of the earlier one, and its opened key and key vector once set. -/
structure Run.Later {b : ℕ} (r r' : Run IK b) : Prop where
  (p : r'.p = r.p) (L : r'.L = r.L) (h : r'.h = r.h) (i : r'.i = r.i)
  (opened : ∀ o, r.opened = some o → r'.opened = some o) (key : ∀ t, r.key = some t → r'.key = some t)
theorem Run.Later.refl {b : ℕ} (r : Run IK b) : r.Later r := ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩
/-- The run's committee is well formed, and its opened key passed the tests of Open. -/
def Run.Good (P : Params) (r : Run IK P.b) : Prop := r.L.Ok ∧ r.L.t = P.T ∧ ∀ o, r.opened = some o →
  SignerSet P.T r.L o.S r.i ∧ o.terms.notBefore ≤ o.terms.notAfter ∧ o.terms.notAfter ≤ r.L.last ∧ o.terms.free.length ≤ 255
/-- A step keeps both. -/
def Keeps (P : Params) {α : Type} (r : Run IK P.b) (x : Result IK P.b α) : Prop := r.Later x.2 ∧ (r.Good P → x.2.Good P)
theorem keeps_same {α : Type} (r : Run IK P.b) (e : Except Abort α) : Keeps P r (e, r) := ⟨.refl r, id⟩
theorem leaves_pure {Q α : Type} {R : Q → Type} {X : α → Prop} {x : α} (h : X x) : Leaves X (pure x : Prog Q R α) := h
theorem leaves_seq {Q α β : Type} {R : Q → Type} {X : β → Prop} (p : Prog Q R α) {k : α → Prog Q R β}
    (h : ∀ x, Leaves X (k x)) : Leaves X (p >>= k) := Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) p) fun x _ => h x
theorem leaves_ite {Q α : Type} {R : Q → Type} {X : α → Prop} {c : Prop} [Decidable c] {p q : Prog Q R α}
    (h : c → Leaves X p) (h' : ¬ c → Leaves X q) : Leaves X (if c then p else q) := by
  split_ifs with e
  · exact h e
  · exact h' e
theorem keeps_open (S ds salt sum terms) (r : Run IK P.b) : Leaves (Keeps P r) («open» P S ds salt sum terms r) := by
  unfold «open»
  refine leaves_ite (fun _ => keeps_same ..) fun h1 => leaves_ite (fun _ => keeps_same ..) fun h2 =>
    leaves_ite (fun _ => keeps_same ..) fun _ => leaves_ite (fun _ => keeps_same ..) fun h4 => ?_
  refine leaves_seq _ fun kid => leaves_seq _ fun g => ⟨⟨rfl, rfl, rfl, rfl, fun o ho => ?_, fun _ h => h⟩, fun G => ?_⟩
  · simp [ho] at h1
  · refine ⟨G.1, G.2.1, fun o ho => ?_⟩
    obtain rfl := Option.some.inj ho
    exact ⟨(not_not.1 h2).1, not_not.1 h4⟩
theorem leaves_offer (p) (L : Committee IK) (i s op) :
    Leaves (fun x => x.1.L = L ∧ x.1.opened = none) (offer P a p L i s op) :=
  leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_pure ⟨rfl, rfl⟩
theorem keeps_commit (y op) (r : Run IK P.b) : Leaves (Keeps P r) (commit P a y op r) := by
  unfold commit
  split
  · split_ifs
    · exact leaves_seq _ fun x => ⟨⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩, id⟩
    · exact keeps_same ..
  · exact keeps_same ..
theorem keeps_reveal (n salt ds sum ctx M) (r : Run IK P.b) : Leaves (Keeps P r) (reveal P a n salt ds sum ctx M r) := by
  unfold reveal
  split
  · exact leaves_ite (fun _ => keeps_same ..) fun _ => leaves_ite (fun _ => keeps_same ..) fun _ =>
      leaves_ite (fun _ => keeps_same ..) fun _ => leaves_ite (fun _ => keeps_same ..) fun _ =>
      leaves_seq _ fun _ => leaves_seq _ fun _ => ⟨⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩, id⟩
  · exact keeps_same ..
theorem keeps_answer (n ops) (r : Run IK P.b) : Leaves (Keeps P r) (answer P a n ops r) := by
  unfold answer
  split
  · exact leaves_ite (fun _ => keeps_same ..) fun _ => leaves_ite (fun _ => keeps_same ..) fun _ =>
      leaves_seq _ fun got => leaves_ite (fun _ => ⟨⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩, id⟩) fun _ =>
      leaves_seq _ fun x => leaves_ite (fun _ => ⟨⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩, id⟩)
        fun _ => ⟨⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩, id⟩
  · exact keeps_same ..
variable {I : SigScheme Bytes fun _ => Out}
/-- Finish keeps both, and the string that it hands to the identity key is the vouch of the run. -/
theorem keeps_finish (ops) (r : Run I.PK P.b) : Leaves (fun x => Keeps P r x ∧ ∀ m, x.1 = .ok m →
    ∃ v, x.2.vouch a = some v ∧ m = formatted vouchContext v.bytes) (finish P a ops r) := by
  unfold finish
  split
  next o ho hk =>
    split_ifs
    · exact ⟨keeps_same .., fun _ h => nomatch h⟩
    refine leaves_seq _ fun got => ?_
    split_ifs
    · exact ⟨keeps_same .., fun _ h => nomatch h⟩
    refine ⟨⟨⟨rfl, rfl, rfl, rfl, fun _ h => h, fun t h => by simp [hk] at h⟩, id⟩, fun m h => ?_⟩
    obtain rfl := Except.ok.inj h
    exact ⟨_, by simp only [Run.vouch, ho], rfl⟩
  · exact ⟨keeps_same .., fun _ h => nomatch h⟩
theorem Run.Later.vouch {r r' : Run I.PK P.b} (h : r.Later r') {v} (hv : r.vouch a = some v) : r'.vouch a = some v := by
  unfold Run.vouch at hv ⊢
  split at hv
  next o t ho ht => rw [h.opened o ho, h.key t ht, h.h]; exact hv
  · cases hv
/-- The vouch of a run has the game's seed and matrix. -/
theorem Run.vouch_pk {r : Run I.PK P.b} {v} (hv : r.vouch a = some v) : v.pk.rho = a.1 ∧ v.pk.A = a.2 := by
  unfold Run.vouch at hv
  split at hv
  · obtain rfl := Option.some.inj hv; exact ⟨rfl, rfl⟩
  · cases hv
theorem Run.Good.fit {r : Run I.PK P.b} (G : r.Good P) {v} (hv : r.vouch a = some v) : v.Fit := by
  unfold Run.vouch at hv
  split at hv
  next o t ho ht =>
    obtain rfl := Option.some.inj hv
    obtain ⟨⟨-, h2, h3, h4, -⟩, e, G⟩ := G
    obtain ⟨⟨l, -, m, -⟩, d1, d2, -⟩ := G o ho
    exact ⟨by dsimp only; omega, fun j hj => by have := m j hj; omega, by dsimp only; omega, by dsimp only; omega⟩
  · cases hv

/-- The later state has the same keys, each corrupt party, and each run, later. -/
structure State.Later (g g' : State P I) : Prop where
  (keys : g'.keys = g.keys) (corrupt : ∀ p ∈ g.corrupt, p ∈ g'.corrupt) (next : g.next ≤ g'.next)
  (runs : ∀ ℓ r, g.runs ℓ = some r → ∃ r', g'.runs ℓ = some r' ∧ r.Later r')
/-- Runs have numbers below `next` and are well formed. -/
def State.Good (g : State P I) : Prop := ∀ ℓ r, g.runs ℓ = some r → ℓ < g.next ∧ r.Good P
theorem State.Later.refl (g : State P I) : g.Later g := ⟨rfl, fun _ h => h, le_rfl, fun _ r h => ⟨r, h, .refl r⟩⟩
theorem State.Later.trans {g g' g'' : State P I} (h : g.Later g') (h' : g'.Later g'') : g.Later g'' :=
  ⟨h'.keys.trans h.keys, fun p m => h'.corrupt p (h.corrupt p m), h.next.trans h'.next, fun ℓ r e => by
    obtain ⟨r', e', l⟩ := h.runs ℓ r e
    obtain ⟨r'', e'', l'⟩ := h'.runs ℓ r' e'
    exact ⟨r'', e'', l'.p.trans l.p, l'.L.trans l.L, l'.h.trans l.h, l'.i.trans l.i, fun o ho => l'.opened o (l.opened o ho),
      fun t ht => l'.key t (l.key t ht)⟩⟩
/-- A move keeps both. -/
def Onward (g g' : State P I) : Prop := g.Good → g.Later g' ∧ g'.Good
theorem onward_same (g : State P I) : Onward g g := fun G => ⟨.refl g, G⟩
theorem leaves_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {X : α → Prop} {p : Prog Q R α} (h : Leaves X p)
    (f : (x : Q) → Prog Q' R' (R x)) : Leaves X (p.via f) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_seq (f x) fun r => ih r (h r)
theorem onward_update {g : State P I} {ℓ r r'} (e : g.runs ℓ = some r) (k : r.Later r' ∧ (r.Good P → r'.Good P)) :
    Onward g { g with runs := update g.runs ℓ (some r') } := fun G => by
  refine ⟨⟨rfl, fun _ h => h, le_rfl, fun m s hs => ?_⟩, fun m s hs => ?_⟩
  · by_cases c : m = ℓ
    · subst c; rw [e] at hs; obtain rfl := Option.some.inj hs; exact ⟨r', update_self .., k.1⟩
    · exact ⟨s, (update_of_ne c ..).trans hs, .refl s⟩
  · by_cases c : m = ℓ
    · subst c; obtain rfl := Option.some.inj ((update_self m (some r') g.runs).symm.trans hs)
      exact ⟨(G m r e).1, k.2 (G m r e).2⟩
    · exact G m s ((update_of_ne c ..).symm.trans hs)
/-- What a request to a run leaves: the state as it was, or the run after its step. -/
theorem leaves_onRun {α : Type} {X : Run I.PK P.b → Result I.PK P.b α → Prop} (ℓ : ℕ) (g : State P I)
    {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)} (h : ∀ r, Leaves (X r) (f r)) :
    Leaves (fun y => y = (.error .state, g) ∨ ∃ r r', g.runs ℓ = some r ∧ r.p ∉ g.corrupt ∧ X r (y.1, r') ∧
      y.2 = { g with runs := update g.runs ℓ (some r') }) (onRun P I ℓ g f) := by
  unfold onRun
  split
  next r e =>
    split_ifs with c
    · exact .inl rfl
    · exact Leaves.bind (leaves_via (h r) _) fun x hx => .inr ⟨r, x.2, e, c, hx, rfl⟩
  · exact .inl rfl
theorem onward_onRun {α : Type} (ℓ : ℕ) (g : State P I) {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
    (h : ∀ r, Leaves (Keeps P r) (f r)) : Leaves (fun y => Onward g y.2) (onRun P I ℓ g f) :=
  (leaves_onRun ℓ g h).mono fun y hy => by
    rcases hy with rfl | ⟨r, r', e, -, k, e'⟩
    · exact onward_same g
    · rw [e']; exact onward_update e k
theorem Onward.log {g g' : State P I} (h : Onward g g') (l) : Onward g { g' with log := l } := fun G =>
  ⟨⟨(h G).1.keys, (h G).1.corrupt, (h G).1.next, (h G).1.runs⟩, (h G).2⟩
/-- Each move of the game keeps the runs well formed and leaves a later state. -/
theorem onward_host (x : Move P I) (g : State P I) : Leaves (fun y => Onward g y.2) (host P I a x g) := by
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => onward_same g) _)
  | offer p L i =>
    simp only [host]
    split
    · split_ifs with c
      · refine leaves_seq _ fun s => leaves_seq _ fun op => Leaves.bind (P := fun x => x.1.L = L ∧ x.1.opened = none)
          (leaves_via (leaves_offer p L i s op) _) fun x hx G => ⟨⟨rfl, fun _ h => h,
            Nat.le_succ _, fun m s hs => ⟨s, (update_of_ne (G m s hs).1.ne ..).trans hs, .refl s⟩⟩, fun m s hs => ?_⟩
        by_cases c' : m = g.next
        · subst c'; obtain rfl := Option.some.inj ((update_self g.next (some x.1) g.runs).symm.trans hs)
          exact ⟨Nat.lt_succ_self _, hx.1 ▸ c.2.1, hx.1 ▸ c.2.2.1, fun o ho => by simp [hx.2] at ho⟩
        · have := G m s ((update_of_ne c' ..).symm.trans hs)
          exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩
      · exact onward_same g
    · exact onward_same g
  | «open» ℓ S ds salt sum terms => exact onward_onRun ℓ g (keeps_open S ds salt sum terms)
  | commit ℓ => exact leaves_seq _ fun y => leaves_seq _ fun op => onward_onRun ℓ g (keeps_commit y op)
  | finish ℓ ops =>
    refine Leaves.bind (onward_onRun ℓ g fun r => (keeps_finish ops r).mono fun _ h => h.1) fun y hy => ?_
    split
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | reveal ℓ n salt ds sum ctx M =>
    refine Leaves.bind (onward_onRun ℓ g (keeps_reveal n salt ds sum ctx M)) fun y hy => leaves_pure ?_
    dsimp only
    split
    · exact hy.log _
    · exact hy
  | answer ℓ n ops => exact onward_onRun ℓ g (keeps_answer n ops)
  | other p ctx M =>
    simp only [host]
    split
    · split_ifs
      · exact Leaves.map _ (Leaves.of_forall (fun _ => onward_same g) _)
      · exact onward_same g
    · exact onward_same g
  | corrupt p =>
    simp only [host]
    split
    · exact fun G => ⟨⟨rfl, fun _ h => List.mem_cons_of_mem _ h, le_rfl, fun _ r h => ⟨r, h, .refl r⟩⟩, G⟩
    · exact onward_same g
end Nilas
