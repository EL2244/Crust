import Sylvanite.Proof.Impl.Ind.ShippedRec
import Sylvanite.Proof.Impl.Ind.BridgeTable
/-! How a client of holder.rs corresponds to the model and to the clients of the core games. -/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Impl Impl.Hold Tok Tok.Engine Impl.Tok Impl.Tok.Engine Holder holder
open Sylvanite.Comp hiding pure
open scoped Classical
variable {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E} {g : Config} {sh : sylvanite_core.scheme.Shape}
  {shows : Bool}
  {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {H : ∀ q, R q} {M : Model Q R}
  {short : Bytes → Comp Q R (Option Bytes)}

/-- What the proof needs of the code and of the scheme. -/
structure Serves (I : sylvanite_core.scheme.Scheme T K St Sk E) (g : Config) (sh : sylvanite_core.scheme.Shape)
    (S : Scheme Q R Leak) (short : Bytes → Comp Q R (Option Bytes)) (H : ∀ q, R q) extends Runs I g.code S H where
  shape : sylvanite_core.scheme.shape g.code = .ok (some sh)
  limit : g.limit.val ≤ 1024
  burst : g.burst.val ≤ g.limit.val
  period : 0 < g.period.val
  shortens : Shortens I g.code short H
  validated : ∀ pk r l ck, (l, some ck) ∈ ((S.validate pk (some r)).eval H).support → S.cref ck = r
  loaded : ∀ sh r l ck, (l, some ck) ∈ ((S.stored sh r).eval H).support → S.cref ck = r

variable (ρ : Serves I g sh S short H)

noncomputable def sent {α} (phase : ℕ → Phase α) : ℕ := {c | (phase c).isSent}.ncard

/-- An object and the simulator's seat for it; `num` is the game's number of its key. -/
structure Mirrors (c : S.Clients) (ref : Bytes) (num : ℕ) (h : holder.Holder K St) (x : Seat) : Prop where
  wf : WF h
  same : h.code = g.code ∧ h.shape = sh ∧ h.limit = g.limit ∧ h.burst = g.burst ∧ h.period = g.period ∧
    h.trusted = g.trusted
  calm : h.wait = .Nothing
  named : b h.key_ref = ref
  gate : g.trusted → ref ∈ c.valid.map Prod.fst
  loaded : x.loaded = h.key.isSome
  key : ∀ k, h.key = some k → ∃ ck, c.keys[num]? = some (some ck) ∧ ρ.ck k ck
  sent : ∀ (d : U64) j r t, x.phase d.val = .sent j r t → ∃ y k a σ, job h d = some y ∧
    h.key = some k ∧ c.sessions[j]? = some (some (a, σ)) ∧ ρ.st k y.state σ
  idle : ∀ d : U64, (x.phase d.val).isSent = false → job h d = none
  fin : {v | (x.phase v).isSent}.Finite
  opened : opened h = Shipped.sent x.phase
  spent : x.spent = h.spent.val

def Sent (x : Seat) (d j : ℕ) : Prop := ∃ r t, x.phase d = .sent j r t

/-- A client and its ideal client. -/
structure Here (p : Client K St) (d : Ideal g) (out : ℕ → List Bytes) : Prop where
  inputs : ∀ v, d.inputs v = (p.inputs v).map (·.val.map b)
  job : ∀ v, d.job v = (p.job v).forget
  period : d.period = p.clock.val / g.period.val
  record : ∃ per cnt, Holds p.record.val per cnt ∧ cnt ≤ g.limit.val ∧ per ≤ d.period * g.period.val ∧
    d.count.val = if per < d.period * g.period.val then 0 else cnt
  names : ∀ v, (d.link v).map (·.isSome) = (p.obj v).map (·.isSome)
  home : ∀ c v r t, p.job c = .sent v r t → ∃ h, p.obj v = some (some h)
  out : ∀ v r t y, p.job v = .got r t y → out v = y

/-- The open object `v`. -/
structure Paired (c : S.Clients) (job : ℕ → Stage (List Bytes)) (period v : ℕ) (h : holder.Holder K St) (k : Link) (num : ℕ)
    (x : Seat) : Prop where
  obj : Mirrors ρ c k.ref num h x
  jobs : ∀ d r t, job d = .sent v r t ↔ ∃ j, x.phase d = .sent j r t
  era : k.era ≤ period ∧ h.era.val ≤ k.era * g.period.val ∧ (h.era.val = k.era * g.period.val ∨ h.spent.val = 0)
  due : k.due ≤ x.spent

/-- How the clients of the core games and a seat change in a call. -/
structure Grows (c c' : S.Clients) (x x' : Seat) : Prop where
  keys : ∀ (i : ℕ) y, c.keys[i]? = some y → c'.keys[i]? = some y
  valid : ∀ r ∈ c.valid.map Prod.fst, r ∈ c'.valid.map Prod.fst
  len : c.sessions.length ≤ c'.sessions.length
  sessions : ∀ j y, (∀ d, ¬ Sent x d j) → c.sessions[j]? = some y → c'.sessions[j]? = some y
  sent : ∃ d₀, ∀ d j, Sent x' d j → Sent x d j ∨ j = c.sessions.length ∧ j < c'.sessions.length ∧ d = d₀

/-- The call as the object gets it. -/
def given (p : Client K St) : Call → Call
  | .Blind c t .. => .Blind c t ((p.inputs c.val).getD (.new _)) p.clock
  | .Finalize c y _ => .Finalize c y p.clock
  | c => c

/-- The result of a call on the open object `v`. -/
def Afterwards (c : S.Clients) (p : Client K St) (d : Ideal g) (out : ℕ → List Bytes) (v : ℕ) (h : holder.Holder K St) (k : Link)
    (num : ℕ) (x : Seat) (call : Call) (e : Host) (o : Option (ℕ × Reply × holder.Holder K St × V))
    (o' : ((Shown × (Bool × Bool) × Seat × ℕ) × ℕ × List Bytes) × S.Clients) : Prop :=
  ∃ w y h' rc k', o = some (w, y, h', rc) ∧ o'.1.1.1 = (w, some (shown y)) ∧
    let p' : Client K St := { p with obj := update p.obj v (some (some h')), record := rc, job := p.note v h.key_ref call y }
    let d' := d.act v k e o'.1.1.2.1.1 o'.1.1.2.1.2 call
    Here p' d' (update out (jobOf call) o'.1.2.2) ∧ d'.link = update d.link v (some (some k')) ∧ k'.no = k.no ∧
    d'.period = d.period ∧
    Paired ρ o'.2 p'.job d.period v h' k' (if x.loaded then num else c.keys.length) o'.1.1.2.2.1 ∧
    (∀ a v' r t, v' ≠ v → (p'.job a = .sent v' r t ↔ p.job a = .sent v' r t)) ∧
    o'.1.2.1 = o'.2.keys.length ∧ o'.1.1.2.2.2 = o'.2.sessions.length ∧ Grows c o'.2 x o'.1.1.2.2.1

/-- The goal for a call on an open object. -/
def Matches (M : Model Q R) (call : Call) (e : Host) : Prop :=
  ∀ (c : S.Clients) (p : Client K St) (d : Ideal g) out v h k num x u, Here p d out → p.obj v = some (some h) →
    d.link v = some (some k) → Paired ρ c p.job d.period v h k num x → ¬ Barred p.job v call →
    (∀ a a' j, Sent x a j → Sent x a' j → a = a') →
    Lift (fun o o' => Afterwards ρ c p d out v h k num x call e o o'.1 ∧ o'.2 = u) 0
      ((run (Q := Q) (R := R) I h p.record (given p call) e).eval H)
      ((Model.serve (S.clients ⊤) (wrap (turn num ((d.inputs (jobOf call)).getD []))
        (Shipped.serve (M := M) g sh short call e (d.see k call) x c.sessions.length)
        (c.keys.length, out (jobOf call))) c).run M.step u)

/-- The maker of the list validates a key. -/
def Vouches (_ : Serves I g sh S short H) (M : Model Q R) : Prop := ∀ (pk r : V) (c : S.Clients) u,
  Lift (fun ok o' => ok = decide (o'.1.1.2 = some (b r)) ∧ o'.1.2.keys.length = c.keys.length + 1 ∧
      o'.1.2.sessions = c.sessions ∧ (∀ (i : ℕ) y, c.keys[i]? = some y → o'.1.2.keys[i]? = some y) ∧
      (∀ z ∈ c.valid.map Prod.fst, z ∈ o'.1.2.valid.map Prod.fst) ∧ (ok → b r ∈ o'.1.2.valid.map Prod.fst) ∧ o'.2 = u) 0
    (PMF.pure ((val (I.validate g.code pk.deref r.deref)).bind okOf).isSome)
    ((Model.serve (M := M) (S.clients ⊤) (call (RG := Cli.Ans Leak) (.load (.full (b pk) (b r)))) c).run M.step u)

variable {ρ} {c c' : S.Clients} {p : Client K St} {d : Ideal g} {out ref num} {h : holder.Holder K St} {x : Seat}

theorem Mirrors.move (a : Mirrors ρ c ref num h x) (hv : ∀ r ∈ c.valid.map Prod.fst, r ∈ c'.valid.map Prod.fst)
    (hk : ∀ (i : ℕ) y, c.keys[i]? = some y → c'.keys[i]? = some y)
    (hs : ∀ v j y, Sent x v j → c.sessions[j]? = some y → c'.sessions[j]? = some y) : Mirrors ρ c' ref num h x :=
  { a with
    gate := fun t => hv _ (a.gate t)
    key := fun k e => have ⟨ck, y, z⟩ := a.key k e; ⟨ck, hk _ _ y, z⟩
    sent := fun d j r t e => have ⟨y, k, a, σ, e₁, e₂, e₃, e₄⟩ := a.sent d j r t e
      ⟨y, k, a, σ, e₁, e₂, hs _ _ _ ⟨_, _, e⟩ e₃, e₄⟩ }

theorem Mirrors.renum (a : Mirrors ρ c ref num h x) (n) : Mirrors ρ c ref (if x.loaded then num else n) h x := by
  split
  · exact a
  · exact { a with key := fun k e => absurd (show x.loaded = true by rw [a.loaded, e]; rfl) ‹_› }

theorem Mirrors.isSent (a : Mirrors ρ c ref num h x) (d : U64) : (x.phase d.val).isSent = (job h d).isSome := by
  cases e : x.phase d.val
  case sent => obtain ⟨_, _, _, _, z, -⟩ := a.sent d _ _ _ e; rw [z]; rfl
  all_goals rw [a.idle d (by rw [e]; rfl)]; rfl

theorem Grows.refl : Grows c c x x := ⟨fun _ _ e => e, fun _ e => e, le_rfl, fun _ _ _ e => e, 0, fun _ _ e => .inl e⟩

/-! ### Counting the open jobs -/

theorem sent_set {α} {f : ℕ → Phase α} (h : {v | (f v).isSent}.Finite) (d x) :
    {v | (update f d x v).isSent}.Finite ∧
      sent (update f d x) + (f d).isSent.toNat = sent f + x.isSent.toNat := by
  have e : {v | (update f d x v).isSent} \ {d} = {v | (f v).isSent} \ {d} := by
    ext v; by_cases q : v = d <;> simp [q]
  have fi : {v | (update f d x v).isSent}.Finite := Set.Finite.of_diff (e ▸ h.diff) (Set.finite_singleton d)
  have u : ∀ s : Set ℕ, s.Finite → s.ncard = (s \ {d}).ncard + if d ∈ s then 1 else 0 := fun s hs => by
    split
    · rw [Set.ncard_diff_singleton_add_one ‹_› hs]
    · rw [Set.diff_singleton_eq_self ‹_›]; rfl
  refine ⟨fi, ?_⟩
  rw [sent, sent, u _ fi, u _ h, e]
  cases a : (f d).isSent <;> cases a' : x.isSent <;> simp [a, a']

/-! ### One call of the code -/

theorem begin_ok (O : Ops I Bridge.once) {y : Call} {e : Host} {rc : V} {G} (w : WF h) (i : h.wait = .Nothing)
    (r : Returns I Bridge.once h G y) : ∃ s h' G' rec,
    val (begin I Bridge.once h (if e.read then some rc else none) y G) = some (s, h', G') ∧ WF h' ∧
      Read (if e.read then some rc else none) rec ∧ Begins I Bridge.once h G rec y s h' G' := by
  obtain ⟨⟨s, h', G'⟩, a, w', rec, z⟩ := WP.spec_imp_exists (O.begin h (if e.read then some rc else none) y G w i r)
  exact ⟨s, h', G', rec, by rw [a, val_ok], w', z⟩

/-- A call whose first turn does not depend on the coins. -/
theorem run_const {y : Call} {e : Host} {rc : V} {s h'}
    (a : ∀ G, ∃ G', val (begin I Bridge.once h (if e.read then some rc else none) y G) = some (s, h', G')) :
    (run (Q := Q) (R := R) I h rc y e).eval H = PMF.pure (finish I [e.first, e.second] (s, h') rc) := by
  choose f a using a
  simp only [run, a, eval_map, eval_coin, Option.bind_some]
  exact PMF.map_const ..

theorem Here.read (a : Here p d out) {e : Host} {rec} (r : Read (if e.read then some p.record else none) rec) :
    if e.read then ∃ z, rec = some z ∧ Holds p.record.val z.period.val z.count.val else rec = none := by
  obtain ⟨per, cnt, q, -⟩ := a.record
  split <;> rename_i z
  · rw [if_pos z] at r
    obtain ⟨y, rfl, rfl, rfl⟩ := q.read r
    exact ⟨y, rfl, q⟩
  · rw [if_neg z] at r
    cases rec with
    | none => rfl
    | some x => obtain ⟨_, ⟨⟩, -⟩ := r

/-- A new period, seen by Blind or Finalize. -/
theorem Paired.renew {v k z y h₁} (a : Here p d out) (t : Paired ρ c p.job d.period v h k num x)
    (q : Holds p.record.val z.period.val z.count.val) (r : Renews h z p.clock y h₁) :
    y.period.val = d.period * g.period.val ∧ y.count.val = d.count.val ∧ h₁.era = y.period ∧
    h₁ = { h with era := h₁.era, spent := h₁.spent } ∧
    Paired ρ c p.job d.period v h₁ (if k.era < d.period then { k with era := d.period, due := 0 } else k) num
      (if k.era < d.period then { x with spent := 0 } else x) := by
  obtain ⟨per, cnt, q', -, le, ec⟩ := a.record
  obtain ⟨rfl, rfl⟩ : per = z.period.val ∧ cnt = z.count.val :=
    ⟨q'.words.1.symm.trans q.words.1, q'.words.2.symm.trans q.words.2⟩
  obtain ⟨r, rfl⟩ := r
  have o := t.obj
  simp only [current, o.same.2.2.2.2.1, ← a.period] at r
  have yp : y.period.val = d.period * g.period.val ∧ y.count.val = d.count.val := by
    rw [ec]; split at r <;> simp only [Prod.mk.injEq] at r <;> simp [*] <;> omega
  have e := t.era
  have du := t.due
  have sp := o.spent
  have pos := ρ.period
  have w₀ : WF { h with era := y.period, spent := 0#u64 } :=
    { o.wf with spent := by simp, wait := fun n => (n o.calm).elim }
  have lt : h.era < y.period ↔ h.era.val < y.period.val := by scalar_tac
  have mu := Nat.mul_le_mul_right g.period.val e.1
  refine ⟨yp.1, yp.2, by split; exacts [rfl, UScalar.eq_of_val_eq (by have := mt lt.2 ‹_›; have := e.2.1; have := yp.1; omega)], by split <;> rfl, ?_⟩
  by_cases n : k.era < d.period
  · have := Nat.mul_lt_mul_of_pos_right n pos
    simp only [n, if_true]
    split <;> rename_i z'
    · exact ⟨{ o with wf := w₀, spent := rfl }, t.jobs, ⟨le_rfl, yp.1.le, .inr rfl⟩, le_rfl⟩
    · have := mt lt.2 z'; have := e.2.1; have := yp.1; omega
  · simp only [n, if_false]
    split <;> rename_i z'
    · have k' : k.era = d.period := by omega
      have s0 : h.spent.val = 0 := e.2.2.resolve_left fun f => by
        have := lt.1 z'; have := yp.1; rw [k'] at f; omega
      exact ⟨{ o with wf := w₀, spent := sp.trans s0 }, t.jobs, ⟨e.1, by rw [k']; exact yp.1.le, .inr rfl⟩, du⟩
    · exact t

end Sylvanite.Ind.Shipped
