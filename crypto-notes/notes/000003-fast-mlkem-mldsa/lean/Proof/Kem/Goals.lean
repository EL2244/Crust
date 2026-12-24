import Proof.Top.All
import Proof.Kem.ExpectSound
import Proof.Kem.Quiet
/-! # From the checker's result on a tree to the contract of a function -/
namespace PQ.Kem
open Top Isa.Sym Spec Spec.Kem Math.Dsa
open Spec.Keccak (little)
variable [Perm]

def segOf : Str → Option Seg
  | [.seg s] => if s.n = 0 then none else some s
  | _ => none

def Goal.env (g : Goal) : Names := Names.push ⟨0, .nil, .nil⟩ g.names

/-- The atoms of the states after absorbing. -/
def opened : List (Nat × Nat × Str) → Make (List Nat)
  | [] => .pure []
  | e :: r => (absorbed e.1 e.2.1 e.2.2).bind fun s => (opened r).bind fun l => .pure (atomOf s :: l)

def verdict (T : Target) (table : List Nat → Option Call) (sig : List Nat → Sig) (t : Tree) (g : Goal × State) : Bool :=
  let x := opened g.1.hashed g.2
  (all segOf g.1.shown).any fun D =>
    (quiet (rules T table) ((deps x.1).open sig (shows x.1 table)) t x.2 g.1.env (x.1.map (⟨·, 0, 0⟩) ++ D)).any (·.2.all g.1.ok)

variable {τ ρ : List Bytes} {T : Target}

def Want.Is (T : Target) (τ : List Bytes) : Want → Bytes → Prop
  | .bytes x, b => b = x.bytes τ
  | .poly s t, b => (T.form s).Holds b (t.eval τ)
  | .one, b => little b = 1

def Met (T : Target) (τ : List Bytes) : List Want → List Bytes → Prop
  | [], [] => True
  | w :: r, b :: t => w.Is T τ b ∧ Met T τ r t
  | _, _ => False

theorem allOk_ok {S} (h : Ok T τ S) : ∀ {w v b}, allOk S w v = true → Mts τ v b → Met T τ w b
  | [], [], [], _, _ => trivial
  | w :: _, v :: _, b :: _, e, m => by
    simp only [allOk, Bool.and_eq_true] at e
    refine ⟨?_, allOk_ok h e.2 m.2⟩
    have e := e.1
    cases w <;> simp only [Want.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at e
    · exact (e.2 ▸ m.1).eq e.1
    · exact (heldIn_ok h e m.1).2
    · show little b = 1
      rw [m.1.eq e.1]
      exact e.2.elim (fun c => c ▸ nat_const 1 8) (h.value m.1.below)

def Sds (τ : List Bytes) : List Str → List Bytes → Prop
  | [], [] => True
  | x :: r, b :: t => Sd τ x b ∧ Sds τ r t
  | _, _ => False

def Hds (τ : List Bytes) : List (Nat × Nat × Str) → List Hash → Prop
  | [], [] => True
  | x :: r, h :: t => (0 < x.1 ∧ h.1 = x.1 ∧ h.2.1 = .ofNat 8 x.2.1 ∧ Sd τ x.2.2 h.2.2) ∧ Hds τ r t
  | _, _ => False

omit [Perm] in
theorem Sds.mono : ∀ {l b}, Sds τ l b → ∀ ρ, Sds (τ ++ ρ) l b
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, ρ => ⟨h.1.mono ρ, h.2.mono ρ⟩

omit [Perm] in
theorem Hds.mono : ∀ {l b}, Hds τ l b → ∀ ρ, Hds (τ ++ ρ) l b
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, ρ => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.mono ρ⟩, h.2.mono ρ⟩

omit [Perm] in
theorem Hds.append : ∀ {l b l' b'}, Hds τ l b → Hds τ l' b' → Hds τ (l ++ l') (b ++ b')
  | [], [], _, _, _, k => k
  | _ :: _, _ :: _, _, _, h, k => ⟨h.1, h.2.append k⟩

omit [Perm] in
theorem Hds.flatMap {f g} (h : ∀ i : Nat, Hds τ (f i) (g i)) : ∀ l : List Nat, Hds τ (l.flatMap f) (l.flatMap g)
  | [] => trivial
  | i :: r => (h i).append (flatMap h r)

/-- The atoms hold states, and these are followed by the states of the hashes. -/
def Opens (π : Perm) (τ : List Bytes) (O : List Nat) (hs : List Hash) : Prop :=
  O.map (later π τ) = hs.map Hash.states ∧ ∀ k ∈ O, k < τ.length ∧ τ.getD k [] = stateBytes (later π τ k 0)

omit [Perm] in
theorem Opens.cons {π : Perm} {a O r u m hs} (l : a < τ.length) (s : τ.getD a [] = stateBytes (Keccak.absorb r (Keccak.pad r u m)))
    (k : Opens π (τ ++ ρ) O hs) : Opens π (τ ++ ρ) (a :: O) ((r, u, m) :: hs) := by
  have e : later π (τ ++ ρ) a = Hash.states (r, u, m) := funext fun n => by rw [later, getD_old l, s, lanes_stateBytes (length_absorb ..), Hash.states]
  refine ⟨by rw [List.map_cons, List.map_cons, e, k.1], List.forall_mem_cons.2 ⟨⟨by simp; omega, ?_⟩, k.2⟩⟩
  rw [e, getD_old l, s, Hash.states, Nat.repeat]

theorem opened_ok : ∀ {l hs τ}, Hds τ l hs → Makes T (opened l) τ (Opens ‹_› · · hs)
  | [], [], _, _ => .pure ⟨rfl, nofun⟩
  | _ :: _, (_, _, _) :: _, _, ⟨⟨p, e1, e2, m⟩, h⟩ => by
    cases e1; cases e2
    rw [opened]
    refine .bind (absorbed_ok p m) fun ρ _ ⟨a, ea, l, s⟩ => .bind (opened_ok (h.mono ρ)) fun _ _ k => .pure ?_
    subst ea
    exact k.cons l s

/-- The atoms of the goal have values that match the inputs, and the goal then implies `post`, or `fails` if the input is invalid. -/
def Ready (T : Target) (g : Goal × State) (ins seen : List Bytes) (hs : List Hash) (post : List Bytes → Prop) (fails : Prop) : Prop :=
  ∃ τ, Ok T τ g.2 ∧ Mts τ g.1.names ins ∧ Sds τ g.1.shown seen ∧ Hds τ g.1.hashed hs ∧ ∀ ρ,
    (g.1.valid.Holds (sem T).sponge (τ ++ ρ) → ∀ v, Met T (τ ++ ρ) g.1.wants v → post v) ∧ (¬g.1.valid.Holds (sem T).sponge (τ ++ ρ) → fails)

omit [Perm] in
theorem named {g : Goal} {ins} (m : Mts τ g.names ins) : Named τ ins g.env :=
  Named.push (σ := []) ⟨rfl, nofun, nofun⟩ m

variable {table : List Nat → Option Call} {M : List Nat → Meaning} {sig : List Nat → Sig} {t : Tree} {g : Goal × State}

theorem good_of (hM : ∀ tag c, table tag = some c → ∃ s, M tag = c.meaning T s) (v : verdict T table sig t g = true)
    {ins seen hs post fails} (r : Ready T g ins seen hs post fails) : Good M t ins fun c o => if c = 0 then post o else fails := by
  simp only [verdict, Option.any_eq_true, List.all_eq_true] at v
  obtain ⟨D, _, y, e, ok⟩ := v
  obtain ⟨τ, h, m, _, q, k⟩ := r
  obtain ⟨ε, h, -⟩ := opened_ok q _ h
  refine (walk_sound (rules_ok hM) t (quiet_walk t e) h (named (m.mono ε))).mono fun c o p => ?_
  obtain ⟨l, hl, ρ, rfl, i, mv⟩ := p.ends
  have := ok l hl
  rw [List.append_assoc] at i mv
  unfold Goal.ok at this
  split <;> rename_i z <;> simp only [z, ite_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at this
  · exact (k _).1 ((i.known.value this.1).2 rfl) o (allOk_ok i this.2 mv)
  · exact (k _).2 fun c => Bool.noConfusion ((i.known.value this).1 c)

omit [Perm] in
theorem same_of {υ : List Bytes} : ∀ {l D s}, all segOf l = some D → Sds τ l s → Sds υ l s →
    ∀ x ∈ D, x.a < τ.length ∧ Str.bytes τ [.seg x] = Str.bytes υ [.seg x] ∧ (x.n = 0 → τ.getD x.a [] = υ.getD x.a [])
  | [], _, _, e, _, _ => by cases e; nofun
  | l :: _, _, _ :: _, e, a, b => by
    obtain ⟨s, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨r, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    refine List.forall_mem_cons.2 ⟨?_, same_of e2 a.2 b.2⟩
    unfold segOf at e1
    split at e1
    · split at e1 <;> cases e1
      exact ⟨by simpa [Str.below] using a.1.1, a.1.bytes.trans b.1.bytes.symm, fun c => absurd c ‹_›⟩
    · cases e1

omit M [Perm] in
theorem calm_of {M : Perm → List Nat → Meaning} (hM : ∀ tag c, table tag = some c → ∃ s, ∀ π : Perm, M π tag = c.meaning T s)
    (hs : ∀ π tag, (M π tag).sig.params = (sig tag).params) (v : verdict T table sig t g = true) (C : Perm → List Bytes → Prop)
    (look : Perm → List Bytes → List Bytes × View)
    (r : ∀ (π : Perm) ins, C π ins → ∃ l post fails, (look π ins).2 = .inr (l.map Hash.states) ∧ Ready T g ins (look π ins).1 l post fails) :
    ∃ ω : List Bytes × View → Nat → Obs, ∀ π σ Φ, C π σ → Good (M π) t σ Φ → Calm (M π) (some (ω (look π σ))) t σ 0 fun c v _ => Φ c v := by
  simp only [verdict, Option.any_eq_true] at v
  obtain ⟨D, hD, y, e, _⟩ := v
  refine calm_of_quiet (semAt · T) M (Alike · · _) (fun π => rules_ok fun t c e => (hM t c e).imp fun _ h => h π) (fun _ _ => open_ok hM hs) e C look
    fun π π' σ κ a b s => ?_
  obtain ⟨_, _, _, v, τ, h, m, p, q, _⟩ := r π σ a
  obtain ⟨_, _, _, v', υ, h', m', p', q', _⟩ := r π' κ b
  obtain ⟨ρ, h, o⟩ := @opened_ok π _ _ _ _ q _ h
  obtain ⟨ε, h', o'⟩ := @opened_ok π' _ _ _ _ q' _ h'
  have same := List.map_inj_left.1 (o.1.trans ((Sum.inr.inj (v.symm.trans (s ▸ v'))).trans o'.1.symm))
  refine ⟨_, _, ⟨h, h', fun x hx => ?_, fun k hk => ⟨(o.2 k hk).1, (o'.2 k hk).1, same k hk⟩⟩, named (m.mono ρ), named (m'.mono ε)⟩
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact ⟨(o.2 k hk).1, rfl, fun _ => by rw [(o.2 k hk).2, (o'.2 k hk).2, same k hk]⟩
  · exact same_of hD (p.mono ρ) (s ▸ p'.mono ε) x hx

end PQ.Kem
