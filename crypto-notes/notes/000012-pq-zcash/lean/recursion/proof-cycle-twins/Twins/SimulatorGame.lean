import Twins.SimulatedExtraction
import Twins.UniformFunction
/-! # A game with a simulator that hides first-level leaves. Definitions only. -/
open Classical
noncomputable section
namespace LazyTwins
variable {T : Ty} {Sl : Type} {N : ℕ}
/-- Adversary, validators and challenger as one program: open calls, the step-1 message of an attempt, calls of a leaf under the
next fresh salt (the program sees the value only), and showing the salt number i. -/
inductive SG (T : Ty) (Sl : Type) (N : ℕ)
  | stop | call (c : T.C) (k : T.V → SG T Sl N) | ask (r : T.M) (k : SG T Sl N)
  | hide (f : Sl → T.C) (k : T.V → SG T Sl N) | shw (i : Fin N) (k : Sl → SG T Sl N)
/-- attempts, salts used, salts closed for good, open calls -/
structure Pb (T : Ty) where (rq : List T.M) (n lo : ℕ) (Hs : Log T.C T.V)
/-- hidden cells, the full log, and the flag of the hidden-leaf event -/
structure St (T : Ty) (N : ℕ) where (pb : Pb T) (hs : List (Fin N × T.C)) (D : Log T.C T.V) (bad : Prop)
def put {C V} (D : Log C V) (c : C) (v : V) : Log C V := if get D c = none then (c, v) :: D else D
namespace Sys
variable (S : Sys T)
/-- c is a proof step on a chain of open calls whose step 1 is that of an attempt -/
def Own (b : Pb T) (c : T.C) : Prop := ∃ d t p y, S.Ch b.Hs (.inl d) (fun _ _ _ => ()) t p ∧
  S.parse c = some (.step (.inl d) t.length p y) ∧ ∃ x ∈ (y :: t.map (·.1)).getLast?, x ∈ b.rq
/-- Any other proof step closes all salts: attempts are atomic. -/
def pcall (b : Pb T) (c : T.C) (v : T.V) : Pb T := { b with
  Hs := (c, v) :: b.Hs, lo := if (∃ d n, S.cls c = .step (.inl d) n) ∧ ¬ S.Own b c then b.n else b.lo }
def scall (s : St T N) (c : T.C) (v : T.V) : St T N :=
  ⟨S.pcall s.pb c v, s.hs, put s.D c v, s.bad ∨ ∃ i, (i, c) ∈ s.hs⟩
def shide (s : St T N) (i : Fin N) (c : T.C) (v : T.V) : St T N :=
  ⟨{ s.pb with n := s.pb.n + 1 }, (i, c) :: s.hs, put s.D c v, s.bad ∨ get s.D c ≠ none⟩
def sask (s : St T N) (r : T.M) : St T N := { s with pb := { s.pb with rq := r :: s.pb.rq } }
def sshw (s : St T N) (i : Fin N) : St T N := { s with hs := s.hs.filter (·.1 ≠ i) }
/-- The game on the salts ω. It ends after N salts, and if a closed or unused salt is asked for. -/
def play (ω : Fin N → Sl) : SG T Sl N → St T N → P T (St T N)
  | .stop, s => .ret s
  | .call c k, s => .call c fun v => play ω (k v) (S.scall s c v)
  | .ask r k, s => play ω k (sask s r)
  | .hide f k, s => if h : s.pb.n < N then
      .call (f (ω ⟨_, h⟩)) fun v => play ω (k v) (shide s ⟨_, h⟩ (f (ω ⟨_, h⟩)) v) else .ret s
  | .shw i k, s => if s.pb.lo ≤ i ∧ i < s.pb.n then play ω (k (ω i)) (sshw s i) else .ret s
/-- replay on the answers B, up to the first call that B does not answer -/
def adv (ω : Fin N → Sl) (B : T.C → Option T.V) : SG T Sl N → St T N → SG T Sl N × St T N
  | .stop, s => (.stop, s)
  | .call c k, s => match B c with | none => (.call c k, s) | some v => adv ω B (k v) (S.scall s c v)
  | .ask r k, s => adv ω B k (sask s r)
  | .hide f k, s => if h : s.pb.n < N then match B (f (ω ⟨_, h⟩)) with
      | none => (.hide f k, s) | some v => adv ω B (k v) (shide s ⟨_, h⟩ (f (ω ⟨_, h⟩)) v) else (.stop, s)
  | .shw i k, s => if s.pb.lo ≤ i ∧ i < s.pb.n then adv ω B (k (ω i)) (sshw s i) else (.stop, s)
def st0 (D0 : L T) : St T N := ⟨⟨[], 0, 0, D0⟩, [], D0, False⟩
/-- the state of the game at the last time its log is F -/
def now (ω : Fin N → Sl) (G : SG T Sl N) (D0 F : L T) : St T N := (S.adv ω (get F) G (st0 D0)).2
/-- attempts count at the moment F only if they began before its last new call -/
def marks (ω : Fin N → Sl) (G : SG T Sl N) (D0 : L T) (brn : T.Id → T.W → Prop) : Marks T :=
  ⟨fun F c => ∃ i, (i, c) ∈ (S.now ω G D0 F).hs, fun F => S.Own (S.now ω G D0 F).pb,
    fun F r => r ∈ (S.now ω G D0 F.tail).pb.rq, brn⟩
/-- Hidden cells are tree cells, a cell has at most a share η of the salts, and at most q calls are
hidden or open and outside l. -/
def Salted [Fintype Sl] (η : ℝ) : SG T Sl N → List T.C → ℕ → Prop
  | .stop, _, _ => True
  | .call c k, l, q => if c ∈ l then ∀ v, Salted η (k v) l q else 0 < q ∧ ∀ v, Salted η (k v) (c :: l) (q - 1)
  | .ask _ k, l, q => Salted η k l q
  | .hide f k, l, q => (∀ s, ∃ d i, S.cls (f s) = .node d i) ∧ (∀ c, dens (f · = c) ≤ η) ∧ 0 < q ∧
      ∀ v, Salted η (k v) l (q - 1)
  | .shw _ k, l, q => ∀ s, Salted η (k s) l q
end Sys
/-- A leaf shows its index: the leaf under salt number n has the index τ n. -/
def SG.Tagged {X} (ix : T.C → X) (τ : ℕ → X) : SG T Sl N → ℕ → Prop
  | .stop, _ => True
  | .call _ k, n => ∀ v, (k v).Tagged ix τ n
  | .ask _ k, n => k.Tagged ix τ n
  | .hide f k, n => (∀ s, ix (f s) = τ n) ∧ ∀ v, (k v).Tagged ix τ (n + 1)
  | .shw _ k, n => ∀ s, (k s).Tagged ix τ n
/-- The programmed game: first-level leaves are blanks with fresh private values; filling writes one into O. -/
inductive PG (T : Ty) (N : ℕ)
  | stop | call (c : T.C) (k : T.V → PG T N) | ask (r : T.M) (k : PG T N)
  | blank (k : T.V → PG T N) | fill (i : Fin N) (c : Option T.C) (k : PG T N)
/-- the game G on the salts ω, programmed; hs: the leaves so far -/
def SG.prog (ω : Fin N → Sl) : SG T Sl N → ℕ → Log (Fin N) T.C → PG T N
  | .stop, _, _ => .stop
  | .call c k, n, hs => .call c fun v => (k v).prog ω n hs
  | .ask r k, n, hs => .ask r (k.prog ω n hs)
  | .hide f k, n, hs => if h : n < N then .blank fun v => (k v).prog ω (n + 1) ((⟨n, h⟩, f (ω ⟨n, h⟩)) :: hs) else .stop
  | .shw i k, n, hs => .fill i (get hs i) ((k (ω i)).prog ω n hs)
/-- the log without blanks -/
def filled (Z : Log (T.C ⊕ ℕ) T.V) : Log T.C T.V := Z.filterMap fun e => e.1.getLeft?.map (·, e.2)
/-- The chance that U (attempts begun before the last new entry, log without blanks) ever holds. -/
def Sys.val [Fintype T.V] (S : Sys T) (U : List T.M → Log T.C T.V → Prop) :
    PG T N → Pb T → List T.M → Log (T.C ⊕ ℕ) T.V → ℝ
  | .stop, _, r, Z => if U r (filled Z) then 1 else 0
  | .call c k, b, r, Z => match get (filled Z) c with
    | some v => val S U (k v) (S.pcall b c v) r Z
    | none => if U r (filled Z) then 1 else avg fun v => val S U (k v) (S.pcall b c v) b.rq ((.inl c, v) :: Z)
  | .ask y k, b, r, Z => val S U k { b with rq := y :: b.rq } r Z
  | .blank k, b, r, Z => if U r (filled Z) then 1 else
      avg fun v => val S U (k v) { b with n := b.n + 1 } b.rq ((.inr b.n, v) :: Z)
  | .fill i c k, b, r, Z => if b.lo ≤ i ∧ i < b.n then
      val S U k b r (Z.map fun e => if e.1 = .inr i then ((c.map .inl).getD e.1, e.2) else e)
    else if U r (filled Z) then 1 else 0
/-- the branch event on a public log Pd, with attempts r -/
def Sys.UsesOn (S : Sys T) (brn : T.Id → T.W → Prop) (r : List T.M) (Pd : Log T.C T.V) : Prop :=
  S.Uses ⟨fun _ _ => False, fun _ _ => False, fun _ y => y ∈ r, brn⟩ Pd
end LazyTwins
