import Rime.Counted.Proof.Upper.Call
import Rime.Counted.Proof.Upper.Rep
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Protocol
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {v : Val} {c c' c'' c₁ c₂ c₃ c₄ : Code} {a a' b k m n n' n'' n₁ n₂ n₃ n₄ s : ℕ}
  {α β : Type} {J : Port (Keygen.Op x.T) Keygen.Op.Reply} [U : Under J θ φ] [L : Lends E x φ] {i j : Party x.G}

omit U L in
theorem exCase {Q : Type} {R : Q → Type} {J : Port Q R} {P : Prop} {q : Prog Q R α} {r : Cost.Rep α} (h : Ev E v P (sized b) c m)
    (yes : P → Cost.Ex E δ J v q r c' n) (no : ¬ P → Cost.Ex E δ J v q r c'' n') : Cost.Ex E δ J v q r (.ite c c' c'') (m + max n n' + 1) :=
  ⟨Sim.test h (fun _ _ g => (yes g).out.mono fun _ _ _ u => ⟨u.1, by have := u.2; simp only; omega⟩)
    fun _ _ g => (no g).out.mono fun _ _ _ u => ⟨u.1, by have := u.2; simp only; omega⟩⟩
omit U L in
theorem nothing {r : Cost.Rep α} : Cost.Ex E δ J v (pure none) (maybe r) (.num 0) 1 := ⟨.ret ⟨rfl, le_rfl⟩⟩
omit U L in
theorem testThen {P : Prop} {q : W x.T β} {r : Cost.Rep β} (h : Ev E v P (sized b) c n) (h' : P → Cost.Ex E δ J v q.run (maybe r) c' n') :
    Cost.Ex E δ J v (text i m (test P) >>= fun _ => q).run (maybe r) (.ite c c' (.num 0)) (n + max n' 1 + 1) :=
  exCase h (fun g => by unfold test; rw [if_pos g]; exact h' g) fun g => by unfold test; rw [if_neg g]; exact nothing
omit U L in
theorem textThen {P : Prop} {q : Y x.T α} {f : α → W x.T β} {r : Cost.Rep β} (h : Ev E v P (sized b) c n)
    (h' : P → Cost.Ex E δ J v (text i m q >>= f).run (maybe r) c' n') :
    Cost.Ex E δ J v (text i m (test P >>= fun _ => q) >>= f).run (maybe r) (.ite c c' (.num 0)) (n + max n' 1 + 1) :=
  exCase h (fun g => by unfold test; rw [if_pos g]; exact h' g) fun g => by unfold test; rw [if_neg g]; exact nothing
omit U L in
theorem textLast {P : Prop} {q : Y x.T α} {r : Cost.Rep α} (h : Ev E v P (sized b) c n) (h' : P → Cost.Ex E δ J v (text i m q).run (maybe r) c' n') :
    Cost.Ex E δ J v (text i m (test P >>= fun _ => q)).run (maybe r) (.ite c c' (.num 0)) (n + max n' 1 + 1) :=
  exCase h (fun g => by unfold test; rw [if_pos g]; exact h' g) fun g => by unfold test; rw [if_neg g]; exact nothing

section
variable {P : Prop} [h : WantCode E v P b c n] {r : Cost.Rep β}
include h
omit L in
include U in
theorem keptI {q : W x.T β} (h' : P → Cost.Ex E δ J v q.run (maybe r) c' n') :
    Cost.Ex E δ J v (Keygen.keep P >>= fun _ => q).run (maybe r) (.ite c c' quitC) (n + max n' (20 + φ.op) + 1) := keepThen h.out h'
omit U L
theorem passI {q : W x.T β} (h' : P → Cost.Ex E δ J v q.run (maybe r) c' n') :
    Cost.Ex E δ J v (text i m (test P) >>= fun _ => q).run (maybe r) (.ite c c' (.num 0)) (n + max n' 1 + 1) := testThen h.out h'
theorem textI {q : Y x.T α} {f : α → W x.T β} (h' : P → Cost.Ex E δ J v (text i m q >>= f).run (maybe r) c' n') :
    Cost.Ex E δ J v (text i m (test P >>= fun _ => q) >>= f).run (maybe r) (.ite c c' (.num 0)) (n + max n' 1 + 1) := textThen h.out h'
theorem lastI {q : Y x.T β} (h' : P → Cost.Ex E δ J v (text i m q).run (maybe r) c' n') :
    Cost.Ex E δ J v (text i m (test P >>= fun _ => q)).run (maybe r) (.ite c c' (.num 0)) (n + max n' 1 + 1) := textLast h.out h'
theorem caseI {d : Decidable P} {q q' : W x.T β} (h' : P → Cost.Ex E δ J v q.run (maybe r) c' n') (h'' : ¬ P → Cost.Ex E δ J v q'.run (maybe r) c'' n'') :
    Cost.Ex E δ J v (@ite _ P d q q').run (maybe r) (.ite c c' c'') (n + max n' n'' + 1) :=
  exCase h.out (fun g => by rw [if_pos g]; exact h' g) fun g => by rw [if_neg g]; exact h'' g
end
omit U L in
theorem elimI {o : Option α} {q : W x.T β} {f : α → W x.T β} {T r r'} [h : Ev E v o T c n] [u : AsMaybe T r] (h' : Cost.Ex E δ J v q.run (maybe r') c' n')
    (h'' : ∀ z : Cost.Held r, Cost.Ex E δ J (pair v z.w) (f z.a).run (maybe r') c'' n'') :
    Cost.Ex E δ J v (o.elim q f).run (maybe r') (Cost.orElse c c'' c') (n + max n' n'' + 11) :=
  Ex.optElim (h := Ex.elim (f := fun _ => maybe r') (h := h.as (u.out o)) (h' := h') (h'' := h''))
include U L in
theorem inText {q : Y x.T α} {r} [hi : WantCode E v i a c' n'] [hm : WantCode E v m a' c'' n''] [Le a' 301] (h : Cost.Ex E δ (textPort θ φ) v q.run r c n) :
    Cost.Ex E δ J v (text i m q).run r (viaCode c (.pair c' c'') (routing x)) (n + (n' + n'' + 1) + 6) := exText (h := h) (hi := hi.out) (hm := hm.out)

def among (l : List (Party x.G)) : Cost.Rep (Party x.G) := fun j w => sized 4 j w ∧ j ∈ l
instance (priority := 460) sizedAmong {l} [h : Ev E v j (among l) c n] : Ev E v j (sized 4) c n := h.as fun _ g => g.1
omit U L in
theorem many_among {r : Cost.Rep α} {P : α → Prop} : ∀ {l : List α} {k w}, (∀ y ∈ l, P y) → many r k l w → many (fun y u => r y u ∧ P y) k l w
  | [], _, _, _, g => many_nil.2 (many_nil.1 g)
  | y :: l, _, _, e, g => by
    obtain ⟨u, t, rfl, a, b⟩ := g.split
    exact (many.cons (r := fun y u => r y u ∧ P y) ⟨a, e y (by simp)⟩ (many_among (fun z h => e z (by simp [h])) b)).le g.1
include L in
theorem ev_below (h : Ev E v i (sized a) c n) :
    Ev E v (below i) (many (among (below i)) 4) (atParty (Protocol.fixed (below (G := x.G)) 111) c) (n + 111 + 45) :=
  (evBelow (h := h)).as fun _ g => many_among (P := (· ∈ below i)) (fun _ => id) g
abbrev Sent (i : Party x.G) (f : Party x.G → Parcel x.G) : Prop := ∀ j ∈ below i, (f j).2.length = (sent j i).length
include L in
theorem ev_parcel {f : Party x.G → B 1568 × List Key} (h : Ev E v f (sized a) c n) (h' : Ev E v j (among (below i)) c' n') (t : Sent i f) :
    Ev E v (f j) (both (sized 12546) (many (sized 258) 6)) (atParty c c') (n + n' + 45) :=
  have : Source v f := ⟨⟩
  let ⟨_, g⟩ := held_of h'
  (evAtCode (h := h) (h' := sizedAmong)).as fun _ u =>
    u.1 ▸ ⟨fits _, many_snug (E := E) ((t j g.2).trans_le ((sent_le L.row j i).trans hold_le))⟩
section
variable {f : Party x.G → B 1568 × List Key} (h : Ev E v f (sized a) c n)
include L h
theorem ev_keys (h' : Ev E v j (among (below i)) c' n') (t : Sent i f) : Ev E v (f j).2 (many (sized 258) 6) (.comp .snd (atParty c c'))
    (n + n' + 45 + 1 + 1) := (ev_parcel h h' t).comp (c' := .snd) (m' := 1) fun w g => ⟨w.snd, 1, rfl, g.2, le_rfl⟩
theorem ev_anyKeys (h' : Ev E v j (sized b) c' n') : Ev E v (f j).2 (many (sized 258) a) (.comp .snd (atParty c c')) (n + n' + 45 + 1 + 1) :=
  have : Source v f := ⟨⟩
  (evAtCode (h := h) (h' := h')).comp (c' := .snd) (m' := 1) (r' := many (sized 258) a) fun w g => ⟨w.snd, 1, rfl, by
    obtain ⟨rfl, g⟩ := g; exact many_snug (E := E) ((many_of_code _ le_rfl).2.le.trans (le_pair g).2), le_rfl⟩
theorem ev_ct (h' : Ev E v j (sized b) c' n') : Ev E v (f j).1 (sized 12546) (.comp .fst (atParty c c')) (n + n' + 45 + 1 + 1) :=
  have : Source v f := ⟨⟩
  (evAtCode (h := h) (h' := h')).comp (c' := .fst) (m' := 1) (r' := sized 12546) fun w g => ⟨w.fst, 1, rfl, by obtain ⟨rfl, g⟩ := g; exact fits (f j).1, le_rfl⟩
end
include L in
theorem third_ok {e : Party x.G → ThirdEntry x.G} (h : ∀ j, (e j).tags.length = (above j).length) (h' : ∀ j, Rime.Listed j (e j).pairIds (e j).sessionKey ∧
    (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length) : listed third e (code e) :=
  Protocol.listed_code fun j => ⟨rfl, (h j).trans_le (above_le L.row j), (listed_ok L.row (h' j).1).1, (listed_ok L.row (h' j).1).2,
    fun y g => (images_ok L.row (h' j).2 y g).trans (by decide)⟩

instance (priority := 1200) lateThree {R : Keygen.Run x.G} {r} [h : Ev E v R.three (table r) c n] [h' : Ev E v j (sized a) c' n'] :
    Ev E v (R.three j) r (ap .get c c') (n + n' + 1 + 2 * a + 1) := ev_read h h'
instance (priority := 1200) lateCertified {R : Keygen.Run x.G} {r} [h : Ev E v R.sealed (table r) c n] [h' : Ev E v j (sized a) c' n'] :
    Ev E v (R.sealed j) r (ap .get c c') (n + n' + 1 + 2 * a + 1) := ev_read h h'
instance (priority := 1200) lateRest {R : Keygen.Run x.G} {r} [h : Ev E v R.rest (table (table r)) c n] [h' : Ev E v j (sized a) c' n']
    [h'' : Ev E v i (sized b) c'' n''] : Ev E v (R.rest j i) r (ap .get (ap .get c c') c'') (n + n' + 1 + 2 * a + 1 + n'' + 1 + 2 * b + 1) :=
  ev_read (ev_read h h') h''

def skip : ℕ → Code | 0 => .fst | k + 1 => .comp .snd (skip k)
instance : Sized (skip k) (2 * k + 1) := ⟨by induction k with | zero => rfl | succ k h => simp only [skip, Code.size]; omega⟩
def tail : ℕ → Val → Val | 0, w => w | k + 1, w => (tail k w).snd
omit U L in
theorem run_skip {s t : Val} : ∀ k, run E (skip k) (pair s t) = pure (tail k s, 2 * k + 1)
  | 0 => rfl | k + 1 => by rw [skip, run, run_skip k]; exact congrArg (fun j => (pure ((tail k s).snd, j) : Cost.Run _)) (by omega)
omit U L in
theorem ev_tail {s t : Val} {y : α} {r : Cost.Rep α} (k : ℕ) (h : r y (tail k s)) : Ev E (pair s t) y r (skip k) (2 * k + 1) := ⟨_, _, run_skip k, h, le_rfl⟩
omit U L in
theorem ev_cell {s t : Val} {y : α} {r : Cost.Rep α} (k : ℕ) (h : r y (tail k s).fst) : Ev E (pair s t) y r (.comp .fst (skip k)) (2 * k + 3) :=
  ⟨_, 2 * k + 1 + 1 + 1, by rw [run, run_skip]; rfl, h, le_rfl⟩
end Rime.Counted.Upper
