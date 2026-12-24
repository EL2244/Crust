import MoulinCores.Proof.Engine.KeyedFirst.Right
import MoulinCores.Proof.Engine.Keyed.Loops
import SeedEngine.Keyed.Proof.EachKey

/-! # First kind on keys: the counts -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot Twin Table With look cover)
open MoulinCores.Wire (Rings)
open Frame.Supply (Port Post moves quiet)
open Run.Stack Enters Loops
open First.Swap (hosting inCode calls_hosting calls_port calls_none onRun onWire costs_translate)
open Run.Swap (calls_aside onLeft few_aside few_serve few_less)
open First.Stack (move)

theorem calls_send {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) {Q : Type} {A : Q → Type} {o : Q ⊕ Table R → Bool} (ho : ∀ z, o (.inr z) = false)
    (c t n j) (l : Label R) {pad : p.Party → With (R := R) Q A l.Msg} {hand keys} {a : p.Party → ℕ} {b : ℕ} (hp : ∀ i, (pad i).Calls o (a i))
    (hh : ∀ i y, (hand i y).Calls o (a i)) (hk : keys.Calls o b) : (send panel c t n j l pad hand keys).Calls o (4 * ∑ i, a i + b) := by
  have pads : (each p.N fun i => if i = j then pure 0 else pad i).Calls o (∑ i, a i) := calls_each fun i => by split; exacts [trivial, hp i]
  have hands (y : Lot) : ((fun h => ∑ i, h i) <$> each p.N fun i => if i ∈ panel c \ p.signers c then hand i y else pure 0).Calls o (∑ i, a i) :=
    (calls_each fun i => by split; exacts [hh i y, trivial]).map
  have look' (z : Table R) : (look z : With (R := R) Q A _).Calls o 0 := Calls.call_zero (ho z) 0
  have last (ξ m) : (cover c ξ j l m : With (R := R) Q A _).Calls o 0 := by
    cases l
    case answer => exact (look' _).bind fun _ => (look' _).bind fun _ => Calls.pure _ 0
    all_goals trivial
  have rest (f : (p.Party → l.Msg) → l.Msg) (ξ) : ((each p.N fun i => if i = j then pure 0 else pad i) >>= fun x => cover c ξ j l (f x)).Calls o (∑ i, a i) :=
    Calls.bind_le pads (fun _ => last _ _) le_rfl
  cases l
  · exact (rest _ _).mono (by omega)
  · exact (rest _ _).mono (by omega)
  · exact Calls.bind_le (hands _) (fun _ => (hands _).bind fun _ => (hands _).bind fun _ => rest _ _) (by omega)
  · exact Calls.bind_le (hands _) (fun _ => (hands _).bind fun _ => (hands _).bind fun _ => hk.bind fun _ => rest _ _) (by omega)

variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B α : Type} {RB : B → Type} (ν : Vec 5 Short → PMF Pair) (N : Counts)
theorem calls_padFor {Q : Type} {A : Q → Type} {o : Q → Bool} {f : (z : Pad p F.Dg) → Prog Q A (z.Val F.rings)} {a c d n}
    (h : ∀ u, (f (.round a u c d)).Calls o n) (l : Label F.rings) : (padFor (m := Prog Q A) f a c d l).Calls o n := by cases l <;> exact h _
theorem calls_handFor {Q : Type} {A : Q → Type} {o : Q → Bool} {f : (z : Pad p F.Dg) → Prog Q A (z.Val F.rings)} {j l c g k n}
    (h : ∀ a b y, (f (.hand j l c a b y)).Calls o n) (y : Lot) : (handFor (m := Prog Q A) f j l c g k y).Calls o n := by cases y <;> exact h ..
theorem calls_outside {o : K.Port B ⊕ L.Key × Pad p F.Dg → Bool} {x : Prog (K.Port B) (Port.Ans RB) α} {n} (h : x.Calls (fun c => o (.inl c)) n) :
    (outside L x).Calls (inCode o) n := calls_port (via_one (fun c => Calls.call _) h)
/-- The moves that derive keys, and those that may send. -/
def derives : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party → Bool | .inr (.inr _) => true | _ => false
@[inherit_doc derives] def sends : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party → Bool
  | .inr (.inl (.late ..)) | .inr (.inl (.answer ..)) | .inr (.inl (.deposit ..)) => true | _ => false
/-- A class of moves of the underlying game. -/
def older (c : Bytes ⊕ Turn F (K.Post B) → Bool) : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party → Bool
  | .inl z => c (.inl z) | .inr (.inl x) => c (.inr x) | .inr (.inr _) => false
variable (K) in
/-- A class of calls, on the moves of the underlying game. -/
def onMove (c : Class (B := B) K) : Bytes ⊕ Turn F (K.Post B) → Bool
  | .inr (.draw _) => c.draws | .inr (.start ..) => c.starts | .inr (.engine z) => c.posts z | _ => false
/-- The class with the moves that take a pass, if `b` holds. -/
def taking (c : Bytes ⊕ Turn F (K.Post B) → Bool) (b : Bool) : Bytes ⊕ Turn F (K.Post B) → Bool | .inr (.collect ..) => b | x => c x
variable (K B RB) in
/-- The ports of the underlying game. -/
abbrev barred : Ports F C C' (K.Port B) (Port.Ans RB) (K.Post B) (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB :=
  { Supplied.ports K B RB with toPorts := K.barring B RB {L.label} }
/-- The host of the run. -/
def running (key : Key) : (c : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party) → Home L → Code B RB L (Reply K RB c × Home L)
  | .inl z, s => (·, s) <$> outer (.inr z)
  | .inr x, s => turn panel L ν N key x s
variable {Y : Type} (show' : Vec 5 ℤ → PMF Y)
theorem run_eq (P : Y → Caller K B RB (Bytes × Sig)) : run panel L ν N show' P = aside (fun _ => unif Out) (aside Table.law do
    let key ← sample (ideal Stock.key); let w ← sample (show' key.2.1)
    let r ← (P w).serve (running panel L ν N key) {}
    pure ((← accepts (fun z => outer (.inr z)) 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.base.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.base.desk.book.signed, r.2.log)) := by
  unfold run
  congr! 7
  congr; funext c s; rcases c with _ | _ <;> rfl

/-- The calls of one move: those of the underlying game, one for the read at a pass, `d` for a derivation and `a` for the values under keys. -/
theorem calls_running {o : K.Port B ⊕ L.Key × Pad p F.Dg → Bool} {c : Bytes ⊕ Turn F (K.Post B) → Bool} {b : Bool} {d a : ℕ}
    (old : ∀ key x s, (hosting panel N ν (barred K L B RB) key x s).Calls (inCode fun c => o (.inl c)) (1 * (taking c false x).toNat))
    (derive : ∀ j, (L.derive (RB := RB) j).Calls (fun c => o (.inl c)) d) (peek : ∀ j m, (K.run (RB := RB) (.peek j m true)).Calls (fun c => o (.inl c)) b.toNat)
    (mark : Sym2 p.Party ⊕ p.Party → ℕ) (pad : ∀ k z, (o (.inr (k, z))).toNat ≤ mark z.key) (pads : ∀ j, 4 * ∑ i, mark (.inl s(j, i)) + mark (.inr j) ≤ a)
    (key : Key) (x s) : (running (RB := RB) panel L ν N key x s).Calls (inCode o) ((older (taking c b) x).toNat + d * (derives x).toNat + a * (sends x).toNat) := by
  have common (y : Turn F (K.Post B)) (s) : (plain panel L ν N key y s : Code B RB L _).Calls (inCode o) (taking c false (.inr y)).toNat := by
    refine Calls.map (via_one ?_ ((old key (.inr y) s.toHome).mono (Nat.one_mul _).le))
    rintro ((c | z) | z)
    exacts [calls_outside L (Calls.call c), Calls.call_zero rfl _, Calls.call_zero rfl _]
  have ask (k z) : (under L k z : Code B RB L _).Calls (inCode o) (mark z.key) := calls_port ((Calls.call _).mono (pad _ _))
  have tags (n) : (look .tagKeys : Code B RB L _).Calls (inCode o) n := Calls.call_zero rfl n
  have message (s : Home L) (r j l) : (s.send panel key r j l : Code B RB L _).Calls (inCode o) a :=
    Calls.bind_le (a := 0) (tags 0) (fun _ => Calls.bind_le (b := 0) (calls_send panel (a := fun i => mark (.inl s(j, i))) (fun _ => rfl) _ _ _ j l
      (fun i => calls_padFor (fun u => ask ..) l) (fun i => calls_handFor fun _ _ _ => (ask ..).mono (by rw [Pad.key, Sym2.eq_swap])) (ask ..))
      (fun _ => trivial) (pads j)) (by omega)
  rcases x with z | (z | _ | j | ⟨j, x⟩ | ⟨j, n, y⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨t, j, e⟩ | z) | j
  · exact (Calls.call_zero rfl _).map
  case inr.inl.collect =>
    refine Calls.bind_le (a := 0) (b := b.toNat) (common (.collect j n fun _ => {}) s) (fun r => ?_) (by simp only [older, taking]; omega)
    exact Calls.ite (Calls.bind_le (b := 0) (calls_outside L (peek j n)) (fun _ => trivial) le_rfl) trivial
  case inr.inl.late =>
    refine Calls.ite (Calls.bind_le (a := 0) (b := a) (calls_none (by rintro (z | z); exacts [Calls.call_zero rfl 0, trivial]) _ 0) (fun r => ?_)
      (by simp [sends])) trivial
    dsimp only
    split
    · exact Calls.bind_le (b := 0) (message ..) (fun _ => trivial) le_rfl
    · exact Calls.bind_le (a := 0) (b := 0) (tags 0) (fun _ => trivial) (Nat.zero_le _)
    · trivial
  case inr.inl.deposit =>
    simp only [running, turn]
    split
    · refine Calls.bind_le (b := 0) (calls_each (k := fun i => mark (.inl s(j, i))) fun i => Calls.ite (calls_handFor (fun _ _ _ => ask ..) y) trivial)
        (fun _ => trivial) ?_
      exact (show ∑ i, mark (.inl s(j, i)) + 0 ≤ a by have := pads j; omega).trans (by simp only [sends, Bool.toNat_true]; omega)
    · trivial
  case inr.inl.answer =>
    simp only [running, turn]
    split
    · exact Calls.ite trivial ((message ..).mono (by simp [sends])).map
    · trivial
  case inr.inr =>
    simp only [running, turn]
    exact Calls.ite (Calls.bind_le (b := 0) (calls_outside L (derive j)) (fun _ => Calls.sample_bind fun _ => trivial) (by simp only [derives, Bool.toNat_true]; omega)) trivial
  all_goals exact (common _ s).mono (by simp only [older, taking]; omega)
theorem calls_run {o : K.Port B ⊕ L.Key × Pad p F.Dg → Bool} {c : Bytes ⊕ Turn F (K.Post B) → Bool} {d a : ℕ}
    (h : ∀ key x s, (running (RB := RB) panel L ν N key x s).Calls (inCode o) ((older c x).toNat + d * (derives x).toNat + a * (sends x).toNat))
    {P : Y → Caller K B RB (Bytes × Sig)} {n₀ n₁ n₂ : ℕ} (h₀ : ∀ w, (P w).Calls (older c) n₀) (h₁ : ∀ w, (P w).Calls derives n₁)
    (h₂ : ∀ w, (P w).Calls sends n₂) : (run panel L ν N show' P).Calls o (n₀ + d * n₁ + a * n₂) := by
  rw [run_eq]
  refine calls_aside _ (calls_aside _ (Calls.sample_bind fun key => Calls.sample_bind fun w => Calls.bind_le (b := 0)
    (Calls.serve_sum (univ : Finset (Fin 3)) ![older c, derives, sends] ![1, d, a] (m := ![n₀, n₁, n₂])
      (fun x s => (h key x s).mono (by simp [Fin.sum_univ_three])) (fun i _ => ?_) _)
    (fun r => Calls.bind_le (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) (fun _ => Calls.pure _ 0) le_rfl) (by simp [Fin.sum_univ_three])))
  fin_cases i
  exacts [h₀ w, h₁ w, h₂ w]
/-- The class holds the reads at a pass. -/
def peeks : Class (B := B) K → Bool | .reads => true | _ => false

variable {P : Y → Caller K B RB (Bytes × Sig)} {h h' u m n b c : ℕ} (hP : ∀ w, Keyed.Calls (P w) h h' u m n b c)
include hP
theorem few_derives (w) : (P w).Calls derives c := (hP w).derives.of_le (by rintro (_ | _ | _) e <;> exact e)
theorem few_sends (w) : (P w).Calls sends m :=
  (hP w).moves.of_le (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) e <;> first | rfl | cases e)
/-- The calls of the game in a class. -/
theorem calls_game (k : Class (B := B) K) {n₀} (h₀ : ∀ w, (P w).Calls (older (taking (onMove K k) (peeks k))) n₀) :
    (game panel L ν N show' P).Calls (onPort K k.mark) (n₀ + c * p.N * (streams k).toNat) := by
  refine Calls.map (via_one (o := Sum.elim (onPort K k.mark) fun _ => false) (by rintro (z | z); exacts [Calls.call z, trivial]) ?_)
  refine (calls_run panel L ν N show' (calls_running panel L ν N (c := onMove K k) (a := 0) (fun key => calls_hosting panel N ν _
    (fun _ _ _ => class_store K k ..) (fun _ _ _ => class_store K k ..) (fun _ _ _ => class_store K k ..) (class_result K k)
    (class_draw K k) (class_start K k) (class_barred k _) key) (class_derive k _) (fun _ _ => (Calls.call _).mono (by cases k <;> rfl))
    (fun _ => 0) (fun _ _ => le_rfl) (by simp)) h₀ (few_derives hP) (few_sends hP)).mono (le_of_eq ?_)
  ring
theorem few_game : Few (Run.Stack.taken K) b (game panel L ν N show' P) ∅ := by
  let o : K.Port B ⊕ L.Key × Pad p F.Dg → Bool := fun | .inl (.top (.inr (.run (.start ..)))) => true | _ => false
  let g := onLeft (U := fun z : L.Key × Pad p F.Dg => z.2.Val F.rings) (Run.Stack.taken (RB := RB) K)
  let f := onLeft (U := Table.Val (R := F.rings)) (onLeft (U := fun _ : Bytes => Out) g)
  have ho (c r) (h : (f c r).isSome) : inCode o c := by
    rcases c with ((((_ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _) | _ | _) | _) | _) | _ <;> first | rfl | cases h
  refine few_via (g := g) (by rintro (z | z) S k hk; exacts [hk, few_less (hk _)]) _ ?_
  rw [run_eq]
  refine few_aside _ (few_aside _ fun key w => few_serve (fun c s S k hk => ?_) (fun r S e => Few.bind ho
    (Calls.accepts (k := 0) (fun z => Calls.call_zero rfl 0) ..) fun _ => e) (hP w).names _)
  let st : Bytes ⊕ Turn F (K.Post B) → Bool := fun | .inr (.start ..) => true | _ => false
  have quiet (h : older (taking st false) c = false) := Few.bind ho
    ((calls_running panel L ν N (o := o) (c := st) (b := false) (d := 0) (a := 0) (fun key => calls_hosting panel N ν _ (fun _ _ _ => Calls.call_zero rfl _)
      (fun _ _ _ => Calls.call_zero rfl _) (fun _ _ _ => Calls.call_zero rfl _) (fun _ _ => Calls.call_zero rfl _) (fun _ => Calls.call_zero rfl _)
      (fun _ _ _ => Calls.call_one _)
      (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | exact Calls.call_zero rfl _ | exact Calls.ite trivial (Calls.call_zero rfl _)) key)
      (fun j => Calls.bind_le (a := p.N * 0) (b := 0) (Calls.each fun _ => Calls.call_zero rfl _) (fun _ => trivial) (by simp)) (fun _ _ => Calls.call_zero rfl _)
      (fun _ => 0) (fun _ _ => le_rfl) (by simp) key c s).mono (by simp [h])) fun r => few_less (hk r)
  rcases c with z | (z | _ | j | ⟨j, x | x⟩ | ⟨j, n, y⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨t, j, e⟩ | z) | j
  case inr.inl.start.inl =>
    simp only [running, turn, plain, First.turn, First.common, Frame.turnWith]
    split_ifs
    · split
      · exact few_less (hk _)
      · exact fun y a => by cases a <;> exact hk _
    · exact fun a => by cases a <;> exact hk _
    · exact few_less (hk _)
  case inr.inl.start.inr =>
    simp only [running, turn, plain, First.turn]
    rw [if_pos nofun]
    exact fun a => by cases a <;> exact hk _
  all_goals exact quiet rfl
/-- A move asks for at most four values under one key. -/
theorem calls_bare (opens) (Z : K.setup.Simulator B RB) (out) (a : Sym2 p.Party ⊕ p.Party) :
    (bare panel X L ν N show' opens Z out P).Calls (Sum.elim (fun _ => false) fun z => z.key = a) (4 * m) := by
  let o : K.Port B ⊕ L.Key × Pad p F.Dg → Bool := Sum.elim (fun _ => false) fun z => z.2.key = a
  have e : (run panel L ν N show' P).Calls o (4 * m) := by
    refine (calls_run panel L ν N show' (calls_running panel L ν N (o := o) (c := fun _ => false) (b := false) (d := 0) (a := 4)
      (fun key x s => (Calls.none _ _).of_le (by rintro ((_ | _) | _) e <;> exact e)) (fun _ => Calls.none _ _) (fun _ _ => Calls.none _ _)
      (fun b => (decide (b = a)).toNat) (fun _ _ => le_rfl) fun j => ?_) (n₀ := 0)
      (fun _ => (Calls.none _ _).of_le (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) e <;> exact e)) (few_derives hP) (few_sends hP)).mono (by simp)
    rcases a with a | a
    · have : ∑ i, (decide ((.inl s(j, i) : Sym2 p.Party ⊕ p.Party) = .inl a)).toNat ≤ 1 := by
        refine (sum_le_sum (g := fun i => if s(j, i) = a then 1 else 0) fun i _ => by split_ifs <;> simp_all).trans ?_
        rw [← card_filter, card_le_one]
        exact fun x hx y hy => Sym2.congr_right.1 ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
      have z : (decide ((.inr j : Sym2 p.Party ⊕ p.Party) = .inl a)).toNat = 0 := by simp
      omega
    · have := Bool.toNat_le (decide ((.inr j : Sym2 p.Party ⊕ p.Party) = .inr a))
      have z : ∑ i, (decide ((.inl s(j, i) : Sym2 p.Party ⊕ p.Party) = .inr a)).toNat = 0 := by simp
      omega
  refine Calls.map (Calls.sample_bind fun w => Calls.map (serve_one (o := Sum.elim (fun _ => false) fun z : Pad p F.Dg => z.key = a) ?_ (via_one ?_ e) _))
  · rintro (c | z) s
    exacts [via_none (fun _ => Calls.call_zero rfl 0) _ _, (Calls.call _).map]
  · rintro (c | z)
    exacts [Calls.call_zero rfl _, Calls.ite (Calls.call _) trivial]
omit hP

variable (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (u' v w : ℕ)
/-- The price of a move. -/
def priced : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party → ℕ
  | .inl _ => u' | .inr (.inl (.hash _)) => v | .inr (.inl (.engine z)) => (4 * u' + F.perMove * w) * z.steps.toNat | .inr (.inr _) => 0
  | _ => 4 * u' + F.perMove * w
theorem costs_down (l) {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) (s k) (h : Costs (onRun u' v w) ((x.serve (K.stack X opens Z l) s.1).via
    (moves (fun j => move (.inr (.draw j))) (fun j x => move (.inr (.start j x))) fun c => move (.inr (.engine c)))) k) :
    Costs (onRun u' v w) (down X opens Z l x s) k := Costs.map (costs_noting (fun (t : F.Track C C') c a => t.see c a) h _)
attribute [local irreducible] down in
theorem costs_through {P : Caller K B RB α} {n} (h : Costs (priced u' v w) P n) : Costs (onRun u' v w) (through panel X L opens Z P) n := by
  rw [through_eq]
  refine fun l _ => Costs.map (Costs.serve ?_ h _)
  have act (z) : Costs (onRun (F := F) (C := C) (C' := C') u' v w) (move (.inr (.engine z))) ((4 * u' + F.perMove * w) * (isEnter z).toNat) := Costs.call le_rfl
  have deep := @costs_down p F C C' K X B RB opens Z u' v w l
  rintro (z | (z | _ | j | ⟨j, x⟩ | _ | _ | ⟨x, _⟩ | _ | _ | z) | j) s
  case inr.inl.draw =>
    refine deep _ s _ ?_
    rw [serve_call, stack_draw]
    split
    exacts [via_map .. ▸ Costs.map (Costs.call le_rfl), trivial]
  case inr.inl.start =>
    refine Costs.map (deep _ s _ ?_)
    simp only [Frame.Supply.run, serve_call, stack_start, via_bind, via_call]
    refine Costs.bind (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
    cases a
    exacts [trivial, via_map .. ▸ Costs.map (costs_moves act (started_quiet K X Z l (fun _ _ => rfl) ..) (started_quiet K X Z l (fun _ h => h) ..))]
  case inr.inl.late =>
    simp only [relay]
    refine Costs.ite (Costs.bind (b := 0) (Costs.call le_rfl) (fun r => ?_) le_rfl) trivial
    split <;> trivial
  case inr.inl.deposit => exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  case inr.inl.engine => exact deep _ s _ (costs_moves act (barred_calls X opens Z l _ z s.1).1 (barred_calls X opens Z l _ z s.1).2)
  case inr.inr => exact Costs.map (deep _ s _ (costs_moves act (derive_quiet X opens Z l _ _ j s.1) (derive_quiet X opens Z l _ _ j s.1)))
  all_goals exact Costs.map (Costs.call le_rfl)
end MoulinCores.Run.First.Keyed
namespace MoulinCores.Run.First
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open Keyed Run.Stack First.Swap

theorem keyedCalls : KeyedCalls := fun p F panel C C' K X L N B RB opens Z h h' u m n b c => by
  refine ⟨fun ν Y show' P hP => ?_, fun α P hP => ?_⟩
  · have := counted K (G := Keyed.game panel L ν N show' P) (u := u) (m := m + c * p.N) (n := n + c * p.N) (b := b)
      (fun | .hashes => 0 | .raw => u | .brings => n + c * p.N | .sends _ => 0 | _ => m + c * p.N) ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (few_game panel L ν N show' hP)
    · exact ⟨this.1, this.2, fun o q hq => calls_joint K (o := (Class.sends o).mark) (fun _ _ _ => rfl) (calls_game panel L ν N show' hP (.sends o) fun w =>
        (hq w).of_le (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) e <;> exact e)),
        fun a => (SeedEngine.Keyed.Proof.keyCalls _ _ _ _ _ _ _ _ _ _ a _ (4 * m)).2.1 
          ((calls_bare panel X L ν N show' hP opens Z _ a).of_le (by rintro (_ | _) e <;> simpa using e))⟩
    intro k hk
    cases k
    case sends => exact absurd rfl (hk _)
    case hashes =>
      exact calls_game panel L ν N show' hP _ fun w => (Prog.Calls.none _ 0).of_le (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) e <;> exact e)
    case raw => exact calls_game panel L ν N show' hP _ fun w => (hP w).raw.of_le (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) e <;> exact e)
    case brings => exact (calls_game panel L ν N show' hP _ fun w => (hP w).starts.of_le
      (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) e <;> exact e)).mono (by simp [Loops.streams])
    all_goals exact (calls_game panel L ν N show' hP _ fun w => (hP w).moves.of_le
      (by rintro (_ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) e <;> first | exact e | rfl | cases e)).mono (by simp [Loops.streams])
  · have k (u v w) : Costs (onWire u v w) (translate panel N X (Keyed.through panel X L opens Z P)) (u * h + v * h' + (4 * u + F.perMove * w) * m) :=
      costs_translate panel N X u v w (Keyed.costs_through panel X L opens Z u v w
        (((((Costs.of_calls hP.hash).times u).add ((Costs.of_calls hP.late).times v)).add ((Costs.of_calls hP.moves).times _)).mono
          (by rintro (z | (z | _ | _ | _ | _ | _ | _ | _ | _ | z) | _) <;> simp [priced]) le_rfl))
    refine ⟨costs_iff.1 ((k 1 0 0).mono ?_ (by omega)), costs_iff.1 ((k 0 1 0).mono ?_ (by omega)), costs_iff.1 ((k 0 0 1).mono ?_ (by simp))⟩
    all_goals rintro (z | z | _ | _ | _) <;> simp [onWire]

end MoulinCores.Run.First
