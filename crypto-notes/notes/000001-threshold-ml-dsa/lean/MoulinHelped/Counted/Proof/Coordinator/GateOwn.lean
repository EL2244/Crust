import MoulinHelped.Counted.Proof.Coordinator.GateHash
import MoulinHelped.Counted.Proof.Coordinator.GateRep
open Cost MoulinHelped.Approvals MoulinHelped.Counted.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Cheaters.Gate
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs Function
open Cost.Data (code)
open MoulinHelped.Approvals (D Report File Grant Trace hashed holding certified ownRecord labelOf titleOf pass starting respond)
variable {G : Setup} {E : Library} {δ : ENNReal} {φ : Fees} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b j m n n' n'' s β π : ℕ}
  {S S' : Cost.Rep (Approvals.Hosts G)} {r : Cost.Rep X} {r' : Cost.Rep Y}

class Part (v : Val) (x : X) (r : outParam (Cost.Rep X)) (c : outParam Code) (n : outParam ℕ) : Prop where out : ∀ E, Ev E v x r c n
class PartAs (v : Val) (x : X) (r : Cost.Rep X) (c : outParam Code) (n : outParam ℕ) : Prop where out : ∀ E, Ev E v x r c n
class PartCode [Data X] (v : Val) (x : X) (b : outParam ℕ) (c : outParam Code) (n : outParam ℕ) : Prop where
  out : ∀ E, Ev E v x (sized b) c n
instance {x : X} [h : Part v x r c n] : PartAs v x r c n := ⟨h.out⟩
instance {_ : Data X} {x : X} [h : Part v x (sized b) c n] : PartCode v x b c n := ⟨h.out⟩
theorem got {x : X} [h : PartAs v x r c n] : Ev E v x r c n := h.out E
theorem gotCode {_ : Data X} {x : X} [h : PartCode v x b c n] : Ev E v x (sized b) c n := h.out E
instance (priority := 500) {x : X} [h : Var v x r c n] : Part v x r c n := ⟨h.out⟩
instance (priority := 450) {x : X} {P} [h : Var v x (such r P) c n] : Part v x r c n := ⟨fun E => (h.out E).as fun _ u => u.1⟩
instance {x : X × Y} [h : Part v x (Cost.both r r') c n] : Part v x.1 r (.comp .fst c) (n + 2) := ⟨fun E => (h.out E).first⟩
instance {x : X × Y} [h : Part v x (Cost.both r r') c n] : Part v x.2 r' (.comp .snd c) (n + 2) := ⟨fun E => (h.out E).second⟩
instance {_ : Data X} {_ : Data Y} {x : X × Y} [h : Part v x (sized b) c n] : Part v x.1 (sized b) (.comp .fst c) (n + 2) :=
  ⟨fun E => ((h.out E).as (Sub.out (r' := Cost.both (sized b) (sized b)) x)).first⟩
instance {_ : Data X} {_ : Data Y} {x : X × Y} [h : Part v x (sized b) c n] : Part v x.2 (sized b) (.comp .snd c) (n + 2) :=
  ⟨fun E => ((h.out E).as (Sub.out (r' := Cost.both (sized b) (sized b)) x)).second⟩
section
variable {g : Grant G} [h : Part v g grant c m]
instance : Part v g.joins (sized 2) (.comp (placeCode 1) c) (m + 4) := ⟨fun E => (h.out E).place 1 fun _ u => u.2.1⟩
instance : Part v g.r report (.comp (placeCode 2) c) (m + 6) := ⟨fun E => (h.out E).place 2 fun _ u => u.2.2.1⟩
instance : Part v g.new hash (.comp (placeCode 3) c) (m + 8) := ⟨fun E => (h.out E).place 3 fun _ u => u.2.2.2.1⟩
instance : Part v g.apart (sized 2) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) c) (m + 8) :=
  ⟨fun E => (h.out E).comp fun _ u => ⟨_, _, rfl, u.2.2.2.2, le_rfl⟩⟩
end
instance (priority := 400) {τ : Trace G} [h : Var v τ (lively β) c m] : Part v τ (trace β) (.comp .fst c) (m + 2) :=
  ⟨fun E => (h.out E).comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩⟩
instance {τ : Trace G} [h : Var v τ (lively β) c m] : Part v τ.live (sized 2) (.comp .snd c) (m + 2) :=
  ⟨fun E => (h.out E).comp fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩⟩
section
variable {τ : Trace G} [h : Part v τ (trace β) c m]
instance : Part v τ.party seat (.comp (placeCode 0) c) (m + 2) := ⟨fun E => (h.out E).place 0 fun _ u => u.1⟩
instance : Part v (encode τ.parts) (sized β) (.comp (placeCode 1) c) (m + 4) := ⟨fun E => (h.out E).place 1 fun _ u => u.2.1⟩
instance : Part v τ.r report (.comp (placeCode 2) c) (m + 6) := ⟨fun E => (h.out E).place 2 fun _ u => u.2.2.1⟩
instance : Part v τ.new hash (.comp (placeCode 3) c) (m + 8) := ⟨fun E => (h.out E).place 3 fun _ u => u.2.2.2.1⟩
instance : Part v τ.makes (sized 2) (.comp (placeCode 4) c) (m + 10) := ⟨fun E => (h.out E).place 4 fun _ u => u.2.2.2.2.1⟩
instance : Part v τ.joins (sized 2) (.comp (placeCode 5) c) (m + 12) := ⟨fun E => (h.out E).place 5 fun _ u => u.2.2.2.2.2.1⟩
instance : Part v τ.n cnt (.comp (placeCode 6) c) (m + 14) := ⟨fun E => (h.out E).place 6 fun _ u => u.2.2.2.2.2.2.1⟩
instance : Part v τ.digest hash (.comp (placeCode 7) c) (m + 16) := ⟨fun E => (h.out E).place 7 fun _ u => u.2.2.2.2.2.2.2.1⟩
instance : Part v (Keeps τ) (sized 2) (.comp (placeCode 8) c) (m + 18) := ⟨fun E => (h.out E).place 8 fun _ u => u.2.2.2.2.2.2.2.2.1⟩
end

theorem evAnd {p q : Prop} (h : Ev E v p (sized a) c m) (h' : Ev E v q (sized b) c' n) :
    Ev E v (p ∧ q) (sized 2) (.ite c c' (.num 0)) (m + max n 1 + 1) :=
  h.branch (fun _ => test_zero) (fun e => h'.test (by simp [e])) fun e => ev_false (by simp [e])
theorem evOr {p q : Prop} (h : Ev E v p (sized a) c m) (h' : Ev E v q (sized b) c' n) :
    Ev E v (p ∨ q) (sized 2) (.ite c (.num 1) c') (m + max 2 n + 1) :=
  h.branch (fun _ => test_zero) (fun e => ev_true (by simp [e])) fun e => h'.test (by simp [e])
theorem evNot {p : Prop} (h : Ev E v p (sized a) c m) : Ev E v (¬ p) (sized 2) (.ite c (.num 0) (.num 1)) (m + max 1 2 + 1) :=
  h.branch (fun _ => test_zero) (fun e => ev_false (by simp [e])) fun e => ev_true e
theorem evIs {x : Bool} (h : Ev E v x (sized a) c m) : Ev E v (x = true) (sized 2) c m :=
  h.as fun _ u => ⟨by rw [u.1]; cases x <;> simp [code], by rw [u.1]; exact Small.out x⟩
theorem evDecide {p : Prop} {d : Decidable p} (h : Ev E v p (sized a) c m) : Ev E v (decide p) (sized 2) c m :=
  h.as fun _ u => ⟨by rw [u.1]; by_cases e : p <;> simp [code, e], by rw [u.1]; exact Small.out p⟩
theorem evMissing {o : Option X} (h : Ev E v o (maybe r) c m) : Ev E v (o = none) (sized 2) (.ite c (.num 0) (.num 1)) (m + max 1 2 + 1) :=
  inferInstance
theorem evNumber (t : ℕ) (e : t < 256 := by decide) : Ev E v t (sized 9) (.num t) 9 := ev_num t 9 (size_le_of_lt (d := 8) e)
section
variable {x : Report}
theorem flat (h : Ev E v x report c m) : Ev E v x (sized (2 ^ 16)) c m := h.as fun _ => report_size
variable (h : Ev E v x (sized b) c m)
include h
theorem rosterOf : Ev E v x.committee (sized b) (.comp (placeCode 0) c) (m + 2) := inferInstance
theorem nameOf : Ev E v x.name (sized b) (.comp (placeCode 1) c) (m + 4) := inferInstance
theorem oldOf : Ev E v x.origin (sized b) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) c) (m + 8) := inferInstance
theorem keyOf : Ev E v x.rho (sized 258) (.comp (placeCode 2) c) (m + 6) := inferInstance
theorem vectorOf : Ev E v x.t (sized (2 ^ 16)) (.comp (placeCode 3) c) (m + 8) := inferInstance
end
theorem evCons {x : X} {l : List X} (h : Ev E v x r c m) (h' : Ev E v l (many r j) c' n) :
    Ev E v (x :: l) (many r (j + 1)) (.pair c c') (m + n + 1) := (h.two h').as fun _ ⟨_, _, e, g, g'⟩ => e ▸ many.cons g g'
theorem evParts {l : List Bytes} (h : Ev E v l (many (sized b) j) c m) :
    Ev E v (encode l) (sized (j * (b + 1) + 1 + j * (wd (j * (b + 1) + 1) + 16) + 1)) (.comp encode_made.code c)
      (m + (j * (16 * (j * (b + 1) + 1 + j * (wd (j * (b + 1) + 1) + 16) + 1) + 128 * (j * (b + 1) + 1) + 2 ^ 12) + 32) + 1) :=
  h.coded.comp fun w g => encode_made.spec E _ j _ l w ⟨g, h.long⟩ (encode_bits ⟨g, h.long⟩)
theorem dCases {o : Option Y} {p : D G X} (h : Ev E v o (maybe r') c n) (h' : o = none → Dt E δ β φ v S p r S' c' n')
    (h'' : ∀ z : Cost.Held r', o = some z.a → Dt E δ β φ (pair v z.w) S p r S' c'' n'') :
    Dt E δ β φ v S p r S' (orElse' c c'' c') (n + max n' n'' + 19) := dOption (fun _ => p) h h' h''
theorem dLet {x : Y} {p : D G X} (h : Ev E v x r' c n) (h' : ∀ z : Cost.Held r', z.a = x → Dt E δ β φ (pair v z.w) S p r S' c' n') :
    Dt E δ β φ v S p r S' (.comp c' (gain c)) (n + n' + 7) := dOnce (fun _ => p) h h'
variable (k : Kit G)
def Moves (s : ℕ) (r : ℕ → Cost.Rep X) (S : ℕ → ℕ → X → Cost.Rep (Approvals.Hosts G)) (f : X → D G Y) (r' : Cost.Rep Y) (P : Programs.Poly) : Prop := Made s fun c =>
  ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ j, j < 2 ^ 290 → ∀ x w, r β x w →
    Dt E δ β φ w (S β j x) (f x) r' (stands k β (j + 1) (j + 1)) c (P.at β π φ)
instance {r : ℕ → Cost.Rep X} {f : X → Y} {r' P} {H : Makes k s r f r' P} : Sized (Made.code H) s := ⟨H.choose_spec.2⟩
instance {r : ℕ → Cost.Rep X} {T} {f : X → D G Y} {P} {H : Moves k s r T f r' P} : Sized (Made.code H) s := ⟨H.choose_spec.2⟩
variable {k} [L : Lends E G k β π]
theorem Moves.call {r : ℕ → Cost.Rep X} {T : ℕ → ℕ → X → Cost.Rep (Approvals.Hosts G)} {f : X → D G Y} {P : Programs.Poly} {x : X} (H : Moves k s r T f r' P)
    (hj : j < 2 ^ 290) (h : Ev E v x (r β) c m) (e : ∀ s t, S s t → T β j x s t) :
    Dt E δ β φ v S (f x) r' (stands k β (j + 1) (j + 1)) (.comp (Made.code H) (.pair (.comp c .fst) .snd)) (m + P.at β π φ + 5) :=
  (St.call h fun w u => Made.spec H E β π δ φ j hj x w u).mono e (fun _ _ => id) (fun _ _ => id) le_rfl
include L in
theorem evLong {_ : Data X} {x : X} (h : Ev E v x (sized a) c m) (e : a ≤ 2 ^ 20 := by decide) : Ev E v x (sized β) c m :=
  h.as fun _ => sized_le (e.trans L.large.1)
include L in
theorem evFiled {x : Report} (h : Ev E v x report c m) : Ev E v x (sized β) c m := evLong (h.as fun _ => report_size)
omit L in
theorem evPinned {x s : Approvals.Hosts G} (h : pin S x s w) : Ev E (pair v w) s S .snd 1 := ev_snd h.1
omit L in
theorem evOn {s : Approvals.Hosts G} {x : X} {Q} (h : Ev E v s (stands k β a b) c m) (h' : Ev E v x r c' n) (q : Q (s, x) := by trivial) :
    Ev E v (s, x) (such (Cost.both (tabs k β) r) Q) (.pair (.comp .snd c) c') (m + 2 + n + 1) := evSuch (evBoth (evTabs h) h') q
section
variable {s : Approvals.Hosts G} {h : Party G} {x y : Bytes} (H : Ev E v s (stands k β a b) c m)
include H L
theorem evReadAt (h₁ : Ev E v h (sized j) c' n) (h₂ : Ev E v y (sized β) c'' n') : Ev E v (s.read k h y) (maybe (Cost.both seat report))
    (.comp (Made.code (read_makes k)) (.pair (.comp .snd c) (.pair c' c''))) (m + n + n' + (2 ^ 12 + 4 * β) + 8) :=
  ((read_makes k).call (evOn H (evBoth h₁.party h₂))).le (by simp only [Poly.pure]; omega)
theorem evFound {t : Bool} (K : Ev E v (h, x, y, t) (key4 β) c' n) : Ev E v (grants s.grants h x y t).head? (maybe grant)
    (.comp (Made.code (found_makes k)) (.pair (.comp .snd c) c')) (m + n + (2 ^ 12 + 8 * β) + 8) :=
  ((found_makes k).call (evOn H K)).le (by simp only [Poly.pure]; omega)
theorem evTrace {i : ℕ} (h₁ : Ev E v i (sized β) c' n) : Ev E v s.traces[i]? (maybe (lively β))
    (.comp (Made.code (trace_makes k)) (.pair (.comp .snd c) c')) (m + n + (2 ^ 14 + 8 * β + π) + 8) :=
  ((trace_makes k).call (evOn H h₁)).le (by simp only [Poly.pure]; omega)
end
omit L
theorem blank_made : Made (2 ^ 16) fun c => ∀ E v, Ev E v (⟨[], [], 0, 0, []⟩ : Report) report c (2 ^ 16) :=
  have h : report (⟨[], [], 0, 0, []⟩ : Report) (code _) := ⟨rfl, by simp [Slim]⟩
  ⟨quote (code _), fun E v => ⟨_, _, run_quote E v _, h, (report_size h).2⟩, (size_quote _).trans_le (report_size h).2⟩
theorem sound_made : Made 300 fun c => ∀ E a (r : Report) w, a < 2 ^ 257 → sized a r w → Ev E w r.Reads (sized 2) c (8 * a + 2 ^ 13) := by
  apply Exists.intro; refine ⟨fun E a r w e h => ?_, ?_⟩
  · have : Has _ r w := ⟨h⟩
    have : wd a ≤ 258 := wd_eq a ▸ Nat.succ_le_succ (Nat.size_le.2 e)
    refine Ev.le (Ev.want (e := r.committee.length = 64 ∧ r.name.length = 64 ∧ (r.origin = [] ∨ r.origin.length = 64))) ?_
    simp only [show wd 64 = 8 by rw [wd_eq]; decide]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem evSound [L : Lends E G k β π] {x : Report} (h : Ev E v x (sized β) c m) :
    Ev E v x.Reads (sized 2) (.comp sound_made.code c) (m + (8 * β + 2 ^ 13) + 1) := h.comp fun t => sound_made.spec E β x t L.large.2.2
variable (k)
theorem roster_does : Does k 2000 (fun β => sized β) (fun y : Bytes => hashed (G := G) "cohort" [y]) (fun _ _ => hash)
    ⟨29184, 592, 0, 0, 0, 0, 1, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    exact dLe (dHashed (evParts (evCons (evLong (evLabel _)) (evCons (ev_id h) (evNil (k := 0))))) (bitsBig E (by decide +kernel))) (paid E (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
abbrev ownPrice : Programs.Poly := ⟨39 * 2 ^ 30, 14, 0, 0, 0, 0, 6, 0⟩
theorem own_made : Made (2 ^ 16) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ a b (S : Cost.Rep (Approvals.Hosts G)) [Blind S]
    [Cost.Sub S (stands k β a b)] (x : Party G × Report) w, Cost.both seat (sized β) x w →
    Dt E δ β φ w S (ownRecord k x.1 x.2) (such (Cost.both seat report) fun _ => x.2.Reads) S c (ownPrice.at β π φ) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ a b S _ e x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply dLe
    · apply dGet; intro s
      apply dCases ((read_makes k).call (evOn (ev_snd (e.out _ _ s.ok)) (x := (x.1, x.2.committee)) Ev.want))
      · intro q; dsimp only at q; rw [q]; exact dFail
      intro y q; dsimp only at q; rw [q]
      apply dNext ((keyHash_does k).call (evFiled Ev.want)); intro u
      apply dNext ((keyHash_does k).call Ev.want); intro u'
      apply dNeed (evAnd (evSound Ev.want) (evAnd (evSame (nameOf (flat Ev.want)) (nameOf Ev.wantCode))
        (evAnd (evSame (oldOf (flat Ev.want)) (oldOf Ev.wantCode)) (evSame Ev.wantCode Ev.wantCode)))); intro g
      exact dPure (evSuch Ev.want g.1)
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable {k}
theorem dOwn [Lends E G k β π] [Blind S] [Cost.Sub S (stands k β a b)] {h : Party G} {x : Report} (H : Ev E v (h, x) (Cost.both seat (sized β)) c m) :
    Dt E δ β φ v S (ownRecord k h x) (such (Cost.both seat report) fun _ => x.Reads) S
      (.comp (own_made k).code (.pair (.comp c .fst) .snd)) (m + ownPrice.at β π φ + 5) :=
  St.call H fun w u => (own_made k).spec E β π δ φ a b S (h, x) w u
theorem certified_eq (f : File) : certified (G := G) f = (fun b => decide (f.1.Reads ∧ b = true)) <$> certified f := by
  simp only [certified, _root_.map_bind, LawfulApplicative.map_pure, decide_eq_true_eq, ← and_assoc, and_self]
theorem dCertified [Lends E G k β π] [Blind S] {f : File} (h : Ev E v f (sized β) c m) :
    Dt E δ β φ v S (certified f) (such (sized 2) fun b => b = true → f.1.Reads) S
      (andThen (.comp (certified_does k).code (.pair (.comp c .fst) .snd)) (tagged 1 (.ite (.comp sound_made.code (.comp .fst (.comp c .fst)))
        .snd (.num 0)))) (2 * m + (⟨17 * 2 ^ 32 + 2 ^ 14, 1512, 0, 0, 0, 0, 6, 0⟩ : Programs.Poly).at β π φ) := by
  rw [certified_eq]
  refine dLe (dMap ((certified_does k).call h) fun z => evSuch (evDecide (evAnd (evSound
    (h.up.as (Sub.out (r' := Cost.both (sized β) (sized β)) f)).first) (evIs (ev_snd z.ok)))) fun e => (of_decide_eq_true e).1) ?_
  simp only [Poly.at, Poly.pure]; omega
end MoulinHelped.Counted.Cheaters.Gate
