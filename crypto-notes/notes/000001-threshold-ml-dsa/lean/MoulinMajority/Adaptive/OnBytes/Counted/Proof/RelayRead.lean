import MoulinMajority.Adaptive.OnBytes.Counted.Proof.AnswerAim
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayDirect
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayHead
/-! # Reads of the private oracles -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable {z : Seen G} {i : Bool}

theorem sim_near {Q γ : Type} {R : Q → Type} {f' : ℕ} (U : Port Q R) (i : Bool) {P : α → γ → ℕ → Prop} {q : OnCells α} {y : Cost.Run γ}
    (h : Sim δ (near i (if i then 2 ^ 15 else big β + 2 ^ 13) (if i then f else f')) P q y) :
    Sim δ (asking U (side (cellPort β f f') i)) P (q.via fun z => .ask (.inr z) .ret) y := by
  induction h with
  | ret h => exact .ret h
  | @ask _ x _ _ _ hc _ ih =>
    refine Sim.ask (J := asking U (side (cellPort β f f') i)) (x := Sum.inr x) ⟨_, hc.1, rfl, hc.2⟩ fun r w g => ih r w ?_
    cases i <;> rcases x with (_ | _ | _) | _ <;> first | exact g | exact g.2
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem ex_lift {Q : Type} {R : Q → Type} {f' : ℕ} (U : Port Q R) (i : Bool) {F : ℕ} {q : OnCells α} {r : Rep α} (h : Cost.Ex E δ (near i D F) v q r c m)
    (e : D = if i then 2 ^ 15 else big β + 2 ^ 13) (e' : F = if i then f else f') : Cost.Ex E δ (asking U (cellPort β f f')) v
      ((q.via (R' := Two R UniformCell.Ans) fun y => .ask (.inr y) .ret).via (marks i)) r c m :=
  ⟨MoulinMajority.Counted.Programs.Sim.marks (sim_near U i (e ▸ e' ▸ h.out))⟩
theorem ex_even {y : UniformCell} (h : Ev E v y (sized b) c m) (l : b ≤ D) :
    Cost.Ex E δ (near i D f) v (call y) ((near i D f).reply y) (evenCode i c) (m + b + f + 14) := by
  have e : i.toNat % 2 = i.toNat ∧ i.toNat ≤ 1 ∧ i.toNat.size ≤ 1 := by cases i <;> decide
  refine exLe (asked (s := b + 6) (f := f) ((h.tag (i.toNat % 2) (y := y) (r' := fun z u => u = code (i, z) ∧ (code z).size ≤ b)
    fun _ g => ⟨by rw [g.1, e.1]; rfl, g.1 ▸ g.2⟩).tag 1 (y := ()) (r' := fun _ u => u = pair (num 1) (code (i, y)) ∧ (code y).size ≤ b)
    fun _ g => ⟨by rw [g.1], g.2⟩) fun _ g => ⟨⟨congrArg _ g.1, g.2.trans l⟩, g.1 ▸ size_tag le_rfl (size_tag e.2.1 g.2), le_rfl⟩) ?_
  simp only [Nat.size_one, e.1]; omega
theorem ex_pub {x : Fun} (h : Ev E v x (sized b) c m) (l : b + 3 ≤ D) :
    Cost.Ex E δ (near i D f) v (call (UniformCell.pub x)) (flows i x) (evenCode i (.pair (.num 0) c)) (m + b + f + 20) :=
  exLe (ex_even (Query.evPub (h := h)) l) (by omega)
theorem ex_cell {x : Place} (h : Ev E v x (sized b) c m) (l : b + 3 ≤ D) :
    Cost.Ex E δ (near i D f) v (call (UniformCell.own x)) (flow i) (evenCode i (.pair (.num 1) c)) (m + b + f + 20) :=
  exLe (ex_even (Query.evOwn (h := h)) l) (by omega)
/-- The cell at x of table number o of the facts. -/
theorem ev_fact {γ : Type} {r : Rep γ} {g : Place → γ} {x : Place} (o : ℕ) (h : Ev E v z sees c m) (h' : Ev E v x (sized b) c' m')
    (e : ∀ u, facts ⟨z.s.fixed, z.m⟩ u → table r g (place o u)) :
    Ev E v (g x) r (ap .get (.comp (placeCode o) (.comp .snd c)) c') (m + m' + 2 * b + 2 * o + 6) :=
  (((h.comp (e' := ()) (r' := fun _ => facts ⟨z.s.fixed, z.m⟩) (c' := .snd) fun _ q => ⟨_, _, rfl, q.2, le_rfl⟩).comp (e' := g) (r' := table r)
    fun u q => ⟨_, _, Adaptive.Code.run_place o u, e u q, le_rfl⟩).op (k := 2 * b) .get h'
    fun _ _ q q' => ⟨q'.1 ▸ q x, Nat.mul_le_mul_left 2 q'.2⟩).le (by omega)
/-- The steps that lay first bytes over a stream. -/
def lay (i : Bool) : ℕ := if i then 2 ^ 34 else 2 ^ 17
theorem raw_made (i : Bool) : Made 100 fun g => ∀ (G : Setup) E δ D f b (z : Seen G) (x : Place) u w, sees z u → sized b x w → b + 3 ≤ D →
    Cost.Ex E δ (near i D f) (pair u w) (rawAt z.m x) (flow i) g (3 * b + f + 100) := by
  apply Exists.intro; refine ⟨fun G E δ D f b z x u w h h' l => ?_, ?_⟩
  · have : Has _ z u := ⟨h⟩
    exact exLe (exOpt (ev_fact (g := z.m.raw) 2 inferInstance (ev_snd h') fun _ q => q.2.2.1) (ex_cell (ev_snd h') l)
      fun y => exPure ((ev_snd y.ok).as fun _ => flow_of)) (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem own_made (i : Bool) : Made 1800 fun g => ∀ (G : Setup) E δ D f b (z : Seen G) (x : Place) u w, sees z u → sized b x w → b + 3 ≤ D →
    Cost.Ex E δ (near i D f) (pair u w) (Stored.own z.s z.m x) (flow i) g (3 * b + f + lay i + 200) := by
  apply Exists.intro; refine ⟨fun G E δ D f b z x u w h h' l => ?_, ?_⟩
  · have : Has _ z u := ⟨h⟩; have : Has _ x w := ⟨h'⟩
    apply exLe
    · apply exOpt (ev_fact (g := known z.s z.m) 0 inferInstance (ev_snd h') fun _ q => q.1) (ex_cell (ev_snd h') l)
      intro y
      apply exSum (ev_snd y.ok) fun a => exPure ((ev_snd a.ok).as fun _ => flow_of)
      intro a
      apply exMap (ex_cell inferInstance l)
      exact fun t => ((ev_snd t.ok).two (Ev.soFar a.ok)).comp fun _ ⟨_, _, e, q, q'⟩ => e ▸ (lay_made i).spec E _ _ _ _ q q'
    · unfold lay; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ask_made (i : Bool) : Made 7000 fun g => ∀ (G : Setup) E δ D f b (z : Seen G) (x : Fun) u w, sees z u → sized b x w → b + 330 ≤ D →
    Cost.Ex E δ (near i D f) (pair u w) (Stored.ask z.s z.m x) (flows i x) g (26 * b + f + lay i + 2 ^ 17) := by
  refine ⟨onTag (.comp Query.target_made.code (.pair (.comp .fst .fst) .snd)) (evenCode i (.pair (.num 0) (.comp .snd .fst)))
    (.comp (own_made i).code (.pair (.comp .fst .fst) .snd)), fun G E δ D f b z x u w h h' l => ?_, Sized.out.trans (by decide +kernel)⟩
  have key (q : UniformCell → OnCells x.Ans) (e : ∀ y, q (.pub y) = call (UniformCell.pub x)) (e' : ∀ y a, Stored.target z.s x = .own y →
      sized (b + 320) y a → Cost.Ex E δ (near i D f) (pair u a) (q (.own y)) (flows i x) (own_made i).code (3 * (b + 320) + f + lay i + 200)) :=
    exLe (n' := 26 * b + f + lay i + 2 ^ 17) (Ex.caseTag (r := any) (s := fun y a => Stored.target z.s x = .own y ∧ sized (b + 320) y a) .pub .own q
      (evAfter (v := pair u w) (c' := .pair (.comp .fst .fst) .snd) (k := 5) (Query.target_made.spec E G z.s z.m u.fst x b h.1 (h'.1 ▸ h'.2))
        (h'.1 ▸ rfl)) (fun a g => by
        rcases o : Stored.target z.s x with y | y <;> rw [o] at g
        exacts [.inl ⟨y, rfl, g.1 ▸ rfl, trivial⟩, .inr ⟨y, rfl, g.1 ▸ rfl, rfl, g.1 ▸ rfl, g.1 ▸ (le_pair (g.1 ▸ g.2)).2⟩])
      (fun y => e y.a ▸ ex_pub (Ev.soFar h') (by omega)) fun y => (e' y.a y.w y.ok.1 y.ok.2).after (c' := .pair (.comp .fst .fst) .snd) (k := 5) rfl) (by omega)
  have own (y a) (g : sized (b + 320) y a) := (own_made i).spec G E δ D f _ z y u a h g (by omega)
  rcases x with y | ⟨x, y⟩ | ⟨o, x, y⟩
  · exact key (fun _ => call (UniformCell.pub (.hash y))) (fun _ => rfl) nofun
  · exact key (fun | .own a => Stored.own z.s z.m a | .pub _ => call (UniformCell.pub (.g x y))) (fun _ => rfl) fun y a _ => own y a
  · exact key (fun | .own a => Stored.own z.s z.m a | .pub _ => call (UniformCell.pub (.prf o x y))) (fun _ => rfl) fun y a _ => own y a
theorem ex_raw {x : Place} (h : Ev E v z sees c m) (h' : Ev E v x (sized b) c' m') (l : b + 3 ≤ D) : Cost.Ex E δ (near i D f) v (rawAt z.m x) (flow i)
    (.comp (raw_made i).code (.pair c c')) (m + m' + 1 + (3 * b + f + 100) + 1) :=
  Ex.from (h.two h') fun _ ⟨_, _, e, g, g'⟩ => e ▸ (raw_made i).spec G E δ D f b z x _ _ g g' l
theorem ex_own {x : Place} (h : Ev E v z sees c m) (h' : Ev E v x (sized b) c' m') (l : b + 3 ≤ D) : Cost.Ex E δ (near i D f) v (Stored.own z.s z.m x)
    (flow i) (.comp (own_made i).code (.pair c c')) (m + m' + 1 + (3 * b + f + lay i + 200) + 1) :=
  Ex.from (h.two h') fun _ ⟨_, _, e, g, g'⟩ => e ▸ (own_made i).spec G E δ D f b z x _ _ g g' l
theorem ex_ask {x : Fun} (h : Ev E v z sees c m) (h' : Ev E v x (sized b) c' m') (l : b + 330 ≤ D) : Cost.Ex E δ (near i D f) v (Stored.ask z.s z.m x)
    (flows i x) (.comp (ask_made i).code (.pair c c')) (m + m' + 1 + (26 * b + f + lay i + 2 ^ 17) + 1) :=
  Ex.from (h.two h') fun _ ⟨_, _, e, g, g'⟩ => e ▸ (ask_made i).spec G E δ D f b z x _ _ g g' l

/-! ## The PRF and G under secrets, on encoded inputs -/
theorem prf_made (i : Bool) : Made 7500 fun g => ∀ (G : Setup) E δ D f b (z : Seen G) (o : Fin 4) (e : ℕ ⊕ Bytes) (x y : Bytes) u u₀ u₁ u₂ u₃,
    sees z u → sized 4 o u₀ → secret e u₁ → sized 200 x u₂ → sized b y u₃ → b + 1200 ≤ D →
    Cost.Ex E δ (near i D f) (pair (pair (pair (pair u u₀) u₁) u₂) u₃) (z.prf o e x y) (flow i) g (26 * b + f + lay i + 2 ^ 18) := by
  apply Exists.intro; refine ⟨fun G E δ D f b z o e x y u u₀ u₁ u₂ u₃ h h₀ h₁ h₂ h₃ l => ?_, ?_⟩
  · have : Has _ z u := ⟨h⟩; have : Has _ o u₀ := ⟨h₀⟩; have : Has _ e u₁ := ⟨h₁⟩; have : Has _ x u₂ := ⟨h₂⟩; have : Has _ y u₃ := ⟨h₃⟩
    apply exLe
    · apply exSum inferInstance
      · exact fun a => ex_raw inferInstance Ev.wantCode (by omega)
      · exact fun a => ex_ask (x := .prf a.a x y) inferInstance inferInstance (by norm_num [wd_eq, size_lit]; omega)
    · norm_num [size_lit, wd_eq]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ex_prf {o : Fin 4} {e : ℕ ⊕ Bytes} {x y : Bytes} (h : Ev E v z sees c m) (h' : Ev E v e secret c' m') (h'' : Ev E v x (sized 200) c'' m'')
    (h₃ : Ev E v y (sized b) c₃ m₃) (l : b + 1200 ≤ D) : Cost.Ex E δ (near i D f) v (z.prf o e x y) (flow i)
      (.comp (prf_made i).code (.pair (.pair (.pair (.pair c (.num o)) c') c'') c₃)) (m + m' + m'' + m₃ + 26 * b + f + lay i + 2 ^ 19) :=
  have : o.val.size ≤ 2 := Nat.size_le.2 o.isLt
  exLe (Ex.from ((((h.two (show Ev E v o (sized 4) (.num o) 3 from ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ (this.trans (by decide))⟩,
    Nat.succ_le_succ this⟩)).two h').two h'').two h₃) fun _ ⟨_, _, e₃, ⟨_, _, e₂, ⟨_, _, e₁, ⟨_, _, e₀, g, g₀⟩, g₁⟩, g₂⟩, g₃⟩ =>
    e₃ ▸ e₂ ▸ e₁ ▸ e₀ ▸ (prf_made i).spec G E δ D f b z o e x y _ _ _ _ _ g g₀ g₁ g₂ g₃ l) (by omega)
theorem g_made (i : Bool) : Made 10000 fun g => ∀ (G : Setup) E δ D f b (z : Seen G) (e : ℕ ⊕ Bytes) (x y : Bytes) u u₁ u₂ u₃,
    sees z u → secret e u₁ → sized 200 x u₂ → sized b y u₃ → b + 1200 ≤ D → b < 2 ^ 291 →
    Cost.Ex E δ (near i D f) (pair (pair (pair u u₁) u₂) u₃) (z.g e x y) (flow i) g (30 * b + f + lay i + 2 ^ 19) := by
  apply Exists.intro; refine ⟨fun G E δ D f b z e x y u u₁ u₂ u₃ h h₁ h₂ h₃ l l' => ?_, ?_⟩
  · have : Has _ z u := ⟨h⟩; have : Has _ e u₁ := ⟨h₁⟩; have : Has _ x u₂ := ⟨h₂⟩; have : Has _ y u₃ := ⟨h₃⟩
    apply exLe
    · apply exSum inferInstance
      · exact fun a => ex_own (b := b + 500) inferInstance (evCode (by norm_num [wd_eq, size_lit]; omega)) (by omega)
      · exact fun a => ex_ask (b := b + 850) (x := .g x (encode [a.a] ++ y)) inferInstance (evCode (by norm_num [wd_eq, size_lit]; omega)) (by omega)
    · have : wd b ≤ 293 := by rw [wd_eq]; exact MoulinMajority.Counted.Programs.size_le_of_lt (d := 292) (by omega)
      clear * - this; norm_num [size_lit, wd_eq] at *; omega
  · exact Sized.out.trans (by decide +kernel)
theorem ex_g {e : ℕ ⊕ Bytes} {x y : Bytes} (h : Ev E v z sees c m) (h' : Ev E v e secret c' m') (h'' : Ev E v x (sized 200) c'' m'')
    (h₃ : Ev E v y (sized b) c₃ m₃) (l : b + 1200 ≤ D) (l' : b < 2 ^ 291) : Cost.Ex E δ (near i D f) v (z.g e x y) (flow i)
      (.comp (g_made i).code (.pair (.pair (.pair c c') c'') c₃)) (m + m' + m'' + m₃ + 30 * b + f + lay i + 2 ^ 20) :=
  exLe (Ex.from (((h.two h').two h'').two h₃) fun _ ⟨_, _, e₃, ⟨_, _, e₂, ⟨_, _, e₁, g, g₁⟩, g₂⟩, g₃⟩ =>
    e₃ ▸ e₂ ▸ e₁ ▸ (g_made i).spec G E δ D f b z e x y _ _ _ _ g g₁ g₂ g₃ l l') (by omega)
/-- What is stated at a point. -/
theorem ev_told {x : Place} (h : Ev E v z sees c m) (h' : Ev E v x (sized b) c' m') :
    Ev E v (told z.s.fixed x) (maybe (maybe drawn)) (ap .get (.comp (placeCode 1) (.comp .snd c)) c') (m + m' + 2 * b + 10) :=
  (ev_fact 1 h h' fun _ q => q.2.1).le (by omega)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
