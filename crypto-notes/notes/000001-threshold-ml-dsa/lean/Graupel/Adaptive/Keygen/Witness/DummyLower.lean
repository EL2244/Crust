import Graupel.Adaptive.Keygen.Witness.DummyCan
/-! # One path through the layers below the ideal key generation -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Dummy
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Layer)
open Graupel.Tamper (Named)
open Graupel.Adaptive.After (fill)
open Back

/-! ## The static forger -/
abbrev Forger := Layer Sign.Given (Named Sign.InReply (Fin 128 → ℝ)) Sign.Output ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig)
/-- With no attempt, it passes the calls of H on, takes the change, and gives out the forgery. -/
structure Plainly (L : Forger) (I : Bool → L.σ → Prop) : Prop where
  first : ∀ i g, Can (σ := Unit) (beside (fun _ _ _ => False) g) (L.first i) () fun y => y.1.1 = (i.1.1, i.1.2, i.2) ∧ I false y.1.2
  hash : ∀ b s x, I b s → L.host (.inl (.ora (.inl (.h x)))) s = .ask (.inl x) fun r => .ret (r, s)
  move : ∀ s r, I false s → ∃ s', L.host (.inr r) s = pure ((), s') ∧ I true s'
  last : ∀ s o, I true s → L.last (some o) s = pure o
theorem plainly (rel : Bool) : ∃ I, Plainly (Back.toForger rel) I := by
  obtain ⟨r, m⟩ := (Rejection.gridGaussian caps.bits).support_nonempty
  cases rel
  all_goals
    refine ⟨fun b s => s.1 = (if b then some true else none) ∧ s.2.2.2 = fun _ => none, fun i g => ⟨r, m, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
    · rintro (_ | _) ⟨_, k, t, _⟩ x ⟨rfl, rfl⟩ <;> rfl
    · rintro ⟨_, k, t, _⟩ r ⟨rfl, rfl⟩; exact ⟨_, rfl, rfl, rfl⟩
    · rintro ⟨_, k, t, _⟩ o ⟨rfl, rfl⟩; rfl
theorem Can.any {Q Z α σ τ : Type} {R : Q → Type} {V : Z → Type} {g : (z : Z) → V z} {h : Gives R σ} {s : σ}
    {p : Prog (Q ⊕ Z) (Two R V) α} {t : τ} {P : α → Prop} (a : Can (beside (fun _ _ _ => False) g) p t fun r => P r.1) :
    Can (beside h g) p s fun r => P r.1 ∧ r.2 = s := by
  induction p generalizing t with
  | ret _ => exact ⟨a, rfl⟩
  | draw q k ih => exact let ⟨b, m, e⟩ := a; ⟨b, m, ih b e⟩
  | ask x k ih =>
    obtain ⟨r, m, e⟩ := a
    rcases x with x | z
    · exact m.elim
    · obtain rfl : r = (g z, t) := m
      exact ⟨(g z, s), rfl, ih _ e⟩

/-! ## The four layers below the ideal signer -/
variable (L : Forger) (H : Bytes → Out) (G : (z : Sign.Fixed) → z.Ans Graupel.engine.toEngine)
abbrev low := flatly (flatly (flatly (fixed H) L) (After.toStatic exactly)) (After.toInner exactly)
abbrev signer := laid (low L H) (After.toCore exactly) G
variable {L H G} {I : Bool → L.σ → Prop} (hL : Plainly L I)
variable (I) in
/-- The states below the table, before and after the change. -/
def Low (b : Bool) (u : (After.toInner exactly).σ × (After.toStatic exactly).σ × L.σ × Unit) : Prop :=
  u.1.1 = (if b then some true else none) ∧ u.2.1.1 = (if b then some true else none) ∧ I b u.2.2.1
include hL
theorem low_hash {b u} (m : Low I b u) (x) : low L H (.inl (.ora (.inl (.inl (.h x))))) u (H x, u) := by
  obtain ⟨⟨_, a⟩, ⟨_, a'⟩, s, _⟩ := u
  obtain ⟨rfl, rfl, m⟩ := m
  refine on_ask (.inl (.ora (.inl (.h x)))) (·, _) (H x) (by cases b <;> rfl) rfl ?_
  refine on_ask (.inl (.ora (.inl (.h x)))) (·, _) (H x) (by cases b <;> rfl) rfl ?_
  exact on_ask x (·, s) (H x) (hL.hash b s x m) rfl rfl
theorem low_move {u} (m : Low I false u) (r) : ∃ u', low L H (.inr r) u ((), u') ∧ Low I true u' := by
  obtain ⟨⟨_, a⟩, ⟨_, a'⟩, s, _⟩ := u
  obtain ⟨rfl, rfl, m⟩ := m
  obtain ⟨s', e, m'⟩ := hL.move s r m
  refine ⟨((some true, a), (some true, a'), s', ()), ?_, rfl, rfl, m'⟩
  exact on_ask (.inr r) (fun _ => ((), some true, a)) () rfl rfl (on_ask (.inr r) (fun _ => ((), some true, a')) () rfl rfl (on_pure e))
omit hL in
theorem signer_fixed {s u} (agree : ∀ z v, written (plant s) z = some v → v = G z) (z) :
    signer L H G (.inl (.inl (.ora (.inr z)))) (s, u) (G z, s, u) := by
  have e := core_host z s
  unfold signer laid atop
  rw [e]
  rcases q : written (plant s) z with _ | v
  · exact ⟨_, rfl, rfl⟩
  · obtain rfl := agree z v q; rfl
theorem signer_hash {b s u} (m : Low I b u) (x) : signer L H G (.inl (.inl (.ora (.inl (.inl (.inl (.h x))))))) (s, u) (H x, s, u) :=
  on_ask (.inl (.ora (.inl (.inl (.h x))))) (·, s) (H x) (by rcases s with s | s <;> rfl) rfl (low_hash hL m x)

/-! ## All layers -/
omit hL
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (x : Party → RQ) (L H G) (W : Table)
abbrev two := flatly (flatly (signer L H G) (toSign E T x)) (After.imitate After.ideal F T N)
abbrev three := flatly (two L H G F T N x) (After.front After.ideal F T N)
abbrev ground := atop (three L H G F T N x) (exchange T N F W.seed W)
/-- The oracles that key generation and a signature with the nonce 0 call, with their answers. -/
def Easy : Oracle → Prop | .H _ | .expandA _ | .halvesSk _ | .halvesOk _ => True | _ => False
def Answers (g : (z : Oracle) → z.Ans) : Prop := (∀ y, g (.H y) = H y) ∧ ∀ z, g (expanding z) = expanded z (G z)
abbrev Whole := After.Bodies × (After.front After.ideal F T N).σ × (After.imitate After.ideal F T N).σ × (toSign E T x).σ ×
  (After.toCore exactly).σ × (After.toInner exactly).σ × (After.toStatic exactly).σ × L.σ × Unit
variable {L} (I)
/-- The states before the change (b says whether the choice is made) and after it. -/
def Early (b : Bool) (C : Finset Party) (u : Whole L F T N x) : Prop := ∃ V l f y π, u.2.1 = .inl (b, ⟨V, l⟩) ∧
  u.2.2.1 = .inl (b, V, After.fresh C, store f) ∧ u.2.2.2.1 = .inl (b, V, tries C, held C x) ∧ u.2.2.2.2.1 = .inl (b, y, π) ∧
  (b → y.2.isSome) ∧ (∀ j, j ∈ C ↔ Event.corrupt j ∈ l) ∧ (∀ z v, written π z = some v → v = G z) ∧ Low I false u.2.2.2.2.2
def Late (C : Finset Party) (u : Whole L F T N x) : Prop := Passed u.2.1 ∧ down F T N u.2.1 = C ∧ Passed u.2.2.1 ∧ Passed u.2.2.2.1 ∧
  ∃ π, u.2.2.2.2.1 = .inr (true, π) ∧ (∀ z v, written π z = some v → v = G z) ∧ Low I true u.2.2.2.2.2
variable {I H G F T N x W} {C : Finset Party} {u : Whole L F T N x} {g : (z : Oracle) → z.Ans}
theorem sums_pass {z a s₃ s₄ v} (h : signer L H G (.inl (.inl (.ora z))) (s₄, v) (a, s₄, v)) :
    flatly (signer L H G) (toSign E T x) (.inl (.inl (.ora z))) (s₃, s₄, v) (a, s₃, s₄, v) :=
  on_ask (.inl (.inl (.ora z))) (·, s₃) a (by rcases s₃ with s | s <;> rfl) rfl h
theorem two_fixed {s₂ s₃ s₄ v} (agree : ∀ z v, written (plant s₄) z = some v → v = G z) (z : Sign.Fixed) :
    two L H G F T N x (.inl (.inl (.ora (.inl (expanding z))))) (s₂, s₃, s₄, v) (expanded z (G z), s₂, s₃, s₄, v) :=
  on_ask (.inl (.inl (.ora (.inr z)))) (fun a => (expanded z a, s₂)) (G z) (by rcases s₂ with s | s <;> cases z <;> rfl) rfl
    (sums_pass (signer_fixed agree z))
theorem front_pass {z : Oracle} {a : z.Ans} {s₁ w} (h : two L H G F T N x (.inl (.inl (.ora (.inl z)))) w (a, w)) :
    three L H G F T N x (.inl (.inl (.oracle (.inl z)))) (s₁, w) (a, s₁, w) :=
  on_ask (.inl (.inl (.ora (.inl z)))) (·, s₁) a (by rcases s₁ with s | s <;> rfl) rfl h
theorem ground_ora (hL : Plainly L I) (ans : Answers H G g) {b} (low : Low I b u.2.2.2.2.2)
    (agree : ∀ z v, written (plant u.2.2.2.2.1) z = some v → v = G z) {z} (easy : Easy z) :
    ground L H G F T N x W (.inl (.inl (.oracle (.inl z)))) u (g z, u) := by
  obtain ⟨k, s₁, s₂, s₃, s₄, v⟩ := u
  have fix (z : Sign.Fixed) : three L H G F T N x (.inl (.inl (.oracle (.inl (expanding z))))) (s₁, s₂, s₃, s₄, v) (g (expanding z), s₁, s₂, s₃, s₄, v) :=
    ans.2 z ▸ front_pass (two_fixed agree z)
  cases z <;> try exact easy.elim
  · rename_i y
    exact ⟨_, front_pass (on_ask (.inl (.inl (.ora (.inl (.inl (.inl (.h y))))))) (·, s₂) (H y)
      (by clear low agree fix; rcases s₂ with s | s <;> rfl) (by rw [ans.1]) (sums_pass (signer_hash hL low y))), rfl⟩
  · exact ⟨_, fix (.a _), rfl⟩
  · rename_i y
    refine ⟨_, fix (.main (Equiv.swap W.seed W.seed y)), ?_⟩
    show ((g (.halvesSk (Equiv.swap W.seed W.seed y)), k), _) = _
    rw [Equiv.swap_self]; rfl
  · rename_i y
    refine ⟨_, fix (.sub (Equiv.swap W.seed W.seed y)), ?_⟩
    show ((g (.halvesOk (Equiv.swap W.seed W.seed y)), k), _) = _
    rw [Equiv.swap_self]; rfl
theorem ground_refuses {i} (e : ¬ (i ∉ down F T N u.2.1 ∧ #(down F T N u.2.1) + 1 < T)) :
    ground L H G F T N x W (.inl (.inl (.corrupt i))) u (none, u) :=
  ⟨(none, u.2), on_pure (front_refuses e), rfl⟩
theorem ground_fell {i k w r w'} (h : three L H G F T N x (.inl (.inl (.corrupt i))) w (some r, w')) :
    ground L H G F T N x W (.inl (.inl (.corrupt i))) (k, w) (some (reseat W.seed r.1, r.2.map (reseat W.seed)), k, w') := ⟨_, h, rfl⟩
theorem ground_moved {d : Tamper.Change} {k w w'} (h : three L H G F T N x (.inl (.inr
    { d with handle := some (After.handle F T N d (d.table (fill k (IdealKeygen.seeded W.seed W)))) })) w ((), w')) :
    ground L H G F T N x W (.inl (.inr d)) (k, w) ((), k, w') := ⟨_, h, rfl⟩
theorem Early.down {b} (m : Early G I F T N x b C u) : down F T N u.2.1 = C := by
  obtain ⟨V, l, f, y, π, e, -, -, -, -, same, -⟩ := m
  rw [e]; ext j; exact mem_struck.trans (same j).symm
theorem ground_falls {b} (m : Early G I F T N x b C u) {i} (c : i ∉ C ∧ #C + 1 < T) :
    ∃ r u', ground L H G F T N x W (.inl (.inl (.corrupt i))) u (some r, u') ∧ Early G I F T N x b (insert i C) u' := by
  have ok := (room_iff u.2.1 i).2 (m.down ▸ c)
  obtain ⟨k, s₁, s₂, s₃, s₄, v⟩ := u
  obtain ⟨V, l, f, y, π, rfl, rfl, rfl, rfl, chosen, same, agree, low⟩ := m
  have e : flatly (signer L H G) (toSign E T x) (.inl (.inl (.fall i))) (.inl (b, V, tries C, held C x), .inl (b, y, π), v)
      (some (x i), .inl (b, V, tries (insert i C), held (insert i C) x), .inl (b, y, π), v) := by
    refine (congrArg (fun p => Can _ (_ <$> Prog.via After.widen (_ <$> p)) _ _) (if_pos c)).mpr ?_
    simp only [showing, held_insert, Pi.zero_apply, add_zero]
    exact ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩
  have e₂ : two L H G F T N x (.inl (.inl (.mark i))) (.inl (b, V, After.fresh C, store f), .inl (b, V, tries C, held C x), .inl (b, y, π), v)
      (some (x i), .inl (b, V, After.fresh (insert i C), store (update f i (x i))), .inl (b, V, tries (insert i C), held (insert i C) x), .inl (b, y, π), v) :=
    on_ask (.inl (.inl (.fall i))) (fun r => (some (r.getD 0), .inl (b, V, After.fresh (insert i C), store (update f i (r.getD 0))))) (some (x i))
      (congrArg (fun p => _ <$> Prog.via After.widen (_ <$> p))
        ((After.before_mark ⟨F, T, N, V⟩ (Wide.imitating ⟨F, T, N, V⟩) C i (store f)).trans (if_pos c))) rfl e
  have e₃ : three L H G F T N x (.inl (.inl (.corrupt i))) (.inl (b, ⟨V, l⟩), .inl (b, V, After.fresh C, store f), .inl (b, V, tries C, held C x), .inl (b, y, π), v)
      (some ((⟨⟨i, T, N, fill 0 V, 0, x i, 0⟩, fun _ => .idle, fun _ => none⟩ : State E), []), .inl (b, ⟨V, .corrupt i :: l⟩),
        .inl (b, V, After.fresh (insert i C), store (update f i (x i))), .inl (b, V, tries (insert i C), held (insert i C) x), .inl (b, y, π), v) :=
    on_ask (.inl (.inl (.mark i))) (fun v => (some ((⟨⟨i, T, N, fill 0 V, 0, v.getD 0, 0⟩, fun _ => .idle, fun _ => none⟩ : State E), []),
      .inl (b, ⟨V, .corrupt i :: l⟩))) (some (x i)) (congrArg (fun p => _ <$> Prog.via After.widen p) (if_pos ok)) rfl e₂
  refine ⟨_, _, ground_fell e₃, V, _, _, y, π, rfl, rfl, rfl, rfl, chosen, fun j => ?_, agree, low⟩
  simp [same]
theorem ground_choice (m : Early G I F T N x false C u) (c) :
    ∃ b u', ground L H G F T N x W (.inr c) u (some b, u') ∧ Early G I F T N x true C u' := by
  obtain ⟨k, s₁, s₂, s₃, s₄, v⟩ := u
  obtain ⟨V, l, f, y, π, rfl, rfl, rfl, rfl, -, same, agree, low⟩ := m
  have e : three L H G F T N x (.inr c) (.inl (false, ⟨V, l⟩), .inl (false, V, After.fresh C, store f), .inl (false, V, tries C, held C x),
      .inl (false, y, π), v) (some y.1, .inl (true, ⟨fill y.1 V, l⟩), .inl (true, fill y.1 V, After.fresh C, store f),
      .inl (true, fill y.1 V, tries C, held C x), .inl (true, (y.1, some c), π), v) :=
    on_ask (.inr c) (fun r => (some (r.getD 0), .inl (true, ⟨fill (r.getD 0) V, l⟩))) (some y.1) rfl rfl
      (on_ask (.inr c) (fun r => (some (r.getD 0), .inl (true, fill (r.getD 0) V, After.fresh C, store f))) (some y.1) rfl rfl
      (on_ask (.inr c) (fun r => (some (r.getD 0), .inl (true, fill (r.getD 0) V, tries C, held C x))) (some y.1) rfl rfl (on_pure rfl)))
  exact ⟨y.1, (y.1, _), ⟨_, e, rfl⟩, _, l, f, _, π, rfl, rfl, rfl, rfl, fun _ => rfl, same, agree, low⟩
theorem ground_change (hL : Plainly L I) (m : Early G I F T N x true C u) (d) :
    ∃ u', ground L H G F T N x W (.inl (.inr d)) u ((), u') ∧ Late G I F T N x C u' := by
  have down := m.down
  obtain ⟨k, s₁, s₂, s₃, s₄, v⟩ := u
  obtain ⟨V, l, f, ⟨y, _ | c⟩, π, rfl, rfl, rfl, rfl, chosen, same, agree, low⟩ := m
  · exact nomatch chosen rfl
  have e (d : Tamper.Change) := low_move (H := H) hL low (exactly.down c d.shift.2)
  choose v' q low' using e
  have e (d : Tamper.Change) : three L H G F T N x (.inl (.inr d)) (.inl (true, ⟨V, l⟩), .inl (true, V, After.fresh C, store f),
      .inl (true, V, tries C, held C x), .inl (true, (y, some c), π), v) ((), frontAt F T N (d.table V) (After.handle F T N d (d.table V)) l,
      imitateAt F T N (d.table V) (After.handle F T N d (d.table V)) d C (f + d.shares), signAt x (d.table V) d.shares C, .inr (true, π), v' d) :=
    on_ask (.inl (.inr d)) (fun _ => ((), _)) () rfl rfl (on_ask (.inl (.inr d)) (fun _ => ((), _)) () rfl rfl
      (on_ask (.inl (.inr d.shift)) (fun _ => ((), _)) () rfl rfl (on_ask (.inr (exactly.down c d.shift.2)) (fun _ => ((), _)) () rfl rfl (q d))))
  exact ⟨_, ground_moved (e _), ⟨_, rfl⟩, down, ⟨_, rfl⟩, ⟨_, rfl⟩, π, rfl, agree, low' _⟩
theorem planted_agree (ρ s : Key) (z v) (e : written ⟨ρ, s, G (.a ρ), G (.main s), G (.sub s)⟩ z = some v) : v = G z := by
  cases z <;> simp only [written] at e <;> split_ifs at e with c <;> cases e <;> subst c <;> rfl
/-- The first steps of the three layers above the ideal signer. -/
theorem can_central {i : After.Public Graupel.engine} {s₄ v} (agree : ∀ z v, written (plant s₄) z = some v → v = G z)
    (B : After.Adversary After.ideal F T N) {P} (run : let W := Table.above ⟨i, G (.a i.rho), G (.main i.seed), G (.sub i.seed)⟩
      Can (three L H G F T N x) (B (W, fun _ => none)) (.inl (false, ⟨W, []⟩), .inl (false, W, After.fresh ∅, store 0),
        .inl (false, W, tries ∅, held ∅ x), s₄, v) fun r => Passed r.2.1 ∧ Passed r.2.2.1 ∧ Passed r.2.2.2.1 ∧
          P (if Common.weight r.1.sig.h ≤ 55 then some (r.1.msg, r.1.sig) else none, r.2.2.2.2)) :
    Can (signer L H G) (Back.central F T N x B i) (s₄, v) P := by
  let W := Table.above ⟨i, G (.a i.rho), G (.main i.seed), G (.sub i.seed)⟩
  refine can_start some_mem i (.inl (false, W, tries ∅, held ∅ x))
    ⟨_, signer_fixed agree (.a i.rho), _, signer_fixed agree (.main i.seed), _, signer_fixed agree (.sub i.seed), rfl⟩ ?_
  refine can_start some_mem i (.inl (false, W, After.fresh ∅, store 0)) ⟨_, sums_pass (signer_fixed agree (.a i.rho)), _,
    sums_pass (signer_fixed agree (.main i.seed)), _, sums_pass (signer_fixed agree (.sub i.seed)), rfl⟩ ?_
  refine can_start some_mem (W, fun _ => none) (.inl (false, ⟨W, []⟩))
    ⟨_, two_fixed agree (.a i.rho), _, two_fixed agree (.main i.seed), _, two_fixed agree (.sub i.seed), rfl⟩ (run.mono ?_)
  rintro ⟨f, _, _, _, w⟩ ⟨⟨s₁, rfl⟩, ⟨s₂, rfl⟩, ⟨s₃, rfl⟩, e⟩
  have l₁ : (After.front After.ideal F T N).last f (.inr (true, s₁)) = pure (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) := rfl
  dsimp only at e ⊢
  rw [l₁]
  generalize (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) = o at e ⊢
  exact e
/-- The first steps of the four layers below it. -/
theorem can_signer (hL : Plainly L I) (ρ s : Key) (t : Vec 6 Fq) (X : After.Caller After.ideal) {P : Bytes × Sig → Prop}
    (run : ∀ v, Low I false v → Can (signer L H G) (X ⟨ρ, t, s, 0, 0⟩) (.inl (false, (0, none), ⟨ρ, s, G (.a ρ), G (.main s), G (.sub s)⟩), v)
      fun r => (∃ o, r.1 = some o ∧ P o) ∧ Passed r.2.1 ∧ Low I true r.2.2) :
    Can (fixed H) (L.run (Back.fresh ((After.toCore exactly).run X)) ((ρ, G (.a ρ)), t)) () (P ·.1) := by
  refine can_run some_mem ((Can.any (P := fun y => y.1 = (ρ, G (.a ρ), t) ∧ I false y.2) (hL.first ((ρ, G (.a ρ)), t) _)).mono ?_)
  rintro ⟨⟨_, s₇⟩, _⟩ ⟨⟨rfl, i₇⟩, rfl⟩
  have full (z) : G z ∈ (Sign.Fixed.dist _ z).support := by cases z <;> exact PMF.mem_support_uniformOfFintype _
  refine can_start some_mem (ρ, G (.a ρ), t) (none, ⟨fun _ => false, fun _ => none, fun _ _ => none, fun _ => ∅, fun _ => false, 0⟩) rfl ?_
  refine can_start some_mem (ρ, G (.a ρ), t) (none, fun _ => none) rfl ?_
  refine can_start (g := G) full ⟨ρ, t, s, 0, 0⟩ (.inl (false, (0, none), ⟨ρ, s, G (.a ρ), G (.main s), G (.sub s)⟩))
    ⟨(s, (G (.main s), 0), G (.sub s), 0), PMF.mem_support_uniformOfFintype _, rfl⟩ ((run _ ⟨rfl, rfl, i₇⟩).mono ?_)
  rintro ⟨_, _, ⟨_, a⟩, ⟨_, a'⟩, s', _⟩ ⟨⟨o, rfl, p⟩, ⟨π, rfl⟩, rfl, rfl, m⟩
  show Can _ (L.last (some o) s') _ _
  rw [hL.last _ _ m]
  exact p
/-- From a path of B on the ground to a path of the key-only forger. -/
theorem can_lower (hL : Plainly L I) {ρ s : Key} {t : Vec 6 Fq} (seed : s ∈ (Keygen.Whole.seeds ρ).support)
    (B : After.Adversary After.ideal F T N) {P : Bytes × Sig → Prop}
    (run : let W : Table := ⟨⟨ρ, t, s, 0, 0⟩, G (.a ρ), G (.main s), G (.sub s)⟩; ∀ u, Early G I F T N x false ∅ u →
      Can (ground L H G F T N x W) (B (W, fun _ => none)) u fun r => P (r.1.msg, r.1.sig) ∧ Common.weight r.1.sig.h ≤ 55 ∧ ∃ C, Late G I F T N x C r.2) :
    Can (fixed H) (L.run (Back.fresh ((After.toCore exactly).run (Back.central F T N x (reseeded T N F B)))) ((ρ, G (.a ρ)), t)) () (P ·.1) := by
  refine can_signer hL ρ s t _ fun v low => can_central (G := G) (by exact planted_agree ρ s) _ ⟨s, seed, Can.map (Can.serve ((run (0, _)
    ⟨_, [], 0, _, _, rfl, rfl, rfl, rfl, nofun, by simp, planted_agree ρ s, low⟩).mono ?_))⟩
  rintro ⟨f, u⟩ ⟨p, light, C, a₁, -, a₂, a₃, π, e, -, low'⟩
  refine ⟨a₁, a₂, a₃, ⟨_, ?_, p⟩, ⟨_, e⟩, low'⟩
  dsimp only at light ⊢
  rw [if_pos light]
end Graupel.Adaptive.Keygen.Control.Dummy
