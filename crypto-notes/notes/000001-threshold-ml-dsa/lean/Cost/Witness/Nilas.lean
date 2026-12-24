import Cost.Proof.Nilas.Base
import Cost.Witness.Ladder
import ShortLived.Witness.Sure
/-! # Witnesses for Nilas with counted reductions -/
noncomputable section
set_option maxRecDepth 8000
namespace Cost.Nilas.Witness
open Classical Common _root_.Nilas Val Cost.Ladder
open ShortLived (rows)
open ShortLived.Witness (zeroSig zeroAt sure accepts_zero)
open Data (code)
variable {P : Params} {L : ℕ}

abbrev Given (L : ℕ) := (Rho × Mat) × List (stock L).PK
/-- The first identity key, and the committee that holds it at both of its places. -/
def first (i : Given L) : Instance := i.2.headD (i.1, 0)
def twice (i : Given L) : Committee (stock L).PK := ⟨2, 2, 0, [first i, first i]⟩
/-- A certificate for the key 0 under this committee, with one signature on the empty message. -/
def claim (i : Given L) (σ s : Sig) : Output (stock L) := ⟨twice i, ⟨[1, 2], i.1.1, 0, high 0, ⟨0, 0, []⟩, [σ, σ]⟩, 0, [], [], [s]⟩
def blank : Sig := ⟨[], 0, fun _ => false⟩
/-- A player that makes an Offer, a corruption and one query. -/
def player (P : Params) (L : ℕ) : Player L P := fun i =>
  .ask (.offer 0 (twice i) 1) fun _ => .ask (.corrupt 0) fun _ => .ask (.point (.h [])) fun _ => .ret (claim i blank blank)
/-- At each row it meets the caps with two moves, and the rules with one query. It fails the caps with no Offer. -/
def CapsMet : Prop := ∀ r ∈ rows, ∀ T L n, Capped (player (rowParams r T) L) ⟨n, 2, 1, 1, 1, 2 ^ 20, 2 ^ 20⟩ ∧
  (Rules.counted 1).Bounds Move.isOracle (player (rowParams r T) L) ∧ ¬ Capped (player (rowParams r T) L) ⟨n, 2, 0, 1, 1, 2 ^ 20, 2 ^ 20⟩
/-- It hopes that the first identity key has the secret 0, and makes the vouch and the signature under keys 0. -/
def forge (b : ℕ) (i : Given L) : _root_.Nilas.Code (stock L).PK b (Output (stock L)) := do
  let h ← G (.list (twice i))
  let σ ← zeroSig hashH (first i).1 (formatted vouchContext (Vouch.bytes ⟨h, [1, 2], .of i.1 0, ⟨0, 0, []⟩⟩))
  pure (claim i σ (← zeroSig hashH i.1 (formatted [] [])))
def query (x : Point (stock L).PK P.b) : Prog (Move P (stock L)) Seen x.Ans := call (R := Seen) (.point x)
def hopeful (P : Params) (L : ℕ) : Player L P := fun i => (forge P.b i).via query
/-- The game can be won. At threshold 2 with one party this player meets the caps with seven queries, and wins whenever that secret
is 0, which has a positive chance. -/
def CanBeWon : Prop := ∀ (P : Params) L, Capped (hopeful P L) ⟨1, 0, 0, 0, 1, 0, 2 ^ 20⟩ ∧ (Rules.counted 7).Bounds Move.isOracle (hopeful P L) ∧
  (P.T = 2 → (Stock.key 0).toReal ≤ chance P (stock L) 1 (rival (hopeful P L))) ∧
  ∀ r ∈ rows, 0 < chance (rowParams r 2) (stock L) 1 (rival (hopeful _ L))
/-- What a corruption shows fixes each run that holds no nonce beyond those it made. Without that condition it does not. -/
def ViewKeeps : Prop := ∀ (IK : Type) (b : ℕ), (∀ r r' : _root_.Nilas.Run IK b, r.Tidy → r'.Tidy → view r = view r' → r = r') ∧
  ∃ r r' : _root_.Nilas.Run IK b, r ≠ r' ∧ view r = view r'

theorem viewKeeps : ViewKeeps := fun IK b => by
  refine ⟨fun r r' t t' e => ?_, ⟨0, ⟨0, 0, 0, []⟩, 0, 0, 0, 0, 0, none, none, fun _ => none, 0, 0, 0, 0, []⟩,
    ⟨0, ⟨0, 0, 0, []⟩, 0, 0, 0, 0, 0, none, none, fun _ => some ⟨0, 0, 0, none⟩, 0, 0, 0, 0, []⟩, fun e => ?_, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, f, m, _, _, _, _⟩ := r
    obtain ⟨_, _, _, _, _, _, _, _, _, f', _, _, _, _, _⟩ := r'
    simp only [view, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, e⟩ := e
    obtain rfl : f = f' := funext fun k => by
      rcases lt_or_ge k m with h | h
      exacts [List.map_inj_left.1 e k (List.mem_range.2 h), (t k h).trans (t' k h).symm]
    rfl
  · exact nomatch congrFun (congrArg _root_.Nilas.Run.nonces e) 0
theorem size_twice (i : Given L) : (code (twice i)).size ≤ 2 ^ 19 + 20 := by
  have := size_instance (first i)
  change Nat.size 2 + 1 + (Nat.size 2 + 1 + (Nat.size 0 + 1 + ((code (first i)).size + ((code (first i)).size + (Nat.size 0 + 1) + 1) + 1) + 1) + 1) + 1 ≤ _
  rw [show Nat.size 2 = 2 by decide, Nat.size_zero]; omega
theorem size_sig {s : Sig} (h : s.ct.length ≤ 48) : (code s).size ≤ 40000 := by
  have a : (code s.ct).size ≤ 386 := (sized_pack.2 ⟨rfl, by omega⟩ : sized 386 s.ct _).2
  have b : (code s.z).size ≤ 32001 := (Small.out s.z).trans (by decide +kernel)
  have c : (code s.h).size ≤ 5000 := (Small.out s.h).trans (by decide +kernel)
  change (code s.ct).size + ((code s.z).size + (code s.h).size + 1) + 1 ≤ _; omega
theorem size_claim (i : Given L) {σ s : Sig} (h : σ.ct.length ≤ 48) (h' : s.ct.length ≤ 48) : (code (claim i σ s)).size ≤ 2 ^ 20 := by
  have a := size_twice i; have b := size_sig h; have c := size_sig h'; have d := size_mat 0
  have e : (code i.1.1).size ≤ 258 := Small.out (α := Fin 32 → Fin 256) _
  have f : (code (high 0)).size ≤ 20000 := (Small.out (high 0)).trans (by decide +kernel)
  have g : (code ([1, 2] : List ℕ)).size ≤ 10 := by decide +kernel
  have k : (code (⟨0, 0, []⟩ : Terms)).size ≤ 10 := by decide +kernel
  have n : (code ([] : Bytes)).size ≤ 2 := by decide +kernel
  change (code (twice i)).size + (((code ([1, 2] : List ℕ)).size + ((code i.1.1).size + ((code (0 : Mat)).size + ((code (high 0)).size +
    ((code (⟨0, 0, []⟩ : Terms)).size + ((code σ).size + ((code σ).size + 1 + 1) + 1) + 1) + 1) + 1) + 1) + 1) +
    (1 + ((code ([] : Bytes)).size + ((code ([] : Bytes)).size + ((code s).size + 1 + 1) + 1) + 1) + 1) + 1) + 1 ≤ _
  omega
theorem capsMet : CapsMet := fun r _ T L n => by
  have z {p : Prop} [Decidable p] (h : ¬ p) : (true && decide p).toNat ≤ 0 := by simp [h]
  have o (i : Given L) : ¬ 2 ^ 20 < (code (.offer 0 (twice i) 1 : Move (rowParams r T) (stock L))).size := by
    have := size_twice i
    change ¬ _ < Nat.size 1 + 1 + (1 + ((code (twice i)).size + (Nat.size 1 + 1) + 1) + 1) + 1
    rw [Nat.size_one]; omega
  have c : ¬ 2 ^ 20 < Nat.size 8 + 1 + 1 + 1 := by norm_num [size_log]
  refine ⟨fun i => ⟨⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩,
    ⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩, ⟨Nat.zero_le _, fun _ => ⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩,
    ⟨z (o i), fun _ => ⟨(z c).trans (Nat.zero_le _), fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩, fun _ _ _ => ⟨le_rfl, size_claim i (Nat.zero_le _) (Nat.zero_le _)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 1 fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩, fun h => ?_⟩
  exact absurd (show 1 ≤ 0 from (h (default, [])).2.1.1) (by decide)
theorem calls_query {α : Type} {o : Move P (stock L) → Bool} (h : ∀ x, o (.point x) = false) :
    ∀ p : _root_.Nilas.Code (stock L).PK P.b α, (p.via query).Calls o 0 ∧ Law.Calls o (p.via query) 0
  | .ret _ => ⟨trivial, trivial⟩
  | .draw _ k => ⟨fun b => (calls_query h (k b)).1, fun b _ => (calls_query h (k b)).2⟩
  | .ask x k => ⟨⟨(congrArg Bool.toNat (h x)).le, fun r => by rw [Nat.zero_sub]; exact (calls_query h (k r)).1⟩,
    ⟨(congrArg Bool.toNat (h x)).le, fun r => by rw [Nat.zero_sub]; exact (calls_query h (k r)).2⟩⟩
theorem served {α : Type} (a keys) (g : State P (stock L)) (p : _root_.Nilas.Code (stock L).PK P.b α) :
    (((p.via query).via fun x => seen x <$> call x).serve (host P (stock L) a) g).via (signing P (stock L) keys) = (·, g) <$> p := by
  induction p with
  | ret _ => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
instance {IK : Type} {b : ℕ} : ∀ x : Point IK b, Countable x.Ans := fun x => by cases x <;> infer_instance
open ShortLived.Witness (fixed_bind fixed_map) in
theorem wins_fixed {I : SigScheme Bytes fun _ => Out} (hT : P.T = 2) (g : (x : Point I.PK P.b) → x.Ans) (a : Rho × Mat) (k : I.PK × I.SK) (σ : I.Sig) (s : Sig)
    (hv : fixed g (onH P I (I.verify k.1 (formatted vouchContext (Vouch.bytes ⟨g (.list ⟨2, 2, 0, [k.1, k.1]⟩), [1, 2], .of a 0, ⟨0, 0, []⟩⟩)) σ)) = .pure True)
    (hs : fixed g (accepts hashH 55 (.of a 0) (formatted [] []) s) = .pure True) :
    fixed g (wins P I a ⟨⟨2, 2, 0, [k.1, k.1]⟩, ⟨[1, 2], a.1, 0, high 0, ⟨0, 0, []⟩, [σ, σ]⟩, 0, [], [], [s]⟩ ⟨[k], [], fun _ => none, 0, []⟩) = .pure True := by
  have e (x) : fixed g (G x : _root_.Nilas.Code I.PK P.b _) = .pure (g x) := rfl
  have fb {α β : Type} (p : _root_.Nilas.Code I.PK P.b α) (f : α → _root_.Nilas.Code I.PK P.b β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := fixed_bind g p f
  have fm {α β : Type} (p : _root_.Nilas.Code I.PK P.b α) (f : α → β) : fixed g (f <$> p) = (fixed g p).bind fun a => .pure (f a) := fixed_map g p f
  have fp {α : Type} (x : α) : fixed g (pure x : _root_.Nilas.Code I.PK P.b α) = .pure x := rfl
  have pk : Certificate.pk a (⟨[1, 2], a.1, 0, high 0, ⟨0, 0, []⟩, [σ, σ]⟩ : Certificate I.Sig) = .of a 0 := by simp [Certificate.pk, PK.of]
  have one : (⟨2, 2, 0, [k.1, k.1]⟩ : Committee I.PK).key 1 = some k.1 := rfl
  have two : (⟨2, 2, 0, [k.1, k.1]⟩ : Committee I.PK).key 2 = some k.1 := by simp [Committee.key]
  simp only [wins, tests, pk, hT, List.zip_cons_cons, List.zip_nil_right, List.take_succ_cons, List.take_zero, List.mapM_cons, List.mapM_nil, one, two,
    List.map_cons, List.map_nil, List.mem_singleton, if_true, fb, fm, fp, PMF.pure_bind, e, hv, hs]
  simp [one, Committee.Ok, State.approvals]
  exact congrArg _ (eq_true ⟨0, k.1, ⟨k.2, rfl⟩, 1, True, .inl ⟨rfl, rfl, trivial⟩, trivial⟩)
theorem wins_at_zero (hT : P.T = 2) (a a' : Rho × Mat) : lazy Point.law (forge P.b (a, [(a', 0)]) >>= fun o =>
    wins P (stock L) a o ⟨[((a', 0), a', 0)], [], fun _ => none, 0, []⟩) (fun _ => none) True = 1 := by
  refine (ENNReal.toReal_eq_one_iff _).1 (sure _ fun g => ?_)
  have e : ∀ x, fixed g (hashH x : _root_.Nilas.Code (stock L).PK P.b Out) = .pure ((fun x => g (.h x)) x) := fun _ => rfl
  have ran (i : Given L) : fixed g (forge P.b i) = .pure (claim i (zeroAt (fun x => g (.h x)) (first i).1 (formatted vouchContext
      (Vouch.bytes ⟨g (.list (twice i)), [1, 2], .of i.1 0, ⟨0, 0, []⟩⟩))) (zeroAt (fun x => g (.h x)) i.1 (formatted [] []))) := rfl
  refine (ShortLived.Witness.fixed_bind g _ _).trans ((congrArg (PMF.bind · _) (ran _)).trans ((PMF.pure_bind ..).trans ?_))
  exact wins_fixed (I := stock L) hT g a ((a', 0), a', 0) _ _ ((congrArg (fixed g) (Common.via_accepts' hashH World.rom.hash 55 (.of a' 0) _ _)).trans
    (accepts_zero (hash := fun x => (World.rom.hash x).via hashH) (H := fun x => g (.h x)) (fun _ => rfl) a' _)) (accepts_zero e a _)
theorem bind_ge {α β : Type} (p : PMF α) {f : α → PMF β} {z : β} {c : ENNReal} (h : ∀ x, c ≤ f x z) : c ≤ p.bind f z := by
  rw [PMF.bind_apply]
  calc c = ∑' x, p x * c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun x => mul_le_mul_right (h x) _
theorem zero_key : Stock.key 0 ≠ 0 := by
  have e (n : ℕ) : (0 : Vec n ℤ) ∈ (boxInt n (-4) 8).support :=
    (PMF.mem_support_map_iff ..).2 ⟨fun _ => 4, PMF.mem_support_uniformOfFintype _, funext fun _ => rfl⟩
  exact (PMF.mem_support_bind_iff ..).2 ⟨0, e 5, (PMF.mem_support_bind_iff ..).2 ⟨0, e 6, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
theorem canBeWon : CanBeWon := fun P L => by
  have main (P : Params) (hT : P.T = 2) : (Stock.key 0).toReal ≤ chance P (stock L) 1 (rival (hopeful P L)) := by
    let rest (a : Rho × Mat) (k : (stock L).PK × (stock L).SK) := lazy Point.law (((rival (hopeful P L) (a, [k.1])).serve (host P (stock L) a)
      ⟨[k], [], fun _ => none, 0, []⟩).via (signing P (stock L) [k]) >>= fun r => wins P (stock L) a r.1 r.2) fun _ => none
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (bind_ge (unif (Rho × Mat)) fun a => bind_ge (unif (Rho × Mat)) fun a' => ?_)
    change _ ≤ Stock.key.bind (fun s => rest a ((a', shown false (image a'.2 s)), a', s)) True
    have z : shown false (image a'.2 0) = 0 := by rw [Common.image_zero]; funext i; simp [shown, scaleUp, high_form, modpm]
    have w : rest a ((a', shown false (image a'.2 0)), a', 0) True = 1 := by
      rw [z]; simp only [rest, rival, hopeful, served, bind_map_left]; exact wins_at_zero hT a a'
    rw [PMF.bind_apply]
    exact le_trans (by rw [w, mul_one]) (ENNReal.le_tsum 0)
  have len (o : Out) : (take 48 o).length ≤ 48 := List.length_take_le ..
  exact ⟨fun i => ⟨(calls_query (fun _ => rfl) _).1, (calls_query (fun _ => rfl) _).1, (calls_query (fun _ => rfl) _).2, (calls_query (fun _ => rfl) _).2,
      fun _ _ _ _ _ _ _ => ⟨le_rfl, size_claim i (len _) (len _)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 7 fun _ => ⟨show 1 ≤ 7 by decide, fun _ => ⟨show 1 ≤ 6 by decide, fun _ => ⟨show 1 ≤ 5 by decide, fun _ =>
      ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩, main P,
    fun r _ => (ENNReal.toReal_pos zero_key (PMF.apply_ne_top _ _)).trans_le (main _ rfl)⟩
end Cost.Nilas.Witness
