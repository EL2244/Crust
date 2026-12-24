import MoulinHelped.Sealed.OnBytes.Proof.TablesDrawBox
/-! # Draws and secrets are hidden -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β : Type}
open Many (Up low lowLaw isEval)
set_option exponentiation.threshold 600

abbrev WideAt (G : Setup) := (Cell G ⊕ Ora) ⊕ Bool × Party G × Source
theorem primed_eq (k : ℕ) (f : (q : Prim G) → Prog (WideAt G) (Wide G) q.Ans) (e : ∀ q, priming k q () = (·, ()) <$> f q) (B : Caller (Prim.Ans (G := G))) :
    (primed G k).chance B = (lazy (wideLaw G) ((B ()).via f) (fun _ => none) true).toReal := by
  rw [primed, chance_on]
  refine congrArg (fun p => (lazy (wideLaw G) p (fun _ => none) true).toReal) ?_
  show (B ()).serve (priming k) () >>= (fun r => pure r.1) = _
  induction B () with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show (priming _ x () >>= _) >>= _ = f x >>= _
    rw [e, bind_map_left, LawfulMonad.bind_assoc]; exact congrArg _ (funext ih)
def direct (k : ℕ) (q : Prim G) : Prog (WideAt G) (Wide G) q.Ans := Prod.fst <$> priming k q ()
theorem priming_eq (k : ℕ) (q : Prim G) : priming k q () = (·, ()) <$> direct k q := by
  rw [direct, Functor.map_map]; exact (LawfulFunctor.id_map _).symm
theorem via_twice {Q₁ Q₂ Q₃ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} (h : (x : Q₁) → Prog Q₂ R₂ (R₁ x))
    (g : (x : Q₂) → Prog Q₃ R₃ (R₂ x)) (p : Prog Q₁ R₁ α) : (p.via h).via g = p.via fun x => (h x).via g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (Hop.via_bind g (h x) _).trans (congrArg _ (funext ih))
/-- One level: the cells of both games lie among the cells of the box, through the map e. -/
theorem level {X : Type} {Y : X → Type} [∀ x, Countable (Y x)] (ν : (x : X) → PMF (Y x)) (k : ℕ)
    (e : WideAt G → Hop.Keyed.Cell Dig (Party G × Source) X ⊕ WideAt G) (c : (z : WideAt G) → Many.Low Dig (Party G × Source) Y (Wide G) (e z) → Wide G z)
    (inj : Injective e) (law : ∀ z, (lowLaw ν (wideLaw G) (e z)).map (c z) = wideLaw G z)
    (r : (q : Prim G) → Prog _ (Up Dig (Party G × Source) Y (Wide G)) q.Ans)
    (early : ∀ q, (direct k q).via (fun z => c z <$> call (e z)) = (r q).via (low false))
    (late : ∀ q, (direct (k + 1) q).via (fun z => c z <$> call (e z)) = (r q).via (low true))
    (marked : ∀ q : Prim G, q.marked → ∃ a, ∃ f : Up Dig (Party G × Source) Y (Wide G) a → q.Ans, r q = .ask a (fun y => .ret (f y)) ∧ ¬ isEval a)
    (quiet : ∀ q : Prim G, ¬ q.marked → Law.Calls Many.isAsk (r q) 0) (few : ∀ q : Prim G, Upto isEval (r q) q.draws.toNat)
    (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ) (hv : v.Bounds Prim.marked B) (h : Law.Calls Prim.draws (B ()) m) :
    Near ((primed G k).chance B) ((primed G (k + 1)).chance B) (v.hideX 1 0 (m / 2 ^ 512)) (v.hideE 1 0 (m / 2 ^ 512) + m ^ 2 / 2 ^ 513) := by
  have := Many.hidden m ν (wideLaw G) r Prim.marked marked quiet B v hv (Upto.via ⟨h⟩ few).1
  have card : ((Fintype.card Dig : ℕ) : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  rw [card, show (2 : ℝ) * 2 ^ 512 = 2 ^ 513 by norm_num, via_twice, via_twice, ← funext early, ← funext late, ← via_twice, ← via_twice,
    tools.tables.1 _ _ _ _ _ _ _ e c _ inj law, tools.tables.1 _ _ _ _ _ _ _ e c _ inj law] at this
  rwa [primed_eq k _ (priming_eq k), primed_eq (k + 1) _ (priming_eq (k + 1))]

/-! ## Draws -/
abbrev Rest₁ (G : Setup) := Bool × Party G × ℕ
def place₁ : WideAt G → Hop.Keyed.Cell Dig (Party G × Source) (Rest₁ G) ⊕ WideAt G
  | .inl (.inl (.base (.nonce dr i n))) => .inl (.base dr (false, i, n))
  | .inl (.inl (.base (.secret dr i n))) => .inl (.base dr (true, i, n))
  | .inl (.inl (.nonce i s)) => .inl (.own (i, s) (false, i, s.1 % 2 ^ 64))
  | .inr (false, i, s) => .inl (.name (i, s))
  | .inr (true, i, s) => .inl (.own (i, s) (true, i, s.1 % 2 ^ 64))
  | z => .inr z
def back₁ : Hop.Keyed.Cell Dig (Party G × Source) (Rest₁ G) ⊕ WideAt G → WideAt G
  | .inl (.base dr (false, i, n)) => .inl (.inl (.base (.nonce dr i n)))
  | .inl (.base dr (true, i, n)) => .inl (.inl (.base (.secret dr i n)))
  | .inl (.own k (false, _)) => .inl (.inl (.nonce k.1 k.2))
  | .inl (.own k (true, _)) => .inr (true, k)
  | .inl (.name k) => .inr (false, k)
  | .inr z => z
def as₁ : (z : WideAt G) → Many.Low Dig (Party G × Source) (fun _ : Rest₁ G => Dig) (Wide G) (place₁ z) → Wide G z
  | .inl (.inl (.base x)) => match x with
    | .nonce .. | .secret .. | .hash _ | .keyed .. | .draw .. | .seeds .. | .streams .. | .bindKey .. | .bindSeed .. | .dither .. | .markHash ..
    | .cover .. | .audit .. => fun y => y
  | .inl (.inl (.echo ..)) | .inl (.inl (.mark ..)) | .inl (.inl (.nonce ..)) | .inl (.inl (.cover ..)) | .inl (.inl (.markHash ..))
  | .inl (.inl (.key ..)) | .inl (.inl (.bindKey ..)) | .inl (.inl (.streams ..)) | .inl (.inl (.seeds ..)) | .inl (.inl (.bindSeed ..))
  | .inl (.inl (.dither ..)) | .inl (.inl (.pad ..)) | .inl (.inl (.lane ..)) | .inl (.inl (.string ..)) | .inl (.inl (.spare ..)) | .inl (.inr _) | .inr (false, _, _) | .inr (true, _, _) => fun y => y
def route₁ : (q : Prim G) → Prog _ (Up Dig (Party G × Source) (fun _ : Rest₁ G => Dig) (Wide G)) q.Ans
  | .ora z | .side z => .ask (.inr (.inl (.inr z))) .ret
  | .ask (.nonce dr i n) => .ask (.inl (.ask dr (false, i, n))) .ret
  | .ask (.secret dr i n) => .ask (.inl (.ask dr (true, i, n))) .ret
  | .ask x => .ask (.inr (.inl (.inl (.base x)))) .ret
  | .eval u => .ask (.inr (.inl (.inl (cellOf u)))) fun y => .ret (cellAs u y)
  | .nonce i s => .ask (.inl (.eval (i, s) (false, i, s.1 % 2 ^ 64))) .ret
  | .seeds i s th => .ask (.inl (.eval (i, s) (true, i, s.1 % 2 ^ 64))) fun sv => .ask (.inr (.inl (.inl (.base (.seeds sv th i))))) .ret

/-! ## Secrets -/
def place₂ : WideAt G → Hop.Keyed.Cell Dig (Party G × Source) (Dig × Party G) ⊕ WideAt G
  | .inl (.inl (.base (.seeds sv th i))) => .inl (.base sv (th, i))
  | .inl (.inl (.seeds i s th)) => .inl (.own (i, s) (th, i))
  | .inr (true, i, s) => .inl (.name (i, s))
  | z => .inr z
def back₂ : Hop.Keyed.Cell Dig (Party G × Source) (Dig × Party G) ⊕ WideAt G → WideAt G
  | .inl (.base sv x) => .inl (.inl (.base (.seeds sv x.1 x.2)))
  | .inl (.own k x) => .inl (.inl (.seeds k.1 k.2 x.1))
  | .inl (.name k) => .inr (true, k)
  | .inr z => z
def as₂ : (z : WideAt G) → Many.Low Dig (Party G × Source) (fun _ : Dig × Party G => Fin 64 → Dig) (Wide G) (place₂ z) → Wide G z
  | .inl (.inl (.base x)) => match x with
    | .nonce .. | .secret .. | .hash _ | .keyed .. | .draw .. | .seeds .. | .streams .. | .bindKey .. | .bindSeed .. | .dither .. | .markHash ..
    | .cover .. | .audit .. => fun y => y
  | .inl (.inl (.echo ..)) | .inl (.inl (.mark ..)) | .inl (.inl (.nonce ..)) | .inl (.inl (.cover ..)) | .inl (.inl (.markHash ..))
  | .inl (.inl (.key ..)) | .inl (.inl (.bindKey ..)) | .inl (.inl (.streams ..)) | .inl (.inl (.seeds ..)) | .inl (.inl (.bindSeed ..))
  | .inl (.inl (.dither ..)) | .inl (.inl (.pad ..)) | .inl (.inl (.lane ..)) | .inl (.inl (.string ..)) | .inl (.inl (.spare ..)) | .inl (.inr _) | .inr (false, _, _) | .inr (true, _, _) => fun y => y
def route₂ : (q : Prim G) → Prog _ (Up Dig (Party G × Source) (fun _ : Dig × Party G => Fin 64 → Dig) (Wide G)) q.Ans
  | .ora z | .side z => .ask (.inr (.inl (.inr z))) .ret
  | .ask (.seeds sv th i) => .ask (.inl (.ask sv (th, i))) .ret
  | .ask x => .ask (.inr (.inl (.inl (.base x)))) .ret
  | .eval u => .ask (.inr (.inl (.inl (cellOf u)))) fun y => .ret (cellAs u y)
  | .nonce i s => .ask (.inr (.inl (.inl (.nonce i s)))) .ret
  | .seeds i s th => .ask (.inl (.eval (i, s) (th, i))) .ret

theorem drawsHidden : DrawsHidden := fun G B v m hv h k hk => by
  rcases hk with rfl | rfl
  · refine level (fun _ => unif Dig) 1 place₁ as₁ (LeftInverse.injective (g := back₁) fun z => ?_) (fun z => ?_) route₁ (fun q => ?_) (fun q => ?_)
      (fun q u => ?_) (fun q u => ?_) (fun q => ?_) B v m hv h
    · rcases z with ((x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | z) | ⟨_ | _, i, s⟩ <;> first | rfl | (cases x <;> rfl)
    · rcases z with ((x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | z) | ⟨_ | _, i, s⟩ <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _)
    · rcases q with z | z | x | u | _ | _ <;> first | rfl | (cases x <;> rfl) | (cases u <;> rfl)
    · rcases q with z | z | x | u | _ | _ <;> first | rfl | (cases x <;> rfl) | (cases u <;> rfl)
    · cases q with
      | ora z => exact ⟨.inr (.inl (.inr z)), fun y => y, rfl, Bool.false_ne_true⟩
      | ask x =>
        have other (e : route₁ (.ask x) = .ask (.inr (.inl (.inl (.base x)))) .ret) : ∃ a, ∃ f : Up Dig (Party G × Source) _ (Wide G) a → x.Ans,
            route₁ (.ask x) = .ask a (fun y => .ret (f y)) ∧ ¬ isEval a := ⟨.inr (.inl (.inl (.base x))), fun y => y, e, Bool.false_ne_true⟩
        cases x with
        | nonce dr i n => exact ⟨.inl (.ask dr (false, i, n)), fun y => y, rfl, Bool.false_ne_true⟩
        | secret dr i n => exact ⟨.inl (.ask dr (true, i, n)), fun y => y, rfl, Bool.false_ne_true⟩
        | _ => exact other rfl
      | _ => exact absurd u Bool.false_ne_true
    · rcases q with z | z | x | _ | _ | _ <;> first | exact absurd rfl u | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · rcases q with z | z | x | _ | _ | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ |
        (cases x <;> exact ⟨le_rfl, fun _ => trivial⟩)
  · refine level (fun _ => unif (Fin 64 → Dig)) 2 place₂ as₂ (LeftInverse.injective (g := back₂) fun z => ?_) (fun z => ?_) route₂ (fun q => ?_) (fun q => ?_)
      (fun q u => ?_) (fun q u => ?_) (fun q => ?_) B v m hv h
    · rcases z with ((x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | z) | ⟨_ | _, i, s⟩ <;> first | rfl | (cases x <;> rfl)
    · rcases z with ((x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | z) | ⟨_ | _, i, s⟩ <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _)
    · rcases q with z | z | x | u | _ | _ <;> first | rfl | (cases x <;> rfl) | (cases u <;> rfl)
    · rcases q with z | z | x | u | _ | _ <;> first | rfl | (cases x <;> rfl) | (cases u <;> rfl)
    · cases q with
      | ora z => exact ⟨.inr (.inl (.inr z)), fun y => y, rfl, Bool.false_ne_true⟩
      | ask x =>
        have other (e : route₂ (.ask x) = .ask (.inr (.inl (.inl (.base x)))) .ret) : ∃ a, ∃ f : Up Dig (Party G × Source) _ (Wide G) a → x.Ans,
            route₂ (.ask x) = .ask a (fun y => .ret (f y)) ∧ ¬ isEval a := ⟨.inr (.inl (.inl (.base x))), fun y => y, e, Bool.false_ne_true⟩
        cases x with
        | seeds sv th i => exact ⟨.inl (.ask sv (th, i)), fun y => y, rfl, Bool.false_ne_true⟩
        | _ => exact other rfl
      | _ => exact absurd u Bool.false_ne_true
    · rcases q with z | z | x | _ | _ | _ <;> first | exact absurd rfl u | exact ⟨le_rfl, fun _ => trivial⟩
    · rcases q with z | z | x | _ | _ | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨Nat.zero_le _, fun _ => trivial⟩ |
        (cases x <;> exact ⟨le_rfl, fun _ => trivial⟩)
end MoulinHelped.Sealed.OnBytes
