import Nilas.Proof.SharedPlan
import Nilas.Proof.Calls
import Nilas.Proof.SplitTools
import Common.Hops.Main
/-! # The counts of the reduction from the common game -/
noncomputable section
namespace Nilas.Shared
open Common ShortLived Classical Function Nilas.Plan
variable {P : Params} {I : SigScheme Bytes fun _ => Out} [Inhabited I.PK] {n : ℕ}

/-! ## One step -/
omit [Inhabited I.PK] in
theorem open_two (S ds salt sum τ) (r : Run I.PK P.b) : («open» P S ds salt sum τ r).Calls (fun _ => true) (P.T + 2) := by
  unfold «open»
  split_ifs
  any_goals trivial
  exact Prog.Calls.bind_le (Prog.Calls.call_one _) (fun _ => Prog.Calls.bind (b := 0) (Prog.Calls.call_one _) fun _ => trivial)
    (by omega)
omit [Inhabited I.PK] in
theorem finish_many (a ops) (r : Run I.PK P.b) : (finish P a ops r).Calls (fun _ => true) (P.T + 2) := by
  unfold finish
  split
  · split_ifs with h
    · trivial
    · refine Prog.Calls.bind_le (b := 0) (calls_mapM (c := 1) fun _ _ => Prog.Calls.call_one _)
        (fun _ => Prog.Calls.ite trivial trivial) ?_
      have := zip_le (by assumption : Opened).S h 1
      omega
  · trivial
/-- A mark that weighs a call of an oracle at most `c`, an Offer at most `u` and any other move at most `d`. -/
structure Weighs (o : Move P I → Bool) (c u d : ℕ) : Prop where
  point : ∀ x, (o (.point x)).toNat ≤ c
  offer : ∀ p L i, (o (.offer p L i)).toNat ≤ u
  other : ∀ x, x.isOracle = false → x.isOffer = false → (o x).toNat ≤ d
variable {o : Move P I → Bool} {c u d : ℕ}
omit [Inhabited I.PK] in
theorem calls_move {x : Move P I} {k : ℕ} (h : (o x).toNat ≤ k) : (move x).Calls o k := (Prog.Calls.call x).mono h
theorem calls_follow (m : Weighs o c u d) {α : Type} (s : Relay P I n) (ℓ : ℕ)
    {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)} {k : ℕ} (hf : ∀ r, (f r).Calls (fun _ => true) k) :
    (s.follow ℓ f).Calls o (c * k) := by
  unfold Relay.follow
  split
  · exact Prog.Calls.map (Prog.Calls.via (fun x => calls_move (by simpa using m.point x)) (hf _))
  · trivial
/-- A step makes one move at most, an Offer only on a command to generate a key, and at most `T + 2` calls of oracles. -/
theorem calls_pass (m : Weighs o c u d) (i : Fin n) (run : ℕ) (x) (s : Relay P I n) :
    (pass i run x s).Calls o (c * (P.T + 2) + if isKeygen (.step i run x) then u else d) := by
  have one {y : Move P I} (h : y.isOracle = false) (h' : y.isOffer = false) : (move y).Calls o (c * (P.T + 2) + d) :=
    calls_move ((m.other y h h').trans (Nat.le_add_left _ _))
  have two {α β : Type} {y : Move P I} (h : y.isOracle = false) (h' : y.isOffer = false) (ℓ : ℕ)
      {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)} (hf : ∀ r, (f r).Calls (fun _ => true) (P.T + 2))
      (F : y.Reply → Relay P I n → β) : (move y >>= fun z => F z <$> s.follow ℓ f).Calls o (c * (P.T + 2) + d) :=
    Prog.Calls.bind_le (calls_move (m.other y h h')) (fun _ => (calls_follow m s ℓ hf).map) (by omega)
  rcases x with (⟨k, a⟩ | _ | _ | _ | a) | x
  · cases a with
    | place j =>
      have e : isKeygen (P := P) (.step i run (.inl (.keygen k (.place j)))) = true := rfl
      rw [e, if_pos rfl]
      unfold pass
      dsimp only
      refine Prog.Calls.ite (Prog.Calls.bind_le (b := c) (calls_move (m.offer ..)) (fun y => ?_) ?_) trivial
      · cases y with
        | ok y => exact Prog.Calls.bind_le (b := 0) (calls_move (m.point _)) (fun _ => trivial) le_rfl
        | error e => trivial
      · simp only [Nat.mul_add]; omega
    | _ => trivial
  · trivial
  · trivial
  · trivial
  · cases a with
    | text ctx M => exact (one rfl rfl).map
    | _ => trivial
  · have e : isKeygen (.step i run (.inr x)) = false := rfl
    rw [e, if_neg Bool.false_ne_true]
    cases x with
    | «open» k S ds salt sum τ =>
      unfold pass; dsimp only; split
      · exact two rfl rfl _ (open_two _ _ _ _ _) _
      · trivial
    | commit k =>
      unfold pass; dsimp only; split
      · exact (one rfl rfl).map
      · trivial
    | finish k ops =>
      unfold pass; dsimp only; split
      · exact two rfl rfl _ (finish_many _ _) _
      · trivial
    | reveal k nonce salt ds sum =>
      unfold pass; dsimp only; split
      · exact Prog.Calls.ite (one rfl rfl).map trivial
      · trivial
    | answer ops =>
      unfold pass; dsimp only; split
      · split
        · exact (one rfl rfl).map
        · trivial
      · trivial
    | result x => trivial
theorem calls_relay (m : Weighs o c u d) (M : Threshold.Model (scheme P I n)) (x) (s : Relay P I n) :
    (relay M x s).Calls o (if x.isOracle then c else c * (P.T + 2) + if isKeygen x then u else d) := by
  cases x with
  | oracle x => exact (calls_move (m.point x)).map
  | step i run x => exact Prog.Calls.ite (calls_pass m i run x s).map trivial
  | corrupt i => exact Prog.Calls.ite (calls_move ((m.other _ rfl rfl).trans (Nat.le_add_left _ _))).map trivial
  | ideal _ x => exact x.elim
omit [Inhabited I.PK] in
theorem weighs_oracle : Weighs (P := P) (I := I) Move.isOracle 1 0 0 :=
  ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, fun x h _ => by rw [h]; exact le_rfl⟩
omit [Inhabited I.PK] in
theorem weighs_moves : Weighs (P := P) (I := I) (fun x => !x.isOracle) 0 1 1 :=
  ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => Bool.toNat_le _⟩
omit [Inhabited I.PK] in
theorem weighs_offers : Weighs (P := P) (I := I) Move.isOffer 0 1 0 :=
  ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, fun x _ h => by rw [h]; exact le_rfl⟩
theorem relay_own (M : Threshold.Model (scheme P I n)) {x} (hx : ¬ x.isOracle) (s : Relay P I n) :
    (relay M x s).Calls Move.isOracle (P.T + 2) := by
  simpa [hx] using calls_relay weighs_oracle M x s

/-! ## The whole run -/
theorem leaves_served {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {E : α → Prop} {p : Prog Q R α} (l : Leaves E p)
    (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => E r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b) s
  | ask x k ih => exact Hop.leaves_bind (p := h x s) (Hop.leaves_true _) fun r _ => ih r.1 (l r.1) r.2
variable (M : Threshold.Model (scheme P I n))
/-- The reduction as a layer with no private oracle. -/
def layer : Layer (((Rho × Mat) × List I.PK) × (Fin n → Option (Machine P I n))) (Threshold.Move.Reply (S := scheme P I n))
    (Claim I n) ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) where
  σ := Relay P I n
  Z := Empty
  V := Nothing
  ν e := e.elim
  first pub := pure ((pub, fun _ => none), ⟨⟨pub, []⟩, fun _ => ⟨fun _ => none, fun _ => none⟩, 0, fun _ => none⟩)
  host x s := Split.left (relay M x s)
  last c _ := pure (output c.origin.key c.msg c.vouches c.sigs)
theorem serve_lefts {Q Z Z' α σ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    p.serve (fun x s => (Split.left (h x s) : Prog (Z ⊕ Z') (Two V V') _)) s = Split.left (p.serve h s) :=
  (Hop.via_serve ..).symm
theorem toGame_eq (A : Forger P I n (Claim I n)) : toGame M A = (layer M).run A := by
  funext pub
  unfold toGame Layer.run layer aside
  dsimp only
  rw [LawfulMonad.pure_bind]
  dsimp only
  rw [serve_lefts, serve_seq, Split.serve_left]
  simp only [serve_pure, bind_pure_comp, Functor.map_map]
theorem profile_layer : (layer M).Profile Threshold.Move.isOracle Move.isOracle id := by
  intro x s hx
  cases x with
  | oracle x => exact ⟨call (R := Two Move.Reply Nothing) (.inl (.point x)), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  | _ => cases hx
theorem own_layer {A : Forger P I n (Claim I n)} {qS : ℕ} (h : ∀ i, (A i).Calls (fun x => !x.isOracle) qS) :
    (layer M).Own Threshold.Move.isOracle (onBelow Move.isOracle) A ((P.T + 2) * qS) := fun _ =>
  mine_of (L := layer M) (fun _ => 0) (fun _ => True) (w₀ := P.T + 2) (w₁ := 0) (N := qS)
    (fun x s hx => Hop.spends_of (Prog.Calls.law ((Prog.Calls.via (o' := onBelow Move.isOracle) (k := 1)
          (g := fun z => call (R := Two Move.Reply Nothing) (.inl z)) (fun z => by
            rw [one_mul]; exact Prog.Calls.call _) (relay_own M hx s)).mono (one_mul _).le))
      (leaves_imp (Hop.leaves_true _) fun _ _ => Nat.zero_le _))
    (fun _ _ _ _ => trivial) (Hop.leaves_true _) (h _).law (by simp)
theorem counts : Counts := by
  intro P I _ n qS U w M A hA
  refine ⟨fun i => ⟨Prog.Calls.map ?_, Prog.Calls.map ?_, Hop.leaves_bind (leaves_served (hA _).2.2 _ _) fun _ h => h⟩,
    fun q hq i => Prog.Calls.map ?_, fun v hv => ?_⟩
  · simpa using Prog.Calls.serve (k := 1) (fun x s => (calls_relay weighs_moves M x s).mono (by
      cases x.isOracle <;> simp)) (hA _).1 _
  · simpa using Prog.Calls.serve (k := 1) (fun x s => (calls_relay weighs_offers M x s).mono (by
      cases x.isOracle <;> cases isKeygen x <;> simp)) (hA _).2.1 _
  · simpa using Prog.Calls.serve_two (k := 1) (k' := P.T + 2) (fun x s => (calls_relay weighs_oracle M x s).mono (by
      cases x.isOracle <;> simp)) (hq _) (hA _).1 _
  · rw [toGame_eq]
    exact Hop.rulesPass _ _ _ _ _ _ _ _ (layer M) _ _ _ (profile_layer M)
      ⟨⟨⟨((0, 0), []), []⟩, fun _ => ⟨fun _ => none, fun _ => none⟩, 0, fun _ => none⟩⟩ A v _
      (own_layer M fun i => (hA i).1) hv
end Nilas.Shared
