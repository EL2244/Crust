import Fips204.Proof.Fixed.Sources
import Fips204.Proof.Derived.Respond
import Fips204.Proof.Claims
/-! # The game on the standard's own secrets is the standard's game -/
noncomputable section
namespace Fips204.Fixed
open Common Common.Prog Fips204.Derived Common.Threshold.Witness
set_option maxRecDepth 10000
variable {X : Xof} {b : Bound} {strong full : Bool} {Q α β : Type} {V : Q → Type} {B : Forger}

/-- The distribution of a program with no calls. -/
abbrev val (p : Closed α) : PMF α := fixed (fun _ => ()) p
theorem pr_val (p : Closed Prop) : Env.closed.Pr p = (val p True).toReal := Threshold.Witness.Env.Pr_fixed _ p
theorem val_sample (l : PMF α) (f : α → Closed β) : val (sample l >>= f) = l.bind fun a => val (f a) := rfl

def enc (v : Bytes × Vector Rq 5 × Vector R2 6) : Bytes := sigEncode ml65 v.1 (centre v.2.1) v.2.2
section
variable {A : Vector (Vector Rq 5) 6} {s1 : Vector R 5} {s2 t0 : Vector R 6} {mu : Bytes}
theorem pass_eq (y : Vector R 5) : pass X b A s1 s2 t0 mu y = (sampleInBall ml65 X b (commitment X A mu y)).bind fun c =>
    (respond ml65 A ((modq s1).map ntt) ((modq s2).map ntt) ((modq t0).map ntt) y (commitment X A mu y) c).map (·.map enc) := by
  unfold pass respond
  refine congrArg (Option.bind (sampleInBall ml65 X b (commitment X A mu y))) (funext fun c => ?_)
  dsimp only
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · exact absurd h2 h3
  · exact absurd ‹_› h2
  · rfl
theorem map_pass {α β γ : Type} (o : Option α) (f : α → Option (Option β)) (e : β → γ) (k : Option β) (g : Option β → Option β)
    (h : g none = k ∧ ∀ a, g (some a) = some a) :
    ((o.bind f).bind g).map e = (o.bind fun c => (f c).map (·.map e)).bind fun r => r.elim (k.map e) some := by
  rcases o with _ | c
  · rfl
  · rcases e : f c with _ | _ | v <;> simp [e, h]
theorem attempts_eq (rho : Bytes) (n i : ℕ) :
    (attempts ml65 (attempt ml65 X b A ((modq s1).map ntt) ((modq s2).map ntt) ((modq t0).map ntt) mu rho) n (5 * i)).map enc =
      passes X b A s1 s2 t0 mu ((List.range' i n).map fun i => expandMask ml65 X rho (5 * i)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, passes, pass_eq, ← ih, attempts, attempt_split]
    exact map_pass _ _ _ _ _ ⟨rfl, fun _ => rfl⟩
end

/-- The verdict and the inputs of SampleInBall at the end of the game. -/
def verdict (X : Xof) (b : Bound) (strong : Bool) (pk : Bytes) (r : (Bytes × Bytes) × State) : Prop × List Bytes :=
  (verifyInternal ml65 X b pk r.1.1 r.1.2 = some true ∧
    if strong then (r.1.1, some r.1.2) ∉ r.2.1 else r.1.1 ∉ r.2.1.map Prod.fst, (sigDecode ml65 r.1.2).1 :: r.2.2)
theorem play_key (k : Key) (h : expandA ml65 X b (List.ofFn k.rho) = some k.A) (src : Source V) :
    play X b strong full B src (List.ofFn k.rho) (some (k.s1, k.s2)) = verdict X b strong k.pk <$>
      (B (k.shownKey full)).serve (signer X b src k.A k.s1 k.s2 k.t0 (X.h k.pk 64)) ([], []) := by
  unfold play; rw [h]; rfl
theorem play_none {rho s} (h : expandA ml65 X b rho = none ∨ s = none) (src : Source V) :
    play X b strong full B src rho s = pure (False, []) := by
  unfold play
  split
  · simp_all
  · rfl

theorem sign_eq (k : Key) (h : k.Fits X.G b) {K tr : Bytes} (hK : K.length = 32) (ht : tr.length = 64) (M rnd : Bytes) :
    signInternal ml65 X b (skEncode ml65 (k.secret K tr)) M rnd =
      passes X b k.A k.s1 k.s2 k.t0 (X.h (tr ++ M) 64) (masks X b (X.h (K ++ (rnd ++ X.h (tr ++ M) 64)) 64)) := by
  rw [signInternal, signMu, k.decode_secret h hK ht, masks, List.range_eq_range', ← attempts_eq, ← List.append_assoc, expand_G]
  dsimp only [Key.secret]
  rw [h.1]
  change Option.bind (attempts ml65 (attempt ml65 X b k.A _ _ _ _ _) b.tries 0) _ = Option.map enc (attempts ml65 _ b.tries 0)
  generalize attempts ml65 _ b.tries 0 = r
  cases r <;> rfl

theorem exists_ofFn {n : ℕ} {l : Bytes} (h : l.length = n) : ∃ v : Fin n → Fin 256, l = List.ofFn v := by
  subst h; exact ⟨l.get, (List.ofFn_get l).symm⟩

/-- The standard's game after the draw of its seed. -/
def realAt (X : Xof) (b : Bound) (strong full : Bool) (B : Forger) (k : Bytes × Bytes) : Closed Prop :=
  (B (k.1, if full then (skDecode ml65 k.2).t0 else Vector.replicate 6 (Vector.replicate 256 0))).serve
    ((standardAt X b full).oracle k.2) [] >>= fun r => pure (verifyInternal ml65 X b k.1 r.1.1 r.1.2 = some true ∧
      if strong then (r.1.1, some r.1.2) ∉ r.2 else r.1.1 ∉ r.2.map Prod.fst)
theorem realAt_empty : val (realAt X b strong full B ([], [])) = .pure False := by
  rw [realAt, val, fixed_bind]
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (PMF.bind_const _ _)
  refine congrArg PMF.pure (eq_false fun w => ?_)
  have w := w.1
  rw [verifyInternal, verifyMu_eq, if_pos (.inl (by decide))] at w
  cases w
theorem realAt_seed (xi : Fin 32 → Fin 256) :
    val (realAt X b strong full B ((keyGenInternal ml65 X b (List.ofFn xi)).getD ([], []))) =
      val (seedD X b strong full B fun i => X.H (List.ofFn xi ++ [6, 5]) i) := by
  have e : List.ofFn xi ++ integerToBytes ml65.k 1 ++ integerToBytes ml65.l 1 = List.ofFn xi ++ [6, 5] := by
    rw [List.append_assoc]; congr 1
  rw [keyGenInternal_eq, keyPart, e, seedD]
  change _ = val (Prod.fst <$> play X b strong full B (derived X b (part (X.h (List.ofFn xi ++ [6, 5]) 128) 96 32))
    (part (X.h (List.ofFn xi ++ [6, 5]) 128) 0 32) (expandS ml65 X b (part (X.h (List.ofFn xi ++ [6, 5]) 128) 32 64)))
  have hK : (part (X.h (List.ofFn xi ++ [6, 5]) 128) 96 32).length = 32 := part_h _ le_rfl
  obtain ⟨rho, hr⟩ := exists_ofFn (part_h (X := X) (List.ofFn xi ++ [6, 5]) (i := 0) (m := 32) (k := 128) (by omega))
  dsimp only
  generalize part (X.h (List.ofFn xi ++ [6, 5]) 128) 96 32 = K at hK ⊢
  rw [hr]
  cases hA : expandA ml65 X b (List.ofFn rho) with
  | none => rw [play_none (.inl hA)]; exact realAt_empty
  | some A =>
    cases hs : expandS ml65 X b (part (X.h (List.ofFn xi ++ [6, 5]) 128) 32 64) with
    | none => rw [play_none (.inr rfl)]; exact realAt_empty
    | some s =>
      let k : Key := ⟨rho, A, s.1, s.2⟩
      have fit : k.Fits X.G b := ⟨by rw [← expand_G]; exact hA, (ranges ml65 stock65 X b _).2.1 s hs⟩
      rw [play_key k hA]
      change val (realAt X b strong full B (k.pk, skEncode ml65 (k.secret K (X.h k.pk 64)))) = _
      rw [realAt, k.decode_secret fit hK (h_length _ _)]
      refine congrArg val ?_
      refine (congrArg (· >>= _) (serve_abs (h := signer X b (derived X b K) k.A k.s1 k.s2 k.t0 (X.h k.pk 64)) Prod.fst
        (fun x st => ?_) (B (k.shownKey full)) ([], [])).symm).trans ?_
      swap
      · exact (Law.map_bind _ _ _).trans (Law.map_bind (verdict X b strong k.pk) _ fun v => .ret v.1).symm
      obtain x | M := x
      · exact x.elim
      refine congrArg (Prog.draw _) (funext fun rnd => congrArg Prog.ret ?_)
      dsimp only
      rw [sign_eq k fit hK (h_length _ _)]; rfl

theorem chance_eq : chance X b strong full B = Env.closed.Pr ((sample (unif (Fin 32 → Fin 256)) >>= fun xi =>
    pure fun i : Fin 128 => X.H (List.ofFn xi ++ [6, 5]) i) >>= seedD X b strong full B) := by
  have : chance X b strong full B = Env.closed.Pr (sample (unif (Fin 32 → Fin 256)) >>= fun xi =>
      realAt X b strong full B ((keyGenInternal ml65 X b (List.ofFn xi)).getD ([], []))) := by cases strong <;> rfl
  rw [this, pr_val, pr_val, val_sample, funext realAt_seed]; rfl
end Fips204.Fixed
