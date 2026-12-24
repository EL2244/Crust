import Quantum.Borrow.Proof.Core
import Common.Hops.Proof.Basic
import Common.Ladder.Proof.Ring
/-! # Borrowed oracles: the problems under ML-DSA-65 -/
noncomputable section
namespace Quantum.Borrow
open Classical Common Common.Ladder Function Lifting
variable {Z α β : Type} {V : Z → Type}

theorem seq_congr {p : P α} {f g : α → P β} (e : ∀ a, f a = g a) : (p >>= f) = p >>= g := congrArg _ (funext e)

theorem longer_short {n : ℕ} {x : Bytes} (h : x.length < n) : longer n x = x := if_neg (by omega)
theorem longer_inj (n : ℕ) : Injective (longer n) := fun x y e => by
  unfold longer at e
  split_ifs at e with a b b
  · exact List.append_cancel_right e
  · have := congrArg List.length e; simp at this; omega
  · have := congrArg List.length e; simp at this; omega
  · exact e
theorem spacious : Spacious := by
  have off (x y : Bytes) : longer 2000 x ≠ y ++ List.replicate 2000 0 ++ [1] := fun e => by
    unfold longer at e
    split_ifs at e with a
    · cases (List.append_inj' e rfl).2
    · have := congrArg List.length e
      simp only [List.length_append, List.length_replicate, List.length_singleton] at this; omega
  rintro C name (x | c) (y | c') e
  · exact congrArg _ (longer_inj _ e)
  · exact (off _ _ e).elim
  · exact (off _ _ e.symm).elim
  · exact congrArg _ (name.injective (List.append_cancel_right (List.append_cancel_right e)))
theorem longer_tr (o : Out) (m : Bytes) : longer 2000 (take 64 o ++ m) = take 64 o ++ longer 1936 m := by
  have := take_length (m := 64) o (by omega)
  unfold longer
  rw [List.length_append, this]
  split_ifs <;> first | omega | rfl | exact List.append_assoc ..
theorem longer_seed (x : Bytes) (o : Out) : longer 2000 x = take 48 o ↔ x = take 48 o := by
  have := take_length (m := 48) o (by omega)
  rw [← (longer_inj 2000).eq_iff (a := x), longer_short (x := take 48 o) (by omega)]
/-- The hash as the moved program reads it. -/
def far (x : Bytes) : P Out := call (longer 2000 x)
theorem far_short {x : Bytes} (h : x.length < 2000) : far x = call x := by rw [far, longer_short h]
theorem far_point (o : Out) (w) : far (take 64 o ++ w1Encode w) = call (take 64 o ++ w1Encode w) :=
  far_short (by rw [List.length_append, take_length _ (by omega), w1Encode_length]; omega)
theorem far_seed (o : Out) : far (take 48 o) = call (take 48 o) := far_short (by rw [take_length _ (by omega)]; omega)
theorem far_key (k : PK) : far k.encode = call k.encode := far_short (by rw [encode_length]; omega)
theorem far_tr (o : Out) (m : Bytes) : far (take 64 o ++ m) = call (take 64 o ++ longer 1936 m) := by rw [far, longer_tr]
theorem longer_w1 (w : Vec 6 (ZMod 16)) : longer 1936 (w1Encode w) = w1Encode w := longer_short (by rw [w1Encode_length]; omega)
theorem mem_fst {B : Type} (m : Bytes) (l : List (Bytes × B)) :
    m ∈ l.map Prod.fst ↔ longer 1936 m ∈ (l.map fun e => (longer 1936 e.1, e.2)).map Prod.fst := by
  simp only [List.map_map, List.mem_map, comp, (longer_inj 1936).eq_iff]
theorem mem_pair {B : Type} (m : Bytes) (b : B) (l : List (Bytes × B)) :
    (m, b) ∈ l ↔ (longer 1936 m, b) ∈ l.map fun e => (longer 1936 e.1, e.2) :=
  (List.mem_map_of_injective (f := fun e : Bytes × B => (longer 1936 e.1, e.2)) (a := (m, b)) fun _ _ e =>
    Prod.ext (longer_inj _ (congrArg Prod.fst e)) (congrArg (·.2) e)).symm
theorem moved_short {m : Bytes} {s : Sig} (h : s.ct.length = 48) : (moved (m, s)).2 = s := by
  rw [moved, longer_short (x := s.ct) (by omega)]
theorem verify_far (ω : ℕ) (k : PK) (m : Bytes) (s : Sig) (φ : Prop → Prop) (φ' : Prop → Prop)
    (e : ∀ p : Prop, (p → s.ct.length = 48) → (φ p ↔ φ' p)) :
    (φ <$> accepts far ω k m s : P Prop) = φ' <$> accepts call ω k (moved (m, s)).1 (moved (m, s)).2 := by
  have ct : far s.ct = call (longer 2000 s.ct) := rfl
  have last (o : Out) (a b : Prop) : φ ((a ∧ s.ct = take 48 o) ∧ b) = φ' ((a ∧ s.ct = take 48 o) ∧ b) :=
    propext (e _ fun h => by rw [h.1.2, take_length _ (by omega)])
  simp only [accepts, verify, recompute, digest, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure, moved, far_key,
    far_tr, longer_w1, ct, longer_seed, last]
theorem sign_far (ω L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) :
    (Stock.sign far ω L a s m : P _) = Stock.sign call ω L a s (longer 1936 m) := by
  have one (o : Out) : (Stock.attempt far ω a.2 s (take 64 o) : P _) = Stock.attempt call ω a.2 s (take 64 o) := by
    simp only [Stock.attempt, challengeOf, far_point, far_seed]
  simp only [Stock.sign, digest, LawfulMonad.bind_assoc, pure_bind, far_key, far_tr, one]
theorem lazy_false {p : P Prop} (h : Leaves (¬ ·) p) (T) : lazy (V := fun _ => Out) (fun _ => unif Out) p T = .pure False := by
  induction p generalizing T with
  | ret a => exact congrArg PMF.pure (eq_false h)
  | draw q k ih => simp only [lazy, ih _ (h _), PMF.bind_const]
  | ask x k ih => rw [lazy]; split <;> simp only [ih _ (h _), PMF.bind_const]
theorem pr_seq (p : P α) {f g : α → P Prop} (e : ∀ a, f a = g a ∨ Leaves (¬ ·) (f a) ∧ Leaves (¬ ·) (g a)) :
    World.rom.Pr (p >>= f) = World.rom.Pr (p >>= g) := by
  refine congrArg (fun x : PMF Prop => (x True).toReal) (((Ladder.law_random _ _).trans ?_).trans (Ladder.law_random _ _).symm)
  refine (Common.lazy_bind ..).trans (.trans (congrArg _ (funext fun r => ?_)) (Common.lazy_bind ..).symm)
  rcases e r.1 with e | ⟨a, b⟩
  · exact congrArg (lazy _ · r.2) e
  · exact (lazy_false a _).trans (lazy_false b _).symm
theorem pr_lend (ρ : Room Bytes Out Z V) (p : (World.romWith (ρ.cell (unif Out))).Prog Prop) :
    (World.romWith (ρ.cell (unif Out))).Pr p = World.rom.Pr (p.via ρ.lend) :=
  (pr_aside _ p).trans (congrArg (fun x : PMF Prop => (x True).toReal) (lends _ _ _ _ _ ρ _ p).symm)

theorem problems : Problems := by
  intro Z V k name read apart ρ W
  have acc (ω pk m s) : (accepts W.hash ω pk m s).via ρ.lend = accepts far ω pk m s := via_accepts' ρ.lend W.hash ..
  refine ⟨fun χ D => congrArg₂ (· - ·) (pr_lend ρ _) (pr_lend ρ _), fun b₁ b₂ B => ?_, fun b₁ b₂ B => ?_,
    fun full χ ω B => ?_, fun full χ L ω B => ?_⟩
  · refine (pr_lend ρ _).trans (congrArg World.rom.Pr ?_)
    exact congrArg (sample _ >>= ·) (funext fun a => via_bind ρ.lend (B a) _)
  · refine (pr_lend ρ _).trans ?_
    let pre : P _ := do let a ← sample (unif (Rho × Mat)); let t ← sample (unif (Vec 6 Fq)); (·, a, t) <$> (B a t).via ρ.lend
    let post (H : Bytes → P Out) (r : World.Target × (Rho × Mat) × Vec 6 Fq) : P Prop := do
      let y ← challengeOf H r.1.1 r.1.2.1
      pure (r.1.1.length = 64 ∧ size (centred r.1.2.2) ≤ b₁ ∧
        size (centred ((fun k => (523776 * (r.1.2.1 k).val : Fq)) - (r.2.1.2.app r.1.2.2 - scale y.2 r.2.2))) ≤ b₂)
    refine .trans (congrArg World.rom.Pr ?_) ((pr_seq pre (f := post far) (g := post call) fun r => ?_).trans (congrArg World.rom.Pr ?_))
    · refine congrArg (sample _ >>= ·) (funext fun a => congrArg (sample _ >>= ·) (funext fun t => ?_))
      refine (via_bind ρ.lend (B a t) _).trans (.trans (seq_congr fun r => ?_) (bind_map_left ..).symm)
      exact (via_bind ρ.lend _ _).trans (congrArg (· >>= _) (via_challengeOf' ρ.lend W.hash ..))
    · by_cases l : r.1.1.length = 64
      · refine .inl ?_
        simp only [post, challengeOf, far_seed]
        rw [far_short (by rw [List.length_append, l, w1Encode_length]; omega)]
      · exact .inr ⟨fun _ _ h => l h.1, fun _ _ h => l h.1⟩
    · exact congrArg (sample _ >>= ·) (funext fun a => congrArg (sample _ >>= ·) (funext fun t =>
        bind_map_left (·, a, t) ((B a t).via ρ.lend) (post call)))
  · refine (pr_lend ρ _).trans (congrArg World.rom.Pr ?_)
    refine congrArg (sample _ >>= ·) (funext fun a => congrArg (sample _ >>= ·) (funext fun s => ?_))
    refine (via_bind ρ.lend (B _) _).trans (.trans (seq_congr fun r => ?_) (bind_map_left ..).symm)
    exact (acc ..).trans ((id_map _).symm.trans ((verify_far _ _ _ _ id id fun _ _ => Iff.rfl).trans (id_map _)))
  · intro B'
    let ab (l : List (Bytes × Option Sig)) := l.map fun e => (longer 1936 e.1, e.2)
    have run (pk sk) : (B' pk).serve ((World.rom.mldsa full χ L ω).oracle sk) [] = (fun r => (moved r.1, ab r.2)) <$>
        ((B pk).serve ((W.mldsa full χ L ω).oracle sk) []).via ρ.lend := by
      refine .trans ?_ (congrArg _ (via_serve ((W.mldsa full χ L ω).oracle sk) ρ.lend (B pk) []).symm)
      refine (serve_map ..).trans ((congrArg _ ((Common.serve_via ..).trans (serve_abs
        (h := fun x s => ((W.mldsa full χ L ω).oracle sk x s).via ρ.lend) ab ?_ (B pk) []).symm)).trans (Functor.map_map ..))
      rintro (c | m) l
      · refine .trans ?_ (Common.serve_via ..).symm
        refine .trans ?_ (congrArg (fun h => (ρ.lend c).serve h (ab l))
          (funext fun x => funext fun s => (serve_call ((World.rom.mldsa full χ L ω).oracle sk) (.inl x) s).symm) : (ρ.lend c).serve (fun x s => (·, s) <$> call x) (ab l) = _)
        rw [serve_still, via_self]
        refine (congrArg _ ((via_map ..).trans (congrArg _ (via_call ..)))).trans (Functor.map_map ..)
      · refine .trans ?_ (serve_call ((World.rom.mldsa full χ L ω).oracle sk) (.inr (longer 1936 m)) (ab l)).symm
        refine (congrArg _ ((via_map ..).trans (congrArg _ ((via_sign' ρ.lend W.hash ..).trans (sign_far ..))))).trans (Functor.map_map ..)
    constructor <;> refine (pr_lend ρ _).trans (congrArg World.rom.Pr ?_) <;>
      refine (via_bind ρ.lend (W.mldsa full χ L ω).keygen _).trans (seq_congr (p := (World.rom.mldsa full χ L ω).keygen) fun k => ?_) <;>
      refine (via_bind ρ.lend _ _).trans (.trans (seq_congr fun r => ?_) ((bind_map_left ..).symm.trans
        (congrArg (· >>= _) (run k.1 k.2).symm))) <;>
      refine (via_map ρ.lend _ _).trans ((congrArg _ (acc ..)).trans (verify_far _ _ _ _ _ _ fun p hp => and_congr_right fun h => ?_))
    · exact not_congr (mem_fst r.1.1 r.2)
    · exact not_congr ((mem_pair r.1.1 (some r.1.2) r.2).trans (iff_of_eq (congrArg (fun s => (longer 1936 r.1.1, some s) ∈ ab r.2)
        (moved_short (m := r.1.1) (hp h)).symm)))
theorem signing : Signing := by
  intro Z V ρ A j q d h N m B u
  have pl (c) : Law.Plain Sum.isLeft (lendSigning ρ (.inl c)) m := by
    have all {n} {p : P _} (v : Law.Plain (fun _ => true) p n) : Law.Plain Sum.isLeft (p.via fun x =>
        (call (Sum.inl x) : Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option Sig) Out) : Prog _ _ (Two (fun _ => Out) V c)) n := by
      induction p generalizing n with
      | ret a => trivial
      | draw => exact v.elim
      | ask x k ih => exact ⟨rfl, v.2.1, fun r => ih r (v.2.2 r)⟩
    exact all (plain_lend ρ c fun _ _ => rfl)
  have off {β} {n} {p : Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option Sig) β} (v : Law.Plain Sum.isLeft p n) :
      Law.Calls (!Sum.isLeft ·) p 0 := by
    induction p generalizing n with
    | ret a => trivial
    | draw => exact v.elim
    | ask x k ih => exact ⟨by simp [v.1], fun r => by simpa [v.1] using ih r (v.2.2 r)⟩
  refine ⟨⟨u.1, fun i => caps_via (lendSigning ρ) moved (fun c => ?_) (u.2 i) fun f v => plain_served (fun c s hc => ?_) v ()⟩,
    same_via _ moved A, fun hN i => ?_⟩
  · rcases c with c | x
    · simpa using (pl c).calls
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · rcases c with c | x
    · exact ⟨_, pl c, rfl⟩
    · cases hc
  · refine (shadow_via (lendSigning ρ) moved A i) ▸ Law.calls_map.2 (one_mul N ▸ Hop.calls_via (hN i) fun c => ?_)
    rcases c with c | x
    · exact off (pl c)
    · exact ⟨le_rfl, fun _ => trivial⟩
end Quantum.Borrow
