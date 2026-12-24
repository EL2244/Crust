import Rime.Counted.Proof.Signing.Host
import Rime.Counted.Proof.Signing.Val
open Common Cost Rime.Counted.Steering
noncomputable section
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.Signing
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog PK call sample unif each)
open Cost.Data (code)
open scoped ENNReal
open Common (image digest)
variable {Q α β : Type} {R : Q → Type} {J : Port Q R} {δ : ℝ≥0∞} {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {v w : Val}
  {c c' c'' : Code} {a b k m m' m'' : ℕ}

theorem test {P : Prop} {d : Decidable P} {p q : Prog Q R α} {r} (h : Ev E v P (sized 2) c m) (h' : _root_.Cost.Ex E δ J v p r c' m')
    (h'' : _root_.Cost.Ex E δ J v q r c'' m'') : _root_.Cost.Ex E δ J v (if P then p else q) r (.ite c c' c'') (m + max m' m'' + 1) := Ex.ite
theorem orNot {o : Option β} {p : Prog Q R α} {q : β → Prog Q R α} {r r'} (h : Ev E v o (maybe r) c m) (h' : _root_.Cost.Ex E δ J v p r' c' m')
    (h'' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (q z.a) r' c'' m'') : _root_.Cost.Ex E δ J v (o.elim p q) r' (orElse c c'' c') (m + max m' m'' + 11) :=
  Ex.elim (f := fun _ => r')
theorem leaf {y : α} {r r'} [h : Ev E v y r c m] [_root_.Cost.Sub r r'] : _root_.Cost.Ex E δ J v (pure y) r' c m := Ex.pure (h := h.into)
theorem maybe_sized [Data α] {o : Option α} (h : maybe (sized a) o w) : sized (a + 3) o w := by
  cases o with
  | none => exact ⟨h, h ▸ Nat.le_add_left 1 _⟩
  | some y => cases w with
    | num => exact absurd h.1 (by simp [fst])
    | pair u t => obtain ⟨rfl, rfl, g⟩ : u = num 1 ∧ t = code y ∧ t.size ≤ a := h; exact ⟨rfl, size_tag le_rfl g⟩
abbrev result [Data α] (a b : ℕ) : _root_.Cost.Rep (Option α × Masked.Link x.ρ x.W × List (Note x.G)) :=
  both (maybe (sized a)) (both linked (fine b))
abbrev Base (x : Caps) := Group x.G × Rime.Share x.G × Room × Masked.Link x.ρ x.W
abbrev base : _root_.Cost.Rep (Base x) := both group (both share (both roomAt linked))

theorem offered_made : Made 700 fun c => ∀ (x : Caps) E φ [Lends E x φ] δ (θ : Ghost x) (z : Base x) w, base z w →
    _root_.Cost.Ex E δ (askPort θ φ) w (Masked.step z.1 z.2.1 z.2.2.1 .offer z.2.2.2) (result (α := Dig) 514 5) c (2900 + φ.call + 395 * φ.bit) :=
  ⟨_, fun x E φ _ δ θ z w p => by
    have : Has _ z w := ⟨p⟩
    exact Ex.mono (by rw [Masked.step]; exact test Ev.want (next inferInstance fun _ => leaf) leaf) (fun _ _ => id) (by omega),
    Sized.out.trans (by decide +kernel)⟩

def closed (z : Mat × (Fin x.ρ.K → Option Pair) × Masked.Wraps x.ρ) : Masked.Wraps x.ρ :=
  fun k => (cellOf (Common.image z.1 ((z.2.1 k).getD 0))).wrap + z.2.2 k
theorem closed_made (x : Caps) : Made 24500 fun c => x.ρ ∈ Rime.rows → ∀ E z w, both exact (both (table (maybe (pairs 22))) wraps) z w →
    Ev E w (closed (x := x) z) wraps c (x.ρ.K * 133400000 + 45000) :=
  ⟨_, fun row E z w p => by
    have : Fact (x.ρ ∈ Rime.rows) := ⟨row⟩; have : Has _ z w := ⟨p⟩
    have h1 : Ev E w z.2.2 (table wrapped) _ _ := Ev.on inferInstance ((wrapsIn_made x).spec row E _)
    have h2 : Ev E w z (both exact (both (table (maybe (pairs 22))) (table wrapped))) _ _ :=
      (Ev.want : Ev E w (z.1, z.2.1, z.2.2) _ _ _)
    have h3 := h2.comp (e' := closed z) (r' := table wrapped) fun u t => by
      have : Has _ z u := ⟨t⟩
      exact evTries fun i =>
        have a : Ev E (pair u i.w) ((z.2.1 i.a).getD 0) (pairs (max 22 0)) _ _ := Ev.want
        have a' : Ev E (pair u i.w) (Common.image z.1 ((z.2.1 i.a).getD 0)) six _ _ := Ev.want
        have a'' := Ev.on a' (high_made'.spec E _)
        (Ev.onTwo (evWrap (ρ := x.ρ) (h := a'')) (Ev.want (r := wrapped)) ((addWrap_made x.ρ).spec row E _ (z.2.2 i.a))).le
          (show _ ≤ 133300000 by omega)
    exact (h3.unload.as fun _ q => ⟨listed_sized q, listed_sized q ▸ Small.out _⟩).le
      (by simp only [show Nat.size 244 = 8 by decide]; ring_nf; omega), Sized.out.trans (by decide +kernel)⟩
abbrev commitSteps (K : ℕ) (φ : Fees) : ℕ := valueSteps K φ + K * 133400000 + 70000 + φ.call + 395 * φ.bit
theorem committed_made (x : Caps) : Made 97000 fun c => ∀ E φ [Lends E x φ], ∀ δ (θ : Ghost x) (z : Base x) (y : Dig × Key) u w,
    base z u → both (sized 514) (sized 258) y w → _root_.Cost.Ex E δ (askPort θ φ) (pair u w) (Masked.step z.1 z.2.1 z.2.2.1 (.commit y.1 y.2) z.2.2.2)
      (result (α := Dig × Masked.Wraps x.ρ × Dig) 5623279 10) c (commitSteps x.ρ.K φ) :=
  ⟨_, fun E φ L δ θ z y u w p q => by
    have : Has _ z u := ⟨p⟩; have : Has _ y w := ⟨q⟩
    refine Ex.mono (by
      rw [Masked.step]
      exact test Ev.want (next inferInstance fun s => test Ev.want (next inferInstance fun o => by
        have h1 : Ev E (pair (pair (pair u w) s.w) o.w) (fun k => (cellOf (Common.image z.1.A ((s.a.nonce k).getD 0))).wrap + s.a.pad k)
          wraps _ _ := Ev.comp (e := (z.1.A, s.a.nonce, s.a.pad)) Ev.want ((closed_made x).spec L.row E _)
        have h2 : Ev E (pair (pair (pair u w) s.w) o.w) (s.a.commit, fun k => (cellOf (Common.image z.1.A ((s.a.nonce k).getD 0))).wrap +
          s.a.pad k, o.a) (sized _) _ _ := codePair (h := Ev.want (r := sized 514)) (h' := codePair (h := h1) (h' := ev_snd o.ok))
        exact leaf) leaf) leaf) (fun _ _ => id) ?_
    simp only [commitSteps, wd_eq, show Nat.size 244 = 8 by decide]; omega, Sized.out.trans (by decide +kernel)⟩
theorem digested {k y} (K : Steering.Keyed E v k y b c c' m m') (e : b + 514 ≤ φ.β + 2 ^ 21) : _root_.Cost.Ex E δ (askPort θ φ) v (digest Masked.fips k y)
    (len 64) (viaCode (.comp digest_made.code (.pair c c')) (.num 0) (.comp .ask (.pair (.num 1) .snd)))
    (m + m' + 1 + (2458300 + 3 * b + 2 * (φ.call + 4 * φ.bit + 17) + (16132 + b) * (φ.bit + 1)) + 1 + 1 + 6) :=
  have h := Ex.via (δ := δ) (H := viaFips (θ := θ)) (h := exDigest (l := ⟨by omega⟩) (l' := ⟨e⟩) (K := K))
  Steering.via_digest Masked.fips k y ▸ h
abbrev Shown (x : Caps) := Dig × SignerSet x.G × (Fin x.ρ.n → Dig) × Masked.Wraps x.ρ × Prop × Bytes
def revealing (z : Base x) (y : Shown x) (k : Dig × Key) : Masked.Z x.ρ x.W (Option Seed × Masked.Link x.ρ x.W × List (Note x.G)) :=
  if k.1 = y.1 ∧ z.2.1.i ∈ y.2.1.1 ∧ y.2.2.2.2.1 then do
    let v ← Masked.values z.1 z.2.1 y.1 k.2
    if y.2.2.1 z.2.1.i = v.commit then do
      let mu ← digest Masked.fips z.1.pk y.2.2.2.2.2; let ct ← Masked.H (.session z.1.gid mu y.2.1 (fun j => y.2.2.1 j) y.2.2.2.1)
      if z.2.2.1.bind ct then pure (some v.sd, ⟨z.2.2.2.offer, some (k, some ⟨y.2.1, mu, ct, y.2.2.1, y.2.2.2.1⟩)⟩, [.bind y.2.1 ct y.2.2.2.2.2])
      else pure (none, ⟨z.2.2.2.offer, none⟩, [])
    else pure (none, ⟨z.2.2.2.offer, none⟩, [])
  else pure (none, z.2.2.2, [])
theorem reveal_eq (z : Base x) (u S d s y y') : Masked.step z.1 z.2.1 z.2.2.1 (.reveal u S d s y y') z.2.2.2 =
    z.2.2.2.other.elim (pure (none, z.2.2.2, [])) fun k => k.2.elim (revealing z (u, S, d, s, y.length < 256, format y y') k.1)
      fun _ => pure (none, z.2.2.2, []) := by
  obtain ⟨g, a, r, o, _ | ⟨k, _ | c⟩⟩ := z
  · rfl
  · simp only [Masked.step, revealing, Option.elim, apply_ite pure]
  · rfl
abbrev revealSteps (K : ℕ) (φ : Fees) : ℕ := valueSteps K φ + K * 23042 + 7240000 + 4 * φ.β + 2 * φ.call + φ.big +
  (20788 + 23042 * K) * φ.bit + φ.long
abbrev shown (b : ℕ) : _root_.Cost.Rep (Shown x) := both (sized 514) (both (sized 6) (both (sized 2576) (both wraps (both (sized 2) (sized b)))))
theorem revealing_made (x : Caps) : Made 74000 fun c => ∀ E φ [Lends E x φ], ∀ δ (θ : Ghost x) (z : Base x) (y : Shown x) k u w t,
    base z u → shown (φ.β + 2 ^ 10 + 14) y w → both (sized 514) (sized 258) k t →
    _root_.Cost.Ex E δ (askPort θ φ) (pair (pair u w) t) (revealing z y k) (result 386 (φ.β + 1600)) c (revealSteps x.ρ.K φ) :=
  ⟨_, fun E φ L δ θ z y k u w t p q q' => by
    have : Has _ z u := ⟨p⟩; have : Has _ y w := ⟨q⟩; have : Has _ k t := ⟨q'⟩
    have : Le (6 + (514 + (φ.β + 2 ^ 10 + 14) + 1) + 1 + 6) (φ.β + 1600) := ⟨by omega⟩
    refine Ex.mono (by
      unfold revealing
      exact test Ev.want (next inferInstance fun s => test Ev.want (next (digested inferInstance (by omega)) fun o => next inferInstance fun d =>
        test Ev.want leaf leaf) leaf) leaf) (fun _ _ => id) ?_
    have := mul_comm φ.β φ.bit ▸ L.long.1
    simp only [revealSteps, show Nat.size 5 = 3 by decide]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Signing
