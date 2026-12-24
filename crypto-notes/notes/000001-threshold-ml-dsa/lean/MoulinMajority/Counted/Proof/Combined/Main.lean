import MoulinMajority.Counted.Proof.Combined.Close
import MoulinMajority.Counted.Proof.Combined.Spread
import MoulinMajority.Counted.Proof.Combined.Up
import MoulinMajority.Counted.Proof.Coordinator.TopMain
open Cost Cost.Circuit MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Combined.Close MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Close
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Combined
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Layer Nothing)
open MoulinMajority.OnBytes (Play Aim End)
open MoulinMajority.Counted.Cheaters (Above HubCert GateCert Searches told noAt Prices)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {α I' Q' α' : Type} {R' : Q' → Type}

section
variable (P : Above) (β π s l f : ℕ)
def wired : Fees := ⟨f + 2 * β + 200, 0, P.a + s + 2 ^ 15 * P.b + 2 ^ 36, P.a + 2 * l + (P.b + 2) * (big β + 8) + 200⟩
def moveOf : ℕ := P.hub.at π (P.gate.at π (wired P β s l f)).up + lift + 200
def lastOf : ℕ := P.gateEnd.at π (wired P β s l f) + 2 ^ 13
end
theorem wired_up {β : ℕ} {φ ψ : Fees} (h₁ : φ.move ≤ ψ.move) (h₃ : φ.sec ≤ ψ.sec) (h₄ : φ.ora ≤ ψ.ora) (u : ByteMove G) :
    (wiredPort β φ).fee u ≤ (wiredPort β ψ).fee u := by
  rcases u with _ | (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> assumption
theorem sec_le {a g s t : ℕ} (h : near g ≤ s) : a + g * 300 + t + (31 + 2 ^ 17) * (2 * g) ≤ a + s + t := by
  have key (p q : ℕ) (e : 300 + p * 2 ≤ q) (h : g * q ≤ s) : a + g * 300 + t + p * (2 * g) ≤ a + s + t := by
    have := Nat.mul_le_mul_left g e
    rw [Nat.mul_add, Nat.mul_comm g (p * 2), Nat.mul_assoc] at this
    omega
  exact key _ _ (by norm_num) h
theorem ora_le {a g l t β : ℕ} (h : Forgery.far β g ≤ l) : a + g * 300 + t + 2 * g * ((big β + 8) / 1088) ≤ a + 2 * l + t := by
  have : g * 300 + 2 * g * ((big β + 8) / 1088) ≤ 2 * (g * (big β / 1088 + 300)) := by
    rw [Nat.mul_comm 2 g, Nat.mul_assoc, ← Nat.mul_add, Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by generalize big β = b; omega)
  rw [Forgery.far] at h
  omega
variable [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] [Inj Q'] [Inj α']
theorem top_costed (P : Above) {K cH cG n : ℕ} {kept} (H : HubCert k cH P.hub P.seat P.search) (C : GateCert k kept cG P.gate P.gateEnd)
    (hn : n < 2 ^ 256) {x : Caps} (hM : x.M ≤ 2 ^ 73) (M₀ : Reduction) (p v a pf : Code) (hpf : pf.size ≤ 20) :
    ∃ Y : Reduction, Y.size ≤ cH + 3 * (cG + M₀.size + p.size + 2 * v.size) + 4 * a.size + 2 ^ 23 ∧
    ∀ (z : ℕ → Search G) (y : Cheaters.Prices) E β π ψ [Lends E G k β π] [Searches E z x.B ψ] δ, x.B + 2 ^ 30 ≤ β →
    ∀ s l, near y.g ≤ s → Forgery.far β y.g ≤ l →
    ∀ (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α') pre ans e r J S rα rI' (b b' f start out m m' d : ℕ)
      (c c₀ : ℕ → ℕ) (w : Approvals.LayerOutput G (End G) → α) (view : Val → Val) (φ : Shape) (Φ : Val → ℕ) (below : Bool),
      Upper E δ β M₀ L J S rα rI' (sized b') f start out 0 → Lands J (Port.low E R' (2 ^ 14) e r) →
      (∀ o u, told kept x.B β x.M (2 ^ 7 * (x.M + 2)) o u → Ev E u (w o) rα pf 8) →
      (∀ i, (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → Ev E (code i) (pre i) rI' p m) →
      (∀ j s t, S j s t → ∃ i ≤ m', run E v t = pure (view t, i)) →
      (∀ j s t, S j s t → Answers E y.toPrices c₀ b e r (ans s) a below φ (view t)) →
      (∀ j s t, S j s t → (φ.fill (view t)).Holds (view t) ∧ φ.Writes keyBits (num 0) (view t) (Φ t) ∧ Φ t < Counted.room x c ∧
        ∃ S' j', Upper E δ β M₀ L J S' rα never (sized b') f start out 0 ∧ S' j' s t ∧ ∀ j'' s' t', S' j'' s' t' →
          (∃ j, S j s' t') ∧ ∃ i, φ.Writes keyBits (view t) (view t') i ∧ i + Φ t ≤ d + Φ t') →
      (∀ j < 5, c₀ (48 + 16 * j) + 6 ≤ P.a ∧ c₀ (49 + 16 * j) ≤ P.b ∧ c₀ (50 + 16 * j) ≤ 300 + 2 * if 2 < j then 2 ^ 17 else 0) → More c₀ c →
      b ≤ (Counted.room x c).size →
      Injective (Sum.elim noAt e) → (∀ r' : (u : ((Empty ⊕ Empty) ⊕ Empty) ⊕ L.Z) → Val → Two (Two (Two Nothing Nothing) Nothing) L.V u,
        (∀ u, r' (.inr u) = r u) → ∀ u, (E.law (Sum.elim noAt e u).1 (Sum.elim noAt e u).2).map (r' u) =
        (onTop z k n x.M w (Forgery.flat L pre ans)).ν u) →
      ∀ (mk : Val → Bool) (q : ℕ), Cost.Plain mk a q → (∀ u : Q', mk (code u) → below) → Y.size + 16 * φ.text + 64 ≤ c 0 →
      2 ^ 48 ≤ c 1 → 2 ^ 18 ≤ c 2 → q ≤ c 3 → d < c 6 → 2 ^ 16 ≤ c 46 → ∀ T,
      start + m + m' + 2 ^ 21 + 2 ^ 16 * G.n + x.M * (moveOf P β π s l (f + m' + 13) + P.seat * G.n + P.search * ψ + x.B) +
        (lastOf P β π s l (f + m' + 13) + out + x.B + b') ≤ T → ∀ A : Adversary G, Brief x A →
      Costed x E c A Y I' R' α' T (fun u => Forgery.steps y.toPrices c u.kind (code u).size) below ∧
        ∀ i : I', (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n →
          Cost.Close (2 ^ 14) (δ * T) ((onTop z k n x.M w (Forgery.flat L pre ans)).run A i) (runs E A Y I' R' α' i) := by
  obtain ⟨MH, zH, H⟩ := H n hn
  obtain ⟨MG, zG, C⟩ := C
  obtain ⟨MS, zS, D⟩ := spread_cert (G := G)
  have n₁ : x.M < 2 ^ 290 := by omega
  have n₂ : 2 ^ 7 * (x.M + 2) < 2 ^ 290 := by omega
  have s₁ := size_onto₃ (MH := MH) (MG := MG) (MS := MS) (M₀ := wrapped M₀ p v a) n₁ n₂ hpf
  have s₂ := size_wrapped M₀ p v a
  have s₃ := size_wrapping (onto₃ MH MG MS (wrapped M₀ p v a) x.M (2 ^ 7 * (x.M + 2)) pf) a
  refine ⟨wrapping (onto₃ MH MG MS (wrapped M₀ p v a) x.M (2 ^ 7 * (x.M + 2)) pf) a, by omega, ?_⟩
  intro z y E β π ψ ln sr δ hβ s l hs hl L pre ans e r J S rα rI' b b' f start out m m' d c c₀ w view φ Φ below U hJ hw hp hv ha hk hc room hb he hm
    mk q plain hmk c0 c1 c2 c3 c6 c46 T hT A hA
  have hτ (u : Forgery.Call G) (hu : u.isOra) : Forgery.steps y.toPrices c₀ u.kind (code u).size + 6 ≤
      P.a + y.g * 300 + P.b * (code u).size + 2 * y.g * ((code u).size / 1088 + if 2 < u.kind then 2 ^ 17 else 0) := by
    have := hc _ (kind_lt hu)
    have := Nat.mul_le_mul_right (code u).size this.2.1
    have := Nat.mul_le_mul_left y.g (hc _ (kind_lt hu)).2.2
    generalize (if 2 < u.kind then 2 ^ 17 else 0) = q at *
    simp only [Forgery.steps, Nat.mul_add y.g, Nat.mul_left_comm y.g 2, Nat.mul_assoc 2] at *; omega
  have lo := Close.lower (rI := sized (2 ^ 20 + 2 ^ 16 * G.n)) U hJ (fun i u h => h.1 ▸ hp i (h.1 ▸ h.2)) hv ha hτ
  obtain ⟨SG, C⟩ := C E β π δ nofun (wired P β s l (f + m' + 13)) _ (out + 6 + 16) n₂ x.B x.M hβ
  obtain ⟨SH, H⟩ := H E β π δ nofun (P.gate.at π (wired P β s l (f + m' + 13))).up _
    (P.gateEnd.at π (wired P β s l (f + m' + 13)) + (out + 6) + 31) n₁ z x.B ψ hβ
  have D' := (D E δ β ⟨f + m' + 13, 2 * y.g, P.b, P.a + y.g * 300⟩ (out + 6) α rα).more
    (fee := (wiredPort β (wired P β s l (f + m' + 13))).fee)
    (wired_up le_rfl (Nat.add_le_add_right (sec_le hs) _) (Nat.add_le_add_right (ora_le hl) _)) le_rfl fun _ => le_rfl
  obtain ⟨S₀, W⟩ := Close.above (f := w) (F := Forgery.flat L pre ans) (M₀ := wrapped M₀ p v a) (e := e) (n := r) (rα' := sized b')
    (s₀ := start + m + m' + 8) H C hw D' n₁ n₂ (by omega) le_rfl
  refine Close.costed (c₀ := c₀) (ans := ans) (Φ := Φ) (d := d) (W _ _ lo) he (hm _ fun _ => rfl) (fun u s hu => flat_call L pre ans u hu s) ha
    (fun j s t hS => ?_) room hb plain hmk (by omega) c1 c2 c3 c6 c46 (le_trans ?_ hT) hA
  · obtain ⟨w1, w2, w3, S', j', U', w4, w5⟩ := hk j s t hS
    refine ⟨w1, w2, w3, S', j', W _ _ (Close.lower (rI := never) (b := b) (φ := φ) (below := below) U' hJ (fun _ _ h => h.elim) (fun i s' t' h => ?_) (fun i s' t' h => ?_) hτ),
      w4, fun i s' t' h => (w5 i s' t' h).2⟩
    · obtain ⟨_, g⟩ := (w5 i s' t' h).1; exact hv _ _ _ g
    · obtain ⟨_, g⟩ := (w5 i s' t' h).1; exact ha _ _ _ g
  · simp only [moveOf, lastOf, Nat.mul_add]; omega
end MoulinMajority.Counted.Combined
