import Rime.Counted.Proof.Signing.Pt
open Cost Rime.Counted.Steering
noncomputable section
set_option synthInstance.maxSize 60000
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
open Common (scale modq)
variable {δ : ℝ≥0∞} {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' : ℕ} {ρ : Row}

theorem next {Q α β : Type} {R : Q → Type} {J : Port Q R} {p : Prog Q R α} {f : α → Prog Q R β} {r r'} (h : _root_.Cost.Ex E δ J v p r c m)
    (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a) r' c' m') : _root_.Cost.Ex E δ J v (p >>= f) r' (.comp c' (.pair .id c)) (m + m' + 3) :=
  Ex.bind (f := fun _ => r')

def valueParts (y : Masked.Values ρ) := (y.token, y.nonce, y.sd, y.commit, y.pad)
abbrev valued : _root_.Cost.Rep (Masked.Values ρ) :=
  via valueParts (both (sized 514) (both (table (maybe (pairs 22))) (both (sized 386) (both (sized 514) wraps))))
section
variable {y : Masked.Values ρ}
instance {r} [h : Ev E v y (via valueParts r) c m] : Ev E v (valueParts y) r c m := h.as fun _ => id
instance {r x₁ x₂ x₃ x₄ x₅} [h : Ev E v (x₁, x₂, x₃, x₄, x₅) r c m] :
    Ev E v (⟨x₁, x₂, x₃, x₄, x₅⟩ : Masked.Values ρ) (via valueParts r) c m := h.as fun _ => id
instance {r} [h : Ev E v (valueParts y).1 r c m] : Ev E v y.token r c m := h
instance {r} [h : Ev E v (valueParts y).2.1 r c m] : Ev E v y.nonce r c m := h
instance {r} [h : Ev E v (valueParts y).2.2.1 r c m] : Ev E v y.sd r c m := h
instance {r} [h : Ev E v (valueParts y).2.2.2.1 r c m] : Ev E v y.commit r c m := h
instance {r} [h : Ev E v (valueParts y).2.2.2.2 r c m] : Ev E v y.pad r c m := h
end
abbrev valueSteps (K : ℕ) (φ : Fees) : ℕ := K * (nonceSteps + 1200 + φ.call + 533 * φ.bit + 320 * φ.op + φ.req) +
  (3000 + φ.call + φ.big + 2217 * φ.bit + φ.op + φ.req)
theorem values_made (x : Caps) : Made 71000 fun c => ∀ E φ [Lends E x φ], ∀ δ (θ : Ghost x)
    (z : Group x.G × Rime.Share x.G × Dig × Key) w, both group (both share (both (sized 514) (sized 258))) z w →
    _root_.Cost.Ex E δ (askPort θ φ) w (Masked.values z.1 z.2.1 z.2.2.1 z.2.2.2) valued c (valueSteps x.ρ.K φ) :=
  ⟨_, fun E φ L δ θ z w p => by
    have : Has _ z w := ⟨p⟩
    refine Ex.mono (by
      unfold Masked.values
      exact next inferInstance fun _ => next inferInstance fun _ => next inferInstance fun _ => next inferInstance fun _ =>
        Ex.pure (h := Ev.want)) (fun _ _ => id) ?_
    simp only [valueSteps]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
instance exValues [Lends E x φ] {G : Group x.G} {s : Rime.Share x.G} {u : Dig} {t : Key}
    [h : Want E v (G, s, u, t) (both group (both share (both (sized 514) (sized 258)))) c m] :
    _root_.Cost.Ex E δ (askPort θ φ) v (Masked.values G s u t) valued (.comp (values_made x).code c) (m + valueSteps x.ρ.K φ + 1) :=
  Ex.from h.out ((values_made x).spec E φ δ θ (G, s, u, t))

abbrev mates (ρ : Row) : ℕ := min ρ.t (ρ.n - 1)
theorem card_mates (S : SignerSet x.G) (i : Party x.G) : #(S.1.erase i) ≤ mates x.ρ :=
  le_min ((card_erase_le).trans S.2.le) ((card_le_card (erase_subset_erase i (subset_univ _))).trans (by simp))
abbrev maskedSteps (n : ℕ) (φ : Fees) : ℕ := n * (maskSteps + 1000 + 99 * φ.op + φ.req) + 5900000
theorem masks_made (x : Caps) : Made 3000 fun c => ∀ E φ [Lends E x φ], ∀ δ (θ : Ghost x)
    (z : Rime.Share x.G × SignerSet x.G × Dig) w, both share (both (sized 6) (sized 514)) z w →
    _root_.Cost.Ex E δ (askPort θ φ) w (Masked.masks z.1 z.2.1 z.2.2) five' c (maskedSteps (mates x.ρ) φ) :=
  ⟨_, fun E φ L δ θ z w p => by
    have : Has _ z w := ⟨p⟩
    refine Ex.mono (by
      unfold Masked.masks
      exact Ex.bind (h := Ex.members (r := five') upParties (fun _ => Ev.want) (fun _ => Ex.map (s := fun _ => five') (h' := fun _ => Ev.want))
        fun _ => Ex.pure (h := Ev.want)) (f := fun _ => five') (h' := fun _ => Ex.pure (h := Ev.want))) (fun _ _ => id) ?_
    have := card_mates z.2.1 z.1.i
    refine le_trans (b := #(z.2.1.1.erase z.1.i) * (maskSteps + 1000 + 99 * φ.op + φ.req) + 5900000) ?_
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _)
    simp only [wd_eq, show Nat.size 5 = 3 by decide]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
instance exMasks [Lends E x φ] {s : Rime.Share x.G} {S : SignerSet x.G} {u : Dig} [h : Want E v (s, S, u) (both share (both (sized 6) (sized 514))) c m] :
    _root_.Cost.Ex E δ (askPort θ φ) v (Masked.masks s S u) five' (.comp (masks_made x).code c) (m + maskedSteps (mates x.ρ) φ + 1) :=
  Ex.from h.out ((masks_made x).spec E φ δ θ (s, S, u))

def shareBy (s : Rime.Share x.G) (S : SignerSet x.G) (tau X : Dig) (k : Fin x.ρ.K) (c : Challenge) (N y : Pair) : Masked.Z x.ρ x.W (Option (Vec 5 Fq)) := do
  let u ← Masked.own (.coins (← Masked.H (.coin tau X k)))
  if accept x.ρ.Z x.ρ.L x.ρ.lnMZ c N y fun j => u (.ofNat _ j) then do
    pure (some (modq y.1 + scale c ((x.ρ.L : Fq)⁻¹ • modq N.1) + (← Masked.masks s S (← Masked.H (.mask X k)))))
  else pure none
theorem coinsAt_made : Made 100 fun c => ∀ E (u : Fin 160 → B 8) w, table (sized 66) u w →
    Ev E w (fun j : Fin 64 => u (.ofNat _ j)) (table (sized 66)) c 1 :=
  ⟨.id, fun E u w p => ev_id fun j => by
    have : code j = code (Fin.ofNat 160 j) := congrArg num (Nat.mod_eq_of_lt (by omega)).symm
    rw [this]; exact p _, by decide⟩
abbrev Sharing (x : Caps) := Rime.Share x.G × SignerSet x.G × Masked.Values x.ρ × Dig × Fin x.ρ.K × Challenge × Pair
def shareAt (z : Sharing x) : Masked.Z x.ρ x.W (Option (Vec 5 Fq)) :=
  shareBy z.1 z.2.1 z.2.2.1.token z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2 ((z.2.2.1.nonce z.2.2.2.2.1).getD 0)
abbrev shareIn : _root_.Cost.Rep (Sharing x) :=
  both share (both (sized 6) (both valued (both (sized 514) (both (sized 9) (both light (pairs 17))))))
abbrev sharedSteps (n : ℕ) (φ : Fees) : ℕ := maskedSteps n φ + acceptSteps 49 + replySteps 49 + 3600000 +
  2 * φ.call + 1581 * φ.bit + 160 * φ.op + φ.req
theorem share_made (x : Caps) : Made 18000 fun c => ∀ E φ [Lends E x φ], ∀ δ (θ : Ghost x) z w, shareIn z w →
    _root_.Cost.Ex E δ (askPort θ φ) w (shareAt z) (maybe five') c (sharedSteps (mates x.ρ) φ) :=
  ⟨_, fun E φ L δ θ z w p => by
    have : Has _ z w := ⟨p⟩
    have h1 : Ev E w (z, (z.2.2.1.nonce z.2.2.2.2.1).getD 0) (both shareIn (pairs (max 22 0))) _ _ := Ev.want
    have h2 := Ex.from (δ := δ) (J := askPort θ φ) (p := shareAt z) (r' := maybe five') h1 fun u t => by
        unfold shareAt
        generalize (z.2.2.1.nonce z.2.2.2.2.1).getD 0 = y at t ⊢
        have : Has shareIn z u.fst := ⟨t.1⟩; have : Has (pairs 22) y u.snd := ⟨t.2⟩
        have (v) (o : _root_.Cost.Held (table (sized 66) : _root_.Cost.Rep (Fin 160 → B 8))) : Ev E (pair v o.w) (fun j : Fin 64 => o.a (.ofNat _ j))
          (table (sized 66)) _ _ := (ev_snd o.ok).comp (coinsAt_made.spec E o.a)
        have (u₁ u₂ u₃ u₄ : Val) : Ev E (pair (pair (pair (pair (pair u.fst u.snd) u₁) u₂) u₃) u₄) (modq y.1) five' _ _ :=
          useCode ((Ev.want (r := slim 22)).as fun _ q => q.1)
            (modq5_made.spec E y.1 ⟨rfl, fun i => (t.2.2.1 i).trans (by norm_num)⟩)
        exact Ex.after (u := pair u.fst u.snd) (c' := .pair .fst .snd) (k := 3) (by unfold shareBy; infer_instance) rfl
    refine h2.mono (fun _ _ => id) ?_
    simp only [sharedSteps, maskedSteps]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
instance exShare [Lends E x φ] {z : Sharing x} [h : Want E v z shareIn c m] :
    _root_.Cost.Ex E δ (askPort θ φ) v (shareAt z) (maybe five') (.comp (share_made x).code c) (m + sharedSteps (mates x.ρ) φ + 1) :=
  Ex.from h.out ((share_made x).spec E φ δ θ z)
end Rime.Counted.Signing
