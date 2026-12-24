import Moulin.Counted.BytesSig
import Moulin.Counted.MathMore
import Moulin.Counted.PhiState
import Moulin.Counted.Port
import MoulinMajority.Counted.Proof.Programs.BoxLeast
import MoulinMajority.Counted.Proof.Programs.BoxPoly
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Box
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
open Common (via_call via_pure via_map via_each)
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}

theorem via_digest (hash : Bytes → Prog Q R Out) (pk y) : (digest call pk y).via hash = digest hash pk y := by
  simp only [digest, via_bind, via_call, via_pure]
theorem via_recompute (hash : Bytes → Prog Q R Out) (pk y σ) : (recompute call pk y σ).via hash = recompute hash pk y σ := by
  simp only [recompute, via_bind, via_call, via_pure, via_digest]
theorem via_verify (hash : Bytes → Prog Q R Out) (pk y σ) : (verify call pk y σ).via hash = verify hash pk y σ := by
  simp only [verify, via_bind, via_call, via_pure, via_recompute]
theorem via_forges (hash : Bytes → Prog Q R Out) (pk l y σ) : (forges call pk l y σ).via hash = forges hash pk l y σ := by
  simp only [forges, via_bind, via_pure, via_verify, via_digest]
theorem via_steer (hash : Bytes → Prog Q R Out) (r A mu wt) : (pickOffset r call A mu wt).via hash = pickOffset r hash A mu wt := by
  simp only [pickOffset, via_bind, via_map, via_call, via_pure, via_each]
instance (priority := 1100) exHash {y : Bytes} [h : Ev E v y (sized b) c m] [l : Le' b B] :
    _root_.Cost.Ex E δ (hashPort B f) v (call y) out256' (.comp .ask c) (m + b + f + 1) := Ex.call (a := asksHash)
theorem wds : wd 48 = 7 ∧ wd 64 = 8 ∧ wd 2050 = 13 ∧ wd (8 * 64 + 2) = 11 ∧ wd 514 = 11 ∧ wd 520 = 11 := by
  simp only [wd_eq]; decide +kernel
theorem szs : Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 12 = 4 ∧ Nat.size 21 = 5 ∧ Nat.size 48 = 6 ∧ Nat.size 2050 = 12 ∧
    Nat.size 8 = 4 ∧ Nat.size 32 = 6 ∧ Nat.size 64 = 7 := by decide +kernel
theorem le_short (e : 2 ^ 14 ≤ B) (a : ℕ) [h : Le' a 16384] : Le' a B := ⟨h.out.trans e⟩
theorem digest_made : Made (2 ^ 14) fun c => ∀ E δ B f b (x : PK × Bytes) w, b + 2 ^ 14 ≤ B → _root_.Cost.both pkey (sized b) x w →
    _root_.Cost.Ex E δ (hashPort B f) w (digest call x.1 x.2) (sized 514) c (2 ^ 29 + 2 ^ 6 * b + 2 * f) :=
  ⟨_, fun E δ B f b x w e p => by
    have : Has _ x w := ⟨p⟩; have := le_short (B := B) (by omega); have : Le' (8 * 64 + 2 + b) B := ⟨by omega⟩
    refine Ex.mono (by unfold digest; infer_instance) (fun _ _ => id) ?_
    simp only [wds]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
instance exDigest' {pk y ρ} [h : Ev E v (pk, y) (_root_.Cost.both ρ (sized b)) c m] [s : _root_.Cost.Sub ρ pkey] [l : Fact (b + 2 ^ 14 ≤ B)] :
    _root_.Cost.Ex E δ (hashPort B f) v (digest call pk y) (sized 514) (.comp digest_made.code c) (m + (2 ^ 29 + 2 ^ 6 * b + 2 * f) + 1) :=
  Ex.from h fun w p => digest_made.spec E δ B f b (pk, y) w l.out ⟨s.out _ _ p.1, p.2⟩
theorem loadVec [Data α] [s : _root_.Cost.Small α a] [Fixed n] {g : Fin n → α} (h : Ev E v g (sized b) c m) :
    Ev E v g (table (sized a)) (.comp .snd (upToBy (.num n) (.pair c (.num 0)) (loadRound .id)))
      (n * (1 + 2 * n.size + 23 + 2 * n.size + 17) + (m + 1 + 1) + wd n + 9 + 1 + 1) :=
  (h.as fun _ g => listed_of_code g fun x _ => ⟨rfl, s.out x⟩).load fun z => ev_id z.ok
abbrev signature (b : ℕ) : _root_.Cost.Rep Sig := via' sigParts' (_root_.Cost.both (sized b) (_root_.Cost.both (vec 5) (table (sized 2))))
theorem loadSig_made : Made (2 ^ 9) fun c => ∀ E b (x : Sig) w, sized b x w → Ev E w x (signature b) c (2 ^ 20) :=
  ⟨_, fun E b x w p => by
    have p' : sized b (x.ct, x.z, x.h) w := p
    have : Has _ _ w := ⟨p'⟩
    generalize e : (x.ct, x.z, x.h) = y at this
    have h₁ : Ev E w y.1 (sized b) _ _ := inferInstance
    have h₂ := loadVec (inferInstance : Ev E w y.2.1 (sized b) _ _)
    have h₃ := loadVec (inferInstance : Ev E w y.2.2 (sized b) _ _)
    subst e
    exact ((h₁.two (h₂.two h₃)).as fun _ ⟨_, _, e, g, _, _, e', g', g''⟩ => e ▸ e' ▸ ⟨g, g', g''⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
abbrev signing (b : ℕ) : _root_.Cost.Rep (PK × Bytes × Sig) := _root_.Cost.both pkey (_root_.Cost.both (sized b) (signature b))
theorem loaded_made : Made (2 ^ 10) fun c => ∀ E b (x : PK × Bytes × Sig) w, _root_.Cost.both pkey (_root_.Cost.both (sized b) (sized b)) x w →
    Ev E w x (signing b) c (2 ^ 21) :=
  ⟨_, fun E b x w p => (((ev_fst' p.1).two ((show Ev E w x.2.1 _ (.comp .fst .snd) 3 from ⟨_, _, rfl, p.2.1, le_rfl⟩).two
    ((show Ev E w x.2.2 _ (.comp .snd .snd) 3 from ⟨_, _, rfl, p.2.2, le_rfl⟩).comp (loadSig_made.spec E b _)))).as
      fun _ ⟨_, _, e, g, _, _, e', g', g''⟩ => e ▸ e' ▸ ⟨g, g', g''⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem recompute_eq (pk y σ) : recompute call pk y σ = (do
    let mu ← digest call pk y; let k ← sampleInBall <$> call σ.ct; pure (mu, rebuilt pk.A pk.t1 σ.z σ.h k, k) : P _) := by
  simp only [recompute, bind_map_left]; rfl
theorem recomputed_made : Made (2 ^ 16 - 2 ^ 11) fun c => ∀ E δ B f b (x : PK × Bytes × Sig) w, b + 2 ^ 14 ≤ B → signing b x w →
    _root_.Cost.Ex E δ (hashPort B f) w (recompute call x.1 x.2.1 x.2.2) (_root_.Cost.both (sized 514) (_root_.Cost.both w1vec ball')) c
                  (2 ^ 35 - 2 ^ 22 + 2 ^ 7 * b + 3 * f) :=
  ⟨_, fun E δ B f b x w e p => by
    have : Has _ x w := ⟨p⟩; have : Fact (b + 2 ^ 14 ≤ B) := ⟨e⟩; have : Le' b B := ⟨by omega⟩
    refine Ex.mono (by rw [recompute_eq]; infer_instance) (fun _ _ => id) ?_
    ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
theorem recompute_made : Made (2 ^ 16) fun c => ∀ E δ B f b (x : PK × Bytes × Sig) w, b + 2 ^ 14 ≤ B →
    _root_.Cost.both pkey (_root_.Cost.both (sized b) (sized b)) x w → _root_.Cost.Ex E δ (hashPort B f) w (recompute call x.1 x.2.1 x.2.2)
      (_root_.Cost.both (sized 514) (_root_.Cost.both w1vec ball')) c (2 ^ 35 + 2 ^ 7 * b + 3 * f) :=
  ⟨_, fun E δ B f b x w e p => (Ex.from (loaded_made.spec E b x w p) fun u => recomputed_made.spec E δ B f b x u e).mono
    (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem verify_made : Made (2 ^ 17) fun c => ∀ E δ B f b (x : PK × Bytes × Sig) w, b + 2 ^ 14 ≤ B →
    _root_.Cost.both pkey (_root_.Cost.both (sized b) (sized b)) x w →
    _root_.Cost.Ex E δ (hashPort B f) w (verify call x.1 x.2.1 x.2.2) (sized 2) c (2 ^ 36 + 2 ^ 8 * b + 4 * f) :=
  ⟨_, fun E δ B f b x w e p => by
    have := le_short (B := B) (by omega)
    have h := Ex.from (loaded_made.spec E b x w p) fun u g => have : Has _ x u := ⟨g⟩
      Chain.Ex.next (k := fun a => call (a.1 ++ w1Encode a.2.1) >>= fun o =>
        pure (Common.size (centred x.2.2.z) < 524288 - 196 ∧ x.2.2.ct = take 48 o)) (r' := sized 2)
        (recomputed_made.spec E δ B f b x u e g) fun a t ht => have : Has _ a t := ⟨ht⟩; inferInstance
    refine h.mono (fun _ _ => id) ?_
    clear h; simp only [wds]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
theorem forges_made : Made (2 ^ 18) fun c => ∀ E δ B f b (x : (PK × List Bytes) × Bytes × Sig) w, b + 2 ^ 14 ≤ B →
    _root_.Cost.both (_root_.Cost.both pkey asSet) (_root_.Cost.both (sized b) (sized b)) x w →
    _root_.Cost.Ex E δ (hashPort B f) w (forges call x.1.1 x.1.2 x.2.1 x.2.2) (sized 2) c (2 ^ 37 + 2 ^ 9 * b + 6 * f) :=
  ⟨_, fun E δ B f b x w e p => by
    have : Has _ x w := ⟨p⟩; have : Fact (b + 2 ^ 14 ≤ B) := ⟨e⟩
    have h : Ev E w (x.1.1, x.2) (_root_.Cost.both pkey (_root_.Cost.both (sized b) (sized b))) _ _ := inferInstance
    have h' := Chain.Ex.next (k := fun ok => digest call x.1.1 x.2.1 >>= fun mu => pure (decide (ok ∧ mu ∉ x.1.2))) (r' := sized 2)
      (Ex.from h fun u => verify_made.spec E δ B f b (x.1.1, x.2) u e) fun a t ht => have : Has _ a t := ⟨ht⟩; inferInstance
    refine h'.mono (fun _ _ => id) ?_
    clear h h'; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
instance evPicked {k y x} [h : Ev E v (k, y, x) (_root_.Cost.both (sized a) (_root_.Cost.both (sized b) ball')) c m] [l : Le' b 386] :
    Ev E v (⟨k, y, x⟩ : Pick) pick (.comp picked_made.code c) (m + 2 ^ 16 + 1) :=
  h.comp fun w p => picked_made.spec E (k, y, x) w ⟨⟨p.1.1, p.1.1 ▸ Small.out k⟩, sized_le l.out p.2.1, p.2.2⟩
def steered (z : (Fin 16 → Fin 8192) × (Fin 16 → Bytes)) : P (Option Pick) := do
  let ct ← each 16 fun j => take 48 <$> call (z.2 j); let c ← each 16 fun j => sampleInBall <$> call (ct j)
  pure ((first c).map fun j => ⟨z.1 j, ct j, c j⟩)
theorem steered_made : Made (2 ^ 16 - 2 ^ 10) fun c => ∀ E δ B f z w, 2 ^ 14 ≤ B → _root_.Cost.both shifts (table (sized (2 ^ 13))) z w →
    _root_.Cost.Ex E δ (hashPort B f) w (steered z) (maybe pick) c (2 ^ 36 + 32 * f) :=
  ⟨_, fun E δ B f z w e p => by
    have : Has _ z w := ⟨p⟩; have := le_short (B := B) e; have : Le' (2 ^ 13) B := ⟨by omega⟩
    refine Ex.mono (by unfold steered; infer_instance) (fun _ _ => id) ?_
    simp only [wds, wd_eq, sz, szs]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
theorem steer_made : Made (2 ^ 17) fun c => ∀ E δ B f (x : Row × Mat × Bytes × Digits) w, 2 ^ 14 ≤ B →
    _root_.Cost.both row (_root_.Cost.both mat (_root_.Cost.both (sized 520) (pad 14))) x w →
    _root_.Cost.Ex E δ (hashPort B f) w (pickOffset x.1 call x.2.1 x.2.2.1 x.2.2.2) (maybe pick) c (2 ^ 42 + 32 * f) :=
  ⟨_, fun E δ B f x w e p => by
    have : Has _ x w := ⟨p⟩
    have h := Ev.once (E := E) (v := w) (x := (x.2, least x.1 x.2.1 x.2.2.2)) (f := fun z => (z.2, pointsAt z.1.1 z.1.2.1 z.1.2.2 z.2))
      (r := _root_.Cost.both (_root_.Cost.both mat (_root_.Cost.both (sized 520) (pad 14))) shifts) (r' := _root_.Cost.both shifts (table (sized (2 ^ 13)))) inferInstance fun _ => inferInstance
    refine (Ex.from h fun u => steered_made.spec E δ B f _ u e).mono (fun _ _ => id) ?_
    clear h; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
variable {hash : Bytes → Prog Q R Out} [H : Via E δ J v hash (hashPort B f) ct ch n] {pk : PK} {y : Bytes} {σ : Sig} {ρ}
theorem hashed {x : α} {r : _root_.Cost.Rep α} {p : P β} {r' : _root_.Cost.Rep β} (h : Ev E v x r c m) (g : ∀ w, r x w → _root_.Cost.Ex E δ (hashPort B f) w p r' c' m') :
    _root_.Cost.Ex E δ J v (p.via hash) r' (viaCode (.comp c' c) ct ch) (m + m' + 1 + n + 6) := Ex.via (h := Ex.from h g)
instance exDigest [h : Ev E v pk ρ c m] [s : _root_.Cost.Sub ρ pkey] [h' : Ev E v y (sized b) c' m'] [l : Le' (b + 2 ^ 14) B] :
    _root_.Cost.Ex E δ J v (digest hash pk y) (sized 514) (viaCode (.comp digest_made.code (.pair c c')) ct ch)
                  (m + m' + 1 + (2 ^ 29 + 2 ^ 6 * b + 2 * f) + 1 + n + 6) := via_digest hash pk y ▸
  hashed (h.two h') fun _ ⟨_, _, e, p, p'⟩ => digest_made.spec E δ B f b (pk, y) _ l.out (e ▸ ⟨s.out _ _ p, p'⟩)
section
variable [h : Ev E v pk ρ c m] [s : _root_.Cost.Sub ρ pkey] [h' : Ev E v y (sized a) c' m'] [h'' : Ev E v σ (sized b) c'' m'']
  [l : Le' (max a b + 2 ^ 14) B]
omit H in
include h h' h'' s in
theorem three : Ev E v (pk, y, σ) (_root_.Cost.both pkey (_root_.Cost.both (sized (max a b)) (sized (max a b)))) (.pair c (.pair c' c'')) (m + (m' + m'' + 1) + 1) :=
  (h.two (h'.two h'')).as fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ =>
    e ▸ e' ▸ ⟨s.out _ _ p, sized_le (le_max_left _ _) p', sized_le (le_max_right _ _) p''⟩
instance exRecompute : _root_.Cost.Ex E δ J v (recompute hash pk y σ) (_root_.Cost.both (sized 514) (_root_.Cost.both w1vec ball'))
    (viaCode (.comp recompute_made.code (.pair c (.pair c' c''))) ct ch)
    (m + (m' + m'' + 1) + 1 + (2 ^ 35 + 2 ^ 7 * max a b + 3 * f) + 1 + n + 6) :=
  via_recompute hash pk y σ ▸ hashed three fun w => recompute_made.spec E δ B f _ (pk, y, σ) w l.out
instance exVerify : _root_.Cost.Ex E δ J v (verify hash pk y σ) (sized 2) (viaCode (.comp verify_made.code (.pair c (.pair c' c''))) ct ch)
    (m + (m' + m'' + 1) + 1 + (2 ^ 36 + 2 ^ 8 * max a b + 4 * f) + 1 + n + 6) :=
  via_verify hash pk y σ ▸ hashed three fun w => verify_made.spec E δ B f _ (pk, y, σ) w l.out
end
instance exForges {mus : List Bytes} {ρ} [h : Ev E v (pk, mus) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both pkey asSet)] [h' : Ev E v y (sized a) c' m']
    [h'' : Ev E v σ (sized b) c'' m''] [l : Le' (max a b + 2 ^ 14) B] :
    _root_.Cost.Ex E δ J v (forges hash pk mus y σ) (sized 2) (viaCode (.comp forges_made.code (.pair c (.pair c' c''))) ct ch)
                  (m + (m' + m'' + 1) + 1 + (2 ^ 37 + 2 ^ 9 * max a b + 6 * f) + 1 + n + 6) :=
  via_forges hash pk mus y σ ▸ hashed (h.two (h'.two h'')) fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ =>
    forges_made.spec E δ B f _ ((pk, mus), y, σ) _ l.out
      (e ▸ e' ▸ ⟨s.out _ _ p, sized_le (le_max_left _ _) p', sized_le (le_max_right _ _) p''⟩)
instance exSteer {r A mu wt ρ} [h : Ev E v (r, A, mu, wt) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both row (_root_.Cost.both mat (_root_.Cost.both (sized 520) (pad 14))))]
    [l : Le' (2 ^ 14) B] : _root_.Cost.Ex E δ J v (pickOffset r hash A mu wt) (maybe pick) (viaCode (.comp steer_made.code c) ct ch)
      (m + (2 ^ 42 + 32 * f) + 1 + n + 6) :=
  via_steer hash r A mu wt ▸ hashed h fun w p => steer_made.spec E δ B f (r, A, mu, wt) w l.out (s.out _ _ p)
end MoulinMajority.Counted.Programs.Box
