import NistP.GoSmall.Trace.Says
import NistP.GoSmall.Math.Shapes
import NistP.GoSmall.Trace.Ways
import NistP.GoSmall.Trace.Natural
import NistP.GoSmall.Trace.Nonce
/-! # The statements on the parts follow from the checks -/
namespace NistP.GoSmall.Trace
open Classical Ssa SmallBase

def checked (files : Source) (F : Forms) (main : String) (keep out : List Src) (inputs : List Nat)
    (E : Sig (Option Poly) DT → RTree DT) (also : Tree → Bool := fun _ => true) : Prop :=
  ∃ t, files.Tree F main t ∧ ((∃ V, F = forms384 V ∨ F = forms521 V) ∧ ∃ T, check F.ways T keep out inputs t E) ∧ also t

variable {C : Curve} {R : ℕ} {files : Source} {F : Forms} {U once : Use}

/-- What is asked of the numbers. -/
def Use.Ok (U : Use) (C : Curve) (R : ℕ) : Prop :=
  Suits C U.shape ∧ C.bytes ≤ 66 ∧ U.shape.offset C.n + C.n < 2 ^ 576 ∧ 3 * C.n < 2 ^ 576 ∧ (2 * 256 ^ 32 < C.p ∧ 2 * C.p < 2 ^ 576) ∧ R % 2 = 0 ∧ R % C.n ≠ 0 ∧ 0 < U.entry ∧
    (10 ≤ U.first ∧ U.first + U.shape.count ≤ 200 ∧ U.shape.count ≤ 100 ∧ 300 ≤ U.head ∧ U.head < 310) ∧ (U.style = 2 → 4 ∣ U.shape.columns) ∧
    ∀ m < U.shape.count, U.entry * 2 ^ (U.shape.first (m + 1) - U.shape.first m - 1) ≤ U.len m ∧ U.shape.first (m + 1) - U.shape.first m ≤ 15
instance : Decidable (U.Ok C R) := by unfold Use.Ok; infer_instance
/-- And of the two shapes of a verification under a key seen once. -/
abbrev Use.Pair (U once : Use) (C : Curve) (R : ℕ) : Prop := U.Ok C R ∧ once.Ok C R ∧ (2 ≤ U.shape.count ∧ once.shape.count = 1 ∧ U.shape.columns < once.shape.columns) ∧ U.style = 0 ∧ once.style = 0
abbrev Hashed (C : Curve) (h : ℕ) : Prop := C.toParams = params384 ∧ h = 48 ∨ C.toParams = params521 ∧ h = 64

section
variable {Q : C.Point} {s : Sums} {ι : ℕ → List ℕ} {l : List ℕ} {b : ℕ} {hs' : List ℕ}
local notation "S" => real C.p (ideal C R Q s) ι
local notation "D" => ideal C R Q s

theorem Use.Ok.of (h : U.Ok C R) : (U.consts C.toParams R l b hs').Of C :=
  ⟨rfl, rfl, rfl, ⟨rfl, h.2.1⟩, h.1, ⟨rfl, rfl, h.2.2.1, h.2.2.2.1, Nat.sub_le ..⟩, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2.2.1⟩
theorem Use.Ok.ne (h : U.Ok C R) : (R : C.S) ≠ 0 := fun e => h.2.2.2.2.2.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 e))
theorem Use.Ok.places (h : U.Ok C R) : 10 ≤ U.first ∧ U.first + U.shape.count ≤ 200 ∧ U.shape.count ≤ 100 ∧ 300 ≤ U.head ∧ U.head < 310 := h.2.2.2.2.2.2.2.2.1

theorem lengths_of (h : ∀ a ∈ l, ∃ secret E P, HasTables C U ι a secret E P) (h' : ∀ c ∈ hs', ∃ E P, HasHead C U ι c E P) : ∀ x ∈ (U.consts C.toParams R l b hs').lengths, (ι x.1)[1]? = some x.2 := by
  simp only [Use.consts, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range]
  exact ⟨fun a ha m hm => let ⟨_, _, _, _, _, e⟩ := h a ha; by rw [e m hm]; rfl, fun c hc => let ⟨_, _, _, _, e⟩ := h' c hc; by rw [e]; rfl⟩

theorem Use.Ok.secret (h : U.Ok C R) {E P g} (hE : E ≠ 0) (ht : HasTables C U ι (l.headD U.first) 1 E P) (hl : ∀ x ∈ (U.consts C.toParams R l b hs').lengths, (ι x.1)[1]? = some x.2)
    (st : Starts E P g.1) (met : ∀ x ∈ g.2, asks C Q s x.1 x.2) : ∃ t, Secret (U.consts C.toParams R l b hs') R Q s ι E P g t := by
  refine ht.imp fun t x => ⟨h.of, h.ne, ⟨Nat.mod_lt _ C.n_prime.pos, ?_⟩, hE, st, met, x.1, (h.of (l := l) (b := b) (hs' := hs')).describes x.1 x.2, hl⟩
  show 2 * ((R / 2 % C.n : ℕ) : C.S) = R
  rw [ZMod.natCast_mod]
  exact_mod_cast congrArg (Nat.cast : ℕ → C.S) (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2.2.2.2.2.1))

theorem Use.Ok.held (h : U.Ok C R) {E P} (hE : E ≠ 0) (ht : HasTables C U ι (l.headD U.first) 1 E P) (one : (∀ a ∈ l, a = l.headD U.first) ∧ ∀ c ∈ hs', c = b) (hh : HasHead C U ι b E P) :
    ∃ t, Secret (U.consts C.toParams R l b hs') R Q s ι E P ((S).head (U.consts C.toParams R l b hs')) t :=
  have ⟨_, st, e⟩ := hh
  let ⟨x, y⟩ := head_real (K := U.consts C.toParams R l b hs') (R := R) (Q := Q) (s := s) e
  h.secret hE ht (lengths_of (fun a ha => ⟨_, _, _, one.1 a ha ▸ ht⟩) fun c hc => ⟨E, P, one.2 c hc ▸ hh⟩) (x ▸ st) y

theorem verify_kept (h : U.Ok C R ∧ U.style = 0) (hs : s = ⟨U.shape, none⟩) (f : l.headD U.first = U.first) (g : HasBase C U ι 0) (t : HasTables C U ι 200 0 1 Q) :
    Judges C R Q s ((S).twice (U.consts C.toParams R l U.head hs')) :=
  let ⟨⟨_, a, a'⟩, _, st, e⟩ := g
  let ⟨_, c, c'⟩ := t
  twice_real h.1.of hs h.2 st e a c ((h.1.of (l := l) (b := U.head) (hs' := hs')).describes a fun m hm => (congrArg (fun x => ι (x + m)) f).trans (a' m hm)) ((h.1.of (l := l) (b := U.head) (hs' := hs')).describes c c')

theorem verify_once (h : U.Pair once C R) (hs : s = ⟨U.shape, once.shape⟩) (f : l.headD U.first = U.first) {x y : C.F} (hQ : IsAff Q x y) (g : HasTables C U ι U.first 0 1 C.G) :
    Judges C R Q s ((S).once (U.consts C.toParams R l U.head hs') (once.consts C.toParams R [] 0 []) [x.val] [y.val]) :=
  let ⟨_, a, a'⟩ := g
  once_real h.1.of h.2.1.of hs h.2.2.2 h.2.2.1 hQ a ((h.1.of (l := l) (b := U.head) (hs' := hs')).describes a fun m hm => (congrArg (fun x => ι (x + m)) f).trans (a' m hm))

theorem made_spec {secret E} {P : C.Point} {g t} (st : Starts E P g) (ht : Tables U.shape E P t) (len : t.length = U.shape.count) : IsComb C U secret E P (made (U.consts C.toParams R l b hs') secret g t) := by
  refine ⟨rfl, by simp [made, len], by simp [made, len], ⟨g, st, rfl⟩, t, ht, fun m hm => ?_⟩
  simp [made, add_comm 3, Use.consts, Consts.len, Use.len, List.getD_eq_getElem?_getD, hm, len]

theorem cast_ne {a : ℕ} (h0 : 0 < a) (h1 : a < C.p) : (a : C.F) ≠ 0 := fun e => absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff _ _).1 e)) h1.not_ge

theorem kept_comb (h : U.Ok C R) (secret) {z : Option ℕ} (hz : ∀ a ∈ z, 0 < a ∧ a < C.p) {P : C.Point} {x y : C.F} (hP : IsAff P x y) :
    ∃ v, ((S).combOf (U.consts C.toParams R l b hs') secret (z.map ([·])) [x.val] [y.val]).Holds D v ∧ IsComb C U secret (z.getD 1 : ℕ) P v := by
  have r := comb_real (R := R) (Q := Q) (s := s) (ι := ι) (h.of (l := l) (b := b) (hs' := hs')) x.val y.val secret fun a ha => (hz a ha).2
  obtain ⟨u, v, w⟩ := kept_spec h.1 hP (a := z.map Nat.cast) (by cases z <;> simp; exact cast_ne (hz _ rfl).1 (hz _ rfl).2)
  simp only [ZMod.natCast_zmod_val] at r
  rw [show (z.map Nat.cast).getD (1 : C.F) = (z.getD 1 : ℕ) by cases z <;> simp] at u v
  exact ⟨_, r, made_spec u v w⟩

theorem key_comb (h : U.Ok C R) (secret) {z : Option ℕ} (hz : ∀ a ∈ z, 0 < a ∧ a < C.p) {P : C.Point} (hP : P ≠ 0) (e6 : ι 6 = bytes (C.encodeU P)) :
    ∃ v, ((S).comb (U.consts C.toParams R l b hs') secret (z.map ([·]))).Holds D v ∧ IsComb C U secret (z.getD 1 : ℕ) P v := by
  obtain ⟨x, y, i⟩ := exists_isAff hP
  refine (kept_comb (Q := Q) (s := s) (ι := ι) (l := l) (b := b) (hs' := hs') h secret hz i).imp fun v r => ⟨?_, r.2⟩
  rw [Sig.comb, show (S).inp 6 = _ from e6]
  exact decoded_point h.of hP fun _ _ j => (i.unique j).1 ▸ (i.unique j).2 ▸ r.1

theorem pointOf_eq {P : C.Point} (h : P ≠ 0) : pointOf C (C.encodeU P) = P := by
  have e : ∃ P' ≠ 0, C.encodeU P = C.encodeU P' := ⟨P, h, rfl⟩
  rw [pointOf, dif_pos e]; exact (C.encodeU_injective e.choose_spec.2).symm
theorem pointOf_spec {q : Bytes} (h : pointOf C q ≠ 0) : q = C.encodeU (pointOf C q) := by
  by_cases e : ∃ P ≠ 0, q = C.encodeU P
  · obtain ⟨P, h0, rfl⟩ := e; rw [pointOf_eq h0]
  · exact absurd (dif_neg e) h

theorem verifyKept_real (h : U.Ok C R ∧ U.style = 0) (hs : s = ⟨U.shape, none⟩) (f : l.headD U.first = U.first) (g : HasBase C U ι 0) (t : HasTables C U ι 200 0 1 Q)
    (hl : ∀ x ∈ (U.consts C.toParams R l U.head hs').lengths, (ι x.1)[1]? = some x.2) {digest sig : Bytes} (e0 : ι 0 = bytes digest) (e1 : ι 1 = bytes sig) (e6 : ι 6 = bytes (C.encodeU Q)) (short : digest.length ≤ 128) :
    ((S).verifyKept (U.consts C.toParams R l U.head hs')).Holds D [[if digest ≠ [] ∧ sig.length = 2 * C.bytes ∧ Valid C Q digest sig then 1 else 0]] := by
  simpa only [true_and, Sig.verifyKept] using verify_real h.1.of h.1.ne (good := True) (fun _ _ _ _ _ y => y trivial _ (verify_kept h hs f g t)) (fun _ => rfl) hl e0 e1 e6 short

theorem verifyOnce_real (h : U.Pair once C R) (hs : s = ⟨U.shape, once.shape⟩) (f : l.headD U.first = U.first) (g : HasTables C U ι U.first 0 1 C.G)
    (hl : ∀ x ∈ (U.consts C.toParams R l U.head hs').lengths, (ι x.1)[1]? = some x.2) {q digest sig : Bytes} (hQ : Q = pointOf C q) (e0 : ι 0 = bytes digest) (e1 : ι 1 = bytes sig) (e6 : ι 6 = bytes q) (short : digest.length ≤ 128) :
    ((S).verifyOnce (U.consts C.toParams R l U.head hs') (once.consts C.toParams R [] 0 [])).Holds D [[if Q ≠ 0 ∧ digest ≠ [] ∧ sig.length = 2 * C.bytes ∧ Valid C Q digest sig then 1 else 0]] := by
  have hq (c : Q ≠ 0) : q = C.encodeU Q := by subst hQ; exact pointOf_spec c
  refine verify_real h.1.of h.1.ne (good := Q ≠ 0) (fun _ _ _ _ n y => ?_) hq hl e0 e1 e6 short
  rw [show (S).inp 6 = _ from e6]
  refine decoded_real h.1.of q (fun P _ _ i e => ?_) fun c => ⟨by simp, (n fun z => c ⟨_, z, hq z⟩).symm⟩
  obtain rfl : Q = P := by rw [hQ, e, pointOf_eq i.ne_zero]
  exact y i.ne_zero _ (verify_once h hs f i g)

theorem seed_real (k : U.Ok C R) {random : Bytes} (lr : random.length = 32) (er : Holding ι 500 random) :
    ∃ a, (0 < a ∧ a < C.p) ∧ (S).f "words.setBytes" (S).seed = [a] ∧ asks C Q s "words.setBytes" (S).seed := by
  have e : (S).seed = [33] :: each' (1 :: random) := by
    have : ((List.range 32).map fun i => (S).inp (500 + i)) = each' random :=
      List.ext_getElem (by simp [each', lr]) fun i _ b => by simpa [each', real] using er i (by simpa [each'] using b)
    simp only [Sig.seed, this]; rfl
  have lt := beNat_lt random
  have v : beNat (1 :: random) = 256 ^ 32 + beNat random := by rw [beNat_cons, lr]; simp
  have big := k.2.2.2.2.1.1
  rw [lr] at lt
  rw [e]
  exact ⟨256 ^ 32 + beNat random, ⟨by omega, by omega⟩, by simp [Sig.f, real, ideal, gives_eq, each', Function.comp_def]; exact v, by simp [each', lr], by simp [each', lr], small (1 :: random)⟩

theorem ecdhOnce_real (k : U.Ok C R ∧ U.shape.count = 1) {P : C.Point} (hP : P ≠ 0) {random : Bytes} (lr : random.length = 32) (er : Holding ι 500 random) (e6 : ι 6 = bytes (C.encodeU P))
    {no key} {d : ℕ} (sb : (S).f "words.setBytes" key = [d]) (ak : asks C Q s "words.setBytes" key) (h0 : 0 < d) (h1 : d < C.n) : ∃ x : C.F, C.EcdhSecret d P x ∧
      ((S).ecdhOnce (U.consts C.toParams R [] U.head []) no key).Holds D ([C.bytes] :: (beBytes C.bytes x.val).map ([·.toNat]) ++ [[0]]) := by
  obtain ⟨x, y, i⟩ := exists_isAff hP
  obtain ⟨a, a1, a2, a3⟩ := seed_real (Q := Q) (s := s) k.1 lr er
  obtain ⟨c1, c2⟩ := seenAs_real (R := R) (Q := Q) (s := s) (ι := ι) (K := U.consts C.toParams R [] U.head []) 1 x.val y.val a1.2
  obtain ⟨E, E0, st, ht⟩ := seen_spec k.1.1 k.2 i (cast_ne a1.1 a1.2)
  simp only [ZMod.natCast_zmod_val] at c1
  obtain ⟨t, H⟩ := k.1.secret (l := []) (b := U.head) (hs' := []) (Q := Q) (s := s) (ι := ((S).given [(U.first, tableOf 1 (U.len 0) ((ops C).seen 3 216 U.shape x y a).2)]).inp) E0
    ⟨_, ht, fun m hm => by obtain rfl : m = 0 := by omega
                           simp [Sig.given]⟩ nofun (g := (_, ((S).seenAs (U.consts C.toParams R [] U.head []) 1 [x.val] [y.val] [a]).2)) st c2
  refine (ecdh_real H hP sb ak h0 h1).imp fun z r => ⟨r.1, RTree.Holds.needing (List.forall_mem_cons.2 ⟨ak, List.forall_mem_singleton.2 a3⟩) ?_⟩
  rw [show (S).inp 6 = _ from e6]
  refine decoded_point k.1.of hP fun _ _ j => ?_
  rw [← (i.unique j).1, ← (i.unique j).2]
  simp only [a2, c1]
  exact r.2

theorem candidate_real {h} {K₁ : Consts} (hc : Hashed C h) (hs : K₁.size = C.bytes) {d digest further n} (lf : further.length = n) (e0 : ι 0 = [Exec.bits2int C.toParams digest % C.n])
    (ex : Holding ι 400 (beBytes C.bytes d)) (ef : Holding ι 500 further) (few : n ≤ 32 := by decide) : ((real C.p (ideal C R Q s) ι).nonce K₁ h n).Holds (ideal C R Q s)
      ([candidate C h d digest further] :: [2] :: [204, 204, 204, 64, 64, 176, 264].flatMap fun n => [n] :: .replicate n [0]) := by
  have l (m) : (Api.sha h m).length = h := by
    rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [Api.sha, Hash.sha384, Hash.sha512, Hash.Sha512.hash, Hash.Sha512.State.bytes]
  have hh : h = hashSize C := by rcases hc with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> simp only [hashSize, q] <;> rfl
  have hm : Api.hmacSha h = Hash.hmac (Api.sha h) 128 := by rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  rw [candidate, hm, ← nonce_eq hc l d digest further]
  exact nonce_real hh hc l hs (Nat.mod_lt _ C.n_prime.pos) (by simp) lf few e0 ex ef

end

theorem reads {D : Ideal} (B : D.Basic C.p) (f : ∀ f, free f → ∀ a, D.pre f a) {main keep out inputs ι Q also} {E : Expected} (N : E.Natural)
    (c : checked files F main keep out inputs E also) (h : ∃ r, (E (real C.p D ι)).Holds D r ∧ Q r) : Reads C files F D main keep out inputs ι Q := by
  obtain ⟨t, e, c, -⟩ := c
  exact ⟨t, e, fun I hI => check_sound B (ways_right c.1 f) hI N c.2.choose_spec h⟩

theorem steady {main keep out inputs E} {l : Tree → Bool} (c : checked files F main keep out inputs E l) : ∃ t, files.Tree F main t ∧ l t :=
  c.imp fun _ c => ⟨c.1, c.2.2⟩


theorem verifies (h : U.Ok C R ∧ U.style = 0) (c : checked files F "verify" U.keep U.keep ([0, 1, 6, 310, 999] ++ U.base ++ U.tables 200) (·.verifyKept (U.consts C.toParams R [U.first, 200] U.head [U.head, 310]))) :
    Verifies C R files F U := fun _ _ _ _ _ short e0 e1 e6 _ g t k =>
  reads basic free_asks (verify_natural _) c ⟨_, verifyKept_real h rfl rfl g t (lengths_of (by simp only [List.forall_mem_cons]; exact ⟨⟨_, _, _, g.1⟩, ⟨_, _, _, t⟩, nofun⟩)
    (by simp only [List.forall_mem_cons]; exact ⟨⟨_, _, g.2⟩, ⟨_, _, k⟩, nofun⟩)) e0 e1 e6 short, rfl⟩
theorem verifiesOnce (h : U.Pair once C R) (c : checked files F "verifyOnce" once.keep once.keep ([0, 1, 6, 999] ++ U.base)
    (·.verifyOnce (U.consts C.toParams R [U.first] U.head [U.head]) (once.consts C.toParams R [] 0 []))) : VerifiesOnce C R files F U once := fun _ _ _ _ short e0 e1 e6 _ g =>
  reads basic free_asks (verifyOnce_natural _ _) c ⟨_, verifyOnce_real h rfl rfl g.1 (lengths_of (List.forall_mem_singleton.2 ⟨_, _, _, g.1⟩) (List.forall_mem_singleton.2 ⟨_, _, g.2⟩)) rfl e0 e1 e6 short, rfl⟩
theorem signs (h : U.Ok C R) (c : checked files F "sign" U.keep U.keep ([0, 1, 2, 999] ++ U.base) (·.sign (U.consts C.toParams R [U.first] U.head [U.head])) (Tree.steady ["modulus.inRange", "|"])) : Signs C R files F U :=
  ⟨steady c, fun _ _ _ _ _ e0 e1 e2 _ he hd hk g => reads basic free_asks (sign_natural _) c
    (let ⟨_, H⟩ := h.held (l := [U.first]) (hs' := [U.head]) one_ne_zero g.1 (by simp) g.2; sign_real H e0 e1 e2 he ⟨hd, hk⟩)⟩
theorem signClears (h : U.Ok C R) (c : checked files F "signClears" U.keep U.wiped ([0, 1, 2, 999] ++ U.base) (·.signClears (U.consts C.toParams R [U.first] U.head [U.head]))) : SignClears C R files F U :=
  fun _ _ d _ e0 e1 e2 _ he hd g => reads basic free_asks (signClears_natural _) c
    (let ⟨_, H⟩ := h.held (l := [U.first]) (hs' := [U.head]) one_ne_zero g.1 (by simp) g.2
     let ⟨_, r, _⟩ := sign_real (key := d / R) H e0 e1 e2 he ⟨hd, (div_mul_cancel₀ _ h.ne).symm⟩; ⟨_, r.then fun _ => cleared, rfl⟩)
theorem shares (h : U.Ok C R) (c : checked files F "ecdhKept" U.keep U.wiped ([0, 310, 999] ++ U.tables 200)
    (fun S => S.ecdhClears (S.ecdh (U.consts C.toParams R [200] 310 [310]) (S.head (U.consts C.toParams R [200] 310 [310])) [S.inp 0])) (Tree.steady ["words.isZero"])) : Shares C R files F U :=
  ⟨steady c, fun _ hP _ hE _ _ e0 _ l h0 h1 t g => reads basic free_asks (ecdh_natural _) c
    (let ⟨_, H⟩ := h.held (l := [200]) (hs' := [310]) hE t (by simp) g
     let ⟨x, hx, r⟩ := ecdh_real H hP (whole_key e0 l).1 (whole_key (R := R) e0 l).2 h0 h1; ⟨_, r.then (· ++ cleared), x, hx, by simp [-List.reduceReplicate]⟩)⟩
theorem sharesOnce (h : U.Ok C R ∧ U.shape.count = 1) (c : checked files F "ecdhOnce" U.keep U.wiped ([0, 6, 999] ++ span 500 32)
    (fun S => S.ecdhClears (S.ecdhOnce (U.consts C.toParams R [] U.head []) .more [S.inp 0])) (Tree.discreet F.layout (0 :: span 500 32) (decoding ++ ["words.isZero"]))) : SharesOnce C R files F U :=
  ⟨steady c, fun _ hP _ _ _ lr e0 e6 _ er l h0 h1 => reads basic free_asks (ecdhOnce_natural _) c
    (let ⟨x, hx, r⟩ := ecdhOnce_real h hP lr er e6 (whole_key e0 l).1 (whole_key (R := R) e0 l).2 h0 h1; ⟨_, r.then (· ++ cleared), x, hx, by simp [-List.reduceReplicate]⟩)⟩
theorem makesPoint (h : U.Ok C R) (c : checked files F "point" U.keep U.wiped (0 :: 999 :: U.base) (·.pointClears (U.consts C.toParams R [U.first] U.head [U.head])) (Tree.steady [])) : MakesPoint C R files F U :=
  ⟨steady c, fun _ _ e0 _ l h0 h1 g => reads basic free_asks (pointClears_natural _) c
    (let ⟨_, H⟩ := h.held (l := [U.first]) (hs' := [U.head]) one_ne_zero g.1 (by simp) g.2
     ⟨_, (point_real H h.2.2.2.2.1.2 (whole_key e0 l).1 (whole_key (R := R) e0 l).2 h0 h1).then (· ++ cleared), rfl⟩)⟩
theorem parses (h : U.Ok C R) (c : checked files F "parse" [] [] [0] (·.parse (U.consts C.toParams R [] U.head []))) : Parses C R files F U :=
  fun _ _ e0 l => reads basic free_asks (parse_natural _) c ⟨_, parse_real h.of e0 l, rfl⟩
theorem makesTables (h : U.Ok C R) {main secret} {blind : Bool}
    (c : checked files F main U.both U.both [6, 7, 999] (fun S => S.comb (U.consts C.toParams R [] U.head []) secret (if blind then some (S.inp 7) else none)) (Tree.discreet F.layout [7] decoding)) :
    MakesTables C R files F U main secret blind := by
  refine ⟨steady c, fun P hP a ι a0 a1 e6 e7 _ => reads basic free_asks (comb_natural _ _ _) c ?_⟩
  show ∃ r, RTree.Holds _ (Sig.comb _ _ _ (if blind then some (ι 7) else none)) r ∧ _
  rw [e7]
  cases blind
  · simpa using key_comb h secret (z := none) nofun hP e6
  · exact key_comb h secret (z := some a) (by simp [a0, a1]) hP e6
theorem sees (h : U.Ok C R ∧ U.shape.count = 1) {main secret} (c : checked files F main U.keep U.keep [6, 7, 999] (·.seenComb (U.consts C.toParams R [] U.head []) secret) (Tree.discreet F.layout [7] decoding)) :
    Sees C R files F U main secret := by
  refine ⟨steady c, fun P hP a ι a0 a1 e6 e7 _ => reads basic free_asks (seenComb_natural _ _) c ?_⟩
  obtain ⟨x, y, i⟩ := exists_isAff hP
  obtain ⟨E, E0, st, ht⟩ := seen_spec h.1.1 h.2 i (cast_ne a0 a1)
  obtain ⟨u, v⟩ := seenAs_real (R := R) (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) (K := U.consts C.toParams R [] U.head []) secret x.val y.val a1
  simp only [ZMod.natCast_zmod_val] at u
  refine ⟨[[U.entry], [4], [_], [_], [_], [_], [1], tableOf secret (U.len 0) _], ?_, E, E0, _, st, rfl, rfl, _, ht, fun m hm => by rw [h.2, Nat.lt_one_iff] at hm; subst hm; rfl⟩
  simp only [Sig.seenComb]
  rw [show Sig.inp _ 6 = _ from e6, show Sig.inp _ 7 = _ from e7]
  refine decoded_point h.1.of hP fun _ _ j => ?_
  rw [← (i.unique j).1, ← (i.unique j).2]
  simp only [u]
  exact ⟨v, rfl⟩
theorem makesNonce {h} (hc : Hashed C h) (c : checked files F "nonce" [] [] ([0, 999] ++ span 400 C.bytes ++ span 500 32) (·.nonce (U.consts C.toParams R [] U.head []) h) (Tree.steady [])) :
    MakesNonce C R files F U h :=
  ⟨steady c, fun _ _ _ _ lf e0 _ ex ef => reads basic free_asks (nonce_natural _ _) c ⟨_, candidate_real hc rfl lf e0 ex ef, rfl⟩⟩

end NistP.GoSmall.Trace
