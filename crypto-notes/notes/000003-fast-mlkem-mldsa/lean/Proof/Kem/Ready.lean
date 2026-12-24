import Proof.Kem.Goals
import Proof.Top.Worlds
/-! # The checker's goals match the contracts of the functions -/
namespace PQ.Kem
open Top Isa.Sym Spec Spec.Kem Math.Dsa Math.Kem
open Spec.Keccak (little)

variable {τ ρ : List Bytes} {T : Target} {P : Params} {L : Layout}

section
variable [Perm]

theorem start_one (x : Bytes) : Ok T [x] (start 1) :=
  Inv.push (τ := []) (S := ⟨0, .nil, [], []⟩) ⟨rfl, nofun, nofun⟩ ⟨rfl, trivial, nofun⟩
theorem start_two (x y : Bytes) : Ok T [x, y] (start 2) := (start_one x).push (x := y) ⟨rfl, trivial, nofun⟩

omit [Perm] in
theorem Sd.first {x : Bytes} {r n} (h : x.length = n) : Sd (x :: r) (atom 0 n) x := .of (Mt.seg (τ := x :: r) (by simp) h) rfl
omit [Perm] in
theorem Sd.second {x y : Bytes} {n} (h : y.length = n) : Sd [x, y] (atom 1 n) y := .of (Mt.seg (τ := [x, y]) (by simp) h) rfl

/-! ## The modulus check -/

omit [Perm] in
theorem recode {B : Bytes} (h : B.length = 384) : byteEncode12 (byteDecode12 B) = B ↔ ∀ v ∈ byteDecode 12 B, v < q := by
  have e : (byteDecode12 B).map (·.val) = (byteDecode 12 B).map (· % q) := by simp [byteDecode12, Function.comp_def]
  have lt : ∀ x ∈ (byteDecode 12 B).map (· % q), x < 2 ^ 12 := fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [byteEncode12, e, byteEncode_eq 12 (by simp) lt]
  constructor
  · intro c v hv
    have j := join_lt lt
    have := congrArg little c
    rw [little_integerToBytes, Nat.mod_eq_of_lt (by simpa using j)] at this
    have d := digits_join lt
    rw [this, List.length_map, length_byteDecode, ← byteDecode_eq] at d
    rw [d] at hv
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hv; exact Nat.mod_lt _ (by decide)
  · intro c
    rw [List.map_congr_left (f := (· % q)) (g := id) fun x hx => Nat.mod_eq_of_lt (c x hx), List.map_id, byteDecode_eq, join_digits,
      Nat.mod_eq_of_lt (by simpa [h] using Math.Dsa.little_lt B), show 32 * 12 = B.length by omega, integerToBytes_little]

omit [Perm] in
theorem flat_eq {f g : Nat → Bytes} : ∀ {k}, (∀ i < k, (f i).length = (g i).length) →
    ((List.range k).flatMap f = (List.range k).flatMap g ↔ ∀ i < k, f i = g i)
  | 0, _ => by simp
  | k + 1, h => by
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have ih := flat_eq (k := k) fun i hi => h i (by omega)
    refine ⟨fun e i hi => ?_, fun e => by rw [ih.2 fun i hi => e i (by omega), e k (by omega)]⟩
    obtain ⟨a, b⟩ := List.append_inj' e (h k (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · exact ih.1 a i c
    · exact b

omit [Perm] in
theorem valid_iff {ek : Bytes} (h : ek.length = ekSize P) : ekValid P ek = true ↔ ∀ i < P.k, ∀ v ∈ byteDecode 12 (piece ek 384 i), v < q := by
  have l : ∀ i < P.k, (piece ek 384 i).length = 384 := fun i hi => by simp [piece, Spec.Kem.slice, h, ekSize]; omega
  have s : Spec.Kem.slice ek 0 (384 * P.k) = (List.range P.k).flatMap (piece ek 384) := by
    rw [Spec.Kem.slice, List.drop_zero, ← flatMap_part 384 P.k ek]
    exact flat_congr fun i _ => by simp [piece, Spec.Kem.slice, part, List.drop_take]
  simp only [ekValid, Bool.and_eq_true, decide_eq_true_eq, s]
  rw [flat_eq fun i hi => by rw [l i hi]; exact length_byteEncode 12 (by simp [byteDecode12])]
  exact ⟨fun c i hi => (recode (l i hi)).1 (c.2 i hi), fun c => ⟨h, fun i hi => (recode (l i hi)).2 (c i hi)⟩⟩

theorem modulus_iff {x ek} (h : Sd τ x ek) (l : ek.length = ekSize P) : (modulus P x).Holds (sem T).sponge τ ↔ ekValid P ek = true := by
  rw [valid_iff l, modulus]
  generalize P.k = k
  induction k with
  | zero => simp [Cond.Holds]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, (Cond.both_ok ..).2, ih, Nat.forall_lt_succ_right]
    exact and_congr_right fun _ => by show (∀ v ∈ byteDecode 12 _, _) ↔ _; rw [(h.part _ _).bytes]; rfl

theorem hash_iff {x y dk} (hx : Sd τ x (H (ekOf P dk))) (hy : Sd τ y (hashOf P dk)) (l : dk.length = dkSize P) :
    (Cond.same x y).Holds (sem T).sponge τ ↔ dkValid P dk = true := by
  simp [Cond.Holds, hx.bytes, hy.bytes, dkValid, l, dkSize]

omit [Perm] in
theorem Sd.hash {x b} (h : Sd τ x b) : Sd τ (Kem.slice x (768 * P.k + 32) 32) (hashOf P b) := h.part _ 32
omit [Perm] in
theorem Sd.seed {x b} (h : Sd τ x b) : Sd τ (seedIn P x) (seedOf P b) := h.part _ 32
omit [Perm] in
theorem Sd.open {x b} (h : Sd τ x b) : Sd τ (Kem.slice x (384 * P.k) (384 * P.k + 64)) (publicPart P b) := by
  have := h.part (384 * P.k) (384 * P.k + 64)
  rwa [show 384 * P.k + (384 * P.k + 64) = 768 * P.k + 64 by omega] at this

omit [Perm] in
theorem Sd.matrix {x b} (h : Sd τ x b) : Hds τ (matrixOf P x) (matrixHashes P b) :=
  Hds.flatMap (fun _ => by
    rw [List.map_eq_flatMap, List.map_eq_flatMap]
    refine Hds.flatMap (fun _ => ?_) _
    exact ⟨⟨Nat.succ_pos _, rfl, rfl, h.append ((Sd.byte _).append (.byte _))⟩, trivial⟩) _
omit [Perm] in
theorem Sd.key {x b} (h : Sd τ x b) : Hds τ (keyOf P x) (keyHashes P b) := ⟨⟨Nat.succ_pos _, rfl, rfl, h.slice 0 _⟩, h.seed.matrix⟩

/-! ## Precomputed keys -/

theorem Met.at : ∀ {w : List Want} {v} (j : Nat) {x}, Met T τ w v → w[j]? = some x → x.Is T τ v[j]!
  | _ :: _, _ :: _, 0, _, h, e => by cases e; exact h.1
  | _ :: _, _ :: _, j + 1, _, h, e => h.2.at j e

theorem Met.last : ∀ {w : List Want} {v}, Met T τ (w ++ [.one]) v → Met T τ w v.dropLast ∧ little v.getLast! = 1
  | [], [_], h => ⟨trivial, h.1⟩
  | _ :: _, [_], h => by cases ‹List Want› <;> exact h.2.elim
  | _ :: _, _ :: _ :: _, h => ⟨⟨h.1, h.2.last.1⟩, by simpa using h.2.last.2⟩

omit [Perm] in
theorem divide {k i j : Nat} (hi : i < k) (hj : j < k) : i * k + j < k * k ∧ (i * k + j) / k = i ∧ (i * k + j) % k = j := by
  have := Nat.mul_le_mul_right k (show i + 1 ≤ k from hi)
  rw [Nat.succ_mul] at this
  exact ⟨by omega, by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj]; rfl, by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩

omit [Perm] in
theorem public_at (M ek h r) (j : Nat) : (publicWants P M ek h ++ r)[j]? =
    if j = 0 then some (.bytes h) else if j - 1 < P.k * P.k then some (.poly (.plain 0 3328) (at' M ((j - 1) % P.k * P.k + (j - 1) / P.k)))
    else if j - 1 - P.k * P.k < P.k then some (.poly (.plain 0 4095) (.decode12 (slice ek (384 * (j - 1 - P.k * P.k)) 384)))
    else r[j - 1 - P.k * P.k - P.k]? := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [publicWants, List.cons_append, List.getElem?_cons_succ, List.getElem?_append, List.length_append, List.length_map, List.length_range,
      Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, List.getElem?_map]
    by_cases a : j < P.k * P.k
    · simp [a, show j < P.k * P.k + P.k by omega]
    · by_cases b : j - P.k * P.k < P.k
      · simp [a, b, show j < P.k * P.k + P.k by omega]
      · simp [a, b, show ¬j < P.k * P.k + P.k by omega, Nat.sub_sub]

theorem public_ok {M A x ek h r v} (hM : Matrix τ P.k M A) (e : Expands P.k (seedOf P ek) A) (hx : Sd τ x ek) (hh : Sd τ h (H ek))
    (l : ek.length = ekSize P) (m : Met L.T τ (publicWants P M x h ++ r) v) : PreparedEk L P ek v := by
  refine ⟨l, hh.bytes ▸ m.at 0 (public_at ..), A, e, fun i hi j hj => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := divide hi hj
    have := m.at (1 + (i * P.k + j)) (by rw [public_at, ite_eq_right (by omega), Nat.add_sub_cancel_left, ite_eq_left a, b, c])
    rwa [Want.Is, (hM j hj i hi).2] at this
  · have := m.at (1 + P.k * P.k + i) (by
      rw [public_at, ite_eq_right (by omega), ite_eq_right (by omega), show 1 + P.k * P.k + i - 1 - P.k * P.k = i by omega, ite_eq_left hi])
    rwa [Want.Is, (Is.decode (hx.part _ _)).2] at this

theorem length_ekOf {dk : Bytes} (h : dkValid P dk = true) : (ekOf P dk).length = ekSize P := by
  simp only [dkValid, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [ekOf, Spec.Kem.slice, h.1, ekSize]; omega

theorem private_ok {M A x dk h v} (hM : Matrix τ P.k M A) (e : Expands P.k (seedOf P (ekOf P dk)) A) (hx : Sd τ x dk)
    (hh : Sd τ h (H (ekOf P dk))) (ok : dkValid P dk = true) (m : Met L.T τ (privateWants P L M x h) v) : PreparedDk L P dk v := by
  refine ⟨ok, public_ok hM e hx.ek hh (length_ekOf ok) m, ?_, fun i hi => ?_⟩
  · have := m.at (1 + P.k * P.k + P.k) (by
      rw [privateWants, public_at, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show 1 + P.k * P.k + P.k - 1 - P.k * P.k - P.k = 0 by omega]; rfl)
    rwa [Want.Is, (hx.part _ _).bytes] at this
  · have := m.at (2 + P.k * P.k + P.k + i) (x := .poly (secretShape L) (.decode12 (slice x (384 * i) 384))) (by
      rw [privateWants, public_at, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        show 2 + P.k * P.k + P.k + i - 1 - P.k * P.k - P.k = i + 1 by omega]; simp [hi])
    rwa [Want.Is, (Is.decode (hx.part _ _)).2] at this

def Want.Given (T : Target) (τ : List Bytes) : Want → Bytes → Prop
  | .bytes x, b => Sd τ x b
  | .poly s t, b => ∃ f, Kem.Is τ t f ∧ (T.form s).Holds b f
  | .one, _ => True

theorem Want.Given.mono {w : Want} {b} (h : w.Given T τ b) (ρ) : w.Given T (τ ++ ρ) b := by
  cases w
  · exact Sd.mono h ρ
  · exact h.imp fun _ h => ⟨h.1.mono ρ, h.2⟩
  · trivial

theorem grant_ok : ∀ {w : List Want} {s : List Bytes} {τ}, w.length = s.length → (∀ (j : Nat) x, w[j]? = some x → x.Given T τ s[j]!) →
    Makes T (grant (w.zip (s.map (·.length)))) τ (Mts · · s)
  | [], [], _, _, _ => .pure trivial
  | .bytes _ :: _, _ :: _, _, l, h => .bind (grant_ok (by simpa using l) fun j => h (j + 1)) fun ρ _ m => .pure ⟨(Sd.mt (h 0 _ rfl)).mono ρ, m⟩
  | .one :: _, _ :: _, _, l, h => .bind (grant_ok (by simpa using l) fun j => h (j + 1)) fun _ _ m => .pure ⟨Mt.junk rfl, m⟩
  | .poly s t :: r, b :: c, τ, l, h => fun S o => by
    obtain ⟨f, p, q⟩ := h 0 _ rfl
    obtain ⟨ρ, a, m⟩ := Makes.bind (f := fun l => .pure (atom S.n b.length :: l)) (R := (Mts · · (b :: c)))
      (grant_ok (τ := τ ++ [b]) (by simpa using l) fun j x e => (h (j + 1) x e).mono _)
      (fun ρ _ m => .pure ⟨o.n ▸ (Mt.new rfl).mono ρ, m⟩) _ (o.push (entry_ok (x := .holds s t b.length) p.1 ⟨rfl, p.2 ▸ q⟩))
    exact ⟨[b] ++ ρ, List.append_assoc .. ▸ a, List.append_assoc .. ▸ m⟩

theorem public_given {M A x ek h r} {v : List Bytes} (f : 0 < P.k) (hM : Matrix τ P.k M A) (hx : Sd τ x ek) (hh : Sd τ h (H ek)) (h0 : v[0]! = H ek)
    (hA : ∀ i < P.k, ∀ j < P.k, (L.T.form (.plain 0 3328)).Holds v[1 + (i * P.k + j)]! (A j i))
    (ht : ∀ i < P.k, (L.T.form (.plain 0 4095)).Holds v[1 + P.k * P.k + i]! (byteDecode12 (piece ek 384 i)))
    (hr : ∀ (j : Nat) w, r[j]? = some w → w.Given L.T τ v[1 + P.k * P.k + P.k + j]!) (j : Nat) (w) (e : (publicWants P M x h ++ r)[j]? = some w) :
    w.Given L.T τ v[j]! := by
  rw [public_at] at e
  split at e
  · cases e; subst j; exact h0 ▸ hh
  · split at e
    · cases e
      have a := Nat.div_lt_of_lt_mul ‹_›
      have b := Nat.mod_lt (j - 1) f
      have := hA _ a _ b
      rw [Nat.mul_comm, Nat.div_add_mod, show 1 + (j - 1) = j by omega] at this
      exact ⟨_, hM _ b _ a, this⟩
    · split at e
      · cases e
        have := ht _ ‹_›
        rw [show 1 + P.k * P.k + (j - 1 - P.k * P.k) = j by omega] at this
        exact ⟨_, .decode (hx.part _ _), this⟩
      · have := hr _ _ e
        rwa [show 1 + P.k * P.k + P.k + (j - 1 - P.k * P.k - P.k) = j by omega] at this

/-! ## The eight functions -/

attribute [local irreducible] Make.bind

theorem Makes.ready {m : Make Goal} {S ins seen hs post fails} (o : Ok T τ S)
    (h : Makes T m τ fun τ g => Mts τ g.names ins ∧ Sds τ g.shown seen ∧ Hds τ g.hashed hs ∧ ∀ ρ,
      (g.valid.Holds (sem T).sponge (τ ++ ρ) → ∀ v, Met T (τ ++ ρ) g.wants v → post v) ∧ (¬g.valid.Holds (sem T).sponge (τ ++ ρ) → fails)) :
    Ready T (m S) ins seen hs post fails := let ⟨_, a, b⟩ := h S o; ⟨_, a, b⟩

def Fits (T : Target) (g : Goal × State) (μ : Meaning) : Prop :=
  ∀ i, i.map (·.length) = μ.sig.inSizes → μ.pre i → ∃ hs, μ.hashes (μ.seen i) = some hs ∧ Ready T g i (μ.seen i) hs (μ.post i) (μ.fails i)

theorem keygen_fits (f : Fine P) : Fits T (keygenGoal P) (keygen P) := fun i l₀ ⟨A, e⟩ => by
  unfold keygenGoal
  obtain ⟨s, rfl, l⟩ := one_out (n := 64) l₀
  refine ⟨_, rfl, ?_⟩
  refine Makes.ready (start_one s) (.bind (keyPair_ok f (.first l) l e) fun ρ x h =>
    .pure ⟨⟨(Sd.first l).mt, trivial⟩, ⟨h.2.2.2, trivial⟩, h.2.2.2.matrix, fun ρ' => ⟨fun _ v m => ?_, fun c => c trivial⟩⟩)
  exact ⟨A, e, Prod.ext ((m.at 0 rfl).trans (h.1.mono ρ').bytes) ((m.at 1 rfl).trans (h.2.1.mono ρ').bytes)⟩

omit [Perm] in
theorem length_flat {f : Nat → Bytes} {n : Nat} : ∀ {k}, (∀ i < k, (f i).length = n) → ((List.range k).flatMap f).length = n * k
  | 0, _ => rfl
  | k + 1, h => by rw [List.range_succ, List.flatMap_append, List.length_append, length_flat fun i hi => h i (by omega), Nat.mul_succ]; simp [h k]

theorem made_key (A d z) : let x := keyGenWith P A d z
    z.length = 32 → ekOf P x.2 = x.1 ∧ hashOf P x.2 = H x.1 ∧ dkValid P x.2 = true ∧ seedOf P x.1 = (seeds P d).1 := by
  intro x hz
  obtain ⟨a, b, e, la, lb⟩ : ∃ a b, pkeKeyGen P A d = (a ++ (seeds P d).1, b) ∧ a.length = 384 * P.k ∧ b.length = 384 * P.k := by
    refine ⟨_, _, rfl, ?_, ?_⟩ <;> rw [List.flatMap_map] <;> refine length_flat fun i hi => length_byteEncode 12 ?_
    · rw [List.length_map, range_at _ hi, length_add (length_dot ..) (length_ntt (length_noise ..))]
    · rw [List.length_map, length_ntt (length_noise ..)]
  have lr : (seeds P d).1.length = 32 := by simp [seeds, G, sha3, take]
  have lh : ∀ m, (H m).length = 32 := fun m => by simp [H, sha3, take]
  have hx : x = (a ++ (seeds P d).1, b ++ (a ++ (seeds P d).1) ++ H (a ++ (seeds P d).1) ++ z) := by simp only [x, keyGenWith, e]
  have e1 : ekOf P x.2 = x.1 := by
    rw [hx, ekOf, Spec.Kem.slice, List.append_assoc, List.take_left' (by simp; omega), List.drop_left' lb]
  have e2 : hashOf P x.2 = H x.1 := by
    rw [hx, hashOf, Spec.Kem.slice, List.take_left' (by simp [lh]; omega), List.drop_left' (by simp; omega)]
  refine ⟨e1, e2, by simp only [dkValid, e1, e2, decide_true, Bool.and_true]; simp [hx, lh]; omega, ?_⟩
  rw [hx, seedOf, Spec.Kem.slice, List.take_of_length_le (by simp; omega), List.drop_left' la]

theorem keygenPrepared_fits (f : Fine P) : Fits L.T (keygenPreparedGoal P L) (keygenPrepared P (keys L)) := fun i l₀ ⟨A, e⟩ => by
  unfold keygenPreparedGoal
  obtain ⟨s, rfl, l⟩ := one_out (n := 64) l₀
  refine ⟨_, rfl, ?_⟩
  refine Makes.ready (start_one s) (.bind (keyPair_ok f (.first l) l e) fun ρ x h =>
    .pure ⟨⟨(Sd.first l).mt, trivial⟩, ⟨h.2.2.2, trivial⟩, h.2.2.2.matrix, fun ρ' => ⟨fun _ v m => ?_, fun c => c trivial⟩⟩)
  obtain ⟨e1, e2, e3, e4⟩ := made_key (P := P) A (s.take 32) (s.drop 32) (by simp [l])
  match v, m with
  | o :: v, m =>
    exact ⟨(keyGenWith P A (s.take 32) (s.drop 32)).2, ⟨A, e, Prod.ext (m.1.trans (h.1.mono ρ').bytes) rfl⟩,
      private_ok (h.2.2.1.mono ρ') (by rw [e1, e4]; exact e) (h.2.1.mono ρ') (by rw [e1, ← e2]; exact (h.2.1.mono ρ').hash) e3 m.2⟩

theorem encaps_fits (f : Fine P) : Fits T (encapsGoal P) (encaps P) := fun i l₀ ⟨A, e⟩ => by
  unfold encapsGoal
  dsimp only
  obtain ⟨ek, m, rfl, l, lm⟩ := two_outs (n := ekSize P) (m := 32) l₀
  have x := Sd.first (r := [m]) l
  have y := Sd.second (x := ek) lm
  refine ⟨_, rfl, ?_⟩
  refine Makes.ready (start_two ek m) (.bind (matrix_ok f.1 x.seed e) fun ρ₁ M hM => .bind (h_ok (x.mono _)) fun ρ₂ h hh =>
    .bind (encapsulate_ok f (Matrix.mono hM _) ((x.mono _).mono _) ((y.mono _).mono _) hh) fun ρ₃ c hc => ?_)
  have x' := ((x.mono ρ₁).mono ρ₂).mono ρ₃
  refine .pure ⟨⟨x'.mt, (((y.mono _).mono _).mono _).mt, trivial⟩, ⟨x', trivial⟩, x'.seed.matrix, fun ρ => ⟨fun ok v k => ?_, mt (modulus_iff (x'.mono ρ) l).2⟩⟩
  exact ⟨(modulus_iff (x'.mono ρ) l).1 ok, k.at 2 rfl, A, e,
    Prod.ext ((k.at 1 rfl).trans (hc.1.mono ρ).bytes) ((k.at 0 rfl).trans (hc.2.mono ρ).bytes)⟩

theorem decaps_fits (f : Fine P) : Fits T (decapsGoal P) (decaps P) := fun i l₀ ⟨A, e⟩ => by
  unfold decapsGoal
  dsimp only
  obtain ⟨c, dk, rfl, lc, l⟩ := two_outs (n := ctSize P) (m := dkSize P) l₀
  have x := Sd.first (r := [dk]) lc
  have y := Sd.second (x := c) l
  refine ⟨_, rfl, ?_⟩
  refine Makes.ready (start_two c dk) (.bind (matrix_ok f.1 y.ek.seed e) fun ρ₁ M hM => .bind (h_ok ((y.ek (P := P)).mono _)) fun ρ₂ h hh =>
    .bind (decapsulate_ok f (Matrix.mono hM _) ((y.mono _).mono _) ((x.mono _).mono _) ((y.hash.mono _).mono _)) fun ρ₃ k hk => ?_)
  have x' := ((x.mono ρ₁).mono ρ₂).mono ρ₃
  have y' := ((y.mono ρ₁).mono ρ₂).mono ρ₃
  have v := fun ρ => hash_iff (T := T) ((hh.mono ρ₃).mono ρ) (y'.hash.mono ρ) l
  exact .pure ⟨⟨x'.mt, y'.mt, trivial⟩, ⟨x', y'.open, trivial⟩, y'.open.key, fun ρ => ⟨fun ok o m =>
    ⟨(v ρ).1 ok, m.at 1 rfl, A, e, (m.at 0 rfl).trans (hk.mono ρ).bytes⟩, mt (v ρ).2⟩⟩

theorem prepareEk_fits (f : Fine P) : Fits L.T (prepareEkGoal P) (prepareEk P (keys L)) := fun i l₀ ⟨A, e⟩ => by
  unfold prepareEkGoal
  dsimp only
  obtain ⟨ek, rfl, l⟩ := one_out (n := ekSize P) l₀
  have x := Sd.first (r := []) l
  refine ⟨_, rfl, ?_⟩
  refine Makes.ready (start_one ek) (.bind (matrix_ok f.1 x.seed e) fun ρ₁ M hM => .bind (h_ok (x.mono _)) fun ρ₂ h hh => ?_)
  have x' := (x.mono ρ₁).mono ρ₂
  refine .pure ⟨⟨x'.mt, trivial⟩, ⟨x', trivial⟩, x'.seed.matrix, fun ρ => ⟨fun ok v k => ?_, mt (modulus_iff (x'.mono ρ) l).2⟩⟩
  exact ⟨(modulus_iff (x'.mono ρ) l).1 ok, k.last.2,
    public_ok (r := []) ((Matrix.mono hM _).mono _) e (x'.mono _) (hh.mono _) l (by simpa using k.last.1)⟩

theorem prepareDk_fits (f : Fine P) : Fits L.T (prepareDkGoal P L) (prepareDk P (keys L)) := fun i l₀ ⟨A, e⟩ => by
  unfold prepareDkGoal
  dsimp only
  obtain ⟨dk, rfl, l⟩ := one_out (n := dkSize P) l₀
  have x := Sd.first (r := []) l
  refine ⟨_, rfl, ?_⟩
  refine Makes.ready (start_one dk) (.bind (matrix_ok f.1 x.ek.seed e) fun ρ₁ M hM => .bind (h_ok ((x.ek (P := P)).mono _)) fun ρ₂ h hh => ?_)
  have x' := (x.mono ρ₁).mono ρ₂
  have v := fun ρ => hash_iff (T := L.T) (hh.mono ρ) (x'.hash.mono ρ) l
  exact .pure ⟨⟨x'.mt, trivial⟩, ⟨x'.open, trivial⟩, x'.open.key, fun ρ => ⟨fun ok o k => ⟨(v ρ).1 ok, k.last.2,
    private_ok ((Matrix.mono hM _).mono _) e (x'.mono _) (hh.mono _) ((v ρ).1 ok) k.last.1⟩, mt (v ρ).2⟩⟩

theorem encapsPrepared_ready (f : Fine P) {s m ek} (ls : s.map (·.length) = sizes (publicSpans P)) (lm : m.length = 32)
    (k : PreparedEk L P ek s) : Ready L.T (encapsPreparedGoal P) (s ++ [m]) [] [] (fun o => Encaps P ek m o[1]! o[0]!) False := by
  unfold encapsPreparedGoal
  dsimp only
  obtain ⟨l, h0, A, e, hA, ht⟩ := k
  have x := Sd.first (r := [m]) l
  have y := Sd.second (x := ek) lm
  have n : s.length = 1 + P.k * P.k + P.k := by
    have := congrArg List.length ls; simp [sizes, publicSpans] at this; omega
  refine Makes.ready (start_two ek m) (.bind (matrix_ok f.1 x.seed e) fun ρ₁ M hM => .bind (h_ok (x.mono _)) fun ρ₂ h hh =>
    .bind (ls ▸ grant_ok (w := publicWants P M (atom 0 (ekSize P)) h) (by simp [publicWants, n]; omega) fun j w c =>
      public_given (r := []) f.1 (Matrix.mono hM _) ((x.mono _).mono _) hh h0 hA ht nofun j w (by simpa using c)) fun ρ₃ t ht =>
    .bind (encapsulate_ok f ((Matrix.mono hM _).mono _) (((x.mono _).mono _).mono _) (((y.mono _).mono _).mono _) (hh.mono _)) fun ρ₄ c hc =>
    .pure ⟨(ht.mono _).append ⟨((((y.mono _).mono _).mono _).mono _).mt, trivial⟩, trivial, trivial, fun ρ => ⟨fun _ v k => ?_, fun c => c trivial⟩⟩)
  exact ⟨A, e, Prod.ext ((k.at 1 rfl).trans (hc.1.mono ρ).bytes) ((k.at 0 rfl).trans (hc.2.mono ρ).bytes)⟩

theorem decapsPrepared_ready (f : Fine P) {s c dk} (ls : s.map (·.length) = sizes (privateSpans L P)) (lc : c.length = ctSize P)
    (k : PreparedDk L P dk s) : Ready L.T (decapsPreparedGoal P L) (c :: s) [c] [] (fun o => Decaps P dk c o[0]!) False := by
  unfold decapsPreparedGoal
  dsimp only
  obtain ⟨ok, ⟨_, h0, A, e, hA, ht⟩, hz, hs⟩ := k
  simp only [dkValid, Bool.and_eq_true, decide_eq_true_eq] at ok
  have x := Sd.first (r := [dk]) lc
  have y := Sd.second (x := c) (n := dkSize P) ok.1
  have n : s.length = 2 + P.k * P.k + P.k + P.k := by
    have := congrArg List.length ls; simp [sizes, privateSpans, publicSpans] at this; omega
  refine Makes.ready (start_two c dk) (.bind (matrix_ok f.1 y.ek.seed e) fun ρ₁ M hM => .bind (h_ok ((y.ek (P := P)).mono _)) fun ρ₂ h hh =>
    .bind (ls ▸ grant_ok (w := privateWants P L M (atom 1 (dkSize P)) h) (by simp [privateWants, publicWants, n]; omega) fun j w u =>
      public_given f.1 (Matrix.mono hM _) (((y.ek (P := P)).mono _).mono _) hh h0 hA ht (fun j w u => ?_) j w u) fun ρ₃ t ht =>
    .bind (decapsulate_ok f ((Matrix.mono hM _).mono _) (((y.mono _).mono _).mono _) (((x.mono _).mono _).mono _) (ok.2 ▸ hh.mono _)) fun ρ₄ k hk =>
    .pure ⟨⟨((((x.mono _).mono _).mono _).mono _).mt, ht.mono _⟩, ⟨(((x.mono _).mono _).mono _).mono _, trivial⟩, trivial,
      fun ρ => ⟨fun _ v m => ⟨A, e, (m.at 0 rfl).trans (hk.mono ρ).bytes⟩, fun c => c trivial⟩⟩)
  cases j with
  | zero => cases u; exact hz ▸ ((y.mono _).mono _).part _ 32
  | succ j =>
    simp only [List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at u
    obtain ⟨i, hi, rfl⟩ := u
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    simp only [List.length_range, List.getElem_range] at lt ⊢
    exact ⟨_, .decode (((y.mono _).mono _).part _ _), by rw [show 1 + P.k * P.k + P.k + (j + 1) = 2 + P.k * P.k + P.k + j by omega]; exact hs j lt⟩

end

/-! ## Consequences of a successful check -/

variable {table : List Nat → Option Call} {M : Perm → List Nat → Meaning} {sig : List Nat → Sig} {t : Tree} {g : Goal × State} {μ : Perm → Meaning} {g0 : Sig}
  (hM : ∀ tag c, table tag = some c → ∃ s, ∀ π : Perm, M π tag = c.meaning T s) (hs : ∀ π tag, (M π tag).sig.params = (sig tag).params)
  (same : ∀ π, (μ π).sig = g0)
include hM hs same

theorem settled_of (v : verdict T table sig t g = true) (r : ∀ (π : Perm) i, i.map (·.length) = (μ π).sig.inSizes → (μ π).pre i →
    (∃ l post fails, (μ π).hashes ((μ π).seen i) = some l ∧ Ready T g i ((μ π).seen i) l post fails) ∧
      Good (M π) t i fun c o => if c = 0 then (μ π).post i o else (μ π).fails i) : Settles M t μ g0 := by
  obtain ⟨ω, h⟩ := calm_of hM hs v (fun π i => i.map (·.length) = (μ π).sig.inSizes ∧ (μ π).pre i) (fun π i => sight μ π ((μ π).seen i)) fun π i c =>
    let ⟨l, a, b, e, k⟩ := (r π i c.1 c.2).1; ⟨l, a, b, by simp only [sight, Meaning.view, e, Option.elim], k⟩
  exact ⟨ω, fun π i l p => by cases same π; exact h π i _ ⟨l, p⟩ (r π i l p).2⟩

theorem settled (v : verdict T table sig t g = true) (f : ∀ π : Perm, Fits T g (μ π)) : Settles M t μ g0 :=
  settled_of hM hs same v fun π i l p => let ⟨_, e, k⟩ := f π i l p
    ⟨⟨_, _, _, e, k⟩, good_of (fun t c e => (hM t c e).imp fun _ h => h π) v k⟩

/-- For functions on a precomputed key, whichever key it was computed from. -/
theorem settled_all (v : verdict T table sig t g = true) (K : Perm → Bytes → List Bytes → Prop) (Q : Perm → Bytes → List Bytes → List Bytes → Prop)
    (none : ∀ π s, (μ π).hashes s = some []) (pre : ∀ π i, (μ π).pre i → ∃ k, K π k i) (post : ∀ π i o, (∀ k, K π k i → Q π k i o) → (μ π).post i o)
    (f : ∀ (π : Perm) i k, i.map (·.length) = (μ π).sig.inSizes → K π k i → Ready T g i ((μ π).seen i) [] (Q π k i) False) : Settles M t μ g0 := by
  refine settled_of hM hs same v fun π i l p => ?_
  obtain ⟨k, x⟩ := pre π i p
  refine ⟨⟨_, _, _, none _ _, f π i k l x⟩, (Good.all t (α := {k // K π k i}) ⟨k, x⟩ fun a =>
    good_of (fun t c e => (hM t c e).imp fun _ h => h π) v (f π i a.1 l a.2)).mono fun c o y => ?_⟩
  split <;> rename_i z <;> simp only [z, ite_true, ite_false] at y
  · exact post π i o fun k x => y ⟨k, x⟩
  · exact (y ⟨k, x⟩).elim

end PQ.Kem
