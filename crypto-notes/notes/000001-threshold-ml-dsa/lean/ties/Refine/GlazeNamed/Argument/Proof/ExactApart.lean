import Refine.GlazeNamed.Argument.Statement.Exact
import Refine.GlazeNamed.Argument.Proof.GameLists
/-! # No stream serves two points of the argument -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust
open Common (Bytes Seed Dig)
open Fips204.Keccak (encodeString leftEncode)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Glaze.Game.Setting} {α β : Type} {r r' : Bytes}

theorem left_cut {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : leftEncode a ++ r = leftEncode b ++ r') : a = b ∧ r = r' := by
  have dl : ∀ n : ℕ, n < 2 ^ 64 → (if n = 0 then [0] else (Nat.digits 256 n).reverse).length < 256 := by
    intro n hn; split
    · simp
    · have := (Nat.digits_length_le_iff (b := 256) (k := 8) (by norm_num) n).2 (by omega); simp; omega
  have val : ∀ n : ℕ, Nat.ofDigits 256 (((if n = 0 then [0] else (Nat.digits 256 n).reverse).map (Fin.ofNat 256)).map Fin.val).reverse = n := by
    intro n; split
    · simp [*]
    · rw [List.map_map, List.map_congr_left (g := id), List.map_id, List.reverse_reverse, Nat.ofDigits_digits]
      intro x hx; simpa using Nat.mod_eq_of_lt (Nat.digits_lt_base (by norm_num) (List.mem_reverse.1 hx))
  simp only [leftEncode, List.map_cons, List.cons_append, List.cons.injEq] at h
  have h1 := congrArg Fin.val h.1
  simp only [Fin.val_ofNat] at h1
  rw [Nat.mod_eq_of_lt (dl _ ha), Nat.mod_eq_of_lt (dl _ hb)] at h1
  obtain ⟨h2, h3⟩ := List.append_inj h.2 (by simpa using h1)
  have := val a; rw [h2, val] at this
  exact ⟨this.symm, h3⟩
theorem enc_cut {a b : Bytes} (ha : a.length < 2 ^ 61) (hb : b.length < 2 ^ 61) (h : encodeString a ++ r = encodeString b ++ r') : a = b ∧ r = r' := by
  rw [encodeString, encodeString, List.append_assoc, List.append_assoc] at h
  obtain ⟨e, h⟩ := left_cut (by omega) (by omega) h
  exact List.append_inj h (by omega)
theorem blocks_same {w : ℕ} {f : α → List β} (len : ∀ a, (f a).length = w) : ∀ {l l' : List α}, l.length = l'.length →
    l.flatMap f = l'.flatMap f → l.map f = l'.map f
  | [], [], _, _ => rfl
  | a :: l, b :: l', n, e => by
    obtain ⟨e1, e2⟩ := List.append_inj (show f a ++ l.flatMap f = f b ++ l'.flatMap f from e) (by rw [len, len])
    rw [List.map_cons, List.map_cons, e1, blocks_same len (Nat.succ.inj n) e2]
theorem le_len (n x : ℕ) : (le n x).length = n := by simp [le]
theorem le_same {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (e : le n a = le n b) : a = b := by
  have := congrArg Rust.number e
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem map_same {f : α → β} {P : α → Prop} (inj : ∀ a b, P a → P b → f a = f b → a = b) : ∀ {l l' : List α}, (∀ a ∈ l, P a) → (∀ a ∈ l', P a) →
    l.map f = l'.map f → l = l'
  | [], [], _, _, _ => rfl
  | a :: l, b :: l', p, p', e => by
    obtain ⟨e1, e2⟩ := List.cons.inj e
    rw [inj a b (p a (.head _)) (p' b (.head _)) e1, map_same inj (fun x m => p x (.tail _ m)) (fun x m => p' x (.tail _ m)) e2]
theorem elements_len (v : List F) : (elements v).length = 8 * v.length := by simp [elements, List.length_flatMap, le_len, Nat.mul_comm]
theorem elements_cut {v v' : List F} (n : v.length = v'.length) (h : elements v ++ r = elements v' ++ r') : v = v' ∧ r = r' := by
  obtain ⟨e, h⟩ := List.append_inj h (by rw [elements_len, elements_len, n])
  have lt (x : F) : x.val < 256 ^ 8 := (ZMod.val_lt x).trans (by norm_num [Moulin.P])
  exact ⟨map_same (P := fun _ => True) (fun a b _ _ e => ZMod.val_injective _ (le_same (lt a) (lt b) e)) (fun _ _ => trivial) (fun _ _ => trivial)
    (blocks_same (fun _ => le_len _ _) n e), h⟩
theorem tagged_cut {t : String} {a b : Bytes} (ha : a.length < 2 ^ 61) (hb : b.length < 2 ^ 61) (h : tagged t a ++ r = tagged t b ++ r') :
    a = b ∧ r = r' := by
  simp only [tagged, strings, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at h
  exact enc_cut ha hb (List.append_cancel_left h)
theorem taggedF_cut {t : String} {a b : List F} (n : a.length = b.length) (h : taggedF t a ++ r = taggedF t b ++ r') : a = b ∧ r = r' := by
  simp only [taggedF, List.append_assoc, n] at h
  exact elements_cut n (List.append_cancel_left (List.append_cancel_left h))
theorem taggedN_cut {t : String} {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : taggedN t a ++ r = taggedN t b ++ r') : a = b ∧ r = r' := by
  simp only [taggedN, List.append_assoc] at h
  exact left_cut ha hb (List.append_cancel_left h)
theorem flat_same' {m n : ℕ} {x y : Fin m → Fin n → α} (e : flat x = flat y) : x = y := funext fun i => funext fun j => by
  have := congrArg (·.getD (i.val * n + j.val) (x i j)) e
  simpa only [flat_getD _ _ _ i.isLt j.isLt] using this
theorem cube_len {k m n : ℕ} (x : Fin k → Fin m → Fin n → α) : (List.ofFn fun i => flat (x i)).flatten.length = k * (m * n) := by
  rw [cube_eq, flat_length]
theorem cube_same {k m n : ℕ} {x y : Fin k → Fin m → Fin n → α} (e : (List.ofFn fun i => flat (x i)).flatten = (List.ofFn fun i => flat (y i)).flatten) :
    x = y := funext fun i => funext fun j => funext fun t => by
  have := congrArg (·.getD ((i.val * m + j.val) * n + t.val) (x i j t)) e
  simpa only [cube_getD _ _ _ _ i.isLt j.isLt t.isLt] using this
theorem listed_same {P : Spot → Prop} {places} (mem : ∀ c : Spot, P c → (c.1.val, c.2.val) ∈ places) {x y : {c // P c} → Score}
    (e : listed x places = listed y places) : x = y := funext fun c => by
  have := List.map_inj_left.1 e _ (mem c.1 c.2)
  simpa only [spot_of, c.2, dif_pos] using this
theorem signed_same {w : ℕ} {l l' : List ℤ} (n : l.length = l'.length) (p : ∀ a ∈ l, 2 * |a| < 256 ^ w) (p' : ∀ a ∈ l', 2 * |a| < 256 ^ w) {M : ℤ}
    (hM : M = 256 ^ w) (e : (l.flatMap fun c => le w (c % M).toNat) = l'.flatMap fun c => le w (c % M).toNat) : l = l' := by
  subst hM
  have pos : (0 : ℤ) < 256 ^ w := by positivity
  have lt (a : ℤ) : (a % 256 ^ w).toNat < 256 ^ w := by
    have := Int.emod_lt_of_pos a pos; have := Int.emod_nonneg a pos.ne'; zify; omega
  refine map_same (fun a b x y e => ?_) p p' (blocks_same (fun _ => le_len _ _) n e)
  have e := le_same (lt a) (lt b) e
  have e : a % 256 ^ w = b % 256 ^ w := by have := Int.emod_nonneg a pos.ne'; have := Int.emod_nonneg b pos.ne'; omega
  obtain ⟨k, hk⟩ := Int.ModEq.dvd e
  have k0 : k = 0 := by
    by_contra c
    have : 256 ^ w ≤ |b - a| := by rw [hk, abs_mul, abs_of_pos pos]; exact le_mul_of_one_le_right pos.le (Int.one_le_abs c)
    have := abs_sub b a
    omega
  rw [k0, mul_zero] at hk; omega

section
variable {K : Naming Γ} (hp : ∀ i, (K.party i).length < 2 ^ 61) (hc : ∀ b, (K.context b).length < 2 ^ 61)
  (hi : ∀ b b' : Name Γ, b.2.2 < 2 ^ 16 → b'.2.2 < 2 ^ 16 → K.context b = K.context b' → b = b')
include hp hc hi
theorem atMix_cut {t t' : Start Γ} {w} (f : FormedStart w t) (f' : FormedStart w t') (h : atMix K t ++ r = atMix K t' ++ r') : t = t' ∧ r = r' := by
  obtain ⟨b, ⟨n, ct, c, O, δ₁, δ₂, lam, o, ℓ, sz⟩, d, x, root, test, later⟩ := t
  obtain ⟨b', ⟨n', ct', c', O', δ₁', δ₂', lam', o', ℓ', sz'⟩, d', x', root', test', later'⟩ := t'
  obtain rfl : sz = sz' := f.2.2.2.2.trans f'.2.2.2.2.symm
  simp only [atMix, statement, inputOf, Shown.size, List.append_assoc] at h
  have small {l : List ℤ} {w} (n : l.length < 2 ^ 20) (g : ℤ → ℕ) (hw : w ≤ 2) : (l.flatMap fun c => le w (g c)).length < 2 ^ 61 := by
    rw [List.length_flatMap, List.map_congr_left fun _ _ => le_len _ _, List.map_const', List.sum_replicate, smul_eq_mul]
    nlinarith
  obtain ⟨-, h⟩ := tagged_cut (hp _) (hp _) (List.append_cancel_left h)
  obtain ⟨e1, h⟩ := tagged_cut (by simp) (by simp) h
  obtain ⟨e2, h⟩ := taggedN_cut f.2.1 f'.2.1 h
  obtain ⟨e3, h⟩ := tagged_cut (small (by rw [List.length_ofFn]; norm_num) _ (by norm_num)) (small (by rw [List.length_ofFn]; norm_num) _ (by norm_num)) h
  obtain ⟨e4, h⟩ := tagged_cut (small (by rw [flat_length]; norm_num) _ le_rfl) (small (by rw [flat_length]; norm_num) _ le_rfl) h
  obtain ⟨e5, h⟩ := tagged_cut (by simp [le_len]) (by simp [le_len]) h
  obtain ⟨e6, h⟩ := taggedF_cut (by simp) (List.append_cancel_left h)
  obtain ⟨e7, h⟩ := taggedF_cut (by simp) h
  obtain ⟨e8, h⟩ := taggedF_cut (by simp) h
  obtain ⟨e9, h⟩ := tagged_cut (hc _) (hc _) (List.append_cancel_left (List.append_cancel_left (List.append_cancel_left h)))
  obtain ⟨e10, h⟩ := tagged_cut (by simp) (by simp) h
  obtain ⟨e11, h⟩ := taggedF_cut (by simp [listed]) h
  obtain ⟨e12, h⟩ := tagged_cut (by simp) (by simp) h
  obtain ⟨e13, h⟩ := taggedF_cut (by rw [flat_length, flat_length]) h
  obtain ⟨e14, h⟩ := taggedF_cut (by simp [listed]) h
  have one (v : Fin 256 → ℤ) (hv : ∀ k, |v k| ≤ 1) : ∀ a ∈ List.ofFn v, 2 * |a| < 256 ^ 1 := List.forall_mem_ofFn_iff.2 fun k => by have := hv k; omega
  have two (v : Fin 257 → Fin 257 → ℤ) (hv : ∀ i j, |v i j| < 2 ^ 15) : ∀ a ∈ flat v, 2 * |a| < 256 ^ 2 := by
    rw [flat_eq]; exact List.forall_mem_ofFn_iff.2 fun k => by have := hv k.divNat k.modNat; omega
  have e3 := signed_same (by rw [List.length_ofFn, List.length_ofFn]) (one _ f.2.2.1) (one _ f'.2.2.1) (by norm_num) e3
  have e4 := signed_same (by rw [flat_length, flat_length]) (two _ f.2.2.2.1) (two _ f'.2.2.2.1) (by norm_num) e4
  have lt (z : ZMod 32) : z.val < 256 ^ 1 := (ZMod.val_lt z).trans (by norm_num)
  obtain ⟨s1, s2⟩ := List.append_inj (show le 1 δ₁.val ++ (le 1 δ₂.val ++ []) = le 1 δ₁'.val ++ (le 1 δ₂'.val ++ []) from e5) (by simp [le_len])
  rw [List.take_of_length_le (by simp [level192]), List.take_of_length_le (by simp [level192])] at e10
  rw [hi b b' f.1 f'.1 e9, List.ofFn_injective e1, show n = n' from e2, show c = c' from List.ofFn_injective e3, show O = O' from flat_same' e4, ZMod.val_injective _ (le_same (lt _) (lt _) s1),
    ZMod.val_injective _ (le_same (lt _) (lt _) (List.append_cancel_right s2)), show lam = lam' from List.ofFn_injective e6,
    show o = o' from List.singleton_inj.1 e7, show ℓ = ℓ' from List.ofFn_injective e8, List.ofFn_injective e10,
    listed_same (fun c => (mem_leaf c).2) e11, List.ofFn_injective e12, show test = test' from flat_same' e13,
    listed_same (fun c => (mem_later c).2) e14]
  exact ⟨rfl, h⟩
omit hp hc hi
theorem rows_cut : ∀ {l l' : List (List F)}, l.map List.length = l'.map List.length → l.flatMap (taggedF "q") ++ r = l'.flatMap (taggedF "q") ++ r' →
    l = l' ∧ r = r'
  | [], [], _, h => ⟨rfl, h⟩
  | a :: l, b :: l', n, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨e, h⟩ := taggedF_cut (List.cons.inj n).1 h
    obtain ⟨e', h⟩ := rows_cut (List.cons.inj n).2 h
    exact ⟨by rw [e, e'], h⟩
def quotients (q : Quotients) : List (List F) := (List.ofFn fun j => List.ofFn (q.1 j)) ++ List.ofFn fun j => List.ofFn (q.2 j)
theorem quotients_cut {q q' : Quotients} (h : (quotients q).flatMap (taggedF "q") ++ r = (quotients q').flatMap (taggedF "q") ++ r') : q = q' ∧ r = r' := by
  obtain ⟨e, h⟩ := rows_cut (by simp only [quotients, List.map_append, List.map_ofFn, Function.comp_def, List.length_ofFn]) h
  obtain ⟨e1, e2⟩ := List.append_inj e (by rw [List.length_ofFn, List.length_ofFn])
  exact ⟨Prod.ext (funext fun j => List.ofFn_injective (congrFun (List.ofFn_injective e1) j))
    (funext fun j => List.ofFn_injective (congrFun (List.ofFn_injective e2) j)), h⟩
/-- Two tags that differ cannot begin one string. -/
theorem tag_ne {t t' : String} (n : label t ≠ label t') (h : encodeString (label t) ++ r = encodeString (label t') ++ r')
    (l : (label t).length < 2 ^ 61 := by decide) (l' : (label t').length < 2 ^ 61 := by decide) : False := n (enc_cut l l' h).1
theorem quotients_head (q : Quotients) : ∃ s, (quotients q).flatMap (taggedF "q") = encodeString (label "q") ++ s :=
  ⟨_, by rw [quotients, List.ofFn_succ, List.cons_append, List.flatMap_cons, taggedF, List.append_assoc, List.append_assoc]⟩
include hp hc hi
theorem streams_apart {z z' : Ora₃ Γ} {y w} (f : Formed w z) (f' : Formed w z') (h : y ∈ streamsOf K z) (h' : y ∈ streamsOf K z') : z = z' := by
  have ch (t : String) : strings [label "challenge", label t] = encodeString (label "challenge") ++ encodeString (label t) := by simp [strings]
  have fin (t q v n) (s : Bytes) : atFinish K t q v n ++ s = atMix K t ++ ((quotients q).flatMap (taggedF "q") ++ (taggedF "evaluations" (flat v.1) ++
      (taggedF "masked evaluations" (List.ofFn fun i => flat (v.2 i)).flatten ++ (taggedN "nonce" n ++ s)))) := by
    simp only [atFinish, atPoints, List.append_assoc]; rfl
  have pts (t q) (s : Bytes) : atPoints K t q ++ s = atMix K t ++ ((quotients q).flatMap (taggedF "q") ++ s) := by
    simp only [atPoints, List.append_assoc]; rfl
  have ev (v : List F) (s : Bytes) : taggedF "evaluations" v ++ s = encodeString (label "evaluations") ++ (leftEncode v.length ++ elements v ++ s) := by
    simp only [taggedF, List.append_assoc]
  have cl (v : Values) : @List.length F (List.ofFn fun i => flat (v.2 i)).flatten = 6 * (4 * 27) := cube_len v.2
  have two {t q v n} (h : y ∈ streamsOf K (.finish t q v n)) : ∃ s, y = ("glaze-proof/transcript", atFinish K t q v n ++ s) := by
    simp only [streamsOf, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨_, rfl⟩
  cases z <;> first | exact f.elim | (obtain rfl := List.mem_singleton.1 h) | (obtain ⟨s, rfl⟩ := two h)
  all_goals cases z' <;> first | exact f'.elim | (replace h' := List.mem_singleton.1 h') | (obtain ⟨s', h'⟩ := two h')
  all_goals
    obtain ⟨l, e⟩ := Prod.mk.inj h'
    clear h'
    first | exact absurd l (by decide) | skip
  · simp only [List.append_assoc] at e
    obtain ⟨e1, e⟩ := enc_cut (hc _) (hc _) e
    obtain ⟨e2, e⟩ := List.append_inj e (by rw [le_len, le_len])
    obtain ⟨e3, e6⟩ := elements_cut (by simp only [List.length_append, flat_length, List.length_ofFn]) e
    obtain ⟨e4, e5⟩ := List.append_inj e3 (by rw [flat_length, flat_length])
    obtain rfl := Fin.ext (le_same (Nat.lt_trans (Fin.isLt _) (by norm_num)) (Nat.lt_trans (Fin.isLt _) (by norm_num)) e2)
    obtain rfl := Prod.ext (flat_same' e4) (List.ofFn_injective e5)
    rw [hi _ _ f f' e1, List.ofFn_injective e6]
  · obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    rw [List.ofFn_injective e1, List.ofFn_injective e2]
  · simp only [List.append_assoc] at e
    obtain ⟨e1, e⟩ := tagged_cut (hc _) (hc _) e
    rw [hi _ _ f f' e1, List.ofFn_injective (tagged_cut (by simp) (by simp) e).1]
  · simp only [List.append_assoc] at e
    obtain ⟨e1, e⟩ := enc_cut (hc _) (hc _) e
    obtain ⟨e2, e⟩ := List.append_inj e (by simp)
    obtain rfl := flat_same' (elements_cut (by rw [flat_length, flat_length]) (congrArg (· ++ []) e)).1
    rw [hi _ _ f f' e1, List.ofFn_injective e2]
  · simp only [List.append_assoc] at e
    obtain ⟨e1, e⟩ := enc_cut (hc _) (hc _) e
    obtain ⟨e2, e⟩ := left_cut (f.2.trans (by norm_num)) (f'.2.trans (by norm_num)) e
    obtain ⟨e3, e⟩ := elements_cut (by simp [listed]) (List.append_cancel_left e)
    have e4 := (enc_cut (by simp) (by simp) (congrArg (· ++ []) e)).1
    rw [hi _ _ f.1 f'.1 e1, e2, listed_same (fun c => (mem_leaf c).2) e3, List.ofFn_injective e4]
  · rw [(atMix_cut hp hc hi f f' e).1]
  · rw [pts, ch] at e
    obtain ⟨s, c⟩ := quotients_head ‹_›
    exact (tag_ne (t' := "q") (by decide) ((atMix_cut hp hc hi f f' e).2.trans (by rw [c, List.append_assoc]))).elim
  · rw [fin, ch] at e
    obtain ⟨s, c⟩ := quotients_head ‹_›
    exact (tag_ne (t' := "q") (by decide) ((atMix_cut hp hc hi f f'.1 e).2.trans (by rw [c, List.append_assoc]))).elim
  · rw [pts, ch "combination"] at e
    obtain ⟨s, c⟩ := quotients_head ‹_›
    exact (tag_ne (t' := "q") (by decide) ((atMix_cut hp hc hi f f' e).2.symm.trans (by rw [c, List.append_assoc]))).elim
  · rw [pts, pts] at e
    obtain ⟨e1, e⟩ := atMix_cut hp hc hi f f' e
    rw [e1, (quotients_cut e).1]
  · rw [pts, fin, ch, ev] at e
    exact (tag_ne (by decide) (quotients_cut (atMix_cut hp hc hi f f'.1 e).2).2).elim
  · rw [fin, ch] at e
    obtain ⟨s, c⟩ := quotients_head ‹_›
    exact (tag_ne (t' := "q") (by decide) ((atMix_cut hp hc hi f.1 f' e).2.symm.trans (by rw [c, List.append_assoc]))).elim
  · rw [pts, fin, ch, ev] at e
    exact (tag_ne (by decide) (quotients_cut (atMix_cut hp hc hi f.1 f' e).2).2.symm).elim
  · rw [fin, fin] at e
    obtain ⟨e1, e⟩ := atMix_cut hp hc hi f.1 f'.1 e
    obtain ⟨e2, e⟩ := quotients_cut e
    obtain ⟨e3, e⟩ := taggedF_cut (by rw [flat_length, flat_length]) e
    obtain ⟨e4, e⟩ := taggedF_cut (by rw [cl, cl]) e
    have val {v v' : Values} (a : flat v.1 = flat v'.1) (b : (List.ofFn fun i => flat (v.2 i)).flatten = (List.ofFn fun i => flat (v'.2 i)).flatten) :
        v = v' := Prod.ext (flat_same' a) (cube_same b)
    rw [e1, e2, (taggedN_cut f.2 f'.2 e).1, val e3 e4]
omit hp hc hi
theorem streams_nodup (z : Ora₃ Γ) : (streamsOf K z).Nodup := by
  cases z <;> first | exact List.nodup_singleton _ | exact List.nodup_nil | skip
  refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩
  have := List.append_cancel_left (Prod.mk.inj (List.mem_singleton.1 h)).2
  revert this; rewrite [strings, strings, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]; decide
end

end Refine.Glaze.Argument
