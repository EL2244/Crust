import NistP.GoSmall.Trace.End
/-! # What the expected tree of the nonce gives -/
namespace NistP.GoSmall.Trace
variable {C : Curve} {R : C.S} {Q : C.Point} {s : Sums} {K : Consts} {ι : ℕ → List ℕ}
local notation "S" => real C.p (ideal C R Q s) ι

def each' (b : Bytes) : List (List ℕ) := b.map ([·.toNat])
def fed (m : Bytes) : List ℕ := 3 :: 3 :: m.map (·.toNat)
def saved (C : Curve) (m : Bytes) : List (List ℕ) := (List.range 204).map (savedByte C (m.map (·.toNat)))
def Met (C : Curve) (Q : C.Point) (s : Sums) (l : Sig.Needs (List ℕ)) : Prop := ∀ x ∈ l, asks C Q s x.1 x.2

theorem small (b : Bytes) : ∀ x ∈ each' b, ∃ n < 256, x = [n] := by
  intro x hx; obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact ⟨_, y.toNat_lt, rfl⟩
theorem met_append {a b} : Met C Q s (a ++ b) ↔ Met C Q s a ∧ Met C Q s b := List.forall_mem_append
theorem write_real (m b : Bytes) : ((S).write (fed m) (each' b)).1 = fed (m ++ b) ∧ Met C Q s ((S).write (fed m) (each' b)).2 :=
  ⟨by simp [Sig.write, Sig.f, real, ideal, gives_eq, fed, each', Function.comp_def], by
    simp only [Met, Sig.write, List.forall_mem_cons, asks_eq]; exact ⟨⟨rfl, rfl, small b⟩, by simp⟩⟩
theorem save_real (m : Bytes) : ((S).save (fed m)).1 = saved C m ∧ Met C Q s ((S).save (fed m)).2 :=
  ⟨List.map_congr_left fun j hj => by simp [real, ideal, gives_eq, fed, List.getD_eq_getElem?_getD, List.mem_range.1 hj], by simp [Met, Sig.save, asks_eq, fed, real]⟩
theorem load_real (m : Bytes) : ((S).load (saved C m)).1 = fed m ∧ Met C Q s ((S).load (saved C m)).2 :=
  ⟨rfl, by simp only [Met, Sig.load, List.forall_mem_cons, asks_eq]; exact ⟨⟨rfl, _, rfl⟩, by simp⟩⟩
theorem finish_real {h} (hc : C.toParams = params384 ∧ h = 48 ∨ C.toParams = params521 ∧ h = 64) (p m : Bytes) {n} (hn : p.length = n) (short : n + m.length < 8192) :
    ((S).finish h (saved C p) n (each' m)).1 = each' (Api.sha h (p ++ m)) ∧ Met C Q s ((S).finish h (saved C p) n (each' m)).2 := by
  have be (x) (hx : x < 65536) : beBytes 16 x = zeros 14 ++ [.ofNat (x / 256 % 256), .ofNat (x % 256)] := by
    rw [beBytes, beBytes, show x / 256 / 256 = 0 by omega, beBytes_zero]; simp
  have lm : (each' m).length = m.length := by simp [each']
  obtain ⟨t, ht, e⟩ : ∃ t, p ++ (m ++ t) = Hash.Sha512.pad (p ++ m) ∧ each' m ++ (S).num 128 :: .replicate ((128 - (n + m.length + 17) % 128) % 128 + 14) ((S).num 0) ++
      [(S).num (8 * (n + m.length) / 256 % 256), (S).num (8 * (n + m.length) % 256)] = each' (m ++ t) :=
    ⟨0x80 :: zeros ((128 - (n + m.length + 17) % 128) % 128 + 14) ++ [.ofNat (8 * (n + m.length) / 256 % 256), .ofNat (8 * (n + m.length) % 256)],
      by rw [Hash.Sha512.pad, List.length_append, hn, be _ (by omega)]; simp [zeros, List.replicate_add], by simp [each', real, zeros]⟩
  simp only [Sig.finish, lm, e, load_real, write_real, save_real, met_append, and_self, and_true, ht]
  have id (b : Bytes) : (b.map (·.toNat)).map UInt8.ofNat = b := by simp [Function.comp_def]
  have lb (x : Hash.Sha512.State) : x.bytes.length = 64 := by simp [Hash.Sha512.State.bytes]
  rcases hc with ⟨c, rfl⟩ | ⟨c, rfl⟩
  all_goals
    have cb : C.bits = _ := congrArg Params.bits c
    refine List.ext_getElem (by simp [saved, each', Api.sha, Hash.sha384, Hash.sha512, Hash.Sha512.hash, lb]) fun i a b => ?_
    have a' : i < 64 := by simp [saved] at a; omega
    simp [saved, savedByte, each', Api.sha, Hash.sha384, Hash.sha512, Hash.Sha512.hash, id, cb, params384, params521, show 4 + i < 68 by omega, List.getD_eq_getElem?_getD, lb, a']
theorem pad_real (k : Bytes) (x : UInt8) : ((S).pad (each' k) x.toNat).1 = saved C ((k ++ zeros (128 - k.length)).map (· ^^^ x)) ∧ Met C Q s ((S).pad (each' k) x.toNat).2 := by
  have e : (each' k).map (fun b => (S).f "^" [b, (S).num x.toNat]) ++ .replicate (128 - (each' k).length) ((S).num x.toNat) =
      each' ((k ++ zeros (128 - k.length)).map (· ^^^ x)) := by simp [each', Sig.f, real, ideal, gives_eq, zeros, Function.comp_def]
  have r : (S).f "hashReset" [] = fed [] := rfl
  simp only [Sig.pad, e, r, write_real, save_real, met_append, List.nil_append, and_true, true_and]
  intro y hy
  simp only [each', List.map_map, List.mem_map, Function.comp] at hy
  obtain ⟨b, -, rfl⟩ := hy
  exact ⟨b.toNat_lt, x.toNat_lt⟩
theorem keyed_real (k : Bytes) {n} (hn : k.length + n ≤ 128) : ((S).keyed (each' k)).1 = (saved C (setKey (k ++ zeros n)).1, saved C (setKey (k ++ zeros n)).2) ∧ Met C Q s ((S).keyed (each' k)).2 := by
  have : k ++ zeros n ++ zeros (128 - (k ++ zeros n).length) = k ++ zeros (128 - k.length) := by
    simp only [zeros, List.append_assoc, List.replicate_append_replicate, List.length_append, List.length_replicate]; congr 2; omega
  have a := pad_real (C := C) (R := R) (Q := Q) (s := s) (ι := ι) k 0x36
  have b := pad_real (C := C) (R := R) (Q := Q) (s := s) (ι := ι) k 0x5c
  exact ⟨by rw [setKey, this]; exact Prod.ext a.1 b.1, met_append.2 ⟨a.2, b.2⟩⟩
theorem mac_real {h} (hc : C.toParams = params384 ∧ h = 48 ∨ C.toParams = params521 ∧ h = 64) (l : ∀ m, (Api.sha h m).length = h) (p q a b : Bytes) {n}
    (hn : p.length = n) (hq : q.length = 128) (short : n + (a ++ b).length < 8192) :
    ((S).mac h n (saved C p, saved C q) (each' a) (each' b)).1 = each' (mac (Api.sha h) (p, q) a b) ∧ Met C Q s ((S).mac h n (saved C p, saved C q) (each' a) (each' b)).2 := by
  have i := finish_real (R := R) (Q := Q) (s := s) (ι := ι) hc p (a ++ b) hn short
  have o := finish_real (R := R) (Q := Q) (s := s) (ι := ι) hc q (Api.sha h (p ++ (a ++ b))) hq (by rw [l]; omega)
  simp only [Sig.mac, show each' a ++ each' b = each' (a ++ b) by simp [each'], i, o, met_append, mac, and_self, List.append_assoc]

theorem nonce_real {h} (hh : h = hashSize C) (hc : C.toParams = params384 ∧ h = 48 ∨ C.toParams = params521 ∧ h = 64) (l : ∀ m, (Api.sha h m).length = h)
    (hs : K.size = C.bytes) {x further : Bytes} {e n : ℕ} (he : e < C.n) (lx : x.length = C.bytes) (lf : further.length = n) (few : n ≤ 32) (e0 : ι 0 = [e])
    (ex : ∀ i (hi : i < x.length), ι (400 + i) = [x[i].toNat]) (ef : ∀ i (hi : i < further.length), ι (500 + i) = [further[i].toNat]) :
    ((S).nonce K h n).Holds (ideal C R Q s) ([nonce (Api.sha h) h C.toParams x e further] :: [2] :: [204, 204, 204, 64, 64, 176, 264].flatMap fun n => [n] :: .replicate n [0]) := by
  have x1 : ((List.range K.size).map fun i => (S).inp (400 + i)) = each' x := List.ext_getElem (by simp [each', hs, lx]) fun i a b => by simpa [each', real] using ex i (by simpa [each'] using b)
  have x2 : ((List.range n).map fun i => (S).inp (500 + i)) = each' further := List.ext_getElem (by simp [each', lf]) fun i a b => by simpa [each', real] using ef i (by simpa [each'] using b)
  have x3 : (S).bytes K ((S).inp 0) = each' (beBytes C.bytes e) :=
    List.ext_getElem (by simp [each', hs, Sig.bytes]) fun i a b => by simp [hs, Sig.bytes] at a; simp [each', Sig.bytes, real, ideal, e0, gives_eq, hs, List.getD_eq_getElem?_getD, a]
  have app (a b : Bytes) : each' a ++ each' b = each' (a ++ b) := by simp [each']
  have one : List.replicate h ((S).num 1) = each' (.replicate h 1) := by simp [each', real]
  have c0 (a b : Bytes) : (S).num 0 :: each' a ++ each' b = each' (0 :: a ++ b) := app (0 :: a) b
  have c1 (a b : Bytes) : (S).num 1 :: each' a ++ each' b = each' (1 :: a ++ b) := app (1 :: a) b
  have h64 : h ≤ 64 := by omega
  have lm (p a b) : (mac (Api.sha h) p a b).length = h := l _
  have kk (k : Bytes) (hk : k.length = h) := keyed_real (C := C) (R := R) (Q := Q) (s := s) (ι := ι) k (n := 64 - h) (by omega)
  have mm (p : Bytes × Bytes) (a b) {n} := mac_real (C := C) (R := R) (Q := Q) (s := s) (ι := ι) hc l p.1 p.2 a b (n := n)
  have lk (k : Bytes) (hk : k.length ≤ 128) : (setKey k).1.length = 128 ∧ (setKey k).2.length = 128 := by simp [setKey]; omega
  have cb : C.bytes ≤ 66 := by rcases hc with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [show C.bytes = C.toParams.bytes from rfl, c] <;> decide
  have a0 : ((S).keyed []).1 = (saved C (setKey (zeros 64)).1, saved C (setKey (zeros 64)).2) ∧ Met C Q s ((S).keyed []).2 := keyed_real [] (n := 64) (by decide)
  have a9 : Met C Q s ((S).write ((S).f "hashReset" []) (.replicate 128 ((S).num 0))).2 := (write_real [] (zeros 128)).2
  have sz : 0 < C.bytes ∧ C.bytes ≤ h + h := by rcases hc with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rw [show C.bytes = C.toParams.bytes from rfl, c] <;> decide
  have xl : beNat x < 256 ^ C.bytes := lx ▸ beNat_lt x
  have sb : (S).f "words.setBytes" ((S).num K.size :: each' x) = [beNat x] ∧ asks C Q s "words.setBytes" ((S).num K.size :: each' x) := by
    obtain ⟨y, z, rfl⟩ := List.exists_cons_of_length_pos (show 0 < x.length by omega)
    exact ⟨by simp [Sig.f, real, ideal, gives_eq, each', Function.comp_def], by rw [hs]; exact ⟨by simp [real, ← lx], by simp [← lx], small (y :: z)⟩⟩
  have kd := kept_real (R := R) (Q := Q) (s := s) (ι := ι) (xl.trans_le (room cb))
  have x4 : (S).bytes K [beNat x] = each' x := by
    conv_rhs => rw [← beBytes_beNat' lx]
    exact List.ext_getElem (by simp [each', hs, Sig.bytes]) fun i a b => by simp [hs, Sig.bytes] at a; simp [each', Sig.bytes, real, ideal, gives_eq, hs, List.getD_eq_getElem?_getD, a]
  rw [nonce, leftmost_eq C.bits_le]
  generalize hr : beBytes C.bytes e ++ further = rest
  have lr : rest.length = C.bytes + n := by rw [← hr]; simp [lf]
  have a1 := mm (setKey (zeros 64)) (.replicate h 1) (0 :: x ++ rest) (lk (zeros 64) (by simp)).1 (lk (zeros 64) (by simp)).2 (by simp [lx, lr]; omega)
  have l1 := lm (setKey (zeros 64)) (.replicate h 1) (0 :: x ++ rest)
  generalize mac (Api.sha h) (setKey (zeros 64)) (.replicate h 1) (0 :: x ++ rest) = k1 at *
  have a2 := kk k1 l1
  rw [show keyOf h k1 = k1 ++ zeros (64 - h) from rfl]
  have b1 := lk (k1 ++ zeros (64 - h)) (by simp [l1]; omega)
  generalize setKey (k1 ++ zeros (64 - h)) = p1 at *
  have a3 : ((S).mac h 128 (saved C p1.1, saved C p1.2) (each' (.replicate h 1)) []).1 = _ ∧ Met C Q s ((S).mac h 128 _ _ []).2 := mm p1 _ [] b1.1 b1.2 (by simp; omega)
  have lv := lm p1 (.replicate h 1) []
  generalize mac (Api.sha h) p1 (.replicate h 1) [] = v1 at *
  have a4 := mm p1 v1 (1 :: x ++ rest) b1.1 b1.2 (by simp [lv, lx, lr]; omega)
  have l2 := lm p1 v1 (1 :: x ++ rest)
  generalize mac (Api.sha h) p1 v1 (1 :: x ++ rest) = k2 at *
  have a5 := kk k2 l2
  rw [show keyOf h k2 = k2 ++ zeros (64 - h) from rfl]
  have b2 := lk (k2 ++ zeros (64 - h)) (by simp [l2]; omega)
  generalize setKey (k2 ++ zeros (64 - h)) = p2 at *
  have a6 (v) (hv : v.length = h) : ((S).mac h 128 (saved C p2.1, saved C p2.2) (each' v) []).1 = each' (mac (Api.sha h) p2 v []) ∧ Met C Q s ((S).mac h 128 (saved C p2.1, saved C p2.2) (each' v) []).2 :=
    mm p2 v [] b2.1 b2.2 (by simp [hv]; omega)
  simp only [Sig.nonce, x1, x2, x3, sb.1, kd.1, x4, app, hr, one, c0, c1, a0.1, a1.1, a2.1, a3.1, a4.1, a5.1, (a6 _ lv).1, (a6 _ (lm _ _ _)).1]
  generalize hv : mac (Api.sha h) p2 (mac (Api.sha h) p2 v1 []) [] ++ _ = t
  have tl : t.length = h + h := by rw [← hv, List.length_append, lm, lm]
  obtain ⟨a, u, tk⟩ : ∃ a u, t.take C.bytes = a :: u := List.exists_cons_of_length_pos (by simp; omega)
  have tk' : (each' t).take K.size = [a.toNat] :: each' u := by rw [hs, each', ← List.map_take, tk]; rfl
  rw [tk']
  refine ⟨?_, List.cons_eq_cons.2 ⟨?_, rfl⟩⟩
  · change Met C Q s _
    simp only [met_append, a1.2, a2.2, a3.2, a4.2, a5.2, (a6 _ lv).2, (a6 _ (lm _ _ _)).2, a9, and_true]
    have cons {y l} : Met C Q s (y :: l) ↔ asks C Q s y.1 y.2 ∧ Met C Q s l := List.forall_mem_cons
    simp only [cons, a0.2, sb.2, kd.2, and_true, true_and, a_curve_leftmost']
    refine ⟨by simpa [real, e0, hs, asks_eq] using he.trans C.n_lt_bytes, ⟨by rw [hs]; rfl, ?_, small (a :: u)⟩, by rw [hs]; exact xl⟩
    have := congrArg List.length tk; simp [each'] at this ⊢; omega
  · have : (S).f "curve.leftmost" ((S).num K.size :: [a.toNat] :: each' u) = [Exec.bits2int C.toParams (a :: u)] := by
      simp [Sig.f, real, ideal, gives_eq, each', Function.comp_def]
    rw [this, ← tk, ← hv]
    rcases hc with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rw [show C.bytes = C.toParams.bytes from rfl, c]
    · rw [show params384.bytes = 47 + 1 from rfl, fill, if_pos ⟨by simp, List.ne_nil_of_length_pos (by simp [lm])⟩, fill, if_neg (by simp [lm]), List.take_append_of_le_length (by simp [lm]), List.nil_append]
    · rw [show params521.bytes = 65 + 1 from rfl, fill, if_pos ⟨by simp, List.ne_nil_of_length_pos (by simp [lm])⟩, fill, if_pos ⟨by simp [lm], List.ne_nil_of_length_pos (by simp [lm])⟩, fill, if_neg (by simp [lm]), List.nil_append]

end NistP.GoSmall.Trace
