import NistP.GoSmall.Trace.Whole
import NistP.GoSmall.Words.DerModel
/-! # The statements on signatures in DER, and on `Equal`, follow from the checks -/
namespace NistP.GoSmall.Trace
open Classical Ssa
set_option exponentiation.threshold 600
variable {C : Curve} {R : ℕ} {files : Source} {F : Forms} {U once : Use} {h : ℕ}

section
variable {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {f : α → β} {g : δ → ε} (H : SigHom S T f g) (K : Consts)
include H
theorem SigHom.filling (n k x) : g (S.filling n k x).1 = (T.filling n k (x.map g)).1 ∧ (S.filling n k x).2.map (fun y => (y.1, y.2.map g)) = (T.filling n k (x.map g)).2 := by
  simp [Sig.filling, H.f', H.call, H.num, Function.comp_def]
theorem SigHom.fromDER {t t'} (k : ∀ l, (t (S.given l)).map g = t' (T.given (l.map fun x => (x.1, g x.2)))) : (S.fromDER K t).map g = T.fromDER K t' := by
  simp only [Sig.fromDER, map_needing, k, H.filling, List.map, H.inp]
end

theorem verifyDER_natural (K) : Expected.Natural (·.verifyDER K) := fun H => H.fromDER K fun l => verify_natural K (H.given l)
theorem verifyDEROnce_natural (K K') : Expected.Natural (·.verifyDEROnce K K') := fun H => H.fromDER K fun l => by
  simp only [RTree.map, (H.given l).flagged, verifyOnce_natural K K' (H.given l), List.map, (H.given l).num, (H.given l).f', (H.given l).inp]
theorem signDER_natural (K h b) : Expected.Natural (·.signDER K h b) := fun {_ _ _ _ S T f g} H => by
  simp only [Sig.signDER]
  rw [map_needing, H.lengths, H.parsed K h _ _ (k' := _) fun d => ?_, H.drawn]; · simp only [RTree.map, List.map, H.num]; rfl
  rw [map_bind (k' := _) fun w => ?_, nonce_natural K h (H.given _)]; · simp only [List.map, H.f', H.num, H.inp]; rfl
  rw [RTree.map, map_bind (k' := fun w => if w.length = 2 then .ret [] w else let r := T.filling "writeDER" (2 * K.size + 9) w.dropLast; .ret r.2 [r.1, T.num 0]) fun v => ?_]
  · simp only [RTree.map, map_needing, sign_natural K (H.given _), List.map, H.f', H.num, H.inp]
    cases w <;> simp only [List.headD, List.map, H.f', H.num, H.inp]
  · simp only [List.length_map]; split <;> simp only [RTree.map, List.map, H.filling, H.num, List.map_dropLast]
theorem equal_natural : Expected.Natural (·.equal) := fun H => by simp [Sig.equal, Sig.kept, Sig.keeps, RTree.map, H.num, H.f', H.inp]

section
variable {Q : C.Point} {s : Sums} {ι : ℕ → List ℕ}
local notation "S" => real C.p (ideal C R Q s) ι
local notation "D" => ideal C R Q s

theorem filling_real {f n x} {y : Bytes} (l : y.length ≤ n) (e : gives C R Q f ([n] :: .replicate n [0] ++ x) = filled n y) (a : asks C Q s f ([n] :: .replicate n [0] ++ x)) :
    ((S).filling f n x).1 = bytes y ∧ Met C Q s ((S).filling f n x).2 := by
  have lz : (y ++ zeros (n - y.length)).length = n := by simp [zeros]; omega
  have ty : (y ++ zeros (n - y.length)).take y.length = y := List.take_left
  rw [filled] at e
  generalize y ++ zeros (n - y.length) = z at *
  have b : (List.range n).map ((S).call f · ([n] :: .replicate n [0] ++ x)) = each' z :=
    List.ext_getElem (by simp [each', lz]) fun i a b => by
      simp only [real, ideal, e, each', List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simpa [each'] using b)]; simp [show i < z.length by simpa [each'] using b]
  have c : (S).call f n ([n] :: .replicate n [0] ++ x) = [y.length] := by
    simp only [real, ideal, e, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right (by simp [lz])]; simp [lz]
  have d : (S).f "bytes" ([n] :: each' z) = bytes z := by simp [Sig.f, real, ideal, gives, single, each', Function.comp_def]
  simp only [Sig.filling, show ∀ k, (S).num k = [k] from fun _ => rfl, b, c, d, Met, List.forall_mem_cons]
  exact ⟨by simp [Sig.f, real, ideal, gives_eq, ty], a, ⟨by simp [each', lz], small _⟩, by simp [asks_eq, lz, l], nofun⟩

theorem size_pos : 0 < C.bytes := Nat.pos_of_ne_zero fun z => by have := C.n_lt_bytes; have := C.n_prime.two_le; rw [z] at *; omega
theorem raw_le (d : Bytes) : (Der.raw C.bytes d).length ≤ 2 * C.bytes := by unfold Der.raw; split <;> simp [two_mul]

theorem fromDER_real {K : Consts} (hs : K.size = C.bytes) {der t r} (e1 : ι 1 = bytes der) (k : (t ((S).given [(1, bytes (Der.raw C.bytes der))])).Holds D r) : ((S).fromDER K t).Holds D r := by
  have last : ([2 * C.bytes] :: .replicate (2 * C.bytes) [0] ++ [bytes der]).getLastD [] = bytes der := List.getLastD_concat
  obtain ⟨a, b⟩ := filling_real (R := R) (Q := Q) (s := s) (ι := ι) (f := "readDER") (x := [bytes der]) (raw_le der) (by rw [gives, last]; simp) (by rw [asks, last]; rfl)
  simp only [Sig.fromDER, hs, show (S).inp 1 = _ from e1, a]
  exact RTree.Holds.needing (fun x m => b x m) k

theorem valid_raw (hb : C.bytes ≤ 66) (pos : 0 < C.bytes) {digest der : Bytes} : (Der.raw C.bytes der).length = 2 * C.bytes ∧ Valid C Q digest (Der.raw C.bytes der) ↔
    ∃ r < C.n, ∃ σ < C.n, der = Der.signature r σ ∧ C.EcdsaValid Q (Exec.bits2int C.toParams digest : ℕ) r σ := by
  have big {x} (h : x < C.n) : x < 256 ^ C.bytes := h.trans C.n_lt_bytes
  have v {r σ} (a : r < 256 ^ C.bytes) (b : σ < 256 ^ C.bytes) : Valid C Q digest (beBytes C.bytes r ++ beBytes C.bytes σ) ↔ r < C.n ∧ σ < C.n ∧ C.EcdsaValid Q (Exec.bits2int C.toParams digest : ℕ) r σ := by
    rw [Valid, List.take_left' (length_beBytes ..), List.drop_left' (length_beBytes ..), beNat_beBytes a, beNat_beBytes b]
  refine ⟨fun ⟨l, k⟩ => ?_, fun ⟨r, a, σ, b, e, k⟩ => ?_⟩
  · unfold Der.raw at l k; split at l
    · rename_i c; rw [dif_pos c, v c.choose_spec.1.1 c.choose_spec.1.2] at k
      exact ⟨_, k.1, _, k.2.1, c.choose_spec.2, k.2.2⟩
    · simp at l; omega
  · rw [e, Words.Der.raw_signature (big a) (big b) hb]; exact ⟨by simp [two_mul], (v (big a) (big b)).2 ⟨a, b, k⟩⟩
end

theorem given_one {ι : ℕ → List ℕ} {p D x} (i) (h : i ≠ 1) : ((real p D ι).given [(1, x)]).inp i = ι i := by
  simp [Sig.given, List.lookup, beq_eq_false_iff_ne.2 h, real]
theorem HasTables.same {ι κ a secret E P} (t : HasTables C U ι a secret E P) (e : ∀ i, a ≤ i → κ i = ι i) : HasTables C U κ a secret E P :=
  let ⟨w, x, y⟩ := t; ⟨w, x, fun m hm => (e _ (Nat.le_add_right ..)).trans (y m hm)⟩

theorem verifiesDER (k : U.Ok C R ∧ U.style = 0) (c : checked files F "verifyDER" U.keep U.keep ([0, 1, 6, 310, 999] ++ U.base ++ U.tables 200)
    (·.verifyDER (U.consts C.toParams R [U.first, 200] U.head [U.head, 310]))) : VerifiesDER C R files F U := fun Q _ digest der ι short e0 e1 e6 _ g t hd => by
  refine reads basic free_asks (verifyDER_natural _) c ⟨_, fromDER_real rfl e1 ?_, rfl⟩
  have o := k.1.places
  let κ := ((real C.p (ideal C R Q ⟨U.shape, none⟩) ι).given [(1, bytes (Der.raw C.bytes der))]).inp
  have g : HasBase C U κ 0 := ⟨g.1.same fun i _ => given_one i (by omega), g.2.imp fun _ x => ⟨x.1, (given_one _ (by omega)).trans x.2⟩⟩
  have t : HasTables C U κ 200 0 1 Q := t.same fun i _ => given_one i (by omega)
  have hd : HasHead C U κ 310 1 Q := hd
  simp only [← valid_raw k.1.2.1 size_pos]
  exact verifyKept_real (ι := κ) k rfl rfl g t (lengths_of (by simp only [List.forall_mem_cons]; exact ⟨⟨_, _, _, g.1⟩, ⟨_, _, _, t⟩, nofun⟩)
    (by simp only [List.forall_mem_cons]; exact ⟨⟨_, _, g.2⟩, ⟨_, _, hd⟩, nofun⟩)) (sig := Der.raw C.bytes der) e0 rfl e6 short

theorem checksDER (k : U.Pair once C R) (c : checked files F "verifyDEROnce" once.keep once.keep ([0, 1, 5, 6, 999] ++ U.base)
    (·.verifyDEROnce (U.consts C.toParams R [U.first] U.head [U.head]) (once.consts C.toParams R [] 0 []))) : ChecksDER C R files F U once := fun Q hQ refused digest der ι short e0 e1 e5 e6 _ g => by
  refine reads basic free_asks (verifyDEROnce_natural _ _) c ⟨_, fromDER_real rfl e1 ?_, rfl⟩
  have o := k.1.places
  simp only [← valid_raw k.1.2.1 size_pos]
  generalize Der.raw C.bytes der = sig
  let κ := ((real C.p (ideal C R Q ⟨U.shape, once.shape⟩) ι).given [(1, bytes sig)]).inp
  have g : HasBase C U κ 0 := ⟨g.1.same fun i _ => given_one i (by omega), g.2.imp fun _ x => ⟨x.1, (given_one _ (by omega)).trans x.2⟩⟩
  refine ⟨by simp [Sig.given, real, ideal, asks_eq], if sig.length = 2 * C.bytes then 0 else 1, by simp [Sig.given, Sig.f, real, ideal, gives_eq, Use.consts], ?_⟩
  by_cases l : sig.length = 2 * C.bytes
  swap; · rw [if_pos (by simp [l])]; exact ⟨by simp, by simp [l, Sig.given, real]⟩
  rw [if_neg (by simp [l])]
  refine flagged_real (ι := κ) e5 (fun c => ⟨by simp, by simp [c, Sig.given, real]⟩) fun r => ?_
  have := verifyOnce_real (ι := κ) k rfl rfl g.1
    (lengths_of (List.forall_mem_singleton.2 ⟨_, _, _, g.1⟩) (List.forall_mem_singleton.2 ⟨_, _, g.2⟩)) (pointOf_eq hQ).symm (sig := sig) e0 rfl (e6 r) short
  simp only [eq_true hQ, true_and] at this
  simp only [r, not_false_eq_true, true_and, Bool.false_eq_true]
  exact this

theorem signsDER {fixed : Bool} {main out} (k : U.Ok C R) (hc : Hashed C h)
    (c : checked files F main U.both out ([0, 999] ++ U.base ++ span 400 C.bytes ++ span 500 32) (·.signDER (U.consts C.toParams R [U.first] U.head [U.head]) h fixed)
      fun t => (t.upTo ["writeDER", "bytes", "cut"]).steady ["modulus.inRange", "len", "modulus.inRange", "|"] && t.spares U.room (.of (span 400 200))) : SignsDER C R files F U h fixed main out := by
  refine ⟨(steady c).imp fun _ t => ⟨t.1, Bool.and_eq_true _ _ ▸ t.2⟩, ?_⟩
  intro d lt digest random ι short lr e0 _ ex er g good
  refine reads basic free_asks (signDER_natural _ _ _) c ?_
  have left : (real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).f "modulus.reduce" [[C.n], (real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).f "curve.leftmost" [ι 0]] = [Exec.bits2int C.toParams digest % C.n] := by
    simp [Sig.f, real, ideal, gives_eq, e0]
  set e := Exec.bits2int C.toParams digest % C.n with he
  have nonce := candidate_real (R := R) (K₁ := U.consts C.toParams R [U.first] U.head [U.head]) (Q := 0) (s := ⟨U.shape, none⟩) (ι := ((real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).given [(0, [e])]).inp) hc rfl (d := d) (digest := digest) lr rfl
    (fun i hi => by simpa [Sig.given, List.lookup, real, show (400 + i == 0) = false by simp] using ex i hi)
    (fun i hi => by simpa [Sig.given, List.lookup, real, show (500 + i == 0) = false by simp] using er i hi) (by split <;> decide)
  set ν := candidate C h d digest random
  have o := k.places
  let κ := ((real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).given [(0, [ν]), (1, [e]), (2, [((d : C.S) * R).val])]).inp
  have same (i) (hi : 10 ≤ i) : κ i = ι i := by simp [κ, Sig.given, List.lookup, real, show (i == 0) = false ∧ (i == 1) = false ∧ (i == 2) = false by simp; omega]
  obtain ⟨_, H⟩ := k.held (ι := κ) (l := [U.first]) (hs' := [U.head]) (Q := 0) (s := ⟨U.shape, none⟩) one_ne_zero (g.1.same fun i hi => same i (o.1.trans hi)) (by simp)
    (g.2.imp fun _ x => ⟨x.1, (same _ (by omega)).trans x.2⟩)
  clear c out
  obtain ⟨out, s1, s2⟩ := sign_real (key := d) H rfl rfl rfl (Nat.mod_lt _ C.n_prime.pos) ⟨ZMod.val_lt _, ZMod.natCast_zmod_val _⟩
  rw [he, ZMod.natCast_mod] at s2
  have h0 : 0 < h := by rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have encoded : ∃ w, (if out.length = 2 then RTree.ret [] out else let r := (real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).filling "writeDER" (2 * C.bytes + 9) out.dropLast; .ret r.2 [r.1, [0]]).Holds (ideal C R 0 ⟨U.shape, none⟩) w ∧
      (out = [[0], [1]] → w = out) ∧ ∀ r < C.n, ∀ σ < C.n, out = [2 * C.bytes] :: (beBytes C.bytes r ++ beBytes C.bytes σ).map ([·.toNat]) ++ [[0]] → w = [bytes (Der.signature r σ), [0]] := by
    have pos := size_pos (C := C)
    rcases s2 with ⟨r, σ, a, b, -, -, -, rfl⟩ | ⟨rfl, -⟩
    swap; · exact ⟨_, ⟨nofun, rfl⟩, fun _ => rfl, fun _ _ _ _ e => absurd (congrArg List.length e) (by simp; omega)⟩
    have rest : ([2 * C.bytes + 9] :: .replicate (2 * C.bytes + 9) [0] ++ [2 * C.bytes] :: each' (beBytes C.bytes r ++ beBytes C.bytes σ)).drop (2 * C.bytes + 11) = each' (beBytes C.bytes r ++ beBytes C.bytes σ) := by
      rw [List.append_cons, List.drop_left' (by simp)]
    obtain ⟨x, y⟩ := filling_real (R := R) (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) (f := "writeDER") (x := [2 * C.bytes] :: each' (beBytes C.bytes r ++ beBytes C.bytes σ))
      (Words.Der.length_signature (a.trans C.n_lt_bytes) (b.trans C.n_lt_bytes) k.2.1)
      (by rw [gives, rest]; simp [single, each', Function.comp_def, beNat_beBytes (a.trans C.n_lt_bytes), beNat_beBytes (b.trans C.n_lt_bytes)]) (by rw [asks, rest]; exact small _)
    rw [if_neg (by simp; omega), List.dropLast_concat]
    refine ⟨_, ⟨y, rfl⟩, fun e => absurd (congrArg List.length e) (by simp; omega), fun r' a' σ' b' e => ?_⟩
    have := (List.map_injective_iff.2 (fun _ _ e => UInt8.toNat_inj.1 (List.singleton_injective e))) (List.cons.inj (List.append_inj_left' e rfl)).2
    obtain ⟨p, q⟩ := List.append_inj this (by simp)
    rw [← beBytes_inj (a.trans C.n_lt_bytes) (a'.trans C.n_lt_bytes) p, ← beBytes_inj (b.trans C.n_lt_bytes) (b'.trans C.n_lt_bytes) q]
    exact congrArg (· :: _) x
  obtain ⟨w, w1, w2, w3⟩ := encoded
  refine ⟨if (0 < d ∧ d < C.n) ∧ (if fixed then digest.length = h else digest ≠ []) then w else [[0], [1]], ?_, ?_⟩
  · simp only [Sig.signDER]
    rw [drawn_real (by simp) ex]
    refine RTree.Holds.needing (lengths_real (lengths_of (List.forall_mem_singleton.2 ⟨_, _, _, g.1⟩) (List.forall_mem_singleton.2 ⟨_, _, g.2⟩))) <|
      parsed_real k hc lt (fun n => ⟨by simp, by simp [n, real]⟩) fun y => RTree.Holds.bind ?_ (show RTree.Holds _ (Sig.nonce (Sig.given _ [(0, _)]) _ _ _) _ from left ▸ nonce)
    refine ⟨by simp [real, ideal, asks_eq, e0], if (if fixed then digest.length = h else digest ≠ []) then 0 else 1, by cases fixed <;> simp [Sig.f, real, ideal, gives_eq, e0], ?_⟩
    by_cases z : if fixed then digest.length = h else digest ≠ []
    swap; · rw [if_pos (by simp [z])]; exact ⟨by simp, by simp [z, real]⟩
    rw [if_neg (by simp [z]), if_pos ⟨y, z⟩]
    refine RTree.Holds.bind w1 (RTree.Holds.needing ?_ (show RTree.Holds _ (Sig.sign (Sig.given _ (_ :: (1, _) :: _)) _) _ from left ▸ s1))
    have e2 : Exec.bits2int C.toParams digest < 2 * C.n := by
      have := (Exec.bits2int_spec C.toParams digest).1; have := C.n_lower; have := C.bits_large
      have : 2 ^ C.bits = 2 * 2 ^ (C.bits - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    have : 0 < digest.length := by cases fixed; exacts [List.length_pos_iff.2 z, z ▸ h0]
    simp [Sig.f, real, ideal, asks_eq, gives_eq, e0, short, e2, Use.consts, this, Nat.succ_le_iff]
  · by_cases y : (0 < d ∧ d < C.n) ∧ (if fixed then digest.length = h else digest ≠ [])
    · rw [if_pos y]; exact s2.imp (fun ⟨r, σ, a, b, c, d, e, f⟩ => ⟨r, a, σ, b, ⟨y.1, y.2, ⟨c, d⟩, e⟩, w3 r a σ b f⟩) fun n => ⟨(w2 n.1).trans n.1, fun ⟨r, σ, g⟩ => n.2 ⟨g.2.2.1.1, g.2.2.1.2, r, σ, g.2.2.2⟩⟩
    · exact .inr ⟨if_neg y, fun ⟨_, _, g⟩ => y ⟨g.1, g.2.1⟩⟩

theorem compares (k : U.Ok C R) (c : checked files F "equal" [] [] [0, 1] (·.equal) (Tree.tells "words.isZero")) : Compares C R files F U := by
  refine ⟨steady c, fun a b ι la lb e0 e1 => reads basic free_asks equal_natural c ⟨_, ?_, rfl⟩⟩
  have lt {x : Bytes} (l : x.length = C.bytes) : beNat x < 2 ^ 540 := (l ▸ beNat_lt x).trans_le (room k.2.1)
  have x0 : (real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).f "words.setBytes" [ι 0] = [beNat a] := by simp [Sig.f, real, ideal, gives_eq, e0]
  have x1 : (real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).f "words.setBytes" [ι 1] = [beNat b] := by simp [Sig.f, real, ideal, gives_eq, e1]
  have k0 := kept_real (C := C) (R := R) (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) (lt la)
  have k1 := kept_real (C := C) (R := R) (Q := 0) (s := ⟨U.shape, none⟩) (ι := ι) (lt lb)
  simp only [Sig.equal, show ∀ i, (real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).inp i = ι i from fun _ => rfl, x0, x1, k0.1, k1.1]
  refine ⟨by simp only [List.forall_mem_cons]; exact ⟨by simp [ideal, asks_eq, e0, la], by simp [ideal, asks_eq, e1, lb], k0.2, k1.2, nofun⟩, ?_⟩
  have := lt la; have := lt lb
  have : (beNat a + 2 ^ 576 - beNat b) % 2 ^ 576 = 0 ↔ a = b := ⟨fun e => beNat_inj (la.trans lb.symm) (by omega), fun e => by simp [e]⟩
  simp only [← this]; simp [Sig.f, real, ideal, gives_eq]

end NistP.GoSmall.Trace
