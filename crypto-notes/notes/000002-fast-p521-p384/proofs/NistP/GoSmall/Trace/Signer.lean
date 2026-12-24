import NistP.GoSmall.Trace.Der
/-! # `Sign` with a source of randomness and the curve's hash function as options -/
namespace NistP.GoSmall.Trace
open Classical Ssa
set_option exponentiation.threshold 600

/-- As `SignsDER`: the nonce takes 32 random bytes, and a digest of another length than the hash function's is refused. -/
def SignsAsSigner (C : Curve) (R : ℕ) (files : Source) (F : Forms) (U : Use) (h : ℕ) (main : String) (out := U.both) : Prop :=
  (∃ t, files.Tree F main t ∧ (t.upTo ["writeDER", "bytes", "cut"]).steady ["modulus.inRange", "len", "len", "modulus.inRange", "|"] ∧ t.spares U.room (.of (span 400 200))) ∧
  ∀ d < 256 ^ C.bytes, ∀ (digest random : Bytes) ι, digest.length ≤ 128 → random.length = 32 → ι 0 = bytes digest → ι 999 = [] →
    Holding ι 400 (beBytes C.bytes d) → Holding ι 500 random → HasBase C U ι 1 →
    let good (r σ : C.S) := (0 < d ∧ d < C.n) ∧ digest.length = h ∧ (0 < candidate C h d digest random ∧ candidate C h d digest random < C.n) ∧
      C.EcdsaSigns d (candidate C h d digest random) (Exec.bits2int C.toParams digest : ℕ) r σ
    Reads C files F (ideal C R 0 ⟨U.shape, none⟩) main U.both out ([0, 999] ++ U.base ++ span 400 C.bytes ++ span 500 32) ι fun out =>
      (∃ r < C.n, ∃ σ < C.n, good r σ ∧ out = [bytes (Der.signature r σ), [0]]) ∨ out = [[0], [1]] ∧ ¬ ∃ r σ, good r σ

def Sig.signer {α δ : Type} (S : Sig α δ) (K : Consts) (h : Nat) : RTree δ :=
  let left := S.f "curve.leftmost" [S.inp 0]
  let e := S.f "modulus.reduce" [S.num K.n, left]
  let no := RTree.ret [] [S.num 0, S.num 1]
  RTree.needing (S.lengths K) <| S.parsed K h (S.drawn K 400) no fun d => ((S.given [(0, e)]).nonce K h 32).bind fun v =>
    .fork [("len", [S.inp 0])] (S.f "!=" [S.f "len" [S.inp 0], S.num h]) no <| .fork [("len", [S.inp 0])] (S.f "==" [S.f "len" [S.inp 0], S.num 0]) no <|
      (((S.given [(0, v.headD e), (1, e), (2, d)]).sign K).needing [("curve.leftmost", [S.inp 0]), ("modulus.reduce", [S.num K.n, left])]).bind fun w =>
        if w.length = 2 then .ret [] w else let r := S.filling "writeDER" (2 * K.size + 9) w.dropLast; .ret r.2 [r.1, S.num 0]

theorem signer_natural (K h) : Expected.Natural (·.signer K h) := fun {_ _ _ _ S T f g} H => by
  simp only [Sig.signer]
  rw [map_needing, H.lengths, H.parsed K h _ _ (k' := _) fun d => ?_, H.drawn]; · simp only [RTree.map, List.map, H.num]; rfl
  rw [map_bind (k' := _) fun w => ?_, nonce_natural K h (H.given _)]; · simp only [List.map, H.f', H.num, H.inp]; rfl
  rw [RTree.map, RTree.map, RTree.map, map_bind (k' := fun w => if w.length = 2 then .ret [] w else let r := T.filling "writeDER" (2 * K.size + 9) w.dropLast; .ret r.2 [r.1, T.num 0]) fun v => ?_]
  · simp only [RTree.map, map_needing, sign_natural K (H.given _), List.map, H.f', H.num, H.inp]
    cases w <;> simp only [List.headD, List.map, H.f', H.num, H.inp]
  · simp only [List.length_map]; split <;> simp only [RTree.map, List.map, H.filling, H.num, List.map_dropLast]

variable {C : Curve} {R : ℕ} {files : Source} {F : Forms} {U : Use} {h : ℕ}

theorem signsAsSigner {main out} (k : U.Ok C R) (hc : Hashed C h)
    (c : checked files F main U.both out ([0, 999] ++ U.base ++ span 400 C.bytes ++ span 500 32) (·.signer (U.consts C.toParams R [U.first] U.head [U.head]) h)
      fun t => (t.upTo ["writeDER", "bytes", "cut"]).steady ["modulus.inRange", "len", "len", "modulus.inRange", "|"] && t.spares U.room (.of (span 400 200))) : SignsAsSigner C R files F U h main out := by
  refine ⟨(steady c).imp fun _ t => ⟨t.1, Bool.and_eq_true _ _ ▸ t.2⟩, ?_⟩
  intro d lt digest random ι short lr e0 _ ex er g good
  refine reads basic free_asks (signer_natural _ _) c ?_
  have left : (real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).f "modulus.reduce" [[C.n], (real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).f "curve.leftmost" [ι 0]] = [Exec.bits2int C.toParams digest % C.n] := by
    simp [Sig.f, real, ideal, gives_eq, e0]
  set e := Exec.bits2int C.toParams digest % C.n with he
  have nonce := candidate_real (R := R) (K₁ := U.consts C.toParams R [U.first] U.head [U.head]) (Q := 0) (s := ⟨U.shape, none⟩) (ι := ((real C.p (ideal C R 0 ⟨U.shape, none⟩) ι).given [(0, [e])]).inp) hc rfl (d := d) (digest := digest) lr rfl
    (fun i hi => by simpa [Sig.given, List.lookup, real, show (400 + i == 0) = false by simp] using ex i hi)
    (fun i hi => by simpa [Sig.given, List.lookup, real, show (500 + i == 0) = false by simp] using er i hi) (by decide)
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
  refine ⟨if (0 < d ∧ d < C.n) ∧ digest.length = h then w else [[0], [1]], ?_, ?_⟩
  · simp only [Sig.signer]
    rw [drawn_real (by simp) ex]
    refine RTree.Holds.needing (lengths_real (lengths_of (List.forall_mem_singleton.2 ⟨_, _, _, g.1⟩) (List.forall_mem_singleton.2 ⟨_, _, g.2⟩))) <|
      parsed_real k hc lt (fun n => ⟨by simp, by simp [n, real]⟩) fun y => RTree.Holds.bind ?_ (show RTree.Holds _ (Sig.nonce (Sig.given _ [(0, _)]) _ _ _) _ from left ▸ nonce)
    refine ⟨by simp [real, ideal, asks_eq, e0], if digest.length = h then 0 else 1, by simp [Sig.f, real, ideal, gives_eq, e0], ?_⟩
    by_cases z : digest.length = h
    swap; · rw [if_pos (by simp [z])]; exact ⟨by simp, by simp [z, real]⟩
    rw [if_neg (by simp [z]), if_pos ⟨y, z⟩]
    refine ⟨by simp [real, ideal, asks_eq, e0], 0, by simp [Sig.f, real, ideal, gives_eq, e0, z, h0.ne'], ?_⟩
    rw [if_neg (by simp)]
    refine RTree.Holds.bind w1 (RTree.Holds.needing ?_ (show RTree.Holds _ (Sig.sign (Sig.given _ (_ :: (1, _) :: _)) _) _ from left ▸ s1))
    have e2 : Exec.bits2int C.toParams digest < 2 * C.n := by
      have := (Exec.bits2int_spec C.toParams digest).1; have := C.n_lower; have := C.bits_large
      have : 2 ^ C.bits = 2 * 2 ^ (C.bits - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    have : 0 < digest.length := z ▸ h0
    simp [Sig.f, real, ideal, asks_eq, gives_eq, e0, short, e2, Use.consts, this, Nat.succ_le_iff]
  · by_cases y : (0 < d ∧ d < C.n) ∧ digest.length = h
    · rw [if_pos y]; exact s2.imp (fun ⟨r, σ, a, b, c, d, e, f⟩ => ⟨r, a, σ, b, ⟨y.1, y.2, ⟨c, d⟩, e⟩, w3 r a σ b f⟩) fun n => ⟨(w2 n.1).trans n.1, fun ⟨r, σ, g⟩ => n.2 ⟨g.2.2.1.1, g.2.2.1.2, r, σ, g.2.2.2⟩⟩
    · exact .inr ⟨if_neg y, fun ⟨_, _, g⟩ => y ⟨g.1, g.2.1⟩⟩

end NistP.GoSmall.Trace
