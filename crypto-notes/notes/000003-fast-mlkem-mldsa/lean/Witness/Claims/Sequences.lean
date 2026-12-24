import Witness.Claims.KemInputs
import Proof.Twin.KemSame
import Proof.Twin.DsaValues
import Proof.Twin.Sha3
import Witness.Claims.DsaRun
import Witness.Claims.Calls
import Proof.Api.Init
import TCB.Joined
/-! # The premise of the claims on sequences of calls follows from the claims on the targets, and idle dispatch code fails their conclusions -/
namespace PQ.Api.Claims
open NistP.Edge Spec

variable {A : Arch} {B : Below} {cpu : Nat} {f : String} {api : String → String → Meaning → Prop}

theorem offers_build {T} {api : Perm → String → String → Meaning → Prop} (h : Build.Proved T (api · (A.target cpu))) (π mode) :
    ∃ X Λ, Offers A ⟨Top.linked T.text, X, Λ, mode, id⟩ cpu (api π) :=
  let ⟨_, _, _, _, _, c, h⟩ := h
  let ⟨_, X, Λ, o⟩ := c π
  ⟨X, Λ, fun f μ a g l => let ⟨s, k⟩ := h.steady π o a g l; ⟨s, by simpa only [List.map_id] using k⟩⟩

theorem offers_port {P} (h : Port.Linked P (api (A.target cpu))) (mode) : ∃ X Λ, Offers A ⟨P, X, Λ, mode, id⟩ cpu api :=
  let ⟨_, X, Λ, o⟩ := Port.compared
  ⟨X, Λ, fun f μ a g l => let ⟨s, k⟩ := h X Λ o f μ a g l; ⟨s, by simpa only [List.map_id] using k⟩⟩

theorem offers_joined {T} (h : Build.Joined T (api (A.target cpu))) (mode) : ∃ X Λ, Offers A ⟨T.text, X, Λ, mode, bare⟩ cpu api := by
  classical
  obtain ⟨-, E, κ, -, -, -, -, h⟩ := h
  exact ⟨fun f a m => if e : ∃ r, E f a m r then some e.choose else none, _, h _ fun f a m e => ⟨_, e.choose_spec, dite_eq_left e⟩⟩

/-- The function is defined in `api.c`, with a body that is empty or returns a constant. -/
def Lazy (A : Arch) (f : String) : Prop := ∃ F, A.text.funcs.lookup f = some F ∧ Idle F

theorem Lazy.same (h : Lazy A f) {args m v m' l} (r : Runs A B f args m v m' l) : m' = m :=
  let ⟨_, e, i⟩ := h
  let ⟨_, _, _, ev⟩ := r
  Classical.byContradiction fun n => Active.busy (.inl fun s => n (s _ _ _ _ _ ev)) e i

/-- A function that writes nothing does not stand for one that has a result in its first argument. -/
theorem not_stands {u : Use} {key n k a pub l c ins} (h : Lazy A u.f) (pos : 0 < k)
    (e : (u.at key n).sig.params = .buffer k a [] [(0, k)] [] pub :: l) (ok : Ready (u.at key n).sig.params (blank k :: c))
    (hi : given (u.at key n).sig.params (blank k :: c) = List.map cells ins) (pre : (u.at key n).pre ins) (no : ¬(u.at key n).fails ins)
    (place : ∀ m args, Tight m (u.at key n).sig.params args (blank k :: c) → contents m (u.at key n).sig.params args (blank k :: c) = blank k :: c →
      ∃ p, args[u.j]? = some (.ptr p) ∧ m.read p n = blank n) : ¬StandsFor A B (blank n) key u := fun s => by
  obtain ⟨m, args, a, b, d, t, same⟩ := ok.call B.P
  obtain ⟨p, hp, rd⟩ := place m args t same
  rw [StandsFor, length_blank] at s
  obtain ⟨v, m', _, r, ⟨outs, -, o, -⟩ | ⟨-, bad, -⟩, -⟩ :=
    s _ m args ins p (like_refl _) ⟨a, b, d, (t.sees (g := (u.at key n).sig)).1.trans (same.symm ▸ hi), pre⟩ hp rd
  · cases h.same r
    rw [show Sig.outCells _ m args v = _ from (t.sees (g := (u.at key n).sig)).2 v, same, e] at o
    cases outs with
    | nil => cases o
    | cons x _ => exact blank_ne pos x (List.cons.inj o).1
  · exact no bad

theorem not_prepares {n size pre uses key} (h : Lazy A f) (len : List.length key = size) (ok : pre [key]) {u} (hu : u ∈ uses)
    (no : ¬StandsFor A B (blank n) key u) : ¬Prepares A B cpu f n size pre uses := fun s => by
  have r : Ready (taking [.scratch n, .input size] pre).sig.params [blank n, cells key] :=
    ⟨⟨by decide, length_blank n, plain_blank n⟩, ⟨by decide, (length_cells _).trans len, plain_cells _⟩, trivial⟩
  obtain ⟨m, args, a, b, d, t, same⟩ := r.call B.P
  match args, t with
  | [.ptr p, .ptr q], t =>
    obtain ⟨_, _, _, r, k⟩ := s m p q key ⟨a, b, d, (t.sees (g := (taking [.scratch n, .input size] pre).sig)).1.trans (by
      rw [same]; exact congrArg ([·]) (view_whole ((length_cells _).trans len))), ok⟩
    cases h.same r
    exact no ((show m.read p n = blank n from (List.cons.inj same).1) ▸ k u hu)

theorem blanks {n a i o j pub} (h : 0 < a) {l c} (r : Ready l c) : Ready (.buffer n a i o j pub :: l) (blank n :: c) :=
  ⟨⟨h, length_blank _, plain_blank _⟩, r⟩

theorem strings {n b l c} (h : List.length b = n) (r : Ready l c) : Ready (.input n :: l) (cells b :: c) :=
  ⟨⟨Nat.one_pos, (length_cells _).trans h, plain_cells _⟩, r⟩

open Kem Kem.Claims in
theorem kem (h : Lazy A "fastpq_mlkem512_prepare_ek") (k : Lazy A "fastpq_mlkem512_encaps_prepared") : ¬MlKem.Prepared A B cpu := fun s => by
  have mem : Kem.p512 ∈ sets := .head _
  have len : (ekWith Kem.p512 []).length = ekSize Kem.p512 := ((inputs _ mem).2.1 [] (.head _)).1
  have ends := (Twin.Kem.ends (P := Standards.Fips203.ML_KEM_512) (Twin.Kem.length_seedOf (P := Standards.Fips203.ML_KEM_512) len)).1 (ek_ends mem (l := []) (.head _))
  refine not_prepares (key := ekWith Kem.p512 []) (pre := (MlKem.encaps Standards.Fips203.ML_KEM_512).pre) h len ends (.head _) ?_ (s _ (.head _)).1
  generalize MlKem.ekRoom _ = n
  refine not_stands (k := ctSize Kem.p512) (l := [.output 32, .buffer n 64 [] [] [] false, .input 32])
    (c := [blank 32, blank n, cells (zeros 32)]) (ins := [zeros 32]) k (by decide +kernel) rfl
    (blanks (by decide) (blanks (by decide) (blanks (by decide) (strings List.length_replicate (l := []) (c := []) trivial))))
    (congrArg ([·]) (view_whole (length_cells _))) ends (· ((Twin.Kem.ek_iff (P := Standards.Fips203.ML_KEM_512) _).1 (ek_valid mem (.head _)))) ?_
  exact fun | _, [.ptr _, .ptr _, .ptr p, .ptr _], _, e => ⟨p, rfl, (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1⟩

open Dsa Dsa.Run in
theorem dsa (h : Lazy A "fastpq_mldsa44_prepare_sk") (k : Lazy A "fastpq_mldsa44_sign_prepared_mu") : ¬MlDsa.Prepared A B cpu := fun s => by
  obtain ⟨-, sk, -, -, -, ⟨len, -, -, -, ok, -⟩, -⟩ := signing (P := Dsa.mldsa44) (.inl rfl)
  refine not_prepares (key := sk) (pre := fun _ => True) h len trivial (.tail _ (.head _)) ?_ (s _ (.head _)).1
  generalize MlDsa.signerBytes _ = n
  have l : message.length = 64 := length_H _ _
  refine not_stands (k := sigBytes Dsa.mldsa44) (l := [.buffer n 64 [] [] [] false, .input 64, .input 32])
    (c := [blank n, cells message, cells (zeros 32)]) (ins := [message, zeros 32]) k (by decide) rfl
    (blanks (by decide) (blanks (by decide) (strings l (strings List.length_replicate (l := []) (c := []) trivial))))
    (show [view (cells message) (0, 64), view (cells (zeros 32)) (0, 32)] = [_, _] by
      rw [view_whole ((length_cells _).trans l), view_whole ((length_cells _).trans (length_zeros _))])
    trivial (ok <| (Twin.Dsa.refuses_iff (P := Standards.Fips204.ML_DSA_44) len l).2 ·) ?_
  exact fun | _, [.ptr _, .ptr p, .ptr _, .ptr _], _, e => ⟨p, rfl, (List.cons.inj (List.cons.inj e).2).1⟩

theorem hashing (h : Lazy A "fastpq_sha3_absorb") (k : Lazy A "fastpq_sha3_squeeze") : ¬Sha3.Hashes A B cpu Text.init := fun s => by
  let g := (taking [.scratch 256, .input 0, .input 0, .output 1] fun _ => True).sig
  have r : Ready g.params [blank 256, [], [], blank 1] :=
    ⟨⟨by decide, length_blank _, plain_blank _⟩, ⟨by decide, rfl, nofun⟩, ⟨by decide, rfl, nofun⟩, ⟨by decide, rfl, plain_blank _⟩, trivial⟩
  obtain ⟨m, args, a, b, d, t, same⟩ := r.call B.P
  match args, t with
  | [.ptr p, .ptr x, .ptr y, .ptr o], t =>
    obtain ⟨_, _, _, _, _, _, _, _, e, r1, r2, r3, out⟩ := s _ (.head _) m p x y o [] [] 1 (by decide) (by decide) (by decide) ⟨a, b, d, rfl, trivial⟩
    obtain ⟨-, _, q, ok, ap⟩ := b
    cases q
    have ap : p.apart 256 o 1 = true := (List.pairwise_cons.1 ap).1 ⟨o, 1, 1, true⟩ (by simp) rfl
    obtain ⟨-, -, rfl, -⟩ := e.det (init_runs (.head _) cpu ((ok _ (.head _)).2 rfl))
    cases h.same r1; cases h.same r2; cases k.same r3
    have was : m.cell o.blk (o.off + 0) = .unset := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj same).2).2).2).1).1
    rcases frame m p (image cpu (144, 6)) o.blk (o.off + 0) with f | ⟨f, -⟩
    · cases (List.cons.inj out).1.symm.trans (f.trans was)
    · simp [Ptr.apart, length_image] at ap f; omega

/-! ## What the claims give, in the terms of the standards -/

open MlKem Standards.Fips203 in
theorem kem_parts (h : MlKem.Prepared A B cpu) : ∀ s ∈ [("512", ML_KEM_512), ("768", ML_KEM_768), ("1024", ML_KEM_1024)],
    let (P, name) := (s.2, fun f => "fastpq_mlkem" ++ s.1 ++ "_" ++ f)
    Prepares A B cpu (name "prepare_ek") (ekRoom P) (ekSize P) (fun i => Ends P (seedOf P i[0]!)) [⟨name "encaps_prepared", encaps P, 2, 0⟩] ∧
    Prepares A B cpu (name "prepare_dk") (dkRoom P) (dkSize P) (fun i => Ends P (seedOf P (ekOf P i[0]!))) [⟨name "decaps_prepared", decaps P, 2, 1⟩] ∧
    Generates A B cpu (name "keygen_prepared") (ekSize P) (dkRoom P) 64 (fun i => Ends P (seed P (i[0]!.take 32))) (fun _ => False)
      (fun ξ => KeyGen P (ξ.take 32) (ξ.drop 32)) [⟨name "decaps_prepared", decaps P, 2, 1⟩] := h

open MlDsa Standards.Fips204 in
theorem dsa_parts (h : MlDsa.Prepared A B cpu) : ∀ s ∈ [("44", ML_DSA_44), ("65", ML_DSA_65), ("87", ML_DSA_87)],
    let (P, name) := (s.2, fun f => "fastpq_mldsa" ++ s.1 ++ "_" ++ f)
    (∀ u ∈ [(⟨name "sign_prepared", signC P, 1, 0⟩ : Use), ⟨name "sign_prepared_mu", signMuC P, 1, 0⟩],
      Prepares A B cpu (name "prepare_sk") (signerBytes P) (skBytes P) (fun _ => True) [u] ∧
      Generates A B cpu (name "keygen_prepared") (pkBytes P) (signerBytes P) 32 (fun _ => True) (fun i => FallsShort P i[0]!)
        (fun ξ pk sk => keyGenInternal P ξ = some (pk, sk)) [u]) ∧
    ∀ u ∈ [(⟨name "verify_prepared", verifyMessage P, 0, 0⟩ : Use), ⟨name "verify_prepared_mu", verifyMuC P, 0, 0⟩],
      Prepares A B cpu (name "prepare_pk") (verifierBytes P) (pkBytes P) (fun _ => True) [u] := fun s hs =>
  have one {f n size pre l u} (hu : u ∈ l) (h : Prepares A B cpu f n size pre l) : Prepares A B cpu f n size pre [u] := fun m p q k a =>
    let ⟨v, m', t, r, h⟩ := h m p q k a; ⟨v, m', t, r, List.forall_mem_singleton.2 (h u hu)⟩
  let ⟨a, b, c⟩ := h s hs
  ⟨fun u hu => ⟨one hu a, fun m o p q ξ k => let ⟨v, m', t, r, h⟩ := c m o p q ξ k
    ⟨v, m', t, r, h.imp_right fun ⟨n, pk, sk, x, y, z⟩ => ⟨n, pk, sk, x, y, List.forall_mem_singleton.2 (z u hu)⟩⟩⟩, fun _ hu => one hu b⟩

/-- After the initialization `f`, two strings are absorbed and `n` bytes are squeezed, which are `F` of the strings joined. -/
def Yields (A : Arch) (B : Below) (cpu : Nat) (f : String) (n : Nat) (F : Bytes → Bytes) : Prop :=
  ∀ m h a b o M N, M.length < 2 ^ 64 → N.length < 2 ^ 64 →
    (taking [.scratch 256, .input M.length, .input N.length, .output n] fun _ => True).Admits B.P m [.ptr h, .ptr a, .ptr b, .ptr o] [M, N] →
    ∃ m₁ m₂ m₃ m₄ l₁ l₂ l₃ l₄, Ev Text.init B.X B.Λ (.call f [.int cpu, .ptr h]) #[] m (.ok [.unset]) #[] m₁ l₁ ∧
      Runs A B "fastpq_sha3_absorb" [.ptr h, .ptr a, .int M.length] m₁ .unset m₂ l₂ ∧
      Runs A B "fastpq_sha3_absorb" [.ptr h, .ptr b, .int N.length] m₂ .unset m₃ l₃ ∧
      Runs A B "fastpq_sha3_squeeze" [.ptr h, .ptr o, .int n] m₃ .unset m₄ l₄ ∧ m₄.read o n = cells (F (M ++ N))

open Standards Standards.Fips202 in
theorem digests (h : Sha3.Hashes A B cpu Text.init) :
    Yields A B cpu "fastpq_sha3_224_init" 28 (fun M => bytesOfBitsLsb (n := 28) (SHA3_224 (bitsOfBytesLsb M))) ∧
    Yields A B cpu "fastpq_sha3_256_init" 32 (fun M => bytesOfBitsLsb (n := 32) (SHA3_256 (bitsOfBytesLsb M))) ∧
    Yields A B cpu "fastpq_sha3_384_init" 48 (fun M => bytesOfBitsLsb (n := 48) (SHA3_384 (bitsOfBytesLsb M))) ∧
    Yields A B cpu "fastpq_sha3_512_init" 64 (fun M => bytesOfBitsLsb (n := 64) (SHA3_512 (bitsOfBytesLsb M))) ∧
    ∀ n < 2 ^ 64, Yields A B cpu "fastpq_shake128_init" n (fun M => bytesOfBitsLsb (SHAKE128 (bitsOfBytesLsb M) (8 * n))) ∧
      Yields A B cpu "fastpq_shake256_init" n fun M => bytesOfBitsLsb (SHAKE256 (bitsOfBytesLsb M) (8 * n)) := by
  have k (e : String × Nat × Nat) (he) (n) (hn : n < 2 ^ 64) (r : 0 < e.2.1 ∧ e.2.1 < 200) := (funext fun M => Sha3.output_real e.2 M n r) ▸
    show Yields A B cpu e.1 n fun M => Sha3.output e.2 M n from fun m x a b o M N p q => h e he m x a b o M N n p q hn
  exact ⟨k (_, 144, 6) (by decide) 28 (by decide) (by decide), k (_, 136, 6) (by decide) 32 (by decide) (by decide),
    k (_, 104, 6) (by decide) 48 (by decide) (by decide), k (_, 72, 6) (by decide) 64 (by decide) (by decide),
    fun n hn => ⟨k (_, 168, 31) (by decide) n hn (by decide), k (_, 136, 31) (by decide) n hn (by decide)⟩⟩

end PQ.Api.Claims
