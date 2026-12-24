import Witness.Isolated.Schemes
/-! # The sizes of buffers and the places of keys in the claim `prepared` -/
set_option synthInstance.maxSize 100000
set_option maxRecDepth 100000
namespace PQ.Isolated.Places
open NistP.Edge Controls Api Api.Claims Spec Schemes

variable {A : Arch} {B : Below} {cpu : Nat} {f : String} {m : Mem} {o p q : Ptr}

/-! ## Sizes -/

/-- The pointer is the start of an object of `n` bytes. -/
def Whole (m : Mem) (p : Ptr) (n : Nat) : Prop := p.off = 0 ∧ m.extent p.blk = n

theorem Whole.le {n k a} (w : Whole m p n) (ok : m.ok p k a = true) : k ≤ n := by
  have := (Mem.ok_iff ..).1 ok
  have := w.1; have := w.2; omega

theorem read_length {n} {key : Bytes} (h : spanCells m p (0, n) = cells key) : n = key.length := by
  rw [← length_cells, ← h]; simp [spanCells]

theorem fits_prepare {P n size pre key a b} (v : (taking [.scratch n, .input size] pre).Admits P m [.ptr p, .ptr q] [key])
    (w : Whole m p a) (l : key.length = b) : n ≤ a ∧ size = b := by
  obtain ⟨-, ⟨-, _, e, ok, -⟩, -, i, -⟩ := v
  cases e
  exact ⟨w.le (ok _ (.head _)).1, (read_length (List.cons.inj i).1).trans l⟩

theorem fits_generate {P size n seed pre ξ a b c} (v : (taking [.output size, .scratch n, .input seed] pre).Admits P m [.ptr o, .ptr p, .ptr q] [ξ])
    (w : Whole m o a) (w' : Whole m p b) (l : ξ.length = c) : size ≤ a ∧ n ≤ b ∧ seed = c := by
  obtain ⟨-, ⟨-, _, e, ok, -⟩, -, i, -⟩ := v
  cases e
  exact ⟨w.le (ok _ (.head _)).1, w'.le (ok _ (.tail _ (.head _))).1, (read_length (List.cons.inj i).1).trans l⟩

/-- After an edit to a size, no call on these buffers is valid. -/
macro_rules | `(tactic| deny) => `(tactic| first
  | exact fun h => h fun _ _ _ _ w l _ v => absurd (fits_prepare v w l) (by decide +kernel)
  | exact fun h => h fun _ _ _ _ _ w w' l _ v => absurd (fits_generate v w w' l) (by decide +kernel))

/-- As `unprepared`, on buffers that have no byte to spare. -/
theorem unprepared {n size pre key} {u : Use} {p₀ : Prop} (h : Lazy A f) (len : List.length key = size) (ok : pre [key]) (no : ¬StandsFor A B (blank n) key u)
    (hu : p₀) : ¬∀ m p q key, Whole m p n → List.length key = size → (taking [.scratch n, .input size] pre).Admits B.P m [.ptr p, .ptr q] [key] →
      ∃ v m' l, Runs A B f [.int cpu, .ptr p, .ptr q] m v m' l ∧ (p₀ → StandsFor A B (m'.read p n) key u) := fun s => by
  have r : Ready (taking [.scratch n, .input size] pre).sig.params [blank n, cells key] := blanks (by decide) (strings len (l := []) (c := []) trivial)
  obtain ⟨m, args, a, b, d, t, same⟩ := r.call B.P
  match args, t with
  | [.ptr p, .ptr q], t =>
    obtain ⟨_, _, _, r, k⟩ := s m p q key t.1.2.2 len ⟨a, b, d, (t.sees (g := (taking [.scratch n, .input size] pre).sig)).1.trans (by
      rw [same]; exact congrArg ([·]) (view_whole ((length_cells _).trans len))), ok⟩
    cases h.same r
    exact no ((show m.read p n = blank n from (List.cons.inj same).1) ▸ k hu)

/-- As `ungenerated`, on buffers that have no byte to spare. -/
theorem ungenerated {size n seed pre ξ} {fails : List Bytes → Prop} {φ : Ptr → Ptr → Bytes → Mem → Prop} (h : Zero A f 4) (len : List.length ξ = seed)
    (ok : pre [ξ]) (no : ¬fails [ξ]) : ¬∀ m o p q ξ, Whole m o size → Whole m p n → List.length ξ = seed →
      (taking [.output size, .scratch n, .input seed] pre).Admits B.P m [.ptr o, .ptr p, .ptr q] [ξ] →
      ∃ v m' l, Runs A B f [.int cpu, .ptr o, .ptr p, .ptr q] m v m' l ∧ (v = .int 0 ∧ fails [ξ] ∨ v ≠ .int 0 ∧ φ o p ξ m') := fun s => by
  have r : Ready (taking [.output size, .scratch n, .input seed] pre).sig.params [blank size, blank n, cells ξ] :=
    blanks (by decide) (blanks (by decide) (strings len (l := []) (c := []) trivial))
  obtain ⟨m, args, a, b, d, t, same⟩ := r.call B.P
  match args, t with
  | [.ptr o, .ptr p, .ptr q], t =>
    obtain ⟨_, _, _, r, k⟩ := s m o p q ξ t.1.2.2 t.2.1.2.2 len ⟨a, b, d, (t.sees (g := (taking [.output size, .scratch n, .input seed] pre).sig)).1.trans (by
      rw [same]; exact congrArg ([·]) (view_whole ((length_cells _).trans len))), ok⟩
    exact k.elim (no ·.2) (·.1 (Zero.value h r).1)

section
open Kem Kem.Claims Twin.Kem
open Standards.Fips203 (ML_KEM_512)

theorem ek_sizes : ¬∀ m p q key, Whole m p 3520 → List.length key = 800 → (MlKem.Prepared (kemIdle "512") below 1 on
    [[("512", ML_KEM_512), left, m, p, q, key, (⟨"fastpq_mlkem" ++ "512" ++ "_" ++ "encaps_prepared", MlKem.encaps ML_KEM_512, 2, 0⟩ : Use)]]) := fun s =>
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) ((inputs _ (.head _)).2.1 [] (.head _)).1 (ek_samples (P := ML_KEM_512) (.head _))
    (no_encaps (P := ML_KEM_512) (.head _) (Zero.lazy (n := 4) (by decide +kernel))) (.head _) fun m p q k w l => s m p q k w l (.head _)

theorem dk_sizes : ¬∀ m p q key, Whole m p 5632 → List.length key = 1632 → (MlKem.Prepared (kemIdle "512") below 1 on
    [[("512", ML_KEM_512), right, left, m, p, q, key, (⟨"fastpq_mlkem" ++ "512" ++ "_" ++ "decaps_prepared", MlKem.decaps ML_KEM_512, 2, 1⟩ : Use)]]) := fun s =>
  have z : (zeros 32).length = 32 := rfl
  have len := (dk_parts Kem.p512 (Kem.Claims.length_H (ekWith Kem.p512 [])) z).1
  have ends := (ends (P := ML_KEM_512) (length_seedOf (P := ML_KEM_512) (length_ekOf (P := ML_KEM_512) len))).1 (dk_ends (P := Kem.p512) (.head _) (Kem.Claims.length_H (ekWith _ [])) z)
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) len ends
    (no_decaps (P := ML_KEM_512) (.head _) (Zero.lazy (n := 3) (by decide +kernel)) ends ((dk_iff (P := ML_KEM_512) _).1 (dk_valid Kem.p512 z))) (.head _)
    fun m p q k w l => s m p q k w l (.head _)

theorem kem_pair_sizes : ¬∀ m o p q ξ, Whole m o 800 → Whole m p 5632 → List.length ξ = 64 →
    (MlKem.Prepared (kemIdle "512") below 1 on [[("512", ML_KEM_512), right, right, m, o, p, q, ξ]]) := fun s =>
  ungenerated (ξ := zeros 64) (pre := (MlKem.keygen ML_KEM_512).pre) (fails := fun _ => False) (by decide +kernel) rfl ((Twin.Kem.seed_ends (P := ML_KEM_512) _).1 (Kem.Claims.seed_ends (.head _))) id
    fun m o p q ξ w w' l => s m o p q ξ w w' l (.head _)
end

section
open Dsa Dsa.Run Math.Dsa Twin.Dsa
open Standards.Fips204 (ML_DSA_44)

theorem sk_sizes : ¬∀ m p q key, Whole m p 29824 → List.length key = 2560 → (MlDsa.Prepared (dsaIdle "44") below 1 on
    [[("44", ML_DSA_44), left, m, p, q, key, (⟨"fastpq_mldsa" ++ "44" ++ "_" ++ "sign_prepared_mu", MlDsa.signMuC ML_DSA_44, 1, 0⟩ : Use)]]) := fun s =>
  let ⟨_, _, _, _, _, h, _⟩ := signing (.inl rfl)
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) h.1 trivial (no_sign_mu (P := ML_DSA_44) (Zero.lazy (n := 4) (by decide +kernel)) h)
    (.tail _ (.head _)) fun m p q k w l => s m p q k w l (.head _)

theorem pk_sizes : ¬∀ m p q key, Whole m p 23168 → List.length key = 1312 → (MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), right, left, m, p, q, key,
    (⟨"fastpq_mldsa" ++ "44" ++ "_" ++ "verify_prepared_mu", MlDsa.verifyMuC ML_DSA_44, 0, 0⟩ : Use)]]) := fun s =>
  let ⟨_, _, _, l, _, lσ, a, _, c, h, _⟩ := verifying (.inl rfl)
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) l trivial (no_verify_mu (P := ML_DSA_44) (by decide +kernel) l lσ (Dsa.Run.length_H ..) a c h) (.tail _ (.head _))
    fun m p q k w l => s m p q k w l (.head _)

theorem dsa_pair_sizes : ¬∀ m o p q ξ, Whole m o 1312 → Whole m p 29824 → List.length ξ = 32 →
    (MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), right, right, m, o, p, q, ξ]]) := fun s =>
  ungenerated (ξ := zeros 32) (fails := fun i => MlDsa.FallsShort ML_DSA_44 i[0]!) (by decide +kernel) rfl trivial
    (fallsShort_eq (P := ML_DSA_44) ▸ (signing (.inl rfl)).1) fun m o p q ξ w w' l => s m o p q ξ w w' l (.head _)
end

/-! ## Places -/

/-- A key that is no argument stands for anything. -/
theorem beyond {c key} {u : Use} (h : u.ν.sig.params.length ≤ u.j) : StandsFor A B c key u := fun g m args ins p like a at' _ => by
  have l : args.length = u.ν.sig.params.length := a.2.1.1.trans (like.2.1.trans List.length_set)
  rw [List.getElem?_eq_none (by omega)] at at'
  cases at'

/-- A function may return 0 if its contract fails on all valid calls. -/
theorem refusing {c key} {u : Use} (h : Zero A u.f u.ν.sig.params.length)
    (no : ∀ g m args ins, Like (u.at key c.length).sig g → g.Fits m args → g.inCells m args = ins.map cells → (u.at key c.length).fails ins) :
    StandsFor A B c key u := fun g m args ins _ like a _ _ =>
  have l : args.length = u.ν.sig.params.length := a.2.1.1.trans (like.2.1.trans List.length_set)
  ⟨_, _, _, Zero.runs (l ▸ h), .inr ⟨rfl, no g m args ins like a.2.1 a.2.2.2.1, fun _ _ _ _ _ _ _ _ _ => .inl rfl⟩, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩

theorem not_free {n} : ¬isFree (.buffer n 64 [] [] [] false) = true := by cases n <;> exact nofun

section
open Kem Kem.Claims Twin.Kem
open Standards.Fips203 (ML_KEM_512)

/-- With the key as second input, the check of the key reads the message. -/
theorem late_ek {c key} (h : Zero A f 4) : StandsFor A B c key ⟨f, MlKem.encaps ML_KEM_512, 2, 1⟩ := refusing h fun g m args ins like fits i => by
  obtain ⟨_, params, _, _, _⟩ := g
  obtain ⟨-, len, like⟩ := like
  match params, len with
  | [_, _, _, _], _ =>
  cases (like _ (.head _) : _ = _); cases (like _ (.tail _ (.head _)) : _ = _)
  cases ((ite_eq_right not_free).mp (like _ (.tail _ (.tail _ (.head _)))) : _ = _); cases (like _ (.tail _ (.tail _ (.tail _ (.head _)))) : _ = _)
  obtain ⟨len, _, e, -⟩ := fits
  match args, len with
  | [w, x, y, z], _ =>
  cases w <;> cases x <;> cases y <;> cases z <;> cases e
  obtain ⟨s, rfl⟩ : ∃ s, ins = [s] := List.length_eq_one_iff.1 ((List.length_map _).symm.trans (congrArg List.length i).symm)
  exact fun ok => absurd ((read_length (List.cons.inj i).1).trans (of_decide_eq_true (Bool.and_eq_true_iff.1 ((ek_iff (P := ML_KEM_512) s).2 ok)).1)) (by decide)

/-- With the key as first input, the check of the key reads the ciphertext. -/
theorem early_dk {c key} (h : Zero A f 3) : StandsFor A B c key ⟨f, MlKem.decaps ML_KEM_512, 2, 0⟩ := refusing h fun g m args ins like fits i => by
  obtain ⟨_, params, _, _, _⟩ := g
  obtain ⟨-, len, like⟩ := like
  match params, len with
  | [_, _, _], _ =>
  cases (like _ (.head _) : _ = _); cases (like _ (.tail _ (.head _)) : _ = _)
  cases ((ite_eq_right not_free).mp (like _ (.tail _ (.tail _ (.head _)))) : _ = _)
  obtain ⟨len, _, e, -⟩ := fits
  match args, len with
  | [x, y, z], _ =>
  cases x <;> cases y <;> cases z <;> cases e
  obtain ⟨s, rfl⟩ : ∃ s, ins = [s] := List.length_eq_one_iff.1 ((List.length_map _).symm.trans (congrArg List.length i).symm)
  exact fun ok => absurd ((read_length (List.cons.inj i).1).trans (of_decide_eq_true (Bool.and_eq_true_iff.1 ((dk_iff (P := ML_KEM_512) s).2 ok)).1)) (by decide)
end

section
open Twin.Dsa
open Standards.Fips204 (ML_DSA_44)
open Agree.MlDsa (params verifyMu_eq verify_eq)

theorem top : Dsa.normGe [Dsa.bitUnpack (.replicate 576 0) 131071 131072] 130994 = true := by decide +kernel

theorem zero {σ : Bytes} (h : σ.length ≤ 1312) : ((((((fit 2420 σ).toList.drop 32).drop 576).drop 576).drop 576).take 576) = .replicate 576 0 := by
  refine List.ext_getElem (by simp only [List.length_take, List.length_drop, Vector.length_toList, List.length_replicate]; rfl) fun i a b => ?_
  simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList, fit, Vector.getElem_ofFn, List.getElem_replicate]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem refused {P pk μ s} (big : Dsa.normGe (Dsa.sigDecode P s).2.1 (P.γ1 - P.β) = true) : Dsa.verifyMu P pk μ s ≠ some true := fun e => by
  simp only [Dsa.verifyMu] at e
  split at e
  · simp [Option.bind_eq_some_iff, big] at e
  · cases e

/-- A string of the length of a public key, filled up with zeros, is no signature: its last entry of z is γ₁. -/
theorem short {pk μ σ : Bytes} (h : σ.length ≤ 1312) : Dsa.verifyMu (params ML_DSA_44) pk μ (fit 2420 σ).toList ≠ some true := by
  have z := zero h
  generalize (fit 2420 σ).toList = s at z
  refine refused (List.any_eq_true.2 ⟨Dsa.bitUnpack (((((s.drop 32).drop 576).drop 576).drop 576).take 576) 131071 131072, .tail _ (.tail _ (.tail _ (.head _))), ?_⟩)
  rw [z]
  exact (Bool.or_false _).symm.trans top

theorem short_mu {i : List Bytes} (h : i[1]!.length ≤ 1312) : (MlDsa.verifyMuC ML_DSA_44).post i [Top.word 0] :=
  .inr ⟨rfl, .inl fun e => short h ((verifyMu_eq (P := ML_DSA_44) _ _ _).trans e)⟩

theorem short_verify {pk M σ ctx : Bytes} (h : σ.length ≤ 1312) (c : ctx.length < 256) : MlDsa.verify ML_DSA_44 pk M σ ctx ≠ some true := by
  rw [MlDsa.verify, ← verify_eq (P := ML_DSA_44) _ _ _ _ (Nat.le_of_lt_succ c), Dsa.verify, Dsa.verifyInternal]
  exact short h

theorem short_message {i : List Bytes} (h : i[1]!.length ≤ 1312) : (MlDsa.verifyMessage ML_DSA_44).post i [Top.word 0] :=
  if c : i[4]!.length < 256 then (ite_eq_left c).mpr (.inr ⟨rfl, .inl (short_verify h c)⟩) else (ite_eq_right c).mpr rfl

def silent : Param → Bool
  | .buffer _ _ _ l _ _ => l.isEmpty
  | _ => true

/-- A function may return 0 if its contract has no other result and admits the status 0 on all valid calls. -/
theorem answering {c key} {u : Use} (h : Zero A u.f u.ν.sig.params.length) (st : u.ν.sig.status = true)
    (quiet : ∀ n, (u.at key n).sig.params.all silent = true)
    (ok : ∀ g m args ins, Like (u.at key c.length).sig g → g.Fits m args → g.inCells m args = ins.map cells → (u.at key c.length).post ins [Top.word 0]) :
    StandsFor A B c key u := fun g m args ins _ like a _ _ => by
  have l : args.length = u.ν.sig.params.length := a.2.1.1.trans (like.2.1.trans List.length_set)
  have s : g.status = true := like.1.trans st
  refine ⟨_, _, _, Zero.runs (l ▸ h), .inl ⟨[Top.word 0], ok g m args ins like a.2.1 a.2.2.2.1, ?_, ?_⟩, rfl, fun _ => rfl, fun _ _ => .inl rfl⟩
  · dsimp only [Sig.outCells]
    rw [s, List.flatMap_eq_nil_iff.2]; · rfl
    intro (p, v) hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.of_mem_zip hx).1
    have hi' : i < (u.at key c.length).sig.params.length := like.2.1 ▸ hi
    have k := like.2.2 (_, _) (List.mem_iff_getElem.2 ⟨i, by rw [List.length_zip]; omega, List.getElem_zip⟩)
    have q := List.all_eq_true.1 (quiet c.length) _ (List.getElem_mem hi')
    have : silent g.params[i] = true := by
      split at k
      · obtain ⟨n, k⟩ := k; rw [show g.params[i] = _ from k]; rfl
      · rw [show g.params[i] = _ from k]; exact q
    generalize g.params[i] = p at this
    cases p <;> cases v <;> first | rfl | simp_all [silent]
  · dsimp only; rw [s]; exact ⟨0, by decide, rfl⟩

/-- The first input has the length of the first parameter. -/
theorem first_length {g₀ g : Sig} {l args} {ins : List Bytes} (e : g₀.params = .input 1312 :: l) (like : Like g₀ g) (fits : g.Fits m args)
    (i : g.inCells m args = ins.map cells) : ins[0]!.length ≤ 1312 := by
  obtain ⟨_, params, _, _, _⟩ := g
  obtain ⟨-, len, like⟩ := like
  rw [e] at len like
  match params, len with
  | _ :: _, _ =>
  cases (like _ (.head _) : _ = _)
  obtain ⟨len, _, e, -⟩ := fits
  match args, len, ins with
  | _, _, [] => exact Nat.zero_le _
  | .ptr _ :: _, _, _ :: _ => exact Nat.le_of_eq (read_length (List.cons.inj i).1).symm
  | .int _ :: _, _, _ :: _ | .unset :: _, _, _ :: _ | .fn _ :: _, _, _ :: _ => cases e

theorem second {key : Bytes} (h : key.length = 1312) : ∀ x : List Bytes, (x.insertIdx 1 key)[1]!.length ≤ 1312
  | [] => Nat.zero_le _
  | _ :: _ => Nat.le_of_eq h

/-- With the key as second input or in the place of the signature, a public key is read as the signature. -/
theorem late_pk_mu {c key} (h : Zero A f 3) (l : key.length = 1312) : StandsFor A B c key ⟨f, MlDsa.verifyMuC ML_DSA_44, 0, 1⟩ :=
  answering h rfl (fun _ => rfl) fun _ _ _ _ _ _ _ => short_mu (second l _)
theorem late_pk {c key} (h : Zero A f 6) (l : key.length = 1312) : StandsFor A B c key ⟨f, MlDsa.verifyMessage ML_DSA_44, 0, 1⟩ :=
  answering h rfl (fun _ => rfl) fun _ _ _ _ _ _ _ => short_message (second l _)
theorem moved_pk_mu {c key j} (h : Zero A f 3) : StandsFor A B c key ⟨f, MlDsa.verifyMuC ML_DSA_44, j + 1, 0⟩ :=
  answering h rfl (fun _ => by rcases j with _ | _ | _ <;> rfl) fun _ _ _ _ a b c => short_mu (first_length rfl a b c)
theorem moved_pk {c key} (h : Zero A f 6) : StandsFor A B c key ⟨f, MlDsa.verifyMessage ML_DSA_44, 1, 0⟩ :=
  answering h rfl (fun _ => rfl) fun _ _ _ _ a b c => short_message (first_length rfl a b c)
end

/-- After an edit, the functions that return 0 meet what is listed under the name, or nothing listed meets the premise of the control. -/
macro_rules | `(tactic| deny) => `(tactic| (
  refine fun h => h fun _ _ _ _ u named _ valid => ⟨_, _, _, Zero.runs (by dsimp only [List.length]; decide +kernel), fun listed => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  (first | subst listed | (rcases listed with listed | listed <;> subst listed)) <;> first
    | exact absurd named (by decide +kernel)
    | exact beyond (by decide +kernel)
    | exact late_ek (by decide +kernel)
    | exact early_dk (by decide +kernel)
    | exact late_pk_mu (by decide +kernel) (read_length (List.cons.inj valid.2.2.2.1).1).symm
    | exact late_pk (by decide +kernel) (read_length (List.cons.inj valid.2.2.2.1).1).symm
    | exact moved_pk_mu (by decide +kernel)
    | exact moved_pk (by decide +kernel)))

section
open Standards.Fips203 (ML_KEM_512)
open Standards.Fips204 (ML_DSA_44)

theorem encaps : ¬∀ m p q key (u : Use), u.f = "fastpq_mlkem512_encaps_prepared" →
    (MlKem.Prepared (kemIdle "512") below 1 on [[("512", ML_KEM_512), left, m, p, q, key, u]]) := fun s => ek512 fun m p q k => s m p q k _ (by decide)
theorem decaps : ¬∀ m p q key (u : Use), u.f = "fastpq_mlkem512_decaps_prepared" →
    (MlKem.Prepared (kemIdle "512") below 1 on [[("512", ML_KEM_512), right, left, m, p, q, key, u]]) := fun s => dk512 fun m p q k => s m p q k _ (by decide)
theorem sign : ¬∀ m p q key (u : Use), u.f = "fastpq_mldsa44_sign_prepared" →
    (MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), left, m, p, q, key, u]]) := fun s => sign44 fun m p q k => s m p q k _ (by decide)
theorem sign_mu : ¬∀ m p q key (u : Use), u.f = "fastpq_mldsa44_sign_prepared_mu" →
    (MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), left, m, p, q, key, u]]) := fun s => mu44 fun m p q k => s m p q k _ (by decide)
theorem verify : ¬∀ m p q key (u : Use), u.f = "fastpq_mldsa44_verify_prepared" →
    (MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), right, left, m, p, q, key, u]]) := fun s => verify44 fun m p q k => s m p q k _ (by decide)
theorem verify_mu : ¬∀ m p q key (u : Use), u.f = "fastpq_mldsa44_verify_prepared_mu" →
    (MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), right, left, m, p, q, key, u]]) := fun s => verify_mu44 fun m p q k => s m p q k _ (by decide)

/-- The name, the number of parameters of the contract and the places of the key. Controls with this premise only repeat the list. -/
abbrev Listed (u : Use) (f : String) (n j i : Nat) : Prop := u.f = f ∧ u.ν.sig.params.length = n ∧ u.j = j ∧ u.i = i

theorem encaps_listed : ¬∀ m p q key (u : Use), Listed u "fastpq_mlkem512_encaps_prepared" 4 2 0 →
    (MlKem.Prepared (kemIdle "512") below 1 on [[("512", ML_KEM_512), left, m, p, q, key, u]]) := fun s => ek512 fun m p q k => s m p q k _ ⟨by decide, rfl, rfl, rfl⟩
theorem decaps_listed : ¬∀ m p q key (u : Use), Listed u "fastpq_mlkem512_decaps_prepared" 3 2 1 →
    (MlKem.Prepared (kemIdle "512") below 1 on [[("512", ML_KEM_512), right, left, m, p, q, key, u]]) := fun s => dk512 fun m p q k => s m p q k _ ⟨by decide, rfl, rfl, rfl⟩
theorem sign_listed : ¬∀ m p q key (u : Use), Listed u "fastpq_mldsa44_sign_prepared" 7 1 0 →
    (MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), left, m, p, q, key, u]]) := fun s => sign44 fun m p q k => s m p q k _ ⟨by decide, rfl, rfl, rfl⟩
theorem sign_mu_listed : ¬∀ m p q key (u : Use), Listed u "fastpq_mldsa44_sign_prepared_mu" 4 1 0 →
    (MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), left, m, p, q, key, u]]) := fun s => mu44 fun m p q k => s m p q k _ ⟨by decide, rfl, rfl, rfl⟩
theorem verify_listed : ¬∀ m p q key (u : Use), Listed u "fastpq_mldsa44_verify_prepared" 6 0 0 →
    (MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), right, left, m, p, q, key, u]]) := fun s => verify44 fun m p q k => s m p q k _ ⟨by decide, rfl, rfl, rfl⟩
theorem verify_mu_listed : ¬∀ m p q key (u : Use), Listed u "fastpq_mldsa44_verify_prepared_mu" 3 0 0 →
    (MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), right, left, m, p, q, key, u]]) := fun s => verify_mu44 fun m p q k => s m p q k _ ⟨by decide, rfl, rfl, rfl⟩
end

end PQ.Isolated.Places
