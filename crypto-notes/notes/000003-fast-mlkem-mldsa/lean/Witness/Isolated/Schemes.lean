import Witness.Isolated.Runs
import Witness.Claims.Sequences
import Witness.Claims.KemContracts
import Proof.Twin.DsaSame
/-! # The parts of the claim `prepared`, refused for functions that do nothing or write the public key only -/
set_option synthInstance.maxSize 100000
set_option maxRecDepth 100000
namespace PQ.Isolated.Schemes
open NistP.Edge Controls Api Api.Claims Spec

/-- Functions with the given numbers of parameters that return 0. -/
def idle (l : List (String × Nat)) : Arch := x86 ⟨l.map fun e => (e.1, ⟨e.2, e.2, .ret (.num 0)⟩), []⟩

variable {A : Arch} {B : Below} {cpu : Nat} {f : String}

def Zero (A : Arch) (f : String) (n : Nat) : Prop := A.text.funcs.lookup f = some ⟨n, n, .ret (.num 0)⟩
instance {n} : Decidable (Zero A f n) := by delta Zero; infer_instance

theorem Zero.lazy {n} (h : Zero A f n) : Lazy A f := ⟨_, h, .inr ⟨0, rfl⟩⟩

theorem Zero.ev {args m X Λ} (h : Zero A f args.length) : Ev A.text X Λ (.call f args) #[] m (.ok [.int 0]) #[] m [.call f []] := by
  have := Ev.inside (X := X) (Λ := Λ) (v := #[]) (m := m) h rfl (Nat.le_refl _)
    (.op (c := .ret (.num 0)) (e := .error _) rfl (.cons (.op (e := .ok _) rfl .nil rfl) .nil) rfl) rfl
  rwa [Mem.shrink_size] at this

theorem Zero.runs {args m} (h : Zero A f args.length) : Runs A B f args m (.int 0) m [.call f []] :=
  ⟨fun _ _ _ => none, fun _ _ _ => [], nofun, h.ev⟩

theorem Zero.value {args m v m' l} (h : Zero A f args.length) (r : Runs A B f args m v m' l) : v = .int 0 ∧ m' = m :=
  let ⟨_, _, _, ev⟩ := r
  let ⟨a, _, b, _⟩ := ev.det h.ev
  ⟨by cases a; rfl, b⟩

instance {α} {e : String × α} {l : List (String × α)} : Denied (e ∈ l) := Denied.of (q := e.1 ∈ l.map (·.1)) (List.mem_map_of_mem ·)
instance {u : Use} {l : List Use} : Denied (u ∈ l) := Denied.of (q := u.f ∈ l.map (·.f)) (List.mem_map_of_mem ·)

/-- The parameter set or the function on prepared keys is not listed, no call is valid, or the function may return 0. -/
macro_rules | `(tactic| deny) => `(tactic| (
  refine fun h => h ?_
  repeat first | intro _ | (delta Generates; intro _)
  first
    | rename_i listed _; exact absurd listed (Denied.sound (by decide +kernel))
    | rename_i valid; exact False.elim valid.2.2.2.2
    | exact ⟨_, _, _, Zero.runs (by dsimp only [List.length]; decide +kernel), fun h => absurd h (Denied.sound (by decide +kernel))⟩
    | exact ⟨_, _, _, Zero.runs (by dsimp only [List.length]; decide +kernel), .inl ⟨rfl, trivial⟩⟩))

/-- A preparation that writes nothing does not serve `u`. -/
theorem unprepared {n size pre key} {u : Use} {p₀ : Prop} (h : Lazy A f) (len : List.length key = size) (ok : pre [key]) (no : ¬StandsFor A B (blank n) key u)
    (hu : p₀) : ¬∀ m p q key, (taking [.scratch n, .input size] pre).Admits B.P m [.ptr p, .ptr q] [key] →
      ∃ v m' l, Runs A B f [.int cpu, .ptr p, .ptr q] m v m' l ∧ (p₀ → StandsFor A B (m'.read p n) key u) := fun s =>
  not_prepares (uses := [u]) h len ok (.head _) no fun m p q k a =>
    let ⟨v, m', l, r, k⟩ := s m p q k a; ⟨v, m', l, r, List.forall_mem_singleton.2 (k hu)⟩

/-- A generation that returns 0 fails where no failure is allowed. -/
theorem ungenerated {size n seed pre fails Pair uses ξ} (h : Zero A f 4) (len : List.length ξ = seed) (ok : pre [ξ]) (no : ¬fails [ξ]) :
    ¬Generates A B cpu f size n seed pre fails Pair uses := fun s => by
  have r : Ready (taking [.output size, .scratch n, .input seed] pre).sig.params [blank size, blank n, cells ξ] :=
    blanks (by decide) (blanks (by decide) (strings len (l := []) (c := []) trivial))
  obtain ⟨m, args, a, b, d, t, same⟩ := r.call B.P
  match args, t with
  | [.ptr o, .ptr p, .ptr q], t =>
    obtain ⟨_, _, _, r, k⟩ := s m o p q ξ ⟨a, b, d, (t.sees (g := (taking [.output size, .scratch n, .input seed] pre).sig)).1.trans (by
      rw [same]; exact congrArg ([·]) (view_whole ((length_cells _).trans len))), ok⟩
    exact k.elim (no ·.2) (·.1 (Zero.value h r).1)

/-! ## ML-KEM -/

section
open Kem Kem.Claims Twin.Kem
open Standards.Fips203 (ParameterSet ML_KEM_512 ML_KEM_1024)

def kemIdle (s : String) : Arch :=
  idle ([("prepare_ek", 3), ("prepare_dk", 3), ("keygen_prepared", 4), ("encaps_prepared", 4), ("decaps_prepared", 3)].map fun e => ("fastpq_mlkem" ++ s ++ "_" ++ e.1, e.2))

theorem ek_samples {P} (mem : params P ∈ sets) : MlKem.Ends P (MlKem.seedOf P (ekWith (params P) [])) :=
  (ends (length_seedOf ((inputs _ mem).2.1 [] (.head _)).1)).1 (ek_ends mem (.head _))

theorem no_encaps {P n} (mem : params P ∈ sets) (k : Lazy A f) : ¬StandsFor A B (blank n) (ekWith (params P) []) ⟨f, MlKem.encaps P, 2, 0⟩ :=
  not_stands (k := ctSize (params P)) (l := [.output 32, .buffer n 64 [] [] [] false, .input 32])
    (c := [blank 32, blank n, cells (zeros 32)]) (ins := [zeros 32]) k (inputs _ mem).2.2.2.2.2 rfl
    (blanks (by decide) (blanks (by decide) (blanks (by decide) (strings List.length_replicate (l := []) (c := []) trivial))))
    (congrArg ([·]) (view_whole (length_cells _))) (ek_samples mem) (· ((ek_iff _).1 (ek_valid mem (.head _))))
    fun | _, [.ptr _, .ptr _, .ptr p, .ptr _], _, e => ⟨p, rfl, (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1⟩

theorem no_decaps {P n dk} (mem : params P ∈ sets) (k : Lazy A f) (ends : MlKem.Ends P (MlKem.seedOf P (MlKem.ekOf P dk))) (ok : MlKem.dkValid P dk) :
    ¬StandsFor A B (blank n) dk ⟨f, MlKem.decaps P, 2, 1⟩ :=
  have l := (inputs _ mem).2.2.2.2.1 0 (.head _)
  not_stands (k := 32) (l := [.input (ctSize (params P)) 1 true, .buffer n 64 [] [] [] false])
    (c := [cells (ctWith (params P) 0), blank n]) (ins := [ctWith (params P) 0]) k (by decide) rfl
    (blanks (by decide) ⟨⟨Nat.one_pos, (length_cells _).trans l, plain_cells _⟩, blanks (by decide) (l := []) (c := []) trivial⟩)
    (congrArg ([·]) (view_whole ((length_cells _).trans l))) ends (· ok)
    fun | _, [.ptr _, .ptr _, .ptr p], _, e => ⟨p, rfl, (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1⟩

abbrev PreparesEk (s : String) (P : ParameterSet) : Prop := ∀ m p q key, MlKem.Prepared (kemIdle s) below 1 on
  [[(s, P), left, m, p, q, key, (⟨"fastpq_mlkem" ++ s ++ "_" ++ "encaps_prepared", MlKem.encaps P, 2, 0⟩ : Use)]]

theorem ek512 : ¬PreparesEk "512" ML_KEM_512 := fun s =>
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) ((inputs _ (.head _)).2.1 [] (.head _)).1 (ek_samples (P := ML_KEM_512) (.head _))
    (no_encaps (P := ML_KEM_512) (.head _) (Zero.lazy (n := 4) (by decide +kernel))) (.head _) fun m p q k => s m p q k (.head _)

theorem ek1024 : ¬PreparesEk "1024" ML_KEM_1024 := fun s =>
  have mem : params ML_KEM_1024 ∈ sets := .tail _ (.tail _ (.head _))
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) ((inputs _ mem).2.1 [] (.head _)).1 (ek_samples mem)
    (no_encaps mem (Zero.lazy (n := 4) (by decide +kernel))) (.head _) fun m p q k => s m p q k (.tail _ (.tail _ (.head _)))

theorem dk512 : ¬∀ m p q key, MlKem.Prepared (kemIdle "512") below 1 on
    [[("512", ML_KEM_512), right, left, m, p, q, key, (⟨"fastpq_mlkem" ++ "512" ++ "_" ++ "decaps_prepared", MlKem.decaps ML_KEM_512, 2, 1⟩ : Use)]] := fun s =>
  have z : (zeros 32).length = 32 := rfl
  have len := (dk_parts Kem.p512 (Kem.Claims.length_H (ekWith Kem.p512 [])) z).1
  have ends := (ends (P := ML_KEM_512) (length_seedOf (P := ML_KEM_512) (length_ekOf (P := ML_KEM_512) len))).1 (dk_ends (P := Kem.p512) (.head _) (Kem.Claims.length_H (ekWith _ [])) z)
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) len ends
    (no_decaps (P := ML_KEM_512) (.head _) (Zero.lazy (n := 3) (by decide +kernel)) ends ((dk_iff (P := ML_KEM_512) _).1 (dk_valid Kem.p512 z))) (.head _) fun m p q k => s m p q k (.head _)

theorem pair512 : ¬(MlKem.Prepared (kemIdle "512") below 1 on [[("512", ML_KEM_512), right, right]]) := fun s =>
  absurd (s (.head _)) (ungenerated (ξ := zeros 64) (by decide +kernel) rfl ((Twin.Kem.seed_ends (P := ML_KEM_512) _).1 (Kem.Claims.seed_ends (.head _))) id)

theorem generated {P d z ek dk} (lz : List.length z = 32) (h : Kem.KeyGen P d z ek dk) :
    ek.length = ekSize P ∧ Ends P (Kem.seedOf P (Kem.ekOf P dk)) ∧ Kem.dkValid P dk := by
  have seed := Tight.KeyGen.seed h
  obtain ⟨A, a, e⟩ := h
  have n (η σ i) : (Spec.Kem.ntt (Spec.Kem.noise η σ i)).length = 256 := by
    rw [Math.Kem.ntt_layers _ (by simp [Spec.Kem.noise, Kem.samplePolyCBD])]; simp [Math.Kem.lens]
  have l : (seeds P d).1.length = 32 := by simp [seeds, G, sha3, take]
  obtain ⟨t, et, lt⟩ : ∃ t : Bytes, ek = t ++ (seeds P d).1 ∧ t.length = 384 * P.k := by
    refine ⟨_, (Prod.mk.inj e).1, (Tight.length_encoded fun f m => ?_).trans (by simp)⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
    rw [Kem.add, List.length_zipWith, Tight.length_dot, getElem!_pos _ _ (by simpa using hi), List.getElem_map, n]; rfl
  have le : ek.length = 384 * P.k + 32 := by rw [et, List.length_append, lt, l]
  obtain ⟨s, rfl, ls⟩ : ∃ s : Bytes, dk = s ++ ek ++ Kem.H ek ++ z ∧ s.length = 384 * P.k := by
    refine ⟨(pkeKeyGen P A d).2, ?_, (Tight.length_encoded fun f m => ?_).trans (by simp)⟩
    · rw [show ek = (pkeKeyGen P A d).1 from (Prod.mk.inj e).1]; exact (Prod.mk.inj e).2
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact n ..
  have lh := Kem.Claims.length_H ek
  have e₁ : Kem.ekOf P (s ++ ek ++ Kem.H ek ++ z) = ek := by
    rw [Kem.ekOf, Spec.Kem.slice, List.append_assoc (s ++ ek), List.take_left' (by simp; omega), List.drop_left' ls]
  have e₂ : Kem.hashOf P (s ++ ek ++ Kem.H ek ++ z) = Kem.H ek := by
    rw [Kem.hashOf, Spec.Kem.slice, List.take_left' (by simp; omega), List.drop_left' (by simp; omega)]
  exact ⟨le, by rw [e₁, seed]; exact ⟨A, a⟩, by rw [Kem.dkValid, e₁, e₂]; simp [le, ls, lh, lz]; omega⟩

theorem generated' {P d z ek dk} (ld : List.length d = 32) (lz : List.length z = 32) (h : MlKem.KeyGen P d z ek dk) :
    ek.length = MlKem.ekSize P ∧ MlKem.Ends P (MlKem.seedOf P (MlKem.ekOf P dk)) ∧ MlKem.dkValid P dk :=
  let ⟨a, b, c⟩ := generated lz ((keyGen ld lz).2 h); ⟨a, (ends (length_seedOf (length_ekOf (length_dk h)))).1 b, (dk_iff _).1 c⟩

/-- Writes the public key that `key` gives for the seed, and nothing else. -/
def writes (key : Bytes → Bytes) (seed : Nat) : Outside
  | _, [_, .ptr o, _, .ptr q], m => some (.int 1, m.write o (cells (key (Controls.contents (m.read q seed)))))
  | _, _, _ => none

theorem answered {X args m v m' l} (no : A.text.funcs.lookup f = none ∧ f ∉ enters ∧ f ∉ leaves) (r : Runs A (over X) f args m v m' l) :
    X f args m = some (v, m') := by
  obtain ⟨_, _, x, ev⟩ := r
  cases ev with
  | inside h => cases h.symm.trans no.1
  | outside _ h =>
    have := x _ _ _ _ _ h
    rw [Answers, ite_eq_right no.2.1, ite_eq_right no.2.2] at this
    exact (external this).1

theorem written {key size n seed pre m o p q ξ} (no : A.text.funcs.lookup f = none ∧ f ∉ enters ∧ f ∉ leaves) (len : (key ξ).length = size)
    (a : (taking [.output size, .scratch n, .input seed] pre).Admits (over (writes key seed)).P m [.ptr o, .ptr p, .ptr q] [ξ]) :
    let m' := m.write o (cells (key ξ))
    Runs A (over (writes key seed)) f [.int cpu, .ptr o, .ptr p, .ptr q] m (.int 1) m' [.call f [.int cpu, .ptr o, .ptr p, .ptr q], .call f [.int cpu, .ptr o, .ptr p, .ptr q]] ∧
      m'.read o size = cells (key ξ) ∧ m'.read p n = m.read p n := by
  obtain ⟨-, ⟨-, _, e, ok, ap⟩, -, i, -⟩ := a
  cases e
  have i : m.read q seed = cells ξ := (List.cons.inj i).1
  have x : writes key seed f [.int cpu, .ptr o, .ptr p, .ptr q] m = some (.int 1, m.write o (cells (key ξ))) := by
    simp only [writes, i, contents_cells]
  have ap : o.apart size p n = true := (List.pairwise_cons.1 ap).1 ⟨p, n, 64, true⟩ (by simp) rfl
  have ok := (Mem.ok_iff ..).1 (ok _ (.head _)).1
  have l := (length_cells _).trans len
  refine ⟨⟨fun g a n => if g = f then writes key seed g a n else none, fun g a _ => [.call g a], fun g a n w n' h => ?_, .outside no.1 ((ite_eq_left rfl).trans x)⟩,
    ?_, Mem.read_write_apart _ _ _ _ _ (by simp [Ptr.apart] at ap; omega)⟩
  · dsimp only at h; split at h
    · subst g; rw [Answers, ite_eq_right no.2.1, ite_eq_right no.2.2]; exact .outside (Λ := fun _ _ _ => []) rfl h
    · cases h
  · rw [Mem.read_write_in _ _ _ _ _ rfl (Nat.le_refl _) (by omega) (by simp only [widen] at ok; simp at ok; omega), Nat.sub_self, List.drop_zero, ← l, List.take_length]

noncomputable def ekOfSeed (ξ : Bytes) : Bytes := Classical.epsilon fun ek => ∃ dk, (MlKem.keygen ML_KEM_512).post [ξ] [ek, dk]
def lazyDecaps : Arch := idle [("fastpq_mlkem512_decaps_prepared", 3)]

theorem seeded {ξ : Bytes} (l : ξ.length = 64) (h : (MlKem.keygen ML_KEM_512).pre [ξ]) :
    (ekOfSeed ξ).length = MlKem.ekSize ML_KEM_512 ∧ ∃ dk, (MlKem.keygen ML_KEM_512).post [ξ] [ekOfSeed ξ, dk] :=
  have ⟨dk, k⟩ := Classical.epsilon_spec (p := fun ek => ∃ dk, (MlKem.keygen ML_KEM_512).post [ξ] [ek, dk]) 
    (let ⟨A, a⟩ := (Twin.Kem.seed_ends _).2 h; ⟨_, _, (keyGen (halves l).1 (halves l).2).1 ⟨A, a, rfl⟩⟩)
  ⟨(generated' (halves l).1 (halves l).2 k).1, dk, k⟩

/-- The public key is right. -/
theorem public_only {n} : Generates lazyDecaps (over (writes ekOfSeed 64)) 1 "fastpq_mlkem512_keygen_prepared" (MlKem.ekSize ML_KEM_512) n 64 (MlKem.keygen ML_KEM_512).pre
    (fun _ => False) (fun ξ ek dk => (MlKem.keygen ML_KEM_512).post [ξ] [ek, dk]) [] := fun m o p q ξ a =>
  have l : ξ.length = 64 := (length_cells ξ).symm.trans ((congrArg List.length (List.cons.inj a.2.2.2.1).1).symm.trans (by simp [spanCells, Mem.read]))
  have ⟨len, dk, k⟩ := seeded l a.2.2.2.2
  have ⟨r, w, _⟩ := written (by decide +kernel) len a
  ⟨_, _, _, r, .inr ⟨nofun, _, dk, k, w, nofun⟩⟩

macro_rules | `(tactic| deny) => `(tactic| first | exact fun h => h fun _ => public_only | fail)

/-- The prepared key is not written. -/
theorem public512 : ¬(MlKem.Prepared lazyDecaps (over (writes ekOfSeed 64)) 1 on [[("512", ML_KEM_512), right, right]]) := fun s => by
  let g := (taking [.output (MlKem.ekSize ML_KEM_512), .scratch (MlKem.dkRoom ML_KEM_512), .input 64] (MlKem.keygen ML_KEM_512).pre).sig
  have r : Ready g.params [blank (MlKem.ekSize ML_KEM_512), blank (MlKem.dkRoom ML_KEM_512), cells (zeros 64)] :=
    blanks (by decide) (blanks (by decide) (strings rfl (l := []) (c := []) trivial))
  obtain ⟨m, args, a, b, d, t, same⟩ := r.call (over (writes ekOfSeed 64)).P
  match args, t with
  | [.ptr o, .ptr p, .ptr q], t =>
    have a : (taking g.params (MlKem.keygen ML_KEM_512).pre).Admits (over (writes ekOfSeed 64)).P m [.ptr o, .ptr p, .ptr q] [zeros 64] := ⟨a, b, d, (t.sees (g := g)).1.trans (by
      rw [same]; exact congrArg ([·]) (view_whole (length_cells _))), (Twin.Kem.seed_ends (P := ML_KEM_512) _).1 (Kem.Claims.seed_ends (.head _))⟩
    obtain ⟨_, m', _, r, ⟨-, k⟩ | ⟨-, _, sk, k, -, u⟩⟩ := s (.head _) m o p q _ a
    · exact k
    obtain ⟨r', -, w⟩ := written (A := lazyDecaps) (f := "fastpq_mlkem512_keygen_prepared") (cpu := 1) (by decide +kernel) (seeded rfl a.2.2.2.2).1 a
    cases (answered (f := "fastpq_mlkem512_keygen_prepared") (by decide +kernel) r).symm.trans (answered (by decide +kernel) r')
    have ⟨_, ends, ok⟩ := generated' (d := (zeros 64).take 32) (z := (zeros 64).drop 32) rfl rfl k
    have u := u _ (.head _)
    rw [show Mem.read _ p _ = _ from w, show m.read p _ = blank _ from (List.cons.inj (List.cons.inj same).2).1] at u
    exact no_decaps (P := ML_KEM_512) (.head _) (Zero.lazy (n := 3) (by decide +kernel)) ends ok u
end

/-! ## ML-DSA -/

section
open Dsa Dsa.Run Math.Dsa Twin.Dsa
open Standards.Fips204 (ParameterSet ML_DSA_44 ML_DSA_87)
open Agree.MlDsa (params)

def dsaIdle (s : String) : Arch :=
  idle ([("prepare_sk", 3), ("prepare_pk", 3), ("keygen_prepared", 4), ("sign_prepared", 7), ("sign_prepared_mu", 4), ("verify_prepared", 6), ("verify_prepared_mu", 3)].map
    fun e => ("fastpq_mldsa" ++ s ++ "_" ++ e.1, e.2))

theorem no_sign_mu {P n sk σ} (k : Lazy A f) (h : Signed (params P) sk σ) : ¬StandsFor A B (blank n) sk ⟨f, MlDsa.signMuC P, 1, 0⟩ :=
  have l : message.length = 64 := Dsa.Run.length_H _ _
  not_stands (k := MlDsa.sigBytes P) (l := [.buffer n 64 [] [] [] false, .input 64, .input 32])
    (c := [blank n, cells message, cells (zeros 32)]) (ins := [message, zeros 32]) k sig_pos rfl
    (blanks (by decide) (blanks (by decide) (strings l (strings List.length_replicate (l := []) (c := []) trivial))))
    (show [view (cells message) (0, 64), view (cells (zeros 32)) (0, 32)] = [_, _] by
      rw [view_whole ((length_cells _).trans l), view_whole ((length_cells _).trans (length_zeros _))])
    trivial (h.2.2.2.2.1 <| (refuses_iff h.1 l).2 ·)
    fun | _, [.ptr _, .ptr p, .ptr _, .ptr _], _, e => ⟨p, rfl, (List.cons.inj (List.cons.inj e).2).1⟩

theorem no_sign {P n sk σ} (k : Lazy A f) (h : Signed (params P) sk σ) : ¬StandsFor A B (blank n) sk ⟨f, MlDsa.signC P, 1, 0⟩ :=
  have w : ∃ b : Bytes, b.length = 8 ∧ cells (Top.word 0) = cells b := ⟨_, rfl, rfl⟩
  not_stands (k := MlDsa.sigBytes P) (l := [.buffer n 64 [] [] [] false, .free, .word true, .free, .word true, .input 32])
    (c := [blank n, [], cells (Top.word 0), [], cells (Top.word 0), cells (zeros 32)]) (ins := [[], Top.word 0, [], Top.word 0, zeros 32]) k sig_pos rfl
    (blanks (by decide) (blanks (by decide) ⟨⟨by decide, rfl, nofun⟩, w, ⟨by decide, rfl, nofun⟩, w,
      strings List.length_replicate (l := []) (c := []) trivial⟩))
    rfl ⟨rfl, rfl⟩ (fun k => k.elim (fun k => absurd (show 256 ≤ 0 from k) (by decide)) fun k => h.2.2.2.2.1 (by
      rw [message, ← h.2.2.2.1]; exact mu_eq ▸ (refuses_iff h.1 (length_mu ..)).2 k))
    fun | _, [.ptr _, .ptr p, .ptr _, _, .ptr _, _, .ptr _], _, e => ⟨p, rfl, (List.cons.inj (List.cons.inj e).2).1⟩

/-- A function that returns 0 refuses a valid signature. -/
theorem no_verify {P n pk σ} (k : Zero A f 6) (l : pk.length = MlDsa.pkBytes P) (lσ : σ.length = MlDsa.sigBytes P) (a : FullA (params P) (part pk 0 32))
    (c : FullC (params P) (part σ 0 (P.lam / 4))) (h : Dsa.verifyMu (params P) pk (digest pk) σ = some true) :
    ¬StandsFor A B (blank n) pk ⟨f, MlDsa.verifyMessage P, 0, 0⟩ := fun s => by
  have w : ∃ b : Bytes, b.length = 8 ∧ cells (Top.word 0) = cells b := ⟨_, rfl, rfl⟩
  let g := (Use.at ⟨f, MlDsa.verifyMessage P, 0, 0⟩ pk n).sig
  have r : Ready g.params [blank n, cells σ, [], cells (Top.word 0), [], cells (Top.word 0)] :=
    blanks (by decide) (strings lσ ⟨⟨by decide, rfl, nofun⟩, w, ⟨by decide, rfl, nofun⟩, w, trivial⟩)
  obtain ⟨m, args, x, y, d, t, same⟩ := r.call B.P
  rw [StandsFor, length_blank] at s
  match args, t with
  | [.ptr p, .ptr _, .ptr _, _, .ptr _, _], t =>
    obtain ⟨v, m', _, r, ⟨outs, post, o, -⟩ | ⟨-, bad, -⟩, -⟩ := s g m _ [σ, [], Top.word 0, [], Top.word 0] p (like_refl _)
      ⟨x, y, d, (t.sees (g := g)).1.trans (by rw [same]; exact congrArg (· :: _) (view_whole ((length_cells _).trans lσ))), rfl, rfl⟩ rfl
      (List.cons.inj same).1
    · obtain ⟨rfl, rfl⟩ := Zero.value k r
      cases (List.map_inj_right fun _ _ => cells_inj).1 (show [Top.word 0].map cells = outs.map cells from o)
      rcases (show MlDsa.Returns P _ pk σ 0 from post) with ⟨e, -⟩ | ⟨-, e | e | e⟩
      · cases e
      · exact e ((verify_same l lσ (ctx := []) (by decide)).symm.trans h)
      · exact e (fullA_eq ▸ a)
      · exact e (fullC_eq ▸ c)
    · exact bad

theorem no_verify_mu {P n pk σ μ} (k : Zero A f 3) (l : pk.length = MlDsa.pkBytes P) (lσ : σ.length = MlDsa.sigBytes P) (lμ : μ.length = 64)
    (a : FullA (params P) (part pk 0 32)) (c : FullC (params P) (part σ 0 (P.lam / 4))) (h : Dsa.verifyMu (params P) pk μ σ = some true) :
    ¬StandsFor A B (blank n) pk ⟨f, MlDsa.verifyMuC P, 0, 0⟩ := fun s => by
  let g := (Use.at ⟨f, MlDsa.verifyMuC P, 0, 0⟩ pk n).sig
  have r : Ready g.params [blank n, cells σ, cells μ] := blanks (by decide) (strings lσ (strings lμ (l := []) (c := []) trivial))
  obtain ⟨m, args, x, y, d, t, same⟩ := r.call B.P
  rw [StandsFor, length_blank] at s
  match args, t with
  | [.ptr p, .ptr _, .ptr _], t =>
    obtain ⟨v, m', _, r, ⟨outs, post, o, -⟩ | ⟨-, bad, -⟩, -⟩ := s g m _ [σ, μ] p (like_refl _)
      ⟨x, y, d, (t.sees (g := g)).1.trans (by
        rw [same]; exact List.cons_eq_cons.2 ⟨view_whole ((length_cells _).trans lσ), congrArg ([·]) (view_whole ((length_cells _).trans lμ))⟩), trivial⟩ rfl
      (List.cons.inj same).1
    · obtain ⟨rfl, rfl⟩ := Zero.value k r
      cases (List.map_inj_right fun _ _ => cells_inj).1 (show [Top.word 0].map cells = outs.map cells from o)
      rcases (show MlDsa.Returns P _ pk σ 0 from post) with ⟨e, -⟩ | ⟨-, e | e | e⟩
      · cases e
      · exact e ((verifyMu_same l lσ lμ).symm.trans h)
      · exact e (fullA_eq ▸ a)
      · exact e (fullC_eq ▸ c)
    · exact bad

abbrev PreparesSk (s : String) (P : ParameterSet) (f : String) (ν : Meaning) : Prop := ∀ m p q key, MlDsa.Prepared (dsaIdle s) below 1 on
  [[(s, P), left, m, p, q, key, (⟨"fastpq_mldsa" ++ s ++ "_" ++ f, ν, 1, 0⟩ : Use)]]

theorem mu44 : ¬PreparesSk "44" ML_DSA_44 "sign_prepared_mu" (MlDsa.signMuC ML_DSA_44) := fun s =>
  let ⟨_, _, _, _, _, h, _⟩ := signing (.inl rfl)
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) h.1 trivial (no_sign_mu (P := ML_DSA_44) (Zero.lazy (n := 4) (by decide +kernel)) h)
    (.tail _ (.head _)) fun m p q k => s m p q k (.head _)

theorem mu87 : ¬PreparesSk "87" ML_DSA_87 "sign_prepared_mu" (MlDsa.signMuC ML_DSA_87) := fun s =>
  let ⟨_, _, _, _, _, h, _⟩ := signing (.inr (.inr rfl))
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) h.1 trivial (no_sign_mu (P := ML_DSA_87) (Zero.lazy (n := 4) (by decide +kernel)) h)
    (.tail _ (.head _)) fun m p q k => s m p q k (.tail _ (.tail _ (.head _)))

theorem sign44 : ¬PreparesSk "44" ML_DSA_44 "sign_prepared" (MlDsa.signC ML_DSA_44) := fun s =>
  let ⟨_, _, _, _, _, h, _⟩ := signing (.inl rfl)
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) h.1 trivial (no_sign (P := ML_DSA_44) (Zero.lazy (n := 7) (by decide +kernel)) h)
    (.head _) fun m p q k => s m p q k (.head _)

theorem verify44 : ¬∀ m p q key, MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), right, left, m, p, q, key,
    (⟨"fastpq_mldsa" ++ "44" ++ "_" ++ "verify_prepared", MlDsa.verifyMessage ML_DSA_44, 0, 0⟩ : Use)]] := fun s =>
  let ⟨_, _, _, l, _, lσ, a, _, c, h, _⟩ := verifying (.inl rfl)
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) l trivial (no_verify (P := ML_DSA_44) (by decide +kernel) l lσ a c h) (.head _) fun m p q k => s m p q k (.head _)

theorem verify_mu44 : ¬∀ m p q key, MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), right, left, m, p, q, key,
    (⟨"fastpq_mldsa" ++ "44" ++ "_" ++ "verify_prepared_mu", MlDsa.verifyMuC ML_DSA_44, 0, 0⟩ : Use)]] := fun s =>
  let ⟨_, _, _, l, _, lσ, a, _, c, h, _⟩ := verifying (.inl rfl)
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) l trivial (no_verify_mu (P := ML_DSA_44) (by decide +kernel) l lσ (Dsa.Run.length_H ..) a c h) (.tail _ (.head _))
    fun m p q k => s m p q k (.head _)

theorem pair44 : ¬(MlDsa.Prepared (dsaIdle "44") below 1 on [[("44", ML_DSA_44), right, right]]) := fun s =>
  absurd (s (.head _)) (ungenerated (ξ := zeros 32) (by decide +kernel) rfl trivial (fallsShort_eq (P := ML_DSA_44) ▸ (signing (.inl rfl)).1))

theorem generates {P ξ} (h : ¬FallsShort P ξ) : ∃ pk sk, Dsa.keyGenInternal P ξ = some (pk, sk) ∧ pk.length = pkBytes P := by
  obtain ⟨a, s⟩ := Classical.not_not.1 h
  have one (n) (hn) := rejBoundedPoly_eq P (((Dsa.seeds P ξ).drop 32).take 64 ++ Dsa.integerToBytes n 2) 544 (by have := s n hn; rw [length_fill, List.length_nil]; omega)
  obtain ⟨x, e, lx⟩ : ∃ x, Dsa.expandS P (((Dsa.seeds P ξ).drop 32).take 64) = some x ∧ x.2.length = P.k := by
    rw [Dsa.expandS, mapM_range fun i hi => one i (by omega), mapM_range fun i hi => one (i + P.l) (by omega)]
    exact ⟨_, rfl, by simp⟩
  refine ⟨_, _, by simp only [Dsa.keyGenInternal]; rw [← Dsa.seeds, expandA_full a, e]; rfl, ?_⟩
  rw [Dsa.pkEncode, List.length_append, length_flatMap _ fun _ => length_simpleBitPack ..]
  simp [Dsa.each, Dsa.each2, Dsa.matrixVectorNTT, matrix, Dsa.seeds, Dsa.Run.length_H, pkBytes, lx, show Dsa.bitlen Dsa.t1Max = 10 by decide]

theorem seed_first {P ξ pk sk} (h : Dsa.keyGenInternal P ξ = some (pk, sk)) : pk.take 32 = (Dsa.seeds P ξ).take 32 := by
  simp only [Dsa.keyGenInternal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, rfl, -⟩ := h
  rw [Dsa.pkEncode, List.take_left' (by simp [Dsa.Run.length_H]), Dsa.seeds]

theorem seeds_differ : (Dsa.seeds Dsa.mldsa44 (zeros 32)).take 32 ≠ (Dsa.seeds Dsa.mldsa44 (.replicate 32 1)).take 32 := by
  have four : Dsa.integerToBytes Dsa.mldsa44.k 1 = [4] ∧ Dsa.integerToBytes Dsa.mldsa44.l 1 = [4] := by decide
  have : Fast.hashed 136 0x1f (zeros 32 ++ [4] ++ [4]) 128 (fun x =>
    Fast.hashed 136 0x1f (.replicate 32 1 ++ [4] ++ [4]) 128 (x.take 32 != ·.take 32)) = true := by decide +kernel
  rw [hashed_H, hashed_H, bne_iff_ne] at this
  rwa [Dsa.seeds, Dsa.seeds, four.1, four.2]

noncomputable def fixedKey : Bytes := (generates (signs_ok (P := Dsa.mldsa44) (.inl rfl) signs44).1).choose

/-- The part of the statement on the public key: the function on prepared keys is one that the statement does not list. -/
abbrev PublicPart : Prop := ∀ m o p q ξ, MlDsa.Prepared (idle []) (over (writes (fun _ => fixedKey) 32)) 1 on
  [[("44", ML_DSA_44), right, right, m, o, p, q, ξ, (⟨"", MlDsa.muC, 0, 0⟩ : Use)]]

macro_rules | `(tactic| deny) => `(tactic| first | exact fun h => h fun _ _ _ _ _ _ a =>
  have ⟨sk, k, len⟩ := (generates (signing (P := Dsa.mldsa44) (.inl rfl)).1).choose_spec
  have ⟨r, w, _⟩ := written (by decide +kernel) len a
  ⟨_, _, _, r, .inr ⟨nofun, _, sk, ⟨_, rfl, (keyGen_eq (P := ML_DSA_44) rfl).symm.trans k⟩, w, fun h => absurd h (Denied.sound (by decide +kernel))⟩⟩ | fail)

/-- The seed is ignored. -/
theorem fixed44 : ¬PublicPart := fun s => by
  let ξ : Bytes := .replicate 32 1
  let g := (taking [.output (pkBytes Dsa.mldsa44), .scratch (signerBytes Dsa.mldsa44), .input 32] fun _ => True).sig
  have r : Ready g.params [blank (pkBytes Dsa.mldsa44), blank (signerBytes Dsa.mldsa44), cells ξ] :=
    blanks (by decide) (blanks (by decide) (strings rfl (l := []) (c := []) trivial))
  obtain ⟨m, args, a, b, d, t, same⟩ := r.call (over (writes (fun _ => fixedKey) 32)).P
  match args, t with
  | [.ptr o, .ptr p, .ptr q], t =>
    have a : (taking g.params fun _ => True).Admits (over (writes (fun _ => fixedKey) 32)).P m [.ptr o, .ptr p, .ptr q] [ξ] :=
      ⟨a, b, d, (t.sees (g := g)).1.trans (by rw [same]; exact congrArg ([·]) (view_whole (length_cells _))), trivial⟩
    have ⟨_, k₀, len⟩ := (generates (signing (P := Dsa.mldsa44) (.inl rfl)).1).choose_spec
    obtain ⟨r', w, -⟩ := written (A := idle []) (f := "fastpq_mldsa44_keygen_prepared") (cpu := 1) (by decide +kernel) len a
    obtain ⟨_, m', _, r, k⟩ := s m o p q _ (.head _) a
    cases (answered (f := "fastpq_mldsa44_keygen_prepared") (by decide +kernel) r).symm.trans (answered (by decide +kernel) r')
    obtain ⟨⟨⟩, -⟩ | ⟨-, _, _, k, e, -⟩ := k
    cases cells_inj (w.symm.trans e)
    exact seeds_differ ((seed_first k₀).symm.trans (seed_first ((keyGen_eq (P := ML_DSA_44) rfl).trans k)))
end

end PQ.Isolated.Schemes
