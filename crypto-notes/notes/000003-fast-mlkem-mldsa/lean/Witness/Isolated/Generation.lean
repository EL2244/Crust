import Witness.Isolated.Schemes
import Witness.Isolated.Rejection
/-! # Key generation with precomputation: a prepared key with another z, and prepared keys that do not sign -/
set_option synthInstance.maxSize 100000
set_option maxRecDepth 100000
namespace PQ.Isolated.Generation
open NistP.Edge Controls Api Api.Claims Spec Schemes

theorem called {A : Arch} {X f args m v m'} (no : A.text.funcs.lookup f = none ∧ f ∉ enters ∧ f ∉ leaves) (x : X f args m = some (v, m')) :
    Runs A (over X) f args m v m' [.call f args, .call f args] := by
  refine ⟨fun g a n => if g = f then X g a n else none, fun g a _ => [.call g a], fun g a n w n' h => ?_, .outside no.1 ((ite_eq_left rfl).trans x)⟩
  dsimp only at h; split at h
  · subst g; rw [Answers, ite_eq_right no.2.1, ite_eq_right no.2.2]; exact .outside (Λ := fun _ _ _ => []) rfl h
  · cases h

theorem write_frame (m : Mem) (p : Ptr) (l : Bytes) (b o : Nat) : (m.write p (cells l)).cell b o = m.cell b o ∨
    (b = p.blk ∧ p.off ≤ o ∧ o < p.off + l.length) ∧ plainCell ((m.write p (cells l)).cell b o) := by
  rw [Mem.cell_write]
  split
  · rename_i h
    have hl : o - p.off < l.length := by simpa [length_cells] using h.2.2.1
    exact .inr ⟨by omega, .inr ⟨⟨l[o - p.off]⟩, by simp [cells, hl]⟩⟩
  · exact .inl rfl

theorem plain_write {m : Mem} {p l b o} (h : plainCell (m.cell b o)) : plainCell ((m.write p (cells l)).cell b o) :=
  (write_frame m p l b o).elim (· ▸ h) (·.2)

theorem read_written {m : Mem} {p : Ptr} {l : Bytes} {n a} (ok : m.ok (widen false m p) n a = true) (h : l.length ≤ n) :
    (m.write p (cells l)).read p l.length = cells l := by
  have ok := (Mem.ok_iff ..).1 ok
  rw [Mem.read_write_in _ _ _ _ _ rfl (Nat.le_refl _) (by rw [length_cells]) (by simp [widen] at ok; rw [length_cells]; omega),
    Nat.sub_self, List.drop_zero, ← length_cells, List.take_length]

theorem read_take (m : Mem) (p : Ptr) {k n} (h : k ≤ n) : (m.read p n).take k = m.read p k := by
  simp [Mem.read_eq, ← List.map_take, List.take_range, Nat.min_eq_left h]

/-! ## ML-KEM -/

section
open Kem Kem.Claims Spec.Kem
open Standards.Fips203 (ML_KEM_512)

/-- The pair of keys with the z of zeros. -/
noncomputable def pairOf (ξ : Bytes) : Bytes × Bytes := Classical.epsilon fun k => KeyGen P (ξ.take 32) (zWith 0) k.1 k.2
noncomputable def shared (dk c : Bytes) : Bytes := Classical.epsilon (Decaps P dk c)

/-- The prepared key begins with the encoded key. Decapsulation is correct, and generation ignores the second half of the seed. -/
noncomputable def forgetful : Outside
  | _, [_, .ptr o, .ptr p, .ptr q], m =>
    let k := pairOf (Controls.contents (m.read q 64))
    some (.int 1, (m.write o (cells k.1)).write p (cells k.2))
  | _, [.ptr o, .ptr c, .ptr p], m =>
    some (.int 1, m.write o (cells (shared (Controls.contents (m.read p (dkSize P))) (Controls.contents (m.read c (ctSize P))))))
  | _, _, _ => none

abbrev decapsUse : Use := ⟨"fastpq_mlkem" ++ "512" ++ "_" ++ "decaps_prepared", MlKem.decaps ML_KEM_512, 2, 1⟩

theorem sized {dk} (ok : dkValid P dk) : dk.length = dkSize P := of_decide_eq_true (Bool.and_eq_true_iff.1 ok).1

theorem samples {dk} (ok : dkValid P dk) (ends : Ends P (seedOf P (ekOf P dk))) :
    MlKem.Ends ML_KEM_512 (MlKem.seedOf ML_KEM_512 (MlKem.ekOf ML_KEM_512 dk)) :=
  (Twin.Kem.ends (P := ML_KEM_512) (Twin.Kem.length_seedOf (P := ML_KEM_512) (Twin.Kem.length_ekOf (P := ML_KEM_512) (sized ok)))).1 ends

theorem length_decaps {dk c K} (h : Decaps P dk c K) : K.length = 32 := by
  obtain ⟨_, -, rfl⟩ := h
  simp only [decapsWith]
  split <;> simp [J, G, shake256Take, sha3, take]

theorem stands {c dk} (ends : Ends P (seedOf P (ekOf P dk))) (ok : dkValid P dk) (le : dkSize P ≤ c.length) (h : c.take (dkSize P) = cells dk) :
    StandsFor (idle []) (over forgetful) c dk decapsUse := fun g m args ins p like a at' rd => by
  obtain ⟨_, params, _, _, _⟩ := g
  obtain ⟨st, len, like⟩ := like
  cases st
  match params, len with
  | [_, _, _], _ =>
  cases (like _ (.head _) : _ = _); cases (like _ (.tail _ (.head _)) : _ = _)
  cases ((ite_eq_right (show ¬isFree (.buffer c.length 64 [] [] [] false) = true by cases c.length <;> exact nofun)).mp (like _ (.tail _ (.tail _ (.head _)))) : _ = _)
  obtain ⟨-, ⟨len, _, e, fits, -⟩, -, i, -⟩ := a
  match args, len with
  | [x, y, _], _ =>
  cases at'
  cases x <;> cases y <;> cases e
  rename_i o q _
  obtain ⟨ct, rfl⟩ : ∃ ct, ins = [ct] := List.length_eq_one_iff.1 ((List.length_map _).symm.trans (congrArg List.length i).symm)
  have i : m.read q (ctSize P) = cells ct := (List.cons.inj i).1
  have d : Decaps P dk ct (shared dk ct) := Classical.epsilon_spec (p := Decaps P dk ct) (let ⟨A, a⟩ := ends; ⟨_, A, a, rfl⟩)
  have x : forgetful decapsUse.f [.ptr o, .ptr q, .ptr p] m = some (.int 1, m.write o (cells (shared dk ct))) := by
    simp only [forgetful, i, ← read_take m p le, rd, h, contents_cells]
  have w := read_written (fits _ (.head _)).1 (Nat.le_of_eq (length_decaps d))
  rw [length_decaps d] at w
  refine ⟨_, _, _, called (by decide +kernel) x, .inl ⟨[shared dk ct, Top.word 1], ⟨(Twin.Kem.dk_iff (P := ML_KEM_512) _).1 ok, rfl,
      (Twin.Kem.decaps (P := ML_KEM_512) (sized ok) (show ct.length = ctSize P by rw [← length_cells, ← i, Mem.length_read])).1 d⟩, List.cons_eq_cons.2 ⟨w, rfl⟩, 1, by decide, rfl⟩,
    Mem.size_write .., fun b => Mem.shape_write .., fun b k => (write_frame m o _ b k).imp_right fun ⟨r, c⟩ =>
      ⟨⟨32, 1, [], [(0, 32)], [], false, o, (0, 32), .head _, .head _, by rw [length_decaps d] at r; exact r⟩, c⟩⟩

theorem prepared {m o p q ξ} (a : (taking [.output (ekSize P), .scratch (dkRoom P), .input 64] (MlKem.keygen ML_KEM_512).pre).Admits (over forgetful).P m
    [.ptr o, .ptr p, .ptr q] [ξ]) : let (k, m') := (pairOf ξ, (m.write o (cells (pairOf ξ).1)).write p (cells (pairOf ξ).2))
    forgetful "fastpq_mlkem512_keygen_prepared" [.int 1, .ptr o, .ptr p, .ptr q] m = some (.int 1, m') ∧ ξ.length = 64 ∧
      KeyGen P (ξ.take 32) (zWith 0) k.1 k.2 ∧ m'.read o (ekSize P) = cells k.1 ∧ StandsFor (idle []) (over forgetful) (m'.read p (dkRoom P)) k.2 decapsUse := by
  obtain ⟨-, ⟨-, _, e, fits, ap⟩, -, i, a⟩ := a
  obtain ⟨A, a⟩ := (Twin.Kem.seed_ends (P := ML_KEM_512) _).2 a
  cases e
  have i : m.read q 64 = cells ξ := (List.cons.inj i).1
  have k : KeyGen P (ξ.take 32) (zWith 0) (pairOf ξ).1 (pairOf ξ).2 :=
    Classical.epsilon_spec (p := fun k : Bytes × Bytes => KeyGen P (ξ.take 32) (zWith 0) k.1 k.2) ⟨keyGenWith P A (ξ.take 32) (zWith 0), A, a, rfl⟩
  obtain ⟨le, ends, ok⟩ := generated rfl k
  have ld : (pairOf ξ).2.length = dkSize P := of_decide_eq_true (Bool.and_eq_true_iff.1 ok).1
  have ap : o.apart (ekSize P) p (dkRoom P) = true := (List.pairwise_cons.1 ap).1 ⟨p, dkRoom P, 64, true⟩ (by simp) rfl
  have room : dkSize P ≤ dkRoom P := by decide
  refine ⟨by simp only [forgetful, i, contents_cells], by rw [← length_cells, ← i, Mem.length_read], k, ?_, stands ends ok (by rwa [Mem.length_read]) ?_⟩
  · rw [Mem.read_write_apart _ _ _ _ _ (by simp [Ptr.apart] at ap; rw [length_cells]; omega), ← le]
    exact read_written (fits _ (.head _)).1 (Nat.le_of_eq le)
  · have := (Mem.ok_iff ..).1 (fits _ (.tail _ (.head _))).1
    rw [read_take _ _ room, ← ld]
    exact read_written (n := dkRoom P) (a := 64) ((Mem.ok_iff ..).2 (by simpa [widen] using this)) (ld ▸ room)

/-- The keys are a pair for some z. -/
theorem some_z : Generates (idle []) (over forgetful) 1 "fastpq_mlkem512_keygen_prepared" (ekSize P) (dkRoom P) 64 (MlKem.keygen ML_KEM_512).pre (fun _ => False)
    (fun ξ ek dk => ∃ z, (MlKem.keygen ML_KEM_512).post [ξ.take 32 ++ z] [ek, dk]) [decapsUse] := fun _ _ _ _ ξ a =>
  have ⟨x, l, k, w, s⟩ := prepared a
  ⟨_, _, _, called (by decide +kernel) x, .inr ⟨nofun, _, _, ⟨zWith 0, (Twin.Kem.keyGen (P := ML_KEM_512) (by simp [l]) (by simp [l]; rfl)).1
    (Tight.keygen_standard (by simp [l]) k).2.1⟩, w, List.forall_mem_singleton.2 s⟩⟩

macro_rules | `(tactic| deny) => `(tactic| first | exact fun h => h fun _ => some_z | fail)

theorem same_but_z {P d z z' ek ek' dk dk'} (h : KeyGen P d z ek dk) (h' : KeyGen P d z' ek' dk') :
    ∃ s, dk = s ++ ek ++ H ek ++ z ∧ dk' = s ++ ek ++ H ek ++ z' := by
  obtain ⟨A, x, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨_, rfl, (Tight.KeyGen.unique h' ⟨A, x, rfl⟩).2⟩

theorem results_differ {d ek ek' dk dk'} (h : KeyGen P d (zWith 0) ek dk) (h' : KeyGen P d (zWith 1) ek' dk')
    (a : ∀ c ∈ [0, 1], ∃ K, Decaps P dk (flat c) K ∧ Decaps P dk' (flat c) K) : False := by
  obtain ⟨le, ends, ok⟩ := generated rfl h
  have ld : dk.length = dkSize P := of_decide_eq_true (Bool.and_eq_true_iff.1 ok).1
  obtain ⟨s, rfl, rfl⟩ := same_but_z h h'
  simp only [List.length_append, length_H, le] at ld
  have : ekSize P = 800 ∧ dkSize P = 1632 ∧ (zWith 0).length = 32 := by decide
  exact one_differs (by omega) le (length_H _) ends a

/-- Cells that stand for two valid keys: both give the result that the function writes. -/
theorem common {c dk dk' ct} (plain : ∀ y ∈ c, plainCell y) (l : List.length ct = ctSize P) (ends : Ends P (seedOf P (ekOf P dk))) (ok : dkValid P dk)
    (ends' : Ends P (seedOf P (ekOf P dk'))) (ok' : dkValid P dk') (s : StandsFor (idle []) (over forgetful) c dk decapsUse)
    (s' : StandsFor (idle []) (over forgetful) c dk' decapsUse) : ∃ K, Decaps P dk ct K ∧ Decaps P dk' ct K := by
  let g := (decapsUse.at dk c.length).sig
  have r : Ready g.params [blank 32, cells ct, c] :=
    blanks (by decide) ⟨⟨Nat.one_pos, (length_cells _).trans l, plain_cells _⟩, ⟨by decide, rfl, plain⟩, trivial⟩
  obtain ⟨m, args, x, y, d, t, same⟩ := r.call (over forgetful).P
  match args, t with
  | [.ptr o, .ptr q, .ptr p], t =>
    have i : g.inCells m [.ptr o, .ptr q, .ptr p] = [ct].map cells :=
      (t.sees (g := g)).1.trans (by rw [same]; exact congrArg ([·]) (view_whole ((length_cells _).trans l)))
    have rd : m.read p c.length = c := (List.cons.inj (List.cons.inj (List.cons.inj same).2).2).1
    obtain ⟨_, _, _, r, ⟨outs, post, e, -⟩ | ⟨-, bad, -⟩, -⟩ := s g m _ [ct] p (like_refl _) ⟨x, y, d, i, samples ok ends⟩ rfl rd
    · obtain ⟨_, _, _, r', ⟨outs', post', e', -⟩ | ⟨-, bad, -⟩, -⟩ := s' g m _ [ct] p (like_refl _) ⟨x, y, d, i, samples ok' ends'⟩ rfl rd
      · cases (answered (by decide +kernel) r).symm.trans (answered (by decide +kernel) r')
        cases (List.map_inj_right fun _ _ => cells_inj).1 (e.symm.trans e')
        exact ⟨_, (Twin.Kem.decaps (P := ML_KEM_512) (sized ok) l).2 post.2.2, (Twin.Kem.decaps (P := ML_KEM_512) (sized ok') l).2 post'.2.2⟩
      · exact (bad ((Twin.Kem.dk_iff (P := ML_KEM_512) _).1 ok')).elim
    · exact (bad ((Twin.Kem.dk_iff (P := ML_KEM_512) _).1 ok)).elim

/-- z is not taken from the seed. -/
theorem other_z : ¬(MlKem.Prepared (idle []) (over forgetful) 1 on [[("512", ML_KEM_512), right, right]]) := fun s => by
  let ξ := zeros 32 ++ zWith 1
  let g := (taking [.output (ekSize P), .scratch (dkRoom P), .input 64] (MlKem.keygen ML_KEM_512).pre).sig
  have r : Ready g.params [blank (ekSize P), blank (dkRoom P), cells ξ] :=
    blanks (by decide) (blanks (by decide) (strings rfl (l := []) (c := []) trivial))
  obtain ⟨m, args, a, b, d, t, same⟩ := r.call (over forgetful).P
  match args, t with
  | [.ptr o, .ptr p, .ptr q], t =>
    have a : (taking g.params (MlKem.keygen ML_KEM_512).pre).Admits (over forgetful).P m [.ptr o, .ptr p, .ptr q] [ξ] := ⟨a, b, d, (t.sees (g := g)).1.trans (by
      rw [same]; exact congrArg ([·]) (view_whole (length_cells _))), (Twin.Kem.seed_ends (P := ML_KEM_512) _).1 (seed_ends (.head _))⟩
    obtain ⟨_, m', _, r, ⟨-, k⟩ | ⟨-, _, sk, k, -, u⟩⟩ := s (.head _) m o p q _ a
    · exact k
    have k := (Twin.Kem.keyGen (P := ML_KEM_512) (d := zeros 32) (z := zWith 1) rfl rfl).2 k
    obtain ⟨x, -, k', -, u'⟩ := prepared a
    cases (answered (f := "fastpq_mlkem512_keygen_prepared") (by decide +kernel) r).symm.trans x
    have ⟨_, ends, ok⟩ := generated (z := zWith 1) rfl k
    have ⟨_, ends', ok'⟩ := generated rfl k'
    refine results_differ k' k fun c _ => common (fun y hy => ?_) (by simp [flat]; decide) ends' ok' ends ok u' (u _ (.head _))
    rw [Mem.read_eq] at hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact plain_write (plain_write (d _ _ _ _ _ _ p (.tail _ (.head _)) i (List.mem_range.1 hi)))
end

/-! ## ML-DSA -/

section
open Dsa Dsa.Run Math.Dsa
open Standards.Fips204 (ML_DSA_44)

/-- The signing functions write nothing and return 2. -/
def twos : Arch := x86 ⟨[("fastpq_mldsa44_sign_prepared", ⟨7, 7, .ret (.num 2)⟩), ("fastpq_mldsa44_sign_prepared_mu", ⟨4, 4, .ret (.num 2)⟩)], []⟩

theorem two {B f args m v m' l} (h : twos.text.funcs.lookup f = some ⟨args.length, args.length, .ret (.num 2)⟩) (r : Runs twos B f args m v m' l) :
    v = .int 2 ∧ m' = m := by
  obtain ⟨X, Λ, -, ev⟩ := r
  have := Ev.inside (X := X) (Λ := Λ) (v := #[]) (m := m) h rfl (Nat.le_refl _)
    (.op (c := .ret (.num 2)) (e := .error _) rfl (.cons (.op (e := .ok _) rfl .nil rfl) .nil) rfl) rfl
  rw [Mem.shrink_size] at this
  obtain ⟨a, -, b, -⟩ := ev.det this
  exact ⟨by cases a; rfl, b⟩

/-- As `not_stands`, also where the contract allows a failure. -/
theorem unsigned {B} {u : Use} {key n k a pub l c ins} (h : twos.text.funcs.lookup u.f = some ⟨l.length + 1, l.length + 1, .ret (.num 2)⟩) (pos : 0 < k)
    (e : (u.at key n).sig.params = .buffer k a [] [(0, k)] [] pub :: l) (ok : Ready (u.at key n).sig.params (blank k :: c))
    (hi : given (u.at key n).sig.params (blank k :: c) = List.map cells ins) (pre : (u.at key n).pre ins)
    (place : ∀ m args, Tight m (u.at key n).sig.params args (blank k :: c) → contents m (u.at key n).sig.params args (blank k :: c) = blank k :: c →
      ∃ p, args[u.j]? = some (.ptr p) ∧ m.read p n = blank n) : ¬StandsFor twos B (blank n) key u := fun s => by
  obtain ⟨m, args, a, b, d, t, same⟩ := ok.call B.P
  obtain ⟨p, hp, rd⟩ := place m args t same
  rw [StandsFor, length_blank] at s
  have h : twos.text.funcs.lookup u.f = some ⟨args.length, args.length, .ret (.num 2)⟩ := by rw [b.1, e]; exact h
  obtain ⟨v, m', _, r, ⟨outs, -, o, -⟩ | ⟨bad, -⟩, -⟩ :=
    s _ m args ins p (like_refl _) ⟨a, b, d, (t.sees (g := (u.at key n).sig)).1.trans (same.symm ▸ hi), pre⟩ hp rd
  · cases (two h r).2
    rw [show Sig.outCells _ m args v = _ from (t.sees (g := (u.at key n).sig)).2 v, same, e] at o
    cases outs with
    | nil => cases o
    | cons x _ => exact blank_ne pos x (List.cons.inj o).1
  · cases bad.symm.trans (two h r).1

/-- On the seed of zeros, for which the public key is right. -/
abbrev SignsAt (f : String) (ν : Meaning) : Prop := ∀ m o p q, MlDsa.Prepared twos (over (Schemes.writes (fun _ => fixedKey) 32)) 1 on
  [[("44", ML_DSA_44), right, right, m, o, p, q, zeros 32, (⟨"fastpq_mldsa" ++ "44" ++ "_" ++ f, ν, 1, 0⟩ : Use)]]

macro_rules | `(tactic| deny) => `(tactic| first | exact fun h => h fun _ _ _ _ _ a =>
  have ⟨sk, k, len⟩ := (generates (signing (P := Dsa.mldsa44) (.inl rfl)).1).choose_spec
  have ⟨r, w, _⟩ := written (by decide +kernel) len a
  ⟨_, _, _, r, .inr ⟨nofun, _, sk, (Twin.Dsa.keyGen_eq (P := ML_DSA_44) rfl).symm.trans k, w, fun h => absurd h (Denied.sound (by decide +kernel))⟩⟩ | fail)

theorem not_signs {f ν} (listed : (⟨"fastpq_mldsa" ++ "44" ++ "_" ++ f, ν, 1, 0⟩ : Use) ∈ ([⟨"fastpq_mldsa" ++ "44" ++ "_" ++ "sign_prepared", MlDsa.signC ML_DSA_44, 1, 0⟩,
      ⟨"fastpq_mldsa" ++ "44" ++ "_" ++ "sign_prepared_mu", MlDsa.signMuC ML_DSA_44, 1, 0⟩] : List Use))
    (no : ∀ sk n, ¬StandsFor twos (over (Schemes.writes (fun _ => fixedKey) 32)) (blank n) sk ⟨"fastpq_mldsa" ++ "44" ++ "_" ++ f, ν, 1, 0⟩) : ¬SignsAt f ν := fun s => by
  let g := (taking [.output (MlDsa.pkBytes ML_DSA_44), .scratch (MlDsa.signerBytes ML_DSA_44), .input 32] fun _ => True).sig
  have r : Ready g.params [blank (MlDsa.pkBytes ML_DSA_44), blank (MlDsa.signerBytes ML_DSA_44), cells (zeros 32)] :=
    blanks (by decide) (blanks (by decide) (strings rfl (l := []) (c := []) trivial))
  obtain ⟨m, args, a, b, d, t, same⟩ := r.call (over (Schemes.writes (fun _ => fixedKey) 32)).P
  match args, t with
  | [.ptr o, .ptr p, .ptr q], t =>
    have a : (taking g.params fun _ => True).Admits (over (Schemes.writes (fun _ => fixedKey) 32)).P m [.ptr o, .ptr p, .ptr q] [zeros 32] :=
      ⟨a, b, d, (t.sees (g := g)).1.trans (by rw [same]; exact congrArg ([·]) (view_whole (length_cells _))), trivial⟩
    have ⟨_, _, len⟩ := (generates (signing (P := Dsa.mldsa44) (.inl rfl)).1).choose_spec
    obtain ⟨r', -, w⟩ := written (A := twos) (f := "fastpq_mldsa44_keygen_prepared") (cpu := 1) (by decide +kernel) len a
    obtain ⟨_, m', _, r, k⟩ := s m o p q (.head _) a
    cases (answered (f := "fastpq_mldsa44_keygen_prepared") (by decide +kernel) r).symm.trans (answered (by decide +kernel) r')
    obtain ⟨⟨⟩, -⟩ | ⟨-, _, _, -, -, u⟩ := k
    have u := u listed
    rw [show Mem.read _ p _ = _ from w, show m.read p _ = blank _ from (List.cons.inj (List.cons.inj same).2).1] at u
    exact no _ _ u

theorem no_sign44 : ¬SignsAt "sign_prepared" (MlDsa.signC ML_DSA_44) := not_signs (.head _) fun _ n =>
  have w : ∃ b : Bytes, b.length = 8 ∧ cells (Top.word 0) = cells b := ⟨_, rfl, rfl⟩
  unsigned (k := sigBytes Dsa.mldsa44) (l := [.buffer n 64 [] [] [] false, .free, .word true, .free, .word true, .input 32])
    (c := [blank n, [], cells (Top.word 0), [], cells (Top.word 0), cells (zeros 32)]) (ins := [[], Top.word 0, [], Top.word 0, zeros 32]) rfl (by decide) rfl
    (blanks (by decide) (blanks (by decide) ⟨⟨by decide, rfl, nofun⟩, w, ⟨by decide, rfl, nofun⟩, w,
      strings List.length_replicate (l := []) (c := []) trivial⟩))
    rfl ⟨rfl, rfl⟩ fun | _, [.ptr _, .ptr p, .ptr _, _, .ptr _, _, .ptr _], _, e => ⟨p, rfl, (List.cons.inj (List.cons.inj e).2).1⟩

theorem no_mu44 : ¬SignsAt "sign_prepared_mu" (MlDsa.signMuC ML_DSA_44) := not_signs (.tail _ (.head _)) fun _ n =>
  unsigned (k := sigBytes Dsa.mldsa44) (l := [.buffer n 64 [] [] [] false, .input 64, .input 32])
    (c := [blank n, cells (zeros 64), cells (zeros 32)]) (ins := [zeros 64, zeros 32]) rfl (by decide) rfl
    (blanks (by decide) (blanks (by decide) (strings List.length_replicate (strings List.length_replicate (l := []) (c := []) trivial))))
    (congrArg (· :: _) (view_whole (length_cells _))) trivial
    fun | _, [.ptr _, .ptr p, .ptr _, .ptr _], _, e => ⟨p, rfl, (List.cons.inj (List.cons.inj e).2).1⟩
end

end PQ.Isolated.Generation
