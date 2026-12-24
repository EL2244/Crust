import Proof.Dsa.Checks
import Proof.Top.Worlds
/-! # The check for each function: results and leakage -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top
open Spec.Keccak (little)
variable [π : Perm]

variable (T : Target) (P : Params) (cm : List Nat → Common)

def segs (x : Str) : List Seg := x.filterMap fun | .seg g => some g | _ => none

/-- The segments of atoms that are public from the start. -/
def Fn.open (f : Fn) : List Seg :=
  let n := (shape (f.sig T P).params).length
  match f with
  | .keygen | .keygenPrepared => segs (sub (seeded P).1 0 32)
  | .sign => [⟨0, 0, 32⟩, ⟨2, 0, 0⟩, ⟨4, 0, 0⟩]
  | .signMu | .prepareSk => [⟨0, 0, 32⟩]
  | .signPrepared => [⟨signerCount P + 1, 0, 0⟩, ⟨signerCount P + 3, 0, 0⟩]
  | .signPreparedMu => []
  | .verify | .verifyMu | .preparePk => (List.range n).map (⟨·, 0, 0⟩)
  | .verifyPrepared | .verifyPreparedMu => (List.range (n - verifierCount P)).map fun j => ⟨verifierCount P + j, 0, 0⟩

def Fn.judgeWith (f : Fn) (C : Ctx) (D : List Seg) (t : Tree) : Bool :=
  let a := f.start T P cm
  (quiet (marking T P cm C) (opened T P cm C) t a.st (names a.strs 0) D).any (ends (f.fin T P cm))

def Fn.judge (f : Fn) (t : Tree) : Bool :=
  f.fits T P && (f.ctx T P).under (f.start T P cm).st.n && (segs (sub (seeded P).1 0 32)).map .seg == sub (seeded P).1 0 32 &&
    (segs (sub (seeded P).1 0 32)).length == 1 && (f.open T P).all (fun g => Nat.blt g.a (f.start T P cm).st.n) && (sub (seeded P).1 0 32).len == 32 &&
    (seeded P).1.solid && f.judgeWith T P cm (f.ctx T P) (f.open T P) t

/-- The encoded key from which a key was precomputed. -/
noncomputable def Fn.key (i : List Bytes) : Fn → Bytes
  | .verifyPrepared | .verifyPreparedMu => Classical.epsilon ((keys T).Verifies P · i)
  | _ => source P (keys T) i

variable {T P cm}

variable {π}

theorem Fn.key_ok {f : Fn} {i} (pre : (f.meaning T P).pre i) : f.Key T P (f.key T P i) i := by
  cases f <;> simp only [Fn.Key, ← signs_eq, ← verifies_eq] <;> first | exact Classical.epsilon_spec pre | exact Classical.epsilon_spec pre.1

variable {π' : Perm}

theorem shows_eq {μ ν : Meaning} {g : Sig} {i j : List Bytes} (hi : i.map (·.length) = g.inSizes) (hj : j.map (·.length) = g.inSizes)
    (e : Meaning.seen { μ with sig := g } i = Meaning.seen { ν with sig := g } j) : μ.shows i = ν.shows j := by
  have l : ∀ (p : List Bool) (i j : List Bytes), i.length = j.length →
      ((i.zip p).filter (·.2)).length = ((j.zip p).filter (·.2)).length := fun p => by
    induction p with
    | nil => simp
    | cons b p ih =>
      intro i j l
      match i, j, l with
      | [], [], _ => rfl
      | _ :: i, _ :: j, l => cases b <;> simp [ih i j (by simpa using l)]
  exact (List.append_inj e (by simpa using l _ i j (by simpa using congrArg List.length (hi.trans hj.symm)))).2

theorem seen_split {μ : Meaning} {g : Sig} {i : List Bytes} (hi : i.map (·.length) = g.inSizes) :
    ∃ x : List Bytes, x.length = g.inPublic.count true ∧ Meaning.seen { μ with sig := g } i = x ++ μ.shows i := by
  have l : ∀ (p : List Bool) (i : List Bytes), i.length = p.length → ((i.zip p).filter (·.2)).length = p.count true := fun p => by
    induction p with
    | nil => simp
    | cons b p ih =>
      intro i l
      match i, l with
      | _ :: i, l => cases b <;> simp [ih i (by simpa using l)]
  refine ⟨_, (List.length_map _).trans (l _ i ?_), rfl⟩
  rw [← List.length_map, hi, Sig.inSizes, Sig.inPublic, List.length_flatMap, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun x _ => by cases x <;> simp)

def Equal (π π' : Perm) (l : List Hash) : Prop := ∀ h ∈ l, @Keccak.sponge π h.1 h.2.1 h.2.2 = @Keccak.sponge π' h.1 h.2.1 h.2.2

theorem view_none {μ ν : Meaning} {s} (e : @Meaning.view π μ s = @Meaning.view π' ν s) (a : μ.hashes s = none) (b : ν.hashes s = none) : π = π' := by
  simpa [Meaning.view, a, b] using e

theorem view_some {μ ν : Meaning} {s l} (e : @Meaning.view π μ s = @Meaning.view π' ν s) (a : μ.hashes s = some l) (b : ν.hashes s = some l) :
    Equal π π' l := fun h m => funext fun i => by
  simp only [Meaning.view, a, b, Option.elim_some, Sum.inr.injEq, List.map_inj_left] at e
  exact congrArg (Keccak.byte · (i % h.1)) (congrFun (e h m) (i / h.1))

theorem matrix_eq {ρ ρ' l} (e : ρ = ρ') (h : Equal π π' (matrixHashes P ρ ++ l)) :
    ∀ r < P.k, ∀ c < P.l, @shake128 π (ρ ++ integerToBytes c 1 ++ integerToBytes r 1) = @shake128 π' (ρ' ++ integerToBytes c 1 ++ integerToBytes r 1) :=
  fun r hr c hc => e ▸ h _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩⟩))

theorem challenge_eq {k l} (h : Equal π π' (k ++ challengeHashes P l)) :
    ∀ a ∈ l, @shake256 π (a.take (P.lam / 4)) = @shake256 π' (a.take (P.lam / 4)) :=
  fun a m => h _ (List.mem_append_right _ (List.mem_map.2 ⟨a, m, rfl⟩))

theorem Fn.words (f : Fn) : (f.sig T P).inPublic.count true = (f.free P).length := by
  cases f <;> simp [Fn.sig, Fn.free, fn, Sig.inPublic, Param.output, Param.input, Param.free, made, kept, List.count_eq_zero]

theorem opening_eq {a b : Bytes} (e : opening P a = opening P b) : part a 0 32 = part b 0 32 ∧
    ∀ n < P.l + P.k, (Below (P.η + 1) (shortOf P a n) ↔ Below (P.η + 1) (shortOf P b n)) := by
  simp only [opening, List.cons.injEq, and_true, List.map_inj_left, List.mem_range] at e
  refine ⟨e.1, fun n hn => ?_⟩
  have := e.2 n hn
  by_cases x : Below (P.η + 1) (shortOf P a n) <;> by_cases y : Below (P.η + 1) (shortOf P b n) <;> simp_all

theorem after_opening {a b : Bytes} {x y} (e : opening P a ++ x = opening P b ++ y) : opening P a = opening P b ∧ x = y :=
  List.append_inj e (by simp [opening])

theorem after_two {a b c d : Bytes} {x y} (e : [a, b] ++ x = [c, d] ++ y) : a = c ∧ b = d ∧ x = y := by simpa using e

theorem attemptsOn_eq {a b c d e f g h : Bytes} (x : c.length < 256) (y : d.length < 256) (q : @attemptsOn π P a c e g = @attemptsOn π' P b d f h)
    {p : Bytes → Prop} (k : ∀ z ∈ @attemptsOn π P a c e g, p z) :
    @attempts π P a (@mu π (part a 64 64) c e) g = @attempts π' P b (@mu π' (part b 64 64) d f) h ∧
      ∀ z ∈ @attempts π P a (@mu π (part a 64 64) c e) g, p z := by
  simp only [attemptsOn, x, y, ite_true] at q k
  exact ⟨q, k⟩

/-- What equal views say, in terms of the inputs. -/
def Fn.Viewed (π π' : Perm) (T : Target) (P : Params) (i : List Bytes) : Fn → Prop
  | .keygen | .keygenPrepared => Equal π π' (matrixHashes P (part (@seeds π P i[0]!) 0 32) ++ [])
  | .sign => Equal π π' (matrixHashes P (part i[0]! 0 32) ++ challengeHashes P (@attemptsOn π P i[0]! i[3]! i[1]! i[5]!))
  | .signMu => Equal π π' (matrixHashes P (part i[0]! 0 32) ++ challengeHashes P (@attempts π P i[0]! i[1]! i[2]!))
  | .prepareSk => Equal π π' (matrixHashes P (part i[0]! 0 32) ++ [])
  | .signPrepared => let n := signerCount P
    Equal π π' ([] ++ challengeHashes P (@attemptsOn π P (@source π P (keys T) i) i[n + 2]! i[n]! i[n + 4]!))
  | .signPreparedMu => let n := signerCount P; Equal π π' ([] ++ challengeHashes P (@attempts π P (@source π P (keys T) i) i[n]! i[n + 1]!))
  | _ => π = π'

theorem Fn.viewed {f : Fn} {i u : List Bytes} (lu : u.length = (f.free P).length)
    (vw : @Meaning.view π (@Fn.meaning π T P f) (u ++ (@Fn.meaning π T P f).shows i) =
      @Meaning.view π' (@Fn.meaning π' T P f) (u ++ (@Fn.meaning π T P f).shows i)) : f.Viewed π π' T P i := by
  cases f <;> rcases u with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp only [Fn.free, List.length_cons, List.length_nil] at lu <;> try omega
  all_goals simp only [Fn.Viewed, List.append_nil]
  case verify.cons.cons.nil | verifyMu.nil | preparePk.nil | verifyPrepared.cons.cons.nil | verifyPreparedMu.nil => exact view_none vw rfl rfl
  all_goals refine view_some vw ?_ ?_ <;>
    simp [Fn.meaning, Dsa.keygen, signC, signMuC, Dsa.prepareSk, Dsa.keygenPrepared, Dsa.signPrepared, Dsa.signPreparedMu, generating, opening, part]

attribute [local irreducible] opening attempts attemptsOn source mu

theorem Fn.both (w : T.windowSize ≤ 832) (f : Fn) {t i j} (e : f.judge T P cm t = true) (si : Shaped (shape (f.sig T P).params) i)
    (sj : Shaped (shape (f.sig T P).params) j) (pi : (@Fn.meaning π T P f).pre i) (pj : (@Fn.meaning π' T P f).pre j)
    (sh : (@Fn.meaning π T P f).shows i = (@Fn.meaning π' T P f).shows j) (vw : f.Viewed π π' T P i) :
    ∃ τ υ, Two π π' T P cm (f.ctx T P) (f.start T P cm).st (f.open T P) τ υ ∧ Named τ i (names (f.start T P cm).strs 0) ∧
      Named υ j (names (f.start T P cm).strs 0) := by
  simp only [Fn.judge, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Nat.blt_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨ft, un⟩, sg⟩, s1⟩, lo⟩, l32⟩, so⟩, -⟩ := e
  obtain ⟨ρ, a1, a2, a3⟩ := f.ready (cm := cm) w ft si pi (Fn.key_ok pi)
  obtain ⟨ξ, b1, b2, b3⟩ := f.ready (cm := cm) w ft sj pj (Fn.key_ok pj)
  have x : ∀ a k, (a, k) ∈ f.sized P → (atom a k).bytes (i ++ ρ) = i[a]! ∧ (atom a k).bytes (j ++ ξ) = j[a]! :=
    fun a k m => ⟨input_bytes si (Fn.sized_ok ft m) _, input_bytes sj (Fn.sized_ok ft m) _⟩
  have lt : ∀ a k, (a, k) ∈ f.sized P → a < i.length := fun _ _ m => (si.at (Fn.sized_ok ft m)).1
  have ll : j.length = i.length := sj.length.symm.trans si.length
  have whole : ∀ a, a < i.length → i[a]! = j[a]! → Str.bytes (i ++ ρ) [.seg ⟨a, 0, 0⟩] = Str.bytes (j ++ ξ) [.seg ⟨a, 0, 0⟩] ∧
      ((0 : Nat) = 0 → (i ++ ρ).getD a [] = (j ++ ξ).getD a []) := fun a l q => ⟨rfl, fun _ => by rw [whole_at l, whole_at (ll ▸ l), q]⟩
  have head : (0, skBytes P) ∈ f.sized P → part i[0]! 0 32 = part j[0]! 0 32 →
      Str.bytes (i ++ ρ) [.seg ⟨0, 0, 32⟩] = Str.bytes (j ++ ξ) [.seg ⟨0, 0, 32⟩] ∧ ((32 : Nat) = 0 → (i ++ ρ).getD 0 [] = (j ++ ξ).getD 0 []) := fun m q => by
    have u := si.at (Fn.sized_ok ft m)
    have v := sj.at (Fn.sized_ok ft m)
    refine ⟨?_, nofun⟩
    rw [bytes_seg (by rw [getD_old u.1, u.2, skBytes]; omega), bytes_seg (by rw [getD_old v.1, v.2, skBytes]; omega), whole_at u.1, whole_at v.1, q]
  have gen : Mt (i ++ ρ) (seeded P).1 (@seeds π P i[0]!) → Mt (j ++ ξ) (seeded P).1 (@seeds π' P j[0]!) →
      @generating π P i[0]! = @generating π' P j[0]! →
      (∀ g ∈ segs (sub (seeded P).1 0 32), Str.bytes (i ++ ρ) [.seg g] = Str.bytes (j ++ ξ) [.seg g] ∧
        (g.n = 0 → (i ++ ρ).getD g.a [] = (j ++ ξ).getD g.a [])) ∧
      @patterns π P ((sub (seeded P).1 32 64).bytes (i ++ ρ)) = @patterns π' P ((sub (seeded P).1 32 64).bytes (j ++ ξ)) := fun a b q => by
    simp only [generating, List.cons.injEq] at q
    refine ⟨fun g hg => ?_, by rw [bytes_sub, bytes_sub, ← a.eq so, ← b.eq so]; exact q.2⟩
    obtain ⟨g', e⟩ := List.length_eq_one_iff.1 s1
    rw [e] at sg hg
    cases List.mem_singleton.1 hg
    rw [← sg] at l32
    refine ⟨?_, fun z => by simp [Str.len, Piece.len, z] at l32⟩
    rw [show [Piece.seg g] = _ from sg, bytes_sub, bytes_sub, ← a.eq so, ← b.eq so]; exact q.1
  refine ⟨_, _, ⟨a1, b1, fun g hg => ⟨a1.n ▸ lo g hg, ?_⟩, a1.n ▸ un, b1.n ▸ un, ?_, ?_, ?_, ?_, ?_, ?_⟩, names_ok (σ := []) a2, names_ok (σ := []) b2⟩
  · cases f
    case keygen => exact (gen a3 b3 sh).1 g hg
    case keygenPrepared => exact (gen a3 b3 sh).1 g hg
    case sign =>
      have sh := after_two sh
      simp only [Fn.open, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact head (by simp [Fn.sized]) (opening_eq (after_opening sh.2.2).1).1
      · exact whole _ (lt 2 8 (by simp [Fn.sized, Fn.free])) sh.1
      · exact whole _ (lt 4 8 (by simp [Fn.sized, Fn.free])) sh.2.1
    case signMu => cases List.mem_singleton.1 hg; exact head (by simp [Fn.sized]) (opening_eq (after_opening sh).1).1
    case prepareSk => cases List.mem_singleton.1 hg; exact head (by simp [Fn.sized]) (opening_eq sh).1
    case signPrepared =>
      have sh := after_two sh
      simp only [Fn.open, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact whole _ (lt _ 8 (by simp [Fn.sized, Fn.free])) sh.1
      · exact whole _ (lt (signerCount P + 2 + 1) 8 (by simp [Fn.sized, Fn.free])) sh.2.1
    case signPreparedMu => cases hg
    all_goals
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
      have := List.mem_range.1 ha
      exact whole _ (by rw [← si.length]; omega) (congrArg (·[_]!) sh)
  · cases f <;> first | exact fun _ => (gen a3 b3 sh).2 | exact nofun
  · have k : (0, skBytes P) ∈ f.sized P → opening P i[0]! = opening P j[0]! → ∀ n < P.l + P.k,
        (Below (P.η + 1) (shortOf P ((atom 0 (skBytes P)).bytes (i ++ ρ)) n) ↔ Below (P.η + 1) (shortOf P ((atom 0 (skBytes P)).bytes (j ++ ξ)) n)) :=
      fun m q => by rw [(x _ _ m).1, (x _ _ m).2]; exact (opening_eq q).2
    cases f
    case sign => exact fun _ => k (by simp [Fn.sized]) (after_opening (after_two sh).2.2).1
    case signMu => exact fun _ => k (by simp [Fn.sized]) (after_opening sh).1
    case prepareSk => exact fun _ => k (by simp [Fn.sized]) sh
    all_goals exact nofun
  · cases f
    case sign =>
      have a := x 0 _ (by simp [Fn.sized] : (0, skBytes P) ∈ _)
      have b := x 5 32 (by simp [Fn.sized])
      have l := lt 5 32 (by simp [Fn.sized])
      simp only [Fn.ctx, Ctx.attempts, Ctx.muOf, a.1, a.2, b.1, b.2, whole_at (show 3 < i.length by omega), whole_at (show 1 < i.length by omega),
        whole_at (show 3 < j.length by omega), whole_at (show 1 < j.length by omega)]
      exact fun _ u w => attemptsOn_eq (whole_at (ρ := ρ) (show 3 < i.length by omega) ▸ u _ _ rfl)
        (whole_at (ρ := ξ) (show 3 < j.length by omega) ▸ w _ _ rfl) (after_opening (after_two sh).2.2).2 (challenge_eq vw)
    case signMu =>
      have a := x 0 _ (by simp [Fn.sized] : (0, skBytes P) ∈ _)
      have b := x 1 64 (by simp [Fn.sized])
      have c := x 2 32 (by simp [Fn.sized])
      simp only [Fn.ctx, Ctx.attempts, Ctx.muOf, a.1, a.2, b.1, b.2, c.1, c.2]
      exact fun _ _ _ => ⟨(after_opening sh).2, challenge_eq vw⟩
    case signPrepared =>
      have b := x (signerCount P + 4) 32 (by simp [Fn.sized])
      have l := lt (signerCount P + 4) 32 (by simp [Fn.sized])
      have k1 := Mt.eq a3 rfl
      have k2 := Mt.eq b3 rfl
      rw [ll] at k2
      simp only [Fn.ctx, Ctx.attempts, Ctx.muOf, si.length, ← k1, ← k2, b.1, b.2, whole_at (show signerCount P + 2 < i.length by omega),
        whole_at (show signerCount P < i.length by omega), whole_at (show signerCount P + 2 < j.length by omega),
        whole_at (show signerCount P < j.length by omega)]
      exact fun _ u w => attemptsOn_eq (whole_at (ρ := ρ) (show signerCount P + 2 < i.length by omega) ▸ u _ _ rfl)
        (whole_at (ρ := ξ) (show signerCount P + 2 < j.length by omega) ▸ w _ _ rfl) (after_two sh).2.2 (challenge_eq vw)
    case signPreparedMu =>
      have b := x (signerCount P) 64 (by simp [Fn.sized])
      have c := x (signerCount P + 1) 32 (by simp [Fn.sized])
      have k1 := Mt.eq a3 rfl
      have k2 := Mt.eq b3 rfl
      rw [ll] at k2
      simp only [Fn.ctx, Ctx.attempts, Ctx.muOf, si.length, ← k1, ← k2, b.1, b.2, c.1, c.2]
      exact fun _ _ _ => ⟨sh, challenge_eq vw⟩
    all_goals exact nofun
  · cases f
    case verify =>
      obtain rfl : i = j := sh
      have a := x 0 _ (by simp [Fn.sized] : (0, pkBytes P) ∈ _)
      have b := x 1 _ (by simp [Fn.sized] : (1, sigBytes P) ∈ _)
      have l := lt 5 8 (by simp [Fn.sized, Fn.free])
      simp only [Fn.ctx, Ctx.muOf, a.1, a.2, b.1, b.2, whole_at (show 4 < i.length by omega), whole_at (show 2 < i.length by omega),
        and_self, implies_true]
    case verifyMu =>
      obtain rfl : i = j := sh
      have a := x 0 _ (by simp [Fn.sized] : (0, pkBytes P) ∈ _)
      have b := x 1 _ (by simp [Fn.sized] : (1, sigBytes P) ∈ _)
      have c := x 2 64 (by simp [Fn.sized])
      simp only [Fn.ctx, Ctx.muOf, a.1, a.2, b.1, b.2, c.1, c.2, and_self, implies_true]
    case verifyPrepared =>
      obtain rfl : i = j := sh
      obtain rfl : π = π' := vw
      have b := x (verifierCount P) (sigBytes P) (by simp [Fn.sized])
      have l := lt (verifierCount P + 3 + 1) 8 (by simp [Fn.sized, Fn.free])
      simp only [Fn.ctx, Ctx.muOf, si.length, ← Mt.eq a3 rfl, ← Mt.eq b3 rfl, b.1, b.2, whole_at (show verifierCount P + 3 < i.length by omega),
        whole_at (show verifierCount P + 1 < i.length by omega), and_self, implies_true]
    case verifyPreparedMu =>
      obtain rfl : i = j := sh
      obtain rfl : π = π' := vw
      have b := x (verifierCount P) (sigBytes P) (by simp [Fn.sized])
      have c := x (verifierCount P + 1) 64 (by simp [Fn.sized])
      simp only [Fn.ctx, Ctx.muOf, si.length, ← Mt.eq a3 rfl, ← Mt.eq b3 rfl, b.1, b.2, c.1, c.2, and_self, implies_true]
    all_goals exact nofun
  · cases f <;> first | exact fun a => Bool.noConfusion a | exact fun _ => vw
  · have k : (0, skBytes P) ∈ f.sized P → opening P i[0]! = opening P j[0]! →
        (atom 0 (skBytes P)).bytes (i ++ ρ) = i[0]! ∧ part i[0]! 0 32 = part ((atom 0 (skBytes P)).bytes (j ++ ξ)) 0 32 :=
      fun m q => ⟨(x _ _ m).1, (x _ _ m).2 ▸ (opening_eq q).1⟩
    cases f
    case keygen => exact fun _ => a3.eq so ▸ b3.eq so ▸ matrix_eq (List.head_eq_of_cons_eq sh) vw
    case keygenPrepared => exact fun _ => a3.eq so ▸ b3.eq so ▸ matrix_eq (List.head_eq_of_cons_eq sh) vw
    case sign => have := k (by simp [Fn.sized]) (after_opening (after_two sh).2.2).1; exact fun _ => this.1.symm ▸ matrix_eq this.2 vw
    case signMu => have := k (by simp [Fn.sized]) (after_opening sh).1; exact fun _ => this.1.symm ▸ matrix_eq this.2 vw
    case prepareSk => have := k (by simp [Fn.sized]) sh; exact fun _ => this.1.symm ▸ matrix_eq this.2 vw
    all_goals exact nofun

theorem Fn.settled (v : Valid P) (w : T.windowSize ≤ 832) (f : Fn) {t g} (e : f.judge T P cm t = true) (like : Like (f.sig T P) g) :
    Settles (@table · T P cm) t (@Fn.meaning · T P f) g := by
  have e' := e
  simp only [Fn.judge, Bool.and_eq_true, Fn.judgeWith, Option.any_eq_true] at e'
  obtain ⟨⟨⟨⟨⟨⟨⟨ft, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, y, q, fin⟩ := e'
  have like' (π : Perm) : Like (f.meaning T P).sig g := f.sig_eq T P ▸ like
  obtain ⟨ω, h⟩ := calm_of_quiet (fun π : Perm => (sem T P (table T P cm)).sponge) (@table · T P cm) (Alike P (f.ctx T P)) (fun _ => marking_ok v)
    (fun _ _ => opened_ok v) q (fun (π : Perm) i => i.map (·.length) = g.inSizes ∧ (f.meaning T P).pre i)
    (fun (π : Perm) i => sight (@Fn.meaning · T P f) π (Meaning.seen { f.meaning T P with sig := g } i)) fun π π' i j a b s => by
      obtain ⟨s1, s2⟩ := Prod.mk.inj s
      obtain ⟨u, lu, eu⟩ := seen_split (μ := @Fn.meaning π T P f) a.1
      rw [← s1, eu] at s2
      exact f.both w e (Fn.shaped (like' π) a.1) (Fn.shaped (like' π') b.1) a.2 b.2 (shows_eq a.1 b.1 s1)
        (Fn.viewed (by rw [lu, show g.inPublic = _ from like_flat (fun _ => rfl) like.2.1 like.2.2]; exact f.words) s2)
  refine ⟨ω, fun π i l p => h π i _ ⟨l, p⟩ (Fn.good v w f ?_ (like' π) l p)⟩
  rw [Fn.check, ft, passes, quiet_walk _ q]; exact fin

end PQ.Dsa
