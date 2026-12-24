import Proof.Top.All
import Proof.Dsa.Served
/-! # The check for each function of the interface -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top
open Spec.Keccak (little)
variable [π : Perm]

inductive Fn where
  | keygen | sign | signMu | verify | verifyMu | prepareSk | keygenPrepared | signPrepared | signPreparedMu
  | preparePk | verifyPrepared | verifyPreparedMu
  deriving DecidableEq, Repr

def Fn.all : List Fn := [.keygen, .sign, .signMu, .verify, .verifyMu, .prepareSk, .keygenPrepared, .signPrepared, .signPreparedMu,
  .preparePk, .verifyPrepared, .verifyPreparedMu]

def Fn.name : Fn → String
  | .keygen => "keygen" | .sign => "sign" | .signMu => "sign_mu" | .verify => "verify" | .verifyMu => "verify_mu"
  | .prepareSk => "prepare_sk" | .keygenPrepared => "keygen_prepared" | .signPrepared => "sign_prepared"
  | .signPreparedMu => "sign_prepared_mu" | .preparePk => "prepare_pk" | .verifyPrepared => "verify_prepared"
  | .verifyPreparedMu => "verify_prepared_mu"

variable (T : Target) (P : Params) (cm : List Nat → Common)

noncomputable def Fn.meaning : Fn → Meaning
  | .keygen => Dsa.keygen P
  | .sign => signC P
  | .signMu => signMuC P
  | .verify => verifyMessage P
  | .verifyMu => verifyMuC P
  | .prepareSk => Dsa.prepareSk P (keys T)
  | .keygenPrepared => Dsa.keygenPrepared P (keys T)
  | .signPrepared => Dsa.signPrepared P (keys T)
  | .signPreparedMu => Dsa.signPreparedMu P (keys T)
  | .preparePk => Dsa.preparePk P (keys T)
  | .verifyPrepared => Dsa.verifyPrepared P (keys T)
  | .verifyPreparedMu => Dsa.verifyPreparedMu P (keys T)

def Fn.sig : Fn → Sig
  | .keygen => fn [.output (pkBytes P), .output (skBytes P), .input 32]
  | .sign => fn [.output (sigBytes P), .input (skBytes P), .free, .word true, .free, .word true, .input 32]
  | .signMu => fn [.output (sigBytes P), .input (skBytes P), .input 64, .input 32]
  | .verify => fn [.input (pkBytes P), .input (sigBytes P), .free, .word true, .free, .word true]
  | .verifyMu => fn [.input (pkBytes P), .input (sigBytes P), .input 64]
  | .prepareSk => fn [made (signerBytes P) (signerSpans T P), .input (skBytes P)]
  | .keygenPrepared => fn [.buffer (pkBytes P) 1 [] [(0, pkBytes P)] [] true, made (signerBytes P) (signerSpans T P), .input 32]
  | .signPrepared => fn [.output (sigBytes P), kept (signerBytes P) (signerSpans T P), .free, .word true, .free, .word true, .input 32]
  | .signPreparedMu => fn [.output (sigBytes P), kept (signerBytes P) (signerSpans T P), .input 64, .input 32]
  | .preparePk => fn [made (verifierBytes P) (verifierSpans P), .input (pkBytes P)]
  | .verifyPrepared => fn [kept (verifierBytes P) (verifierSpans P), .input (sigBytes P), .free, .word true, .free, .word true]
  | .verifyPreparedMu => fn [kept (verifierBytes P) (verifierSpans P), .input (sigBytes P), .input 64]

variable {π}

theorem Fn.sig_eq (f : Fn) : (f.meaning T P).sig = f.sig T P := by cases f <;> rfl

variable [π]

/-- The inputs of variable length. -/
def Fn.free : Fn → List Nat
  | .sign => [1, 3]
  | .verify => [2, 4]
  | .signPrepared => [signerCount P, signerCount P + 2]
  | .verifyPrepared => [verifierCount P + 1, verifierCount P + 3]
  | _ => []

def entrySizes : List (Nat × Nat) := (List.range (P.l * P.k)).map fun j => (1 + j, 1024)

/-- Inputs whose sizes the proofs use. -/
def Fn.sized (f : Fn) : List (Nat × Nat) := (f.free P).map (fun j => (j + 1, 8)) ++
  match f with
  | .keygen | .keygenPrepared => [(0, 32)]
  | .sign => [(0, skBytes P), (5, 32)]
  | .signMu => [(0, skBytes P), (1, 64), (2, 32)]
  | .verify => [(0, pkBytes P), (1, sigBytes P)]
  | .verifyMu => [(0, pkBytes P), (1, sigBytes P), (2, 64)]
  | .prepareSk => [(0, skBytes P)]
  | .preparePk => [(0, pkBytes P)]
  | .signPrepared => (signerCount P + 4, 32) :: entrySizes P
  | .signPreparedMu => (signerCount P, 64) :: (signerCount P + 1, 32) :: entrySizes P
  | .verifyPrepared => (verifierCount P, sigBytes P) :: (entrySizes P ++ (List.range P.k).map fun r => (1 + P.l * P.k + r, 1024))
  | .verifyPreparedMu => (verifierCount P, sigBytes P) :: (verifierCount P + 1, 64) ::
      (entrySizes P ++ (List.range P.k).map fun r => (1 + P.l * P.k + r, 1024))

/-- The expanded seed of key generation, as a term made before symbolic execution. -/
def seeded : Str × S := (lengths (fresh 1) []).xof 136 (atom 0 32 ++ const P.k 1 ++ const P.l 1).norm 128

def Fn.start (f : Fn) : Start :=
  match f with
  | .keygen | .keygenPrepared => ⟨[some (atom 0 32)], (seeded P).2⟩
  | .signPrepared | .signPreparedMu => .keyed (f.sig T P).params (f.free P) (signerStart T P cm)
  | .verifyPrepared | .verifyPreparedMu => .keyed (f.sig T P).params (f.free P) (verifierStart T P cm)
  | _ => .plain (f.sig T P).params (f.free P)

def finKeygenPrepared (c : Nat) (s : S) (o : List Str) : Bool :=
  let seed := (atom 0 32 ++ const P.k 1 ++ const P.l 1).norm
  let x := (s.xof 136 seed 128).1
  let full := either (fullA P s x) (fullS P s (sub x 32 64))
  let source (j : Nat) := partAt (callAny s (atomOf (strAt o j))).2 0
  let sk := (sub x 0 32 ++ strAt o 1 ++ flat (P.l + P.k) (fun n => source (2 + P.l * P.k + n)) ++
    flat P.k fun r => source (2 + P.l * P.k + (P.l + P.k) + r)).norm
  x.len == 128 && streams s 136 seed x 0 &&
    if c = 0 then verdict (either full (ownWindow T P cm s (sub x 32 64)))
      (fun s => making T P cm s x (strAt o 0) sk && signer T P cm s sk (o.drop 1)) s (lastOf o)
    else refuted full s

def Fn.fin (f : Fn) : Nat → S → List Str → Bool :=
  let n := (shape (f.sig T P).params).length
  match f with
  | .keygen => finKeygen T P cm
  | .sign => finSign T P cm (atom 0 (skBytes P)) 1
  | .signMu => finSignMu T P cm (atom 0 (skBytes P)) 1
  | .verify => finVerify T P cm (atom 0 (pkBytes P)) 1
  | .verifyMu => finVerifyMu T P cm (atom 0 (pkBytes P)) 1
  | .prepareSk => finPrepareSk T P cm
  | .keygenPrepared => finKeygenPrepared T P cm
  | .signPrepared => finSign T P cm (atom n (skBytes P)) (signerCount P)
  | .signPreparedMu => finSignMu T P cm (atom n (skBytes P)) (signerCount P)
  | .preparePk => finPreparePk T P cm
  | .verifyPrepared => finVerify T P cm (atom n (pkBytes P)) (verifierCount P)
  | .verifyPreparedMu => finVerifyMu T P cm (atom n (pkBytes P)) (verifierCount P)

def Fn.ctx (f : Fn) : Ctx :=
  let n := (shape (f.sig T P).params).length
  let no : Ctx := ⟨false, false, false, false, false, false, [], [], [], [], [], [], [], []⟩
  let (a, b) := (signerCount P, verifierCount P)
  match f with
  | .keygen | .keygenPrepared => { no with gen := true, expands := true, seed := sub (seeded P).1 32 64, key := (seeded P).1 }
  | .sign => { no with opens := true, signs := true, expands := true, key := atom 0 (skBytes P), sk := atom 0 (skBytes P), rnd := atom 5 32, ws := [3, 1] }
  | .signMu => { no with opens := true, signs := true, expands := true, key := atom 0 (skBytes P), sk := atom 0 (skBytes P), mu := atom 1 64, rnd := atom 2 32 }
  | .verify => { no with checks := true, all := true, pk := atom 0 (pkBytes P), σ := atom 1 (sigBytes P), ws := [4, 2] }
  | .verifyMu => { no with checks := true, all := true, pk := atom 0 (pkBytes P), σ := atom 1 (sigBytes P), mu := atom 2 64 }
  | .prepareSk => { no with opens := true, expands := true, key := atom 0 (skBytes P), sk := atom 0 (skBytes P) }
  | .preparePk => { no with all := true }
  | .signPrepared => { no with signs := true, sk := atom n (skBytes P), rnd := atom (a + 4) 32, ws := [a + 2, a] }
  | .signPreparedMu => { no with signs := true, sk := atom n (skBytes P), mu := atom a 64, rnd := atom (a + 1) 32 }
  | .verifyPrepared => { no with checks := true, all := true, pk := atom n (pkBytes P), σ := atom b (sigBytes P), ws := [b + 3, b + 1] }
  | .verifyPreparedMu => { no with checks := true, all := true, pk := atom n (pkBytes P), σ := atom b (sigBytes P), mu := atom (b + 1) 64 }

def Fn.fits (f : Fn) : Bool := (f.sized P).all fun x => (shape (f.sig T P).params)[x.1]? == some (some x.2)

def Fn.check (f : Fn) (t : Tree) : Bool := f.fits T P && passes T P cm (f.ctx T P) (f.start T P cm) t (f.fin T P cm)

/-- The inputs hold the key precomputed from this one. -/
def Fn.Key (key : Bytes) (i : List Bytes) : Fn → Prop
  | .signPrepared | .signPreparedMu => Signer T P key i
  | .verifyPrepared | .verifyPreparedMu => Verifier T P key i
  | _ => True

/-- What the initial state holds besides the inputs. -/
def Fn.Held (key : Bytes) (i τ : List Bytes) : Fn → Prop
  | .signPrepared | .signPreparedMu => Mt τ (atom i.length (skBytes P)) key
  | .verifyPrepared | .verifyPreparedMu => Mt τ (atom i.length (pkBytes P)) key
  | .keygen | .keygenPrepared => Mt τ (seeded P).1 (seeds P i[0]!)
  | _ => True

variable {T P cm} {τ ρ ε : List Bytes} {s : S}

variable {π}

theorem last_val (o : List Str) : (lastOf o).nat τ = little (vals τ o).getLast! := by
  rw [lastOf, Str.nat, ← vals_at, List.getLast!_eq_getElem!]; simp [vals]

theorem nat_at (o : List Str) (j : Nat) : (strAt o j).nat τ = little (vals τ o)[j]! := by rw [vals_at]; rfl

theorem long_ok {ins : List Bytes} (h : Fine T P cm (ins ++ ρ) s) {j v} (lt : j < ins.length) (a : isLength s (atom (j + 1) 8) j = true)
    (b : isByte s (atom (j + 1) 8) = some v) : ins[j]!.length < 256 ↔ v = true := by
  rw [← isByte_ok h b, isLength_ok h a, getD_old lt]; simp; rfl

theorem whole_at {ins : List Bytes} {j} (lt : j < ins.length) : (ins ++ ρ).getD j [] = ins[j]! := by rw [getD_old lt]; simp; rfl

theorem finSign_ok (v : Valid P) {ins : List Bytes} (h : Fine T P cm (ins ++ ρ) s) {sk key j c o} (hk : sk.bytes (ins ++ ρ) = key)
    (hr : (atom (j + 4) 32).bytes (ins ++ ρ) = ins[j + 4]!) (lt : j + 2 < ins.length) (e : finSign T P cm sk j c s o = true) :
    if c = 0 then ins[j + 2]!.length < 256 ∧ Signs P key (mu (part key 64 64) ins[j + 2]! ins[j]!) ins[j + 4]! (vals (ins ++ ρ) o)[0]!
      (little (vals (ins ++ ρ) o)[1]!)
    else 256 ≤ ins[j + 2]!.length ∨ Refuses P key (mu (part key 64 64) ins[j + 2]! ins[j]!) ins[j + 4]! := by
  have m : ∀ x, isMu s (· == sub sk 64 64) (j + 2) j x = true → x.bytes (ins ++ ρ) = mu (part key 64 64) ins[j + 2]! ins[j]! := fun x e => by
    rw [isMu_ok h (fun y q => by rw [eq_of_beq q, bytes_sub, hk]) e, whole_at lt, whole_at (by omega)]
  unfold finSign at e
  split <;> rename_i q <;> simp only [q, ite_true, ite_false, notLong, tooLong, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at e
  · exact ⟨(long_ok h lt e.1.1 e.1.2).2 rfl, by have := signed_ok h m e.2; rwa [hk, hr, nat_at, ← vals_at] at this⟩
  · exact e.imp (fun e => Nat.le_of_not_lt (mt (long_ok (v := false) h lt e.1 e.2).1 nofun)) fun e => by have := refusing_ok v h m e; rwa [hk, hr] at this

theorem finSignMu_ok (v : Valid P) (h : Fine T P cm τ s) {sk key j c o μ rnd} (hk : sk.bytes τ = key) (hm : (atom j 64).bytes τ = μ)
    (hr : (atom (j + 1) 32).bytes τ = rnd) (e : finSignMu T P cm sk j c s o = true) :
    if c = 0 then Signs P key μ rnd (vals τ o)[0]! (little (vals τ o)[1]!) else Refuses P key μ rnd := by
  have m : ∀ x, (x == atom j 64) = true → x.bytes τ = μ := fun x e => by rw [eq_of_beq e, hm]
  unfold finSignMu at e
  subst hk hr
  split <;> rename_i q <;> simp only [q, ite_true, ite_false] at e
  · rw [vals_at, ← nat_at]; exact signed_ok h m e
  · exact refusing_ok v h m e

theorem finVerifyMu_ok (v : Valid P) (h : Fine T P cm τ s) {pk key j c o μ σ} (hk : pk.bytes τ = key)
    (hs : (atom j (sigBytes P)).bytes τ = σ) (hm : (atom (j + 1) 64).bytes τ = μ) (e : finVerifyMu T P cm pk j c s o = true) :
    c = 0 ∧ Verifies P key μ σ (little (vals τ o)[0]!) := by
  simp only [finVerifyMu, Bool.and_eq_true, beq_iff_eq] at e
  subst hk hs
  exact ⟨e.1, nat_at o 0 ▸ verified_ok v h (fun x e => by rw [eq_of_beq e, hm]) e.2⟩

theorem finVerify_ok (v : Valid P) {ins : List Bytes} (h : Fine T P cm (ins ++ ρ) s) {pk key j c o} (hk : pk.bytes (ins ++ ρ) = key)
    (hs : (atom j (sigBytes P)).bytes (ins ++ ρ) = ins[j]!) (lt : j + 3 < ins.length) (g : (strAt o 0).below (ins ++ ρ).length = true)
    (e : finVerify T P cm pk j c s o = true) : c = 0 ∧
    if ins[j + 3]!.length < 256 then Verifies P key (mu (H key 64) ins[j + 3]! ins[j + 1]!) ins[j]! (little (vals (ins ++ ρ) o)[0]!)
    else little (vals (ins ++ ρ) o)[0]! = 0 := by
  simp only [finVerify, notLong, tooLong, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at e
  refine ⟨e.1, ?_⟩
  rw [← nat_at]
  rcases e.2 with e | e
  · rw [ite_eq_right (mt (long_ok (v := false) h lt e.1.1 e.1.2).1 nofun)]; exact h.value g e.2
  · rw [ite_eq_left ((long_ok h lt e.1.1 e.1.2).2 rfl), ← hs]
    exact hk ▸ verified_ok v h (fun x q => by
      rw [isMu_ok (tr := H (pk.bytes (ins ++ ρ)) 64) h (fun y q => by
        simp only [hashed, Bool.and_eq_true, beq_iff_eq] at q; rw [hashes_ok h q.2, q.1]) q, whole_at lt, whole_at (by omega)]) e.2

theorem finKeygenPrepared_ok (v : Valid P) (h : Fine T P cm τ s) {c o} (e : finKeygenPrepared T P cm c s o = true) :
    if c = 0 then (little (vals τ o).getLast! = 1 ∧ ∃ sk, keyGenInternal P ((atom 0 32).bytes τ) = some ((vals τ o)[0]!, sk) ∧
      Signer T P sk ((vals τ o).drop 1)) ∨ little (vals τ o).getLast! = 0 ∧ FallsShort P ((atom 0 32).bytes τ)
    else FallsShort P ((atom 0 32).bytes τ) := by
  simp only [finKeygenPrepared, Bool.and_eq_true, beq_iff_eq] at e
  have hx := hashes_ok h e.1.2
  rw [e.1.1, bytes_norm, bytes_append, bytes_append, bytes_const, bytes_const] at hx
  generalize (St.xof s 136 _ 128).1 = x at e hx
  have full := fun g : FullA P (List.take 32 (x.bytes τ)) ∧ FullS P (List.take 64 (List.drop 32 (x.bytes τ))) =>
    (fullA_ok (key := x) h g.1).either (fullS_ok (ρ := sub x 32 64) v h (by rw [bytes_sub]; exact g.2))
  rw [hx] at full
  have e := e.2
  split <;> rename_i q <;> simp only [q, ite_true, ite_false] at e
  · rw [← last_val, vals_at]
    exact (verdict_ok h e fun s' h' y => And.intro (making_ok v h' hx (Bool.and_eq_true_iff.1 y).1)
      (signer_ok h' (Bool.and_eq_true_iff.1 y).2)).imp (fun k => ⟨k.1, _, k.2.1, by rw [vals, ← List.map_drop]; exact k.2.2⟩)
      fun k => ⟨k.1, fun g => k.2 ((full g).either (ownWindow_ok v h))⟩
  · exact fun g => refuted_ok h e (full g)

theorem Fn.shaped {f : Fn} {g ins} (like : Like (f.meaning T P).sig g) (len : ins.map (·.length) = g.inSizes) :
    Shaped (shape (f.sig T P).params) ins := like_shaped (g' := g.params) (f.sig_eq T P ▸ like.2.1) (f.sig_eq T P ▸ like.2.2) len

theorem Fn.lengths {f : Fn} {ins} (pre : (f.meaning T P).pre ins) : ∀ j ∈ f.free P, little ins[j + 1]! = ins[j]!.length := by
  have two : ∀ {a c : Nat}, Lengths ins a → c = a + 2 → ∀ j ∈ [a, c], little ins[j + 1]! = ins[j]!.length := fun l e j hj => by
    subst e; rcases List.mem_cons.1 hj with rfl | hj
    · exact l.1
    · rw [List.mem_singleton.1 hj]; exact l.2
  cases f <;> first | exact two pre rfl | exact two pre.2 rfl | exact fun _ h => (List.not_mem_nil h).elim

theorem Fn.sized_ok {f : Fn} (e : f.fits T P = true) {j k} (m : (j, k) ∈ f.sized P) : (shape (f.sig T P).params)[j]? = some (some k) :=
  eq_of_beq (List.all_eq_true.1 e _ m)

theorem Fn.ready (w : T.windowSize ≤ 832) (f : Fn) {key ins} (e : f.fits T P = true) (sh : Shaped (shape (f.sig T P).params) ins)
    (pre : (f.meaning T P).pre ins) (k : f.Key T P key ins) :
    ∃ ρ, Fine T P cm (ins ++ ρ) (f.start T P cm).st ∧ Naming (ins ++ ρ) (f.start T P cm).strs ins 0 ∧ f.Held P key ins (ins ++ ρ) := by
  have sz := @Fn.sized_ok T P f e
  have lt : ∀ j k, (j, k) ∈ f.sized P → j < ins.length := fun _ _ m => (sh.at (sz m)).1
  have fr : ∀ j ∈ f.free P, (shape (f.sig T P).params)[j + 1]? = some (some 8) ∧ little ins[j + 1]! = ins[j]!.length :=
    fun j hj => ⟨sz (List.mem_append_left _ (List.mem_map.2 ⟨j, hj, rfl⟩)), Fn.lengths pre j hj⟩
  have en : (∀ x ∈ entrySizes P, x ∈ f.sized P) → ∀ j < P.l * P.k, 1 + j < ins.length ∧ (ins.getD (1 + j) []).length = 1024 :=
    fun k j hj => sh.at (sz (k _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
  have held : ∀ {ρ n}, (atom ins.length n).bytes (ins ++ ρ) = key ∧ ins.length < (ins ++ ρ).length → Mt (ins ++ ρ) (atom ins.length n) key :=
    fun q => q.1 ▸ Mt.of (by simpa [atom, Str.below] using q.2) rfl
  have gen : Shaped [some 32] ins → ∃ ρ, Fine T P cm (ins ++ ρ) (seeded P).2 ∧ Naming (ins ++ ρ) [some (atom 0 32)] ins 0 ∧
      Mt (ins ++ ρ) (seeded P).1 (seeds P ins[0]!) := fun sh => by
    match ins, sh with
    | [x], sh =>
      have m : Mt [x] (atom 0 32) x := Mt.seg (τ := [x]) (by simp) (sh.1 _ rfl)
      have c : ∀ v, Mt [x] (const v 1) (integerToBytes v 1) := fun v => bytes_const (τ := [x]) 1 v ▸ Mt.of rfl rfl
      obtain ⟨ρ, a, b⟩ := (fresh_ok (T := T) (P := P) (cm := cm) [x]).xof (rate := 136) (by decide) (by decide)
        ((m.append (c P.k)).append (c P.l)).norm 128
      exact ⟨ρ, a, ⟨m.mono _, trivial⟩, b⟩
  have nf : ∀ n a o j p, isFree (.buffer n a [] o j p) = false := fun _ _ _ _ _ => by unfold isFree; split <;> simp_all
  have one : isFree (.buffer 32 1 [(0, 32)] [] [] false) = false := rfl
  have t1 : (∀ r < P.k, (1 + P.l * P.k + r, 1024) ∈ f.sized P) → ∀ r < P.k, ins[1 + P.l * P.k + r]!.length = 1024 := fun k r hr => by
    have := (sh.at (sz (k r hr))).2
    rw [List.getElem!_eq_getElem?_getD]; rw [List.getD_eq_getElem?_getD] at this; exact this
  cases f
  case keygen => exact gen (by simpa [shape, Fn.sig, fn, Param.output, nf, Sig.inSizes, Param.input, one] using sh)
  case keygenPrepared => exact gen (by simpa [shape, Fn.sig, fn, Param.output, made, nf, Sig.inSizes, Param.input, one] using sh)
  case signPrepared =>
    obtain ⟨ρ, st, kb⟩ := signer_start (cm := cm) k (by have := lt (signerCount P + 4) 32 (by simp [Fn.sized]); omega)
      (en fun x hx => by simp [Fn.sized, hx]) w
    exact ⟨ρ, (keyed_start sh fr st).1, (keyed_start sh fr st).2, held kb⟩
  case signPreparedMu =>
    obtain ⟨ρ, st, kb⟩ := signer_start (cm := cm) k (by have := lt (signerCount P) 64 (by simp [Fn.sized]); omega)
      (en fun x hx => by simp [Fn.sized, hx]) w
    exact ⟨ρ, (keyed_start sh fr st).1, (keyed_start sh fr st).2, held kb⟩
  case verifyPrepared =>
    obtain ⟨ρ, st, kb⟩ := verifier_start (cm := cm) k (by have := lt (verifierCount P) (sigBytes P) (by simp [Fn.sized]); omega)
      (en fun x hx => by simp [Fn.sized, hx]) (t1 fun r hr => by simp [Fn.sized, hr])
    exact ⟨ρ, (keyed_start sh fr st).1, (keyed_start sh fr st).2, held kb⟩
  case verifyPreparedMu =>
    obtain ⟨ρ, st, kb⟩ := verifier_start (cm := cm) k (by have := lt (verifierCount P) (sigBytes P) (by simp [Fn.sized]); omega)
      (en fun x hx => by simp [Fn.sized, hx]) (t1 fun r hr => by simp [Fn.sized, hr])
    exact ⟨ρ, (keyed_start sh fr st).1, (keyed_start sh fr st).2, held kb⟩
  all_goals exact ⟨[], (plain_start sh fr).1, (plain_start (T := T) (P := P) (cm := cm) sh fr).2, trivial⟩

attribute [local irreducible] signMu verifyMu Refuses Returns FallsShort keyGenInternal Signer Verifier InRange FullA H

theorem Fn.good (v : Valid P) (w : T.windowSize ≤ 832) (f : Fn) {t g ins} (e : f.check T P cm t = true) (like : Like (f.meaning T P).sig g)
    (len : ins.map (·.length) = g.inSizes) (pre : (f.meaning T P).pre ins) :
    Good (table T P cm) t ins fun c outs => if c = 0 then (f.meaning T P).post ins outs else (f.meaning T P).fails ins := by
  have tr : ∀ sk, (skDecode P sk).tr = part sk 64 64 := fun sk => by rw [skDecode_eq P sk (n := sBytes P.η) rfl]
  have each : ∀ {K : Bytes → Prop} {a : Bytes → List Bytes → Prop} {b : Bytes → Prop}, (∃ k, K k) →
      (∀ k, K k → Good (table T P cm) t ins fun c o => if c = 0 then a k o else b k) →
      Good (table T P cm) t ins fun c o => if c = 0 then ∀ k, K k → a k o else ∀ k, K k → b k := fun {K _ _} ⟨k, x⟩ h =>
    (Good.all t (α := {k // K k}) ⟨k, x⟩ fun y => h y.1 y.2).mono fun c o y => by
      split <;> rename_i z <;> simp only [z, ite_true, ite_false] at y <;> exact fun k x => y ⟨k, x⟩
  rw [Fn.check, Bool.and_eq_true] at e
  have sh := Fn.shaped like len
  have sz : ∀ x ∈ f.sized P, _ := fun x m => Fn.sized_ok (j := x.1) (k := x.2) e.1 m
  have ready := fun key => Fn.ready (cm := cm) (key := key) w f e.1 sh pre
  have b : ∀ {j k}, (j, k) ∈ f.sized P → ∀ ρ ε, (atom j k).bytes (ins ++ ρ ++ ε) = ins[j]! := fun m ρ ε => by
    rw [List.append_assoc]; exact input_bytes sh (sz _ m) _
  have b' : ∀ j k, (j, k) ∈ f.sized P → ∀ ρ, (atom j k).bytes (ins ++ ρ) = ins[j]! := fun _ _ m ρ => input_bytes sh (sz _ m) _
  have b : ∀ j k, (j, k) ∈ f.sized P → ∀ ρ ε, (atom j k).bytes (ins ++ ρ ++ ε) = ins[j]! := fun _ _ => b
  have lt : ∀ {j k}, (j, k) ∈ f.sized P → j < ins.length := fun m => (sh.at (sz _ m)).1
  have later : ∀ {ρ ε n k}, Mt (ins ++ ρ) (atom ins.length n) k → (atom ins.length n).bytes (ins ++ ρ ++ ε) = k :=
    fun q => ((q.mono _).eq rfl).symm
  have never : ∀ {c : Nat} {K : Bytes → Prop} {a : Prop}, (∃ k, K k) → (if c = 0 then a else ∀ k, K k → False) → if c = 0 then a else False :=
    fun ⟨k, x⟩ y => by split <;> rename_i z <;> simp only [z, ite_true, ite_false] at y; exact y; exact y k x
  have e := e.2
  cases f
  case keygen =>
    obtain ⟨ρ, h, n, -⟩ := ready [] trivial
    refine passes_ok v e h n fun c s o ε h g e => ?_
    simp only [Fn.fin, finKeygen, Bool.and_eq_true, beq_iff_eq] at e
    have := generated_ok v h (below_at g 2) e.2
    rw [b 0 32 (by simp [Fn.sized]), nat_at, ← vals_at, ← vals_at] at this
    rw [ite_eq_left e.1]; exact this
  case keygenPrepared =>
    obtain ⟨ρ, h, n, -⟩ := ready [] trivial
    refine passes_ok v e h n fun c s o ε h _ e => ?_
    have := finKeygenPrepared_ok v h e
    simp only [Fn.meaning, Dsa.keygenPrepared, signs_eq]
    rwa [b 0 32 (by simp [Fn.sized])] at this
  case sign =>
    obtain ⟨ρ, h, n, -⟩ := ready [] trivial
    refine passes_ok v e h n fun c s o ε h _ e => ?_
    rw [List.append_assoc] at h ⊢
    simp only [Fn.meaning, signC, Spec.Dsa.sign, signInternal, tr]
    exact finSign_ok (j := 1) v h (b' 0 (skBytes P) (by simp [Fn.sized]) _) (b' 5 32 (by simp [Fn.sized]) _)
      (by have := lt (j := 5) (k := 32) (by simp [Fn.sized]); omega) e
  case signMu =>
    obtain ⟨ρ, h, n, -⟩ := ready [] trivial
    exact passes_ok v e h n fun c s o ε h _ e => finSignMu_ok (j := 1) v h (b 0 (skBytes P) (by simp [Fn.sized]) _ _) (b 1 64 (by simp [Fn.sized]) _ _) (b 2 32 (by simp [Fn.sized]) _ _) e
  case verify =>
    obtain ⟨ρ, h, n, -⟩ := ready [] trivial
    refine passes_ok v e h n fun c s o ε h g e => ?_
    rw [List.append_assoc] at h g ⊢
    have := finVerify_ok (j := 1) v h (b' 0 (pkBytes P) (by simp [Fn.sized]) _) (b' 1 (sigBytes P) (by simp [Fn.sized]) _)
      (by have := lt (j := 5) (k := 8) (by simp [Fn.sized, Fn.free]); omega) (below_at g 0) e
    rw [ite_eq_left this.1]; exact this.2
  case verifyMu =>
    obtain ⟨ρ, h, n, -⟩ := ready [] trivial
    refine passes_ok v e h n fun c s o ε h _ e => ?_
    have := finVerifyMu_ok (j := 1) v h (b 0 (pkBytes P) (by simp [Fn.sized]) _ _) (b 1 (sigBytes P) (by simp [Fn.sized]) _ _) (b 2 64 (by simp [Fn.sized]) _ _) e
    rw [ite_eq_left this.1]; exact this.2
  case prepareSk =>
    obtain ⟨ρ, h, n, -⟩ := ready [] trivial
    refine passes_ok v e h n fun c s o ε h _ e => ?_
    simp only [Fn.fin, finPrepareSk, Bool.and_eq_true, beq_iff_eq] at e
    have := verdict_ok h e.2 fun s' h' y => signer_ok h' y
    have k := b 0 (skBytes P) (by simp [Fn.sized]) ρ ε
    rw [last_val, k] at this
    simp only [Fn.meaning, Dsa.prepareSk, signs_eq]
    rw [ite_eq_left e.1]
    exact this.imp (fun x => ⟨x.1, (by have := x.2; unfold Signer at this; exact this.2.2.2.1), x.2⟩) fun x => ⟨x.1, Classical.byContradiction fun n => by
      simp only [not_or, not_not] at n; exact x.2 ((inR_ok h (k ▸ n.1)).either (fullA_ok h (k ▸ n.2)))⟩
  case preparePk =>
    obtain ⟨ρ, h, n, -⟩ := ready [] trivial
    refine passes_ok v e h n fun c s o ε h _ e => ?_
    simp only [Fn.fin, finPreparePk, Bool.and_eq_true, beq_iff_eq] at e
    have := verdict_ok h e.2 fun s' h' y => verifier_ok h' y
    have k := b 0 (pkBytes P) (by simp [Fn.sized]) ρ ε
    rw [last_val, k] at this
    simp only [Fn.meaning, Dsa.preparePk, verifies_eq]
    rw [ite_eq_left e.1]
    exact this.imp_right fun x => ⟨x.1, fun n => x.2 (fullA_ok h (k ▸ n))⟩
  case signPrepared =>
    simp only [Fn.meaning, Dsa.signPrepared, Spec.Dsa.sign, signInternal, tr, signs_eq] at pre ⊢
    refine each pre.1 fun key pk => ?_
    have l := lt (j := signerCount P + 4) (k := 32) (by simp [Fn.sized])
    obtain ⟨ρ, h, n, kb⟩ := ready key pk
    refine passes_ok v e h n fun c s o ε h _ e => ?_
    have kb := later (ε := ε) kb
    rw [List.append_assoc] at h kb ⊢
    exact finSign_ok v h (sh.length ▸ kb) (b' (signerCount P + 4) 32 (by simp [Fn.sized]) _) (by omega) e
  case signPreparedMu =>
    simp only [Fn.meaning, Dsa.signPreparedMu, signs_eq] at pre ⊢
    refine each pre fun key pk => ?_
    have l := lt (j := signerCount P) (k := 64) (by simp [Fn.sized])
    obtain ⟨ρ, h, n, kb⟩ := ready key pk
    exact passes_ok v e h n fun c s o ε h _ e =>
      finSignMu_ok v h (sh.length ▸ later kb) (b (signerCount P) 64 (by simp [Fn.sized]) _ _) (b (signerCount P + 1) 32 (by simp [Fn.sized]) _ _) e
  case verifyPrepared =>
    simp only [Fn.meaning, Dsa.verifyPrepared, verifies_eq] at pre ⊢
    refine (each (b := fun _ => False) pre.1 fun key pk => ?_).mono fun c o y => never pre.1 y
    have l := lt (j := verifierCount P + 3 + 1) (k := 8) (by simp [Fn.sized, Fn.free])
    obtain ⟨ρ, h, n, kb⟩ := ready key pk
    refine passes_ok v e h n fun c s o ε h g e => ?_
    have kb := later (ε := ε) kb
    rw [List.append_assoc] at h g kb ⊢
    have := finVerify_ok v h (sh.length ▸ kb) (b' (verifierCount P) (sigBytes P) (by simp [Fn.sized]) _) (by omega) (below_at g 0) e
    rw [ite_eq_left this.1]; exact this.2
  case verifyPreparedMu =>
    simp only [Fn.meaning, Dsa.verifyPreparedMu, verifies_eq] at pre ⊢
    refine (each (b := fun _ => False) pre fun key pk => ?_).mono fun c o y => never pre y
    have l := lt (j := verifierCount P) (k := sigBytes P) (by simp [Fn.sized])
    obtain ⟨ρ, h, n, kb⟩ := ready key pk
    refine passes_ok v e h n fun c s o ε h _ e => ?_
    have := finVerifyMu_ok v h (sh.length ▸ later kb) (b (verifierCount P) (sigBytes P) (by simp [Fn.sized]) _ _) (b (verifierCount P + 1) 64 (by simp [Fn.sized]) _ _) e
    rw [ite_eq_left this.1]; exact this.2

end PQ.Dsa
