import Selection.Proof.Uniform.Defs
import Selection.Proof.Mqom.Log
import Selection.Proof.Ratio.Count
/-! The parts of the reductions to uniform instances, with the hash functions given. -/
namespace Selection.Mqom.Uniform
open Faest
open Faest.Prog hiding pure bind
variable {P : Params} {S S' : Sig} {α σ : Type}

def keyInput (seed : BitVec 256) (i : Nat) : Bits := toBits seed ++ toBits (BitVec.ofNat 16 i)

def key (H : Hashes P) (x : Bits) : BitVec 128 := H .xof0 x

def keys (H : Hashes P) (seed : BitVec 256) : Vector (BitVec 128) P.m := .ofFn fun i => key H (keyInput seed i)

theorem tabulate_pure {n : Nat} (f : Fin n → α) :
    tabulate (S := S) n (fun i => .pure (f i)) = .pure (Vector.ofFn f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tabulate, ih, bind_eq, pure_bind', pure_eq, Vector.ofFn_succ]; rfl

theorem simulate_tabulate {h : Handler S S' σ} {s : σ} {n : Nat} {g : Fin n → Prog S α} {f : Fin n → α}
    (hg : ∀ i, (g i).simulate h s = .pure (f i, s)) : (tabulate n g).simulate h s = .pure (Vector.ofFn f, s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tabulate, bind_eq, pure_eq, simulate_bind, ih fun i => hg i.castSucc, hg, pure_bind', simulate_pure,
      Vector.ofFn_succ]; rfl

theorem simulate_coinsOnly (h : Handler S Sig.empty σ) (p : Prog Sig.empty α) (s : σ) :
    (coinsOnly p).simulate h s = p.bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih => exact nomatch (q : Empty)

theorem coinsOnly_empty (p : Prog Sig.empty α) : coinsOnly p = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih => exact nomatch (q : Empty)

theorem atMost_coinsOnly (c : S.Q → Bool) (p : Prog Sig.empty α) : (coinsOnly p).AtMost c 0 :=
  atMost_lift_zero (fun q => nomatch (q : Empty)) p

theorem keysAgree_eq (H : Hashes P) : keysAgree H = avg fun seed => ind (¬(keys H seed).toList.Nodup) := by
  have this (seed) : equationKeys (S := Sig.empty) (fun t x => .pure (H t x)) seed = .pure (keys H seed) := tabulate_pure _
  simp only [keysAgree, prob_eq, bind_eq, expect_bind, expect_bits, pure_eq, this, expect_pure]
  exact avg_congr fun seed => ind_congr (by simp)

/-- The lazily sampled cipher and the given hash functions. -/
def lazyWith (H : Hashes P) : Handler (O P) Sig.empty Table := lazyFn fun t x => .pure (H t x)

theorem lazily_eq (H : Hashes P) (p : Prog (O P) α) (t : Table) :
    (cipherIn H).lazily p t = (p.simulate (lazyWith H) t).bind fun r => .pure r.1 := by
  unfold CipherIn.lazily
  simp only [bind_eq, pure_eq]
  congr 2; funext q t
  cases q <;> simp only [lazyWith, lazyFn, coinsOnly_empty] <;> rfl

theorem simulate_lazyFn (H : Hashes P) {hash : (t : Tag) → Bits → Prog S (BitVec (t.len P))}
    {h : Handler S Sig.empty σ} {s : σ} (hh : ∀ t x, (hash t x).simulate h s = .pure (H t x, s)) (q t) :
    (lazyFn hash q t).simulate h s = (lazyWith H q t).bind fun r => .pure (r, s) := by
  cases q <;> simp only [lazyWith, lazyFn, coinsOnly_empty, bind_eq, pure_eq, simulate_bind, simulate_coinsOnly, hh,
    bind_assoc', pure_bind', simulate_pure]

/-- What `setUp` returns for a seed. -/
def setUpAt (H : Hashes P) (s : System P) (y : Point P) (seed : BitVec 256) : Option (PK P × Table) :=
  let table := streamCalls (keys H seed) (s.streams P)
  if clashes table [] then none else some (⟨seed, packAll P y⟩, table)

theorem simulate_setUp (H : Hashes P) {hash : (t : Tag) → Bits → Prog S (BitVec (t.len P))}
    {h : Handler S Sig.empty σ} {u : σ} (hh : ∀ t x, (hash t x).simulate h u = .pure (H t x, u)) (s y) :
    (setUp hash s y).simulate h u = (bits 256).bind fun seed => .pure (setUpAt H s y seed, u) := by
  have this (seed) : (equationKeys hash seed).simulate h u = .pure (keys H seed, u) :=
    simulate_tabulate fun i => hh .xof0 _
  simp only [setUp, bind_eq, pure_eq, simulate_bind, simulate_bits, bind_assoc', pure_bind', simulate_pure, this]
  rfl

theorem getD_val {n : Nat} (f : Fin n → K) (t : Nat) :
    ((Vector.ofFn f).getD t 0).val = (Vector.ofFn fun i => (f i).val).getD t 0 := by
  by_cases ht : t < n <;> simp [Vector.getD, ht]

theorem ev_equations (H : Hashes P) (E : Cipher 128 128) (seed) :
    ev ((cipherIn H).fns E) (equations seed) = read P (E.streams (keys H seed) P.ne) := by
  simp only [equations, ev_tabulate, ev_bind, ev_pure, read, Cipher.streams, keys, Vector.map_ofFn, getD_val]
  rfl

theorem ev_publicKey (H : Hashes P) (E : Cipher 128 128) (w seed) :
    ev ((cipherIn H).fns E) (publicKey w seed) = ⟨seed, values (read P (E.streams (keys H seed) P.ne)) w⟩ := by
  simp only [publicKey, ev_bind, ev_pure, ev_equations]; rfl

end Selection.Mqom.Uniform
