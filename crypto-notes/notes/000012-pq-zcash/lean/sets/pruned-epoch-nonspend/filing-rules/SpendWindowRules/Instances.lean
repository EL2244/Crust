import SpendWindowRules.TurboShake
import SpendWindowRules.LookupLowerBounds
/-! Instances at E = 4,096 and L = 512, and broken rules, evaluated by the kernel. -/
namespace SpendWindowRules

/-- The record of n words equals the one that the page's code computes (files/record_vectors.out). -/
def sample (n : Nat) : List Word := (List.range n).map fun i => .ofNat 256 ((i+1) * 0x9E3779B97F4A7C15^4)
theorem record_vectors : [0, 5, 12, 13].map (fun n => treeHash 7 (.record 99 (top (treeHash 7) (sample n)) 7 6)) =
    [0xf4aa8c33d33104fa233e587ecc5f76746998aed2bb2e78d15bd9f42993389468, 0x2ddeea2997700576c6b0b7cb377da17be3be87dbc8b66e2e3d20e6a734c527ea,
     0xa50b24d9d78f25e2d0f58ec2f4cead0af93815e74d6f277a5c543880d0723dd9, 0x5c1a0fd87f0e1a78388b701c7e1a802f4b1b165952d65273fb2d0d908ec7529d] := by
  rw [treeHash_fast]; decide +kernel

def wait {W : Type} (n : Nat) : List (Op W) := .replicate n .tick

section
variable {W Rec : Type} [DecidableEq W] (S : Rule) (mk : Nat → List W → Rec)
theorem run_wait : ∀ n (s : St W Rec), ∃ s', run S mk s (wait n) = some s' ∧ s'.ht = s.ht + n ∧ s'.store = s.store
  | 0, s => ⟨s, rfl, rfl, rfl⟩
  | n+1, s => by
    obtain ⟨s', a, b, c⟩ := run_wait n ⟨s.ht + 1, s.store,
      if s.ht = S.cl s.recs.length then s.recs ++ [mk s.recs.length (file S s.store s.recs.length)] else s.recs⟩
    exact ⟨s', a, by simp only at b; omega, c⟩
theorem run_quiet : ∀ n (s : St W Rec), ¬ (s.ht ≤ S.cl s.recs.length ∧ S.cl s.recs.length < s.ht + n) →
    run S mk s (wait n) = some { s with ht := s.ht + n }
  | 0, _, _ => rfl
  | n+1, s, h => by
    have := run_quiet n { s with ht := s.ht + 1 } (by simp only; omega)
    simp only [wait, List.replicate_succ, run, step, Option.bind_some, if_neg (show ¬ s.ht = S.cl s.recs.length by omega)] at this ⊢
    rw [this, Nat.add_assoc, Nat.add_comm 1]
/-- Empty blocks, evaluated from one closing to the next. This only speeds up the proofs below. -/
def jump : Nat → Nat → St W Rec → Option (St W Rec)
  | 0, n, s => run S mk s (wait n)
  | k+1, n, s => let c := S.cl s.recs.length
    if s.ht ≤ c ∧ c < s.ht + n then jump k (s.ht + n - c - 1) ⟨c + 1, s.store, s.recs ++ [mk s.recs.length (file S s.store s.recs.length)]⟩
    else some { s with ht := s.ht + n }
theorem run_jump : ∀ k n (s : St W Rec), run S mk s (wait n) = jump S mk k n s
  | 0, _, _ => rfl
  | k+1, n, s => by
    simp only [jump]; split
    · next c =>
      have e : wait n = wait (S.cl s.recs.length - s.ht) ++ (Op.tick (W := W) :: wait (s.ht + n - S.cl s.recs.length - 1)) := by
        simp only [wait, ← List.replicate_succ, List.replicate_append_replicate]; congr 1; omega
      rw [e, run_append, run_quiet S mk _ s (by omega), ← run_jump k]
      simp only [Option.bind_some, run, step, Nat.add_sub_cancel' c.1, ite_true]
    · next c => exact run_quiet S mk n s c
end

theorem oneWord_reads {h S s nf b} : ∀ n, (runOf h oneSpine S s nf b n).length = n - b
  | 0 => by simp [runOf]
  | k+1 => by
    rw [runOf]; split
    · simp only [List.length_nil]; omega
    · have := oneWord_reads (h := h) (S := S) (s := s) (nf := nf) (b := b) k
      simp only [List.length_cons, oneSpine, id] at *; omega

/-- The hypotheses of first_spend hold at any age: after n < 2^24 empty epochs, the honest run of a note of epoch 0 has n reads and passes. -/
theorem old_note (P : Word) (nf : Nat → Word) (mid : ∀ f, nf f ≠ 0 ∧ nf f ≠ .allOnes 256) (n : Nat) (l : n < 2^24) :
    let S := oneWord 4096 512; let H := treeHash P
    ∃ s, run S (tops H) init (wait (n * 4096 + 513)) = some s ∧ let rs := runOf H oneSpine S s nf 0 n
      rs.length = n ∧ passes H nf 0 (chain H oneSpine s.recs n) n rs = true ∧
      (step S (tops H) s (.act ⟨n * 4096 + 512, nf n, nf (n+1)⟩)).isSome = true := by
  intro S H
  obtain ⟨s, r, t, e⟩ := run_wait S (tops H) (n * 4096 + 513) init
  have ok : S.OK := oneWord_ok (by omega) (by omega)
  have I := inv_run ok r
  have x : S.idx (n * 4096 + 512) = n := by simp only [S, oneWord, oneWordOn, uniClock]; omega
  have t : s.ht = n * 4096 + 513 := by simpa [init] using t
  have small : s.recs.length ≤ 2^24 := Nat.le_of_not_lt fun c => by
    have := (I.len _).1 c; simp only [S, oneWord, oneWordOn, uniClock] at this; omega
  have := first_spend (b := 0) ok (oneSpine_ok (uniClock_ok (by omega) (by omega))) I small (a := n * 4096 + 512) (by omega)
    (by rw [x]; simp only [S, oneWord, oneWordOn, uniClock]; omega) (by rw [e]; nofun) mid
  rw [x] at this
  exact ⟨s, r, oneWord_reads n, this⟩

/-- Stand-ins for the nullifiers of the note with key k -/
def nfOf (k f : Nat) : Word := turbo (k + 256 * f) 8 1
theorem nfOf_fast : nfOf = fun k f => Fast.turbo (k + 256 * f) 8 1 := turbo_eq_fast ▸ rfl
/-- The note with key k is spent at anchor a. -/
def spend (S : Rule) (k a : Nat) : Op Word := .act ⟨a, nfOf k (S.idx a), nfOf k (S.idx a + 1)⟩
/-- After the chain c, does the honest run of note k (born in epoch 0) pass at anchor a, and does the window accept? -/
def verdict (S : Rule) (Z : Spine) (c : List (Op Word)) (k a : Nat) : Option (Bool × Bool) :=
  (run S (tops (treeHash 7)) init c).map fun s => let n := Z.start (S.idx a)
    (passes (treeHash 7) (nfOf k) 0 (chain (treeHash 7) Z s.recs n) n (runOf (treeHash 7) Z S s (nfOf k) 0 n),
      (step S (tops (treeHash 7)) s (spend S k a)).isSome)
/-- Notes 1 to 4 are spent at height 4,700, and the chain goes on for n blocks. -/
def sampleChain (S : Rule) (n : Nat) : List (Op Word) := wait 4700 ++ [1, 2, 3, 4].map (spend S · 4650) ++ wait n
/-- An unspent note passes. A spent one is refused by the window, and later has no read. -/
theorem oneWord_sample : let S := oneWord 4096 512
    [verdict S oneSpine (sampleChain S 8200) 5 12850, verdict S oneSpine (sampleChain S 10) 1 4700, verdict S oneSpine (sampleChain S 8200) 1 12850] =
      [some (true, true), some (true, false), some (false, true)] := by
  simp only [verdict, sampleChain, run_append, run_jump _ _ 3]; unfold spend; rw [treeHash_fast, nfOf_fast]; decide +kernel
theorem twoWord_sample : let S := twoWord 4096 512
    [verdict S twoSpine (sampleChain S 8200) 5 12850, verdict S twoSpine (sampleChain S 10) 1 4700, verdict S twoSpine (sampleChain S 8200) 1 12850] =
      [some (true, true), some (true, false), some (false, true)] := by
  simp only [verdict, sampleChain, run_append, run_jump _ _ 3]; unfold spend; rw [treeHash_fast, nfOf_fast]; decide +kernel

/-- On the sample chain, do the reads forge s pass for the spent note 1 under the hash h, and does the window accept? -/
def forged (h : Call → Word) (forge : St Word Quad → List Read) : Option (Bool × Bool) := let S := oneWord 4096 512
  (run S (tops h) init (sampleChain S 8200)).map fun s =>
    (passes h (nfOf 1) 0 (chain h oneSpine s.recs 3) 3 (forge s), (step S (tops h) s (spend S 1 12850)).isSome)
/-- A record must hash both of its numbers. If it leaves out f, the reads can all be of another epoch's nullifier.
If it leaves out lo, the run can stop at the first record. With the true hash both forgeries fail. -/
theorem record_mutants : let S := oneWord 4096 512; let H := treeHash 7
    let noF : Call → Word := fun | .record p t _ lo => H (.record p t 0 lo) | c => H c
    let noLo : Call → Word := fun | .record p t f _ => H (.record p t f 0) | c => H c
    let other := fun h s => (runOf h oneSpine S s (fun _ => nfOf 1 9) 0 3).map ({ · with f := 9 })
    let short := fun h s => ((runOf h oneSpine S s (nfOf 1) 0 3).take 1).map ({ · with lo := 0 })
    [forged noF (other noF), forged noLo (short noLo), forged H (other H), forged H (short H)] =
      [some (true, true), some (true, true), some (false, true), some (false, true)] := by
  simp only [forged, sampleChain, run_append, run_jump _ _ 3]; unfold spend; rw [treeHash_fast, nfOf_fast]; decide +kernel

/-- A note born in epoch b is spent at anchor a1 in block t1 and again at anchor a2 in block t2,
and its nullifier is absent from every set that the second spend owes. -/
def spentTwice (S : Rule) (b a1 t1 a2 t2 : Nat) : Bool :=
  match run S (fun _ _ => ()) init (wait t1 ++ [.act ⟨a1, S.idx a1, S.idx a1 + 1⟩] ++ wait (t2 - t1) ++ [.act ⟨a2, S.idx a2, S.idx a2 + 1⟩]) with
  | some s => (S.req (S.idx a2)).all fun f => f < b || !(file S s.store f).contains f
  | none => false
/-- Each part of the one-word rule is needed: a set consulted for one block less, versions that live one block longer,
one owed set fewer, or a birth epoch after the first anchor. -/
theorem oneWord_mutants : let S := oneWord 4096 512
    spentTwice { S with hold := fun x t b => S.hold x t b - 1 } 0 4650 4700 4700 12287 ∧
    spentTwice { S with exp := fun x => S.exp x + 1 } 0 4650 12288 4700 12288 ∧
    spentTwice { S with req := fun x => S.req (x - 1) } 0 4650 4700 8800 8900 ∧
    spentTwice S 2 4650 4700 8800 8900 ∧ !spentTwice S 1 4650 4700 8800 8900 := by
  simp only [spentTwice, run_append, run_jump _ _ 4]; decide +kernel
/-- The same for the two-word rule: odd sets are not read, or versions outlive the closing of their set. -/
theorem twoWord_mutants : let S := twoWord 4096 512
    spentTwice { S with req := fun x => [x - 2] } 0 100 200 16400 16500 ∧
    spentTwice { S with exp := fun x => S.exp x + 4096 + 512 + 2 } 0 12288 12289 4200 12290 ∧
    !spentTwice S 0 100 200 16400 16500 := by
  simp only [spentTwice, run_append, run_jump _ _ 4]; decide +kernel

/-- The one-word rule meets bound (2) of Theorem 2, and under either rule a year-old note needs 51 reads. -/
example (b : Nat) (l : 512 ≤ b) : 2 * ((4096 - 512) + 512) ≤ 2 * 4096 :=
  two_words (oneWord_look (E := 4096) (by omega) (by omega) b) (fun _ => Nat.le_refl 2)
    (fun _ u => (oneWord_life (by omega) (by omega)).1) fun a c u => oneWord_far (by omega) b a c (by omega)
example (b : Nat) (l : 512 ≤ b) : 51 ≤ (((oneWord 4096 512).look 4096 b).reads (b + 420480)).length :=
  reads_year (oneWord_look (by omega) (by omega) b) fun a c u => oneWord_far (by omega) b a c (by omega)
example (b : Nat) : 51 ≤ (((twoWord 4096 512).look 4096 b).reads (b + 420480)).length :=
  reads_year (twoWord_look (by omega) b) fun a c _ => twoWord_far (by omega) b a c

end SpendWindowRules
