import SpendWindowRules.Instances
import SpendWindowRules.LagChange
/-! The hypotheses of the theorems on rules, clocks, record chains and lookups hold together at E = 4,096 and L = 512. -/
namespace SpendWindowRules

/-- The fixed lag 512, and a change from 512 to 1,024 at height 8,192. -/
theorem page_clocks : (uniClock 4096 512).OK ∧ (lagChange 4096 512 1024 8192).OK :=
  ⟨uniClock_ok (by omega) (by omega), lagChange_ok (by omega) (by omega) (by omega) _⟩
theorem page_rules : (oneWord 4096 512).OK ∧ (twoWord 4096 512).OK := ⟨oneWordOn_ok page_clocks.1, twoWord_ok (by omega)⟩
theorem page_spines : oneSpine.OK (oneWord 4096 512) ∧ twoSpine.OK (twoWord 4096 512) :=
  ⟨oneSpine_ok page_clocks.1, twoSpine_ok (by omega)⟩

/-- Small stand-ins for the nullifiers of note k -/
def tag (k f : Nat) : Word := .ofNat 256 (k + 256 * (f % 2^24))
def act (S : Rule) (k a : Nat) : Op Word := .act ⟨a, tag k (S.idx a), tag k (S.idx a + 1)⟩
/-- Notes 1 to 4 are spent at height 4,700, and the chain goes on to height 12,900. -/
def fourSpends (S : Rule) : List (Op Word) := wait 4700 ++ [1, 2, 3, 4].map (act S · 4650) ++ wait 8200

theorem tag_mid (f : Nat) : tag 5 f ≠ 0 ∧ tag 5 f ≠ .allOnes 256 := by
  constructor <;> intro h <;> have := congrArg BitVec.toNat h <;>
    simp only [tag, BitVec.toNat_ofNat, BitVec.toNat_allOnes, BitVec.ofNat_eq_ofNat] at this <;> omega

/-- The hypotheses of `first_spend` for note 5 at anchor 12,850, on a chain with eight filed words and a closed set that is not empty. -/
def FirstSpend (S : Rule) (Z : Spine) (P : Word) : Prop := ∃ s, run S (tops (treeHash P)) init (fourSpends S) = some s ∧
  S.OK ∧ Z.OK S ∧ Inv S (tops (treeHash P)) s ∧ s.recs.length ≤ 2^24 ∧ 12850 < s.ht ∧ s.ht ≤ S.exp (S.idx 12850) ∧
  (∀ e ∈ s.store, e.v ≠ tag 5 e.w) ∧ (∀ f, tag 5 f ≠ 0 ∧ tag 5 f ≠ .allOnes 256) ∧
  s.store.length = 8 ∧ 1 < Z.start (S.idx 12850) ∧ (file S s.store 1).length = 4
theorem firstSpend_of {S Z P} (ok : S.OK) (zk : Z.OK S)
    (c : (run S (tops (treeHash P)) init (fourSpends S)).any fun s => s.recs.length ≤ 2^24 ∧ 12850 < s.ht ∧ s.ht ≤ S.exp (S.idx 12850) ∧
      (∀ e ∈ s.store, e.v ≠ tag 5 e.w) ∧ s.store.length = 8 ∧ 1 < Z.start (S.idx 12850) ∧ (file S s.store 1).length = 4) :
    FirstSpend S Z P := by
  obtain ⟨s, r, c⟩ := (Option.any_eq_true _ _).1 c
  obtain ⟨a, b, c, d, e⟩ := of_decide_eq_true c
  exact ⟨s, r, ok, zk, inv_run ok r, a, b, c, d, tag_mid, e⟩
theorem page_first_spend : FirstSpend (oneWord 4096 512) oneSpine 7 ∧ FirstSpend (twoWord 4096 512) twoSpine 7 :=
  ⟨firstSpend_of page_rules.1 page_spines.1 (by simp only [fourSpends, run_append, run_jump _ _ 3]; decide +kernel),
   firstSpend_of page_rules.2 page_spines.2 (by simp only [fourSpends, run_append, run_jump _ _ 3]; decide +kernel)⟩

/-- A node can follow any run. -/
theorem tracks_run {W Rec : Type} [DecidableEq W] {S : Rule} {mk : Nat → List W → Rec} :
    ∀ (q p : List (Op W)) (n s : St W Rec), Tracks S mk p 0 n → run S mk n q = some s → Tracks S mk (p ++ q) 0 s
  | [], p, n, s, t, r => by cases r; rwa [List.append_nil]
  | o :: q, p, n, s, t, r => by
    obtain ⟨u, e, r⟩ := Option.bind_eq_some_iff.1 r
    have z : prune S 0 u = u := by simp [prune, List.filter_eq_self.2]
    have := tracks_run q _ u s (z ▸ t.ext e) r
    rwa [List.append_assoc] at this
/-- A node follows the four spends, makes height 8,192 final and so erases four of the eight words, and goes back from height 12,900 to 9,001. -/
theorem page_tracks : let S := oneWord 4096 512; let p := wait 4700 ++ [1, 2, 3, 4].map (act S · 4650) ++ wait 4300
    S.OK ∧ ∃ n, Tracks S (fun _ F => F) (p ++ [.tick]) 8192 n ∧ n.ht = 9001 ∧ n.store.length = 4 ∧ n.recs.length = 2 := by
  intro S p
  have c : (run S (fun _ F => F) init ((p ++ [.tick]) ++ wait 3899)).any fun s => s.ht = 12900 ∧
      (rewind S 9001 (prune S 8192 s)).store.length = 4 ∧ (rewind S 9001 (prune S 8192 s)).recs.length = 2 := by
    simp only [p, run_append, run_jump _ _ 3]; decide +kernel
  obtain ⟨s, r, c⟩ := (Option.any_eq_true _ _).1 c
  obtain ⟨a, c⟩ := of_decide_eq_true c
  have k : ticks p + 1 = 9001 := by decide +kernel
  have t := ((tracks_run _ [] _ _ .init r).fin (fl' := 8192) (by omega) (by omega)).back (by omega)
  rw [k] at t
  exact ⟨page_rules.1, _, t, rfl, c⟩

/-- The hypotheses of `upgrade` for the change of lag. The chain has a spend under each lag, and the second one is dated
differently by the two rules. -/
theorem page_upgrade : let S := oneWord 4096 512; let S' := oneWordOn (lagChange 4096 512 1024 8192)
    let mk := tops (treeHash 7); let p := wait 4700 ++ [act S 1 4650] ++ wait 3491
    S'.OK ∧ Agree 8192 S S' mk mk ∧ ticks p < 8192 ∧ S.idx 8800 ≠ S'.idx 8800 ∧
      ((run S mk init (p ++ [.tick])).bind fun s => run S' mk s (wait 700 ++ [act S' 2 8800])).any fun s => s.store.length = 4 :=
  ⟨oneWordOn_ok page_clocks.2, lagChange_agree _ _ _ _ _, by decide +kernel, by decide,
    by simp only [run_append, run_jump _ _ 3]; decide +kernel⟩

/-- The hypotheses of `heal_ge`, `two_words`, `reads_ge` and `reads_year` for a note born at height 4,096 + b, under both rules:
τ = E - L and D = 2E. -/
theorem page_looks (b : Nat) : ∀ S ∈ [oneWord 4096 512, twoWord 4096 512], let M := S.look 4096 (4096 + b)
    M.Sound 512 (4096 + b) ∧ (∀ h, (M.sh h).length ≤ 2) ∧ (∀ h, 4096 + b ≤ h → h + (4096 - 512) ≤ M.exp h) ∧
      ∀ a c, 4096 + b ≤ a → a + 2 * 4096 ≤ c → ¬ M.Meet a c :=
  List.forall_mem_cons.2 ⟨⟨oneWord_look (by omega) (by omega) _, fun _ => Nat.le_refl 2, fun _ _ => (oneWord_life (by omega) (by omega)).1,
      fun a c _ => oneWord_far (by omega) _ a c (by omega)⟩,
    List.forall_mem_singleton.2 ⟨twoWord_look (by omega) _, fun _ => Nat.le_refl 2, fun h _ => (twoWord_life (by omega) h).1,
      fun a c _ => twoWord_far (by omega) _ a c⟩⟩
/-- The hypotheses of `long_life_lag_zero`: at lag 0, a version anchored at the start of an epoch lives 2E - 1 blocks. -/
theorem page_lag_zero : let M := (oneWord 4096 0).look 4096 4096
    M.Sound 0 4096 ∧ 8192 + (2 * 4096 - 1) ≤ M.exp 8192 ∧ ¬ M.Meet 8192 (8192 + 2 * 4096) :=
  ⟨oneWord_look (by omega) (by omega) _, by decide, oneWord_far (by omega) _ _ _ (by omega) (by omega)⟩

end SpendWindowRules
