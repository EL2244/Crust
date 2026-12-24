import Rime.Counted.Proof.Sums.IdTop
import Rime.Counted.Proof.Sums.Reveal
import Rime.Counted.Proof.Sums.Sign
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Share (Above Tok Entry Stem box fips reads U)
open Rime.Counted.Steering (hashAt len)
open Function (update)
variable {α β : Type} {E : Library} {δ : ℝ≥0∞} {v w a : Val} {c c' c'' d d' : Code} {b j j' k m m' m'' n s N : ℕ} {ρ : Row} {x : Caps} {θ : Ghost x} {φ : Fees}

def reqPrice (ρ : Row) : Price :=
  { a := 622221000 + picksSteps ρ.K 18 1 + ρ.K * (14271430 + 6983700 * (ρ.t - 1)), β := 22, ψ := 99 * (ρ.t - 1) * ρ.K, call := 18 * ρ.K, big := 2 * ρ.t + 1
    cell := 1, bit := 915 * ρ.t + 525 + 57658 * ρ.K, long := 1, op := 1, req := 1 }
theorem tries_ge : ∀ ρ ∈ Rime.rows, 5 ≤ ρ.K := by decide
theorem asked_made (x : Caps) : Made 98000 fun c => ∀ E φ [Lends E x φ] δ [Gauss E x δ φ] θ a j [Fact (j < 2 ^ 290)] (y : Stage x) z t,
    y.2.2.2.1.group = some y.1 → stage a j y t → (code z).size ≤ φ.β + 2 ^ 10 → Cost.Ex E δ (beneath θ φ) (pair t (code z)) (asked y z)
      (done (φ.β + 2 ^ 21) a j) c ((reqPrice x.ρ).at φ - 4 * φ.β - 20000) := by
  refine ⟨Cost.pick (.comp .fst .snd) [.comp (offer_made x).code .fst, .comp (commit_made x).code (.pair .fst (.comp .fst (.comp .snd .snd))),
    .comp (reveal_made x).code (.pair .fst (.comp .snd .snd)), .comp (signing_made x).code (.pair .fst (.comp .snd .snd))] 0,
    fun E φ L δ _ θ a j _ y z t e h l => ?_, Sized.out.trans (by decide +kernel)⟩
  have : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩
  have := L.long.1
  obtain ⟨K, eK⟩ := Nat.exists_eq_add_of_le (tries_ge _ L.row)
  obtain ⟨u, eu⟩ := Nat.exists_eq_add_of_le (row_facts _ L.row).2.1
  have e1 : x.ρ.t - 1 = u + 1 := by omega
  have s3 : Nat.size 3 = 2 := by decide
  cases z with
  | offer =>
    rw [asked_offer]
    refine (Ex.pick (k := 0) (m := 3) (by rfl) (by rfl) (((offer_made x).spec E δ θ φ a j y t h).after (k := 1) (by rfl))).mono
      (done_le (by omega)) ?_
    simp only [reqPrice, Price.at, picksSteps, e1, sz]; rw [eK, eu]; ring_nf; omega
  | commit p q =>
    rw [asked_commit]
    refine (Ex.pick (k := 1) (m := 3) (by rfl) (by rfl) (((commit_made x).spec E φ δ θ a j y p t (code p) h ⟨rfl, Small.out p⟩).after (k := 7)
      (by rfl))).mono (done_le (by omega)) ?_
    simp only [reqPrice, Price.at, picksSteps, e1, sz]; rw [eK, eu]; ring_nf; omega
  | reveal p S cms q ctx M =>
    rw [asked_reveal]
    refine (Ex.pick (k := 2) (m := 3) (by rfl) (by rfl) (((reveal_made x).spec E φ δ θ (φ.β + 2 ^ 10) a j y (p, S, cms, q, ctx, M) t le_rfl e h
      (le_pair l).2).after (k := 5) (by rfl))).mono (done_le (by omega)) ?_
    simp only [reqPrice, Price.at, revealSteps, picksSteps, e1, sz]; rw [eK, eu]; ring_nf; omega
  | sign p q =>
    rw [asked_sign]
    refine (Ex.pick (k := 3) (m := 3) (by rfl) (by rfl) (((signing_made x).spec E φ δ θ a j y (p, q) t h).after (k := 5) (by rfl))).mono
      (done_le (by omega)) ?_
    simp only [reqPrice, Price.at, signSteps, sendSteps, shareSteps', picksSteps, e1, s3]; rw [eK, eu]; ring_nf; omega
def closed (s : Above x.ρ x.W) (i : Fin x.ρ.n) (l : ℕ × ℕ) (r : Done x α) : (Option α × List (Note x.G)) × Above x.ρ x.W :=
  ((r.1.1, r.1.2.2), ⟨r.2.rho, r.2.A, r.2.ks, r.2.img, r.2.keys, r.2.group, update s.links (i, l) r.1.2.1, r.1.2.2.map (i, ·) ++ s.log,
    r.2.cells, r.2.entries⟩)
def requested (s : Above x.ρ x.W) (i : Fin x.ρ.n) (l : ℕ × ℕ) (free : Bool) (z : Masked.Req x.ρ x.W) :
    U x.ρ x.W ((Option z.Rep × List (Note x.G)) × Above x.ρ x.W) :=
  s.group.elim (pure ((none, []), s)) fun g => (s.keys i).elim (pure ((none, []), s)) fun k => pure (Rime.room (G := x.G) (s.log.map (g.gid, ·)) g.gid) >>= fun r =>
    closed s i l <$> asked (g, i, k, s, ⟨free && r.offer, r.commit, r.bind⟩, s.links (i, l)) z
theorem host_request (s : Above x.ρ x.W) (i l free z) : Share.host (W := x.W) x.U (.request i l free z) s = requested s i l free z := by
  dsimp only [requested, Share.host]; cases s.group <;> cases s.keys i <;> rfl
theorem orGiven {Q : Type} {R : Q → Type} {J : Port Q R} {o : Option α} {p : Prog Q R β} {k : α → Prog Q R β} {r r' n' n''}
    (h : Ev E v o (maybe r) c n) (h' : Cost.Ex E δ J v p r' c' n') (h'' : ∀ z : Cost.Held r, o = some z.a → Cost.Ex E δ J (pair v z.w) (k z.a) r' c'' n'') :
    Cost.Ex E δ J v (o.elim p k) r' (orElse c c'' c') (n + max n' n'' + 11) :=
  orNone (r := fun a w => r a w ∧ o = some a) (h.as fun _ g => by cases o; exacts [g, ⟨g.1, g.2, rfl⟩]) h' fun z => h'' ⟨z.a, z.w, z.ok.1⟩ z.ok.2
def replied [Data α] (b : ℕ) : Cost.Rep (Option α × List (Note x.G)) := fun r w => w = code r ∧ (code r.2).size ≤ b ∧ r.2.length ≤ 2
theorem requested_made (x : Caps) : Made 101000 fun c => ∀ E φ [Lends E x φ] δ [Gauss E x δ φ] θ a j [Fact (j < 2 ^ 290)]
    (y : Fin x.ρ.n × (ℕ × ℕ) × Bool × Masked.Req x.ρ x.W) s t, above a j s t → (code y).size ≤ φ.β + 2 ^ 10 →
    Cost.Ex E δ (beneath θ φ) (pair (code y) t) (requested s y.1 y.2.1 y.2.2.1 y.2.2.2) (both (replied (φ.β + 2 ^ 21)) (above a (j + 1))) c
           ((reqPrice x.ρ).at φ - 200) := by
  apply Exists.intro; refine ⟨fun E φ L δ _ θ a j _ y s t h l => ?_, ?_⟩
  · have : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩
    have : Has _ _ t := ⟨h⟩
    have l1 : (code (y.1, y.2.1)).size ≤ φ.β + 2 ^ 10 ∧ (code y.2.2.2).size ≤ φ.β + 2 ^ 10 := by
      obtain ⟨_, _, _, _⟩ := y; simp only [Signing.size_two] at l ⊢; omega
    have : Has (both (sized 4) (both exact (both (sized 2) exact))) y (code y) := ⟨party_of y.1, rfl, ⟨rfl, Small.out y.2.2.1⟩, rfl⟩
    have key {v c c' m m'} (h : Ev E v y.1 (sized 4) c m) (h' : Ev E v y.2.1 exact c' m') : Ev E v (y.1, y.2.1) (sized (φ.β + 2 ^ 10)) _ _ :=
      (Ev.codes h h').as fun _ e => ⟨e, e ▸ l1.1⟩
    have no (v) : Ev E v ((none, []) : Option y.2.2.2.Rep × List (Note x.G)) (replied (φ.β + 2 ^ 21)) (.pair (.num 0) (.num 0)) 3 :=
      ⟨_, _, rfl, ⟨rfl, show 1 ≤ _ by omega, Nat.zero_le 2⟩, le_rfl⟩
    have low : 4 * φ.β + 212000000 ≤ (reqPrice x.ρ).at φ := by simp only [reqPrice, Price.at]; omega
    unfold requested
    apply within
    · apply orGiven inferInstance (ret (bothOf (no _) (Ev.into inferInstance))); intro g eg
      apply orNone inferInstance (ret (bothOf (no _) (Ev.into inferInstance))); intro k
      apply next (ret inferInstance); intro r
      apply next
      · have := key (v := pair (pair (pair (pair (code y) t) g.w) k.w) r.w) inferInstance inferInstance
        exact Ex.from ((inferInstance : Ev E _ (g.a, y.1, k.a, s, (⟨y.2.2.1 && r.a.offer, r.a.commit, r.a.bind⟩ : Room), s.links (y.1, y.2.1)) _ _ _).two
          (inferInstance : Ev E _ y.2.2.2 _ _ _)) fun _ ⟨u, _, e, p, q⟩ => e ▸ q ▸ (asked_made x).spec E φ δ θ a j _ _ u eg p l1.2
      · intro z
        have := key (v := pair (pair (pair (pair (pair (code y) t) g.w) k.w) r.w) z.w) inferInstance inferInstance
        unfold closed
        exact ret (bothOf (((inferInstance : Ev E _ z.a.1.1 _ _ _).two (inferInstance : Ev E _ z.a.1.2.2 _ _ _)).as fun _ ⟨_, _, e, p, q⟩ =>
          ⟨by rw [e, p, q.1.1]; rfl, q.1.1 ▸ q.1.2, q.2.1⟩) (Ev.into inferInstance))
    · omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Sums
