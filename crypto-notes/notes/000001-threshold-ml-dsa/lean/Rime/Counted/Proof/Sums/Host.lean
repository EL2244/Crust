import Rime.Counted.Proof.Sums.Bind
import Rime.Counted.Proof.Sums.IdTop
open Cost Rime.Counted.Library.Programs Rime.Counted.Signing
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
variable {α β : Type} {E : Library} {δ : ℝ≥0∞} {v w a : Val} {c c' c'' d d' : Code} {b j j' k m m' m'' n s N : ℕ} {x : Caps} {θ : Ghost x} {φ : Fees}

abbrev later [Data α] (a : Val) (j : ℕ) : Cost.Rep (α × Above x.ρ x.W) := both exact (above a (j + 1))
theorem orKeep {o : Option α} {e : β} {f : α → β} {r r'} (h : Ev E v o (maybe r) c m) (h' : Ev E v e r' c' m')
    (h'' : ∀ z : Cost.Held r, Ev E (pair v z.w) (f z.a) r' c'' m'') : Ev E v (o.elim e f) r' (onSome c c' c'') (m + max m' m'' + 11) :=
  Ev.caseOption (·.elim e f) h h' h''
theorem sets_size [Fact (n ≤ 5)] [Data α] {f : Sets n k → α} (h : ∀ C, (code (f C)).size ≤ b) : (code f).size ≤ 10 * (b + 1) + 1 :=
  have g := bySets_of_code (r := sized b) fun C => ⟨rfl, h C⟩
  (code_of_many g).2.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ g.1))
theorem boxTries_made (x : Caps) : Made 20 fun c => ∀ E δ (θ : Ghost x) φ a j [Fact (j < 2 ^ 290)] (s : Above x.ρ x.W) p t, above a j s t →
    Cost.Ex E δ (beneath θ φ) (pair p t) ((fun r : Option (Fin 64) => (r, s)) <$> Rime.Share.box .tries) (later (α := Option (Fin 64)) a j) c (30 + φ.op) := by
  apply Exists.intro; refine ⟨fun E δ θ φ a j _ s p t h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩
    apply within
    · apply next (r := exact) (ask_box (c := .pair (.num 1) (.num 0)) (b := 4) (m := 4) ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
        (box_ok 0 rfl rfl (show 4 ≤ _ by omega) trivial)); intro r
      exact ret (Ev.into inferInstance)
    · simp only [sumsPort, port]; omega
  · exact Sized.out.trans (by decide +kernel)
def dealt (s : Above x.ρ x.W) (y : PieceSet x.G → Vec 6 Fq) (r : Option (Vec 6 Fq)) : Option (Vec 6 Fq) × Above x.ρ x.W :=
  (r, r.elim s fun t => { s with img := some (update y x.U t) })
theorem boxDeal_made (x : Caps) : Made 800 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E δ (θ : Ghost x) φ a j [Fact (j < 2 ^ 290)] (y : PieceSet x.G → Vec 6 Fq) s t,
    above a j s t → Cost.Ex E δ (beneath θ φ) (pair (code y) t) (dealt s y <$> Rime.Share.box (.deal y)) (later a j) c (386300 + φ.op) := by
  apply Exists.intro; refine ⟨fun E δ θ φ a j _ y s t h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩; have : Has exact y (code y) := ⟨rfl⟩
    have l : (code (Sums.Call.deal (W := x.W) y)).size ≤ 384025 := (size_on (y := y) 2 rfl).trans (by
      have := sets_size fun C => six_size (y C); omega)
    unfold dealt
    apply within
    · apply next (r := exact) (ask_box (b := 384025) ((ev_fst (v := pair (code y) t) (r := exact) rfl).tag 2 fun _ e => e ▸ ⟨rfl, l⟩)
        (box_ok 1 rfl rfl (by omega) trivial)); intro r
      apply ret; apply bothOf (ev_snd r.ok)
      apply orKeep ((ev_snd r.ok).as (asMaybeExact.out _)) (Ev.into inferInstance); intro z
      have := (Ev.onTwo (inferInstance : Ev E _ y _ _ _) (ev_snd (v := pair (pair (code y) t) r.w) z.ok) ((put_made x).spec E y z.a)).into (r' := exact)
      exact Ev.into inferInstance
    · simp only [sumsPort, port, sz]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem boxLoad_made (x : Caps) : Made 400 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E δ (θ : Ghost x) φ a j [Fact (j < 2 ^ 290)]
    (y : Fin x.ρ.n × (PieceSet x.G → Pair) × (Fin x.ρ.n → Key)) (s : Above x.ρ x.W) t, (∀ C, Slim 9 (y.2.1 C)) → above a j s t →
    Cost.Ex E δ (beneath θ φ) (pair (code y) t) ((fun r : Bool => (r, if r then { s with keys := update s.keys y.1 (some y.2.2) } else s)) <$>
           Rime.Share.box (.load y.1 y.2.1)) (later (α := Bool) a j) c (394800 + φ.op) := by
  apply Exists.intro; refine ⟨fun E δ θ φ a j _ y s t g h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩
    have : Has (both (sized 4) (both exact (listed (sized 258)))) y (code y) := ⟨party_of y.1, rfl, _, code_listed _, fun i => ⟨rfl, Small.out (y.2.2 i)⟩⟩
    have l : (code (Sums.Call.load (W := x.W) y.1 y.2.1)).size ≤ 394290 := (size_on (y := (y.1, y.2.1)) 3 rfl).trans (by
      have := sets_size fun C => (g C).size; have := party_size y.1; rw [size_two]; omega)
    apply within
    · apply next (r := sized 2) ((ask_box (z := .load y.1 y.2.1) (b := 394290) ((Ev.codes inferInstance inferInstance).tag 3 fun _ e => e ▸ ⟨rfl, l⟩)
        (box_ok 2 rfl rfl (by omega) g)).mono (fun r _ e => ⟨e, e ▸ Small.out (α := Bool) r⟩) le_rfl); intro r
      have : Ev E (pair (pair (code y) t) r.w) y.2.2 (table (sized 258)) _ _ := (Ev.want (r := listed (sized 258))).load fun z => ev_id z.ok
      exact ret (Ev.into inferInstance)
    · simp only [sumsPort, port, show Nat.size 3 = 2 by decide, show Nat.size 5 = 3 by decide]; omega
  · exact Sized.out.trans (by decide +kernel)
def named (s : Above x.ρ x.W) (g : Dig) (vs : Fin x.ρ.n → Option (B 2592)) : Above x.ρ x.W :=
  s.img.elim s fun y => if s.group = none ∧ ∀ i ∉ x.W.C, (s.keys i).isSome then { s with group := some ⟨g, s.rho, s.A, y, vs⟩ } else s
theorem group_size [H : Fact (x.ρ ∈ Rime.rows)] (g : Group x.G) : (code g).size ≤ 2 ^ 20 := by
  have := b_size g.gid; have := b_size g.rho; have := Cost.Met.mat_size g.A; have := sets_size fun C => six_size (g.img C)
  have := size_list (f := g.vs) fun i => Small.out (α := Option (B 2592)) (g.vs i); have : x.G.n ≤ 5 := (row_facts _ H.out).1
  change (code (g.gid, g.rho, g.A, g.img, g.vs)).size ≤ _
  simp only [size_two]; omega
theorem name_made (x : Caps) : Made 400 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E a j [Fact (j < 2 ^ 290)] (y : Dig × _) s t, above a j s t →
    Ev E (pair (code y) t) ((), named (x := x) s y.1 y.2) (later a j) c 900 := by
  apply Exists.intro; refine ⟨fun E a j _ y s t h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩; have : Has (both exact exact) y (code y) := ⟨rfl, rfl⟩
    unfold named
    apply Ev.le
    · apply bothOf (c := .num 0) (y := ()) (r := exact) ⟨_, 1, rfl, rfl, le_rfl⟩
      apply orKeep inferInstance (Ev.into inferInstance); intro z
      apply Ev.branch (inferInstance : Ev E _ (s.group = none ∧ ∀ i ∉ x.W.C, (s.keys i).isSome) _ _ _) fun _ => test_zero
      · intro e; rw [if_pos e]
        have h1 : Ev E (pair (pair (code y) t) z.w) (⟨y.1, s.rho, s.A, z.a, y.2⟩ : Group x.G) group _ _ :=
          (Ev.codes inferInstance (Ev.codes inferInstance (Ev.codes inferInstance (Ev.codes inferInstance inferInstance))) :
            Ev E _ (y.1, s.rho, s.A, z.a, y.2) _ _ _).as fun _ p => ⟨p, p ▸ group_size ⟨y.1, s.rho, s.A, z.a, y.2⟩⟩
        have h2 : Ev E (pair (pair (code y) t) z.w) (top (some (⟨y.1, s.rho, s.A, z.a, y.2⟩ : Group x.G)) s.cells) (front a j) _ _ :=
          Ev.via (g := .pair (.pair (.num 1) .fst) (.comp .snd .snd)) (k := 8) (inferInstance : Ev E _ y.1 exact _ _)
            (inferInstance : Ev E _ (top s.group s.cells) _ _ _) fun _ _ p q => ⟨_, _, rfl, p ▸ front_name _ (e.1 ▸ q), by norm_num⟩
        exact Ev.into inferInstance
      · intro e; rw [if_neg e]; exact Ev.into inferInstance
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Sums
