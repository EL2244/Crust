import Cost.Proof.StepPick
import Rime.Counted.Proof.Signing.Pt
open Cost Rime.Counted.Signing Rime.Counted.Steering
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog PK call sample unif each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Steering (len hashAt)
open Rime.Counted.Signing
variable {x : Caps}

def answering : Rates :=
  { op := { a := blockSteps, ψ := 1 }, req := { a := 400 }, call := { a := 40, call := 1 }, big := { a := 40, big := 1 }, bit₀ := 1, bit₁ := 1 }
theorem ex_ora {E δ φ k t} {θ : Ghost x} {z : Ora x.T} {u : Val} (j : ℕ) (hj : j < 4) (e : code z = pair (num j) u.snd) (b : back θ z = z)
    (s : (code z).size ≤ φ.β + 2 ^ 23) (f : Few 10 z) (r : Routed z = false) (p : ∀ y, z ≠ .h (.description y)) :
    _root_.Cost.Ex E δ (textPort θ { φ with op := k }) (pair t u) (call z) exact (.comp .ask (.pair (.num j) (.comp .snd .snd)))
                  (8 + (code z).size + oraFee θ φ z) := by
  have : j.size ≤ 2 := Nat.size_le.2 hj
  exact (Ex.call (r := exact) (n := 7) (h := ⟨_, _, rfl, e.symm, by omega⟩) (s := (code z).size) (f := oraFee θ φ z)
    (a := ⟨by
      rintro _ rfl
      exact ⟨⟨⟨code z, rfl, by rw [b]; exact ⟨rfl, s⟩, fun y g => absurd g (p y), f⟩, by simp [r]⟩, le_rfl, by
        simp only [textPort, r]; exact le_rfl⟩⟩)).mono (fun _ _ => id) (by omega)
theorem key_made : Made 60 fun c => ∀ (x : Caps), x.ρ ∈ Rime.rows → ∀ E (f : Fin x.ρ.n → Key) (j : Fin x.ρ.n),
    Ev E (pair (code f) (code j)) (f j) (sized 258) c 100 :=
  ⟨_, fun x row E f j => by
    have : Fact (x.ρ ∈ Rime.rows) := ⟨row⟩
    have h1 : Ev E (pair (code f) (code j)) (List.ofFn f) (many (sized 258) 5) .fst 1 := ⟨_, _, rfl,
      (many_code fun y _ => ⟨rfl, b_size y⟩).le (by simpa using (row_facts _ row).1), le_rfl⟩
    have h2 : Ev E (pair (code f) (code j)) j.val (sized 4) .snd 1 := ev_snd ⟨rfl, party_size j⟩
    have h3 : Ev E (pair (code f) (code j)) ((List.ofFn f).drop j.val) (many (sized 258) 5) _ _ := Ev.want
    exact (h3.comp (c' := .fst) (m' := 1) fun u g => by
      rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn] at g
      obtain ⟨_, _, rfl, g, -⟩ := g.split; exact ⟨_, _, rfl, g, le_rfl⟩).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem answer_made (x : Caps) : Made 7000 fun c => ∀ E φ [Lends E x φ], ∀ δ (θ : Ghost x) k (s : Rime.Held x.G) t, holder s t →
    Vias E δ (askPort θ (answering.at φ)) (textPort θ { φ with op := k }) t (s.answer (T := x.T)) c :=
  ⟨pick (.comp .fst .snd) [.comp .ask (.pair (.num 2) (.comp .snd .snd)), .comp .ask (.pair (.num 3) (.comp .snd .snd)),
    .comp use_made.code (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd)), .comp use_made.code (.pair (.comp key_made.code
      (.pair (.comp .snd (.comp .snd .fst)) (.comp .fst (.comp .snd .snd)))) (.comp .snd (.comp .snd .snd)))] 0,
    fun E φ L δ θ k s t p => Vias.of (fun _ _ e => nomatch e.1) fun z u ⟨e, g, g'⟩ => by
    obtain rfl := Sum.inl.inj e
    obtain ⟨rfl, -⟩ := p
    have two : Nat.size 2 = 2 ∧ Nat.size 3 = 2 := by decide
    cases z with
    | h y =>
      have a : (code (Ora.s y : Ora x.T)).size = (code (Ask.h y : Ask x.G (Signing.Point x))).size + 2 := by
        change Nat.size 2 + 1 + (code y).size + 1 = Nat.size 0 + 1 + (code y).size + 1 + 2; rw [two.1, Nat.size_zero]; omega
      refine ⟨_, Ex.pick (k := 0) (m := 3) rfl rfl (ex_ora (z := .s y) 2 (by omega) rfl rfl (a ▸ le_trans (by omega) g) g' rfl nofun), ?_⟩
      simp only [askPort, oraFee, answering, Rates.at, Price.at, back]; split_ifs <;> ring_nf <;> simp only [Nat.size_zero] <;> omega
    | f y =>
      have a : (code (Ora.f y : Ora x.T)).size = (code (Ask.f y : Ask x.G (Signing.Point x))).size + 1 := by
        change Nat.size 3 + 1 + (code y).size + 1 = Nat.size 1 + 1 + (code y).size + 1 + 1; rw [two.2, Nat.size_one]; omega
      refine ⟨_, Ex.pick (k := 1) (m := 3) rfl rfl (ex_ora (z := .f y) 3 (by omega) rfl rfl (a ▸ le_trans (by omega) g) trivial rfl nofun), ?_⟩
      simp only [askPort, oraFee, answering, Rates.at, Price.at, back, Heavy]; ring_nf; simp only [Nat.size_one, Bool.false_eq_true, if_false]; omega
    | own y =>
      refine ⟨_, Ex.pick (k := 2) (m := 3) rfl rfl (Ex.pure (h := evAfter (k := 9) (use_made.spec x E φ s.rootKey y g') rfl)), ?_⟩
      simp only [askPort, answering, Rates.at, Price.at, two]; ring_nf; omega
    | pair j y =>
      have a := evAfter (v := pair (code s) (code (Ask.pair j y : Ask x.G (Signing.Point x)))) (c' := .pair (.comp .snd (.comp .snd .fst))
        (.comp .fst (.comp .snd .snd))) (k := 11) (key_made.spec x L.row E s.pairKeys j) rfl
      have a' : Ev E (pair (code s) (code (Ask.pair j y : Ask x.G (Signing.Point x)))) y exact (.comp .snd (.comp .snd .snd)) 5 :=
        ⟨_, _, rfl, rfl, le_rfl⟩
      refine ⟨_, Ex.pick (k := 3) (m := 3) rfl rfl (Ex.pure (h := Ev.on (Ev.codes a a') (use_made.spec x E φ (s.pairKeys j) y g'))), ?_⟩
      simp only [askPort, answering, Rates.at, Price.at, two]; ring_nf; omega,
    Sized.out.trans (by decide +kernel)⟩

abbrev picksSteps (K f g : ℕ) : ℕ := 4400000 + K * (steerSteps + 1600000 + 16 * f + 56352 * g)
theorem wrapsIn_made (x : Caps) : Made 100 fun c => x.ρ ∈ Rime.rows → ∀ E (y : Masked.Wraps x.ρ),
    Ev E (code y) y (table wrapped) c 18000 :=
  ⟨_, fun row E y => have : Fact (x.ρ ∈ Rime.rows) := ⟨row⟩
    ((ev_id (r := listed wrapped) ⟨_, code_listed y, fun i => ⟨rfl, size_wrap row (y i)⟩⟩).load fun z => ev_id z.ok).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem picks_made (x : Caps) : Made 12000 fun c => ∀ E φ [Lends E x φ], ∀ δ B f g
    (z : Group x.G × Masked.Session x.ρ x.W × Masked.Wraps x.ρ) w, 6658 ≤ B → both group (both content exact) z w →
    _root_.Cost.Ex E δ (hashAt B f g) w (Masked.picks z.1 call z.2.1 z.2.2) (table (maybe (coded Fine))) c (picksSteps x.ρ.K f g) :=
  ⟨_, fun E φ L δ B f g z w e p => by
    have : Has _ z w := ⟨p⟩
    have h1 : Ev E w z.2.1.sum (table wrapped) _ _ := Ev.on inferInstance ((wrapsIn_made x).spec L.row E _)
    have h2 : Ev E w z.2.2 (table wrapped) _ _ := Ev.on inferInstance ((wrapsIn_made x).spec L.row E _)
    have h3 : Ev E w (z.1.A, z.1.key, z.2.1.mu, z.2.1.sum, z.2.2)
      (both exact (both six (both (len 64) (both (table wrapped) (table wrapped))))) _ _ := Ev.want
    have h4 := Ex.from (δ := δ) (J := hashAt B f g) (p := Masked.picks z.1 call z.2.1 z.2.2) (r' := table (maybe (coded Fine))) h3
      fun u t => by
        unfold Masked.picks
        change _root_.Cost.Ex _ _ _ _ (each _ fun k => steer call (z.1.A, z.1.key, z.2.1.mu, z.2.1.sum, z.2.2).1
          (z.1.A, z.1.key, z.2.1.mu, z.2.1.sum, z.2.2).2.1 _ (z.1.A, z.1.key, z.2.1.mu, z.2.1.sum, z.2.2).2.2.1
          (openSum _ ((z.1.A, z.1.key, z.2.1.mu, z.2.1.sum, z.2.2).2.2.2.1 k - (z.1.A, z.1.key, z.2.1.mu, z.2.1.sum, z.2.2).2.2.2.2 k))) _ _ _
        generalize (z.1.A, z.1.key, z.2.1.mu, z.2.1.sum, z.2.2) = y at t
        have : Has _ y u := ⟨t⟩; have : Le 6658 B := ⟨e⟩; have := hidden_lt L
        have (i : _root_.Cost.Held (sized 9 : _root_.Cost.Rep (Fin x.ρ.K))) : Ev E (pair u i.w) (openSum x.ρ.t (y.2.2.2.1 i.a - y.2.2.2.2 i.a)) six _ _ := Ev.want
        infer_instance
    refine h4.mono (fun _ _ => id) ?_
    simp only [picksSteps]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
variable {Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ℝ≥0∞} {φ : Fees} {v : Val} {c c' c'' ct ch : Code} {m m' m'' n B f g : ℕ}
theorem via_picks (hash : Bytes → Prog Q R Out) (G : Group x.G) (y p) : (Masked.picks G call y p).via hash = Masked.picks G hash y p := by
  simp only [Masked.picks, via_each, via_steer]
instance exPicks [Lends E x φ] {hash : Bytes → Prog Q R Out} [H : Via E δ J v hash (hashAt B f g) ct ch n] {G : Group x.G} {y p r r' r''}
    [h : Ev E v G r c m] [s : _root_.Cost.Sub r group] [h' : Ev E v y r' c' m'] [s' : _root_.Cost.Sub r' content] [h'' : Ev E v p r'' c'' m''] [s'' : _root_.Cost.Sub r'' exact]
    [e : Le 6658 B] : _root_.Cost.Ex E δ J v (Masked.picks G hash y p) (table (maybe (coded Fine)))
      (viaCode (.comp (picks_made x).code (.pair c (.pair c' c''))) ct ch) (m + (m' + m'' + 1) + 1 + picksSteps x.ρ.K f g + 1 + n + 6) :=
  via_picks hash G y p ▸ Ex.via (h := Ex.from (h.two (h'.two h'')) fun _ ⟨_, _, e₁, q, _, _, e₂, q', q''⟩ =>
    (picks_made x).spec E φ δ B f g (G, y, p) _ e.out (e₁ ▸ e₂ ▸ ⟨s.out _ _ q, s'.out _ _ q', s''.out _ _ q''⟩))
end Rime.Counted
