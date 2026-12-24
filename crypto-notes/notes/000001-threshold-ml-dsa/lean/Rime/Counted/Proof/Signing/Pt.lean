import Rime.Counted.Proof.Signing.Part
import Rime.Counted.Proof.Steering.StubHash
open Cost Rime.Counted.Steering Rime.Encoding
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.Signing
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog PK call sample unif each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Steering (len hashAt)
variable {α : Type} {δ : ℝ≥0∞} {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' s : ℕ}

abbrev Point (x : Caps) := Masked.Point x.ρ x.W
def spot (s : ℕ) : Cost.Rep (Point x) := fun z w => sized s z w ∧ Few (x := x) 10 (.s z)
instance : Cost.Sub (spot (x := x) s) exact := ⟨fun _ _ h => h.1.1⟩
theorem b_size {n : ℕ} (d : B n) : (code d).size ≤ 8 * n + 2 := Small.out d
theorem size_two {β : Type} [Data α] [Data β] (y : α) (z : β) : (code (y, z)).size = (code y).size + (code z).size + 1 := rfl
theorem size_on {β : Type} [Data α] [Data β] {y : α} {z : β} (t : ℕ) (e : code z = pair (num t) (code y)) (ht : t < 4 := by decide) :
    (code z).size ≤ (code y).size + 4 := by have : t.size ≤ 2 := Nat.size_le.2 ht; rw [e]; simp only [Val.size]; omega
theorem point [Data α] {y : α} {z : Point x} (t : ℕ) (h : Ev E v y (sized a) c m) (e : code z = pair (num t) (code y))
    (f : Few (x := x) 10 (.s z)) (g : (code y).size + 5 ≤ s) (ht : t < 8 := by decide) : Ev E v z (spot s) (.pair (.num t) c) (m + 5) :=
  have : t.size ≤ 3 := Nat.size_le.2 ht
  (h.tag t fun _ p => ⟨⟨by rw [p.1, e], by rw [p.1]; simp only [Val.size]; omega⟩, f⟩).le (by omega)
variable [H : Fact (x.ρ ∈ Rime.rows)]
theorem try_size (k : Fin x.ρ.K) : (code k).size ≤ 9 :=
  Nat.succ_le_succ (Nat.size_le.2 (by have := (row_facts _ H.out).2.2.2.1; omega))
instance handlePt {r : Seed} [h : WantCode E v r a c m] : Ev E v (.handle r : Point x) (spot 391) (.pair (.num 0) c) (m + 5) :=
  point 0 h.out rfl trivial (by have := b_size r; omega)
instance tauPt {g u : Dig} {i : Party x.G} {k : Key} [h : WantCode E v (g, i, u, k) a c m] : Ev E v (.token g i u k : Point x) (spot 1298) (.pair (.num 1) c) (m + 5) :=
  point 1 h.out rfl trivial (by have := b_size g; have := party_size (n := x.ρ.n) i; have := b_size u; have := b_size k; simp only [size_two]; omega)
instance noncePt {g : Dig} {k : Fin x.ρ.K} [h : WantCode E v (g, k) a c m] : Ev E v (.nonce g k : Point x) (spot 529) (.pair (.num 2) c) (m + 5) :=
  point 2 h.out rfl trivial (by have := b_size g; have := try_size k; simp only [size_two]; omega)
instance coinPt {g u : Dig} {k : Fin x.ρ.K} [h : WantCode E v (g, u, k) a c m] : Ev E v (.coin g u k : Point x) (spot 1044) (.pair (.num 3) c) (m + 5) :=
  point 3 h.out rfl trivial (by have := b_size g; have := b_size u; have := try_size k; simp only [size_two]; omega)
instance maskPt {g : Dig} {k : Fin x.ρ.K} [h : WantCode E v (g, k) a c m] : Ev E v (.mask g k : Point x) (spot 529) (.pair (.num 4) c) (m + 5) :=
  point 4 h.out rfl trivial (by have := b_size g; have := try_size k; simp only [size_two]; omega)
instance cmPt {g : Dig} {i : Party x.G} {k : Seed} [h : WantCode E v (g, i, k) a c m] : Ev E v (.commit g i k : Point x) (spot 911) (.pair (.num 5) c) (m + 5) :=
  point 5 h.out rfl trivial (by have := b_size g; have := party_size (n := x.ρ.n) i; have := b_size k; simp only [size_two]; omega)
theorem members_made (x : Caps) : Made 300 fun c => x.ρ ∈ Rime.rows → ∀ E (z : SignerSet x.G × (Fin x.ρ.n → Dig)) w, both exact exact z w →
    Ev E w (members z.1.1 fun j => z.2 j) (sized 2562) c 90000 :=
  ⟨_, fun row E z w p => by
    have : Fact (x.ρ ∈ Rime.rows) := ⟨row⟩
    have : Has (both (sized 6) (sized 2576)) z w := ⟨⟨p.1, p.1 ▸ Small.out (α := Sets _ _) z.1⟩, p.2, p.2 ▸ digs_size z.2⟩
    have h1 : Ev E w (List.finRange x.ρ.n) (many (sized (wd 5)) 5) _ _ := Ev.want
    let f (j : Fin x.ρ.n) : Bytes := if j ∈ z.1.1 then (z.2 j).bytes else []
    have e : (members z.1.1 fun j => z.2 j) = (List.finRange x.ρ.n).flatMap f := by simp only [members, f, dite_eq_ite]
    have l (j) : (f j).length ≤ 64 := by simp only [f]; split_ifs <;> simp [B.bytes]
    exact (h1.walk (m'' := 17800) (fun d s => sized 2562 (d.flatMap f) s ∧ (d.flatMap f).length ≤ 64 * d.length) (ev_num 1 2)
      (fun _ q => ⟨sized_pack.2 ⟨q.1, by simp⟩, by simp⟩) (fun d y t e u s g q => by
        have := done_lt e h1.long; have := l y
        have : Has _ y u := ⟨g⟩
        have h2 : Ev E (pair w u) (f y) (sized 514) _ _ := (Ev.wantCode (e := if y ∈ z.1.1 then (z.2 y).bytes else [])).into
        have h3 := h2.atCell (t := s); have h4 := Ev.soFar (E := E) (v := w) (u := u) q.1
        exact ((Ev.wantCode (e := d.flatMap f ++ f y)).as fun _ p => by
          rw [List.flatMap_append, List.flatMap_singleton]
          exact ⟨sized_pack.2 ⟨p.1, by have := q.2; simp only [List.length_append]; omega⟩, by
            have := q.2; simp only [List.length_append, List.length_singleton]; omega⟩).le
          (by decide +kernel)) fun _ q => e ▸ q.1).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance ctPt {g : Dig} {mu : Bytes} {S : SignerSet x.G} {d : Fin x.ρ.n → Dig} {y : Masked.Wraps x.ρ} {r}
    [h : Ev E v (g, mu, S, d, y) r c m] [t : Cost.Sub r (both exact (both (len 64) (both exact (both exact exact))))] :
    Ev E v (.session g mu S (fun j => d j) y : Point x) (spot (3606 + 23042 * x.ρ.K)) (.pair (.num 6) (.comp (.pair .fst (.pair (.comp .fst .snd)
      (.pair (.comp .fst (.comp .snd .snd)) (.pair (.comp (members_made x).code (.pair (.comp .fst (.comp .snd .snd))
        (.comp .fst (.comp .snd (.comp .snd .snd))))) (.comp .snd (.comp .snd (.comp .snd .snd))))))) c)) (m + 90040) := by
  have a := h.comp (e' := (g, mu, S, members S.1 (fun j => d j), y)) (r' := sized (3601 + 23042 * x.ρ.K)) fun u p => by
    obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := t.out _ _ p
    have q := evAfter (v := u) (c' := .pair (.comp .fst (.comp .snd .snd)) (.comp .fst (.comp .snd (.comp .snd .snd)))) (k := 13)
      ((members_made x).spec H.out E (S, d) (pair _ _) ⟨p₃, p₄⟩) rfl
    exact ((ev_fst p₁).two ((show Ev E u mu _ (.comp .fst .snd) 3 from ⟨_, _, rfl, p₂, le_rfl⟩).two
      ((show Ev E u S _ (.comp .fst (.comp .snd .snd)) 5 from ⟨_, _, rfl, p₃, le_rfl⟩).two
        (q.two (show Ev E u y _ (.comp .snd (.comp .snd (.comp .snd .snd))) 7 from ⟨_, _, rfl, p₅, le_rfl⟩))))).as
      fun _ ⟨_, _, e₁, q₁, _, _, e₂, q₂, _, _, e₃, q₃, _, _, e₄, q₄, q₅⟩ => by
        have := q₄.2; have := (len_sized q₂).2; have := b_size g; have := Small.out (α := Sets _ _) S
        have := size_list fun i => size_wrap H.out (y i)
        subst e₁ e₂ e₃ e₄ q₁ q₃ q₅
        exact ⟨by rw [q₂.1, q₄.1]; rfl, by simp only [Val.size]; omega⟩
  obtain ⟨_, _, -, q, -⟩ := a.out
  exact (point (z := .session g mu S (fun j => d j) y) 6 a rfl trivial (by have := q.2; rw [q.1] at this; omega)).le (by omega)
abbrev marks : Cost.Rep (Fin x.ρ.K → Bytes) := coded fun f => ∀ j, (f j).length = 48
theorem cts_made (x : Caps) : Made 700 fun c => x.ρ ∈ Rime.rows → ∀ E (p : Fin x.ρ.K → Option Pick) w, table (maybe (coded Fine)) p w →
    Ev E w (Share.cts p) marks c 150000 :=
  ⟨_, fun row E p w h => by
    have : Fact (x.ρ ∈ Rime.rows) := ⟨row⟩; have : Has _ p w := ⟨h⟩
    have K := (row_facts _ row).2.2.2.1
    have h1 := evTries (E := E) (v := w) (f := Share.cts p) (r := len 48) fun i =>
      Ev.caseOption (·.elim (List.replicate 48 0) (·.ctilde)) (r := coded Fine) Ev.want
        ((ev_word (k := 48) (List.replicate 48 0) (by simp)).as fun _ q => ⟨q.1, by simp⟩) fun y => (Ev.want : Ev E _ y.a.ctilde _ _ _)
    exact (h1.unload.as fun _ ⟨g, e, q⟩ => ⟨Cost.listed_sized (b := 386) ⟨g, e, fun i => len_sized (q i)⟩, fun i => (q i).2⟩).le
      (by norm_num [show Nat.size 244 = 8 by decide]; omega), Sized.out.trans (by decide +kernel)⟩
instance evCts {p : Fin x.ρ.K → Option Pick} [h : Ev E v p (table (maybe (coded Fine))) c m] :
    Ev E v (Share.cts p) marks (.comp (cts_made x).code c) (m + 150000 + 1) := h.comp ((cts_made x).spec H.out E p)
instance xPt {g : Dig} {f : Fin x.ρ.K → Bytes} [h : Ev E v g (sized a) c m] [h' : Ev E v f marks c' m'] :
    Ev E v (.challenges g f : Point x) (spot (521 + 387 * x.ρ.K)) (.pair (.num 7) (.pair c c')) (m + m' + 1 + 5) := by
  obtain ⟨_, _, -, q, -⟩ := h'.out
  have := size_list (b := 386) fun i => (len_sized (y := f i) ⟨rfl, q.2 i⟩).2; have := b_size g
  exact point 7 (a := 516 + 387 * x.ρ.K) ((h.two h').as fun _ ⟨_, _, e, p, p'⟩ => ⟨by rw [e, p.1, p'.1]; rfl, by
    rw [e, p.1, p'.1]; simp only [Val.size]; omega⟩) rfl (fun j => (q.2 j).le) (by simp only [size_two]; omega)

omit H in
theorem asked [Data α] {z : Ask x.G (Point x)} {y : α} {f : ℕ} (t : ℕ) (h : Ev E v y exact c m) (e : code z = pair (num t) (code y))
    (hs : (code y).size ≤ s) (hs' : s + 12 ≤ φ.β + 2 ^ 23) (g : match z with
      | .own y | .pair _ y => UseFits y | .h y => Few (x := x) 10 (.s y) | _ => True) (hf : (askPort θ φ).fee z ≤ f)
    (ht : t < 4 := by decide) : Cost.Ex E δ (askPort θ φ) v (call z) exact (.comp .ask (.pair (.num t) c)) (m + s + 9 + f) := by
  have := size_on t e ht; have : t.size ≤ 2 := Nat.size_le.2 ht
  exact (Ex.call (h := h.tag t (y := z) (r' := exact) fun w p => by rw [p, exact, e]) (s := s + 4) (f := f)
    (a := ⟨fun _ p => p ▸ ⟨⟨rfl, by omega, g⟩, by omega, hf⟩⟩)).mono (fun _ _ => id) (by omega)
omit H in
theorem ex_h {z : Point x} (h : Ev E v z (spot s) c (m)) (hs : s + 12 ≤ 2 ^ 23) : Cost.Ex E δ (askPort θ φ) v (Masked.H z) exact
    (.comp .ask (.pair (.num 0) c)) (m + (s + 9) + ((if Heavy (x := x) (.s z) then φ.big else φ.call) + (s + 4) * φ.bit)) := by
  obtain ⟨_, _, -, p, -⟩ := h.out
  have a := p.1.2; rw [p.1.1] at a
  exact asked (z := .h z) 0 h.into rfl a (by omega) p.2 (Nat.add_le_add_left (by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ ((size_on (y := z) 2 rfl).trans (by omega))) _)
omit H in
theorem digOf {d : Dig} (h : exact d w) : sized 514 d w := ⟨h, h ▸ b_size d⟩
instance handleEx {r : Seed} [h : Ev E v (.handle r : Point x) (spot 391) c m] : Cost.Ex E δ (askPort θ φ) v (Masked.H (.handle r)) (sized (α := Dig) 514)
    (.comp .ask (.pair (.num 0) c)) (m + 400 + (φ.call + 395 * φ.bit)) := (ex_h h (by omega)).mono (fun _ _ => digOf) le_rfl
instance tauEx {g u : Dig} {i : Party x.G} {k : Key} [h : Ev E v (.token g i u k : Point x) (spot 1298) c m] : Cost.Ex E δ (askPort θ φ) v (Masked.H (.token g i u k)) (sized (α := Dig) 514)
    (.comp .ask (.pair (.num 0) c)) (m + 1307 + (φ.call + 1302 * φ.bit)) := (ex_h h (by omega)).mono (fun _ _ => digOf) le_rfl
instance nonceEx {g : Dig} {k : Fin x.ρ.K} [h : Ev E v (.nonce g k : Point x) (spot 529) c m] : Cost.Ex E δ (askPort θ φ) v (Masked.H (.nonce g k)) (sized (α := Dig) 514)
    (.comp .ask (.pair (.num 0) c)) (m + 538 + (φ.call + 533 * φ.bit)) := (ex_h h (by omega)).mono (fun _ _ => digOf) le_rfl
instance coinEx {g u : Dig} {k : Fin x.ρ.K} [h : Ev E v (.coin g u k : Point x) (spot 1044) c m] : Cost.Ex E δ (askPort θ φ) v (Masked.H (.coin g u k)) (sized (α := Dig) 514)
    (.comp .ask (.pair (.num 0) c)) (m + 1053 + (φ.call + 1048 * φ.bit)) := (ex_h h (by omega)).mono (fun _ _ => digOf) le_rfl
instance maskEx {g : Dig} {k : Fin x.ρ.K} [h : Ev E v (.mask g k : Point x) (spot 529) c m] : Cost.Ex E δ (askPort θ φ) v (Masked.H (.mask g k)) (sized (α := Dig) 514)
    (.comp .ask (.pair (.num 0) c)) (m + 538 + (φ.call + 533 * φ.bit)) := (ex_h h (by omega)).mono (fun _ _ => digOf) le_rfl
instance cmEx {g : Dig} {i : Party x.G} {k : Seed} [h : Ev E v (.commit g i k : Point x) (spot 911) c m] :
    Cost.Ex E δ (askPort θ φ) v (Masked.H (.commit g i k)) (both (α := Dig) (β := Masked.Wraps x.ρ) (sized 514) wraps)
           (.comp .ask (.pair (.num 0) c)) (m + 920 + (φ.big + 915 * φ.bit)) :=
  (ex_h h (by omega)).mono (fun y _ p => p ▸ ⟨digOf rfl, rfl, Small.out y.2⟩) le_rfl
instance ctEx {g mu S d y} [h : Ev E v (.session g mu S d y : Point x) (spot (3606 + 23042 * x.ρ.K)) c m] :
    Cost.Ex E δ (askPort θ φ) v (Masked.H (.session g mu S d y)) (sized (α := Dig) 514) (.comp .ask (.pair (.num 0) c))
           (m + (3615 + 23042 * x.ρ.K) + (φ.big + (3610 + 23042 * x.ρ.K) * φ.bit)) :=
  (ex_h h (by have := (row_facts _ H.out).2.2.2.1; omega)).mono (fun _ _ => digOf) (by simp only [Heavy, if_true]; ring_nf; omega)
instance xEx {g f} [h : Ev E v (.challenges g f : Point x) (spot (521 + 387 * x.ρ.K)) c m] :
    Cost.Ex E δ (askPort θ φ) v (Masked.H (.challenges g f)) (sized (α := Dig) 514) (.comp .ask (.pair (.num 0) c))
           (m + (530 + 387 * x.ρ.K) + (φ.big + (525 + 387 * x.ρ.K) * φ.bit)) :=
  (ex_h h (by have := (row_facts _ H.out).2.2.2.1; omega)).mono (fun _ _ => digOf) (by simp only [Heavy, if_true]; ring_nf; omega)
omit H in
theorem ex_own {l : Dig} {u : Use} (t : ℕ) (h : Ev E v l (sized a) c m) (e : code u = pair (num t) (code l)) (g : UseFits u)
    (ht : t < 8 := by decide) : Cost.Ex E δ (askPort θ φ) v (Masked.own u) exact (.comp .ask (.pair (.num 2) (.pair (.num t) c)))
      (m + 540 + (blocks u * φ.op + φ.req)) := by
  have := Nat.size_le.2 (show t < 2 ^ 3 from ht); have := b_size l
  have s : (code u).size ≤ 519 := by rw [e]; simp only [Val.size]; omega
  exact (asked (z := .own u) 2 (h.tag t (y := u) (r' := exact) fun _ p => by rw [p.1, exact, e]) rfl s (by omega) g le_rfl).mono
    (fun _ _ => id) (by simp only [askPort]; omega)
section
variable {l : Dig} [h : Ev E v l (sized a) c m]
instance nonceOwn : Cost.Ex E δ (askPort θ φ) v (Masked.own (.nonce l)) (exact (α := Strings)) (.comp .ask (.pair (.num 2) (.pair (.num 2) c)))
    (m + 540 + (320 * φ.op + φ.req)) := ex_own 2 h rfl trivial
instance sdOwn : Cost.Ex E δ (askPort θ φ) v (Masked.own (.sd l)) (sized (α := Seed) 386) (.comp .ask (.pair (.num 2) (.pair (.num 3) c)))
    (m + 540 + (φ.op + φ.req)) := (ex_own (u := .sd l) 3 h rfl trivial).mono (fun y _ p => ⟨p, p ▸ b_size (n := 48) y⟩) (by simp [blocks])
omit H h in
theorem coins_made : Made 100 fun c => ∀ E (u : Fin 160 → B 8), Ev E (code u) u (table (sized 66)) c 12000 :=
  ⟨_, fun E u => ((ev_id (r := listed (sized 66)) ⟨_, code_listed u, fun i => ⟨rfl, b_size (u i)⟩⟩).load fun z => ev_id z.ok).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance coinsOwn : Cost.Ex E δ (askPort θ φ) v (Masked.own (.coins l)) (table (sized 66) : Cost.Rep (Fin 160 → B 8))
    (.comp coins_made.code (.comp .ask (.pair (.num 2) (.pair (.num 5) c)))) (m + 540 + (160 * φ.op + φ.req) + 12000 + 1) :=
  (ex_own (u := .coins l) 5 h rfl trivial).recode fun z => z.ok ▸ coins_made.spec E z.a
instance maskPair {j : Party x.G} {n N : ℕ} [h' : Ev E v j (sized b) c' m'] [h'' : Ev E v n (upto N) c'' m'']
    [e : Le (N + 1) (2 ^ 23)] : Cost.Ex E δ (askPort θ φ) v (call (Ask.pair j (.mask n l))) (exact (α := Fin 99 → Block))
      (.comp .ask (.pair (.num 3) (.pair c' (.pair (.num 1) (.pair c'' c))))) (m' + m'' + m + 570 + (99 * φ.op + φ.req)) := by
  have := h''.most; have := e.out; have := b_size l; have := party_size (n := x.ρ.n) j
  have : n.size ≤ 23 := Nat.size_le.2 (by omega)
  have s : (code (j, Use.mask n l)).size ≤ 548 := by
    have := size_on (y := (n, l)) (z := Use.mask n l) 1 rfl
    have : (code n).size = n.size + 1 := rfl
    simp only [size_two] at *; omega
  exact (asked (z := .pair j (.mask n l)) 3 (Ev.codes h' (evUseMask (g := ⟨e.out⟩))) rfl s (by omega) (show n < _ by omega) le_rfl).mono
    (fun _ _ => id) (by simp only [askPort, blocks]; omega)
end
omit H
instance viaFips : Via E δ (askPort θ φ) v Masked.fips (hashAt (φ.β + 2 ^ 21) (φ.call + 4 * φ.bit + 17) (φ.bit + 1)) (.num 0)
    (.comp .ask (.pair (.num 1) .snd)) 1 :=
  via_hash (ev_num 0 1) fun t _ y e => ⟨_, asked (z := .f y) (f := φ.call + φ.bit * ((code y).size + 4)) 1
    (ev_snd (r := exact) rfl) rfl le_rfl (by omega) trivial
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (size_on (y := y) 3 rfl)) _), by ring_nf; omega⟩
theorem offer_made : Made 600 fun c => ∀ (x : Caps) E φ [Lends E x φ] δ (θ : Ghost x) v,
    Cost.Ex E δ (askPort θ φ) v Masked.offer (sized (α := Dig) 514) c (2800 + φ.call + 395 * φ.bit) :=
  ⟨_, fun x E φ _ δ θ v => by
    have := (bytes_fixed 48).spec E δ _ _ (askPort θ φ) v
    exact Ex.mono (by unfold Masked.offer; infer_instance) (fun _ _ => id) (by simp only [wd_eq, show Nat.size 48 = 6 by decide]; omega),
    Sized.out.trans (by decide +kernel)⟩
instance exOffer [Lends E x φ] : Cost.Ex E δ (askPort θ φ) v Masked.offer (sized (α := Dig) 514) offer_made.code (2800 + φ.call + 395 * φ.bit) :=
  offer_made.spec x E φ δ θ v
end Rime.Counted.Signing
