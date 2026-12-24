import Rime.Counted.Proof.Protocol.Load
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedSimpArgs false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {α β : Type} {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v : Val} {c c' : Code} {a a' b b' e e' k m m' n s N : ℕ}

theorem wd_le (b : ℕ) : 16 * wd b ≤ b + 128 := by
  rw [wd_eq]
  by_contra h
  have : 2 ^ (b / 16 + 7) ≤ b := Nat.lt_size.1 (by omega)
  have := Nat.lt_two_pow_self (n := b / 16); rw [pow_add] at *; omega
instance evGid {g : Group x.G} [h : Ev E v g (sized b) c m] : Ev E v g.gid (sized 514) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1 ▸ fits g.gid, le_rfl⟩
instance mkGroup [L : Lends E x φ] {d : Dig} {K : Key} {A : Mat} {f : PieceSet x.G → Vec 6 Fq} {g : Party x.G → Option (B 2592)} {r c₁ c₂ c₃ m₁ m₂ m₃}
    [h : Ev E v d (sized a) c m] [h' : Ev E v K (sized a') c' m'] [h₁ : Ev E v A (sized b) c₁ m₁] [h₂ : Ev E v f (bySets r) c₂ m₂] [t : _root_.Cost.Sub r exact]
    [h₃ : Ev E v g (listed absent) c₃ m₃] : Ev E v (⟨d, K, A, f, g⟩ : Group x.G) group (.pair c (.pair c' (.pair c₁ (.pair c₂ c₃))))
      (m + (m' + (m₁ + (m₂ + m₃ + 1) + 1) + 1) + 1) :=
  (h.two (h'.two (h₁.two (h₂.two h₃)))).as fun w ⟨_, _, e, u, _, _, e', u', _, _, e₁, u₁, _, _, e₂, u₂, u₃⟩ => by
    have : w = code (d, K, A, f, g) := by rw [e, e', e₁, e₂, u.1, u'.1, u₁.1, many_exact t.out u₂, listed_exact u₃]; rfl
    refine ⟨this, ?_⟩
    have := imgs_size L.row f; have := mat_size A
    have := parties_size (f := g) (b := 1) L.row fun j => by obtain ⟨_, _, e⟩ := listed_all u₃ j; rw [show g j = none from e]; exact le_rfl
    rw [‹w = _›]; simp only [pair_size, dig_size, key_size]; omega
theorem certs_held {f : Party x.G → Box × Shake.Mark Bytes} (h : ∀ j, (f j).1.1.length ≤ 352) (g : (code f).size ≤ b) :
    listed (both (sized 3333) (sized b)) f (code f) := listed_code fun j => by
  have := h j; have := (part_le (List.mem_ofFn.2 ⟨j, rfl⟩)).trans (show (code (List.ofFn f)).size ≤ b from g)
  refine ⟨⟨rfl, ?_⟩, rfl, (le_pair this).2⟩
  change (code ((f j).1.1, (f j).1.2)).size ≤ _; rw [pair_size, _root_.Cost.bytes_size, dig_size]; omega
theorem rec_ok (g : x.ρ ∈ Rime.rows) {r : RecoveryData x.G}
    (h : ∀ j, Rime.Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j) : RecOk r :=
  ⟨fun j => listed_ok g (h j).1, fun j => by have := secret_le g j; have := (h j).2; omega⟩
theorem check_made' (x : Caps) : Made 1200 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (r : RecoveryData x.G) u b, named θ φ p u →
    (code r).size ≤ b → _root_.Cost.Ex E δ (textPort θ φ) (pair u (code r)) (check p r).run (maybe fun g w => group g w ∧ RecOk r) c (checkPrice.at φ + 11 * b) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ p r u b g₀ g => ?_, ?_⟩
  · obtain ⟨V, P, f⟩ := r
    have : Has (named θ φ) p u := ⟨g₀⟩
    have : Has (sized 514) V (code V) := ⟨fits V⟩
    change _root_.Cost.Ex E δ _ (pair u (pair (code V) (pair (code P) (code f)))) _ _ _ _
    have g' := (le_pair (le_pair g).2).2
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      have h₁ : Has (sized b) P (code P) := ⟨rfl, (le_pair (le_pair g).2).1⟩
      have h₂ : Has (sized b) f (code f) := ⟨rfl, g'⟩
      unfold check
      apply testI; intro t; clear h₁ h₂
      have t := rec_ok (r := ⟨V, P, f⟩) L.row t
      have : Has public' P (code P) := ⟨rfl, t.1⟩
      have : Has _ f (code f) := ⟨certs_held t.2 g'⟩
      apply Ex.mono (r := maybe group) (hr := maybe_mono fun _ _ u => ⟨u, t⟩) (hn := le_rfl)
      apply bindI; intro pid; apply bindI; intro d; apply bindI; intro gid; apply bindI; intro _; apply bindI; intro A; exact endI
    have := wd_le b
    simp only [checkPrice, Price.at, sizes, blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul]
    generalize wd b = t at *
    simp only [wd_eq, sizes, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul]; omega
  · exact Sized.out.trans (by decide +kernel)
section
variable [L : Lends E x φ] {p : Description x.G} {i : Party x.G} {c'' : Code} {m'' : ℕ}
instance exLoad' {P : Public x.G} {l : List Key} [h : Ev E v P public' c m] [h' : Ev E v i (sized a) c' m'] [h'' : Ev E v l (many (sized b) k) c'' m'']
    [u : Le k 15] : _root_.Cost.Ex E δ (textPort θ φ) v (load P i l).run (maybe holder) (.comp (load_made' x).code (.pair (.pair c c') c''))
      (m + m' + 1 + m'' + 1 + (loadPrice x).at φ + 1) :=
  Ex.from ((h.two h').two h'') fun _ ⟨_, w, e, ⟨_, _, e', g, g'⟩, g''⟩ => by
    rw [e, e', g.1, g'.1]
    exact (load_made' x).spec E φ θ δ P i l w g.2 ((code_of_many g'').1 ▸ many_snug (E := E) (g''.1.trans u.out))
theorem afterCheck {u s t : Val} {r : RecoveryData x.G} {f : Group x.G → Y x.T β} {r'} (g₀ : named θ φ p u) (g : (code r).size ≤ b)
    (h : RecOk r → ∀ z : _root_.Cost.Held group, _root_.Cost.Ex E δ (textPort θ φ) (pair (pair u (pair s (pair t (code r)))) z.w) (f z.a).run (maybe r') c m) :
    _root_.Cost.Ex E δ (textPort θ φ) (pair u (pair s (pair t (code r)))) (check p r >>= f).run (maybe r')
                  (orFail (.comp (check_made' x).code (.pair .fst (.comp .snd (.comp .snd .snd)))) c) (checkPrice.at φ + 11 * b + 7 + 1 + m + 11) :=
  bindO (r := fun g w => group g w ∧ RecOk r) (((check_made' x).spec E φ θ δ p r u b g₀ g).after rfl) fun z => h z.ok.2 ⟨z.a, z.w, z.ok.1⟩
end
theorem recover_made' (x : Caps) : Made 145000 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (seed : Key) (i : Party x.G) (r : RecoveryData x.G) u b,
    named θ φ p u → (code r).size ≤ b → _root_.Cost.Ex E δ (textPort θ φ) (pair u (code (seed, i, r))) (recover p seed i r).run
      (maybe (both group holder)) c ((recoverPrice x).at φ + 11 * b) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ p seed i r u b g₀ g => ?_, ?_⟩
  · obtain ⟨V, P, f⟩ := r
    have : Has (sized 258) seed (code seed) := ⟨fits _⟩
    have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      unfold recover
      apply afterCheck g₀ g; intro t z
      have : Has public' P (code P) := ⟨rfl, t.1⟩
      have : Has _ f (code f) := ⟨certs_held t.2 (le_pair (le_pair g).2).2⟩
      change _root_.Cost.Ex E δ _ (pair (pair u (pair (code seed) (pair (code i) (pair (code V) (pair (code P) (code f)))))) z.w) _ _ _ _
      apply bindI; intro y; apply bindI; intro a; exact endI
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [checkPrice, recoverPrice, loadPrice, draws, redraw, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps,
        blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem unboxed_made' (x : Caps) : Made 2600 fun c => ∀ E φ [Lends E x φ] θ δ (p : Description x.G) (seed : Key) (i : Party x.G) (r : RecoveryData x.G) u b,
    named θ φ p u → (code r).size ≤ b → _root_.Cost.Ex E δ (textPort θ φ) (pair u (code (seed, i, r))) (unboxed p seed i r).run
      (maybe (sized 3842)) c (unboxedPrice.at φ + 11 * b) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ p seed i r u b g₀ g => ?_, ?_⟩
  · obtain ⟨V, P, f⟩ := r
    have : Has (sized 258) seed (code seed) := ⟨fits _⟩
    have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      unfold unboxed
      apply afterCheck g₀ g; intro t z
      have : Has public' P (code P) := ⟨rfl, t.1⟩
      have : Has _ f (code f) := ⟨certs_held t.2 (le_pair (le_pair g).2).2⟩
      change _root_.Cost.Ex E δ _ (pair (pair u (pair (code seed) (pair (code i) (pair (code V) (pair (code P) (code f)))))) z.w) _ _ _ _
      infer_instance
    rcases hold_cases x with ⟨g, g₁, g₂⟩ | ⟨g, g₁, g₂⟩ <;>
      simp only [checkPrice, unboxedPrice, Price.at, g, g₁, g₂, if_true, if_false, wd_eq, sizes, pieceSteps, checkSteps, shareSteps, imageSteps,
        blockSteps, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reducePow, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul] <;> omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Protocol
