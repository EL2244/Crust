import Flurry.Statement.Calls
import Flurry.Proof.OneTarget.Sampled
/-! # The reductions' calls, for adversaries whose hash calls are counted on the paths that can occur -/
noncomputable section
open Common
namespace Flurry
open Classical Strong Flurry.Count Sampled
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w qI : ℕ}
  {Q Z σ α : Type} {R : Q → Type} {V : Z → Type}

theorem play_all_law {o : Q → Bool} {c c' : Code G σ R} {k r k' r' : ℕ} (h : Count.Parts o c 1 k r) (h' : Count.Parts o c' 1 k' r')
    (l : k + r ≤ 1) {ℬ : Player G (Many G w)} {q qS qD v : ℕ} (hq : ∀ rho A, Law.Calls Call.isHash (ℬ rho A) q)
    (hs : Sends ℬ qS qD v) (A : Mat) (s : σ) (E : (f : Many G w) → Prop → (Fin f.m → Read) → Mem G → σ → α) :
    Law.Calls o (play c A s ℬ (readingAll c' A E)) (q + 3 * qS + 7 * w) :=
  Law.calls_mono (calls_add (calls_sample _) fun rho => calls_add
    (serve_calls_law (fun x s => h.step rho A x s) (hq rho A) (hs rho A).1 _) fun _ =>
    calls_add (b := 0) (Setup.reading_all h' A E rho _ _) fun _ => trivial) (by nlinarith)
theorem wrap_calls_law {ℬ : Player G (Many G w)} {q : ℕ} (hq : ∀ rho A, Law.Calls Call.isHash (ℬ rho A) q) (rho A) :
    Law.Calls Call.isHash (wrap ℬ rho A) (q + 7 * w) := by
  rw [wrap_eq]
  exact calls_add (hq rho A) fun x => ((after_calls (k := 1) (fun _ => Bool.toNat_le _) rho A x).mono (by omega)).law
theorem idealCalls : IdealCalls := by
  intro G q qS qD v τ a t all
  have one {q} (𝒜 : Player G (Forgery G)) (hq : ∀ rho A, Law.Calls Call.isHash (𝒜 rho A) q) (hs : Sends 𝒜 qS qD v) (E a1 a2) :
      Law.Calls all (toNonce E 𝒜 τ a t) (q + 3 * qS + 7) ∧ Law.Calls all (toKey a1 a2 E 𝒜 τ a t) (q + 3 * qS + 7) :=
    ⟨fun _ _ => beside_calls _ (simulate_calls_law (pooled_parts a.2) hq hs _) _,
      fun _ _ => beside_calls _ (simulate_calls_law (leaking_parts a.2 τ _) hq hs _) _⟩
  refine ⟨fun 𝒜 hq hs => ⟨one 𝒜 hq hs, simulate_calls_law (solo_parts a.2 _) hq hs _⟩, fun w ℬ hq hs => ?_⟩
  have k := one _ (wrap_calls_law hq) (sends_wrap hs) Past
  exact ⟨aside_calls _ (play_all_law (solo_parts _ _).guard (solo_parts _ _) le_rfl hq hs _ _ _),
    aside_calls _ (Law.calls_mono (calls_add (calls_sample _) fun _ =>
      play_all_law (Setup.real_parts true _) (Setup.real_parts true _) (by omega) hq hs _ _ _) (by omega)),
    Law.calls_mono (k 0 0).1 (by omega), fun a1 a2 => Law.calls_mono (k a1 a2).2 (by omega)⟩

namespace Setup
theorem front_calls_law {o : Z → Bool} {H : (x : Call G ⊕ Ext G K) → σ → Prog Z V (Below G I K x × σ)}
    (h1 : ∀ x s, Law.Calls o (H (.inl x) s) (if x.isHash then 1 else 2 * 1)) (h2 : ∀ x s, Law.Calls o (H (.inr x) s) qI)
    (bd : Bounded I K qI) (N0 : 0 < G.N) (S : Strings G K) (strict ek own vk) {𝒜 : Adversary G I K w} {q qS : ℕ}
    (hq : ∀ i, Law.Calls Move.isHash (𝒜 i) q) (hs : ∀ i, (𝒜 i).Calls (!·.isHash) qS) (x s) :
    Law.Calls o ((front S strict ek own vk 𝒜 x).serve H s) (1 * q + (4 * 1 + 2 * G.N ^ 2 * qI) * qS + G.N * qI) := by
  have P := graded_pays (o := o) (H := H)
  have he : 1 * qI ≤ qI := by omega
  have c (y : Output G I w) : Pays o H (G.N * qI) _ (certified S y) :=
    P.front pays_get fun _ => P.front (P.need _ _) fun _ => P.front (P.need _ _) fun _ => P.back
      (P.each fun _ => Graded.ite _ (pays_passes h1 bd he _ _ _) (P.mono _ _ _ _ (P.pure _) (Nat.zero_le _))) _
  rw [front, serve_seq]
  refine calls_add ?_ fun r => ?_
  · rw [serve_serve_pair]
    exact Law.calls_map.2 (serve_calls_law (fun y (u : Desk G I K × σ) =>
      Law.calls_map.2 (pays_host h1 h2 bd he S strict ek own N0 y u.1 u.2)) (hq _) (hs _) _)
  · rw [serve_seq]; exact calls_add (b := 0) (c _ _ _) fun _ => trivial
theorem run_calls_law {o : Z → Bool} {hash : Bytes → Prog Z V Out} (hh : ∀ y, Law.Calls o (hash y) 1)
    {e : (x : Ext G K) → Prog Z V (x.Ans I)} (h2 : ∀ x, Law.Calls o (e x) qI) (bd : Bounded I K qI) (N0 : 0 < G.N)
    (S : Strings G K) (strict ek own vk) {𝒜 : Adversary G I K w} {q qS : ℕ} (hq : ∀ i, Law.Calls Move.isHash (𝒜 i) q)
    (hs : ∀ i, (𝒜 i).Calls (!·.isHash) qS) (out : Many G w × Prop × Desk G I K → Prop → Mem G → α) :
    Law.Calls o (run hash e (front S strict ek own vk 𝒜) out) (q + (4 + 2 * G.N ^ 2 * qI) * qS + G.N * qI + 7 * w) := by
  have low {β} {p : Prog (Bytes ⊕ GIn G) (Low G) β} {n} {l : (x : Bytes ⊕ GIn G) → Prog (Z ⊕ GIn G) (Two V GIn.Ans) (Low G x)}
      (l1 : ∀ y, l (.inl y) = (hash y).via fun z => call (Sum.inl z)) (l2 : ∀ x, l (.inr x) = call (Sum.inr x))
      (h : Law.Calls (onH' true) p n) : Law.Calls (Sum.elim o fun _ => false) (p.via l) n :=
    calls_via (o := onH' true) l (fun | .inl y => l1 y ▸ calls_left (hh y) | .inr x => l2 x ▸ And.intro le_rfl fun _ => trivial) h
  refine aside_calls _ (Law.calls_mono (calls_add (calls_sample _) fun a => calls_add
    (front_calls_law (fun x s => low (fun _ => rfl) (fun _ => rfl) ((real_parts true a.2).step a.1 a.2 x s))
      (fun x s => Law.calls_map.2 (calls_add (b := 0) (calls_left (h2 x)) 
        (calls_hashed (fun _ _ _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) x))) bd N0 S strict ek own vk hq hs a _) fun _ =>
    calls_add (b := 0) (low (fun _ => rfl) (fun _ => rfl) (reading_all (real_parts true a.2) _ _ _ _ _)) fun _ => trivial)
    (by simp only [Bool.toNat_true, Nat.mul_one]; omega))
theorem fullCalls : FullCalls := by
  intro G I _ K S qI w q qS qD v 𝒜 N0 bd mv hq c ℬ all
  have l2 := Nat.mul_le_mul_right qI (Nat.le_self_pow two_ne_zero G.N)
  have one {X : Type} {Y : X → Type} (z) (k) (h : (Sum.isLeft z).toNat ≤ k) :
      Law.Calls (R := Two (fun _ : Bytes => Out) Y) Sum.isLeft (call z) k := ⟨h, fun _ => trivial⟩
  have hm : G.N * qI + (G.N * qI + (0 + (q + (4 + 2 * G.N ^ 2 * qI) * qS + G.N * qI + 7 * w))) ≤ c + 4 * qS := by
    simp only [c]; nlinarith
  have hs i := (mv i).1
  have b := OneTarget.ideal_calls S N0 bd mv hq
  have s : Sends ℬ (2 * qS) qD v := (counts G I K S qI w 𝒜 qS qD v (.counted q) N0 bd mv ((Hop.rulesMeet _ _ _ _ _).1 𝒜 q hq)).1
  have bw : ∀ rho A, Law.Calls Call.isHash (wrap ℬ rho A) c := wrap_calls_law b
  have e1 : q + 2 * (qI + 1) * G.N ^ 2 * (qS + 2) + 3 * (2 * qS) + 7 * w ≤ c + 6 * qS := by simp only [c]; omega
  have e2 : c + 3 * (2 * qS) + 7 ≤ c + 6 * qS + 7 := by omega
  refine ⟨fun p pk => ?_, fun x ch => ?_, fun a1 a2 τ a t => ?_, by simp only [c, mine]; nlinarith⟩
  · refine Law.calls_mono (calls_add (on_left (.each fun _ => bd.1)) fun _ => calls_add (on_left (.each fun _ => bd.2.2.2.1)) fun _ =>
      calls_add (calls_sample _) fun _ => run_calls_law (fun _ => one _ _ le_rfl) (fun y => ?_) bd N0 S _ _ _ _ hq hs _) hm
    cases y with
    | sign i u => dsimp only; split_ifs; exacts [one _ _ (Nat.zero_le _), on_left (keyed_calls bd _ _ _)]
    | _ => exact on_left (keyed_calls bd _ _ _)
  · refine Law.calls_mono (calls_add (on_left (.each fun _ => bd.1)) fun _ => calls_add (on_left (.each fun _ => bd.2.2.2.1)) fun _ =>
      calls_add (calls_sample _) fun _ => run_calls_law (fun _ => one _ _ le_rfl) (fun y => ?_) bd N0 S _ _ _ _ hq hs _) hm
    cases y with
    | sign i u => exact on_left (keyed_calls bd _ _ _)
    | encaps n i j k =>
      dsimp only; split_ifs
      exacts [trivial, Law.calls_map.2 (on_left (keyed_calls bd _ _ _)), Law.calls_map.2 (on_left (keyed_calls bd _ _ _))]
    | decaps n i j u => dsimp only; split_ifs; exacts [Law.calls_map.2 (one _ _ (Nat.zero_le _)), on_left (keyed_calls bd _ _ _)]
  · have many := (idealCalls G _ _ qD v τ a t).2 w ℬ b s
    exact ⟨Law.calls_mono many.2.1 e1, Law.calls_mono many.1 e1, Law.calls_mono many.2.2.1 (Nat.add_le_add_right e1 7),
      Law.calls_mono (many.2.2.2 a1 a2) (Nat.add_le_add_right e1 7),
      fun Γ _ _ => beside_calls _ (Law.calls_mono (simulate_calls_law (leaking_parts a.2 τ _) bw (sends_wrap s) _) e2) _,
      fun f ε near => ⟨Law.calls_mono ((samplerCalls G f ε near _ _ qD v τ a t).2 w ℬ b s) e1, fun Γ =>
        Law.calls_mono ((samplerCalls G f ε near _ _ qD v τ a t).1 Γ a1 a2 Past _ bw (sends_wrap s)).2 e2⟩⟩
end Setup
end Flurry
