import Flurry.Proof.SetupPlan
import Flurry.Proof.Count
import Flurry.Proof.BaseVia
import Common.Tools.Calls
/-! # How often the reductions of the one-more form and of the set-up call their oracles -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong Flurry.Count
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w qI : ℕ}
  {Q Z σ α β : Type} {R : Q → Type} {V : Z → Type}

/-! ## The parties' code and the last check -/
/-- Calls of H are marked if f holds, and calls of G never. -/
abbrev onH' (f : Bool) : Bytes ⊕ GIn G → Bool := Sum.elim (fun _ => f) fun _ => false
theorem real_parts (f : Bool) (A : Mat) : Count.Parts (onH' f) (real (G := G) A) f.toNat 0 0 := by
  have g (x : GIn G) : Law.Calls (R := Low G) (onH' f) (call (Sum.inr x)) 0 := ⟨le_rfl, fun _ => trivial⟩
  have p (m : Mem G) (i j x) : ACalls (onH' f) (paired m i j x) 0 := bind0 .get fun _ => .up (g _)
  have c (m : Mem G) (st v) : ACalls (onH' f) (close m st v) 0 :=
    bind0 (.sample _) fun _ => bind0 (.up (g _)) fun _ => bind0 (.modify _) fun _ => .pure _
  have s (m : Mem G) (κ k r e u) : ACalls (onH' f) (share m κ k r e u) 0 :=
    bind0 (each0 fun _ => .ite _ (p _ _ _ _) (.pure _)) fun _ => bind0 (.modify _) fun _ => p _ _ _ _
  exact {
    h := fun x _ => g x
    f := fun _ _ => ⟨le_rfl, fun _ => trivial⟩
    offer := fun _ _ _ => bind0 (.sample _) fun _ => bind0 (c _ _ _) fun _ => bind0 (each0 fun _ => p _ _ _ _) fun _ => .pure _
    «open» := fun _ _ _ => bind0 .get fun _ => .pure _
    keep := s
    enter := fun _ _ _ _ _ _ _ => bind0 (s _ _ _ _ _ _) fun _ => bind0 (.test _) fun _ => .sample _
    commit := fun _ _ => bind0 (.sample _) fun _ => bind0 (.modify _) fun _ => c _ _ _
    reveal := fun _ _ _ _ _ => bind0 .get fun _ => .pure _
    answer := fun _ _ _ _ _ _ _ _ => bind0 (each0 fun _ => .ite _ (p _ _ _ _) (.pure _)) fun _ => bind0 .get fun _ => .pure _
    give := fun _ _ _ _ => p _ _ _ _
    take := fun _ _ _ _ _ => bind0 (p _ _ _ _) fun _ => .pure _ }
theorem each_state {o : Q → Bool} {n k : ℕ} {f : Fin n → StateT σ (Prog Q R) α} (h : ∀ i s, Law.Calls o (f i s) k) (s : σ) :
    Law.Calls o (each n f s) (n * k) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    exact Law.calls_mono (calls_add (h 0 s) fun r => calls_add (b := 0) (ih (fun i => h i.succ) r.2) fun _ => trivial)
      (by rw [Nat.succ_mul]; omega)
theorem reading_all {o : Q → Bool} {c : Code G σ R} {a k r : ℕ} (h : Count.Parts o c a k r) (A : Mat)
    (E : (f : Many G w) → Prop → (Fin f.m → Read) → Mem G → σ → α) (rho f s) :
    Law.Calls o (readingAll c A E rho f s) (7 * a * w) := by
  have := Nat.mul_le_mul_right (7 * a) f.few
  have v (k m sg s) : Law.Calls o (verify c.callH k m sg s) (3 * a + a) :=
    calls_add (h.recompute _ _ _ s) fun _ => calls_add (b := 0) (h.fips _ _) fun _ => trivial
  exact Law.calls_mono (calls_add (each_state (fun _ s => v _ _ _ s) s) fun _ => calls_add (b := 0)
    (each_state (fun _ s => h.recompute _ _ _ s) _) fun _ => trivial) (by nlinarith)
theorem play_all {o : Q → Bool} {c c' : Code G σ R} {k r k' r' : ℕ} (h : Count.Parts o c 1 k r) (h' : Count.Parts o c' 1 k' r') (l : k + r ≤ 1)
    {ℬ : Player G (Many G w)} {q qS qD v : ℕ} (hq : ∀ rho A, (ℬ rho A).Calls Call.isHash q) (hs : Sends ℬ qS qD v) (A : Mat) (s : σ)
    (E : (f : Many G w) → Prop → (Fin f.m → Read) → Mem G → σ → α) :
    Law.Calls o (play c A s ℬ (readingAll c' A E)) (q + 3 * qS + 7 * w) :=
  Law.calls_mono (calls_add (calls_sample _) fun rho => calls_add
    (serve_calls (fun x s => h.step rho A x s) (hq rho A) (hs rho A).1 _) fun _ =>
    calls_add (b := 0) (reading_all h' A E rho _ _) fun _ => trivial) (by nlinarith)

theorem serve_free {Q' : Type} {R' : Q' → Type} {m : Q → Bool} {o : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {b : ℕ}
    (hh : ∀ x s, Law.Calls o (h x s) (if m x then 0 else b)) {p : Prog Q R α} {n : ℕ} (hn : p.Calls (!m ·) n) (s : σ) :
    Law.Calls o (p.serve h s) (b * n) := by
  induction p generalizing n s with
  | ret _ => trivial
  | draw _ k ih => exact fun y _ => ih y (hn y) s
  | ask x k ih =>
    refine Law.calls_mono (calls_add (hh x s) fun r => ih r.1 (hn.2 r.1) r.2) ?_
    have h2 := hn.1
    cases hx : m x <;> simp only [hx, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] at h2 ⊢
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h2
      simp [Nat.mul_add]; omega
    · simp

/-! ## The layer over a host -/
section
variable {o : Z → Bool} {H : (x : Call G ⊕ Ext G K) → σ → Prog Z V (Below G I K x × σ)} {a e : ℕ}
variable (o H) in
/-- Served by H, the act makes at most n marked calls. -/
def Pays (n : ℕ) (α : Type) (p : Act (Desk G I K) (Below G I K) α) : Prop := ∀ d s, Law.Calls o ((p.run d).serve H s) n
theorem graded_pays : Graded (Pays o H) := by
  refine ⟨fun _ _ _ _ => trivial, fun _ _ p f a b hp hf d s => ?_, fun _ _ _ _ h l d s => Law.calls_mono (h d s) l⟩
  rw [act_run_bind, serve_seq]
  refine calls_add (hp d s) ?_
  rintro ⟨⟨_ | x, d'⟩, s'⟩; exacts [trivial, hf x d' s']
theorem pays_up {p : Prog _ (Below G I K) α} {n : ℕ} (h : ∀ s, Law.Calls o (p.serve H s) n) : Pays o H n _ (up p) :=
  fun _ s => by rw [up_run, serve_map]; exact Law.calls_map.2 (h s)
theorem pays_get : Pays o H 0 _ get := fun _ _ => trivial
theorem pays_modify (f) : Pays o H 0 _ (modify f) := fun _ _ => trivial
variable (h1 : ∀ x s, Law.Calls o (H (.inl x) s) (if x.isHash then a else 2 * a)) (h2 : ∀ x s, Law.Calls o (H (.inr x) s) e)
  (bd : Bounded I K qI) (he : a * qI ≤ e)
include h1 in
theorem pays_below (x : Call G) : Pays o H (if x.isHash then a else 2 * a) _ (below x) :=
  graded_pays.bind _ _ _ _ _ 0 (pays_up fun s => by rw [serve_call]; exact h1 x s) fun _ => graded_pays.need _ _
include h2 in
theorem pays_ext (x : Ext G K) : Pays o H e _ (ext (I := I) x) := pays_up fun s => by rw [serve_call]; exact h2 x s
include h2 in
theorem pays_signs (i m) : Pays o H e _ (signs i m) := graded_pays.front (pays_modify _) fun _ => pays_ext h2 _
include h1 bd he in
theorem pays_passes (i m u) : Pays o H e _ (passes i m u) :=
  graded_pays.front pays_get fun d => graded_pays.bind _ _ _ _ _ 0 (pays_up fun s => by
    rw [Common.serve_via]
    refine Law.calls_mono (serve_calls (m := fun _ => true) (a := a) (b := 0) (n := 0) (fun y s => ?_) (bd.2.2.1 _ _ _).1
      (Prog.Calls.none _ _) s) (by omega)
    rw [askH, Common.via_map, Common.via_call, serve_map, serve_call]
    exact Law.calls_map.2 (h1 (.h y) s)) fun _ => graded_pays.front (graded_pays.need _ _) fun _ => pays_modify _
variable (S : Strings G K) (strict : Prop) (ek own)
include h1 h2 bd he
theorem pays_host (N0 : 0 < G.N) (x : Move G I K) :
    Pays o H (if x.isHash then a else 4 * a + 2 * G.N ^ 2 * e) _ (host S strict ek own x) := by
  have P := graded_pays (o := o) (H := H)
  have n {α} (x : Option α) := P.need α x
  have z {α} (y : α) (k) : Pays o H k α (pure y) := P.mono _ _ _ _ (P.pure y) (Nat.zero_le _)
  have b (x : Call G) : Pays o H (2 * a) _ (below x) := P.mono _ _ _ _ (pays_below h1 x) (by split_ifs <;> omega)
  have l1 : G.N ≤ G.N ^ 2 := Nat.le_self_pow two_ne_zero _
  have l2 := Nat.mul_le_mul_right e l1
  have l3 := Nat.mul_le_mul_right e N0
  cases x with
  | core x =>
    exact P.front pays_get fun _ => P.front (n _) fun _ => P.mono _ _ _ _ (pays_below h1 x)
      (by show _ ≤ if x.isHash then _ else _; split_ifs <;> omega)
  | list h vk' ek' =>
    exact P.front pays_get fun _ => P.front (n _) fun _ => P.mono _ _ _ _ (P.bind _ _ _ _ _ 0 (P.each fun i => P.each fun j =>
      Graded.ite _ (P.bind _ _ _ _ _ _ (pays_ext h2 _) fun _ => P.back (pays_signs h2 _ _) _) (z _ _))
      fun _ => P.front (pays_modify _) fun _ => P.pure _) (by simp only [Move.isHash, Bool.false_eq_true, if_false]; nlinarith)
  | join j c =>
    exact P.front pays_get fun _ => P.front (n _) fun _ => P.front (n _) fun _ => P.mono _ _ _ _ (P.bind _ _ _ _ _ _
      (P.each fun i => Graded.ite _ (pays_passes h1 bd he _ _ _) (z _ _)) fun _ => P.front (n _) fun _ => P.bind _ _ _ _ _ _
      (P.each fun i => Graded.ite _ (z _ _) (Graded.ite _ (z _ _) (Graded.ite _ (z _ _) (pays_ext h2 _)))) fun row =>
      P.bind _ _ _ _ _ 0 (b _) fun _ => pays_modify _) (by simp only [Move.isHash, Bool.false_eq_true, if_false]; nlinarith)
  | vouch κ =>
    exact P.front pays_get fun _ => P.front (n _) fun _ => P.mono _ _ _ _ (P.bind _ _ _ _ _ _ (b _) fun _ =>
      P.bind _ _ _ _ _ _ (b _) fun _ => P.front (n _) fun _ => pays_signs h2 _ _)
      (by simp only [Move.isHash, Bool.false_eq_true, if_false]; nlinarith)
  | other i m =>
    exact P.front pays_get fun _ => P.front (n _) fun _ => P.mono _ _ _ _ (pays_signs h2 _ _)
      (by simp only [Move.isHash, Bool.false_eq_true, if_false]; nlinarith)
theorem front_calls (N0 : 0 < G.N) {𝒜 : Adversary G I K w} {q qS : ℕ} (hq : a = 0 ∨ ∀ i, (𝒜 i).Calls Move.isHash q)
    (hs : ∀ i, (𝒜 i).Calls (!·.isHash) qS) (vk x s) :
    Law.Calls o ((front S strict ek own vk 𝒜 x).serve H s) (a * q + (4 * a + 2 * G.N ^ 2 * e) * qS + G.N * e) := by
  have P := graded_pays (o := o) (H := H)
  have c (y : Output G I w) : Pays o H (G.N * e) _ (certified S y) :=
    P.front pays_get fun _ => P.front (P.need _ _) fun _ => P.front (P.need _ _) fun _ => P.back
      (P.each fun _ => Graded.ite _ (pays_passes h1 bd he _ _ _) (P.mono _ _ _ _ (P.pure _) (Nat.zero_le _))) _
  rw [front, serve_seq]
  refine calls_add ?_ fun r => ?_
  · rw [serve_serve_pair]
    have k := fun y (u : Desk G I K × σ) => pays_host h1 h2 bd he S strict ek own N0 y u.1 u.2
    rcases hq with rfl | hq
    · exact Law.calls_map.2 (Law.calls_mono (serve_free (fun y u => Law.calls_map.2 (k y u)) (hs _) _) (by omega))
    · exact Law.calls_map.2 (serve_calls (fun y u => Law.calls_map.2 (k y u)) (hq _) (hs _) _)
  · rw [serve_seq]; exact calls_add (b := 0) (c _ _ _) fun _ => trivial
end
theorem calls_left {o : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls o p n) :
    Law.Calls (Sum.elim o fun _ : GIn G => false) (p.via (R' := Two V GIn.Ans) fun z => call (Sum.inl z)) n :=
  calls_via (o := o) (fun z => call (Sum.inl z)) (fun _ => And.intro le_rfl fun _ => trivial) h
theorem calls_hashed {o : Q → Bool} {k : PairKey → Bytes → Party G → Party G → Prog Q R PairKey} {n : ℕ}
    (h : ∀ s m i j, Law.Calls o (k s m i j) n) (x : Ext G K) (r : x.Ans I) : Law.Calls o (x.hashed k r) n := by
  cases x; exacts [trivial, Law.calls_map.2 (h ..), h ..]
theorem run_calls {o : Z → Bool} (f : Bool) {e' : ℕ} {hash : Bytes → Prog Z V Out} (hh : ∀ y, Law.Calls o (hash y) f.toNat)
    {e : (x : Ext G K) → Prog Z V (x.Ans I)} (h2 : ∀ x, Law.Calls o (e x) e') (bd : Bounded I K qI) (he : f.toNat * qI ≤ e')
    (N0 : 0 < G.N) (S : Strings G K) (strict ek own vk) {𝒜 : Adversary G I K w} {q qS : ℕ}
    (hq : f.toNat = 0 ∨ ∀ i, (𝒜 i).Calls Move.isHash q) (hs : ∀ i, (𝒜 i).Calls (!·.isHash) qS) (out : Many G w × Prop × Desk G I K → Prop → Mem G → α) :
    Law.Calls o (run hash e (front S strict ek own vk 𝒜) out)
      (f.toNat * q + (4 * f.toNat + 2 * G.N ^ 2 * e') * qS + G.N * e' + 7 * f.toNat * w) := by
  have low {β} {p : Prog (Bytes ⊕ GIn G) (Low G) β} {n} {l : (x : Bytes ⊕ GIn G) → Prog (Z ⊕ GIn G) (Two V GIn.Ans) (Low G x)}
      (l1 : ∀ y, l (.inl y) = (hash y).via fun z => call (Sum.inl z)) (l2 : ∀ x, l (.inr x) = call (Sum.inr x))
      (h : Law.Calls (onH' f) p n) : Law.Calls (Sum.elim o fun _ => false) (p.via l) n :=
    calls_via (o := onH' f) l (fun | .inl y => l1 y ▸ calls_left (hh y) | .inr x => l2 x ▸ And.intro le_rfl fun _ => trivial) h
  refine aside_calls _ (Law.calls_mono (calls_add (calls_sample _) fun a => calls_add
    (front_calls (a := f.toNat) (fun x s => low (fun _ => rfl) (fun _ => rfl) (Law.calls_mono ((real_parts f a.2).step a.1 a.2 x s) le_rfl))
      (fun x s => Law.calls_map.2 (calls_add (b := 0) (calls_left (h2 x)) 
        (calls_hashed (fun _ _ _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) x))) bd he S strict ek own N0 hq hs vk a _) fun _ =>
    calls_add (b := 0) (low (fun _ => rfl) (fun _ => rfl) (reading_all (real_parts f a.2) _ _ _ _ _)) fun _ => trivial) (by omega))
theorem keyed_calls (bd : Bounded I K qI) (sk dk) (x : Ext G K) : (keyed (I := I) sk dk x).Calls (fun _ => true) qI := by
  cases x; exacts [bd.2.1 _ _, bd.2.2.2.2.1 _, (bd.2.2.2.2.2 _ _).1]
section
variable {X : Type} {Y : X → Type}
theorem on_left {p : P α} {n : ℕ} (h : p.Calls (fun _ => true) n) :
    Law.Calls Sum.isLeft (p.via (R' := Two (fun _ => Out) Y) fun y => call (Sum.inl y)) n :=
  calls_via (o := fun _ => true) (fun y => call (Sum.inl y)) (fun _ => And.intro le_rfl fun _ => trivial) h.law
theorem on_right (p : P α) (n : ℕ) : Law.Calls Sum.isRight (p.via (R' := Two (fun _ => Out) Y) fun y => call (Sum.inl y)) n :=
  calls_via (o := fun _ => false) (fun y => call (Sum.inl y)) (fun _ => And.intro le_rfl fun _ => trivial) (Prog.Calls.none p n).law
end
theorem calls : Calls := by
  refine fun G w q qS qD v => ⟨fun ℬ hq hs τ a t => ⟨aside_calls _ (play_all (solo_parts _ _).guard (solo_parts _ _) le_rfl hq hs _ _ _),
    aside_calls _ (Law.calls_mono (calls_add (calls_sample _) fun _ =>
      play_all (real_parts true _) (real_parts true _) (by omega) hq hs _ _ _) (by omega))⟩, ?_⟩
  intro I _ K S qI 𝒜 N0 bd hq mv m n
  have l1 : G.N ≤ G.N ^ 2 := Nat.le_self_pow two_ne_zero _
  have l2 := Nat.mul_le_mul_right qI l1
  have one {X : Type} {Y : X → Type} (o : Bytes ⊕ X → Bool) (z) (k) (h : (o z).toNat ≤ k) :
      Law.Calls (R := Two (fun _ => Out) Y) o (call z) k := ⟨h, fun _ => trivial⟩
  have hm : G.N * qI + (G.N * qI + (0 + (true.toNat * q + (4 * true.toNat + 2 * G.N ^ 2 * qI) * qS + G.N * qI + 7 * true.toNat * w))) ≤ m := by
    simp only [m, Bool.toNat_true]; nlinarith
  have hn : 0 + (0 + (0 + (false.toNat * q + (4 * false.toNat + 2 * G.N ^ 2 * 1) * qS + G.N * 1 + 7 * false.toNat * w))) ≤ n := by
    simp only [n, Bool.toNat_false]; nlinarith
  have hs i := (mv i).1
  refine ⟨fun p pk => ⟨?_, ?_⟩, fun x ch => ⟨?_, ?_⟩⟩
  · refine Law.calls_mono (calls_add (on_left (.each fun _ => bd.1)) fun _ => calls_add (on_left (.each fun _ => bd.2.2.2.1)) fun _ =>
      calls_add (calls_sample _) fun _ => run_calls true (fun _ => one _ _ _ le_rfl) (fun y => ?_) bd (by simp) N0 S _ _ _ _ (.inr hq) hs _) hm
    cases y with
    | sign i u => dsimp only; split_ifs; exacts [one _ _ _ (Nat.zero_le _), on_left (keyed_calls bd _ _ _)]
    | _ => exact on_left (keyed_calls bd _ _ _)
  · refine Law.calls_mono (calls_add (on_right _ 0) fun _ => calls_add (on_right _ 0) fun _ =>
      calls_add (calls_sample _) fun _ => run_calls false (fun _ => one _ _ _ le_rfl) (fun y => ?_) bd (by simp) N0 S _ _ _ _ (.inr hq) hs _) hn
    cases y with
    | sign i u => dsimp only; split_ifs; exacts [one _ _ _ le_rfl, on_right _ _]
    | _ => exact on_right _ _
  · refine Law.calls_mono (calls_add (on_left (.each fun _ => bd.1)) fun _ => calls_add (on_left (.each fun _ => bd.2.2.2.1)) fun _ =>
      calls_add (calls_sample _) fun _ => run_calls true (fun _ => one _ _ _ le_rfl) (fun y => ?_) bd (by simp) N0 S _ _ _ _ (.inr hq) hs _) hm
    cases y with
    | sign i u => exact on_left (keyed_calls bd _ _ _)
    | encaps n i j k => dsimp only; split_ifs; exacts [trivial, Law.calls_map.2 (on_left (keyed_calls bd _ _ _)), Law.calls_map.2 (on_left (keyed_calls bd _ _ _))]
    | decaps n i j c => dsimp only; split_ifs; exacts [Law.calls_map.2 (one _ _ _ (Nat.zero_le _)), on_left (keyed_calls bd _ _ _)]
  · refine Law.calls_mono (calls_add (on_right _ 0) fun _ => calls_add (on_right _ 0) fun _ =>
      calls_add (calls_sample _) fun _ => run_calls false (fun _ => one _ _ _ le_rfl) (fun y => ?_) bd (by simp) N0 S _ _ _ _ (.inr hq) hs _) hn
    cases y with
    | sign i u => exact on_right _ _
    | encaps n i j k => dsimp only; split_ifs; exacts [trivial, Law.calls_map.2 (on_right _ _), Law.calls_map.2 (on_right _ _)]
    | decaps n i j c => dsimp only; split_ifs; exacts [Law.calls_map.2 (one _ _ _ le_rfl), on_right _ _]
theorem ownCalls : OwnCalls := by
  intro G I _ K S qI w qS qD v 𝒜 N0 bd mv n
  have l1 : G.N ≤ G.N ^ 2 := Nat.le_self_pow two_ne_zero _
  have one {X : Type} {Y : X → Type} (o : Bytes ⊕ X → Bool) (z) (k) (h : (o z).toNat ≤ k) :
      Law.Calls (R := Two (fun _ => Out) Y) o (call z) k := ⟨h, fun _ => trivial⟩
  have hn : 0 + (0 + (0 + (false.toNat * 0 + (4 * false.toNat + 2 * G.N ^ 2 * 1) * qS + G.N * 1 + 7 * false.toNat * w))) ≤ n := by
    simp only [n, Bool.toNat_false]; nlinarith
  have hs i := (mv i).1
  refine ⟨fun p pk => ?_, fun x ch => ?_⟩
  · refine Law.calls_mono (calls_add (on_right _ 0) fun _ => calls_add (on_right _ 0) fun _ => calls_add (calls_sample _) fun _ =>
      run_calls false (fun _ => one _ _ _ le_rfl) (fun y => ?_) bd (by simp) N0 S _ _ _ _ (.inl rfl) hs _) hn
    cases y with
    | sign i u => dsimp only; split_ifs; exacts [one _ _ _ le_rfl, on_right _ _]
    | _ => exact on_right _ _
  · refine Law.calls_mono (calls_add (on_right _ 0) fun _ => calls_add (on_right _ 0) fun _ => calls_add (calls_sample _) fun _ =>
      run_calls false (fun _ => one _ _ _ le_rfl) (fun y => ?_) bd (by simp) N0 S _ _ _ _ (.inl rfl) hs _) hn
    cases y with
    | sign i u => exact on_right _ _
    | encaps n i j k => dsimp only; split_ifs; exacts [trivial, Law.calls_map.2 (on_right _ _), Law.calls_map.2 (on_right _ _)]
    | decaps n i j c => dsimp only; split_ifs; exacts [Law.calls_map.2 (one _ _ _ le_rfl), on_right _ _]
end Flurry.Setup
