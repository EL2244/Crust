import Gyre.Async.Quantum.Proof.Rule.ScanRun
open Common Common.Ahead
noncomputable section
namespace Gyre.Async.Ahead
open Classical Function
open scoped ENNReal
variable {X Q σ α : Type} {Y : X → Type} {R : Q → Type} {ν : (x : X) → PMF (Y x)}
variable {D : Scan X Y Q R σ} {o : Q → Bool} {L : List X} {w n : ℕ}

theorem calls_of_resolves {c : Q → Bool} {p : Prog Q R α} : ∀ {p' m}, Join.Resolves p p' → Law.Calls c p m → Law.Calls c p' m := by
  induction p with
  | ret a => rintro _ _ rfl _; trivial
  | draw q k ih => exact fun ⟨b, hb, h⟩ hc => ih b h (hc b hb)
  | ask x k ih => rintro _ _ ⟨k', rfl, h⟩ hc; exact ⟨hc.1, fun r => ih r (h r) (hc.2 r)⟩
theorem mean_ne_top {β : Type} (p : PMF β) {g : β → ℝ≥0∞} (h : ∀ b, g b ≤ 1) : mean p g ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun b _ => h b)
namespace Scan
theorem flag_le {ε : ℝ≥0∞} (hD : D.Good ν o w ε) (hL : D.Sorted L) (ρ) {a : Prog Q R α} (ha : Law.Calls (fun c => !o c) a n)
    {s : σ} (hs : D.Ok (fun _ => True) s) : mean (D.pairs ν ρ L)
      (fun t => val (D.host o L false) (fun _ z => ind (D.flag L z)) a (t, s, [])) ≤ (n * w : ℕ) * ε := by
  have := Join.le_const_of_pure (h := fun x z => PMF.pure (D.host o L false x z)) (g := fun _ z => ind (D.flag L z))
    (fun _ _ => ind_le_one _) ((D.pairs ν ρ L).map fun t => ((), t, s, [])) (fun _ => a) ((n * w : ℕ) * ε) fun p hp => by
      choose r s' l' h1 h2 using fun G => ends (L := L) hD G (p ()) (hp ()).plain s []
      rw [mean_map]
      exact (mean_congr _ fun t _ => h1 t.2 t.1 _).trans_le
        (named_le hD hL l' fun G => h2 G n (calls_of_resolves (hp ()) ha) hs)
  rwa [mean_map] at this
theorem name_le {ε : ℝ≥0∞} (hD : D.Good ν o w ε) (hL : D.Sorted L) (ρ) (P : Prog Q R (Option Q)) (hP : P.Plain) (s : σ) :
    mean (D.pairs ν ρ L) (fun t => val (D.host o L false) (fun r z => ind (∃ y ∈ r, o y ∧ D.hit L z y)) P (t, s, [])) ≤ ε := by
  choose r s' l' h1 _ using fun G => ends (L := L) hD G P hP s []
  refine le_trans (mean_mono _ fun t _ => (h1 t.2 t.1 _).trans_le (ind_mono ?_))
    ((named_le (ρ := ρ) (m := 1) hD hL (fun G => ((r G).bind (D.point · (s' G))).toList)
      fun _ => Option.length_toList_le).trans_eq (by simp))
  rintro ⟨y, hy, -, z, hz, hr⟩
  exact ⟨z, Option.mem_toList.2 (Option.bind_eq_some_iff.2 ⟨y, hy, hz⟩), hr⟩
theorem found_sorted {ε x e : ℝ} (hε : 0 ≤ ε) (hD : D.Good ν o w (.ofReal ε)) (hL : D.Sorted L) (ρ) {a : Prog Q R α}
    {β : Q → Q} (hβ : ∀ c s, D.point (β c) s = D.point c s) (hR : RuleOn β o a ε x e)
    (ha : Law.Calls (fun c => !o c) a n) {s : σ} (hs : D.Ok (fun _ => False) s) (hS : ∀ τ, (∀ y ∉ L, τ y = ρ y) → D.Along o L τ a s) :
    Near (mean (anew ν ρ L) fun τ => val (D.h τ) (fun _ s => ind (D.E τ s)) a s).toReal (n * w * ε) x e := by
  have h := hR _ ((D.pairs ν ρ L).map fun t => (t, s, [])) (D.host o L) (D.hit L) (fun _ z => D.flag L z)
    (host_pair hD hL) (fun z y => by rw [hit, hit, hβ]) fun P hP => by rw [mean_map]; exact name_le hD hL ρ P hP s
  rw [mean_map, mean_map] at h
  refine le_trans (Real.sqrt_le_sqrt ?_) (h.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left ?_ _)) _))
  · rw [← pairs_fst (D := D)]
    refine ENNReal.toReal_mono (mean_ne_top _ fun _ => Join.value_le_one (fun _ _ => ind_le_one _) _ _)
      (mean_mono _ fun t ht => ?_)
    obtain ⟨h1, h2⟩ := pairs_support hD hL ht
    exact real_le hD hL h2 a s [] (hS _ h1) (hD.mono _ _ s hs fun _ => False.elim) fun _ hy => nomatch hy
  · refine (ENNReal.toReal_mono (by finiteness) (flag_le hD hL ρ ha (hD.mono _ _ s hs fun _ _ => trivial))).trans_eq ?_
    simp [ENNReal.toReal_ofReal hε]
theorem along_mono {ε : ℝ≥0∞} (hD : D.Good ν o w ε) {S : List X} (h : ∀ y ∈ S, D.call y → y ∈ L) (τ) (p : Prog Q R α) :
    ∀ s, D.Along o S τ p s → D.Along o L τ p s := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun s hs b hb => ih b s (hs b hb)
  | ask x k ih => exact fun s hs => ⟨fun hx y hy => h y (hs.1 hx hy) (hD.isCall τ x s hx y hy), ih _ _ hs.2⟩
theorem exists_sorted {ε : ℝ≥0∞} (hD : D.Good ν o w ε) (S : List X) :
    ∃ L, D.Sorted L ∧ L ⊆ S ∧ ∀ y ∈ S, D.call y → y ∈ L := by
  obtain ⟨r, hr⟩ := hD.rank
  let le (a b : X) : Prop := r b ≤ r a
  have : Std.Total le := ⟨fun a b => le_total (r b) (r a)⟩
  have : IsTrans X le := ⟨fun _ _ _ h h' => le_trans h' h⟩
  have hp := List.perm_insertionSort le (S.filter (D.call ·)).dedup
  have hm : ∀ y, y ∈ List.insertionSort le (S.filter (D.call ·)).dedup ↔ y ∈ S ∧ D.call y := fun y => by
    simp [hp.mem_iff]
  refine ⟨_, ⟨fun y hy => ((hm y).1 hy).2, hp.nodup_iff.2 (List.nodup_dedup _),
    fun y hy h => lt_irrefl _ (hr y ((hm y).1 hy).2 y h), ?_⟩, fun y hy => ((hm y).1 hy).1, fun y h h' => (hm y).2 ⟨h, h'⟩⟩
  exact (List.pairwise_insertionSort le _).imp_of_mem fun {x y} _ hy h h' => (hr y ((hm y).1 hy).2 x h').not_ge h
end Scan

theorem foundOn {ε x e : ℝ} {a : Prog Q R α} {s : σ} {ρ : (x : X) → Y x} {S : List X} {β : Q → Q}
    (hβ : ∀ c s, D.point (β c) s = D.point c s) (hε : 0 ≤ ε) (hD : D.Good ν o w (.ofReal ε)) (hR : RuleOn β o a ε x e)
    (ha : Law.Calls (fun c => !o c) a n) (hs : D.Ok (fun _ => False) s)
    (hS : ∀ τ, (∀ y ∉ S, τ y = ρ y) → D.Along o S τ a s) :
    Near (mean (anew ν ρ S) fun τ => val (D.h τ) (fun _ s => ind (D.E τ s)) a s).toReal (n * w * ε) x e := by
  obtain ⟨L, hL, h1, h2⟩ := Scan.exists_sorted hD S
  have key : ∀ ρ' ∈ (anew ν ρ S).support, _ := fun ρ' hρ => Scan.found_sorted hε hD hL ρ' hβ hR ha hs fun τ hτ =>
    Scan.along_mono hD h2 τ a s (hS τ fun y hy => (hτ y fun k => hy (h1 k)).trans (anew_off hρ hy))
  obtain ⟨ρ₀, h0⟩ := (anew ν ρ S).support_nonempty
  have hc : 0 ≤ √(n * w * ε + e) + x := (Real.sqrt_nonneg _).trans (key ρ₀ h0)
  rw [anew_twice ρ h1]
  refine Real.sqrt_le_iff.2 ⟨hc, ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) (mean_le _ fun ρ' hρ => ?_)⟩
  rw [← ENNReal.ofReal_toReal (mean_ne_top _ fun _ => Join.value_le_one (fun _ _ => ind_le_one _) _ _)]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.1 (key ρ' hρ)).2
theorem found : Found := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hε hD hR =>
  foundOn (β := id) (fun _ _ => rfl) hε hD fun σ ν h hit out hp _ => hR σ ν h hit out hp
theorem found_stems : FoundOn := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => foundOn
end Gyre.Async.Ahead
