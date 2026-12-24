import RobustTables.Proof.Luck.Late

/-! # A batch does not raise the chance of a late call -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
namespace Late
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {Z : X.Cheats} {g : X.Fixed} {H : Bytes → Out} {ν : Shares → PMF Pair}

theorem touches_locks {x : Bytes ⊕ X.Order} {b : Name} (h : Touches x .locks b) : ∃ S, x = .inr (.round S (.lock b)) := by
  rcases x with x | x
  · exact h.elim
  · cases x with
    | round S r =>
      cases r with
      | lock b' => exact ⟨S, by rw [show b = b' from h]⟩
      | _ => exact h.elim
    | _ => exact h.elim
/-- The cheaters have called each leaf and root of theirs that the table holds for the batch. -/
def Known (C : Finset p.Party) (b : Name) (σ : St Z) : Prop := ∀ z, Mine C z → home z = b → σ.2.2 (fore z) ≠ none → σ.1.asked z ≠ none
theorem Known.beside {b : Name} {D : Act → Name → Prop} {σ σ' : St Z} (h : Known C b σ) (hb : Beside C D σ σ') (hD : ¬ D .forms b) : Known C b σ' :=
  fun z hz e n => (hb.known z hz (e ▸ hD) n).elim (fun n' => hb.heard z (h z hz e n')) id
/-- Any code, against the roots that stood at its start. -/
theorem run_le (hL : LateFalls) (fine : X.Fine C C' ε) (h' : ℕ) {α : Type} (c : X.Office α) (σ : St Z) (hσ : Fit C key σ) :
    mean (lawWith (onOrder C C' Q key Z (ahead H ν g)) c σ) (fun r => lateCost C h' σ.1.roots r.2.2.2) ≤ lateCost C h' σ.1.roots σ.2.2 := by
  obtain ⟨N, s, T⟩ := σ
  rw [mean_onOrder, mean_onMove]
  exact hL p X ε C g H ν h' N.roots _ _ T fine.ok hσ.stood
/-- One order, if the batch that it locks has no call that the cheaters did not make. -/
theorem order_le (hL : LateFalls) (hF : Frames) (fine : X.Fine C C' ε) (h' : ℕ) (x : Bytes ⊕ X.Order) (σ : St Z) (hσ : Fit C key σ)
    (hk : ∀ b, Touches x .locks b → Known C b σ) :
    mean (onOrder C C' Q key Z (ahead H ν g) x σ) (fun r => lateCost C h' r.2.1.roots r.2.2.2) ≤ lateCost C h' σ.1.roots σ.2.2 := by
  have e := run_le (Q := Q) (g := g) (H := H) (ν := ν) hL fine h' (call x) σ hσ
  rw [lawWith_call] at e
  refine (mean_mono _ fun r hr => ?_).trans e
  obtain ⟨-, hb, -, hs⟩ := hF p X C C' Q ε key Z g H ν fine x σ hσ r hr
  unfold lateCost
  split
  · exact le_rfl
  refine add_le_add_left (ind_mono fun ⟨b, j, hj, hl⟩ => ?_) _
  by_cases ht : Touches x .locks b
  · obtain ⟨S, rfl⟩ := touches_locks ht
    have k : Known C b r.2 := (hk b ht).beside hb id
    rw [hs S b rfl] at hl
    rcases hl with ⟨l, v, -, h2, h3⟩ | ⟨l, a, d, s, m, -, h2, h3, h4⟩
    · exact absurd h3 (k (.root b j l) hj rfl (by rw [h2]; simp))
    · exact absurd h4 (k (.leaf a j s m) hj (batch_of_leaves fine.ok (List.of_mem_zip h2).1) (by rw [h3]; simp))
  · rw [hb.roots b ht] at hl
    exact ⟨b, j, hj, hl⟩
/-- Code whose orders all keep an invariant under which they may lock. -/
theorem only_le (hL : LateFalls) (hF : Frames) (fine : X.Fine C C' ε) (h' : ℕ) {ok : Bytes ⊕ X.Order → Prop} {I : St Z → Prop}
    (hI : ∀ x σ σ', ok x → I σ → Beside C (Touches x) σ σ' → I σ') (hk : ∀ x σ, ok x → I σ → ∀ b, Touches x .locks b → Known C b σ)
    {α : Type} {c : X.Office α} (hc : Only ok c) {σ : St Z} (hσ : Fit C key σ) (h0 : I σ) :
    mean (lawWith (onOrder C C' Q key Z (ahead H ν g)) c σ) (fun r => lateCost C h' r.2.1.roots r.2.2.2) ≤ lateCost C h' σ.1.roots σ.2.2 := by
  have yes {x : Bytes ⊕ X.Order} (h : (decide (¬ ok x)).toNat ≤ 0) : ok x := by
    by_contra n; simp [n] at h
  have := mean_lawWith_le_calls (h := onOrder C C' Q key Z (ahead H ν g)) (Ψ := fun σ : St Z => lateCost C h' σ.1.roots σ.2.2) (δ := 0)
    (Inv := fun n σ => n = 0 ∧ Fit C key σ ∧ I σ) (c := fun x => decide (¬ ok x)) (o := fun x => decide (¬ ok x))
    (fun x σ n hn ⟨e, f, i⟩ r hr => by
      subst e
      obtain ⟨f', hb, -⟩ := hF p X C C' Q ε key Z g H ν fine x σ f r hr
      exact ⟨Nat.zero_sub _, f', hI x σ r.2 (yes hn) i hb⟩)
    (fun x σ n hn ⟨e, f, i⟩ => by
      subst e
      exact (order_le hL hF fine h' x σ f (hk x σ (yes hn) i)).trans le_self_add)
    hc.law hc.law ⟨rfl, hσ, h0⟩
  simpa using this
variable (C C' Q key g H ν) in
/-- From the state, the code does not raise the mean and keeps the facts. -/
def Falls (h' : ℕ) {α : Type} (c : X.Work α) (σ : St Z) : Prop :=
  mean (lawWith (onOrder C C' Q key Z (ahead H ν g)) c.run σ) (fun r => lateCost C h' r.2.1.roots r.2.2.2) ≤ lateCost C h' σ.1.roots σ.2.2 ∧
    ∀ r ∈ (lawWith (onOrder C C' Q key Z (ahead H ν g)) c.run σ).support, Fit C key r.2
theorem Falls.bind {h' : ℕ} {α β : Type} {c : X.Work α} {f : α → X.Work β} {σ : St Z} (h : Falls C C' Q key g H ν h' c σ)
    (hf : ∀ a (σ : St Z), Fit C key σ → Falls C C' Q key g H ν h' (f a) σ) : Falls C C' Q key g H ν h' (c >>= f) σ := by
  unfold Falls
  rw [ExceptT.run_bind]
  refine ⟨?_, fun r hr => ?_⟩
  · rw [mean_lawWith_seq]
    refine (mean_mono _ fun r hr => ?_).trans h.1
    obtain ⟨a | a, σ'⟩ := r
    · exact (mean_lawWith_pure ..).le
    · exact (hf a σ' (h.2 _ hr)).1
  · obtain ⟨⟨a | a, σ'⟩, hx, hr⟩ := mem_lawWith_seq.1 hr
    · rw [mem_lawWith_pure.1 hr]; exact h.2 _ hx
    · exact (hf a σ' (h.2 _ hx)).2 r hr
theorem falls_of_only (hL : LateFalls) (hF : Frames) (hR : FramesRun) (fine : X.Fine C C' ε) (h' : ℕ) {D : Act → Name → Prop} (hD : ∀ b, ¬ D .locks b)
    {α : Type} {c : X.Work α} (hc : Only (fun x => ∀ a b, Touches x a b → D a b) c.run) (σ : St Z) (hσ : Fit C key σ) :
    Falls C C' Q key g H ν h' c σ :=
  ⟨only_le (I := fun _ => True) hL hF fine h' (fun _ _ _ _ _ _ => trivial) (fun _ _ o _ b t => (hD b (o _ b t)).elim) hc hσ trivial,
    fun r hr => (hR p X C C' Q ε key Z g H ν fine _ c.run D σ hc hσ r hr).1⟩
end Late
open Late

theorem lateBatch_of (hL : LateFalls) (hF : Frames) (hR : FramesRun) (hA : Apart) (hS : Split) : LateBatch :=
  fun p X C C' Q ε key Z g H ν fine B b size σ h' hσ hb => by
  rw [hS]
  have part := fun K => (hA p X ε fine.ok).2 b K
  have draw {β : Type} (l : PMF β) (σ : St Z) (hσ : Fit C key σ) : Falls C C' Q key g H ν h' (does (sample l)) σ :=
    falls_of_only (D := fun _ _ => False) (c := does (sample l)) hL hF hR fine h' (fun _ => id) (fun _ => trivial) σ hσ
  refine (Falls.bind (C' := C') (Q := Q) (g := g) (H := H) (ν := ν) (h' := h') ⟨?_, fun r hr => ?_⟩ fun r σ f => (draw _ σ f).bind fun K σ f =>
    (falls_of_only hL hF hR fine h' (fun _ h => by simp at h) (part K).2.2.1 σ f).bind fun o σ f => (draw _ σ f).bind fun s σ f =>
      (falls_of_only hL hF hR fine h' (fun _ => id) ((part K).2.2.2.1 r.1 o s) σ f).bind fun _ σ f =>
        falls_of_only hL hF hR fine h' (fun _ h => by simp at h) ((part K).2.2.2.2 key.1.2 r.2 o) σ f).1
  · refine only_le (I := Known C b) hL hF fine h' (fun x σ σ' o i hb => i.beside hb fun t => by simpa using (o _ _ t).1)
      (fun x σ o i b' t => (o _ _ t).2 ▸ i) (part ∅).2.1 hσ.toFit fun z hz e => hσ.known z hz (e ▸ hb)
  · exact (hR p X C C' Q ε key Z g H ν fine _ _ _ σ (part ∅).2.1 hσ.toFit r hr).1

end RobustTables.Luck
