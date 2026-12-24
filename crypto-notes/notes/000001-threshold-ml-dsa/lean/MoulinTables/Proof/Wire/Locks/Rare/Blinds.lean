import MoulinTables.Proof.Wire.Locks.Rare.Forms

/-! # A sum under a false value is uniform by a blind that is new -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (coupled_binds coupled_seq coupled_maps coupled_left)
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {B : Board R} {S : Side R} {j : p.Party} {v : View p} {J : Job R}
  {K K' : Cells R} {s : Secrets R} {U : Set (Key p)}

theorem coupled_and {α β : Type} {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') {P : α → Prop} (h : ∀ a ∈ μ.support, P a) :
    Coupled (fun a b => Rel a b ∧ P a) 1 0 μ μ' := fun F F' h1 hF => by
  rw [show mean μ F = mean μ fun a => if P a then F a else 0 from mean_congr μ fun a ha => (if_pos (h a ha)).symm]
  refine c _ F' (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b r => ?_
  split_ifs with x; exacts [hF a b ⟨r, x⟩, zero_le]
theorem unif_line {F : Type} [Field F] [Fintype F] (a : F) {w : F} (hw : w ≠ 0) : (unif F).map (fun b => a + b * w) = unif F :=
  unif_map_equiv ((Equiv.mulRight₀ w hw).trans (Equiv.addLeft a))
theorem unif_plane {F : Type} [Field F] [Fintype F] (a : F) {e : F × F} (he : e ≠ 0) :
    (unif (F × F)).map (fun b => a + b.1 * e.1 + b.2 * e.2) = unif F := ext_mean fun φ => by
  rw [mean_map, mean_unif_prod]
  by_cases h : e.2 = 0
  · have h₁ : e.1 ≠ 0 := fun c => he (Prod.ext c h)
    simp only [h, mul_zero, add_zero, mean_const]
    rw [← mean_map (f := fun b => a + b * e.1), unif_line a h₁]
  · have (x : F) : mean (unif F) (fun b => φ (a + x * e.1 + b * e.2)) = mean (unif F) φ := by
      rw [← mean_map (f := fun b => a + x * e.1 + b * e.2), unif_line _ h]
    simp only [this, mean_const]

/-! ## What each call keeps -/
theorem Complete.note {l : Label p} {M : Notes R} {w : View p} {I : Job R} (c : Complete C B w I) (a : B.Allows C (.send j l J))
    (hM : M.who = update B.who l (insert j (B.who l))) : Complete C (B.note M j l J) w I := by
  have e : (B.note M j l J).jobs = update B.jobs l (some J) ∧ (B.note M j l J).who = M.who := by cases l <;> exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [e.1]
    by_cases x : Label.step w = l
    · subst x; rw [update_self]; rcases a.2.2.1 with y | y <;> rw [c.1] at y
      · cases y
      · exact y.symm
    · rw [update_of_ne x, c.1]
  · rw [e.2, hM]
    by_cases x : Label.step w = l
    · subst x; rw [update_self]; exact c.2.trans (subset_insert _ _)
    · rw [update_of_ne x]; exact c.2
theorem rest_post (h : Inv C B S.opened) (a : B.Allows C (.send j (.step v) J)) {r} (hr : r ∈ (lawWith (ro (Cell.law R)) (rest C C' B j v J S s) K).support) :
    Inv C r.1.2.1 r.1.2.2.opened ∧ r.1.2.2.opened = after C B S.opened j J (.step v) ∧ r.1.2.2.log = S.log ∧ (∀ c, ¬ IsSpot c → r.2 c = K c) ∧
    (∀ w I, Complete C B w I → Complete C r.1.2.1 w I) ∧ (Last C B j v → Complete C r.1.2.1 v J) := by
  rw [rest, lawWith_map] at hr
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨e₁, e₂, e₃⟩ := plain_serve (plain_core s j v J B.toNotes) S K x hx
  have w := serve_leaves (who_core s j v J B.toNotes) S K x hx
  exact ⟨e₁ ▸ h.send a w, by rw [← e₁], e₂, e₃, fun _ _ c => c.note a w, fun c => last_complete c w⟩
variable (C C') in
/-- A call that is no later request, as code that reads streams and open keys alone. -/
structure Other (B : Board R) (S : Side R) {α : Type} (q : Code R (α × Board R × Side R)) : Prop where
  post : ∀ K, ∀ r ∈ (lawWith (ro (Cell.law R)) q K).support, Inv C r.1.2.1 r.1.2.2.opened ∧ Grows S r.1.2.2 ∧
    (∀ c, ¬ Seen S.opened c → r.2 c = K c) ∧ ∀ w I, Complete C B w I → Complete C r.1.2.1 w I
  couple : ∀ K K', (∀ c, Seen S.opened c → K c = K' c) → Coupled (fun r r' => r.1 = r'.1 ∧ (∀ c, Seen S.opened c → r.2 c = r'.2 c) ∧
    ∀ c, ¬ Seen S.opened c → r.2 c = K c ∧ r'.2 c = K' c) 1 0 (lawWith (ro (Cell.law R)) q K) (lawWith (ro (Cell.law R)) q K')
theorem Other.of_reads {α β : Type} (h : Inv C B S.opened) {q : Code R (β × Side R)} (f : β → α) (r : Reads (Seen S.opened) q)
    (l : Leaves (fun r => Grows S r.2) q) : Other C B S ((fun r => (f r.1, B, r.2)) <$> q) := by
  refine ⟨fun K x hx => ?_, fun K K' e => reads_couple (r.map _) e⟩
  have o := fun c => reads_off (z := c) (r.map _) hx
  rw [lawWith_map] at hx
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  have g := run_leaves l K y hy
  exact ⟨g.1 ▸ h, g, o, fun _ _ c => c⟩
theorem Other.pure {α : Type} (h : Inv C B S.opened) (a : α) : Other C B S (pure (a, B, S)) :=
  .of_reads h (q := Pure.pure (a, S)) id trivial ⟨rfl, .inl rfl⟩
theorem Other.send {l} (h : Inv C B S.opened) (a : B.Allows C (.send j l J)) (hl : ∀ v, l ≠ .step v) : Other C B S (full C C' (.send j l J) (B, S)) := by
  rw [full_send a, lockSend_plain hl]
  have pl := plain_fake (C := C) (C' := C') 0 J.setting (J.notes C B.toNotes l) j l
  refine ⟨fun K x hx => ?_, fun K K' e => ?_⟩
  · rw [lawWith_map] at hx
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    obtain ⟨e₁, e₂, e₃⟩ := plain_serve pl S K y hy
    have w := serve_leaves (who_fake 0 _ _ j l) S K y hy
    rw [notes_who] at w
    have i := h.send a w
    have e : after C B S.opened j J l = S.opened := by cases l <;> first | rfl | exact absurd rfl (hl _)
    exact ⟨by rw [e, ← e₁] at i; exact i, ⟨e₁, .inl e₂⟩, fun c hc => e₃ c fun x => hc (.inl x), fun _ _ c => c.note a w⟩
  · rw [lawWith_map, lawWith_map]
    refine Coupled.map ((plain_couple pl S fun c hc => e c (.inl hc)).mono (fun r r' c => ⟨by rw [c.1], fun z hz => ?_, fun z hz => c.2.2 z fun x => hz (.inl x)⟩)
      le_rfl le_rfl)
    by_cases x : IsSpot z
    · exact c.2.1 z x
    · exact ((c.2.2 z x).1.trans (e z hz)).trans (c.2.2 z x).2.symm
/-- Each call is a later request, or it runs alike in all modes. -/
theorem lean_cases (h : Inv C B S.opened) (x : Post R) :
    (∃ j v J, ∃ e : x = .send j (.step v) J, B.Allows C (.send j (.step v) J) ∧ ∀ mode, lean C C' mode (.send j (.step v) J) (B, S) =
      secretsBy C C' B j v J mode (after C B S.opened j J (.step v)) >>= rest C C' B j v J S) ∨
    ∃ q, Other C B S q ∧ (counted x = false → ∀ K, ∀ r ∈ (lawWith (ro (Cell.law R)) q K).support, r.1.2.2.log = S.log) ∧
      ∀ mode, lean C C' mode x (B, S) = q := by
  by_cases a : B.Allows C x
  swap
  · exact .inr ⟨_, .pure h x.refuse, fun _ K r hr => by cases mem_lawWith_pure.1 hr; rfl, fun _ => (if_neg fun c => a c.2).trans (full_refuse a)⟩
  cases x with
  | hash z =>
    refine .inr ⟨full C C' (.hash z) (B, S), ?_, nofun, fun _ => if_pos ⟨h, a⟩⟩
    rcases e : B.set z with _ | y
    · rw [full_hash e]; exact .of_reads h id (hash_reads z S).1 (hash_reads z S).2
    · rw [full_set e]; exact .pure h y
  | «show» j v i k =>
    by_cases n : j ∈ C'
    · exact .inr ⟨_, .pure h _, nofun, fun _ => (if_pos ⟨h, a⟩).trans (if_pos n)⟩
    · refine .inr ⟨full C C' (.show j v i k) (B, S), ?_, nofun, fun _ => (if_pos ⟨h, a⟩).trans (if_neg n)⟩
      rw [full_test a n]; exact .of_reads h (fun t : Prop => t ∧ _) (test_reads ..).1 (test_reads ..).2
  | send j l J =>
    by_cases hl : ∀ v, l ≠ .step v
    · refine .inr ⟨full C C' (.send j l J) (B, S), .send h a hl, fun _ K r hr => ?_, fun _ => ?_⟩
      · rw [full_send a, lockSend_plain hl, lawWith_map] at hr
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact (plain_serve (plain_fake 0 _ _ j l) S K y hy).2.1
      · cases l <;> first | exact if_pos ⟨h, a⟩ | exact absurd rfl (hl _)
    · push Not at hl
      obtain ⟨v, rfl⟩ := hl
      exact .inl ⟨j, v, J, rfl, a, fun _ => if_pos ⟨h, a⟩⟩

end MoulinTables.Wire.Locks
