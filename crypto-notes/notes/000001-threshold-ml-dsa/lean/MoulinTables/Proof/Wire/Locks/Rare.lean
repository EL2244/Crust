import MoulinTables.Proof.Wire.Locks.Rare.Blinds

/-! # The chance that a guess at a key is true -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (coupled_binds coupled_seq coupled_maps coupled_left)
open MoulinCores.Wire.Locks (Reads blur_test lazy_or lazy_congr)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {B : Board R} {S : Side R} {j : p.Party} {v : View p} {J : Job R}
  {K K' : Cells R} {U : Set (Key p)}

variable (C') in
/-- The blinds of parties outside `C⁺`. -/
def Hidden : Cell p → Prop | .blind _ l | .shade _ l => l ∉ C' | _ => False
/-- The view reads this blind when it is complete. -/
def Needs (v : View p) : Cell p → Prop
  | .blind n l => n = v.list.coin ∧ l ∈ v.list.signers ∧ sent v = 0 ∧ 0 < done v
  | .shade κ l => l ∈ v.list.signers ∧ ∃ i, Released v i ∧ (position v i).kit = κ
  | _ => False
variable (C) in
def Used (B : Board R) (c : Cell p) : Prop := ∃ w I, Complete C B w I ∧ Needs w c
variable (C') in
def Agree (K K' : Cells R) : Prop := ∀ c, ¬ Hidden C' c → K c = K' c
theorem not_hidden {c : Cell p} (h : Seen U c) : ¬ Hidden C' c := by
  rcases h with h | ⟨k, -, rfl⟩
  · cases c <;> first | exact h.elim | exact id
  · exact id
/-- A blind that the last message needs was not needed before. -/
theorem not_used (F : Fine (R := R) C C' ε) (h : Inv C B U) (a : B.Allows C (.send j (.step v) J)) (c : Last C B j v) {x : Cell p}
    (hx : Hidden C' x) (n : Needs v x) : ¬ Used C B x := by
  rintro ⟨w, I, cw, nw⟩
  have at' {l} (hl : l ∈ v.list.signers) (hC : l ∉ C') : At C B l v J := by
    by_cases e : l = j
    · exact e ▸ .inr a
    have m := c (mem_erase.2 ⟨e, mem_sdiff.2 ⟨hl, fun x => hC (F.sub x)⟩⟩)
    obtain ⟨J', -, y⟩ := h.at m
    rcases a.2.2.1 with z | z
    · rw [y] at z; cases z
    · exact .inl ⟨m, z⟩
  have : v = w := by
    cases x with
    | blind m l => exact h.first (at' n.2.1 hx) (cw.2 (mem_sdiff.2 ⟨nw.2.1, fun x => hx (F.sub x)⟩)) (n.1.symm.trans nw.1) n.2.2 nw.2.2
    | shade κ l =>
      obtain ⟨i, r, e⟩ := n.2; obtain ⟨i', r', e'⟩ := nw.2
      exact (h.released (at' n.1 hx) (cw.2 (mem_sdiff.2 ⟨nw.1, fun x => hx (F.sub x)⟩)) r r' (e.trans e'.symm)).1
    | _ => exact hx.elim
  exact not_complete a (h.formed a).2 (this ▸ cw)

/-- A new blind on the left, a uniform value on the right. -/
theorem couple_new {x : Cell p} {W : Type} [Fintype W] [Nonempty W] (hx : Hidden C' x) (e : Agree C' K K') (n : K x = none) (f : x.Val R → W)
    (u : (Cell.law R x).map f = unif W) : Coupled (fun r r' => r.1 = r'.1 ∧ Agree C' r.2 r'.2 ∧ ∀ y, y ≠ x → r.2 y = K y) 1 0
      (lawWith (ro (Cell.law R)) (cell x >>= fun b => pure (f b)) K) (lawWith (ro (Cell.law R)) (sample (unif W)) K') := by
  rw [lawWith_seq, cell_run, ro_none _ n, lawWith_sample, ← u, PMF.map_comp, PMF.bind_map]
  refine coupled_binds _ fun b _ => Coupled.pure ⟨rfl, fun y hy => ?_, fun y hy => update_of_ne hy ..⟩
  exact (update_of_ne (fun c : y = x => hy (c ▸ hx)) ..).trans (e y hy)
theorem couple_key (c : Key p) (e : Agree C' K K') : Coupled (fun r r' => r.1 = r'.1 ∧ Agree C' r.2 r'.2 ∧ ∀ y, Hidden C' y → r.2 y = K y) 1 0
    (lawWith (ro (Cell.law R)) (cell (.key c)) K) (lawWith (ro (Cell.law R)) (cell (.key c)) K') :=
  (reads_couple (A := fun y => ¬ Hidden C' y) (q := cell (.key c)) ⟨id, fun _ => trivial⟩ e).mono
    (fun _ _ x => ⟨x.1, x.2.1, fun y hy => (x.2.2 y (not_not.2 hy)).1⟩) le_rfl le_rfl
theorem reads_keyIf {A : Cell p → Prop} {c : Key p} (h : c ∈ U → A (.key c)) : Reads A (keyIf (R := R) U c) := by
  unfold keyIf; split_ifs with x; exacts [⟨h x, fun _ => trivial⟩, trivial]
theorem reads_open {A : Cell p → Prop} (hk : ∀ c ∈ U, A (.key c)) (hb : ∀ n, ∀ l ∈ C', A (.blind n l) ∧ A (.shade n l)) :
    Reads A (openRead (R := R) C' U v) := by
  refine (reads_each fun l => (reads_keyIf (hk _)).bind fun _ => ?_).bind fun _ => (reads_each fun i => reads_each fun l =>
    (reads_keyIf (hk _)).bind fun _ => (reads_keyIf (hk _)).bind fun _ => (reads_keyIf (hk _)).bind fun _ => ?_).bind fun _ => trivial
  · split_ifs with x; exacts [⟨(hb _ l x).1, fun _ => trivial⟩, trivial]
  · split_ifs with x; exacts [⟨(hb _ l x).2, fun _ => trivial⟩, trivial]
theorem couple_secrets (F : Fine (R := R) C C' ε) (h : Inv C B U) (a : B.Allows C (.send j (.step v) J)) (e : Agree C' K K')
    (u : ∀ c, Hidden C' c → K c ≠ none → Used C B c) (U' : Set (Key p)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Agree C' r.2 r'.2 ∧ ∀ c, Hidden C' c → r.2 c ≠ none → Used C B c ∨ Last C B j v ∧ Needs v c) 1 0
      (lawWith (ro (Cell.law R)) (secretsBy C C' B j v J .read U') K) (lawWith (ro (Cell.law R)) (secretsBy C C' B j v J .touch U') K') := by
  have f := (h.formed a).1
  unfold secretsBy
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (couple_each (Rel := fun T T' => Agree C' T T' ∧ (∀ c, Hidden C' c → T c ≠ none → Used C B c ∨ Last C B j v ∧ Needs v c) ∧
      ∀ κ l, l ∉ C' → T (.shade κ l) = K (.shade κ l)) (New := fun l T => FalseCoin C C' B j v J l → T (.blind v.list.coin l) = none)
    (fun l T T' x n => ?_) ⟨e, fun c hc y => .inl (u c hc y), fun _ _ _ => rfl⟩ fun l x => ?_) ?_
  · unfold gateBy; split_ifs with y
    swap
    · exact Coupled.pure ⟨rfl, x, fun _ _ => id⟩
    have hl := mem_sdiff.1 y.2.2.1
    dsimp only; rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (couple_key (.gate v.list.coin l) x.1) ?_
    rintro ⟨k, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, e₁, o₁⟩
    refine (couple_new (x := .blind v.list.coin l) hl.2 e₁ ((o₁ (.blind _ l) hl.2).trans (n y)) _
      (unif_plane k (e := off v J) fun z => y.2.2.2 (F.rings.enc (sub_eq_zero.1 z)).symm)).mono (fun r r' c => ?_) le_rfl le_rfl
    refine ⟨c.1, ⟨c.2.1, fun z hz d => ?_, fun κ g hg => ?_⟩, fun g hg ng yg => ?_⟩
    · by_cases q : z = .blind v.list.coin l
      · exact .inr ⟨y.1, q ▸ ⟨rfl, hl.1, y.2.1⟩⟩
      · exact x.2.1 z hz (by rwa [c.2.2 z q, o₁ z hz] at d)
    · exact (c.2.2 (.shade κ g) nofun).trans ((o₁ (.shade κ g) hg).trans (x.2.2 κ g hg))
    · exact (c.2.2 _ fun z => hg (by cases z; rfl)).trans ((o₁ (.blind _ g) (mem_sdiff.1 yg.2.2.1).2).trans (ng yg))
  · have hl := mem_sdiff.1 x.2.2.1
    exact by_contra fun d => not_used F h a x.1 (x := .blind _ l) hl.2 ⟨rfl, hl.1, x.2.1⟩ (u _ hl.2 d)
  rintro ⟨γ, T⟩ ⟨_, T'⟩ ⟨rfl, e₁, u₁, s₁⟩
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (couple_each (Rel := fun T T' => Agree C' T T' ∧ ∀ c, Hidden C' c → T c ≠ none → Used C B c ∨ Last C B j v ∧ Needs v c)
    (New := fun g T => FalseNumber C C' B j v J g → T (.shade (position v (wrong v J)).kit g) = none)
    (fun g T T' x n => ?_) ⟨e₁, u₁⟩ fun g x => ?_) ?_
  · unfold guardBy; split_ifs with y
    swap
    · exact Coupled.pure ⟨rfl, x, fun _ _ => id⟩
    have hg := mem_sdiff.1 y.2.2.1
    have w := wrong_spec y.2.2.2
    have lt {i} (r : Released v i) : i < v.list.positions.length := lt_of_lt_of_le r.2 ((done_le_total v).trans f.fits)
    dsimp only; rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (couple_key (.guard (position v (sent v)).kit g) x.1) ?_
    rintro ⟨k, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, e₁, o₁⟩
    rw [lawWith_seq]
    refine coupled_left _ fun β hβ => ?_
    have rd : Reads (fun c => ∃ i : Fin 16, Released v i ∧ i ≠ wrong v J ∧ c = .shade (position v i).kit g) (each 16 fun i : Fin 16 =>
        if Released v i ∧ i ≠ wrong v J then cell (R := R) (.shade (position v i).kit g) else pure 0) := reads_each fun i => by
      split_ifs with z; exacts [⟨⟨i, z.1, z.2, rfl⟩, fun _ => trivial⟩, trivial]
    have o₂ := fun c => reads_off (z := c) rd hβ
    have e₂ : Agree C' β.2 T₁' := fun c hc => (o₂ c fun ⟨_, _, _, z⟩ => hc (z ▸ hg.2)).trans (e₁ c hc)
    have n₂ : β.2 (.shade (position v (wrong v J)).kit g) = none := (o₂ _ fun ⟨i, r, ne, z⟩ =>
      ne (Fin.ext (kit_inj f.nodup (lt r) (lt w.1) (by injection z with z; exact z.symm)))).trans ((o₁ (.shade _ g) hg.2).trans (n y))
    have ne : err v J (wrong v J) ≠ 0 := fun z => w.2 (by
      have := F.rings.back (J.number v (wrong v J) - reported v (wrong v J))
      rw [show R.up _ = 0 from z, map_zero] at this; exact (sub_eq_zero.1 this.symm).symm)
    refine (couple_new (x := .shade (position v (wrong v J)).kit g) hg.2 e₂ n₂ _ (unif_line _ ne)).mono (fun r r' c => ?_) le_rfl le_rfl
    refine ⟨c.1, ⟨c.2.1, fun z hz d => ?_⟩, fun l hl nl yl => ?_⟩
    · by_cases q : z = .shade (position v (wrong v J)).kit g
      · exact .inr ⟨y.1, q ▸ ⟨keepers_sub hg.1, _, w.1, rfl⟩⟩
      by_cases q' : ∃ i : Fin 16, Released v i ∧ i ≠ wrong v J ∧ z = .shade (position v i).kit g
      · obtain ⟨i, r, -, rfl⟩ := q'; exact .inr ⟨y.1, keepers_sub hg.1, i, r, rfl⟩
      · exact x.2 z hz (by rwa [c.2.2 z q, o₂ z q', o₁ z hz] at d)
    · exact (c.2.2 _ fun z => hl (by injection z)).trans ((o₂ _ fun ⟨_, _, _, z⟩ => hl (by injection z)).trans
        ((o₁ (.shade _ l) (mem_sdiff.1 yl.2.2.1).2).trans (nl yl)))
  · have hg := mem_sdiff.1 x.2.2.1
    exact (s₁ _ g hg.2).trans (by_contra fun d => not_used F h a x.1 (x := .shade _ g) hg.2
      ⟨keepers_sub hg.1, _, (wrong_spec x.2.2.2).1, rfl⟩ (u _ hg.2 d))
  rintro ⟨η, T₂⟩ ⟨_, T₂'⟩ ⟨rfl, e₂, u₂⟩
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (reads_couple (A := fun y => ¬ Hidden C' y) (reads_open (fun _ _ => id) fun _ _ x => ⟨not_not.2 x, not_not.2 x⟩) e₂) ?_
  rintro ⟨s, T₃⟩ ⟨_, T₃'⟩ ⟨rfl, e₃, o₃⟩
  exact Coupled.pure ⟨rfl, e₃, fun c hc d => u₂ c hc (by rwa [(o₃ c (not_not.2 hc)).1] at d)⟩

variable (C C') in
def BlindRel (t t' : (Board R × Side R) × Cells R) : Prop :=
  t.1 = t'.1 ∧ Inv C t.1.1 t.1.2.opened ∧ Agree C' t.2 t'.2 ∧ ∀ c, Hidden C' c → t.2 c ≠ none → Used C t.1.1 c
theorem blind_sim (F : Fine (R := R) C C' ε) :
    MoulinCores.Sim (BlindRel (R := R) C C') (under (ro (Cell.law R)) (lean C C' .read)) (under (ro (Cell.law R)) (lean C C' .touch)) := by
  rintro x ⟨⟨B, S⟩, K⟩ ⟨_, K'⟩ ⟨rfl, h, e, u⟩
  refine Coupled.map ?_
  rcases lean_cases (C' := C') h x with ⟨j, v, J, rfl, a, q⟩ | ⟨q, o, -, hq⟩
  · dsimp only; rw [q, q, lawWith_seq, lawWith_seq]
    refine coupled_seq (couple_secrets F h a e u _) ?_
    rintro ⟨s, T⟩ ⟨_, T'⟩ ⟨rfl, e₁, u₁⟩
    have sp {c : Cell p} (hc : IsSpot c) : ¬ Hidden C' c := not_hidden (U := ∅) (.inl hc)
    have c : Coupled (fun r r' => r.1 = r'.1 ∧ Agree C' r.2 r'.2) 1 0 (lawWith (ro (Cell.law R)) (rest C C' B j v J S s) T)
        (lawWith (ro (Cell.law R)) (rest C C' B j v J S s) T') := by
      rw [rest, lawWith_map, lawWith_map]
      refine Coupled.map ((plain_couple (plain_core s j v J _) S fun c hc => e₁ c (sp hc)).mono (fun r r' c => ⟨by rw [c.1], fun z hz => ?_⟩) le_rfl le_rfl)
      by_cases x : IsSpot z
      · exact c.2.1 z x
      · exact ((c.2.2 z x).1.trans (e₁ z hz)).trans (c.2.2 z x).2.symm
    refine (coupled_and c fun r hr => rest_post h a hr).mono (fun r r' ⟨⟨c₁, c₂⟩, i, _, _, o, m, l⟩ => ⟨by rw [c₁], by rw [c₁], i, c₂, fun z hz d => ?_⟩)
      le_rfl le_rfl
    rcases u₁ z hz (by rwa [o z fun x => sp x hz] at d) with ⟨w, I, cw, n⟩ | ⟨y, n⟩
    exacts [⟨w, I, m w I cw, n⟩, ⟨v, J, l y, n⟩]
  · dsimp only; rw [hq, hq]
    refine (coupled_and (o.couple K K' fun c hc => e c (not_hidden hc)) (o.post K)).mono
      (fun r r' ⟨⟨c₁, c₂, c₃⟩, i, _, o, m⟩ => ⟨by rw [c₁], by rw [c₁], i, fun z hz => ?_, fun z hz d => ?_⟩) le_rfl le_rfl
    · by_cases x : Seen S.opened z
      · exact c₂ z x
      · exact ((c₃ z x).1.trans (e z hz)).trans (c₃ z x).2.symm
    · obtain ⟨w, I, cw, n⟩ := u z hz (by rwa [o z fun x => not_hidden x hz] at d)
      exact ⟨w, I, m w I cw, n⟩

/-! ## Keys that are not open are not drawn -/
theorem reads_anyTrue (l : List (Guess R)) : Reads (fun c => ¬ Hidden C' c) (anyTrue l) := by
  induction l with
  | nil => trivial
  | cons g l ih => exact Reads.bind (Reads.map _ ⟨id, fun _ => trivial⟩) fun _ => ih.bind fun _ => trivial
theorem guess_le (F : Fine (R := R) C C' ε) (g : Guess R) (n : K (.key g.1) = none) :
    lazy (Cell.law R) ((· = g.2) <$> cell (.key g.1)) K True ≤ .ofReal ε := by
  have (W : Type) [Fintype W] [Nonempty W] (y : W) (h : 1 / (Fintype.card W : ℝ) ≤ ε) : mean (unif W) (fun x => ind (x = y)) ≤ .ofReal ε := by
    rw [mean_ind_eq, unif_apply]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
    rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
  rw [MoulinCores.Blur.lazy_ro, lawWith_map, cell_run, ro_none _ n, ← mean_ind_true, mean_map, mean_map, mean_map]
  obtain ⟨c, y⟩ := g
  cases c
  exacts [this _ y F.rings.large.1, this _ y F.rings.large.1, this _ y F.rings.large.1, this _ y F.rings.large.2]
variable (C) in
def Shut (t : (Board R × Side R) × Cells R) : Prop := Inv C t.1.1 t.1.2.opened ∧ ∀ c, c ∉ t.1.2.opened → t.2 (.key c) = none
theorem reads_free (U : Set (Key p)) : Reads (fun c => ∀ k, c = .key k → k ∈ U) (secretsBy C C' B j v J .free U) := by
  refine (reads_each fun l => ?_).bind fun _ => (reads_each fun g => ?_).bind fun _ =>
    (reads_open (fun c hc k e => by cases e; exact hc) fun _ _ _ => ⟨nofun, nofun⟩).bind fun _ => trivial
  · unfold gateBy; split_ifs; exacts [fun _ => trivial, trivial]
  · unfold guardBy; split_ifs; exacts [fun _ => trivial, trivial]
theorem free_step (F : Fine (R := R) C C' ε) (x : Post R) (t : (Board R × Side R) × Cells R) (h : Shut C t) :
    (∀ r ∈ (under (ro (Cell.law R)) (lean C C' .free) x t).support, Shut C r.2) ∧
    mean (under (ro (Cell.law R)) (lean C C' .free) x t) (fun r => risk (r.2.1.2, r.2.2)) ≤ risk (t.1.2, t.2) + (counted x).toNat * .ofReal ε := by
  obtain ⟨⟨B, S⟩, K⟩ := t
  have key : ∀ r ∈ (lawWith (ro (Cell.law R)) (lean C C' .free x (B, S)) K).support, Shut C (r.1.2, r.2) ∧
      (r.1.2.2.log = S.log ∨ counted x = true ∧ ∃ g, r.2 (.key g.1) = none ∧ r.1.2.2.log = g :: S.log) := fun r hr => by
    rcases lean_cases (C' := C') h.1 x with ⟨j, v, J, rfl, a, q⟩ | ⟨q, o, lg, hq⟩
    · rw [q] at hr
      obtain ⟨s, hs, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨i, e, l, o, -⟩ := rest_post h.1 a hr
      refine ⟨⟨i, fun c hc => ?_⟩, .inl l⟩
      rw [e] at hc
      refine (o (.key c) id).trans ((reads_off (reads_free _) hs fun y => hc (y c rfl)).trans (h.2 c fun y => hc ?_))
      unfold after; dsimp only; split_ifs; exacts [.inl y, y]
    · rw [hq] at hr
      obtain ⟨i, g, o, -⟩ := o.post K r hr
      have sh (c) (hc : c ∉ S.opened) : r.2 (.key c) = none :=
        (o _ fun y => y.elim id fun ⟨k, hk, e⟩ => hc (by cases e; exact hk)).trans (h.2 c hc)
      refine ⟨⟨i, fun c hc => sh c (g.1 ▸ hc)⟩, ?_⟩
      rcases e : counted x with _ | _
      · exact .inl (lg e K r hr)
      · exact g.2.imp id fun ⟨y, n, l⟩ => ⟨rfl, y, sh _ n, l⟩
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (key y hy).1
  rw [under, mean_map, show risk (S, K) = _ from (test_stays (lean C C' .free x (B, S)) (anyTrue S.log) K).symm, ← mean_const
    (lawWith (ro (Cell.law R)) (lean C C' .free x (B, S)) K) ((counted x).toNat * ENNReal.ofReal ε), ← mean_add]
  refine mean_mono _ fun r hr => ?_
  rcases (key r hr).2 with l | ⟨c, g, n, l⟩
  · simp only [risk, l]; exact le_self_add
  · simp only [risk, l, c, Bool.toNat_true, Nat.cast_one, one_mul]
    exact (lazy_or _ _ _).trans ((add_le_add (guess_le F g n) le_rfl).trans_eq (add_comm _ _))

theorem rare : Rare := fun p R C C' ε D n F calls => by
  let L (k : (x : Post R) → Board R × Side R → Code R (x.Reply × Board R × Side R)) :=
    mean (lawWith (under (ro (Cell.law R)) k) D (({}, {}), fun _ => none)) fun r => risk (r.2.1.2, r.2.2)
  have e₀ : lose₂ C' false (around (lockO C C') D) = L (full C C') := by
    unfold lose₂ around
    rw [mean_lawWith_map, mean_lawWith_serve]
    have := lawWith_abs (h := under (second C' false) (lockO C C')) (h' := under (ro (Cell.law R)) (full C C'))
      (fun s : Board R × Side R × Cells R => ((s.1, s.2.1), s.2.2)) (fun x s => by
        simp only [under, full, lawWith_map, PMF.map_comp, lawWith_serve]; rfl) D ({}, {}, fun _ => none)
    simp only [L, ← this, mean_map]
  have e₁ : L (full C C') = L (lean C C' .read) := blur_test (blur_read F) D _ _ fun r => anyTrue r.2.2.log
  have e₂ : L (lean C C' .read) ≤ L (lean C C' .touch) := by
    have := (blind_sim F).run D (s := (({}, {}), fun _ => none)) (t := (({}, {}), fun _ => none)) ⟨rfl, Inv.start, fun _ _ => rfl, fun _ _ d => absurd rfl d⟩
      (fun r => risk (r.2.1.2, r.2.2)) (fun r => risk (r.2.1.2, r.2.2)) (fun _ => PMF.coe_le_one _ _) fun r r' c => by
        rw [risk, risk, ← c.2.1, lazy_congr (reads_anyTrue (C' := C') _) c.2.2.2.1]
    rwa [one_mul, add_zero] at this
  have e₃ : L (lean C C' .touch) = L (lean C C' .free) := blur_test blur_free D _ _ fun r => anyTrue r.2.2.log
  rw [e₀, e₁]
  refine e₂.trans (e₃.le.trans ?_)
  have := mean_lawWith_le_calls (h := under (ro (Cell.law R)) (lean C C' .free)) (Ψ := fun t => risk (t.1.2, t.2)) (Inv := fun _ => Shut C)
    (c := fun _ => false) (fun x t _ _ i => (free_step F x t i).1) (fun x t _ _ i => (free_step F x t i).2) calls (Prog.Calls.none D 0).law
    (s := (({}, {}), fun _ => none)) ⟨Inv.start, fun _ _ => rfl⟩
  refine this.trans_eq ?_
  rw [show risk (({} : Side R), fun _ => none) = 0 by simp [risk, anyTrue, MoulinCores.Wire.Locks.lazy_pure], zero_add]

end MoulinTables.Wire.Locks
