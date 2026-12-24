import Flurry.Proof.EndHo
import Common.MLDSA
import Common.Basic
import Common.Dist
import Common.Oracle
import Common.Prog
import Common.Laws
/-! # The last step: the invariant, and the steps that keep it for plain reasons -/
noncomputable section
open Common
namespace Flurry.Ending
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {σ α : Type} {g : Fn G} {rho : Rho} {A : Mat} {n₀ : ℕ} {t : Vec 6 Fq} {make : Maker}
  {K K' K'' : Kept G} {m m' : Mem G}

/-! ## Changes that the invariant does not read -/
/-- K' has the cells of pieces, the pads of Open and the plants of K and a longer log, and is good only if K is. -/
structure Calm (K K' : Kept G) : Prop where
  cells : ∀ grp j sd, K'.cells (.piece grp j, sd) = K.cells (.piece grp j, sd)
  opens : K'.opens = K.opens
  plant : K'.plant = K.plant
  count : K'.count = K.count
  log : ∀ e ∈ K.log, e ∈ K'.log
  good : K'.Good → K.Good
theorem Calm.refl (K : Kept G) : Calm K K := ⟨fun _ _ _ => rfl, rfl, rfl, rfl, fun _ h => h, id⟩
theorem Calm.trans (h : Calm K K') (h' : Calm K' K'') : Calm K K'' :=
  ⟨fun _ _ _ => (h'.cells ..).trans (h.cells ..), h'.opens.trans h.opens, h'.plant.trans h.plant, h'.count.trans h.count,
    fun _ e => h'.log _ (h.log _ e), fun x => h.good (h'.good x)⟩
theorem good_of (log : ∀ e ∈ K.log, e ∈ K'.log) (fresh : K.fresh.Sublist K'.fresh) (dead : K.dead → K'.dead)
    (h : K'.Good) : K.Good := ⟨fun a ha b hb => h.1 a (log a ha) b (log b hb), h.2.1.sublist fresh, fun d => h.2.2 (dead d)⟩
/-- Calm, with the same set points. -/
def Mild (K K' : Kept G) : Prop := Calm K K' ∧ K'.set = K.set
theorem Mild.refl (K : Kept G) : Mild K K := ⟨.refl K, rfl⟩
theorem Mild.trans (h : Mild K K') (h' : Mild K' K'') : Mild K K'' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩
theorem More.mild (h : More K K') : Mild K K' := by
  have := fun e (he : e ∈ K.log) => h.mem he
  obtain ⟨l, rfl⟩ := h
  exact ⟨⟨fun _ _ _ => rfl, rfl, rfl, rfl, this, good_of this (.refl _) id⟩, rfl⟩
theorem mild_fresh (h : K'.fresh = K.fresh ∨ ∃ d, K'.fresh = d :: K.fresh) (cells : K'.cells = K.cells)
    (opens : K'.opens = K.opens) (plant : K'.plant = K.plant) (count : K'.count = K.count)
    (log : K'.log = K.log) (dead : K.dead → K'.dead) (set : K'.set = K.set) : Mild K K' :=
  ⟨⟨fun _ _ _ => congrFun cells _, opens, plant, count, fun _ e => log ▸ e, good_of (fun _ e => log ▸ e)
    (by rcases h with h | ⟨d, h⟩ <;> rw [h]; exact List.sublist_cons_self ..) dead⟩, set⟩

/-! ## The invariant -/
/-- The key's vector for the opening e, the sum x and the pads. -/
def vecOf (g : Fn G) (kid : Dig) (e : Opening G) (x : Cover) (pad : Party G → Cover) : Vec 6 Fq :=
  plain (x - ∑ j ∈ e.D, rot (turnAt g kid e.D j) (pad j))
/-- The same on the table's pads at corrupt parties and the pads X that honest ones wrote at Open. -/
def keyOf (g : Fn G) (X : Dig → Party G → Cover) (kid : Dig) (e : Opening G) (x : Cover) : Vec 6 Fq :=
  vecOf g kid e x fun j => if j ∈ G.C then padAt g (.piece e.grp j) (e.ds j) else X kid j
/-- The pads that a Finish on the opening e read. -/
def Pads (g : Fn G) (K : Kept G) (e : Opening G) (pad : Party G → Cover) : Prop :=
  ∀ j ∈ e.D, (j ∈ G.C → pad j = padAt g (.piece e.grp j) (e.ds j)) ∧
    ∃ sd, (.inl (.commit (.piece e.grp j) sd), e.ds j) ∈ K.log ∧
      (K.Good → ∀ v, K.cells (.piece e.grp j, sd) = some v → v.2 = pad j)
/-- All honest parties of a set of T or more bound the request. -/
def Complete (m : Mem G) (ct : Request G) : Prop := G.T ≤ #ct.S ∧ ∀ i ∈ ct.S \ G.C, m.Bound ct i
theorem Complete.mono {ct} (h : Complete m ct) (er : ∀ x ∈ m.revealed, x ∈ m'.revealed) : Complete m' ct :=
  ⟨h.1, fun i hi => by obtain ⟨r, msg, hb⟩ := h.2 i hi; exact ⟨r, msg, er _ hb⟩⟩
/-- What holds in each run in which the key with the number n₀ is aimed at t. -/
structure Held (g : Fn G) (rho : Rho) (A : Mat) (n₀ : ℕ) (t : Vec 6 Fq) (m : Mem G) (K : Kept G) : Prop where
  count : K.count ≤ m.opened.length
  bare : ∀ grp sd, ∀ j ∈ G.C, K.cells (.piece grp j, sd) = none
  cell : ∀ j kid e, (j, kid, e) ∈ m.opened → ∃ sd, (.inl (.commit (.piece e.grp j) sd), e.ds j) ∈ K.log ∧
    (K.Good → K.cells (.piece e.grp j, sd) = some (e.ds j, K.opens kid j))
  whole : ∀ j kid e, (j, kid, e) ∈ m.opened → (∀ i ∈ e.D \ G.C, m.Opened kid i) → K.plant kid ≠ none
  plant : ∀ kid p, K.plant kid = some p → p.1 < K.count ∧ ∃ j e x, (j, kid, e) ∈ m.opened ∧ (j, kid, x) ∈ m.sums ∧
    (∀ i ∈ e.D \ G.C, m.Opened kid i) ∧ (p.1 = n₀ → keyOf g K.opens kid e x = t)
  fin : ∀ i grp r ds, (i, grp, r, ds) ∈ m.finished → ∃ e pad x, (i, r.kid, e) ∈ m.opened ∧ (i, r.kid, x) ∈ m.sums ∧
    Pads g K e pad ∧ r.pk = PK.encode ⟨rho, A, high (vecOf g r.kid e x pad)⟩
  told : ∀ i r msg ct, (i, r, msg, ct) ∈ m.revealed → Told K r.pk msg ct.mu
  set : ∃ owner : Bytes → Request G, Set.InjOn owner {y | K.set y ≠ none} ∧ ∀ y, K.set y ≠ none →
    Complete m (owner y) ∧ ∃ w1, y = (owner y).mu ++ w1Encode w1
  apart : ∀ kid kid' p p', K.plant kid = some p → K.plant kid' = some p' → p.1 = p'.1 → kid = kid'
theorem Pads.calm {e pad} (h : Pads g K e pad) (c : Calm K K') : Pads g K' e pad := fun j hj => by
  obtain ⟨h1, sd, h2, h3⟩ := h j hj
  exact ⟨h1, sd, c.log _ h2, fun x v hv => h3 (c.good x) v (c.cells .. ▸ hv)⟩
/-- A calm change keeps the invariant if new entries of the history and new set points meet their fields. -/
theorem Held.calm (h : Held g rho A n₀ t m K) (c : Calm K K') (eo : m'.opened = m.opened) (eu : m'.sums = m.sums)
    (ef : ∀ i grp r ds, (i, grp, r, ds) ∈ m'.finished → (i, grp, r, ds) ∈ m.finished ∨ ∃ e pad x, (i, r.kid, e) ∈ m.opened ∧
      (i, r.kid, x) ∈ m.sums ∧ Pads g K' e pad ∧ r.pk = PK.encode ⟨rho, A, high (vecOf g r.kid e x pad)⟩)
    (er : ∀ x ∈ m.revealed, x ∈ m'.revealed)
    (et : ∀ i r msg ct, (i, r, msg, ct) ∈ m'.revealed → (i, r, msg, ct) ∈ m.revealed ∨ Told K' r.pk msg ct.mu)
    (es : K'.set = K.set ∨ ∃ ct w1 out, K'.set = update K.set (ct.mu ++ w1Encode w1) (some out) ∧ Complete m' ct ∧
      ¬ Complete m ct) : Held g rho A n₀ t m' K' := by
  have op : m'.Opened = m.Opened := by funext kid j; simp only [Mem.Opened, eo]
  refine ⟨c.count ▸ eo ▸ h.count, fun grp sd j hj => (c.cells ..).trans (h.bare grp sd j hj), fun j kid e he => ?_, ?_, ?_,
    fun i grp r ds hf => ?_, fun i r msg ct hr => ?_, ?_, c.plant ▸ h.apart⟩
  · obtain ⟨sd, h1, h2⟩ := h.cell j kid e (eo ▸ he)
    exact ⟨sd, c.log _ h1, fun x => (c.cells ..).trans (c.opens ▸ h2 (c.good x))⟩
  · rw [eo, c.plant, op]; exact h.whole
  · rw [eo, eu, c.plant, c.count, c.opens, op]; exact h.plant
  · rw [eo, eu]
    rcases ef i grp r ds hf with hf | hf
    · obtain ⟨e, pad, x, h1, h0, h2, h3⟩ := h.fin i grp r ds hf
      exact ⟨e, pad, x, h1, h0, h2.calm c, h3⟩
    · exact hf
  · exact (et i r msg ct hr).elim (fun hr => (h.told i r msg ct hr).mono c.log) id
  · obtain ⟨own, inj, ho⟩ := h.set
    rcases es with es | ⟨ct, w1, out, es, c1, c2⟩
    · rw [es]; exact ⟨own, inj, fun y hy => ⟨(ho y hy).1.mono er, (ho y hy).2⟩⟩
    have old : ∀ y, K'.set y ≠ none → y ≠ ct.mu ++ w1Encode w1 → K.set y ≠ none := fun y hy ne => by
      rwa [es, update_of_ne ne] at hy
    refine ⟨update own (ct.mu ++ w1Encode w1) ct, fun y hy y' hy' e => ?_, fun y hy => ?_⟩
    · by_cases a : y = ct.mu ++ w1Encode w1 <;> by_cases b : y' = ct.mu ++ w1Encode w1
      · exact a.trans b.symm
      · rw [a, update_self, update_of_ne b] at e; exact absurd (e ▸ (ho y' (old y' hy' b)).1) c2
      · rw [b, update_self, update_of_ne a] at e; exact absurd (e ▸ (ho y (old y hy a)).1) c2
      · rw [update_of_ne a, update_of_ne b] at e; exact inj (old y hy a) (old y' hy' b) e
    · by_cases a : y = ct.mu ++ w1Encode w1
      · rw [a, update_self]; exact ⟨c1, w1, rfl⟩
      · rw [update_of_ne a]; exact ⟨(ho y (old y hy a)).1.mono er, (ho y (old y hy a)).2⟩
/-- The lists that the invariant reads stay. -/
def Stays (m m' : Mem G) : Prop := m'.opened = m.opened ∧ m'.sums = m.sums ∧ m'.finished = m.finished ∧ m'.revealed = m.revealed
theorem Held.soft (h : Held g rho A n₀ t m K) (c : Mild K K') (s : Stays m m') : Held g rho A n₀ t m' K' :=
  h.calm c.1 s.1 s.2.1 (fun _ _ _ _ x => .inl (s.2.2.1 ▸ x)) (fun _ x => s.2.2.2 ▸ x) (fun _ _ _ _ x => .inl (s.2.2.2 ▸ x))
    (.inl c.2)
theorem Held.mild (h : Held g rho A n₀ t m K) (c : Mild K K') : Held g rho A n₀ t m K' := h.soft c ⟨rfl, rfl, rfl, rfl⟩
/-- The change from s to s' is mild, and the lists stay. -/
def Soft (s s' : Mem G × Kept G) : Prop := Mild s.2 s'.2 ∧ Stays s.1 s'.1

/-! ## Mild hooks -/
theorem still_byPair {m : Mem G} {i j : Party G} {x : Paired G} : Still g (byPair m i j x : Act σ (Plain G) _) := .up _
theorem still_baseOf {m : Mem G} {k : Key G} {r sum} : Still g (baseOf m k r sum : Act σ (Plain G) _) :=
  .bind (.each fun _ => .ite still_byPair (.pure _)) fun _ => .pure _
theorem still_turnsOf (k : Key G) : Still g (turnsOf k : Act σ (Plain G) _) := .map _ (.up _)
theorem still_spinsOf (ct : Request G) : Still g (spinsOf ct : Act σ (Plain G) _) := .map _ (.up _)
theorem still_padsOf (k : Key G) (ct : Request G) : Still g (padsOf k ct : Act _ (Plain G) _) :=
  .each fun _ => .ite (.up _) (.bind .get fun _ => .pure _)
theorem Still.mild {p : Act (Kept G) (Plain G) α} (h : Still g p) (K : Kept G) : Ho g p K fun _ K' => Mild K K' :=
  (h K).mono fun _ _ e => e ▸ .refl K
theorem mild_offer {grp i} : Ho g ((code A make).offer m grp i) K fun _ K' => Mild K K' :=
  .up fun _ _ => .still (.each fun _ => .ite still_byPair (.up _))
    (fun _ => .known rfl (.pure _ (mild_fresh (.inr ⟨_, rfl⟩) rfl rfl rfl rfl rfl id rfl))) (.refl K)
theorem mild_keep {κ k r w sum} : Ho g ((code A make).keep m κ k r w sum) K fun _ K' => Mild K K' :=
  .still still_baseOf (fun _ => .known rfl ((still_byPair _).mono fun _ _ e =>
    e ▸ mild_fresh (.inl rfl) rfl rfl rfl rfl rfl id rfl)) (.refl K)
theorem mild_enter {κ k r w sum v} : Ho g ((code A make).enter m κ k r w sum v) K fun _ K' => Mild K K' :=
  .test (fun _ => .seq (M := fun _ K' => Mild K K')
    (.still still_baseOf (fun _ => .known rfl (.still still_byPair (fun _ => .test (fun _ => .known rfl
      ((Still.up _ _).mono fun _ _ e => e ▸ mild_fresh (.inl rfl) rfl rfl rfl rfl rfl id rfl)) (.refl K)) (.refl K)))
      (.refl K))
    (fun _ _ h => .test (fun _ => .pure _ h) h) fun _ h => h) (.refl K)
theorem mild_commit {k} : Ho g ((code A make).commit m k) K fun _ K' => Mild K K' :=
  .up fun _ _ => .known rfl (.pure _ (mild_fresh (.inr ⟨_, rfl⟩) rfl rfl rfl rfl rfl id rfl))
theorem mild_answer {τ k a ct w c β} :
    Ho g ((code A make).answer m τ k a ct w c β) K fun _ K' => Mild K K' := by
  refine .known rfl (.test (fun _ => .still (.each fun _ => .ite still_byPair (.pure _)) (fun _ => .still (still_turnsOf _)
    (fun _ => .known rfl ?_) (.refl K)) (.refl K)) (.refl K))
  dsimp only
  split
  · exact .pure _ (.refl K)
  · exact .up fun _ _ => .known rfl (.pure _ (mild_fresh (.inl rfl) rfl rfl rfl rfl rfl id rfl))
theorem still_take {k j x tag} : Still g ((code A make).take m k j x tag) :=
  .bind (.bind still_byPair fun _ => .pure _) fun _ => .pure _
theorem mild_map {β : Type} {p : Act (Kept G) (Plain G) α} (f : α → β) (h : Ho g p K fun _ K' => More K K') :
    Ho g (f <$> p) K fun _ K' => Mild K K' := by
  rw [map_eq_pure_bind]; exact .seq h (fun _ _ e => .pure _ e.mild) fun _ e => e.mild

/-! ## Soft steps -/
def hard : Call G → Bool | .open .. | .finish .. | .reveal .. => true | _ => false
theorem soft_step (x : Call G) (hx : ¬ hard x) (s : Mem G × Kept G) :
    Ho g (step (code A make) rho A x) s fun _ s' => Soft s s' := by
  obtain ⟨m, K⟩ := s
  have r : Soft (m, K) (m, K) := ⟨.refl K, rfl, rfl, rfl, rfl⟩
  cases x with
  | g x => intro r hr; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((fx_map g _ _).symm ▸ hr :); exact ⟨.refl K, rfl, rfl, rfl, rfl⟩
  | h y => intro r hr; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((fx_map g _ _).symm ▸ hr :); exact ⟨.refl K, rfl, rfl, rfl, rfl⟩
  | name i p => exact .known rfl (.of_eq rfl r)
  | peek => exact .of_eq rfl r
  | offer grp i =>
    exact .known rfl (.test (fun _ => .hook mild_offer (fun _ _ h => .known rfl (.pure _ ⟨h, rfl, rfl, rfl, rfl⟩))
      fun _ h => ⟨h, rfl, rfl, rfl, rfl⟩) r)
  | «open» => simp [hard] at hx
  | finish => simp [hard] at hx
  | reveal => simp [hard] at hx
  | vouch κ => exact .known rfl (.need (fun _ _ => .need (fun _ _ => .test (fun _ => .of_eq rfl r) r) r) r)
  | agree κ j =>
    exact .known rfl (.need (fun _ _ => .test (fun _ => .hook (still_byPair.mild _)
      (fun _ _ h => .known rfl (.pure _ ⟨h, rfl, rfl, rfl, rfl⟩)) fun _ h => ⟨h, rfl, rfl, rfl, rfl⟩) r) r)
  | check κ tag =>
    exact .known rfl (.need (fun _ _ => .need (fun _ _ => .test (fun _ => .hook
      ((Still.each fun _ => .ite still_take (.pure _)).mild _)
      (fun _ _ h => .test (fun _ => .of_eq rfl ⟨h, rfl, rfl, rfl, rfl⟩) ⟨h, rfl, rfl, rfl, rfl⟩)
      fun _ h => ⟨h, rfl, rfl, rfl, rfl⟩) r) r) r)
  | commit κ =>
    exact .known rfl (.need (fun _ _ => .hook mild_commit (fun _ _ h => .known rfl (.pure _ ⟨h, rfl, rfl, rfl, rfl⟩))
      fun _ h => ⟨h, rfl, rfl, rfl, rfl⟩) r)
  | answer τ sd =>
    refine .known rfl (.need (fun a _ => .need (fun ct _ => .need (fun k _ => .known rfl ?_) r) r) r)
    refine .hook ho_pads (fun _ K1 h1 => ?_) fun _ h => ⟨h.1.mild, rfl, rfl, rfl, rfl⟩
    replace h1 := h1.1.mild
    refine .hook (mild_map _ more_H) (fun _ K2 h2 => ?_) fun _ h => ⟨h1.trans h, rfl, rfl, rfl, rfl⟩
    replace h2 := h1.trans h2
    refine .hook more_fips (fun _ K3 h3 => ?_) fun _ h => ⟨h2.trans h.mild, rfl, rfl, rfl, rfl⟩
    replace h3 := h2.trans h3.mild
    refine .hook more_fips (fun _ K4 h4 => ?_) fun _ h => ⟨h3.trans h.mild, rfl, rfl, rfl, rfl⟩
    replace h4 := h3.trans h4.mild
    refine .hook more_H (fun _ K5 h5 => ?_) fun _ h => ⟨h4.trans h.mild, rfl, rfl, rfl, rfl⟩
    replace h5 := h4.trans h5.mild
    exact .hook mild_answer (fun _ _ h => .known rfl (.pure _ ⟨h5.trans h, rfl, rfl, rfl, rfl⟩))
      fun _ h => ⟨h5.trans h, rfl, rfl, rfl, rfl⟩
  | enter grp i r' ds sum v =>
    exact .known rfl (.test (fun _ => .hook (mild_map _ more_H) (fun _ _ h1 => .hook mild_enter
      (fun _ _ h => .known rfl (.pure _ ⟨h1.trans h, rfl, rfl, rfl, rfl⟩)) fun _ h => ⟨h1.trans h, rfl, rfl, rfl, rfl⟩)
      fun _ h => ⟨h, rfl, rfl, rfl, rfl⟩) r)
  | give κ j nu γ =>
    exact .known rfl (.need (fun _ _ => .test (fun _ => .hook (still_byPair.mild _)
      (fun _ _ h => .known rfl (.pure _ ⟨h, rfl, rfl, rfl, rfl⟩)) fun _ h => ⟨h, rfl, rfl, rfl, rfl⟩) r) r)
  | take κ J γ tag =>
    exact .known rfl (.need (fun _ _ => .need (fun _ _ => .hook
      ((Still.each fun _ => .ite still_take (.pure _)).mild _)
      (fun _ _ h => .known rfl (.pure _ ⟨h, rfl, rfl, rfl, rfl⟩)) fun _ h => ⟨h, rfl, rfl, rfl, rfl⟩) r) r)
end Flurry.Ending
