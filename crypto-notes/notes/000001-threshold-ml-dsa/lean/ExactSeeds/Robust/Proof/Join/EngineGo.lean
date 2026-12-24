import ExactSeeds.Robust.Proof.Join.EngineCore
/-! # The values of a batch under the two rules -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Backs
open Classical Finset Function Setup
open Common hiding law
open SlotBatch.Joined.Proof.Backs (mapM_some Spec reads_carried Off off_laid madeOf grown here slotsOf laid goLaw)
open SlotBatch.Prep.Design (Carries)

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G}
theorem request_spec {x b number r} {y : J.D.Order} (hy : J.order x = some y) (e : J.request x b number = some r) :
    Spec y.r b r := by
  simp only [request, hy, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at e
  obtain ⟨l, hl, rfl⟩ := e
  have f := mapM_some hl
  refine ⟨⟨rfl, rfl, rfl, f.length_eq.symm⟩, fun a p q hp hq => ?_⟩
  obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 hq
  have := List.forall₂_iff_get.1 f |>.2 a ha hb
  simp only [List.get_eq_getElem, Option.bind_eq_some_iff, Option.some.injEq] at this
  obtain ⟨u, hu, v, hv, e⟩ := this
  rw [← e]
  exact ⟨fun z => by rw [if_pos z] at hu; exact (Option.some.inj hu).symm, fun z => by
    rw [if_pos z] at hv; exact (Option.some.inj hv).symm⟩
end One

theorem modq_residues {N : ℕ} (r : BatchReq N) (m : Made) (a : ℕ) : modq ((residues r m).nonces a) = modq (m.nonces a) := by
  funext t
  simp only [modq, residues]
  split_ifs <;> simp

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {A : Mat} {B : (J A).E.Record}
  {y : (J A).D.Order} {b : ℕ} {r : BatchReq Γ.N} {v : Held (rule J h)} {named : ℕ → Vec 6 ℤ}
/-- What the coupling of values reads: the order of the record, the request in the ideal game, and the carried values. -/
structure Ready (B : (J A).E.Record) (y : (J A).D.Order) (b : ℕ) (r : BatchReq Γ.N) (v : Held (rule J h)) : Prop where
  get : (J A).π.get B.req.prog = some y
  shape : B.req.prog.Shape (J A).X
  spec : Spec y.r b r
  car : B.car = carsOf B (Batch.heldParts v r)
  old : ∀ (a : ℕ) p q, y.r.attempts[a]? = some p → r.attempts[a]? = some q → (p.1.1 ≠ 0 → q.1.1 ≠ b) ∧ (p.2.1 ≠ 0 → q.2.1 ≠ b)
theorem Ready.req (c : Ready B y b r v) : (J A).π.reading.req B.req.prog = y.r := by
  simp only [SlotBatch.Prep.Design.Picker.reading, c.get, Option.elim_some]
theorem Ready.reads (c : Ready B y b r v) {x : Fin (J A).D.n × Fin 1280} : (B.req.prog.reads .large x).isSome ↔ Carries y x := by
  obtain ⟨hy, e⟩ := (J A).π.ok _ _ c.get
  have := c.shape
  rw [← e] at this ⊢
  exact reads_carried hy this
variable (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (g : ℕ → Gate)
/-- On carried coefficients the nonces are the values that were held before. -/
theorem Ready.nonce_old (c : Ready B y b r v) {a : ℕ} (ha : a < y.r.attempts.length) (t : Fin (5 * 256))
    (o : (if t.val < 768 then (y.r.attempts.getD a default).1.1 else (y.r.attempts.getD a default).2.1) ≠ 0) :
    (madeOf (rule J h) b r named v k f g).nonces a t = Batch.heldParts v r a t := by
  have hb : a < r.attempts.length := c.spec.counts.2.2.2 ▸ ha
  have := c.old a _ _ (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb)
  rw [List.getD_eq_getElem _ _ ha] at o
  simp only [madeOf, if_pos hb, Held.nonce, grown, here, if_true, Batch.heldParts, join, List.getD_eq_getElem _ _ hb]
  split_ifs with d e e <;> first | rfl | exact absurd e (by simp_all)
theorem Ready.cars (c : Ready B y b r v) : B.car = carsOf B (madeOf (rule J h) b r named v k f g).nonces := by
  rw [c.car]
  funext s x
  cases s <;> simp only [carsOf]
  split_ifs with d
  · rw [c.nonce_old k f g (c.reads.1 d).1 x.2 (c.reads.1 d).2]
  · rfl
theorem Ready.made (c : Ready B y b r v) :
    madeOf ((J A).ρ (h A)) 0 y.r named ((J A).π.reading.start _ B.req.prog B.car) k f g =
      residues y.r (madeOf (rule J h) b r named v k f g) := by
  obtain ⟨hy, e⟩ := (J A).π.ok _ _ c.get
  unfold residues
  refine congrArg (fun n => Made.mk k f n g) (funext fun a => funext fun t => ?_)
  by_cases ha : a < y.r.attempts.length
  · have hb : a < r.attempts.length := c.spec.counts.2.2.2 ▸ ha
    have an : a < (J A).D.n := ha.trans_le (hy.fits.2.2.1 .low)
    by_cases o : (if t.val < 768 then (y.r.attempts.getD a default).1.1 else (y.r.attempts.getD a default).2.1) = 0
    · rw [if_pos o]
      have := c.spec.new a _ _ (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb)
      rw [List.getD_eq_getElem _ _ ha] at o
      by_cases d : t.val < 768
      · rw [if_pos d] at o
        simp only [madeOf, if_pos hb, if_pos ha, Held.nonce, grown, here, if_true, join, List.getD_eq_getElem _ _ hb,
          List.getD_eq_getElem _ _ ha, d, dif_pos, o, this.1 o]
      · rw [if_neg d] at o
        simp only [madeOf, if_pos hb, if_pos ha, Held.nonce, grown, here, if_true, join, List.getD_eq_getElem _ _ hb,
          List.getD_eq_getElem _ _ ha, d, dif_neg, not_false_iff, o, this.2 o]
    · rw [if_neg o, c.nonce_old k f g ha t o]
      have idx (i) (p : Name × Name → Name) (e : Protocol.partsOf y.r i = y.r.attempts.map p) :
          (Protocol.partsOf y.r i).idxOf (p (y.r.attempts.getD a default)) = a := by
        have := (hy.once i).idxOf_getElem a (by rw [e, List.length_map]; exact ha)
        rw [List.getD_eq_getElem _ _ ha]
        refine Eq.trans ?_ this
        simp only [e, List.getElem_map]
      have car : B.car .large (⟨a, an⟩, t) = (J A).D.toQ (Batch.heldParts v r a t) := by
        rw [c.car]; exact if_pos (c.reads.2 ⟨ha, o⟩)
      by_cases d : t.val < 768
      · rw [if_pos d] at o
        simp only [if_pos ha, Held.nonce, grown, here, if_true, join, dif_pos d, if_neg o, SlotBatch.Prep.Reading.start,
          SlotBatch.Prep.Design.Picker.reading, c.get, Option.elim_some, idx .kept _ rfl, SlotBatch.Prep.Design.at', dif_pos an]
        exact congrArg (fun u : Fq => (u.val : ℤ)) (((J A).D.toQ.symm_apply_eq).2 car)
      · rw [if_neg d] at o
        simp only [if_pos ha, Held.nonce, grown, here, if_true, join, dif_neg d, if_neg o, SlotBatch.Prep.Reading.start,
          SlotBatch.Prep.Design.Picker.reading, c.get, Option.elim_some, idx .fresh _ rfl, SlotBatch.Prep.Design.at', dif_pos an]
        refine congrArg (fun u : Fq => (u.val : ℤ)) (((J A).D.toQ.symm_apply_eq).2 (Eq.trans ?_ car))
        exact congrArg (fun t => B.car .large (⟨a, an⟩, t)) (Fin.ext (by show 768 + (t.val - 768) = _; omega))
  · have hb : ¬ a < r.attempts.length := c.spec.counts.2.2.2 ▸ ha
    simp only [madeOf, if_neg ha, if_neg hb, Pi.zero_apply, Int.cast_zero, ZMod.val_zero, Nat.cast_zero, ite_self]
theorem Ready.laid (c : Ready B y b r v) (hA : (J A).D.A = A) (ω ζ) (σ : Slots) :
    Matches B b r (laid ((J A).ρ (h A)) σ (J A).D.A 0 y.r named ((J A).π.reading.start _ B.req.prog B.car) k f g ω ζ)
      (laid (rule J h) σ A b r named v k f g ⟨A, ω⟩ ζ) := by
  have m := c.made (named := named) k f g
  refine ⟨fun j => ⟨?_, ?_, ?_, ?_, ?_, fun hj => ?_⟩, _, ζ, ω, update_self .., ?_, c.cars k f g⟩
  iterate 3 simp only [SlotBatch.Joined.Proof.Backs.laid, grown, here, if_true]
  · simp only [SlotBatch.Joined.Proof.Backs.laid, here, if_true, m, hA]
    funext P i
    cases P
    · simp only [slotsOf, modq_residues]; rfl
    all_goals rfl
  · simp only [SlotBatch.Joined.Proof.Backs.laid, grown, here, if_true]
  · have := congrArg (fun m => modq (m.nonces j)) m
    simp only [modq_residues] at this
    simp only [madeOf, if_pos hj, if_pos (c.spec.counts.2.2.2 ▸ hj : j < y.r.attempts.length)] at this
    exact this.symm
  · simp only [SlotBatch.Joined.Proof.Backs.laid, update_self, m, c.req]
/-- The two draws of a batch. -/
theorem Ready.coupled (c : Ready B y b r v) (hA : (J A).D.A = A) (σ : Slots) (z : ((J A).ρ (h A)).Z) :
    Coupled (fun held v' => Matches B b r held v' ∧ Off b v v') 1 0
      (goLaw ((J A).ρ (h A)) σ (J A).D.A 0 y.r z named ((J A).π.reading.start _ B.req.prog B.car))
      (goLaw (rule J h) σ A b r ⟨A, z, y.r⟩ named v) := by
  have same {α β γ : Type} {Rel : β → γ → Prop} (l : PMF α) {f : α → PMF β} {f' : α → PMF γ}
      (c : ∀ a, Coupled Rel 1 0 (f a) (f' a)) : Coupled Rel 1 0 (l.bind f) (l.bind f') := by
    simpa using (Coupled.refl l).bind (Rel₂ := Rel) (f := f) (f' := f') fun a b e => e ▸ c a
  obtain ⟨e1, e2, e3, e4⟩ := c.spec.counts
  have em : (masks σ r : Prog Empty (fun _ => Unit) _) = masks σ y.r := by
    have (r : BatchReq Γ.N) : (masks σ r : Prog Empty (fun _ => Unit) _) =
      masks σ (⟨∅, none, r.kept, r.fresh, 0, List.replicate r.attempts.length default⟩ : BatchReq Γ.N) := by
      unfold masks; dsimp only; rw [List.length_replicate]
    rw [this r, this y.r, e1, e2, e4]
  unfold goLaw
  rw [e1, e2, e3, em]
  refine same _ fun k => same _ fun f => same _ fun g => ?_
  have ec : (rule J h).coins ⟨A, z, y.r⟩ (madeOf (rule J h) b r named v k f g) =
      (((J A).ρ (h A)).coins z (madeOf ((J A).ρ (h A)) 0 y.r named
        ((J A).π.reading.start ((J A).ρ (h A)) B.req.prog B.car) k f g)).map (⟨A, ·⟩) := by
    rw [c.made]; rfl
  rw [ec]
  erw [PMF.bind_map]
  exact same _ fun ω => same _ fun ζ => .pure ⟨c.laid k f g hA ω ζ σ, off_laid⟩
end ExactSeeds.Robust.Join.Proof.Backs
