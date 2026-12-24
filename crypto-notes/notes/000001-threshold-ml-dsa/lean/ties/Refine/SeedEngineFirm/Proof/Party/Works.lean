import Refine.SeedEngineFirm.Proof.Party.Kits
/-! # Firm parties: the calls on claims in work -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives)
open seed_engine.program.firm (Test Tallied Last)
variable {P : Plan} {t : Test} {c : Tallied} {s : store.Store} {y : Mem} {u : check.slots.Sides} {σ : Spread}

theorem test_ring (F : FirmOk P) (h : TestIn P c t) : t.ring = .K ∨ t.ring = .F ∨ t.ring = .P26 ∨ ∃ a, t.ring = .L a := by
  rcases h.rules with r | r | r | ⟨-, r⟩
  exacts [.inl r.ring, .inr (.inl r.ring), .inr (.inr (.inl r.ring)), .inr (.inr (.inr ⟨_, r.ring⟩))]

theorem first_spec (B : Below) (W : Words64) (F : FirmOk P) (h : TestIn P c t) (S : Stands P s y) (th : Slots.RowsThere P t y)
    {st τ} (g : Gives st τ 0) (e : Spread.first P t y τ = some σ) (w : U64) :
    check.slots.Spread.new P t s st w ⦃ a _ => Spread.Held P t 0 a σ ⦄ := by
  have go {R T : Type} [CommRing R] {C : Field R T} {mk} (K : Kit C mk P t) {inj : Slots.Claims R → Spread}
      (e : (Slots.first C P t y false τ 0).map (inj ·.1) = some σ) (hold : ∀ v a, Slots.Sides C P t 0 v.val a → Spread.Held P t 0 (mk v) (inj a)) :
      check.slots.Spread.new P t s st w ⦃ a _ => Spread.Held P t 0 a σ ⦄ := by
    obtain ⟨⟨a, j⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    refine spec_mono ((K.calls t K.rules s y S).1 st τ 0 w a j th g e') ?_
    rintro ⟨_, _⟩ ⟨⟨v, rfl, hv⟩, -⟩
    exact hold v a hv
  rcases test_ring F h with r | r | r | ⟨a, r⟩ <;> simp only [Spread.first, r] at e
  · exact go (kitK B W h r) e fun _ _ hv => ⟨r, hv⟩
  · exact go (kitF B W h r) e fun _ _ hv => ⟨r, hv⟩
  · exact go (kitP B W h r) e fun _ _ hv => ⟨r, hv⟩
  · exact go (kitL B W F h r) (inj := .l a.val) e fun _ _ hv => ⟨⟨a, r, rfl⟩, hv⟩

/-- The four cases of claims that the code holds, each with the facts on its field. -/
theorem held_cases (B : Below) (W : Words64) (F : FirmOk P) (h : TestIn P c t) {l : ℕ} (H : Spread.Held P t l u σ)
    {Q : check.slots.Sides → Spread → Prop}
    (k : ∀ v a, Kit fieldK .K P t → t.ring = .K → Slots.Sides fieldK P t l v.val a → Q (.K v) (.k a))
    (f : ∀ v a, Kit fieldF .F P t → t.ring = .F → Slots.Sides fieldF P t l v.val a → Q (.F v) (.f a))
    (p : ∀ v a, Kit fieldP .P P t → t.ring = .P26 → Slots.Sides fieldP P t l v.val a → Q (.P v) (.p a))
    (w : ∀ (n : Usize) v a, Kit (fieldL (deg P) n.val) .L P t → t.ring = .L n → Slots.Sides (fieldL (deg P) n.val) P t l v.val a →
      Q (.L v) (.l n.val a)) : Q u σ := by
  rcases σ with a | a | a | ⟨n, a⟩ <;> cases u <;> simp only [Spread.Held] at H
  · exact k _ _ (kitK B W h H.1) H.1 H.2
  · exact f _ _ (kitF B W h H.1) H.1 H.2
  · exact p _ _ (kitP B W h H.1) H.1 H.2
  · obtain ⟨⟨b, r, rfl⟩, H⟩ := H
    exact w b _ _ (kitL B W F h r) r H

theorem values_spec (B : Below) (W : Words64) (F : FirmOk P) (h : TestIn P c t) (S : Stands P s y) (l me : Usize)
    (H : Spread.Held P t l.val u σ) (hl : l.val < t.blocks.val.length) (th : Slots.GroupsThere P t y l.val) (hm : me.val < P.terms.n.val)
    {β : Type} {f : store.Data → Result β} {post : β → Prop}
    (next : ∀ d, IsVec (deg P) 1 t.ring (2 * Slots.blocks t l.val - 2) d (σ.values P t y l.val me.val) → f d ⦃ post ⦄) :
    (do let d ← check.slots.Spread.values u P t s l me; let d' ← run.firm.cut d t.ring; f d') ⦃ post ⦄ := by
  have go {R T : Type} [CommRing R] {C : Field R T} {mk} (K : Kit C mk P t) v a (hv : Slots.Sides C P t l.val v.val a)
      (next : ∀ d, IsVec (deg P) 1 t.ring (2 * Slots.blocks t l.val - 2) d (C.wrap (Slots.values C P t a y l.val me.val)) → f d ⦃ post ⦄) :
      (do let d ← check.slots.Spread.values (mk v) P t s l me; let d' ← run.firm.cut d t.ring; f d') ⦃ post ⦄ :=
    spec_bind (((K.calls t K.rules s y S).2.1 l v a hl hv th).1 me hm) fun d hd =>
      spec_bind (K.cut d _ hd) fun d' h' => next d' (by simpa [Slots.values] using h')
  revert next
  exact held_cases B W F h H (Q := fun u σ => (∀ d, IsVec (deg P) 1 t.ring (2 * Slots.blocks t l.val - 2) d (σ.values P t y l.val me.val) → f d ⦃ post ⦄) →
    (do let d ← check.slots.Spread.values u P t s l me; let d' ← run.firm.cut d t.ring; f d') ⦃ post ⦄)
    (fun v a K _ => go K v a) (fun v a K _ => go K v a) (fun v a K _ => go K v a) fun _ v a K _ => go K v a

theorem left_spec (B : Below) (W : Words64) (F : FirmOk P) (h : TestIn P c t) (S : Stands P s y) (H : Spread.Held P t t.blocks.val.length u σ)
    {a : Last} (ha : a ∈ t.lasts.val) {β : Type} {f : store.Data → Result β} {post : β → Prop}
    (next : ∀ d, IsVec (deg P) 1 t.ring 1 d (σ.left P y a.slot.val) → f d ⦃ post ⦄) :
    (do let d ← check.slots.Spread.left u a.slot; let d' ← run.firm.cut d t.ring; f d') ⦃ post ⦄ := by
  have go {R T : Type} [CommRing R] {C : Field R T} {mk} (K : Kit C mk P t) v b (hv : Slots.Sides C P t t.blocks.val.length v.val b)
      (next : ∀ d, IsVec (deg P) 1 t.ring 1 d (C.wrap [Slots.left C b y a.slot.val]) → f d ⦃ post ⦄) :
      (do let d ← check.slots.Spread.left (mk v) a.slot; let d' ← run.firm.cut d t.ring; f d') ⦃ post ⦄ :=
    spec_bind (((K.calls t K.rules s y S).2.2.1 v b hv).1 a ha) fun d hd => spec_bind (K.cut d _ hd) next
  revert next
  exact held_cases B W F h H (Q := fun u σ => (∀ d, IsVec (deg P) 1 t.ring 1 d (σ.left P y a.slot.val) → f d ⦃ post ⦄) →
    (do let d ← check.slots.Spread.left u a.slot; let d' ← run.firm.cut d t.ring; f d') ⦃ post ⦄)
    (fun v a K _ => go K v a) (fun v a K _ => go K v a) (fun v a K _ => go K v a) fun _ v a K _ => go K v a

theorem fold_spec (B : Below) (W : Words64) (F : FirmOk P) (h : TestIn P c t) (S : Stands P s y) (l : Usize) (H : Spread.Held P t l.val u σ)
    (hl : l.val < t.blocks.val.length) (th : Slots.GroupsThere P t y l.val) (tk : Slots.KeptThere P t y l.val) {st τ b} (g : Gives st τ 0)
    (e : σ.fold P t y l.val τ = some b) : check.slots.Spread.fold u P t s l st ⦃ o u' _ =>
      o = b.isSome ∧ b.elim (u' = u) (Spread.Held P t (l.val + 1) u') ⦄ := by
  have go {R T : Type} [CommRing R] {C : Field R T} {mk} (K : Kit C mk P t) {inj : Slots.Claims R → Spread} v a
      (hv : Slots.Sides C P t l.val v.val a) (hold : ∀ v a, Slots.Sides C P t (l.val + 1) v.val a → Spread.Held P t (l.val + 1) (mk v) (inj a))
      (e : (Slots.fold C P t a y l.val τ 0).map (·.1.map inj) = some b) : check.slots.Spread.fold (mk v) P t s l st ⦃ o u' _ =>
        o = b.isSome ∧ b.elim (u' = mk v) (Spread.Held P t (l.val + 1) u') ⦄ := by
    obtain ⟨⟨r, j⟩, e', rfl⟩ := Option.map_eq_some_iff.1 e
    refine spec_mono (((K.calls t K.rules s y S).2.1 l v a hl hv th).2 st τ 0 r j tk g e') ?_
    rintro ⟨o, u', _⟩ ⟨-, q⟩
    cases r with
    | none => exact q
    | some r => obtain ⟨q, v', rfl, hv'⟩ := q; exact ⟨q, hold v' r hv'⟩
  revert e
  exact held_cases B W F h H (Q := fun u σ => σ.fold P t y l.val τ = some b → check.slots.Spread.fold u P t s l st ⦃ o u' _ =>
      o = b.isSome ∧ b.elim (u' = u) (Spread.Held P t (l.val + 1) u') ⦄)
    (fun v a K r hv => go K v a hv fun _ _ q => ⟨r, q⟩) (fun v a K r hv => go K v a hv fun _ _ q => ⟨r, q⟩)
    (fun v a K r hv => go K v a hv fun _ _ q => ⟨r, q⟩) fun n v a K r hv => go K (inj := .l n.val) v a hv fun _ _ q => ⟨⟨n, r, rfl⟩, q⟩

theorem total_spec (B : Below) (W : Words64) (F : FirmOk P) (h : TestIn P c t) (S : Stands P s y) (H : Spread.Held P t t.blocks.val.length u σ)
    (th : Slots.BlindsThere P t y) (me : Usize) (hm : me.val < P.terms.n.val) {gd wd : store.Data} {gap word : Vec} {n : ℕ}
    (hg : IsVec (deg P) 1 (widened t.ring) n gd gap) (hw : IsVec (deg P) 1 (widened t.ring) 1 wd word) (tw : word.There) :
    check.slots.Spread.terms u P t s me gd ⦃ d => (do let a ← check.slots.sum P me d wd; run.firm.cut a t.ring) ⦃ o =>
      IsVec (deg P) 1 t.ring 1 o (σ.total P t y me.val gap word) ∧ (σ.total P t y me.val gap word).There ⦄ ⦄ := by
  have go {R T : Type} [CommRing R] {C : Field R T} {mk} (K : Kit C mk P t) v a (hv : Slots.Sides C P t t.blocks.val.length v.val a)
      (no : C.values .none = []) : check.slots.Spread.terms (mk v) P t s me gd ⦃ d =>
        (do let a ← check.slots.sum P me d wd; run.firm.cut a t.ring) ⦃ o =>
          IsVec (deg P) 1 t.ring 1 o (C.wrap [Spread.totalIn P t y C a me.val gap word]) ⦄ ⦄ := by
    have g : C.Holds gd (C.values gap) ∨ gd = .None ∧ C.values gap = [] := by
      by_cases e : gap = .none
      · subst e; exact .inr ⟨hg.none, no⟩
      · exact .inl (K.read _ _ _ hg e).1
    obtain ⟨w1, w2⟩ := K.read _ _ _ hw tw
    obtain ⟨z, e⟩ := List.length_eq_one_iff.1 w2
    refine spec_mono (((K.calls t K.rules s y S).2.2.1 v a hv).2 me gd _ hm th g) fun d hd => ?_
    refine spec_bind ((K.calls t K.rules s y S).2.2.2 me d _ wd z hm (.inl hd) (e ▸ w1)) fun b hb => ?_
    simpa [Spread.totalIn, e] using K.cut b _ hb
  have up {d} {v : Vec} (t' : v.There) (q : (do let a ← check.slots.sum P me d wd; run.firm.cut a t.ring) ⦃ o => IsVec (deg P) 1 t.ring 1 o v ⦄) :
      (do let a ← check.slots.sum P me d wd; run.firm.cut a t.ring) ⦃ o => IsVec (deg P) 1 t.ring 1 o v ∧ v.There ⦄ := spec_mono q fun _ q => ⟨q, t'⟩
  exact held_cases B W F h H (Q := fun u σ => check.slots.Spread.terms u P t s me gd ⦃ d =>
      (do let a ← check.slots.sum P me d wd; run.firm.cut a t.ring) ⦃ o =>
        IsVec (deg P) 1 t.ring 1 o (σ.total P t y me.val gap word) ∧ (σ.total P t y me.val gap word).There ⦄ ⦄)
    (fun v a K _ hv => spec_mono (go K v a hv rfl) fun _ => up nofun) (fun v a K _ hv => spec_mono (go K v a hv rfl) fun _ => up nofun)
    (fun v a K _ hv => spec_mono (go K v a hv rfl) fun _ => up nofun) fun _ v a K _ hv => spec_mono (go K v a hv rfl) fun _ => up nofun

end Refine.SeedEngineFirm.Proof
