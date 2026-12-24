import Refine.SeedEngineFirm.Proof.Safe.Mem
/-! # Firm parties: what a reply adds to memory -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {m m' : Mem}

/-- A reply moves the masks in A, gives the wires in B and stores the public vectors in U. -/
structure Read (P : Plan) (m m' : Mem) (A B U : ℕ → Prop) : Prop where
  points : ∀ w, ¬ A w → (m.points w).There → (m'.points w).There
  values : ∀ w, ¬ A w → (m.values w).There → (m'.values w).There
  same : ∀ w, ¬ A w → ¬ B w → m'.points w = m.points w
  outs : ∀ w, B w → (m'.points w).There
  publics : ∀ u, (m.publics u).There → (m'.publics u).There
  stored : ∀ u, U u → (m'.publics u).There
  shaped : Shaped P m'
  stars : m'.stars = m.stars
theorem Read.congr {A B U A' B' U' : ℕ → Prop} (h : Read P m m' A B U) (a : ∀ w, A w → A' w) (b : ∀ w, B w ↔ B' w) (u : ∀ w, U' w → U w) :
    Read P m m' A' B' U' :=
  ⟨fun w n => h.points w fun t => n (a w t), fun w n => h.values w fun t => n (a w t),
    fun w n n' => h.same w (fun t => n (a w t)) fun t => n' ((b w).1 t), fun w t => h.outs w ((b w).2 t), h.publics,
    fun w t => h.stored w (u w t), h.shaped, h.stars⟩
theorem read_foldl {α : Type} (f : Mem → α → Mem) (A B U : α → ℕ → Prop) (l : List α)
    (one : ∀ a ∈ l, ∀ m, Shaped P m → (∀ w, A a w → (m.points w).There) → Read P m (f m a) (A a) (B a) (U a))
    (apart : l.Pairwise fun a b => ∀ w, A b w → ¬ A a w) (out : ∀ a ∈ l, ∀ b ∈ l, ∀ w, B a w → ¬ A b w)
    (m : Mem) (s : Shaped P m) (t : ∀ a ∈ l, ∀ w, A a w → (m.points w).There) :
    Read P m (l.foldl f m) (fun w => ∃ a ∈ l, A a w) (fun w => ∃ a ∈ l, B a w) fun w => ∃ a ∈ l, U a w := by
  induction l generalizing m with
  | nil => exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ _ => rfl, by simp, fun _ h => h, by simp, s, rfl⟩
  | cons a l ih =>
    obtain ⟨new, apart⟩ := List.pairwise_cons.1 apart
    have r := one a (by simp) m s (t a (by simp))
    have r' := ih (fun b hb => one b (by simp [hb])) apart (fun b hb c hc => out b (by simp [hb]) c (by simp [hc])) _ r.shaped
      fun b hb w e => r.points w (new b hb w e) (t b (by simp [hb]) w e)
    have cut {A : α → ℕ → Prop} {w} (n : ¬ ∃ b ∈ a :: l, A b w) : ¬ A a w ∧ ¬ ∃ b ∈ l, A b w := by simpa only [List.mem_cons, exists_eq_or_imp, not_or] using n
    refine ⟨fun w n h => r'.points w (cut n).2 (r.points w (cut n).1 h), fun w n h => r'.values w (cut n).2 (r.values w (cut n).1 h),
      fun w n n' => (r'.same w (cut n).2 (cut n').2).trans (r.same w (cut n).1 (cut n').1), fun w ⟨b, hb, e⟩ => ?_,
      fun u h => r'.publics u (r.publics u h), fun u ⟨b, hb, e⟩ => ?_, r'.shaped, r'.stars.trans r.stars⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact r'.points w (fun ⟨c, hc, q⟩ => out b (by simp) c (by simp [hc]) w e q) (r.outs w e)
      · exact r'.outs w ⟨b, hb, e⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact r'.publics u (r.stored u e)
      · exact r'.stored u ⟨b, hb, e⟩

theorem move_read {e : Vec} {a : Wire × Wire} (he : Shape (node P a.1.val).ring e) (r : (node P a.2.val).ring = (node P a.1.val).ring)
    (s : Shaped P m) (t : (m.points a.1.val).There) :
    Read P m { m with points := update (if P.run then m.points else update m.points a.1.val .none) a.2.val ((m.points a.1.val).add e)
                      values := update m.values a.1.val .none } (a.1.val = ·) (a.2.val = ·) fun _ => False := by
  have sv := (s.points _ t).add he
  have keep {w} (n : a.1.val ≠ w) : (if P.run then m.points else update m.points a.1.val .none) w = m.points w := by
    split
    exacts [rfl, update_of_ne n.symm ..]
  refine ⟨fun w n h => there_update sv.there (keep n ▸ h), fun w n h => by simpa [update_of_ne (Ne.symm n)] using h,
    fun w n n' => (update_of_ne (Ne.symm n') ..).trans (keep n), fun w q => by simpa [← q] using sv.there, fun _ h => h, nofun,
    ⟨shape_update (fun _ => r ▸ sv) ?_, fun w q h => ?_, s.publics⟩, rfl⟩
  · split
    exacts [s.points, shape_update (fun c => absurd rfl c) s.points]
  · by_cases c : w = a.1.val
    · subst c; simp [Vec.There] at h
    · simp only [update_of_ne c] at h ⊢; exact s.values w q h

theorem shows_read (h : FirmOk P) {p v b e} (hp : p < P.steps.val.length) (o : Party.opened (step P p) v b = some e) (s : Shaped P m)
    (t : ∀ w, (∃ a ∈ moves (step P p), a.1.val = w) → (m.points w).There) : Read P m (shows P p e.1 m)
      (fun w => ∃ a ∈ moves (step P p), a.1.val = w) (fun w => ∃ a ∈ moves (step P p), a.2.val = w)
      fun u => ∃ a ∈ (step P p).public, a.val = u := by
  have F := flows h
  have se := (opened_facts (h.steps p hp) o).1 (has_public h hp)
  have r := read_foldl (P := P) _ (fun a => (a.1.val = ·)) (fun a => (a.2.val = ·)) (fun _ _ => False) (moves (step P p))
    (fun a ha m s t => let W := F.wires p hp a ha; move_read (e := e.1) (W.1.2.1 ▸ se) (W.2.1.2.1.trans W.1.2.1.symm) s (t _ rfl))
    ((List.pairwise_map.1 (F.nodup p hp)).imp fun n w e1 e2 => n (UScalar.eq_of_val_eq (e2.trans e1.symm)))
    (fun a ha b hb w e1 e2 => (F.mask_op hp hb).1 (e2 ▸ e1 ▸ (F.wires p hp a ha).2.2.1)) m s fun a ha w q => t w ⟨a, ha, q⟩
  refine ⟨r.points, r.values, r.same, r.outs, fun u q => there_put (fun _ => se.there) (r.publics u q), ?_,
    ⟨r.shaped.points, r.shaped.values, fun u => isK_put (fun a c q => ?_) (r.shaped.publics u)⟩, r.stars⟩
  · rintro _ ⟨a, ha, rfl⟩
    simpa [shows, show (step P p).public = some a from ha, put] using se.there
  · rw [(public_in (h.steps p hp) a c).1.2.1] at q
    exact (q ▸ se).bit

/-- The masks, wires and public vectors of round r. -/
def Masks (P : Plan) (r w : ℕ) : Prop := ∃ p < P.steps.val.length, (step P p).round.val = r ∧ ∃ a ∈ moves (step P p), a.1.val = w
def Outs (P : Plan) (r w : ℕ) : Prop := ∃ p < P.steps.val.length, (step P p).round.val = r ∧ ∃ a ∈ moves (step P p), a.2.val = w
def Replies (P : Plan) (r u : ℕ) : Prop := ∃ p < P.steps.val.length, (step P p).round.val = r ∧ ∃ a ∈ (step P p).public, a.val = u
theorem after_read {x : Member} (h : FirmOk x.plan) (hd : x.done < rounds x.plan) {reply : Bytes}
    (ok : ¬ ∃ i < (places x.plan (x.done + 1)).length, x.openedAt reply i = none) (s : Shaped x.plan x.mem)
    (t : ∀ w, Masks x.plan (x.done + 1) w → (x.mem.points w).There) : Read x.plan x.mem (x.afterPlaces reply)
      (Masks x.plan (x.done + 1)) (Outs x.plan (x.done + 1)) (Replies x.plan (x.done + 1)) := by
  have F := flows h
  replace ok : ∀ i < (places x.plan (x.done + 1)).length, (x.openedAt reply i).isSome :=
    fun i hi => Option.isSome_iff_ne_none.2 fun c => ok ⟨i, hi, c⟩
  have mem {p : ℕ} := h.mem_places (r := x.done + 1) (by omega) hd (p := p)
  have so := h.places_sorted (r := x.done + 1) (by omega) hd
  rw [Member.afterPlaces, List.takeWhile_eq_self_iff.2 fun i hi => ok i (List.mem_range.1 hi)]
  have eq (i) : ∃ b, x.openedAt reply i = Party.opened (step x.plan (places x.plan (x.done + 1))[i]!) x.me b := ⟨_, rfl⟩
  generalize places x.plan (x.done + 1) = l at *
  have at' {i} (hi : i ∈ List.range l.length) := mem.1 (bang_mem (List.mem_range.1 hi))
  have each (Q : ℕ → Prop) : (∃ i ∈ List.range l.length, Q l[i]!) ↔ ∃ p < x.plan.steps.val.length, (step x.plan p).round.val = x.done + 1 ∧ Q p := by
    refine ⟨fun ⟨i, hi, q⟩ => ⟨_, (at' hi).1, (at' hi).2, q⟩, fun ⟨p, a, b, q⟩ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem.2 ⟨a, b⟩)
    exact ⟨i, List.mem_range.2 hi, bang hi ▸ q⟩
  refine (read_foldl _ (fun i w => ∃ a ∈ moves (step x.plan l[i]!), a.1.val = w) (fun i w => ∃ a ∈ moves (step x.plan l[i]!), a.2.val = w)
    (fun i u => ∃ a ∈ (step x.plan l[i]!).public, a.val = u) _ (fun i hi m s t => ?_) ?_ ?_ _ s fun i hi w q =>
      t w ((each fun p => ∃ a ∈ moves (step x.plan p), a.1.val = w).1 ⟨i, hi, q⟩)).congr
    (fun w => (each fun p => ∃ a ∈ moves (step x.plan p), a.1.val = w).1) (fun w => each fun p => ∃ a ∈ moves (step x.plan p), a.2.val = w)
    fun w => (each fun p => ∃ a ∈ (step x.plan p).public, a.val = w).2
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (ok i (List.mem_range.1 hi))
    rw [he]
    exact shows_read h (at' hi).1 ((eq i).choose_spec ▸ he) s t
  · refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj lt w ⟨a, ha, e1⟩ ⟨b, hb, e2⟩ => ?_
    have := F.once _ (at' hj).1 _ (at' hi).1 a ha b hb (e1.trans e2.symm)
    rw [bang (List.mem_range.1 hi), bang (List.mem_range.1 hj)] at this
    exact (List.pairwise_iff_getElem.1 so i j _ _ lt).ne' this
  · rintro i hi j hj w ⟨a, ha, e1⟩ ⟨b, hb, e2⟩
    exact (F.mask_op (at' hj).1 hb).1 (e2 ▸ e1 ▸ (F.wires _ (at' hi).1 a ha).2.2.1)

end Refine.SeedEngineFirm.Proof.Safe
