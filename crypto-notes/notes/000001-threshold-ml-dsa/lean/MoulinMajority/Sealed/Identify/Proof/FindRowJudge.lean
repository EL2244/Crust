import MoulinMajority.Sealed.Identify.Proof.FindRowBase
import MoulinMajority.Sealed.Proof.Eval
import MoulinMajority.Proof.Findings.AuditRunEnd
/-! # The verdict on a row of the audit at a fixed table -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Row
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (pairOf)
open MoulinMajority.Find (RowEvent residues)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V : Type} {D : Form G V} (o : Table G)

theorem noDraw_at (x : Point G) : NoDraw (at' x) := fun _ => trivial
theorem eval_at (x : Point G) : eval o (at' x) = o (.inr x) := rfl
structure Dry {α : Type} (p : Reading G α) : Prop where out : NoDraw p
theorem Dry.pure {α : Type} (a : α) : Dry (pure a : Reading G α) := ⟨trivial⟩
theorem Dry.point (x : Point G) : Dry (at' x) := ⟨noDraw_at x⟩
theorem Dry.bind {α β : Type} {p : Reading G α} {f : α → Reading G β} (h : Dry p) (h' : ∀ a, Dry (f a)) : Dry (p >>= f) := ⟨noDraw_bind h.1 fun a => (h' a).1⟩
theorem Dry.map {α β : Type} {p : Reading G α} (f : α → β) (h : Dry p) : Dry (f <$> p) := ⟨noDraw_map f h.1⟩
theorem Dry.each {α : Type} {n : ℕ} {f : Fin n → Reading G α} (h : ∀ i, Dry (f i)) : Dry (each n f) := ⟨noDraw_each fun i => (h i).1⟩
theorem Dry.mapM {α β : Type} {f : α → Reading G β} (l : List α) (h : ∀ a, Dry (f a)) : Dry (l.mapM f) := ⟨noDraw_mapM (fun a => (h a).1) l⟩
theorem Dry.ite {α : Type} {c : Prop} {_ : Decidable c} {p q : Reading G α} (h : Dry p) (h' : Dry q) : Dry (if c then p else q) := by split <;> assumption
theorem dry_one {f : Dig → Reading G Bind} (h : ∀ u, Dry (f u)) : Dry (oneToOne f) := by
  unfold oneToOne; exact .map _ (.each fun _ => h _)
theorem eval_one (f : Dig → Reading G Bind) : eval o (oneToOne f) ↔ Injective fun u => eval o (f u) := by
  unfold oneToOne
  rw [eval_map, eval_each]
  exact (Fintype.equivFin Dig).symm.injective_comp fun u => eval o (f u)
theorem dry_binds (d : Shown G) : Dry d.binds := by
  unfold Shown.binds
  exact .map _ (.each fun _ => .ite (.bind (.mapM _ fun _ => dry_one fun _ => .point _) fun _ =>
    .bind (.mapM _ fun _ => dry_one fun _ => .point _) fun _ => .pure _) (.pure _))
theorem dry_meets (d : Shown G) : Dry d.meets := by
  unfold Shown.meets
  exact .map _ (.each fun _ => .ite (.bind (.mapM _ fun _ => .point _) fun _ => .bind (.mapM _ fun _ => .point _) fun _ => .pure _) (.pure _))
theorem dry_dither (u rid salt : Dig) (j : Party G) (k : Fin 64) : Dry (ditherRead u rid salt j k) := by
  unfold ditherRead; first | exact .point _ | exact .map _ (.point _)
theorem dry_own (d : Shown G) (i : Party G) : Dry (d.own i) := by
  unfold Shown.own
  exact .ite (.bind (.each fun _ => .ite (.bind (.point _) fun _ => .bind (.point _) fun _ => .pure _) (.pure _)) fun _ =>
    .bind (.each fun _ => .ite (dry_dither ..) (.pure _)) fun _ => .pure _) (.pure _)
theorem dry_entry (k : ℕ) (y : Held G) (test) : Dry (entry k y test) := by
  unfold entry
  cases y.shown.find? (·.h.no = k) with
  | none => exact .pure _
  | some d => exact .bind (dry_binds d) fun _ => .bind (dry_meets d) fun _ => .bind (.each (dry_own d)) fun _ => .pure _
theorem entry_at {k : ℕ} {y : Held G} {test} (h : eval o (entry k y test)) : ∃ d ∈ y.shown.find? (·.h.no = k),
    eval o d.binds ∧ eval o d.meets ∧ d.t.Batch ∧ test d fun i => eval o (d.own i) := by
  unfold entry at h
  rcases e : y.shown.find? (fun x => decide (x.h.no = k)) with _ | d <;> rw [e] at h
  · exact h.elim
  · simp only [Option.elim, eval_bind, eval_pure, eval_each] at h
    exact ⟨d, e, h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
theorem verdict_le {p : Reading G Prop} (n : Dry p) {q : Prop} (h : eval o p → q) : fixed o ((fun b => decide b) <$> p) true ≤ ind q := by
  rw [fixed_eval o (noDraw_map _ n.1), eval_map, PMF.pure_apply]
  unfold ind
  by_cases c : eval o p
  · rw [if_pos (h c)]; split_ifs <;> simp
  · rw [if_neg (by simp [c])]; exact zero_le
theorem chosen_eq {f : Dig → Bind} (inj : Injective f) (u : Dig) : chosen f (f u) = u := by
  have h : ∃ v, f v = f u := ⟨u, rfl⟩
  rw [chosen, dif_pos h]; exact inj h.choose_spec
theorem getD_map_idxOf {α β : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∈ l) (f : α → β) (b : β) : (l.map f).getD (l.idxOf a) b = f a := by
  have lt := List.idxOf_lt_length_of_mem h
  rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_idxOf]
variable {o} {d : Shown G} {i : Party G}
theorem seed_one (h : eval o d.binds) (hi : i ∈ d.t.parties) {c} (hc : c ∈ places d.t i) : Injective fun u => o (.inr (.bindSeed u (d.h.nonces i) i c)) := by
  simp only [Shown.binds, eval_map, eval_each] at h
  have := h i
  simp only [if_pos hi, eval_bind, eval_pure, eval_mapM, List.forall_mem_map, eval_one] at this
  exact this.1 c hc
theorem key_one (h : eval o d.binds) (hi : i ∈ d.t.parties) {j} (hj : j ∈ partners d.t i) : Injective fun u => o (.inr (.bindKey u d.h.rid (pairOf i j))) := by
  simp only [Shown.binds, eval_map, eval_each] at h
  have := h i
  simp only [if_pos hi, eval_bind, eval_pure, eval_mapM, List.forall_mem_map, eval_one] at this
  exact this.2 j hj
theorem meets_at (h : eval o d.meets) (hi : i ∈ d.t.parties) :
    (places d.t i).map (fun k => o (.inr (.bindSeed (d.seed i k) (d.h.nonces i) i k))) = d.h.seeds i ∧
    (partners d.t i).map (fun j => o (.inr (.bindKey (d.key i j) d.h.rid (pairOf i j)))) = d.h.keys i := by
  simp only [Shown.meets, eval_map, eval_each] at h
  have := h i
  simp only [if_pos hi, eval_bind, eval_pure, eval_mapM] at this
  exact this
theorem own_at (hi : i ∈ d.t.parties) : eval o (d.own i) =
    ⟨fun j => if j ∈ partners d.t i then (o (.inr (.streams (d.key i j) i j)), o (.inr (.streams (d.key i j) j i))) else 0,
      d.h.log.rounds.zipIdx.foldl (fun x y => d.t.receives y.2 x (y.1.2.priv i).received) 0,
      nth fun k => if k ∈ places d.t i then eval o (ditherRead (d.seed i k) d.h.rid d.h.salt i k) else 0⟩ := by
  simp only [Shown.own, if_pos hi, eval_bind, eval_each, eval_pure]
  congr 1
  · funext j; split_ifs <;> rfl
  · congr 1; funext k; split_ifs <;> rfl
theorem cands_le {t : Task G} (hb : t.Batch) : t.candidates ≤ 64 := by
  have : t.attempts ≤ 32 := by
    obtain ⟨ok, S, key, K, rfl⟩ := hb
    have := ok.2.2.2; dsimp only at this; simp only [Task.attempts]; omega
  have := Find.audits_le32 t this
  unfold Task.candidates; omega
theorem judges : Judges := fun G V D o' k y c hG => by
  refine ⟨verdict_le o' (dry_entry ..) fun h => ?_, fun o s u F off new => verdict_le o' (dry_entry ..) fun h => ?_⟩
  · obtain ⟨d, e, -⟩ := entry_at o' h
    exact ⟨d, List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
  obtain ⟨d, e, hb, hm, batch, x, hx, ev⟩ := entry_at o' h
  refine ⟨d, e, ?_⟩
  by_cases ext : Ext s d u
  swap; · exact .inl ext
  obtain ⟨et, en, er, es, ek, eu, y₁, hy₁, hh⟩ := ext
  refine .inr ⟨et ▸ batch, x, hx, ?_⟩
  by_cases aud : ∀ c ∈ x.2.broadcast.audited, c < s.t.candidates
  swap; · exact .inl aud
  refine .inr ?_
  rw [← et] at aud ⊢
  refine (Find.rowEvent_congr_lt d.t (Find.cands_pos batch) aud fun j hj k' hk => ?_).1 ev
  have pj : j ∈ d.t.parties := Find.mem_old_of_rounder hj
  have lt : k' < 64 := hk.trans_le (cands_le batch)
  have pl : (⟨k', lt⟩ : Fin 64) ∈ places d.t j := by simp [places, hj, hk]
  have m := meets_at hm pj
  have seed : d.seed j ⟨k', lt⟩ = seedOf o s j ⟨k', lt⟩ := by
    have fn : (fun w => o (.inr (.bindSeed w (s.h.nonces j) j ⟨k', lt⟩))) = fun w => o' (.inr (.bindSeed w (d.h.nonces j) j ⟨k', lt⟩)) :=
      funext fun w => by rw [en]; exact (off _ (by simp)).symm
    rw [seedOf, fn, ← es, ← m.1, ← et, getD_map_idxOf pl]
    exact (chosen_eq (seed_one hb pj pl) _).symm
  have key (i) (hi : i ∈ partners d.t j) : d.key j i = keyOf o s j i := by
    have fn : (fun w => o (.inr (.bindKey w s.h.rid (pairOf j i)))) = fun w => o' (.inr (.bindKey w d.h.rid (pairOf j i))) :=
      funext fun w => by rw [er]; exact (off _ (by simp)).symm
    rw [keyOf, fn, ← ek, ← m.2, ← et, getD_map_idxOf hi]
    exact (chosen_eq (key_one hb pj hi) _).symm
  let z : Party G → PartyState G := fun i => ⟨fun j => if j ∈ partners s.t i then
    (o (.inr (.streams (keyOf o s i j) i j)), o (.inr (.streams (keyOf o s i j) j i))) else 0, handedOf s i,
    nth fun c => dith i (F (seedOf o s i c, s.h.rid, i, c))⟩
  have same : residues d.t (fun i => eval o' (d.own i)) j k' = residues d.t z j k' := by
    refine Find.residues_deal hG batch hj (fun i _ => ?_) ?_ hk ?_ <;> rw [own_at pj]
    · simp only [z, ← et]
      split_ifs with hi
      · rw [key i hi, off _ (by simp), off _ (by simp)]
      · rfl
    · exact (Find.fold_deal j _ hy₁).trans (by rw [hh])
    · simp only [z, nth, dif_pos lt, if_pos pl]
      rw [seed, er, eu]; exact eval_dither (new ..)
  rw [same, et]; rfl
end MoulinMajority.Sealed.Identify.Row
