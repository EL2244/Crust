import DealtWrap.LowFirst.Proof.LoadBase
/-! # Two descriptions of a set that give the same shares -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open scoped ENNReal
set_option synthInstance.maxSize 4096
variable {S : Setting} {g : Ctx S} {j j' : Ideal S}
attribute [local irreducible] check lock onVec onDig

variable (g) in
structure Ring.Alike (p p' : Ring S) : Prop where
  members : p'.G.members = p.G.members
  star : p'.G.star = p.G.star
  holds : p'.G.holds = p.G.holds
  dg : p'.G.dg = p.G.dg
  outside : p'.G.outside = p.G.outside
  mac : p'.hs.1.1 = p.hs.1.1
  mac' : p'.hs.1.2.1 = p.hs.1.2.1
  raw : ∀ l, l ≠ p.G.star → p'.raw g l = p.raw g l
  total : p'.total g = p.total g
  form : p'.G.lowFirst = p.G.lowFirst
  lows : p'.lows g = p.lows g
namespace Ring.Alike
variable {p p' : Ring S} (e : Alike g p p')
theorem others_of (m : p'.G.members = p.G.members) (s : p'.G.star = p.G.star) (o : p'.G.outside = p.G.outside)
    (r : ∀ l, l ≠ p.G.star → p'.raw g l = p.raw g l) : p'.others g = p.others g := by
  rw [others, others, m, s, o, sum_congr rfl fun l hl => r l (ne_of_mem_erase hl)]
theorem others (e : Alike g p p') : p'.others g = p.others g := others_of e.members e.star e.outside e.raw
theorem key (e : Alike g p p') : p'.key g = p.key g := congrArg (·.1.2.2.2.1) e.total
theorem share (e : Alike g p p') : p'.share g = p.share g := funext fun l => by
  rw [Ring.share, Ring.share, e.star, e.total, e.others]
  split_ifs with c
  exacts [rfl, e.raw l c]
theorem real (e : Alike g p p') : p'.real g = p.real g := by rw [Ring.real, Ring.real, e.members, e.holds, e.total, e.dg, e.share, e.form,
  e.lows]
theorem spot (e : Alike g p p') (x recs w ht) (v : ∀ l, recs l ≠ none → p'.vector l = p.vector l) :
    let s : Spot S := ⟨p, x, recs, w, ht⟩; let s' : Spot S := ⟨p', x, recs, w, ht⟩
    s'.view g = s.view g := by
  intro s s'
  have kw : s'.kw = s.kw := by rw [Spot.kw, Spot.kw]; exact congrArg (_ + ∑ l ∈ honest ·, s.part l) e.members
  have raw (l) (hl : l ≠ p.G.star) : s'.raw g l = s.raw g l := by
    refine congrArg ((s.part l, x.xi l), ·) (?_ : s'.mask g l = s.mask g l)
    unfold Spot.mask
    rcases r : recs l with _ | ⟨q, rq, _ | _ | _⟩ <;> simp only [s, s', r]
    rw [v l (by simp [r]), e.raw l hl]; rfl
  have others : s'.others g = s.others g := by
    rw [Spot.others, Spot.others]
    show x.outside + ∑ l ∈ (honest p'.G.members).erase p'.G.star, _ = x.outside + ∑ l ∈ (honest p.G.members).erase p.G.star, _
    rw [e.members, e.star, sum_congr rfl fun l hl => raw l (ne_of_mem_erase hl)]
  have total (κ) : s'.totalAt κ = s.totalAt κ := by
    rw [Spot.totalAt, Spot.totalAt, kw]
    show (_, κ + onVec p'.hs.1.1 _ + onDig p'.hs.1.2.1 _) = (_, κ + onVec p.hs.1.1 _ + onDig p.hs.1.2.1 _)
    rw [e.mac, e.mac']
  have key : s'.key g = s.key g := by
    unfold Spot.key
    rw [others, total]
    simp only [s, s', e.star]
    rcases r : recs p.G.star with _ | ⟨q, rq, _ | _ | _⟩ <;> simp only
    rw [v _ (by simp [r]), e.others, e.total]
  refine view_of e.members e.star e.form (funext fun l => ?_) kw rfl rfl key rfl (fun _ _ => rfl) (free_congr e.star rfl rfl rfl)
  rw [Spot.share, Spot.share, key, total, others]
  show (if l = p'.G.star then _ else _) = if l = p.G.star then _ else _
  rw [e.star]
  split_ifs with c
  exacts [rfl, raw l c]
end Ring.Alike

/-- A change of one set's description that keeps its shares keeps the state of the protocol, but for the log. -/
theorem real_alike {h h' : Hid S} {n : SetNo S} {p p' : Ring S} (e : Ring.Alike g p p') (r : j.ring h n = some p)
    (r' : j'.ring h' n = some p') (off : ∀ m, m ≠ n → j'.ring h' m = j.ring h m) (st : j'.1.stores = j.1.stores)
    (rc : j'.1.log.records = j.1.log.records) (low : j'.2 = j.2) (hid : h'.2 = h.2)
    (v : ∀ a l, a.1 = n → j.1.log.records a l ≠ none → p'.vector l = p.vector l) :
    (j'.real g h').1 = { (j.real g h).1 with log := j'.1.log } ∧ j'.dealt g h' = j.dealt g h := by
  have a (m) : (j'.ring h' m).map (fun p => (p.real g, p.key g)) = (j.ring h m).map fun p => (p.real g, p.key g) := by
    by_cases c : m = n
    · subst c; rw [r, r', Option.map_some, Option.map_some, e.real, e.key]
    · rw [off m c]
  have b (a : Slot S) : (j'.spot h' a).map (Spot.view g) = (j.spot h a).map (Spot.view g) := by
    by_cases c : a.1 = n
    · simp only [Ideal.spot, c, r, r', st, rc, low, hid, Option.bind_some, Option.map_map]
      exact congrArg (Option.map · _) (funext fun x => e.spot _ _ _ _ fun l => v a l c)
    · simp only [Ideal.spot, off _ c, st, rc, low, hid]
  exact ⟨real_congr a b, dealt_congr a b⟩
end DealtWrap.LowFirst
