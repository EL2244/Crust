import Refine.SeedEngine.Proof.Honest.Fills
/-! # Pads place by place, and their sum -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Pads
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan}

/-- The pad of place p among the places L, from place i of the stream on. -/
def pads (P : Plan) (t : Tape) : List ℕ → ℕ → ℕ → Vec
  | [], _, _ => .none
  | a :: L, i, p => (nextVec t i (step P a).ring (step P a).count.val).elim .none fun b => if p = a then b.1 else pads P t L b.2 p

theorem padded_at {t l plus} {v : ℕ → Vec} : ∀ {L : List ℕ} {i w}, L.Nodup → Party.padded t l plus (L.map (step P)) (L.map v) i = some w →
    w = L.map (fun p => if Sends (step P p) l then (v p).move plus (pads P t (L.filter fun a => Sends (step P a) l) i p) else v p) ∧
    ∀ p ∈ L, Sends (step P p) l → ∃ a b, nextVec t a (step P p).ring (step P p).count.val =
      some (pads P t (L.filter fun a => Sends (step P a) l) i p, b)
  | [], i, w, _, e => by simp [Party.padded] at e; simp [e]
  | a :: L, i, w, nd, e => by
    obtain ⟨na, nd⟩ := List.nodup_cons.1 nd
    simp only [List.map_cons, Party.padded] at e
    split at e
    · rename_i c
      obtain ⟨b, e1, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨w', e2, rfl⟩ := Option.map_eq_some_iff.1 e
      have e1 := (Option.filter_eq_some_iff.1 e1).1
      obtain ⟨h1, h2⟩ := padded_at nd e2
      have ne : ∀ p ∈ L, p ≠ a := fun p hp e => na (e ▸ hp)
      refine ⟨?_, fun p hp hs => ?_⟩
      · simp only [List.map_cons, List.filter_cons, c, decide_true, if_true, pads, e1, Option.elim_some, h1]
        congr 1
        exact List.map_congr_left fun p hp => by simp [ne p hp]
      · simp only [List.filter_cons, c, decide_true, if_true, pads, e1, Option.elim_some]
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨i, b.2, by simp [e1]⟩
        · simpa [ne p hp] using h2 p hp hs
    · rename_i c
      obtain ⟨w', e2, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨h1, h2⟩ := padded_at nd e2
      refine ⟨by simp [c, h1], fun p hp hs => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact absurd hs c
      · simpa [c] using h2 p hp hs

/-- The part v of place p after the pads a l of the holders l in O. -/
def moved (P : Plan) (me : ℕ) (a : ℕ → ℕ → Vec) (O : List ℕ) (p : ℕ) (v : Vec) : Vec :=
  O.foldl (fun v l => if Sends (step P p) l then v.move (me < l) (a l p) else v) v

theorem fold_at {T : ℕ → Tape} {me : ℕ} {L : List ℕ} (nd : L.Nodup) : ∀ {O : List ℕ} {v : ℕ → Vec} {w},
    O.foldlM (init := L.map v) (fun u l => Party.padded (T l) l (me < l) (L.map (step P)) u 0) = some w →
    w = L.map (fun p => moved P me (fun l => pads P (T l) (L.filter fun a => Sends (step P a) l) 0) O p (v p)) ∧
    ∀ l ∈ O, ∀ p ∈ L, Sends (step P p) l → ∃ a b, nextVec (T l) a (step P p).ring (step P p).count.val =
      some (pads P (T l) (L.filter fun a => Sends (step P a) l) 0 p, b)
  | [], v, w, e => by simp at e; simp [← e, moved]
  | l :: O, v, w, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨u, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨rfl, h2⟩ := padded_at nd e1
    obtain ⟨h3, h4⟩ := fold_at nd e
    refine ⟨by simpa [moved] using h3, fun l' hl => ?_⟩
    rcases List.mem_cons.1 hl with rfl | hl
    exacts [h2, h4 l' hl]

/-- Lane i of a vector, in all three rings. -/
def lane (v : Vec) (i : ℕ) : K × F × Fq := (v.ks.getD i 0, v.fs.getD i 0, v.qs.getD i 0)
section
variable {m planes planes' c : ℕ} {ring : Ring} {v w : Vec}
theorem lane_add (h : v.Fills m planes ring c) (h' : w.Fills m planes' ring c) (i : ℕ) : lane (v.add w) i = lane v i + lane w i := by
  obtain ⟨a, b, d⟩ := h.add_at h' i
  simp only [lane, a, b, d, Prod.mk_add_mk]
theorem lane_neg (v : Vec) (i : ℕ) : lane v.neg i = -lane v i := by
  obtain ⟨a, b, d⟩ := v.neg_at i
  simp only [lane, a, b, d, Prod.neg_mk]
theorem lane_zero (ring : Ring) (c i : ℕ) : lane (.zero ring c) i = 0 := by
  obtain ⟨a, b, d⟩ := Vec.zero_at ring c i
  simp only [lane, a, b, d, Prod.mk_zero_zero]
theorem lane_move (b : Bool) (h : v.Fills m planes ring c) (h' : w.Fills m planes' ring c) (i : ℕ) :
    lane (v.move b w) i = lane v i + if b then lane w i else -lane w i := by
  cases b
  · simpa [Vec.move, Vec.sub, lane_neg] using lane_add h h'.neg i
  · simpa [Vec.move] using lane_add h h' i
theorem lane_ext (h : v.Fills m planes ring c) (h' : w.Fills m planes' ring c) (e : ∀ i, lane v i = lane w i) : v = w :=
  h.ext h' (fun i _ => congrArg (·.1) (e i)) (fun i _ => congrArg (·.2.1) (e i)) fun i _ => congrArg (·.2.2) (e i)
theorem fold_add (hm : Degree m) {f : ℕ → Vec} : ∀ {L : List ℕ} {z : Vec}, z.Fills m 1 ring c → (∀ j ∈ L, (f j).Fills m 1 ring c) →
    (L.foldl (fun s j => s.add (f j)) z).Fills m 1 ring c ∧
      ∀ i, lane (L.foldl (fun s j => s.add (f j)) z) i = lane z i + (L.map fun j => lane (f j) i).sum
  | [], z, hz, _ => by simpa using hz
  | j :: L, z, hz, h => by
    have hj := h j (by simp)
    obtain ⟨a, b⟩ := fold_add hm (L := L) (hz.add hm (.inl rfl) hj) fun l hl => h l (by simp [hl])
    exact ⟨a, fun i => by rw [List.foldl_cons, b, lane_add hz hj, List.map_cons, List.sum_cons, add_assoc]⟩
theorem moved_lanes (hm : Degree m) {me p : ℕ} {a : ℕ → ℕ → Vec} : ∀ {O : List ℕ} {v : Vec}, v.Fills m 1 ring c →
    (∀ l ∈ O, Sends (step P p) l → (a l p).Fills m 1 ring c) → (moved P me a O p v).Fills m 1 ring c ∧ ∀ i, lane (moved P me a O p v) i =
      lane v i + (O.map fun l => if Sends (step P p) l then (if me < l then lane (a l p) i else -lane (a l p) i) else 0).sum
  | [], v, hv, _ => by simpa [moved] using hv
  | l :: O, v, hv, h => by
    have tail : ∀ l' ∈ O, Sends (step P p) l' → (a l' p).Fills m 1 ring c := fun l' hl => h l' (by simp [hl])
    by_cases s : Sends (step P p) l
    · have hl := h l (by simp) s
      obtain ⟨b, d⟩ := moved_lanes hm (me := me) (hv.move hm (.inl rfl) (me < l) hl) tail
      refine ⟨by simpa [moved, s] using b, fun i => ?_⟩
      have := d i
      rw [lane_move _ hv hl] at this
      simpa [moved, s, add_assoc] using this
    · obtain ⟨b, d⟩ := moved_lanes hm (me := me) hv tail
      exact ⟨by simpa [moved, s] using b, fun i => by simpa [moved, s] using d i⟩
end

/-- Pads that both ends draw alike cancel. -/
theorem cancel {A : Type} [AddCommGroup A] (S : Finset ℕ) (a : ℕ → ℕ → A) (h : ∀ j ∈ S, ∀ l ∈ S, j ≠ l → a j l = a l j) :
    ∑ j ∈ S, ∑ l ∈ S.erase j, (if j < l then a j l else -a j l) = 0 := by
  have e (j) (hj : j ∈ S) : ∑ l ∈ S.erase j, (if j < l then a j l else -a j l) =
      ∑ l ∈ S, (if j < l then a j l else 0) - ∑ l ∈ S, if l < j then a l j else 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase S _ hj]
    simp only [lt_irrefl, if_false, sub_zero, zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨ne, hl⟩ := Finset.mem_erase.1 hl
    rcases lt_or_gt_of_ne ne with c | c
    · simp [c, c.not_gt, h j hj l hl ne.symm]
    · simp [c, c.not_gt]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_comm, sub_self]

/-- A piece of a list of pieces. -/
theorem piece_flatMap {α : Type} (f : ℕ → List α) (B : List α) : ∀ (L : List ℕ) (i : ℕ), i < L.length →
    (((B ++ L.flatMap f).drop (B.length + ((L.take i).map fun p => (f p).length).sum)).take (f L[i]!).length) = f L[i]!
  | a :: L, 0, _ => by simp
  | a :: L, i + 1, h => by
    have := piece_flatMap f (B ++ f a) L i (by simpa using h)
    simpa [add_assoc] using this
  termination_by L => L.length

end Refine.SeedEngine.Batch.Proof.Pads
