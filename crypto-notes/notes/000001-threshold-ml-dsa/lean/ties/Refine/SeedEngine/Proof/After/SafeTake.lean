import Refine.SeedEngine.Proof.After.SafeGood
/-! # A run after the message: take finds what it reads, and keeps the invariant -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.SafeRun
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {m m' : Mem} {x : Online} {k : keys.Keys}

theorem Mems.read (hp : Framed P) (F : FlowRun P) {d c s : ℕ} (h : Mems P m d c s) (hd : d + 1 ≤ rounds P)
    (r : Read P m m' (· ∈ places P (d + 1))) : Mems P m' (d + 1) c s := by
  have mem {p : ℕ} := hp.mem_places (r := d + 1) (by omega) hd (p := p)
  refine ⟨fun w f du => ?_, fun w a b t => ?_, fun p hp' t st u hu => ?_, r.bits h.bits, r.stars.trans h.stars⟩
  · by_cases c : (node P w).op = .Shown ∧ (node P w).ready.val = d + 1
    · obtain ⟨s, hs, ho⟩ := F.shown w f.1 c.1
      obtain ⟨p, hp', rfl⟩ := exists_step hs
      obtain ⟨o, ho', rfl⟩ := Option.map_eq_some_iff.1 ho
      exact r.outs p (mem.2 ⟨hp', by rw [← (out_facts (hp.steps p hp') ho').2.2.2]; exact c.2⟩) o ho'
    · refine r.points w (Stays.free f) (h.wires w f (du.imp_right fun du => ⟨du.1, ?_⟩))
      have := du.2; have : _ ≠ _ := fun t => c ⟨du.1, t⟩; omega
  · rw [r.masks w (IsMask.drawn a) fun p hp' e => by have := t _ (step_mem (mem.1 hp').1) e; have := (mem.1 hp').2; omega]
    exact h.masks w a b fun u hu e => by have := t u hu e; omega
  · by_cases c : (step P p).round.val = d + 1
    · exact r.stored p (mem.2 ⟨hp', c⟩) st u hu
    · exact r.publics _ (h.publics p hp' (by omega) st u hu)

theorem fold_fine {d s : ℕ} (R : Running x.plan) (D : Due x.plan x.pending d (Open x.plan (d + 1) s))
    (G : ∀ z, IsRing x.plan z → (foldsAt x.plan z.1 z.2).weighed.val ≤ d → ∀ l, Check.GroupsThere x.plan (foldsAt x.plan z.1 z.2) x.mem l)
    (K : ∀ p < x.plan.steps.val.length, (step x.plan p).round.val = d + 1 → ∀ o ∈ (step x.plan p).out, (x.mem.points o.val).There)
    (t : Tape) (i : ℕ) : Fine (x.fold (d + 1) t i) fun b => b.1 → Due x.plan b.2.1 (d + 1) (Open x.plan (d + 1) s) := by
  unfold Online.fold
  refine (Fine.foldlM _ _ (fun u (b : Bool × List Pending × ℕ) => b.1 → b.2.1.map key = u.map key ∧ ∀ a ∈ b.2.1,
    a.level = min (d + 1 - (a.folds x.plan).weighed.val) (a.folds x.plan).blocks.val.length) _ (by simp) ?_).mono
    fun b h g => ⟨(h g).1 ▸ D.sorted, (h g).1 ▸ D.keys, (h g).2⟩
  intro u c v e a I
  have mem : c ∈ x.pending := by simp [e]
  obtain ⟨z, w, -⟩ := D.has mem
  have lv := D.level c mem
  have pl : Placed x.plan (c.folds x.plan) := z.placed R
  have w : (c.folds x.plan).weighed.val < d + 1 := w
  have cnt := pl.count
  have snoc {c' : Pending} (g : a.1) (e : key c' = key c)
      (l : c'.level = min (d + 1 - (c.folds x.plan).weighed.val) (c.folds x.plan).blocks.val.length) :
      (a.2.1 ++ [c']).map key = (u ++ [c]).map key ∧ ∀ b ∈ a.2.1 ++ [c'],
        b.level = min (d + 1 - (b.folds x.plan).weighed.val) (b.folds x.plan).blocks.val.length := by
    refine ⟨by simp [(I g).1, e], fun b hb => (List.mem_append.1 hb).elim ((I g).2 b) fun hb => ?_⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [List.mem_singleton.1 hb, l, Pending.folds, Pending.folds, e1, e2]
  dsimp only
  split
  swap
  · exact .pure nofun
  rename_i g
  refine .need w ?_
  split
  swap
  · exact .pure fun _ => snoc g rfl (by omega)
  rename_i le
  have el : c.level = d + 1 - (c.folds x.plan).weighed.val - 1 := by omega
  refine .need ⟨el, G _ z (by exact Nat.le_of_lt_succ w) _, ?_⟩ ((Fine.any _).bind fun b _ => .pure fun sm => ?_)
  · obtain ⟨p1, p2, p3⟩ := pl.level c.level (by omega)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S⟩ := R.plain.1.steps _ p1
    rw [p2] at S
    obtain ⟨⟨_, o, _, -, eo, -⟩, -⟩ := S
    rw [Check.KeptThere, Check.keptAt, eo]
    exact K _ p1 (by omega) o eo
  · obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 sm
    rw [eσ]
    exact snoc g rfl (by dsimp only [Option.elim]; omega)

theorem judged_keeps (x : Online) (n : ℕ) (b : Bytes) : ∃ kept, (x.judged n b).2 = { x with kept } := by
  unfold Online.judged
  split
  · exact ⟨_, rfl⟩
  split <;> exact ⟨_, rfl⟩

/-- After an inner step of take. -/
def Took (a : Online.Move Unit) : Prop := Core a.2 ∧ ∀ u, a.1 = .ok u → At a.2 a.2.done a.2.done
theorem taken_fine (G : Good x) (s : x.stage = .Sent) (reply : Bytes) : Fine (x.taken reply) Took := by
  obtain ⟨C, G⟩ := G
  rw [s] at G
  obtain ⟨d, M, wa, D, na, -⟩ := G
  obtain ⟨R, F, me, -⟩ := id C
  have hp := R.plain.1
  unfold Online.taken
  dsimp only
  split
  · exact .pure ⟨C, by simp⟩
  split
  · exact .pure ⟨C, by simp⟩
  rename_i ok
  replace ok : ∀ i < (places x.plan (x.done + 1)).length, (x.openedAt reply i).isSome :=
    fun i hi => Option.isSome_iff_ne_none.2 fun c => ok ⟨i, hi, c⟩
  have mem {p : ℕ} := hp.mem_places (r := x.done + 1) (by omega) d (p := p)
  have r := read_all (m := x.mem) hp F (places x.plan (x.done + 1)) (fun p h => (mem.1 h).1)
    ((hp.places_sorted (by omega) d).imp Nat.ne_of_lt) (x.openedAt reply) (fun i _ => ⟨_, _, rfl⟩) (fun p h a ha => by
      obtain ⟨h1, h2⟩ := mem.1 h
      obtain ⟨a1, a2, a3⟩ := (F.masks p h1).2 a ha
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, -⟩ := hp.steps p h1
      rw [← (hm a ha).1.2.1]
      refine M.masks _ a1 (h2 ▸ a2) fun t ht e => ?_
      obtain ⟨q, hq, rfl⟩ := exists_step ht
      obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 e
      rw [a3 q hq (UScalar.eq_of_val_eq e ▸ hb), h2]; omega) _ le_rfl ok
  rw [List.take_length] at r
  have e : x.afterReply reply = (List.range (places x.plan (x.done + 1)).length).foldl (init := x.mem) fun m i =>
      Party.shows x.plan (places x.plan (x.done + 1))[i]! ((x.openedAt reply i).getD default) m := by
    rw [Party.afterReply, List.takeWhile_eq_self_iff.2 fun i hi => ok i (List.mem_range.1 hi)]
  rw [← e] at r
  generalize oracle _ _ = t
  generalize hy : Online.judged _ _ _ = y
  obtain ⟨kept, ek⟩ := hy ▸ judged_keeps _ (x.done + 1) reply
  obtain ⟨o, y⟩ := y
  dsimp only at ek ⊢
  subst ek
  split
  · rename_i n; exact .pure ⟨⟨R, F, me, d⟩, fun u e => absurd e n⟩
  refine (fold_fine (x := { x with mem := x.afterReply reply, g := _, done := x.done + 1, kept }) R D (fun z hz w l _ a ha => ?_)
    (fun p hp' e o ho => r.outs p (mem.2 ⟨hp', e⟩) o ho) t 64).bind fun b hb => .pure ⟨⟨R, F, me, d⟩, fun u e => ?_⟩
  · obtain ⟨i, hi, p, hq, e⟩ := ha
    have hw : a ∈ rowWires (line x.plan i) := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨p, hq, by rcases e with rfl | rfl <;> simp⟩)))
    exact r.points a (Stays.free (((hz.inTime F).rows i (List.mem_append_left _ hi)).1 a hw).1)
      (row_there M wa F hz w (List.mem_append_left _ hi) hw)
  · refine ⟨M.read hp F d r, ⟨wa.1, fun w a b => (wa.2 w a b).imp (r.points w (Stays.free a)) fun c => ?_⟩, hb ?_, na, fun _ => rfl⟩
    · have : max (node x.plan w).ready.val (x.done + 1) = max (node x.plan w).ready.val x.done := by omega
      dsimp only
      rwa [this]
    · by_contra c
      simp [c] at e

theorem take_fine (G : Good x) (reply : Bytes) : Fine (x.take k reply) fun a => Good a.2 := by
  unfold Online.take
  refine .map (Fine.mono (Q := Took) ?_ fun a t => good_ends (a := (a.1, { a.2 with stage := .Ready })) t.1 fun u e =>
    ⟨t.1, let A := t.2 u e; ⟨A.mems, A.waits, A.due, A.names, A.coins⟩⟩)
  split
  · rename_i c
    unfold Online.takenTagged
    split
    · exact .pure ⟨G.1, by simp⟩
    · exact taken_fine G c.2 _
  · exact .pure ⟨G.1, by simp⟩

end Refine.SeedEngine.Batch.Proof.SafeRun
