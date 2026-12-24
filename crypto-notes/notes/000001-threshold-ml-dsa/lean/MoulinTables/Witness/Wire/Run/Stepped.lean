import MoulinTables.Witness.Wire.Run.Told

/-! # A later request, as the clerk sees it -/
noncomputable section
namespace MoulinTables.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical Book
open MoulinCores (Chal)
open Honest (Guide)
variable {p : Profile} {R : Rings p} {H : Bytes → Out} {g : (z : Table R) → z.Val} {key : Key} {G : Guide p} {V : Vault p} {C C' : Finset p.Party}
  {ε : ℝ} {B B' : Book p} {T T' : Tally R} {o : Open p} {toss : Toss} {reply : List Fp} {more : ℕ}

theorem done_next : done (next o toss reply more) = o.view.total := by simp [done, View.total]
theorem sent_next : sent (next o toss reply more) = done o.view := by simp [sent, done]
theorem chal_next {i} (hi : i < o.view.total) : chalOf H key G (next o toss reply more) i = chalOf H key G o.view i := by
  simp only [chalOf, if_neg (Locks.steps_of_total hi.pos)]
theorem mask_next {i} (hi : i < o.view.total) : maskOf H key G V (next o toss reply more) i = maskOf H key G V o.view i := by
  simp only [maskOf, numberOf, chal_next hi]; rfl
theorem range_split {α : Type} (f : ℕ → α) (a b : ℕ) : (List.range (a + b)).map f = (List.range a).map f ++ (List.range' a b).map f :=
  (Honest.range_add' f a b).symm

variable {j : p.Party} {n : Name} (h : Told H g key G V C C' B T) (ho : B.lists j n = some o) (hl : reply.length = o.chals.length - o.sent)
  (hm : o.chals.length + more ≤ o.view.list.positions.length)
  (hp : ∀ i ∈ List.range' o.chals.length more, pickOf H key G o.view.list (next o toss reply more).toss i ≠ none)
/-- The challenges of the positions that are masked now. -/
abbrev newChals (H : Bytes → Out) (key : Key) (G : Guide p) (o : Open p) (toss : Toss) (reply : List Fp) (more : ℕ) : List Chal :=
  (List.range' o.chals.length more).map (chalOf H key G (next o toss reply more))
include h ho
theorem Told.chals : o.chals ++ (newChals H key G o toss reply more) = chalsOf H key G (next o toss reply more) := by
  have a := (h.sound.opened j n o ho).2.2.1
  have b : o.chals = (List.range o.view.total).map (chalOf H key G (next o toss reply more)) :=
    (h.lists j n o ho).1.trans (List.map_congr_left fun i hi => (chal_next (List.mem_range.1 hi)).symm)
  rw [chalsOf, total_next, range_split, ← b, ← a]
theorem Told.newer {w} (hw : w ∈ B.called j) (e : w.list.coin = n) : w.steps.length < (next o toss reply more).steps.length := by
  rcases (h.lists j n o ho).2.2 w hw e with rfl | x <;> simp <;> omega
include hl hm hp
theorem Told.stepping (s : B'.Sound C C') (c : B'.called = (B.stepped j n o toss reply more (newChals H key G o toss reply more)).called)
    (k : B'.lists = (B.stepped j n o toss reply more (newChals H key G o toss reply more)).lists)
    (m : T'.msg = (T.add j (some ⟨.step (next o toss reply more), sentAt g C C' (jobOf R H key G V (next o toss reply more)) j (.step (next o toss reply more))⟩)).msg)
    (rec : ∀ n r, B'.records n = some r → ∃ u, Noted H g key G V C C' B' T' n r u) (bl : ∀ w, w.steps = [] → T'.guards w = []) :
    Told H g key G V C C' B' T' := by
  obtain ⟨oc, oi, ol, -⟩ := h.sound.opened j n o ho
  obtain ⟨a, b, -⟩ := h.shape j _ oc
  refine h.send (o := ⟨(next o toss reply more), o.chals ++ (newChals H key G o toss reply more), o.chals.length⟩) s c k oi (h.chals ho) (ol.trans done_next.symm) (fun w => h.newer ho) ?_ (fun i hi => ?_)
    (by rw [m, show labelOf (next o toss reply more) = .step (next o toss reply more) from if_neg (by simp)]; rfl) rec bl
  · have := Sums.done_le o.view
    have d := (h.lists j n o ho).2.1
    simp only [done_next, List.flatMap_append, List.length_append, a, List.flatMap_singleton, hl, ol, d, View.total] at this ⊢
    omega
  · rw [total_next] at hi
    by_cases x : i < o.view.total
    · simpa only [if_neg (Locks.steps_of_total x.pos)] using b i x
    · exact hp i (by simp; omega)
theorem Told.step (hn : ¬ (B.stepped j n o toss reply more (newChals H key G o toss reply more)).Agreed C (next o toss reply more) ∨ B.records n = none)
    (e : T' = { T.add j (some ⟨.step (next o toss reply more), sentAt g C C' (jobOf R H key G V (next o toss reply more)) j (.step (next o toss reply more))⟩) with book := T'.book }) :
    Told H g key G V C C' (B.stepped j n o toss reply more (newChals H key G o toss reply more)) T' := by
  refine h.stepping ho hl hm hp (h.sound.step ho hm (by simp) hn) rfl rfl (by rw [e]) (fun m r hr => (h.records m r hr).imp fun u y => y.keep
    (fun _ a => Agreed.send (B := B.setMarks j _) a) (fun w a b => (agreed_send (B := B.setMarks j _) fun x : w = (next o toss reply more) => ?_).1 a)
    (fun _ _ _ k => by rw [e]; exact k) (by rw [e]; rfl) (by rw [e]; rfl)) (by rw [e]; exact h.blank)
  rcases hn with hn | hn
  · exact hn (x ▸ a)
  · have : m = n := by rw [← (h.sound.records m r hr).1, ← b, x]; exact (h.sound.opened j n o ho).2.1
    exact absurd (this ▸ hr : B.records n = some r) (by simp [hn])

variable (ha : (B.stepped j n o toss reply more (newChals H key G o toss reply more)).Agreed C (next o toss reply more))
include ha
theorem Told.heardNow : Heard H g key G V C C' (T.add j (some ⟨.step (next o toss reply more), sentAt g C C' (jobOf R H key G V (next o toss reply more)) j (.step (next o toss reply more))⟩)) (next o toss reply more) := by
  have loc := h.sound.toLocal.step (toss := toss) (reply := reply) ho hm (show (newChals H key G o toss reply more).length = more by simp)
  have c := loc.called j (next o toss reply more) ((stepped_called ..).2 (.inl ⟨rfl, rfl⟩))
  refine ⟨c.2.2.1, c.2.2.2.2.2.1, fun k hk => ?_⟩
  rw [show labelOf (next o toss reply more) = .step (next o toss reply more) from if_neg (by simp)]
  by_cases e : k = j
  · simp [e, Tally.add]
  · have x := ((stepped_called ..).1 (ha k hk)).resolve_left fun x => e x.1
    have := (h.shape k (next o toss reply more) x).2.2
    rw [show labelOf (next o toss reply more) = .step (next o toss reply more) from if_neg (by simp)] at this
    simp [Tally.add, update_of_ne e, this]
variable {r : Record p} (hr : B.records n = some r) (hq : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f)
include hr
omit hl hp in
/-- The last complete view is the one that the party held. -/
theorem Told.previous : Noted H g key G V C C' B T n r o.view := by
  obtain ⟨u, y⟩ := h.records n r hr
  obtain ⟨oc, oi, ol, ot, -⟩ := h.sound.opened j n o ho
  obtain ⟨os, oh, -⟩ := h.sound.called j _ oc
  obtain ⟨rl, -⟩ := h.sound.aligned ho hm (by simp) hr ha
  have ag : B.Agreed C o.view := fun k hk => by
    rcases (stepped_called ..).1 (ha k hk) with ⟨rfl, -⟩ | x
    · exact oc
    · have := h.sound.before k _ x o.view.steps _ rfl
      convert this using 1
      refine Locks.view_ext rfl ?_ rfl
      by_cases z : o.view.steps = [] <;> simp [z, ot]
  have := y.last _ ag rl.symm
  rcases (h.lists j n o ho).2.2 u (y.agreed j (by rw [y.list, rl]; exact mem_sdiff.2 ⟨os, oh⟩)) (by rw [y.list, rl, oi]) with rfl | x
  · exact y
  · omega
include hq hR hC hf
/-- The step is complete. -/
theorem Told.agreed (e : T' = ({ T.add j (some ⟨.step (next o toss reply more), sentAt g C C' (jobOf R H key G V (next o toss reply more)) j (.step (next o toss reply more))⟩) with book := T'.book } : Tally R).keys C (next o toss reply more)) :
    let ok := r.true ∧ (next o toss reply more).toss = r.toss ∧ reply = (r.masks.drop o.sent).map (·.2)
    Told H g key G V C C' ((B.stepped j n o toss reply more (newChals H key G o toss reply more)).note n { r with
      masks := r.masks ++ (List.range' o.chals.length more).map (maskOf H key G V (next o toss reply more)), true := ok, ready := if ok then o.chals.length else r.ready }) T' := by
  intro ok
  have y := h.previous ho hm ha hr
  have hd := h.heardNow ho hl hm hp ha
  obtain ⟨oc, oi, ol, ot, -⟩ := h.sound.opened j n o ho
  obtain ⟨os, oh, -⟩ := h.sound.called j _ oc
  have sn := (h.lists j n o ho).2.1
  have ne {w} (a : B.Agreed C w) : w ≠ (next o toss reply more) := fun x => absurd (h.newer (toss := toss) (reply := reply) (more := more) ho
    (a j (by rw [x]; exact mem_sdiff.2 ⟨os, oh⟩)) (by rw [x]; exact oi)) (by rw [x]; exact lt_irrefl _)
  let m : Terms R := (T.add j (some ⟨.step (next o toss reply more), sentAt g C C' (jobOf R H key G V (next o toss reply more)) j (.step (next o toss reply more))⟩)).sum C (.step (next o toss reply more)) o.view.list.signers
  let u : View p := { (next o toss reply more) with steps := (next o toss reply more).steps.dropLast }
  have eg : T'.gate = update T.gate (next o toss reply more) (if sent (next o toss reply more) = 0 ∧ 0 < done (next o toss reply more) then m.1 else T.gate u) := by rw [e]; rfl
  have es : T'.guards = update T.guards (next o toss reply more) (if sent (next o toss reply more) < done (next o toss reply more) then T.guards u ++ [m.2.2.1] else T.guards u) := by rw [e]; rfl
  have er : T'.released = update T.released n fun i => if Released (next o toss reply more) i then some (next o toss reply more) else T.released n i := by rw [e, ← oi]; rfl
  have kp {w} (a : B.Agreed C w) (k : Keyed g C' T w) : Keyed g C' T' w := by
    simpa only [Keyed, eg, es, update_of_ne (ne a)] using k
  have up {w} (a : B.Agreed C w) : (B.stepped j n o toss reply more (newChals H key G o toss reply more)).Agreed C w := Agreed.send (B := B.setMarks j _) a
  have ms : r.masks ++ (List.range' o.chals.length more).map (maskOf H key G V (next o toss reply more)) = (List.range (next o toss reply more).total).map (maskOf H key G V (next o toss reply more)) := by
    have b : r.masks = (List.range o.view.total).map (maskOf H key G V (next o toss reply more)) :=
      y.masks.trans (List.map_congr_left fun i hi => (mask_next (List.mem_range.1 hi)).symm)
    rw [show (next o toss reply more).total = _ from total_next .., range_split, ← b, ← ol]
  have le : done o.view ≤ o.view.total := Sums.done_le o.view
  have tv (t : ok) : TrueView H key G V (next o toss reply more) := by
    refine ⟨fun _ => t.2.1.trans (y.toss.trans (oi ▸ rfl)), fun i hi => ?_⟩
    rw [done_next] at hi
    have len := (h.shape j _ oc).1
    rw [show numberOf H key G V (next o toss reply more) i = (maskOf H key G V (next o toss reply more) i).2 from rfl, mask_next hi]
    simp only [reported, List.flatMap_append, List.flatMap_singleton]
    by_cases x : i < done o.view
    · rw [List.getD_append _ _ _ _ (len ▸ x)]; exact (y.true t.1).1.2 i x
    · rw [List.getD_append_right _ _ _ _ (by omega), t.2.2, y.masks, len, sn]
      simp [List.getD, show done o.view + (i - done o.view) = i by omega, hi]
  have kv (t : ok) : Keyed g C' T' (next o toss reply more) := by
    have old := (y.true t.1).2.1
    have pr (x : o.view.steps ≠ []) : u = o.view := Locks.view_ext rfl (if_neg x) (by simp [u])
    have gs : ∀ k ∈ keepers o.view.list.signers, (T.guards u).map (· k) =
        (starts 0 (o.view.steps.dropLast.map (·.2))).map fun n => Named.guardKey C' {} (kitKeys g o.view.list (Fin.ofNat 16 n)) k := fun k hk => by
      by_cases x : o.view.steps = []
      · rw [h.blank _ (by simp [u, x])]; simp [x, starts]
      · rw [pr x]; exact old.2 k hk
    refine ⟨fun d k hk => ?_, fun k hk => ?_⟩
    · rw [eg, update_self]
      by_cases x : sent (next o toss reply more) = 0 ∧ 0 < done (next o toss reply more)
      · rw [if_pos x]; exact sum_gate hq hR hC hf hd (by simp) (tv t) x hk
      · have : 0 < done o.view := by rw [sent_next] at x; omega
        rw [if_neg x, pr (Locks.steps_of_total (this.trans_le le))]; exact old.1 this k hk
    · have st := Locks.firsts_eq (next o toss reply more)
      rw [show Locks.firsts (before (next o toss reply more)) = starts 0 (o.view.steps.dropLast.map (·.2)) by simp [Locks.firsts, Locks.before_steps]] at st
      rw [es, update_self, show starts 0 ((next o toss reply more).steps.dropLast.map (·.2)) = _ from st]
      by_cases x : sent (next o toss reply more) < done (next o toss reply more)
      · rw [if_pos x, if_pos x, List.map_append, List.map_append]
        exact congrArg₂ _ (gs k hk) (congrArg (fun a => [a]) (sum_guard hq hR hC hf hd (by simp) (tv t) x hk))
      · rw [if_neg x, if_neg x, List.append_nil]; exact gs k hk
  refine h.stepping ho hl hm hp (h.sound.masks ho hm (by simp) hr ha (by simp) ok) rfl rfl (by rw [e]; rfl) (fun n' x hx => ?_)
    (fun w hw => by rw [es, update_of_ne (by rintro rfl; simp at hw)]; exact h.blank w hw)
  rw [note_records] at hx
  by_cases a : n' = n
  · obtain rfl := Option.some.inj ((if_pos a).symm.trans hx)
    subst a
    refine ⟨(next o toss reply more), y.toss, ha, y.list, fun w a b => ?_, ms, ?_, fun t => ⟨tv t, kv t, (if_pos t).trans (ol.trans done_next.symm)⟩, fun i hi => ?_,
      by rw [e]; exact y.seeds⟩
    · rcases (stepped_called ..).1 (a j (by rw [b, ← y.list]; exact mem_sdiff.2 ⟨os, oh⟩)) with x | x
      · rw [x.2]
      · exact (h.newer ho x (by rw [b, ← y.list, oi])).le
    · have := y.ready
      simp only [done_next]; split_ifs <;> omega
    · replace hi : i < if ok then o.chals.length else r.ready := hi
      by_cases x : Released (next o toss reply more) i
      · have t : ok := by
          by_contra t
          have := y.ready
          rw [if_neg t] at hi; rw [Released, sent_next] at x; omega
        refine ⟨(next o toss reply more), by rw [er, update_self, if_pos x], y.list, x, ha, tv t, kv t, ?_⟩
        have : i < (next o toss reply more).total := x.2.trans_le (Sums.done_le _)
        simp only [ms]; rw [List.getElem?_map, List.getElem?_range this]; rfl
      · have lt : i < r.ready := by
          by_cases t : ok
          · rw [if_pos t] at hi; rw [Released, sent_next, done_next] at x; rw [(y.true t.1).2.2]; omega
          · rwa [if_neg t] at hi
        obtain ⟨w, w1, w2⟩ := y.good i lt
        refine ⟨w, by rw [er, update_self, if_neg x, w1], w2.grow (fun _ => up) (kp w2.agreed w2.keyed) rfl ?_⟩
        exact List.getElem?_append_left (lt.trans_le (h.sound.records _ r hr).2.2.2.2.2.2.1)
  · replace hx : B.records n' = some x := (if_neg a).symm.trans hx
    refine (h.records n' x hx).imp fun _ z => z.keep (fun _ => up) (fun w c b => (agreed_send (B := B.setMarks j _) (n := n) fun d : w = (next o toss reply more) => a ?_).1 c)
      (fun _ c _ => kp c) (by rw [er, update_of_ne a]) (by rw [e]; rfl)
    rw [← (h.sound.records n' x hx).1, ← b, d]; exact oi

end MoulinTables.Wire.Witness
