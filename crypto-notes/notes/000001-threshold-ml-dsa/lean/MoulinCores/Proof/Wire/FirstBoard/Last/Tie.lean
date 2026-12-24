import MoulinCores.Proof.Wire.FirstBoard.Last.Blind
import MoulinCores.Proof.Wire.FirstBoard.Last.Keys
import Common.Tools.Same

/-! # The last middle board is the board with locks -/
noncomputable section
namespace MoulinCores.Wire.First.Mid
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) {ε : ℝ}
namespace Last

/-- The notes agree but for the values that have shown. -/
def Like (M M' : Notes R) : Prop := M.who = M'.who ∧ M.sent = M'.sent ∧ M.set = M'.set
theorem like_notes {M M' : Notes R} (h : Like M M') (J : Job R) (l : Label R) : Like M (J.notes M' l) := by cases l <;> exact h
theorem like_noted {M M' : Notes R} (h : Like M M') (j l y) : Like (noted M j l y) (noted M' j l y) :=
  ⟨by simp only [noted, h.1], by simp only [noted, h.2.1], h.2.2⟩
theorem rest_eq {M M' : Notes R} (h : Like M M') (J : Job R) (l O j) :
    rest panel C C' M J l O {j} = known panel C C' J.crew J.named l O + ∑ i ∈ (O \ C).erase j, M'.sent l i := by
  rw [rest, sdiff_singleton_eq_erase, h.2.1]
theorem opening_eq {M M' : Notes R} {a v} (h : M.sent (.open a v) = M'.sent (.open a v)) (c m x) :
    M.opening panel C C' c m x a v = M'.opening panel C C' c m x a v := by simp only [Notes.opening, h]
abbrev Both {α : Type} (r r' : (α × Notes R) × Tab (V R)) : Prop := r.1.1 = r'.1.1 ∧ Like r.1.2 r'.1.2 ∧ r.2 = r'.2

/-- A message that is no answer. -/
theorem after_plain (J : Job R) (M : Notes R) (j : p.Party) {l : Label R} (hl : ∀ a v e, l ≠ .answer a v e) (x ξ) :
    after panel C C' J M j l x ξ = (fun u => let y := body panel C C' J (J.notes M l) j l x ξ u
      (l.shown j y, noted (J.notes M l) j l y)) <$> sample (unif l.Msg) := by
  cases l with
  | answer a v e => exact absurd rfl (hl a v e)
  | _ => simp only [after, covered, closed, cover, ite_self, pure_bind, ← bind_pure_comp]
theorem body_top {M M' : Notes R} (h : Like M M') (J : Job R) (j a msg x ξ u) :
    body panel C C' J (J.notes M' (.top a msg)) j (.top a msg) x ξ u = Label.gather J.crew j (.top a msg) fun O =>
      if (O \ C).erase j ⊆ M.who (.top a msg) then R.digitsOf J.fixed.lead J.fixed.arc - rest panel C C' M J (.top a msg) O {j} else u := by
  simp only [body, rest_eq panel C C' h, Label.hide, Notes.total, Job.notes, update_self, sub_sub, h.1]
theorem body_stage {M M' : Notes R} (h : Like M M') (J : Job R) (j a s v x ξ u) :
    body panel C C' J (J.notes M' (.stage a s v)) j (.stage a s v) x ξ u = Label.gather J.crew j (.stage a s v) fun O =>
      if (O \ C).erase j ⊆ M.who (.stage a s v) then
        let r := rest panel C C' M J (.stage a s v) O {j}
        (J.base.low v.chal - r.1, J.base.masked v.chal - r.2.1, fun i => if i ∈ C then trueTag J v.chal (J.named.tagKey i) - r.2.2 i else u.2.2 i)
      else u := by
  simp only [body, rest_eq panel C C' h, Label.hide, Notes.total, Job.notes, update_self, sub_sub, h.1]
  rfl
theorem body_open (M : Notes R) (J : Job R) (j a v x ξ u) : body panel C C' J M j (.open a v) x ξ u = u := by
  simp only [body, Label.gather, Label.hide, ite_self]

section Answer
variable {M M' : Notes R} (h : Like M M') (J : Job R) (j : p.Party) (a : Name) (v : View) (e : Twin R) (x : Products R)
include h
theorem opens_eq : opensAt panel C C' J (J.notes M' (.answer a v e)) x (.answer a v e) = Opens panel C C' M J x a v e := by
  simp only [opensAt, Opens, opening_eq panel C C' (M := M) (congrFun (like_notes h J (.answer a v e)).2.1 (.open a v))]
  simp only [Job.notes, update_self]
theorem body_open' (ξ u) (d : ¬ Done C M J j (.answer a v e)) :
    body panel C C' J (J.notes M' (.answer a v e)) j (.answer a v e) x ξ u = pack J u.1 u.2 := by
  have : ¬ (p.signers J.crew \ C).erase j ⊆ (J.notes M' (.answer a v e)).who (.answer a v e) := by
    rwa [← (like_notes h J _).1]
  simp only [body, Label.gather, if_neg this]; rfl
theorem body_done (ξ u w k₁ c k₂ k₂') (d : Done C M J j (.answer a v e)) :
    body panel C C' J (J.notes M' (.answer a v e)) j (.answer a v e) x (update ξ (apart C J.crew j) (k₁, k₂)) u =
      (ending panel C C' M j a v e J ξ u x w (if Opens panel C C' M J x a v e then k₁ else 0) c k₂').1 := by
  have : (p.signers J.crew \ C).erase j ⊆ (J.notes M' (.answer a v e)).who (.answer a v e) := by
    rwa [← (like_notes h J _).1]
  simp only [body, Label.gather, if_pos this, opens_eq panel C C' h, Label.hide, ending, pack, rest_eq panel C C' (like_notes h J (.answer a v e))]
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases o : Opens panel C C' M J x a v e
  · simp only [if_pos o, Notes.total, bare, sub_sub, Prod.fst_sub, Prod.fst_add, Pi.sub_apply, Pi.add_apply, add_assoc]
    congr 2
    by_cases c : i = apart C J.crew j
    · subst c; simp only [update_self]; split_ifs <;> rfl
    · simp only [update_of_ne c]; split_ifs <;> rfl
  · simp only [if_neg o]
omit h in
theorem ends_like {N N' : Notes R} (k : Like N N') (s : N.sent (.open a v) = M.sent (.open a v)) (ξ u w k₁ k₂)
    (o : Opens panel C C' M J x a v e) :
    Like ((ending panel C C' M j a v e J ξ u x w k₁ (Passed panel C C' M J x a v e)
        (if Passed panel C C' M J x a v e ∧ Opens panel C C' M J x a v e then k₂ else 0)).2 N)
      (N'.ends panel C C' J.crew J.named x (update ξ (apart C J.crew j) (k₁, k₂)) a v e (apart C J.crew j) (J.base.verdict C v) w) := by
  have op : N'.opening panel C C' J.crew J.named x a v = M.opening panel C C' J.crew J.named x a v :=
    opening_eq panel C C' (by rw [← k.2.1, s]) ..
  have e₀ : update ξ (apart C J.crew j) (k₁, k₂) (apart C J.crew j) = (k₁, k₂) := update_self ..
  by_cases c : Passed panel C C' M J x a v e
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 c.1
    obtain rfl : z = response C J v := by
      unfold Wire.Job.verdict at hz
      split_ifs at hz
      exact (Option.some.inj hz).symm
    simp only [ending, if_pos o, if_pos (And.intro c o), if_pos c, Notes.ends, op, hz, if_pos c.2]
    generalize update ξ (apart C J.crew j) (k₁, k₂) = ξ' at e₀
    obtain rfl : k₁ = (ξ' (apart C J.crew j)).1 := by rw [e₀]
    obtain rfl : k₂ = (ξ' (apart C J.crew j)).2 := by rw [e₀]
    have hb : ∀ i, (bare C x ξ' i).2 = (if i ∈ C then 0 else (ξ' i).2) - (x.screened i).2 := fun i => by
      simp only [bare]; split_ifs <;> rfl
    refine ⟨k.1, k.2.1, ?_⟩
    simp only [setAt, Notes.unlock, Option.elim, rest_eq panel C C' k, k.2.1, k.2.2, hb]
  · simp only [ending, if_pos o, if_neg c, Notes.ends, op]
    generalize update ξ (apart C J.crew j) (k₁, k₂) = ξ' at e₀
    obtain rfl : k₁ = (ξ' (apart C J.crew j)).1 := by rw [e₀]
    have shut : Like (setAt N a v e (apart C J.crew j) (ξ' (apart C J.crew j)).1 w none)
        { N' with set := update N'.set (.wrap a v e (apart C J.crew j) (ξ' (apart C J.crew j)).1) (some w) } :=
      ⟨k.1, k.2.1, by simp only [setAt, Option.elim, k.2.2]⟩
    rcases hz : J.base.verdict C v with _ | z
    · exact shut
    · dsimp only
      rw [if_neg fun t => c ⟨by rw [hz]; rfl, t⟩]
      exact shut
theorem send_answer {ξ k₁ k₂} {T : Tab (V R)} (hx : Gives (ν R) (sums panel C C' J) x T) (h₀ : Gives (ν R) (look (.keys a v e) : Run R _) ξ T)
    (h₁ : Gives (ν R) (cell (.key₁ a v e)) k₁ T) (h₂ : Gives (ν R) (cell (.key₂ a v e)) k₂ T) :
    Coupled Both 1 0 (lawWith (ro (ν R)) (answer panel C C' 5 M j a v e J) T)
      (lawWith (ro (ν R)) (after panel C C' J M' j (.answer a v e) x (update ξ (apart C J.crew j) (k₁, k₂))) T) := by
  have cov (y) : covered C J (update ξ (apart C J.crew j) (k₁, k₂) j) j (.answer a v e) y =
      if j = apart C J.crew j then pure y else cover J.crew (ξ j) j (.answer a v e) y := by
    unfold covered; split_ifs with c
    · rfl
    · rw [update_of_ne c]
  have hw (y) : p.signers J.crew \ C ⊆ (noted (J.notes M' (.answer a v e)) j (.answer a v e) y).who (.answer a v e) ↔
      Done C M J j (.answer a v e) := by
    simp only [noted, update_self, subset_insert_iff, ← (like_notes h J (.answer a v e)).1]; rfl
  simp only [answer, Nat.reduceLeDiff, if_false, after, cov, closed, hw, opens_eq panel C C' h, Label.shown]
  rw [h₀.seq]
  refine coupled_front _ fun r hr => ?_
  obtain ⟨u, U⟩ := r
  have g : Grows T U := grows _ _ hr
  dsimp only
  by_cases d : Done C M J j (.answer a v e)
  swap
  · simp only [if_neg d, pure_bind, d, false_and, if_false, body_open' panel C C' h J j a v e x _ u d]
    exact coupled_front _ fun r _ => Coupled.pure ⟨rfl, like_noted (like_notes h J _) .., rfl⟩
  let k₁' := if Opens panel C C' M J x a v e then k₁ else 0
  let k₂' := if Passed panel C C' M J x a v e ∧ Opens panel C C' M J x a v e then k₂ else 0
  let E (w) := ending panel C C' M j a v e J ξ u x w k₁' (Passed panel C C' M J x a v e) k₂'
  have law {β : Type} (f : _ → Run R β) : lawWith (ro (ν R)) (closing panel C C' 5 M j a v e J ξ u >>= f) U =
      lawWith (ro (ν R)) (sample (unif _) >>= fun w => f (E w)) U := by
    rw [closing_late _ _ _ (by decide)]
    simp only [bind_assoc, pure_bind, if_true]
    rw [(hx.grow g).seq]
    refine law_front _ fun w W g' => ?_
    have a₁ : Gives (ν R) (if Opens panel C C' M J x a v e then cell (.key₁ a v e) else pure 0) k₁' W := by
      simp only [k₁']; split_ifs; exacts [(h₁.grow g).grow g', gives_pure _ _]
    have a₂ : Gives (ν R) (if Passed panel C C' M J x a v e ∧ Opens panel C C' M J x a v e then cell (.key₂ a v e) else pure 0) k₂' W := by
      simp only [k₂']; split_ifs; exacts [(h₂.grow g).grow g', gives_pure _ _]
    rw [a₁.seq, a₂.seq]
  rw [if_pos d, law, body_done panel C C' h J j a v e x ξ u 0 k₁ (Passed panel C C' M J x a v e) k₂ k₂' d]
  have y (w) : (E w).1 = (E 0).1 := rfl
  simp only [y]
  rw [Prog.Same.sample_comm]
  refine coupled_front _ fun r _ => ?_
  by_cases o : Opens panel C C' M J x a v e
  · rw [if_pos ⟨d, o⟩, ← bind_pure_comp, bind_assoc]
    refine coupled_front _ fun w _ => Coupled.pure ⟨rfl, ?_, rfl⟩
    have := ends_like panel C C' J j a v e x (like_noted (like_notes h J (.answer a v e)) j (.answer a v e) (E 0).1)
      (M := M) (by dsimp only [noted]; rw [update_of_ne (by simp)]) ξ u w.1 k₁ k₂ o
    simpa only [E, k₁', k₂', if_pos o] using this
  · rw [if_neg fun c => o c.2, lawWith_sample_seq]
    refine coupled_left _ fun w _ => Coupled.pure ⟨rfl, ?_, rfl⟩
    simp only [E, ending, if_neg o]
    exact like_noted (like_notes h J _) ..
end Answer

/-- Reads the deposits and keys in front of each message. -/
def front : (x : Bytes ⊕ Post R) → Board R → Run R Unit
  | .inr (.send j l J), B => if B.1.Allows panel C B.2.1.who (.send j l J) then do
      let _ ← aid panel C C' J.crew J.named J.nonce l.kit; let _ ← keysOf merged (apart C J.crew j) l; pure ()
    else pure ()
  | _, _ => pure ()
/-- The job of an Open names the kit of its view. -/
def Kits (B : Record R) : Prop := ∀ a v J, B.jobs (.open a v) = some J → J.kit = v.kit
theorem kits_note {B : Record R} {who} (h : Kits B) {x : Post R} (ok : B.Allows panel C who x) (r : x.Reply) : Kits (B.note x r) := by
  rcases x with _ | _ | ⟨j, l, J⟩ | _ | _
  any_goals exact h
  intro a v J' e
  rw [jobs_send] at e
  by_cases c : Label.open a v = l
  · subst c
    rw [update_self] at e
    cases e
    exact ok.2.2.2.2.2.1
  · rw [update_of_ne c] at e; exact h a v J' e
theorem both_maps {α β γ : Type} {Rel : β × Tab (V R) → γ × Tab (V R) → Prop} (q : Run R α) {f : α → β} {g : α → γ} {T : Tab (V R)}
    (h : ∀ a U, Rel (f a, U) (g a, U)) : Coupled Rel 1 0 (lawWith (ro (ν R)) (f <$> q) T) (lawWith (ro (ν R)) (g <$> q) T) := by
  rw [lawWith_map, lawWith_map]; exact coupled_maps _ fun _ _ => h _ _
theorem tie_sim : Sim (fun u u' : Board R × Tab (V R) => u.1.1 = u'.1.1 ∧ Like u.1.2.1 u'.1.2.1 ∧ u.2 = u'.2 ∧ Kits u.1.1)
    (under (ro (ν R)) fun x B => front panel C C' x B >>= fun _ => mid panel C C' 3 5 x B) (under (ro (ν R)) (lockWith panel C C' merged)) := by
  rintro x ⟨⟨B, M, kept⟩, T⟩ ⟨⟨_, M', kept'⟩, _⟩ ⟨rfl, h, rfl, k⟩
  refine Coupled.map ?_
  dsimp only at h k ⊢
  rcases x with z | x
  · exact both_maps _ fun _ _ => ⟨rfl, rfl, h, rfl, k⟩
  by_cases ok : B.Allows panel C M.who x
  swap
  · have : front panel C C' (.inr x) (B, M, kept) = pure () := by
      rcases x with _ | _ | _ | _ | _
      any_goals rfl
      exact if_neg ok
    simp only [this, pure_bind, mid, lockWith, side, ← h.1, if_neg ok]
    exact Coupled.pure ⟨rfl, rfl, h, rfl, k⟩
  have k' := kits_note panel C k ok
  rcases x with ⟨a, y⟩ | z | ⟨j, l, J⟩ | ⟨j, y, J⟩ | ⟨a, j, v, r⟩
  · simp only [front, pure_bind, mid, lockWith, side, ← h.1, if_pos ok, map_pure]
    exact Coupled.pure ⟨trivial, rfl, h, rfl, k' ()⟩
  · simp only [front, pure_bind, mid, lockWith, side, ← h.1, ← h.2.2, if_pos ok, Functor.map_map]
    exact both_maps _ fun y _ => ⟨rfl, rfl, h, rfl, k' y⟩
  · simp only [front, lockWith, side, ← h.1, if_pos ok, bind_assoc, pure_bind, map_bind, Functor.map_map]
    refine coupled_front _ fun x hx => ?_
    have plain (hl : ∀ a v e, l ≠ .answer a v e) (y : l.Msg → l.Msg) (e : ∀ u, body panel C C' J (J.notes M' l) j l x.1 0 u = y u)
        (K : l.Msg → Name → p.Party → Tag R) :
        Coupled (fun r r' => r.1.1 = r'.1.1 ∧ r.1.2.1 = r'.1.2.1 ∧ Like r.1.2.2.1 r'.1.2.2.1 ∧ r.2 = r'.2 ∧ Kits r.1.2.1) 1 0
          (lawWith (ro (ν R)) (sample (unif l.Msg) >>= fun u => pure (l.shown j (y u), B.note (.send j l J) (l.shown j (y u)),
            noted M j l (y u), K (y u))) x.2)
          (lawWith (ro (ν R)) ((fun r => (r.1, B.note (.send j l J) r.1, r.2, kept')) <$> after panel C C' J M' j l x.1 0) x.2) := by
      rw [after_plain panel C C' J M' j hl, Functor.map_map, ← bind_pure_comp]
      simp only [e]
      exact coupled_front _ fun _ _ => Coupled.pure ⟨rfl, rfl, like_noted (like_notes h J l) .., rfl, k' _⟩
    cases l with
    | top a msg =>
      refine (Coupled.of_eq ?_).trans (plain nofun _ (body_top panel C C' h J j a msg x.1 0) fun _ => kept) |>.mono ?_ (by simp) (by simp)
      · simp only [keysOf, pure_bind, mid, side, if_pos ok, Functor.map_map, Mid.top, lawWith_map, lawWith_sample, bind_pure_comp]
        refine ext_mean fun φ => ?_
        simp only [mean_map, mean_map']; rfl
      · rintro _ _ ⟨_, rfl, c⟩; exact c
    | stage a s v =>
      have := plain nofun _ (body_stage panel C C' h J j a s v x.1 0) (keep kept j (.stage a s v))
      simpa only [keysOf, pure_bind, mid, side, if_pos ok, Functor.map_map, Mid.stage, toHonest, ite_self, map_bind, map_pure] using this
    | «open» a v =>
      have := plain nofun id (body_open panel C C' _ J j a v x.1 0) fun u => kept
      simpa only [keysOf, pure_bind, mid, side, if_pos ok, Functor.map_map, Mid.open, Nat.reduceEqDiff, false_and, if_false, map_bind, map_pure,
        Label.shown, id] using this
    | answer a v e =>
      have kit : J.kit = v.kit := k a v J ok.2.2.2.2.2.2.1
      simp only [keysOf, merged, bind_assoc, pure_bind]
      refine coupled_front _ fun ξ h₀ => coupled_front _ fun k₁ h₁ => coupled_front _ fun k₂ h₂ => ?_
      have g₂ := grows _ _ h₂; have g₁ := (grows _ _ h₁).trans g₂; have g₀ := (grows _ _ h₀).trans g₁
      have hx' : Gives (ν R) (sums panel C C' J) x.1 k₂.2 := by
        rw [sums, kit]; exact (Plain.gives (p := aid panel C C' J.crew J.named J.nonce v.kit) (fun _ _ _ => trivial) x hx).grow g₀
      simp only [mid, side, if_pos ok, Functor.map_map, lawWith_map]
      refine Coupled.map ((send_answer panel C C' h J j a v e x.1 hx' ((Plain.gives (p := look (.keys a v e)) (fun _ => trivial) ξ h₀).grow g₁)
        ((Plain.gives (p := cell (.key₁ a v e)) (fun _ => trivial) k₁ h₁).grow g₂)
        (Plain.gives (p := cell (.key₂ a v e)) (fun _ => trivial) k₂ h₂)).mono ?_ le_rfl le_rfl)
      exact fun r r' c => ⟨c.1, by rw [c.1], c.2.1, c.2.2, k' r.1.1⟩
  · simp only [front, pure_bind, mid, lockWith, side, ← h.1, if_pos ok, Functor.map_map]
    exact both_maps _ fun d _ => ⟨rfl, rfl, h, rfl, k' (d j)⟩
  · have e : (∃ v₀ J, Closed C (B, M, kept) a j v₀ J ∧
        Verified C' J j v₀ v (excess panel C C' (B, M, kept) a j v₀ J r)) = ∃ v₀ J, B.last a j = some v₀ ∧ B.jobs (.stage a p.last v₀) = some J ∧
        (J.notes M' (.stage a p.last v₀)).Checks panel C C' J.crew J.fixed.lead J.named a j v₀ v r := by
      simp only [Closed, Verified, trueTag, excess, rest_eq panel C C' h, sub_eq_zero, Notes.Checks, Job.notes, update_self, crowd, and_assoc, h.1]
    simp only [front, pure_bind, mid, lockWith, side, ← h.1, if_pos ok, Mid.test, map_pure, e]
    exact Coupled.pure ⟨rfl, rfl, h, rfl, k' _⟩
theorem tie : Exact R (mid panel C C' 3 5) (lockWith panel C C' merged) := fun D =>
  ((Blur.run (fun x B => (Blur.drop (front panel C C' x B) _).symm) _ _).trans ((tie_sim panel C C').under
    (s := (({}, {}, 0), fun _ => none)) (t := (({}, {}, 0), fun _ => none)) ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, nofun⟩)) Prop D ind ind_le_one

end Last
theorem last (F : Fine (R := R) panel C C' ε) : Last (R := R) panel C C' ε := by
  refine ⟨Last.blind panel C C' F, fun D => ?_⟩
  rw [Lift.pr_run, Last.lock_eq]
  exact ENNReal.toReal_mono (mean_ind_ne_top _ _) ((Last.tie panel C C' D).trans (Last.keys_exact panel C C' D))

end MoulinCores.Wire.First.Mid
