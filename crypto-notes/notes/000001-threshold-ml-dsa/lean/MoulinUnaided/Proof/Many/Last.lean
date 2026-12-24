import MoulinUnaided.Proof.Many.Along
/-! # The last of the keys, move by move -/
noncomputable section
namespace MoulinUnaided.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
variable {g : ℕ} {Q : Caps} {bad : ℕ → Prop} {Z : ℕ → Prop} {w : Cfg (g + 1) Q} {r : Config (scheme Q)} {c : Option ℕ} {C : Finset ℕ} {α : Type}

section
variable (H : Along bad Z w r)
include H
theorem Along.boards {B B' : Board rounds} (a : ∀ o, BoardCell o w.shared.2 B) (b : ∀ o, BoardCell o r.shared.2 B')
    (e : B'.offer = B.offer ∧ B'.leave = B.leave ∧ B'.heads = B.heads) (T : ∃ u r', Tied bad 0 ⟨w.log, w.state, w.shared.1, B⟩ u r') :
    Along bad Z ⟨w.log, w.state, w.shared.1, B⟩ ⟨r.log, r.state, r.shared.1, B'⟩ :=
  { H with tied := T, heads := e.2.2
           near := ⟨H.near.part, H.near.prep, fun o p => (a o).symm.trans ((H.near.board o p).trans (b o)), e.1, e.2.1⟩ }
theorem Along.name {sid t N} (avoid : ¬ (Z sid ∨ ∃ o, t.old = some o ∧ Z o))
    (T : ∃ u r', Tied bad 0 ⟨w.log, w.state, (all (g + 1) Q bad).name sid t N w.shared.1, w.shared.2⟩ u r') :
    Along bad Z ⟨w.log, w.state, (all (g + 1) Q bad).name sid t N w.shared.1, w.shared.2⟩
      ⟨r.log, r.state, (r.shared.1.1.name Q bad sid t N, r.shared.1.2), r.shared.2⟩ := by
  have z : ¬ Z sid := fun a => avoid (.inl a)
  have room : w.shared.1.1.count + inc t ≤ (g + 1, Q.resharings, Q.batches) ↔ r.shared.1.1.count + inc t ≤ (1, Q.resharings, Q.batches) := by
    rw [H.count]; simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.mk_zero_zero, add_zero]; exact and_congr_left' (by omega)
  simp only [all, nameUpTo_eq, name_eq, (H.near.prep sid z).named, room] at T ⊢
  by_cases e : w.shared.1.1.named sid = none
  swap; · simp only [e, false_and, if_false]; exact H
  have ne {o} (a : w.shared.1.1.drawn o ≠ none ∨ ∃ c N, w.shared.1.1.named o = some (.keygen c, N)) : o ≠ sid := by
    rintro rfl
    exact a.elim (fun a => Ours.named (H.tidy.rooted _ a) e) fun ⟨_, _, a⟩ => nomatch e.symm.trans a
  by_cases ok : t.Fit bad ∧ r.shared.1.1.count + inc t ≤ (1, Q.resharings, Q.batches)
  swap
  · simp only [e, ok, true_and, if_true, if_false] at T ⊢
    exact { H with tied := T, near := ⟨H.near.1, H.near.2, H.near.3, H.near.4, H.near.5⟩
                   number := fun o z a => (update_of_ne (ne a) ..).trans (H.number o z a) }
  simp only [e, ok, true_and, if_true] at T ⊢
  have back {o x} (a : (accept w.shared.1.1 sid t N).named o = some x) : o = sid ∧ x = (t, N) ∨ w.shared.1.1.named o = some x := by
    by_cases e : o = sid
    · subst e; simp only [accept, update_self] at a; exact .inl ⟨rfl, (Option.some.inj a).symm⟩
    · exact .inr ((update_of_ne e ..).symm.trans a)
  exact { H with
    tied := T
    near := ⟨H.near.1, fun o p => ⟨by by_cases e : o = sid <;> simp [accept, e, (H.near.2 o p).named], (H.near.2 o p).2, (H.near.2 o p).3⟩,
      H.near.3, H.near.4, H.near.5⟩
    count := by simp only [accept, H.count]; exact add_right_comm ..
    number := fun o z a => by
      rcases a with a | ⟨c, N', a⟩
      · exact (update_of_ne (ne (.inl a)) ..).trans (H.number o z (.inl a))
      rcases back a with ⟨rfl, b⟩ | a
      · cases b
        have := ok.2.1; have c := congrArg Prod.fst H.count
        simp only [update_self, inc, Prod.fst_add] at this c ⊢; omega
      · exact (update_of_ne (ne (.inr ⟨_, _, a⟩)) ..).trans (H.number o z (.inr ⟨_, _, a⟩))
    olds := fun o t' N' v z a ot => (back a).elim (fun b y => by cases b.2; exact avoid (.inr ⟨v, ot, y⟩)) fun a => H.olds _ _ _ _ z a ot }
theorem along_ideal (y) (avoid : ¬ Touches Z (.ideal (S := scheme Q) c y)) :
    Sim (Goes bad Z) ((capped (many (g + 1) Q) Q).answer (.ideal c y) w) ((model Q).answer (.ideal c y) r) := by
  have cr : r.log.Corrupt = bad := H.log.corrupt ▸ H.tidy.corrupt
  by_cases h : ∀ i ∈ c, bad i
  swap; · rw [ideal_no H.tidy.corrupt h, model, ideal_no cr h]; exact .ret ⟨rfl, H⟩
  have go {v v' z z'} (a : (many (g + 1) Q).ideal bad c y w.shared = pure (v, z)) (b : (scheme Q).ideal bad c y r.shared = pure (v', z'))
      (e : v = v') (k : (∃ u r', Tied bad 0 ⟨w.log, w.state, z⟩ u r') → Along bad Z ⟨w.log, w.state, z⟩ ⟨r.log, r.state, z'⟩) :
      Sim (Goes bad Z) ((capped (many (g + 1) Q) Q).answer (.ideal c y) w) ((model Q).answer (.ideal c y) r) := by
    refine (Sim.also (T := fun a b => a.1 = b.1 ∧ ((∃ u r', Tied bad 0 a.2 u r') → Along bad Z a.2 b.2)) ?_ (H.keeps _)).mono
      fun _ _ t => ⟨t.1.1, t.1.2 t.2⟩
    rw [ideal_yes H.tidy.corrupt h a, model, ideal_yes cr h b]; exact .ret ⟨congrArg some e, k⟩
  rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩) | y | a | a | _ | ⟨i, σ, p⟩
  · exact go rfl rfl rfl (H.name avoid)
  · have no (b : Prep) (i) (e : bad i) : b.may bad i sid t new = none := by
      unfold Prep.may; cases b.named sid; exacts [rfl, if_neg fun a => a.2.1 e]
    cases c with
    | none => exact go rfl rfl rfl fun _ => H
    | some i =>
      refine go (v := none) (v' := none) (z := w.shared) (z' := r.shared) ?_ ?_ rfl fun _ => H
      · show _ <$> (w.shared.1.1.may bad i sid t new).elim _ _ = _
        rw [no _ _ (h i rfl)]; rfl
      · show _ <$> (r.shared.1.1.may bad i sid t new).elim _ _ = _
        rw [no _ _ (h i rfl)]; rfl
  · cases c; exacts [go rfl rfl rfl fun _ => H, go (congrArg pure (if_pos (h _ rfl))) (congrArg pure (if_pos (h _ rfl))) rfl fun _ => H]
  · exact go rfl rfl ((H.near.board _ avoid).look rfl).symm fun _ => H
  · exact go rfl rfl ((H.near.board _ avoid).check rfl).symm fun _ => H
  · exact go rfl rfl H.heads.symm (H.boards (fun _ => same_cells ..) (fun _ => same_cells ..) ⟨H.near.offer, H.near.leave, rfl⟩)
  · exact go rfl rfl rfl (H.boards (fun _ => same_cells ..) (fun _ => same_cells ..)
      ⟨by simp only [Board.look, H.near.offer], by simp only [Board.look, H.near.leave], H.heads⟩)
/-- An adversary that leaves the sessions of `Z` alone meets the same game. -/
theorem along (p : Prog (Move (scheme Q)) Move.Reply α) (avoid : p.Calls (Touches Z ·) 0) :
    Sim (Goes bad Z) ((p.via toMany).serve (capped _ Q).answer w) (p.serve (model Q).answer r) := by
  rw [serve_via]
  refine Sim.serve (fun x w r l H => ?_) p avoid H
  have l : ¬ Touches Z x := by simpa using l
  cases x <;> simp only [toMany, serve_call]
  · exact .ask _ fun _ => .ret ⟨rfl, H⟩
  · exact along_step H l
  · rw [Model.answer, Model.answer, if_neg fun e => e.1, if_neg fun e => e.1]; exact .ret ⟨rfl, H⟩
  · exact along_ideal H _ l
theorem Along.goal (f : Forgery τ) : Sim Eq ((capped _ Q).unanswered 4 f w) ((model Q).unanswered 4 f r) := by
  have b : Bear (capped (many (g + 1) Q) Q) (model Q) := ⟨rfl, rfl⟩
  have b' : Bear (model Q) (capped (many (g + 1) Q) Q) := ⟨rfl, rfl⟩
  exact ((Sim.refl _).map (U := fun a a' => a = a') fun _ _ e => by
    rw [e]; exact propext (and_congr_right' ⟨H.log.protects b, H.log.symm.protects b'⟩)).map
      fun _ _ e => by rw [e]; exact propext (and_congr_right' ⟨H.log.new b, H.log.symm.new b'⟩)
end
theorem Sim.pr {Q : Type} {R : Q → Type} {p q : Prog Q R Prop} (s : Sim Eq p q) (E : Env Q R) : E.Pr p = E.Pr q := by
  have a := s.1 .ret .ret (fun _ _ e => e ▸ .refl _); have b := s.2 .ret .ret fun _ _ e => e ▸ .refl _
  rw [show p.bind .ret = p from bind_pure p, show q.bind .ret = q from bind_pure q] at a b
  exact le_antisymm (a.pr E) (b.pr E)
theorem along_first (k : List Pair) : Along (g := 0) (· ∈ C) (fun _ => False) (first C k : Cfg 1 Q)
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, k.getD 0 0), .init _⟩ :=
  ⟨⟨_, _, tied_first fun _ _ => rfl⟩, ⟨rfl, rfl, by funext; simp [first, Log.Corrupt], by funext; simp [first, Log.Started], by funext; simp [first, Log.Noted]⟩,
    ⟨fun _ _ _ => rfl, fun _ _ => .refl, fun _ _ => .refl, rfl, rfl⟩, fun _ _ => rfl, rfl, rfl, rfl, nofun,
    fun _ _ a => a.elim (· rfl |>.elim) nofun, fun _ _ _ _ _ _ => id, fun _ _ _ _ _ _ _ => id⟩
theorem scheme_play (A : Adversary (scheme Q) α) : (model Q).play C A = .draw Stock.key fun s =>
    (A (seen C)).serve (model Q).answer ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩ := by
  refine congrArg (Prog.draw _) (funext fun k => ?_)
  show Prog.serve _ _ _ = _
  unfold seen; congr!
theorem oneKey : OneKey := fun Q C A => by
  refine Sim.pr (Sim.bind (T := Goes (g := 0) (· ∈ C) fun _ => False) ?_ fun ⟨a, w⟩ ⟨b, r⟩ ⟨e, t⟩ => by cases e; exact t.goal _) _
  rw [many_play, scheme_play]
  refine .same (p := .draw Stock.key fun s => ((A (seen C)).via toMany).serve (capped _ Q).answer (first C [s])) (.draw _ fun s => ?_) fun σ h t => ?_
  · refine along (along_first [s]) _ ?_
    convert Prog.Calls.none (A (seen C)) 0 with x
    refine decide_eq_false fun h => ?_
    rcases x with _ | ⟨_, _, _ | _⟩ | _ | ⟨_, (_ | _) | _ | _ | _ | _ | _⟩ <;> first | exact h | simp [Touches] at h
  · simp only [lawWith, each, PMF.bind_eq', PMF.pure_eq', PMF.bind_bind, PMF.pure_bind]; rfl
end MoulinUnaided.Many
