import MoulinUnaided.Proof.Many.Moves
/-! # The adversary's calls of the resource and of the board -/
noncomputable section
namespace MoulinUnaided.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
variable {G g : ℕ} {Q : Caps} {bad : ℕ → Prop} {w u : Cfg G Q} {r : Config (scheme Q)} {c : Option ℕ}

theorem ideal_yes {S : Scheme τ Oracle Oracle.Answer} {z : Config S} (e : z.log.Corrupt = bad) (h : ∀ i ∈ c, bad i) {y v}
    (a : S.ideal bad c y z.shared = pure v) : (capped S Q).answer (.ideal c y) z = pure (some v.1, ⟨z.log, z.state, v.2⟩) := by
  rw [Model.answer, e, if_pos h, a]; rfl
theorem ideal_no {S : Scheme τ Oracle Oracle.Answer} {z : Config S} (e : z.log.Corrupt = bad) (h : ¬ ∀ i ∈ c, bad i) (y) :
    (capped S Q).answer (.ideal c y) z = pure (none, z) := by rw [Model.answer, e, if_neg h]
theorem BoardCell.look {o} {B B' : Board rounds} (h : BoardCell o B B') {a : rounds.At} (e : a.1.sid = o) :
    (B'.look bad (.sum a)).1 = (B.look bad (.sum a)).1 := by simp only [Board.look, h.sent a e]
theorem same_cells {o} {B : Board rounds} (f l h) : BoardCell o B { B with offer := f, leave := l, heads := h } :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .rfl⟩
variable (H : Tied bad g w u r)
include H
theorem move_name (h : ∀ i ∈ c, bad i) (sid t N) : Sim (Follows bad g) ((capped (many G Q) Q).answer (.ideal c (.inl (.name sid t N))) w)
    ((keyHost g (.ideal c (.inl (.name sid t N))) u).serve (model Q).answer r) := by
  have cu : u.log.Corrupt = bad := H.ulog ▸ H.tidy.corrupt
  rw [ideal_yes H.tidy.corrupt h (v := ((), (all G Q bad).name sid t N w.shared.1, w.shared.2)) rfl, keyHost, serve_seq, serve_here,
    ideal_yes cu h (v := ((), (all G Q bad).name sid t N u.shared.1, u.shared.2)) rfl]
  simp only [all, nameUpTo_eq, H.unamed, H.ucount, map_pure, pure_bind]
  by_cases e : w.shared.1.1.named sid = none
  swap; · simp only [e, false_and, if_false]; exact .ret ⟨rfl, H⟩
  have H' := H.renumber e w.shared.1.1.count.1
  by_cases ok : t.Fit bad ∧ w.shared.1.1.count + inc t ≤ (G, Q.resharings, Q.batches)
  swap; · simp only [e, ok, true_and, if_true, if_false, H.unamed, Option.isSome_none, Bool.false_eq_true, false_and]; exact .ret ⟨rfl, H'⟩
  have H'' := H'.accept (N := N) e ok.1 ok.2.1 (update_self ..)
  simp only [e, ok, true_and, if_true, accept, update_self, Option.isSome_some]
  split_ifs at H'' ⊢ with f
  · have room : r.shared.1.1.count + inc t ≤ (1, Q.resharings, Q.batches) := by
      have a := ok.2.2; rw [H.rcount]
      refine ⟨?_, a⟩
      cases t <;> simp_all [inc, Task.old] <;> split_ifs <;> omega
    rw [serve_seq, serve_pass, model, ideal_yes H.rcorrupt h (v := ((), (r.shared.1.1.name Q bad sid t N, r.shared.1.2), r.shared.2)) rfl,
      name_eq, if_pos ⟨H.unnamed e, ok.1, room⟩]
    exact .ret ⟨rfl, by simpa only [accept, H.unamed, H.ucount] using H''⟩
  · exact .ret ⟨rfl, by simpa only [accept, H.unamed, H.ucount] using H''⟩
theorem move_ideal (y) : Sim (Follows bad g) ((capped _ Q).answer (.ideal c y) w) ((keyHost g (.ideal c y) u).serve (model Q).answer r) := by
  have cu : u.log.Corrupt = bad := H.ulog ▸ H.tidy.corrupt
  by_cases h : ∀ i ∈ c, bad i
  swap
  · have a (y) : (pass (.ideal c y)).serve (model Q).answer r = pure (none, r) := serve_pass _ |>.trans (ideal_no H.rcorrupt h y)
    have b (y) : (here (.ideal c y) u).serve (model Q).answer r = pure ((none, u), r) := by rw [serve_here, ideal_no cu h]; rfl
    rw [ideal_no H.tidy.corrupt h]
    rcases y with (_ | _) | _ | _ | _ | _ | _ <;> simp only [keyHost, serve_seq, serve_ite, serve_map, a, b, pure_bind, map_pure, ite_self]
    all_goals exact .ret ⟨rfl, H⟩
  have same {y v} (a : (many G Q).ideal bad c y w.shared = pure (v, w.shared)) (b : (many G Q).ideal bad c y u.shared = pure (v, u.shared)) :
      Sim (Follows bad g) ((capped _ Q).answer (.ideal c y) w) ((here (.ideal c y) u).serve (model Q).answer r) := by
    rw [serve_here, ideal_yes H.tidy.corrupt h a, ideal_yes cu h b]; exact .ret ⟨rfl, H⟩
  have sent {y v} (a : (many G Q).ideal bad c y w.shared = pure (v, w.shared)) (b : (scheme Q).ideal bad c y r.shared = pure (v, r.shared)) :
      Sim (Follows bad g) ((capped _ Q).answer (.ideal c y) w) (((·, u) <$> pass (.ideal c y)).serve (model Q).answer r) := by
    rw [serve_map, serve_pass, model, ideal_yes H.tidy.corrupt h a, ideal_yes H.rcorrupt h b]; exact .ret ⟨rfl, H⟩
  rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩) | y | a | a | _ | ⟨i, σ, p⟩
  · exact move_name H h sid t N
  · have no (z : World Keys) : (many G Q).ideal bad c (.inl (.fetch sid t new)) z = pure (none, z) := by
      obtain ⟨⟨b, k⟩, B⟩ := z
      cases c with
      | none => rfl
      | some i =>
        have : b.may bad i sid t new = none := by
          unfold Prep.may; cases b.named sid; exacts [rfl, if_neg fun e => e.2.1 (h i rfl)]
        show _ <$> (b.may bad i sid t new).elim _ _ = _
        rw [this]; rfl
    exact same (no _) (no _)
  · have no (z : World Keys) : (many G Q).ideal bad c (.inr (.inl y)) z = pure (Act.idle (τ := τ) y, z) := by
      cases c; exacts [rfl, congrArg pure (if_pos (h _ rfl))]
    exact same (no _) (no _)
  · rw [keyHost]; split_ifs with o
    · exact sent rfl (congrArg (fun v => Prog.ret (v, r.shared)) ((H.rnear.board _ (Ours.free (H.ours.1 o))).look rfl))
    · exact same rfl (congrArg (fun v => Prog.ret (v, u.shared)) ((H.unear.board _ (o ∘ H.ours.2)).look rfl))
  · rw [keyHost]; split_ifs with o
    · exact sent rfl (congrArg (fun v => Prog.ret (v, r.shared)) ((H.rnear.board _ (Ours.free (H.ours.1 o))).check rfl))
    · exact same rfl (congrArg (fun v => Prog.ret (v, u.shared)) ((H.unear.board _ (o ∘ H.ours.2)).check rfl))
  · show Sim _ _ ((here _ u).serve _ r)
    rw [serve_here, ideal_yes H.tidy.corrupt h rfl, ideal_yes cu h rfl]
    exact .ret ⟨congrArg some H.uheads.symm, H.boards (fun _ => same_cells ..) (fun _ => same_cells ..) (fun _ => .refl)
      ⟨H.unear.offer, H.unear.leave, rfl⟩ ⟨H.rnear.offer, H.rnear.leave, H.rheads⟩⟩
  · rw [keyHost, serve_seq, serve_pass, model, ideal_yes H.rcorrupt h rfl, pure_bind, ← model, serve_here, ideal_yes H.tidy.corrupt h rfl,
      ideal_yes cu h rfl]
    exact .ret ⟨rfl, H.boards (fun _ => same_cells ..) (fun _ => same_cells ..) (fun _ => same_cells ..)
      ⟨by simp only [Board.look, H.unear.offer], by simp only [Board.look, H.unear.leave], H.uheads⟩
      ⟨by simp only [Board.look, H.rnear.offer], by simp only [Board.look, H.rnear.leave], H.rheads⟩⟩
theorem move (x) : Sim (Follows bad g) ((capped _ Q).answer x w) ((keyHost g x u).serve (model Q).answer r) := by
  cases x with
  | oracle z => exact .ask z fun _ => .ret ⟨rfl, H⟩
  | step => exact move_step H
  | corrupt i =>
    show Sim _ _ ((here _ u).serve _ r)
    rw [serve_here, Model.answer, Model.answer, if_neg fun e => e.1, if_neg fun e => e.1]; exact .ret ⟨rfl, H⟩
  | ideal => exact move_ideal H _
end MoulinUnaided.Many
