import Block.Proof.Many.Moves
/-! # The adversary's calls of the resource and of the board -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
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
theorem renumbered {z : Prep × Keys} {sid j o} (h : z.1.named sid = none) (v) :
    Ours j (z.1, ⟨z.2.key, update z.2.number sid v⟩) o ↔ Ours j z o := by
  have ne {o} (a : z.1.named o ≠ none) : update z.2.number sid v o = z.2.number o := update_of_ne (a := o) (fun e => a (e ▸ h)) ..
  exact ⟨fun b => Ours.mono (z := (z.1, ⟨z.2.key, update z.2.number sid v⟩)) (z' := z) (fun _ _ => id) (fun _ _ _ a => (ne (a.trans_ne nofun)).symm) b,
    fun b => Ours.mono (z := z) (z' := (z.1, ⟨z.2.key, update z.2.number sid v⟩)) (fun _ _ => id) (fun _ _ _ a => ne (a.trans_ne nofun)) b⟩
variable (H : Tied bad g w u r)
include H
theorem move_name (h : ∀ i ∈ c, bad i) (sid t N) : Sim (Follows bad g) ((capped (many G Q) Q).answer (.ideal c (.inl (.name sid t N))) w)
    ((keyHost g (.ideal c (.inl (.name sid t N))) u).serve (model Q).answer r) := by
  have cu : u.log.Corrupt = bad := H.ulog ▸ H.tidy.corrupt
  rw [ideal_yes H.tidy.corrupt h (v := ((), (all G Q bad).name sid t N w.shared.1, w.shared.2)) rfl, keyHost, serve_seq, serve_here,
    ideal_yes cu h (v := ((), (all G Q bad).name sid t N u.shared.1, u.shared.2)) rfl]
  have tu : u.shared.1.1.Tossed sid t ↔ w.shared.1.1.Tossed sid t := by cases t <;> simp only [Prep.Tossed, H.ucoins]
  have su : Serves g u.shared.1 t ↔ Serves g w.shared.1 t := by cases t <;> simp only [Serves, H.ucount, H.ours]
  simp only [all, nameUpTo_eq, H.unamed, H.ucount, map_pure, pure_bind, tu, su]
  by_cases e : w.shared.1.1.named sid = none
  swap; · simp only [e, false_and, if_false]; exact .ret ⟨rfl, H⟩
  have H' := H.renumber e w.shared.1.1.count.1
  by_cases ok : t.Fit bad ∧ w.shared.1.1.count + inc t ≤ (G, Q.resharings, Q.blocks) ∧ w.shared.1.1.Tossed sid t ∧ t.Homed sid
  swap; · simp only [e, ok, true_and, if_true, if_false, H.unamed, Option.isSome_none, Bool.false_eq_true, false_and]; exact .ret ⟨rfl, H'⟩
  have root (old h S k) (a : t = .batch old h S k) : w.shared.1.1.drawn old ≠ none := by
    subst a; exact (show home sid = old from ok.2.2.2) ▸ H.tidy.coined sid ((show _ = _ from ok.2.2.1).trans_ne nofun)
  have H'' := H'.accept (N := N) e ok.1 ok.2.1.1 (update_self ..) root
  have sv : Serves g (w.shared.1.1, ⟨w.shared.1.2.key, update w.shared.1.2.number sid w.shared.1.1.count.1⟩) t ↔ Serves g w.shared.1 t := by
    cases t; exacts [.rfl, .rfl, renumbered e _]
  simp only [sv] at H''
  simp only [e, ok, true_and, if_true, accept, update_self, Option.isSome_some]
  split_ifs at H'' ⊢ with f
  · have room : r.shared.1.1.count + inc t ≤ (1, Q.resharings, Q.blocks) := by
      obtain ⟨a, b₁, b₂⟩ := H.rcount; obtain ⟨c₀, c₁, c₂⟩ := ok.2.1
      cases t <;> simp only [inc, Serves, Prod.fst_add, Prod.snd_add, Prod.le_def] at f c₀ c₁ c₂ ⊢ <;> omega
    have tr : r.shared.1.1.Tossed sid t := by
      cases t with
      | batch old => exact ((H.rnear.prep old (Ours.free f)).coins sid ok.2.2.2).trans ok.2.2.1
      | _ => trivial
    rw [serve_seq, serve_pass, model, ideal_yes H.rcorrupt h (v := ((), (r.shared.1.1.name Q bad sid t N, r.shared.1.2), r.shared.2)) rfl,
      name_eq, if_pos ⟨H.unnamed e, ok.1, room, tr⟩]
    exact .ret ⟨rfl, by simpa only [accept, H.unamed, H.ucount] using H''⟩
  · exact .ret ⟨rfl, by simpa only [accept, H.unamed, H.ucount] using H''⟩
theorem move_coin (h : ∀ i ∈ c, bad i) (sid) : Sim (Follows bad g) ((capped (many G Q) Q).answer (.ideal c (.inl (.coin sid))) w)
    ((keyHost g (.ideal c (.inl (.coin sid))) u).serve (model Q).answer r) := by
  have cu : u.log.Corrupt = bad := H.ulog ▸ H.tidy.corrupt
  have ask {z : Cfg G Q} (e : z.log.Corrupt = bad) : (capped (many G Q) Q).answer (.ideal c (.inl (.coin sid))) z =
      if z.shared.1.1.Tosses Q sid then .draw (unif kit.Pub) fun k => .ret (some (some k), ⟨z.log, z.state, (z.shared.1.1.toss sid k, z.shared.1.2), z.shared.2⟩)
      else .ret (some (z.shared.1.1.coins.lookup sid), z) := by
    rw [Model.answer, e, if_pos h]
    show _ <$> _ <$> (if z.shared.1.1.Tosses Q sid then _ else _) = _
    split_ifs <;> rfl
  have ask₁ : (model Q).answer (.ideal c (.inl (.coin sid))) r =
      if r.shared.1.1.Tosses Q sid then .draw (unif kit.Pub) fun k => .ret (some (some k), ⟨r.log, r.state, (r.shared.1.1.toss sid k, r.shared.1.2), r.shared.2⟩)
      else .ret (some (r.shared.1.1.coins.lookup sid), r) := by
    rw [model, Model.answer, H.rcorrupt, if_pos h]
    show _ <$> _ <$> (if r.shared.1.1.Tosses Q sid then _ else _) = _
    split_ifs <;> rfl
  rw [ask H.tidy.corrupt, keyHost]
  dsimp only
  by_cases o : Ours g u.shared.1 (home sid) ∧ u.shared.1.1.coins.lookup sid = none ∧ u.shared.1.1.coins.length < Q.blocks
  · rw [if_pos o, serve_map, serve_pass, ask₁]
    have ow := H.ours.1 o.1; have cell := H.rnear.prep _ (Ours.free ow)
    have l₀ : w.shared.1.1.coins.lookup sid = none := H.ucoins ▸ o.2.1
    have l₁ : w.shared.1.1.coins.length < Q.blocks := H.ucoins ▸ o.2.2
    by_cases j : sid ∈ w.shared.1.1.joined
    · rw [if_pos ⟨j, l₀, l₁⟩, if_pos ⟨(cell.joined sid rfl).2 j, (cell.coins sid rfl).trans l₀, H.rcoins.trans_lt l₁⟩]
      exact .draw _ fun k => .ret ⟨rfl, by have := H.toss (k := k) j; rwa [if_pos ow] at this⟩
    · rw [if_neg fun a => j a.1, if_neg fun a => j ((cell.joined sid rfl).1 a.1), cell.coins sid rfl, l₀]
      exact .ret ⟨rfl, H⟩
  · rw [if_neg o, serve_here, ask cu]
    by_cases a : w.shared.1.1.Tosses Q sid
    · have no : ¬ Ours g w.shared.1 (home sid) := fun b => o ⟨H.ours.2 b, H.ucoins ▸ a.2⟩
      rw [if_pos a, if_pos ⟨((H.unear.prep _ no).joined sid rfl).2 a.1, H.ucoins ▸ a.2⟩]
      exact .draw _ fun k => .ret ⟨rfl, by have := H.toss (k := k) a.1; rwa [if_neg no] at this⟩
    · have b : ¬ u.shared.1.1.Tosses Q sid := fun b => a ⟨((H.unear.prep _ fun x => o ⟨H.ours.2 x, b.2⟩).joined sid rfl).1 b.1, H.ucoins ▸ b.2⟩
      rw [if_neg a, if_neg b, H.ucoins]
      exact .ret ⟨rfl, H⟩
theorem move_ideal (y) : Sim (Follows bad g) ((capped _ Q).answer (.ideal c y) w) ((keyHost g (.ideal c y) u).serve (model Q).answer r) := by
  have cu : u.log.Corrupt = bad := H.ulog ▸ H.tidy.corrupt
  by_cases h : ∀ i ∈ c, bad i
  swap
  · have a (y) : (pass (.ideal c y)).serve (model Q).answer r = pure (none, r) := serve_pass _ |>.trans (ideal_no H.rcorrupt h y)
    have b (y) : (here (.ideal c y) u).serve (model Q).answer r = pure ((none, u), r) := by rw [serve_here, ideal_no cu h]; rfl
    rw [ideal_no H.tidy.corrupt h]
    rcases y with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;>
      simp only [keyHost, serve_seq, serve_ite, serve_map, a, b, pure_bind, map_pure, ite_self, Option.join_none, Option.elim_none]
    all_goals exact .ret ⟨rfl, H⟩
  have same {y v} (a : (many G Q).ideal bad c y w.shared = pure (v, w.shared)) (b : (many G Q).ideal bad c y u.shared = pure (v, u.shared)) :
      Sim (Follows bad g) ((capped _ Q).answer (.ideal c y) w) ((here (.ideal c y) u).serve (model Q).answer r) := by
    rw [serve_here, ideal_yes H.tidy.corrupt h a, ideal_yes cu h b]; exact .ret ⟨rfl, H⟩
  have sent {y v} (a : (many G Q).ideal bad c y w.shared = pure (v, w.shared)) (b : (scheme Q).ideal bad c y r.shared = pure (v, r.shared)) :
      Sim (Follows bad g) ((capped _ Q).answer (.ideal c y) w) (((·, u) <$> pass (.ideal c y)).serve (model Q).answer r) := by
    rw [serve_map, serve_pass, model, ideal_yes H.tidy.corrupt h a, ideal_yes H.rcorrupt h b]; exact .ret ⟨rfl, H⟩
  rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩ | sid | sid) | y | a | a | _ | ⟨i, σ, p⟩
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
  · have no (z : World Keys) : (many G Q).ideal bad c (.inl (.join sid)) z = pure ((), z) := by
      show Prog.ret ((), (if ∃ j ∈ c, ¬ bad j then _ else _, _), _) = _
      rw [if_neg fun ⟨j, a, b⟩ => b (h j a)]; rfl
    exact same (no _) (no _)
  · exact move_coin H h sid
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
end Block.Many
