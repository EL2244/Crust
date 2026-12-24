import Block.Requests.Proof.Moves
/-! # The adversary's calls of the resource and of the board, with lists -/
noncomputable section
namespace Block.Requests
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Block.Many
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {Q : Caps} {bad : ℕ → Prop} {w : Config (lists Q)} {u : Seen Q} {r : Config (scheme Q)} {c : Option ℕ}

theorem lists_ideal {y v} (e : w.log.Corrupt = bad) (h : ∀ i ∈ c, bad i) (a : (lists Q).ideal bad c y w.shared = pure v) :
    (model' Q).answer (.ideal c y) w = pure (some v.1, ⟨w.log, w.state, v.2⟩) := by rw [Model.answer, e, if_pos h, a]; rfl
theorem look_pass (e : r.log.Corrupt = bad) (y : Look rounds) : (pass (.ideal none (.inr (.inr y)))).serve (model Q).answer r =
    pure (some (r.shared.2.look bad y).1, ⟨r.log, r.state, r.shared.1, (r.shared.2.look bad y).2⟩) :=
  by rw [serve_pass, Model.answer, if_pos nofun, e]; rfl
theorem read_all (e : r.log.Corrupt = bad) (ρ : Round) (l : List Slot) :
    (turns (fun a _ => (fun v => ([v.join.getD 0], ())) <$> pass (.ideal none (.inr (.inr (.sum (ρ.single a)))))) l ()).serve (model Q).answer r =
      pure ((l.map fun a => (a, (r.shared.2.look bad (.sum (ρ.single a))).1.getD 0), ()), r) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [turns, serve_seq, Common.serve_map, look_pass e, map_pure, pure_bind, serve_seq]; exact congrArg (· >>= _) ih
theorem lookup_map {β : Type} (f : Slot → β) {a} {l : List Slot} : (l.map fun a => (a, f a)).lookup a = if a ∈ l then some (f a) else none := by
  induction l with
  | nil => rfl
  | cons b l ih => by_cases e : a = b <;> simp [List.lookup, e, ih, beq_false_of_ne]
abbrev Then (bad : ℕ → Prop) {ι : Type} (a : ι × Config (lists Q)) (b : (ι × Seen Q) × Config (scheme Q)) : Prop := a.1 = b.1.1 ∧ Tie bad a.2 b.1.2 b.2
variable (H : Tie bad w u r)
include H
theorem joint_sum (ρ S) (full : (u.board.look bad (.sum (Sum.inr ρ, S))).1.isSome) (ne : (honest bad S).Nonempty) :
    (w.shared.2.look bad (.sum (Sum.inr ρ, S))).1 = some (0, fun a => (((ρ.order.list.filter (· ∈ ρ.alive)).map fun a =>
      (a, (r.shared.2.look bad (.sum (ρ.single a))).1.getD 0)).lookup a).getD 0) := by
  have all (j) (m : j ∈ honest bad S) : ∃ x, w.shared.2.sent (.inr ρ, S) j = some x := by
    simp only [Board.look, Channels.total] at full
    split_ifs at full with f
    · have := f j m; rw [H.copy, Option.isSome_map] at this; exact Option.isSome_iff_exists.1 this
    · cases full
  choose! x hx using all
  have J (j m) := H.joint ρ S j _ (hx j m)
  obtain ⟨j₀, m₀⟩ := ne
  simp only [Board.look, Channels.total]
  rw [if_pos fun j m => by rw [hx j m]; rfl, Finset.sum_congr rfl fun j m => by rw [hx j m, Option.getD_some]]
  refine congrArg some (Prod.ext ((Prod.fst_sum ..).trans (Finset.sum_eq_zero fun j m => (J j m).2.2.1)) (funext fun a => ?_))
  rw [Prod.snd_sum, Finset.sum_apply]; dsimp only; rw [lookup_map]
  by_cases al : a ∈ ρ.alive
  · have e : (ρ.single a).2 = S := (J j₀ m₀).1.symm
    rw [if_pos (List.mem_filter.2 ⟨((J j₀ m₀).2.2.2.2 a al).1, decide_eq_true al⟩), e, if_pos fun j m => by rw [((J j m).2.2.2.2 a al).2]; rfl]
    exact Finset.sum_congr rfl fun j m => by rw [((J j m).2.2.2.2 a al).2]; rfl
  · rw [if_neg (by simp [al])]
    exact Finset.sum_eq_zero fun j m => (J j m).2.2.2.1 a al
theorem look_sim (y : Look rounds') : Sim (Then bad) (pure ((w.shared.2.look bad y).1, ⟨w.log, w.state, w.shared.1, (w.shared.2.look bad y).2⟩) : Ora _)
    ((u.look y).serve (model Q).answer r) := by
  have cu : u.log.Corrupt = bad := H.log ▸ H.corrupt
  rcases y with ⟨p | ρ, S⟩ | ⟨p | ρ, S⟩ | _ | ⟨j, σ, p⟩ <;> simp only [Seen.look, cu]
  · split_ifs with a
    · rw [Common.serve_map, look_pass H.rcorrupt]
      refine .ret ⟨?_, H⟩
      simp only [Board.look, Channels.total, H.wide.sent, if_pos a, Option.isSome_map, Option.join_some]
      split_ifs
      · exact congrArg some (Eq.trans (Finset.sum_congr rfl fun j _ => by cases r.shared.2.sent (p, S) j <;> rfl)
          (map_sum (AddMonoidHom.inl Val (Slot → Val)) ..).symm)
      · rfl
    · exact .ret ⟨by simp only [Board.look, Channels.total, H.wide.sent, if_neg a, H.blank], H⟩
  · split_ifs with a
    · rw [serve_seq, read_all H.rcorrupt]; exact .ret ⟨joint_sum H ρ S a.1 a.2, H⟩
    · refine .ret ⟨?_, H⟩
      simp only [Board.look, Channels.total, H.copy, Option.isSome_map] at a ⊢
      split_ifs at a ⊢
      · rw [Finset.not_nonempty_iff_eq_empty.1 fun e => a ⟨rfl, e⟩]; rfl
      · rfl
  · rw [Common.serve_map, look_pass H.rcorrupt]; exact .ret ⟨H.wide.check p S, H⟩
  · refine .ret ⟨?_, H⟩
    simp only [Board.look, Board.check, Channels.total, (H.uncounted ..).1, (H.uncounted ..).2]
    split_ifs with f
    · rw [Finset.eq_empty_of_forall_notMem fun j m => nomatch f j m]; rfl
    · rfl
  · exact .ret ⟨H.heads.symm, { H with wide := ⟨H.wide.1, H.wide.2, H.wide.3, H.wide.4, H.wide.5, H.wide.6⟩, heads := rfl }⟩
  · rw [Common.serve_map, look_pass H.rcorrupt]
    refine .ret ⟨rfl, { H with wide := ⟨H.wide.1, H.wide.2, H.wide.3, H.wide.4, fun i => ?_, fun i => ?_⟩ }⟩
    · by_cases e : i = j <;> simp [Board.look, e, H.wide.offer]
    · by_cases e : i = j <;> simp [Board.look, e, H.wide.leave]
theorem Tie.named {z : Prep × Pair} (h : ∀ o x, r.shared.1.1.named o = some x → z.1.named o = some x) :
    Tie bad ⟨w.log, w.state, z, w.shared.2⟩ u ⟨r.log, r.state, z, r.shared.2⟩ :=
  have t {j n o t} : Took w.log r.shared.1.1.named j n o t → Took w.log z.1.named j n o t :=
    fun ⟨a, b, c, d, e, f, g, i, j⟩ => ⟨a, b, c, d, e, f, g, i, h _ _ j⟩
  have b {i s t o k} (a : Batch r.shared.1.1.named i s t o k) : Batch z.1.named i s t o k := ⟨⟨a.1.1.imp fun _ => h _ _, a.1.2⟩, a.2⟩
  { H with
    prep := rfl
    known := fun i => ⟨fun s x a => b ((H.known i).1 s x a), fun k s t o x L a => b ((H.known i).2 k s t o x L a)⟩
    ordered := fun j k o a => (H.ordered j k o a).imp fun _ => t
    joint := fun ρ S j x a => let c := H.joint ρ S j x a; ⟨c.1, c.2.1.imp fun _ => t, c.2.2⟩ }
theorem move' (x) : Sim (Then bad) ((model' Q).answer x w) ((listHost x u).serve (model Q).answer r) := by
  have cu : u.log.Corrupt = bad := H.log ▸ H.corrupt
  rcases x with z | ⟨i, n, X⟩ | i | ⟨c, y⟩
  · exact .ask z fun _ => .ret ⟨rfl, H⟩
  · rw [listHost, H.log]
    split_ifs with g
    · rw [lists_step H.corrupt g, Common.serve_map]
      exact ⟨.sure_left () ((step_sim' H g).map fun _ _ ⟨a, b⟩ => ⟨congrArg some a, by rw [← a]; rw [H.log] at b; exact b⟩).1,
        .sure () ((step_sim' H g).map fun _ _ ⟨a, b⟩ => ⟨congrArg some a, by rw [← a]; rw [H.log] at b; exact b⟩).2⟩
    · rw [Model.answer, if_neg g]; exact .ret ⟨rfl, H⟩
  · rw [Model.answer, if_neg fun e => e.1]; exact .ret ⟨rfl, H⟩
  by_cases h : ∀ i ∈ c, bad i
  swap
  · rw [Model.answer, H.corrupt, if_neg h]
    rcases y with y | y | y <;> simp only [listHost, cu, if_neg h]
    · rw [Common.serve_map, serve_pass, model, ideal_no H.rcorrupt h]; exact .ret ⟨rfl, H⟩
    all_goals exact .ret ⟨rfl, H⟩
  rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩ | sid | sid) | y | y <;> simp only [listHost, cu, if_pos h]
  · rw [lists_ideal H.corrupt h (v := ((), (w.shared.1.1.name Q bad sid t N, w.shared.1.2), w.shared.2)) (by cases c <;> rfl), Common.serve_map,
      serve_pass, model, ideal_yes H.rcorrupt h (v := ((), (r.shared.1.1.name Q bad sid t N, r.shared.1.2), r.shared.2)) (by cases c <;> rfl), H.prep]
    refine .ret ⟨rfl, H.named fun o x a => ?_⟩
    simp only [name_eq]; split_ifs with e
    exacts [(update_of_ne (fun d => nomatch (d ▸ e.1).symm.trans a) ..).trans a, a]
  · have no (z : Prep × Pair) : (protocol Q).ideal bad c (.fetch sid t new) z = pure (none, z) := by
      cases c with
      | none => rfl
      | some i =>
        have : z.1.may bad i sid t new = none := by
          unfold Prep.may; cases z.1.named sid; exacts [rfl, if_neg fun e => e.2.1 (h i rfl)]
        show (z.1.may bad i sid t new).elim _ _ = _
        rw [this]; rfl
    rw [lists_ideal H.corrupt h (v := (none, w.shared)) (congrArg (_ <$> ·) (no _)), Common.serve_map, serve_pass, model,
      ideal_yes H.rcorrupt h (v := (none, r.shared)) (congrArg (_ <$> ·) (no _))]
    exact .ret ⟨rfl, H⟩
  · have no (z : Prep × Pair) : (protocol Q).ideal bad c (.join sid) z = pure ((), z) := by
      show Prog.ret ((), if ∃ j ∈ c, ¬ bad j then _ else _, _) = _
      rw [if_neg fun ⟨j, a, b⟩ => b (h j a)]; rfl
    rw [lists_ideal H.corrupt h (v := ((), w.shared)) (congrArg (_ <$> ·) (no _)), Common.serve_map, serve_pass, model,
      ideal_yes H.rcorrupt h (v := ((), r.shared)) (congrArg (_ <$> ·) (no _))]
    exact .ret ⟨rfl, H⟩
  · rw [Common.serve_map, serve_pass, model, Model.answer, Model.answer, H.corrupt, H.rcorrupt, if_pos h, if_pos h]
    show Sim _ (_ <$> _ <$> (protocol Q).ideal bad c (.coin sid) w.shared.1) (_ <$> _ <$> _ <$> (protocol Q).ideal bad c (.coin sid) r.shared.1)
    rw [H.prep]
    have e : (protocol Q).ideal bad c (.coin sid) r.shared.1 = if r.shared.1.1.Tosses Q sid then
        (fun k => (some k, r.shared.1.1.toss sid k, r.shared.1.2)) <$> sample (unif kit.Pub) else pure (r.shared.1.1.coins.lookup sid, r.shared.1) := by
      cases c <;> rfl
    rw [e]
    split_ifs
    · exact .draw _ fun k => .ret ⟨rfl, H.named (z := (r.shared.1.1.toss sid k, r.shared.1.2)) fun _ _ => id⟩
    · exact .ret ⟨rfl, H.named fun _ _ => id⟩
  · rw [lists_ideal H.corrupt h (v := (Act.idle (τ := τ') y, w.shared)) (by cases c; exacts [rfl, congrArg pure (if_pos (h _ rfl))])]
    exact .ret ⟨rfl, H⟩
  · rw [lists_ideal H.corrupt h rfl, Common.serve_map]
    refine (look_sim H y).map (U := Then bad) (f := fun a => (some a.1, a.2)) fun _ _ t => ?_
    exact ⟨congrArg some t.1, t.2⟩
end Block.Requests
