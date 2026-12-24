import MoulinUnaided.Requests.Many.Proof.Round
/-! # The reduction answers each move as the game with lists does -/
noncomputable section
namespace MoulinUnaided.Lists.Keys
open Common Common.Threshold Common.Channels Moulin Classical Function Many
open IdealSigner (Oracle)
section
variable {G : ℕ} {Q : Caps} {bad : ℕ → Prop} {i n : ℕ} {w : Config (lists G Q)} {u : Seen G Q} {r : Config (many G Q)} {X : Command τ' ⊕ In ⊕ Reply}
theorem lists_step (c : w.log.Corrupt = bad) (h : Guard w.log i n X) : (model' G Q).answer (.step i n X) w = .draw (.pure ()) fun _ =>
    (fun ρ => (some ρ.1.1, ⟨w.log.add (.step i n X ρ.1.1.1 ρ.1.1.2), update w.state i ρ.1.2, ρ.2⟩)) <$> (step i n (w.state i) X).serve (host' G Q bad i) w.shared := by
  rw [Model.answer, if_pos h, ← lists_link (c ▸ h.1), c]
  refine congrArg (Prog.draw _) (funext fun _ => (Prog.bind_ret_left ..).trans (congrArg (Prog.bind _) (funext fun ρ => congrArg Prog.ret ?_)))
  congr!
theorem serve_oracles' {α : Type} (q : Ora α) (z) : (q.via fun z => (.ask (.inl (.inl z)) .ret : Party' _)).serve (host' G Q bad i) z = (·, z) <$> q := by
  induction q with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
abbrev After (bad : ℕ → Prop) (w : Config (lists G Q)) (u : Seen G Q) (i n : ℕ) (X : Command τ' ⊕ In ⊕ Reply)
    (ρ : (((lists G Q).Out × List (Note τ')) × State) × World') (ρ' : (((lists G Q).Out × List (Note τ')) × Seen G Q) × Config (many G Q)) : Prop :=
  ρ.1.1 = ρ'.1.1 ∧ Tie bad ⟨w.log.add (.step i n X ρ.1.1.1 ρ.1.1.2), update w.state i ρ.1.2, ρ.2⟩
    { ρ'.1.2 with log := u.log.add (.step i n X ρ.1.1.1 ρ.1.1.2) } ρ'.2
variable (H : Tie bad w u r) (g : Guard w.log i n X)
include H g
theorem round_sim {o x Go notes} (O : Opens u (r.state i) i n X o x Go notes) :
    Sim (After bad w u i n X) ((round i n (w.state i) o x notes).serve (host' G Q bad i) w.shared) ((u.round i n o x notes).serve (model G Q).answer r) := by
  have cu : u.log.Corrupt = bad := H.log ▸ H.corrupt
  have P := pace (G := G) (Q := Q) (o := o) (x := x) (Go := Go) (n := n) o.list (.start H.rcorrupt H.rheads) o.once (H.corrupt ▸ g.1)
    (le_trans (Set.encard_le_encard (H.attempts (P' := (X = .inl ·)) ?_)) g.2.1) (fun a m e c st => ?_) (fun a m b _ => fresh_place H O m b) fun a m z e₁ e₂ e₃ => ?_
  · rw [round, Seen.round, serve_seq, serve_seq, serve_oracles', bind_map_left, H.state]
    refine P.bind fun ⟨l, m⟩ ⟨⟨l', _⟩, r'⟩ ⟨a, b, P⟩ => ?_
    dsimp only at a b P; subst a b
    simp only [sends_head, placeOf_map, follows_head, cu, H.orders, List.nil_append] at P ⊢
    cases e : placeOf o (sends l) with
    | none =>
      have z : sends l = [] := List.head?_eq_none_iff.1 (Option.map_eq_none_iff.1 e)
      refine .ret ⟨rfl, ?_⟩
      simpa [z] using H.round g O P (.inl ⟨z, rfl, rfl, rfl, rfl⟩)
    | some p =>
      have := H.round g O P (.inr ⟨p, e, rfl, rfl, rfl, rfl⟩)
      cases f : follows l <;> rw [f] at this <;> exact .ret ⟨rfl, by simpa using this⟩
  · rintro h S msg sid a ⟨a', m, e⟩
    rcases O with ⟨hd, S', rfl, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ <;> cases e
    exact ⟨hd, _, _, _, m, rfl⟩
  · obtain ⟨k, ⟨b, -⟩ | ⟨_, _, _, _, _, _, b, -, -, d⟩⟩ := H.started _ _ _ st
    · cases (run_inj b).2
    · rcases O with ⟨_, _, rfl, -⟩ | ⟨_, _, -, rfl, -⟩
      exacts [g.2.2 rfl _ ((run_inj b).1 ▸ d), nomatch e]
  · rcases O with ⟨hd, S, -, rfl, -, v, G, f⟩ | ⟨y, V, -, rfl, -, v, e, G⟩
    · exact turn_start (e₁ ▸ G) v (e₃.not.2 (f a m))
    · rw [← e₁] at G
      by_cases c : (r.state i).runs (run n a) = none
      · exact turn_next G v (.inl (e₂.trans c)) fun d => (d (e₂.trans c)).elim
      · obtain ⟨_, b, -, d, s⟩ := H.live i n a c; cases b.symm.trans e
        exact turn_next G v (e₂ ▸ d) fun _ => e₃.2 s
theorem aside_sim {x} (hx : (∃ c' c, X = .inl c' ∧ plain c' = some c ∧ x = .inl c) ∨ ∃ y, X = .inr (.inl y) ∧ x = .inr y) :
    Sim (After bad w u i n X) ((aside i n (w.state i) x).serve (host' G Q bad i) w.shared) ((u.aside i n x).serve (model G Q).answer r) := by
  have ns (q) : x ≠ .inl (.sign q) := by
    obtain ⟨_, _, -, d, rfl⟩ | ⟨_, -, rfl⟩ := hx; exacts [fun e => plain_sign d q (Sum.inl.inj e), nofun]
  have gr : ¬ r.log.Corrupt i ∧ (model G Q).allows r.log i (run n none) x ∧ (x.isLeft → ∀ c, ¬ r.log.Started i (run n none) c) := by
    refine ⟨H.rcorrupt ▸ H.corrupt ▸ g.1, le_trans (Set.encard_le_encard ((H.attempts (P' := fun _ => False) fun _ _ _ _ _ e => (ns _ e).elim).trans
      (by rintro _ ⟨h, S, m, l, a, b⟩; exact ⟨h, S, m, l, a, b.resolve_left id⟩))) H.cap, fun e c st => ?_⟩
    obtain ⟨k, ⟨b, _, d, -⟩ | ⟨_, _, _, _, _, _, b, -⟩⟩ := H.started _ _ _ st
    · obtain ⟨_, _, rfl, -⟩ | ⟨_, -, rfl⟩ := hx; exacts [g.2.2 rfl _ ((run_inj b).1 ▸ d), nomatch e]
    · cases (run_inj b).2
  rw [aside, Seen.aside, pushed, Common.serve_map, serve_via, serve_seq, serve_seq, serve_pass, one_step H.rcorrupt gr, H.state]
  refine .sure () ?_
  show Sim _ (_ <$> _) (((_ <$> _) >>= _) >>= _)
  rw [bind_map_left, LawfulMonad.bind_assoc]
  have hq : Leaves (fun ρ : Res × World' => x.isRight → (r.state i).runs (run n none) = none → ρ.1 = ((none, []), r.state i))
      (((r.state i).step i (run n none) x).serve (fun c z => (wide c).serve (host' G Q bad i) z) w.shared) := by
    cases x with
    | inl => exact .of_forall (fun _ => nofun) _
    | inr y =>
      by_cases h : (r.state i).runs (run n none) = none
      exacts [by simp only [Machine.step, h]; exact fun _ _ => rfl, .of_forall (fun _ _ a => (h a).elim) _]
  refine (((solo_step (i := i) ⟨H.known i, rfl, fun _ _ => rfl, H.off i n⟩ x ns).serve wide_call (s := w.shared) (s' := r.shared)
    ⟨H.prep, rfl, H.wide, ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, by rw [H.rheads]; exact (List.append_nil _).symm⟩).leaves hq).bind
    fun ⟨ρ, z'⟩ ⟨_, z⟩ ⟨⟨⟨e, K, _⟩, B⟩, hq⟩ => ?_
  cases (e : ρ = _)
  rw [serve_seq, serve_pass, one_heads]
  exact .ret ⟨rfl, H.aside g hx K B hq⟩
theorem step_sim' : Sim (After bad w u i n X) ((step i n (w.state i) X).serve (host' G Q bad i) w.shared) ((u.step i n X).serve (model G Q).answer r) := by
  have idle (h : ∀ c, X = .inl c → plain c = none) : Sim (After bad w u i n X) (pure (((none, []), w.state i), w.shared) : Ora _) (pure (((none, []), u), r)) :=
    .ret ⟨rfl, H.idle g h⟩
  rcases X with c | x | y
  · by_cases s : ∃ h S msg sid l, c = .sign ⟨h, S, msg, .inr (sid, l)⟩
    · obtain ⟨h, S, msg, sid, l, rfl⟩ := s
      simp only [step, Seen.step, H.spent, H.state]
      split_ifs with ok
      · exact round_sim H g (.inl ⟨h, S, rfl, rfl, rfl, rfl, .rfl, ok.2⟩)
      · exact idle fun _ e => by cases e; rfl
    · rw [step, Seen.step]
      any_goals exact fun _ _ _ _ _ e => s ⟨_, _, _, _, _, e⟩
      cases e : plain c
      exacts [idle fun _ a => by cases a; exact e, aside_sim H g (.inl ⟨_, _, rfl, e, rfl⟩)]
  · exact aside_sim H g (.inr ⟨_, rfl, rfl⟩)
  · simp only [step, Seen.step, H.orders]
    cases e : u.orders i n
    exacts [idle nofun, round_sim H g (.inr ⟨_, _, rfl, rfl, rfl, rfl, e, .rfl⟩)]
end
variable {G : ℕ} {Q : Caps} {bad : ℕ → Prop} {w : Config (lists G Q)} {u : Seen G Q} {r : Config (many G Q)} {c : Option ℕ}
theorem lists_ideal {y v} (e : w.log.Corrupt = bad) (h : ∀ i ∈ c, bad i) (a : (lists G Q).ideal bad c y w.shared = pure v) :
    (model' G Q).answer (.ideal c y) w = pure (some v.1, ⟨w.log, w.state, v.2⟩) := by rw [Model.answer, e, if_pos h, a]; rfl
theorem look_pass (e : r.log.Corrupt = bad) (y : Look rounds) : (pass (.ideal none (.inr (.inr y)))).serve (model G Q).answer r =
    pure (some (r.shared.2.look bad y).1, ⟨r.log, r.state, r.shared.1, (r.shared.2.look bad y).2⟩) :=
  by rw [serve_pass, Model.answer, if_pos nofun, e]; rfl
theorem read_all (e : r.log.Corrupt = bad) (ρ : Round) (l : List Slot) :
    (turns (fun a _ => (fun v => ([v.join.getD 0], ())) <$> pass (.ideal none (.inr (.inr (.sum (ρ.single a)))))) l ()).serve (model G Q).answer r =
      pure ((l.map fun a => (a, (r.shared.2.look bad (.sum (ρ.single a))).1.getD 0), ()), r) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [turns, serve_seq, Common.serve_map, look_pass e, map_pure, pure_bind, serve_seq]; exact congrArg (· >>= _) ih
abbrev Then (bad : ℕ → Prop) {ι : Type} (a : ι × Config (lists G Q)) (b : (ι × Seen G Q) × Config (many G Q)) : Prop := a.1 = b.1.1 ∧ Tie bad a.2 b.1.2 b.2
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
    ((u.look y).serve (model G Q).answer r) := by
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
theorem Tie.named {z : Prep × Keys} (h : ∀ o x, r.shared.1.1.named o = some x → z.1.named o = some x) :
    Tie bad ⟨w.log, w.state, z, w.shared.2⟩ u ⟨r.log, r.state, z, r.shared.2⟩ :=
  have t {j n o t} : Took w.log r.shared.1.1.named j n o t → Took w.log z.1.named j n o t :=
    fun ⟨a, b, c, d, e, f, g, i, j⟩ => ⟨a, b, c, d, e, f, g, i, h _ _ j⟩
  have b {i s t o k} (a : Batch r.shared.1.1.named i s t o k) : Batch z.1.named i s t o k := ⟨⟨a.1.1.imp fun _ => h _ _, a.1.2⟩, a.2⟩
  { H with
    prep := rfl
    known := fun i => ⟨fun s x a => b ((H.known i).1 s x a), fun k s t o x L a => b ((H.known i).2 k s t o x L a)⟩
    ordered := fun j k o a => (H.ordered j k o a).imp fun _ => t
    joint := fun ρ S j x a => let c := H.joint ρ S j x a; ⟨c.1, c.2.1.imp fun _ => t, c.2.2⟩ }
theorem move' (x) : Sim (Then bad) ((model' G Q).answer x w) ((listHost x u).serve (model G Q).answer r) := by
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
  rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩) | y | y <;> simp only [listHost, cu, if_pos h]
  · rw [lists_ideal H.corrupt h (v := ((), (all G Q bad).name sid t N w.shared.1, w.shared.2)) (by cases c <;> rfl), Common.serve_map,
      serve_pass, model, ideal_yes H.rcorrupt h (v := ((), (all G Q bad).name sid t N r.shared.1, r.shared.2)) (by cases c <;> rfl), H.prep]
    refine .ret ⟨rfl, H.named fun o x a => ?_⟩
    simp only [all, nameUpTo_eq]; split_ifs with e
    exacts [(update_of_ne (fun d => nomatch (d ▸ e.1).symm.trans a) ..).trans a, a]
  · have no (z : Prep × Keys) : (manyProtocol G Q).ideal bad c (.fetch sid t new) z = pure (none, z) := by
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
  · rw [lists_ideal H.corrupt h (v := (Act.idle (τ := τ') y, w.shared)) (by cases c; exacts [rfl, congrArg pure (if_pos (h _ rfl))])]
    exact .ret ⟨rfl, H⟩
  · rw [lists_ideal H.corrupt h rfl, Common.serve_map]
    refine (look_sim H y).map (U := Then bad) (f := fun a => (some a.1, a.2)) fun _ _ t => ?_
    exact ⟨congrArg some t.1, t.2⟩
end MoulinUnaided.Lists.Keys
