import Block.Proof.Many.Names
import Common.Threshold.Proof.Copies
/-! # The reduction answers each move as the game with many keys does -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {G g : ℕ} {Q : Caps} {bad : ℕ → Prop} {i n : ℕ} {w u : Cfg G Q} {r : Config (scheme Q)} {x : Command τ ⊕ In}

theorem many_link (hon : ¬ bad i) (l : ¬ Astray x) (m z) :
    ((many G Q).step i n x () m).serve ((many G Q).link bad i) z = (m.step i n x).serve (host (all G Q bad) Q bad i) z := by
  refine (serve_via ..).trans ?_
  show Prog.serve _ (if Astray x then _ else _) _ = _
  rw [if_neg l]
  refine congrArg (fun h => Prog.serve h _ _) (funext₂ fun c s => ?_)
  rcases c with (y | y) | y
  · exact (serve_call ..).trans rfl
  · cases y with
    | name => rfl
    | join =>
      refine (serve_call ..).trans ?_
      show Prog.ret ((), (if ∃ j ∈ some i, ¬ bad j then _ else _, _), _) = _
      rw [if_pos ⟨i, rfl, hon⟩]; rfl
    | _ => exact (serve_call ..).trans rfl
  · show Prog.ret (if bad i then _ else _) = _
    rw [if_neg hon]; rfl
theorem one_link (hon : ¬ bad i) (m z) :
    ((scheme Q).step i n x () m).serve ((scheme Q).link bad i) z = (m.step i n x).serve (host (one Q bad) Q bad i) z := by
  refine (serve_via ..).trans (congrArg (fun h => Prog.serve h _ _) (funext₂ fun c s => ?_))
  rcases c with (y | y) | y
  · exact (serve_call ..).trans rfl
  · cases y with
    | name => rfl
    | join =>
      refine (serve_call ..).trans ?_
      show Prog.ret ((), (if ∃ j ∈ some i, ¬ bad j then _ else _, _), _) = _
      rw [if_pos ⟨i, rfl, hon⟩]; rfl
    | _ => exact (serve_call ..).trans rfl
  · show Prog.ret (if bad i then _ else _) = _
    rw [if_neg hon]; rfl
abbrev Guard (w : Cfg G Q) (i n : ℕ) (x : Command τ ⊕ In) : Prop :=
  ¬ w.log.Corrupt i ∧ (capped _ Q).allows w.log i n x ∧ (x.isLeft → ∀ c, ¬ w.log.Started i n c)
theorem many_step (c : w.log.Corrupt = bad) (h : Guard w i n x) (l : ¬ Astray x) : (capped _ Q).answer (.step i n x) w = .draw (.pure ()) fun _ =>
    (fun ρ => (some ρ.1.1, next w i n x ρ)) <$> ((w.state i).step i n x).serve (host (all G Q bad) Q bad i) w.shared := by
  rw [Model.answer, if_pos h, ← many_link (c ▸ h.1) l, c]
  refine congrArg (Prog.draw _) (funext fun _ => (Prog.bind_ret_left ..).trans (congrArg (Prog.bind _) (funext fun ρ => congrArg Prog.ret ?_)))
  unfold next; congr!
theorem many_refuses (h : Guard w i n x) (l : Astray x) : (capped _ Q).answer (.step i n x) w = .draw (.pure ()) fun _ =>
    .ret (some (none, []), ⟨w.log.add (.step i n x none []), w.state, w.shared⟩) := by
  have e : (many G Q).step i n x () (w.state i) = .ret ((none, []), w.state i) := by
    show Prog.via _ (if Astray x then _ else _) = _
    rw [if_pos l]; rfl
  rw [Model.answer, if_pos h]
  refine congrArg (Prog.draw _) (funext fun _ => (Prog.bind_ret_left ..).trans ?_)
  rw [e]
  simp only [Prog.serve, Prog.bind_eq, Prog.bind_ret_left, update_eq_self, Prog.pure_eq]
theorem one_step (c : r.log.Corrupt = bad)
    (h : ¬ r.log.Corrupt i ∧ (model Q).allows r.log i n x ∧ (x.isLeft → ∀ c, ¬ r.log.Started i n c)) :
    (model Q).answer (.step i n x) r = .draw (.pure ()) fun _ =>
    (fun ρ => (some ρ.1.1, ⟨r.log.add (.step i n x ρ.1.1.1 ρ.1.1.2), update r.state i ρ.1.2, ρ.2⟩)) <$>
      ((r.state i).step i n x).serve (host (one Q bad) Q bad i) r.shared := by
  rw [Model.answer, if_pos h, ← one_link (c ▸ h.1), c]
  refine congrArg (Prog.draw _) (funext fun _ => (Prog.bind_ret_left ..).trans (congrArg (Prog.bind _) (funext fun ρ => congrArg Prog.ret ?_)))
  congr!
theorem one_heads : (model Q).answer (.ideal none (.inr (.inr .heads))) r =
    pure (some r.shared.2.heads, ⟨r.log, r.state, r.shared.1, { r.shared.2 with heads := [] }⟩) := by
  rw [Model.answer, if_pos nofun]; rfl
theorem serve_here (y : Move (many G Q)) : (here y u).serve (model Q).answer r = (·, r) <$> (capped _ Q).answer y u := serve_oracles ..
theorem serve_pass (y : Move (scheme Q)) : (pass y).serve (model Q).answer r = (model Q).answer y r := serve_call ..
theorem Tidy.choose (T : Tidy bad w) (h : x.isLeft → ∀ c, ¬ w.log.Started i n c) (l : ¬ Astray x) :
    ∃ s, Runs w.log i n x s ∧ ∀ sid, s = some sid → ∃ c, (x = .inl c ∨ w.log.Started i n c) ∧ session c = some sid := by
  have fits (sid old) (e : x = .inl (.other (.coin sid old))) : home sid = old := by_contra fun a => l ⟨_, _, e, a⟩
  by_cases e : ∃ c, x = .inl c ∨ w.log.Started i n c
  · obtain ⟨c, e⟩ := e
    refine ⟨session c, ⟨h, fun c' e' => congrArg _ ?_, fits⟩, fun _ a => ⟨c, e, a⟩⟩
    rcases e with e | e <;> rcases e' with e' | e'
    exacts [Sum.inl.inj (e'.symm.trans e), (h (e ▸ rfl) _ e').elim, (h (e' ▸ rfl) _ e).elim, T.once _ _ _ _ e' e]
  · exact ⟨none, ⟨h, fun c a => (e ⟨c, a⟩).elim, fits⟩, nofun⟩
abbrev Follows (bad : ℕ → Prop) (g : ℕ) {ι : Type} (a : ι × Cfg G Q) (b : (ι × Cfg G Q) × Config (scheme Q)) : Prop :=
  a.1 = b.1.1 ∧ Tied bad g a.2 b.1.2 b.2
variable (H : Tied bad g w u r)
include H
theorem Tied.guard (h : Guard w i n x) : ¬ r.log.Corrupt i ∧ (model Q).allows r.log i n x ∧ (x.isLeft → ∀ c, ¬ r.log.Started i n c) :=
  ⟨H.rcorrupt ▸ H.tidy.corrupt ▸ h.1, le_trans (Set.encard_le_encard (by
    rintro _ ⟨a, b, c, e⟩; exact ⟨a, b, c, e.imp_right fun ⟨j, k, e⟩ => ⟨j, k, H.rstarted _ _ _ e⟩⟩)) h.2.1, fun e c a => h.2.2 e c (H.rstarted _ _ _ a)⟩
theorem move_step : Sim (Follows bad g) ((capped _ Q).answer (.step i n x) w) ((keyHost g (.step i n x) u).serve (model Q).answer r) := by
  have gu : Guard u i n x ↔ Guard w i n x := by simp only [Guard, H.ulog]
  have cu : u.log.Corrupt = bad := H.ulog ▸ H.tidy.corrupt
  by_cases h : Guard w i n x
  swap
  · have a : (capped _ Q).answer (.step i n x) w = pure (none, w) := if_neg h
    have b : (capped _ Q).answer (.step i n x) u = pure (none, u) := if_neg (gu.not.2 h)
    rw [a, keyHost]
    split_ifs with c c'
    · rw [serve_seq, serve_here, b]; exact .ret ⟨rfl, H⟩
    · exact (h (gu.1 c'.1)).elim
    · rw [serve_here, b]; exact .ret ⟨rfl, H⟩
  by_cases l : Astray x
  · rw [many_refuses h l, keyHost, if_neg, if_neg fun c => c.2.1 l, serve_here, many_refuses (gu.2 h) l]
    · obtain ⟨_, _, rfl, -⟩ := l
      exact .draw _ fun _ => .ret ⟨rfl, H.refused (h.2.2 rfl)⟩
    · obtain ⟨_, _, rfl, -⟩ := l
      rintro ⟨_, _, _, _, _, ⟨⟩⟩
  obtain ⟨s, R, hs⟩ := H.tidy.choose h.2.2 l
  rw [many_step H.tidy.corrupt h l, keyHost]
  split_ifs with c c'
  · obtain ⟨hd, c, sid, old, S, rfl⟩ := c
    cases R.within _ (.inl rfl)
    rw [serve_seq, serve_here, many_step cu (gu.2 h) l]
    refine .draw _ fun _ => ?_
    show Sim _ (.ret _) (Prog.serve _ (pass _ >>= _) r)
    rw [serve_seq, serve_pass, one_step H.rcorrupt (H.guard h)]
    exact .sure () (.ret ⟨rfl, H.joins R⟩)
  · obtain ⟨-, -, c, a, sid, sc, o⟩ := c'
    rw [H.ulog] at a
    cases (R.within c a).symm.trans sc
    rw [serve_seq, serve_pass, one_step H.rcorrupt (H.guard h)]
    refine .draw _ fun _ => ?_
    show Sim _ _ ((_ <$> _) >>= _)
    rw [bind_map_left]
    refine (step_sim H.tidy R (H.meets_real R (H.ours.1 o))).bind fun ρ ρ' ⟨d, E, I⟩ => ?_
    rw [serve_seq, serve_pass, one_heads]
    exact .ret ⟨congrArg some E.1, H.real R d rfl (H.ours.1 o) ⟨c, a⟩ E I⟩
  · have no (sid) (e : s = some sid) : ¬ Ours g w.shared.1 sid := fun o =>
      let ⟨c, a, sc⟩ := hs sid e; c' ⟨gu.2 h, l, c, H.ulog ▸ a, sid, sc, H.ours.2 o⟩
    rw [serve_here, many_step cu (gu.2 h) l]
    refine .draw _ fun _ => ?_
    show Sim _ _ (_ <$> _ <$> _)
    rw [Functor.map_map]
    exact (step_sim H.tidy R (H.meets_copy R no)).map fun ρ ρ' ⟨d, E, I⟩ => ⟨congrArg some E.1, H.copy R d no c E I⟩
end Block.Many
