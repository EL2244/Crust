import MoulinUnaided.Proof.Many.Names
import Common.Threshold.Proof.Copies
/-! # The reduction answers each move as the game with many keys does -/
noncomputable section
namespace MoulinUnaided.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
variable {G g : ℕ} {Q : Caps} {bad : ℕ → Prop} {i n : ℕ} {w u : Cfg G Q} {r : Config (scheme Q)} {x : Command τ ⊕ In}

theorem many_link (hon : ¬ bad i) (m z) :
    ((many G Q).step i n x () m).serve ((many G Q).link bad i) z = (m.step i n x).serve (host (all G Q bad) Q bad i) z := by
  refine (serve_via ..).trans (congrArg (fun h => Prog.serve h _ _) (funext₂ fun c s => ?_))
  rcases c with (y | y) | y
  · exact (serve_call ..).trans rfl
  · cases y; exacts [rfl, (serve_call ..).trans rfl]
  · show Prog.ret (if bad i then _ else _) = _
    rw [if_neg hon]; rfl
theorem one_link (hon : ¬ bad i) (m z) :
    ((scheme Q).step i n x () m).serve ((scheme Q).link bad i) z = (m.step i n x).serve (host (one Q bad) Q bad i) z := by
  refine (serve_via ..).trans (congrArg (fun h => Prog.serve h _ _) (funext₂ fun c s => ?_))
  rcases c with (y | y) | y
  · exact (serve_call ..).trans rfl
  · cases y; exacts [rfl, (serve_call ..).trans rfl]
  · show Prog.ret (if bad i then _ else _) = _
    rw [if_neg hon]; rfl
abbrev Guard (w : Cfg G Q) (i n : ℕ) (x : Command τ ⊕ In) : Prop :=
  ¬ w.log.Corrupt i ∧ (capped _ Q).allows w.log i n x ∧ (x.isLeft → ∀ c, ¬ w.log.Started i n c)
theorem many_step (c : w.log.Corrupt = bad) (h : Guard w i n x) : (capped _ Q).answer (.step i n x) w = .draw (.pure ()) fun _ =>
    (fun ρ => (some ρ.1.1, next w i n x ρ)) <$> ((w.state i).step i n x).serve (host (all G Q bad) Q bad i) w.shared := by
  rw [Model.answer, if_pos h, ← many_link (c ▸ h.1), c]
  refine congrArg (Prog.draw _) (funext fun _ => (Prog.bind_ret_left ..).trans (congrArg (Prog.bind _) (funext fun ρ => congrArg Prog.ret ?_)))
  unfold next; congr!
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
theorem Tidy.choose (T : Tidy bad w) (h : x.isLeft → ∀ c, ¬ w.log.Started i n c) :
    ∃ s, Runs w.log i n x s ∧ ∀ sid, s = some sid → ∃ c, (x = .inl c ∨ w.log.Started i n c) ∧ session c = some sid := by
  by_cases e : ∃ c, x = .inl c ∨ w.log.Started i n c
  · obtain ⟨c, e⟩ := e
    refine ⟨session c, ⟨h, fun c' e' => congrArg _ ?_⟩, fun _ a => ⟨c, e, a⟩⟩
    rcases e with e | e <;> rcases e' with e' | e'
    exacts [Sum.inl.inj (e'.symm.trans e), (h (e ▸ rfl) _ e').elim, (h (e' ▸ rfl) _ e).elim, T.once _ _ _ _ e' e]
  · exact ⟨none, ⟨h, fun c a => (e ⟨c, a⟩).elim⟩, nofun⟩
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
  obtain ⟨s, R, hs⟩ := H.tidy.choose h.2.2
  rw [many_step H.tidy.corrupt h, keyHost]
  split_ifs with c c'
  · obtain ⟨hd, c, sid, old, S, rfl⟩ := c
    cases R.within _ (.inl rfl)
    rw [serve_seq, serve_here, many_step cu (gu.2 h)]
    refine .draw _ fun _ => ?_
    show Sim _ (.ret _) (Prog.serve _ (pass _ >>= _) r)
    rw [serve_seq, serve_pass, one_step H.rcorrupt (H.guard h)]
    exact .sure () (.ret ⟨rfl, H.joins R⟩)
  · obtain ⟨-, c, a, sid, sc, o⟩ := c'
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
      let ⟨c, a, sc⟩ := hs sid e; c' ⟨gu.2 h, c, H.ulog ▸ a, sid, sc, H.ours.2 o⟩
    rw [serve_here, many_step cu (gu.2 h)]
    refine .draw _ fun _ => ?_
    show Sim _ _ (_ <$> _ <$> _)
    rw [Functor.map_map]
    exact (step_sim H.tidy R (H.meets_copy R no)).map fun ρ ρ' ⟨d, E, I⟩ => ⟨congrArg some E.1, H.copy R d no c E I⟩
end MoulinUnaided.Many
