import MoulinMajority.Proof.RealYKept
import MoulinMajority.WithoutKeyFile.Model.Bytes.Names
import MoulinMajority.WithoutKeyFile.Proof.RealNSame
import MoulinMajority.WithoutKeyFile.Proof.RealNWalk
open Common.Hop MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.WithoutKeyFile.ByteMove MoulinMajority.WithoutKeyFile.ByteMove.Tie
noncomputable section
namespace MoulinMajority.ByteMove.Tie
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile MoulinMajority.WithoutKeyFile.Approvals.Core
open Common (Layer Game Nothing)
variable {G : Setup} {α β : Type} {k : Kit G} {g : Fix'} {s s' : Wires G} {σ σ' : Mach G}

structure _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Aligned (s : Wires G) (σ : Mach G) : Prop where
  (sane : Sane σ.1.1) (same : s.stored.map (fun x => (x.1, x.2.2.1)) = keys (lt σ)) (traced : ∀ x ∈ s.stored, Tie.Traced σ x)
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Aligned.step (h : Aligned s σ) (a : Tie.Adds s σ s' σ') (i : Keep.Inv k g s' σ') (ne : ¬ Excused σ') : Aligned s' σ' := by
  obtain ⟨u, v⟩ := a.2 i.1.calm.2.2 h.sane
  have old (x) (m : x ∈ s.stored) : Tie.Traced σ' x := (h.traced x m).mono a.1 u
  rcases v with ⟨e, e'⟩ | ⟨l, m, e, b, key, at', run, recs, ks, st⟩
  · exact ⟨u.sane, by rw [e, e', h.same], e ▸ old⟩
  have r := (i.2 l m).2
  rw [at'] at r
  obtain ⟨b', run', seat, -, dg, -, ⟨-, k0⟩, -⟩ := r
  cases run.symm.trans run'
  refine ⟨u.sane, by rw [recs, ks, List.map_cons, h.same, seat], fun x mx => ?_⟩
  rcases List.mem_cons.1 (recs ▸ mx) with rfl | mx'
  swap; · exact old x mx'
  obtain ⟨l', d', -, dg', -, -, name, -, num⟩ := (i.1.recs _ mx).1
  obtain ⟨rfl, -⟩ := Pure.digests_inj i.1 ne (absurd (dg'.1 ▸ Pure.numbers_plain num)) (absurd k0) dg' dg name
  obtain ⟨et, -, nb, c⟩ := dg
  refine ⟨b.transcript, l.sid, et ▸ (chain_trail i.1 c st.plain fun _ _ _ u => ?_).1, seat ▸ st, num⟩
  obtain ⟨-, -, -, -, v⟩ := num
  rw [et, u] at v; exact v
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Aligned.matches (ok : k.Ok) (h : Aligned s σ) (F : Firm k g s σ) : Matches s (keys (lt σ)) := ⟨h.same, fun x m y m' =>
  have a (e : x.2.1 = y.2.1) := ((F.recs x m).2 y m' e).1
  have b := of_number ok.1 F h.sane (h.traced x m) (h.traced y m')
  ⟨⟨fun e => (b (a e)).2, fun e => (b (congrArg (·.runNo) e)).1⟩, a, fun e => (b e).1⟩⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.runs_clear {P : β → Mach G → Prop} {p : Prog (Vault G) Vault.Reply β} (h : Runs k g P p σ) (ne : ¬ Excused σ) :
    Runs k g (fun b σ => P b σ ∧ ¬ Excused σ) p σ := by
  induction p generalizing σ with
  | ret b => exact ⟨h, ne⟩
  | draw q f ih => exact fun b => ih b (h b) ne
  | ask x f ih => exact ⟨h.1, fun y σ' d e => ih y (h.2 y σ' d e) e⟩

variable (k g) in
def _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Fine (s : Wires G) (σ : Mach G) : Prop :=
  Mch.Out (Mch.view σ) ∨ (Keep.Inv k g s (Mch.view σ) ∧ Aligned s (Mch.view σ)) ∧ ¬ Excused (Mch.view σ)
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.walk_fine (ok : k.Ok) (p : Prog (ByteMove G) Reply α) : ∀ s σ, Fine k g s σ →
    At g (fun r => Fine k g r.1.2 r.2) ((p.serve (Wires.answer k) s).serve (hostM k) σ) := by
  induction p with
  | ret a => exact fun s σ h => at_pure h
  | draw p f ih => exact fun s σ h => at_draw fun b => ih b s σ h
  | ask x f ih =>
    intro s σ h
    refine (serve_bind' ..) ▸ at_bind (P := fun r => Fine k g r.1.2 r.2) ?_ fun r h => ih r.1.1 r.1.2 r.2 h
    rcases h with h | ⟨⟨i, b⟩, ne⟩
    · exact (at_out k g ok _ _ h).mono fun _ => .inl
    exact at_runs k g ok (P := fun y σ => Keep.Inv k g y.2 σ ∧ Aligned y.2 σ) _ _ ne ((runs_and (runs_clear ((YKept.inv_steps k g ok).2.2 x s _ i ne) ne) (answer_paths ok x)).mono
      fun _ _ u => ⟨u.1.1, b.step u.2 u.1.1 u.1.2⟩)
def _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.testV (w : Wires G) : Prog (Vault G) Vault.Reply Bool := .ask .look fun y => .ret (decide (¬ Matches w y.2))
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.tied_run (k : Kit G) (A : ByteAdversary G α) (pk) :
    (wireTied k α).run A pk = (A pk).serve (Wires.answer k) { pk := pk } >>= fun r => testV r.2 := by
  refine Eq.trans (congrArg (aside _) ?_) (aside_via _ _)
  rw [Hop.via_bind, Hop.via_serve]
  rfl
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.test_end (ok : k.Ok) (h : Fine k g s σ) :
    At g (fun r : Bool × Mach G => ¬ (Log.verdict r.1 r.2.1.2 ∧ ¬ r.2.1.2.2.Clash ∧ ¬ r.2.2.hit)) ((testV s).serve (hostM k) σ) := by
  rcases h with h | ⟨⟨i, b⟩, ne⟩
  · refine (at_out k g ok _ _ h).mono fun r u v => ?_
    rcases u with u | u | u
    · exact v.2.1 u
    · exact v.2.2 u
    · have b : r.2.1.2.2.bad = false := u.2
      simp [Log.verdict, b] at v
      exact u.1 v.1.2
  refine at_bind (does k g ok .look σ) fun r d => at_pure fun v => ?_
  obtain ⟨e, e'⟩ := look_eq d
  have bad : r.2.1.2.2.bad = false := (congrArg (·.1.2.2.bad) e).trans i.1.calm.1
  have m : Matches s r.1.2 := by rw [e']; exact b.matches ok i.1
  simp [Log.verdict, bad, m] at v
end MoulinMajority.ByteMove.Tie
namespace MoulinMajority.ByteMove
open Classical Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile MoulinMajority.ByteMove.Tie
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.keptTied {G : Setup} {k : Kit G} {α : Type} (ok : k.Ok) (A : ByteAdversary G α) :
    (mach k lastB fun b σ => Log.verdict b σ.1.2 ∧ ¬ σ.1.2.2.Clash ∧ ¬ σ.2.hit).chance ((wireTied k α).run A) = 0 := by
  rw [mach_eq, chance_on, chance_zero _ _ fun g => ?_]; · rfl
  refine at_bind (P := fun y => Fine k g { pk := y.1 } y.2) (at_map (at_map (at_map (at_any fun x =>
    .inr ⟨⟨(YKept.inv_steps k g ok).1 _ x, by exact ⟨sane_init, rfl, nofun⟩⟩, ?_⟩)))) fun y h => ?_
  · simp [Excused, view, cl, clean, Log.Clash]
  rw [tied_run, serve_bind']
  refine at_bind (at_bind (walk_fine ok _ _ _ h) fun r hr => test_end ok hr) fun r u => ?_
  exact at_map (at_pure (Bool.eq_false_iff.2 fun hd => u (by simpa using hd)))
end MoulinMajority.ByteMove
