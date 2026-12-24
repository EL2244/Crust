import MoulinMajority.Proof.CallSteps
import MoulinMajority.Proof.EndAll
import MoulinMajority.Proof.KeyConsistency.Join
import MoulinMajority.Proof.KeyConsistency.Split
import MoulinMajority.Proof.KeyConsistency.StepWorldFlow
import MoulinMajority.Proof.Packed.UpAfter
open Common.Hop MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteBlame.Road
set_option exponentiation.threshold 400
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
open scoped ENNReal
variable {G : Setup} {g : Oracles} {s s' : State G} {z : MoulinMajority.St (later G g)}

def Back (s s' : State G) : Prop :=
  ∀ a' ∈ s'.runs, ∃ a ∈ s.runs, a'.party = a.party ∧ a'.transcript.task = a.transcript.task ∧ a.transcript.past <:+ a'.transcript.past ∧ a'.own = a.own
theorem Back.refl (s : State G) : Back s s := fun a m => ⟨a, m, rfl, rfl, List.suffix_refl _, rfl⟩
theorem Back.trans {s'' : State G} (h : Back s s') (h' : Back s' s'') : Back s s'' := fun c m => by
  obtain ⟨b, mb, b1, b2, b3, b4⟩ := h' c m; obtain ⟨a, ma, a1, a2, a3, a4⟩ := h b mb
  exact ⟨a, ma, b1.trans a1, b2.trans a2, a3.trans b3, b4.trans a4⟩
theorem back_set {c : ℕ} {a b : OnlineRun G} (ha : s.runs[c]? = some a) (e : s'.runs = s.runs.set c b) (h1 : b.party = a.party)
    (h2 : b.transcript.task = a.transcript.task) (h3 : a.transcript.past <:+ b.transcript.past) (h4 : b.own = a.own) : Back s s' := fun x m => by
  rcases List.mem_or_eq_of_mem_set (e ▸ m) with m | rfl
  exacts [Back.refl s x m, ⟨a, List.mem_of_getElem? ha, h1, h2, h3, h4⟩]
theorem back_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : Back s (Hop.eval g (State.settle realHooks c p s)).2 := by
  induction p generalizing s with
  | done b =>
    rcases e : s.runs[c]? with _ | a
    · intro x m
      have : x ∈ s.runs.modify c ({ · with result := b }) := m
      rw [List.modify_eq_self (List.getElem?_eq_none_iff.1 e)] at this
      exact Back.refl s x this
    · exact back_set (b := { a with result := b }) e (by
        show s.runs.modify c _ = _
        rw [List.modify_eq_set_getElem?, e]; rfl) rfl rfl (List.suffix_refl _) rfl
  | fail => exact .refl _
  | send f k =>
    rw [State.settle]
    rcases e : s.runs[c]? with _ | a
    · exact .refl _
    · simp only [Option.elim, realHooks, pure_bind, e, Option.getD_some]
      exact back_set e rfl rfl rfl (List.suffix_refl _) rfl
  | ask x k ih =>
    rw [State.settle]
    cases s.runs[c]? with
    | none => exact .refl _
    | some a =>
      simp only [Option.elim, realHooks, id, eval_bind, eval_serve]
      exact fun b m => (served_spec (s := s) a x (x.at g)).1 ▸ ih (x.at g) (s.served a x (x.at g)) b m
theorem back_answer (x : OnlineMove G) (s : State G) : Back s (Hop.eval g (State.answer realHooks x s)).2 := by
  cases x with
  | ora z => exact .refl _
  | look => exact .refl _
  | next c r p =>
    rw [answer_next]
    split
    · exact .refl _
    · rename_i a ha
      have put : Back s (s.put c (a.took r)) := back_set ha rfl rfl rfl (List.suffix_cons _ _) rfl
      split
      exacts [.refl _, put, put.trans (back_settle _ _ _)]
  | sign c ts msg =>
    rw [answer_wave]
    split
    · exact .refl _
    · rename_i a ha
      split
      · split_ifs
        · refine Back.trans (fun b m => ?_) (back_settle _ _ _)
          rcases List.mem_append.1 m with m | m
          · exact back_set (s' := s.put c (a.left _ ts)) ha rfl rfl rfl (List.suffix_refl _) rfl b m
          · exact ⟨a, List.mem_of_getElem? ha, by rw [List.mem_singleton.1 m]; exact ⟨rfl, rfl, List.suffix_cons _ _, rfl⟩⟩
        · exact .refl _
      · exact .refl _
def Came (w : World G) (s : State G) (a : OnlineRun G) : Prop := ∀ S key K, a.transcript.task = .batch S key K → ∃ b ∈ w.runs, ∃ κ v P,
  b.result = some κ ∧ b.party = a.party ∧ b.transcript.afterCommit.task = a.transcript.task ∧ b.transcript.afterCommit.past <:+ a.transcript.past ∧ (a.party, key, v) ∈ s.stored ∧
    a.own.2 = Function.update (κ.out a.party (w.own b) + Pi.single .pad P) .key v
theorem done_packed {t : Task G} (ok : Ok t) {i past κ} (e : (t.plan.party t i).after (Transcript.gots ⟨t, past⟩) = .done κ) :
    i ∈ t.signers ∧ ∃ γ, Test t γ 3 ∧ κ = ended t γ := by
  rw [show Transcript.gots ⟨t, past⟩ = heardOf past.reverse from rfl] at e
  rcases Call.stage_cases stages ok t.plan i past.reverse with ⟨-, -, k, c⟩ | ⟨-, go, c⟩ | ⟨-, c⟩ <;> rw [e] at c
  · cases c
  · split_ifs at c with hi
    exact ⟨hi, _, go 3 (by omega), PartySteps.done.inj c⟩
  · cases c
theorem kept_keeper {w : World G} (hG : G.Ok) (hw : w.Sane Task.plan) {b κ} (m : b ∈ w.runs) (e : b.result = some κ) :
    b.party ∈ b.transcript.task.signers ∪ b.transcript.task.receivers := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 m
  have f := hw.runs c b hc
  by_cases k0 : b.transcript.task.slots = 0
  · rw [Task.keepers_plain k0]; exact (mem_sdiff.1 f.task.2).1
  · exact mem_union_left _ (done_packed ⟨hG, f.task.1, k0⟩ ((f.kept κ).1 e)).1
theorem rid_back {w : World G} (planned : Planned) (hG : G.Ok) (hw : w.Sane Task.plan) {a b κ κ'} (ma : a ∈ w.runs) (mb : b ∈ w.runs)
    (ka : a.result = some κ) (kb : b.result = some κ') (some' : a.transcript.sid.isSome) (some'' : b.transcript.sid.isSome)
    (e : a.transcript.afterCommit.sid = b.transcript.afterCommit.sid) : a.transcript.sid = b.transcript.sid := by
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 some'; obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 some''
  rw [Transcript.after_rid hI, Transcript.after_rid hJ, Option.some.injEq] at e
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hI; obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hJ
  have kp := kept_keeper hG hw mb kb
  have same : a.transcript.task.signers ∪ a.transcript.task.receivers = b.transcript.task.signers ∪ b.transcript.task.receivers := by
    have := congrArg (fun I : SessionId G => I.1.parties ∪ I.1.receivers) e
    simpa only [SessionId.after, Task.after_old, Task.after_new] using this
  have up {t : Task G} {j} (h : j ∈ t.signers ∪ t.receivers) : j ∈ t.parties ∪ t.receivers := union_subset_union t.keepers_subset subset_rfl h
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 mb
  obtain ⟨x, hx, -⟩ := passed G Task.plan w hG (planned G hG) hw a ma κ ka b.party
    (mem_sdiff.2 ⟨up (same ▸ kp), (mem_sdiff.1 (hw.runs c b hc).task.2).2⟩)
  obtain ⟨mx, sx, ix, rx⟩ := mate_spec hx
  obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 mx
  obtain ⟨r₁, hr₁⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 (Transcript.rid_isSome.1 ix))
  have n₁ := (hw.toTidy.named c' x hc').2 r₁ hr₁
  have n₂ := (hw.toTidy.named c b hc).2 r' hr'
  have n₃ := Transcript.nonce_of_rid hr hr₁ rx.symm (up (same ▸ kp))
  have n₄ := congrArg (fun I : SessionId G => I.2.1 b.party) e
  simp only [SessionId.after, if_pos kp, if_pos (same ▸ kp), if_pos (up kp), if_pos (up (same ▸ kp)), Option.some.injEq] at n₄
  rw [sx, ← n₃, n₄, n₂] at n₁
  cases n₁
  cases hc.symm.trans hc'
  exact rx.symm
def Traced (z : MoulinMajority.St (later G g)) : Prop := Reached g z ∧ ∀ a ∈ z.2.1.runs, Came z.1 z.2.1 a
theorem traced_steady (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) : MoulinMajority.Steady (strict G g) Traced := fun x z ⟨hz, h⟩ r hr => by
  have hz' := reached_steady x z hz r hr
  have g₁ := glob hG hρ hz; have g₂ := glob hG hρ hz'
  have gr := grows_step hG hρ g₁.sane hr
  have recs := (Glob.step_above hr).1
  have old (a) (m : a ∈ z.2.1.runs) (a' : OnlineRun G) (e : a'.party = a.party ∧ a'.transcript.task = a.transcript.task ∧ a.transcript.past <:+ a'.transcript.past ∧ a'.own = a.own) :
      Came r.2.1 r.2.2.1 a' := fun S key K ht => by
    obtain ⟨b, mb, κ, v, P, b1, b2, b3, b4, b5, b6⟩ := h a m S key K (e.2.1 ▸ ht)
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 mb
    refine ⟨b, List.mem_of_getElem? (Glob.kept_stays g₁.sane.toTidy gr hc (by rw [b1]; rfl)), κ, v, P, b1, b2.trans e.1.symm,
      b3.trans e.2.1.symm, b4.trans e.2.2.1, e.1 ▸ recs b5, ?_⟩
    rw [e.2.2.2, e.1, own_of_grows g₁.sane.toTidy g₂.sane.toTidy gr hc, b6]
  refine ⟨hz', fun a' m => ?_⟩
  rcases strict_step hr with u | ⟨-, -, x', v, u⟩ | ⟨c, r', p, a, b, κ, I, x', u⟩
  · exact old a' (by rw [← u.above]; exact m) a' ⟨rfl, rfl, List.suffix_refl _, rfl⟩
  · rw [fixed_eval g (noDraw_answer ..), PMF.mem_support_pure_iff] at u
    obtain ⟨a, ma, e⟩ := back_answer (g := g) x' z.2.1 a' (by rw [← u]; exact m)
    exact old a ma a' e
  obtain ⟨w, hw, er⟩ := enter_eval u.enter
  obtain ⟨a₀, m₀, e⟩ := back_settle (g := g) _ _ _ a' (by rw [← er]; exact m)
  rcases List.mem_append.1 m₀ with m₀ | m₀
  · exact old a₀ m₀ a' e
  obtain rfl := List.mem_singleton.1 m₀
  intro S key K ht
  obtain ⟨v, -, hb⟩ := u.form
  have mem : b ∈ r.2.1.runs := by rw [u.runs]; exact List.mem_set (List.getElem?_eq_some_iff.1 u.get).1 _
  have tb : b.transcript.afterCommit.task = .batch S key K := e.2.1.symm.trans ht
  have zero : (r.2.1.committed.lookup I).getD 0 = 0 := by
    rcases hl : r.2.1.committed.lookup I with _ | v
    · rfl
    · obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 hl
      exact g₂.zero (I, v) (by simp [e'])
  have sb : b.party = a.party := by rw [hb]; rfl
  have ta : a.transcript.task = b.transcript.task := by rw [hb]; rfl
  have kp := kept_keeper hG g₂.sane mem (show b.result = some κ by rw [hb])
  have hj : b.party ∈ S := by
    rw [← Task.after_old, ← Task.after_new, ← Transcript.after_t, tb] at kp; simpa [Task.parties, Task.receivers] using kp
  have sh := share_mem hj (by
    have := g₁.shares a (List.mem_of_getElem? u.get); rwa [ta, ← sb, ← State.share_after _ kp, ← Transcript.after_t, tb] at this)
  refine ⟨b, mem, κ, _, padOver b.party b.transcript.task.parties (r.2.1.own b).streams .online, by rw [hb], e.1.symm, e.2.1.symm, e.2.2.1, e.1 ▸ recs sh, ?_⟩
  simp only [Entry.draw, World.entryAt, tb] at hw
  cases (PMF.mem_support_pure_iff ..).1 hw
  rw [e.2.2.2, e.1]
  simp only [Entry.run, World.entryAt, zero, tb, fill, Pi.single_zero, add_zero, Pi.zero_apply]
theorem not_off (planned : Planned) (hG : G.Ok) (h : Traced z) (kept : z.2.2 = false) (whole : ¬ z.2.1.BrokenAt g) :
    ¬ ∃ x ∈ z.2.1.reports, Off x.2 z.2.1 := by
  rintro ⟨⟨j', key⟩, hj', S, K, past, o, len, runs, off⟩
  have hρ := planned G hG
  have gl := glob hG hρ h.1
  obtain ⟨k, hk⟩ : ∃ k, ∀ x ∈ z.2.1.reports, x.2.keyNo = key.keyNo → z.2.1.Consistent (g (.a x.2.rho)) x.2 k := by_contra fun e => whole ⟨_, e⟩
  obtain ⟨-, -, -, u, -, hu⟩ := hk _ hj' rfl
  let t : Task G := .batch S key K
  have came (j) (hj : j ∈ S \ G.corrupt) : ∃ b ∈ z.1.runs, ∃ κ P, b.result = some κ ∧ b.party = j ∧ b.transcript.task.afterCommit = t ∧ b.transcript.sid.isSome ∧
      b.transcript.afterCommit.sid = (⟨t, past⟩ : Transcript G).sid ∧
      o j = Function.update (κ.out j (z.1.own b) + Pi.single .pad P) .key (curve t.f u (G.point j)) := by
    obtain ⟨a, ma, rfl, a2, a3, a4⟩ := runs j hj
    obtain ⟨b, mb, κ, v, P, b1, b2, b3, b4, b5, b6⟩ := h.2 a ma S key K a2
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 mb
    have ok := (gl.sane.runs c b hc).task.1.after hG; rw [← Transcript.after_t, b3, a2] at ok
    have ne : b.transcript.past ≠ [] := fun e => by have := (Glob.kept_spec gl.sane.toTidy mb (by rw [b1]; rfl)).2; simp [e] at this
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 ne)
    refine ⟨b, mb, κ, P, b1, b2, b.transcript.after_t.symm.trans (b3.trans a2), Transcript.rid_isSome.2 ne,
      (Glob.rid_suffix b3.symm b4 (Transcript.rid_isSome.1 (by rw [Transcript.after_rid hI]; rfl))).symm.trans
      (Glob.rid_suffix (d := ⟨t, past⟩) a2 a3 fun e => by simp [show past = [] from e] at len), ?_⟩
    rw [← a4, b6, gl.single _ _ _ _ b5 (hu _ (sdiff_subset_sdiff ok.1 (Subset.refl _) hj))]; rfl
  rcases (S \ G.corrupt).eq_empty_or_nonempty with e | ⟨j₀, hj₀⟩
  · exact off ⟨0, fun j hj => by rw [show (Task.batch S key K).parties \ G.corrupt = ∅ from e] at hj; cases hj⟩
  obtain ⟨b₀, m₀, κ, -, k₀, -, t₀, some₀, r₀, -⟩ := came j₀ hj₀
  obtain ⟨c₀, hc₀⟩ := List.mem_iff_getElem?.1 m₀
  have f₀ := gl.sane.runs c₀ b₀ hc₀
  have : Nonempty (PrepResult G) := ⟨κ⟩
  have : Nonempty (PrepRun G) := ⟨b₀⟩
  choose! b mb κ' P kb sb tb ib rb ob using came
  have lined : Lined t fun j => Function.update (κ.out j (z.1.holds b₀.transcript j) + Pi.single .pad (P j)) .key (curve t.f u (G.point j)) := by
    have st := (f₀.kept κ).1 k₀
    have ok := f₀.task.1
    by_cases k0 : b₀.transcript.task.slots = 0
    · rw [Task.after_plain k0] at t₀
      replace st := (member_done k0).1 st
      obtain ⟨c, hc⟩ := gl.firm kept b₀ m₀ (by rw [k₀]; rfl) (by rw [t₀]; rfl) k0
      simp only [World.points, t₀] at hc st ok
      obtain ⟨out, r, rfl, hout⟩ := done_ended (hρ t ok rfl) rfl st
      exact lined_entry hout r (o := z.1.holds b₀.transcript) ⟨c, hc⟩ P u
    · obtain ⟨-, γ, h3, rfl⟩ := done_packed ⟨hG, ok, k0⟩ st
      have := Call.lined_ended ⟨hG, ok, k0⟩ h3 (gl.packed kept b₀ m₀ (by rw [k₀]; rfl) k0) P u
      rwa [← Task.after_f, t₀] at this
  obtain ⟨c', hc'⟩ := lined
  refine off ⟨c', fun j hj => ?_⟩
  have rid := rid_back planned hG gl.sane (mb j hj) m₀ (kb j hj) k₀ (ib j hj) some₀ ((rb j hj).trans r₀.symm)
  have e : κ' j = κ := Key.SW.kept_same passed planned hG gl.sane (mb j hj) m₀ rid (ib j hj) (kb j hj) k₀
  have own : z.1.holds b₀.transcript j = z.1.own (b j) := by
    rw [World.holds, mate_eq gl.sane.toTidy (mb j hj) (sb j hj) (ib j hj) rid]; rfl
  rw [← hc' j hj, ob j hj, e]
  simp only [own]
theorem ends_any {α : Type} (g : Oracles) (last : α → State G → X Bool) (A : Adversary G α) : fixed g ((game last).play A) true =
    worth Task.plan (mode' Task.plan (later G g) false World.ideal 0) (paid g last) (A ()) (GameState.init.2, false) := by
  rw [show (game last).play A = _ from play_on Ora.law _ _ _ A]
  rw [show ∀ (H : (x : Move G) → GameState G → X (x.Reply × GameState G)) (L : α → GameState G → X Bool),
    play (pure ((), (GameState.init : GameState G))) H L A = (A ()).serve H GameState.init >>= fun r => L r.1 r.2 from
      fun _ _ => rfl]
  refine (fixed_run g _ (fun a (z : GameState G) => last a z.2) (A ()) GameState.init).trans ?_
  refine (val_embed _ _ _ _ (fun z => (z.1, z.2, false)) (fun x z => ?_) (fun a z => ?_) (A ()) GameState.init).symm
  · simp only [step, host, fixed_map, StateT.run]
    rw [(fixHom_carries g).answer Task.plan x z.1]
    simp only [fixHom, PMF.map_comp]
    rfl
  · simp only [paid, Bool.false_eq_true, if_false]
theorem lines_of (stops : CheckSound) (whole : KeyConsistent) (planned : Planned) : Lines := fun G α A ok => by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set last : α → State G → X Bool := fun _ s => pure (decide (∃ x ∈ s.reports, Off x.2 s)) with hlast
  set A' : Adversary G Unit := fun _ => (fun _ => ()) <$> A () with hA'
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game last).play A) true ≤
      0 * fixed g (pure false : X Bool) true + fixed g ((game inconsistent).play A') true + d := by
    have hU := later_ok g last; have he := ends_any g last A
    let pay : Pay (later G g) α := fun _ s =>
      if s.2 then 0 else if (∃ x ∈ s.1.reports, Off x.2 s.1) ∧ ¬ s.1.BrokenAt g then 1 else 0
    have hp : (later G g).Ok pay := ⟨fun y s => by dsimp only [pay]; split_ifs <;> simp,
      ⟨hU.lost.1, fun y s e => if_pos e, hU.lost.2.2⟩, hU.kin⟩
    have zero : worth Task.plan (strict G g) pay (A ()) (GameState.init.2, false) = 0 := by
      refine le_antisymm ((avg_le_avg (F' := fun _ => 0) fun r hr => le_of_eq ?_).trans (by simp [avg])) zero_le
      dsimp only [pay]
      split_ifs with h1 h2
      · rfl
      · have none (p : Prog (Move G) Move.Reply α) : Law.Calls (fun x => decide (({} : MoulinMajority.CoordRuns G).Holds x)) p 0 := by
          induction p with
          | ret a => trivial
          | draw p f ih => exact fun b _ => ih b
          | ask x f ih =>
            have e : ¬ ({} : MoulinMajority.CoordRuns G).Holds x := by rcases x with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds]
            exact ⟨by simp [e], fun y => by simpa using ih y⟩
        exact absurd h2.1 (not_off planned ok ((traced_steady ok (planned G ok)).free (free_of_calls (none _) r hr) ⟨.refl, nofun⟩)
          (by simpa using h1) h2.2)
      · rfl
    have stop := stops G _ Task.plan (later G g) pay (A ()) (GameState.init.2, false) ok (planned G ok) hp World.ideal
    rw [he, ends_any g inconsistent A', zero_mul, zero_add]
    refine le_trans ?_ (add_le_add le_rfl (stop.trans (le_of_eq ((congrArg (· + d) zero).trans (zero_add d)))))
    simp only [worth, Hop.val, hA', lawWith_map, avg_map]
    rw [← avg_add']
    refine avg_le_avg fun r _ => ?_
    simp only [paid, pay, fixed_broken, hlast, fixed_pure, PMF.pure_apply]
    by_cases l : r.2.2.2 <;> by_cases a : r.2.2.1.BrokenAt g <;> by_cases b : ∃ x ∈ r.2.2.1.reports, Off x.2 r.2.2.1 <;>
      simp only [l, a, b] <;> simp [l, a]
  have l := lazy_le Ora.law _ _ _ _ d fix
  have w := whole G A' ok
  rw [chance_eq] at w
  rw [zero_mul, zero_add] at l
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, dt⟩) l
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) dt, hd, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at this
  rw [chance_eq]
  refine this.trans ((add_le_add w le_rfl).trans ?_)
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left half_le nb0
  simp only [blameError, checkError]
  have e : (G.maxRuns : ℝ) / 2 ^ 329 = G.maxRuns * (1 / 2 ^ 329) := by ring
  have p : (0 : ℝ) ≤ G.maxRuns * (1 / 2 ^ 329) := by positivity
  rw [e]; linarith
end MoulinMajority.ByteBlame.Road
