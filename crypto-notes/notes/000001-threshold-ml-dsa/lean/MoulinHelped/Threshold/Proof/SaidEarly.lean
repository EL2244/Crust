import Common.Threshold.Course
import MoulinHelped.Threshold.Proof.Back
/-! # Each message that the resource holds as sent before a commit point is an output in the log -/
open MoulinMajority MoulinHelped.ByteMove.Tie
noncomputable section
namespace MoulinHelped.Lineage
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals.Core MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Linking.Mch
open MoulinHelped.Approvals (Does Flew)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {o : Oracles} {z z' : GameState G} {w : World G} {K : Party G → Message G → Prop}

def KnownEarly (K : Party G → Message G → Prop) (w : World G) : Prop := ∀ a ∈ w.runs, ∀ y ∈ a.log, K a.party y.2
abbrev With (K : Party G → Message G → Prop) (j : Party G) (y : Response G) : Party G → Message G → Prop := fun i b => K i b ∨ i = j ∧ y = .sent b
theorem KnownEarly.more (h : KnownEarly K w) (j y) : KnownEarly (With K j y) w := fun a m y u => .inl (h a m y u)
theorem KnownEarly.set (h : KnownEarly K w) {w' : World G} {c a} (e : w'.runs = w.runs.set c a) (u : ∀ y ∈ a.log, K a.party y.2) : KnownEarly K w' :=
  fun b m => (List.mem_or_eq_of_mem_set (e ▸ m)).elim (h b) fun v => v ▸ u
theorem at_world {x : Move G} {y} {U : x.Reply × World G → Prop} (d : Does o x z y z') (h : At o (fun r => U r.1) (answer Task.plan μ₀ x z.1 z.2)) :
    U (y, z'.1) := at_map (U := fun r : x.Reply × GameState G => U (r.1, r.2.1)) h _ d
theorem early_online {x y} (d : Does o (.online x) z y z') : z'.1 = z.1 :=
  at_world (U := fun r => r.2 = z.1) d (at_map (at_any fun _ => rfl))
theorem early_start {j t y} (d : Does o (.start j t) z y z') (ok : KnownEarly K z.1) : KnownEarly (With K j y) z'.1 := by
  refine at_world (U := fun r => KnownEarly (With K j r.1) r.2) d ?_
  rw [answer_start]
  refine at_then o (at_any (P := fun _ => True) fun _ => trivial) fun b s _ => at_pure ?_
  dsimp only; split_ifs
  swap; · exact ok.more _ _
  intro a m
  rcases List.mem_append.1 m with m | m
  · exact ok.more _ _ a m
  · rw [List.mem_singleton.1 m]; exact fun y u => .inr ⟨rfl, by rw [List.mem_singleton.1 u]⟩
theorem early_stop {e y} (d : Does o (.abort e) z y z') (ok : KnownEarly K z.1) : KnownEarly K z'.1 := by
  refine at_world (U := fun r => KnownEarly K r.2) d ?_
  rw [answer_stop]
  rcases ha : z.1.runs[e]? with _ | a
  · exact at_pure ok
  · exact at_pure (ok.set rfl (ok a (List.mem_of_getElem? ha)))
theorem early_reply {e r p y j} (d : Does o (.reply e r p) z y z') (at' : ∀ a ∈ z.1.runs[e]?, a.party = j) (ok : KnownEarly K z.1) :
    KnownEarly (With K j y) z'.1 := by
  obtain ⟨w, s⟩ := z
  refine at_world (U := fun x => KnownEarly (With K j x.1) x.2) d ?_
  rcases ha : w.runs[e]? with _ | a
  · rw [answer_reply_none _ _ _ (by simp [World.hears, ha])]; exact at_pure (ok.more _ _)
  have A := ok a (List.mem_of_getElem? ha)
  cases at' a ha
  rcases hh : w.hears e r p with _ | x | q
  · rw [answer_reply_none _ _ _ hh]; exact at_pure (ok.more _ _)
  · rw [answer_reply_word _ _ _ ha hh]; exact at_pure ((ok.set (a := { a with wait := none }) rfl A).more _ _)
  rw [answer_reply _ _ _ ha hh]
  refine at_then o (P := fun y => y.1.runs = w.runs) ?_ fun w₁ s₁ u => ?_
  · unfold World.drawn
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact at_pure rfl
    · dsimp only; split_ifs
      exacts [at_pure rfl, at_map (at_any fun _ => rfl)]
  have ok₁ : KnownEarly K w₁ := fun b m => ok b (u ▸ m)
  refine at_then o (at_any (P := fun _ => True) fun _ => trivial) fun v s₂ _ => ?_
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure ((ok₁.set (a := heard a r p v) rfl A).more _ _)
  | send m k => exact at_pure ((ok₁.more _ _).set rfl fun y u => (List.mem_cons.1 u).elim (fun e => .inr ⟨rfl, by rw [e]⟩) fun u => .inl (A y u))
  | done κ =>
    have ok₂ : KnownEarly K { w₁ with runs := w₁.runs.set e { heard a r p v with result := some κ } } := ok₁.set rfl A
    rw [settle_done]
    rcases hI : ({ heard a r p v with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact at_pure (ok₂.more _ _)
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => KnownEarly K y.1) ?_ fun w' s' u => at_map (at_any fun _ => u.more _ _)
    unfold World.firstAt; split_ifs
    exacts [at_pure ok₂, at_map (at_any fun _ => ok₂)]
end MoulinHelped.Lineage

open Common.Threshold MoulinHelped.Approvals MoulinHelped.Lineage
namespace MoulinHelped.Threshold
open Classical Function Shared.Games Moulin.Proof Common MoulinHelped.Linking.Mch
variable {G : Setup} {o : Oracles} {z z' : GameState G} {w : Log (scheme G)} {st : Party G → Machine G}

abbrev Output (w : Log (scheme G)) (j : Party G) (b : Message G) : Prop := ∃ n x key l, .step j n x (.sent b, key) l ∈ w.events
theorem early_trans (J : Inv w st z) (H : KnownEarly (Output w) z.1) {i n x r} (T : Trans o i n (st i) z x r z') :
    KnownEarly (Output (w.add (.step i n x r.1.1 r.1.2))) z'.1 := by
  have old {x y l} (h : KnownEarly (Output w) z'.1) : KnownEarly (Output (w.add (.step i n x y l))) z'.1 := fun a m b u =>
    let ⟨_, _, _, _, v⟩ := h a m b u; ⟨_, _, _, _, List.mem_cons_of_mem _ v⟩
  have more {x y k l} (h : KnownEarly (With (Output w) i y) z'.1) : KnownEarly (Output (w.add (.step i n x (y, k) l))) z'.1 := fun a m b u => by
    obtain ⟨_, _, _, _, v⟩ | ⟨e, rfl⟩ := h a m b u
    exacts [⟨_, _, _, _, List.mem_cons_of_mem _ v⟩, ⟨n, x, k, l, by rw [e]; exact List.mem_cons_self⟩]
  cases T with
  | idle => exact old H
  | begin t y _ d => exact more (early_start d H)
  | early c d r p y _ e pl dn =>
    refine more (early_reply dn (fun a ha => ?_) H)
    exact congrArg Prod.fst (Option.some.inj ((early_at ha).symm.trans (J.first _ _ _ _ e).1))
  | stop c d y _ e dn => exact old (early_stop dn H)
  | wave _ msg sid ts n₀ c d y _ mem rid task dn => exact old (early_online dn ▸ H)
  | opening => exact old H
  | brief c d ts msg v y _ e lk dn => exact old (early_online dn ▸ H)
  | onward c r v y _ rel pl dn hr => exact old (early_online dn ▸ H)
  | late c d b r p y _ key rel e pl dn hk hr => exact old (early_online dn ▸ H)
theorem course_early (hG : G.Ok) {c : Config (scheme G)} (h : (model G).Course o G.corrupt c) :
    Inv c.log c.state c.shared ∧ KnownEarly (Output c.log) c.shared.1 := by
  induction h with
  | first m => cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨inv_first, nofun⟩
  | @step x c y c' _ m ih =>
    refine ⟨answer_keeps hG o _ _ ih.1 _ m, ?_⟩
    rw [answer_eq, ← Common.Hop.fixed_map] at m
    refine at_map (U := fun r : x.Reply × Config (scheme G) => KnownEarly (Output r.2.log) r.2.shared.1) ?_ _ m
    cases x with
    | oracle z => exact at_pure (g := o) (a := ((o z, c.log, c.state), c.shared)) (by exact ih.2)
    | corrupt i => exact at_pure ih.2
    | ideal who x =>
      rw [front]; split_ifs
      · cases x <;> exact at_pure ih.2
      · exact at_pure ih.2
    | step i n x =>
      rw [front]; split_ifs with u
      swap; · exact at_pure ih.2
      rw [serve_map', via_serve']
      exact at_map ((at_step o i n (c.state i) c.shared x).mono fun r T => early_trans ih.1 ih.2 T)
end MoulinHelped.Threshold
