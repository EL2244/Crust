import Refine.MoulinHelped.Proof.Committee.Small
import Refine.MoulinHelped.Proof.Reshare.Live
open Common Refine.Moulin MoulinHelped
/-! # The claim on resharing -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Helped.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open moulin_helped.reshare (Reshare)
variable {G : Setup} {X : Tables} {role : Role} {p : Fixed G} {H : Here G}

theorem first_sized' (ht : H.l.task = p.t) (so : Sound H.l.task) (h0 : H.l.n = 0) (hz : H.l.attempts = 0) (hn : H.l.nonce.length = 64)
    (hs : ∀ i ∈ greeted H.l.task H.l.party, (H.sent i).1.length = 1568) : H.Sized X := by
  intro f hf u _
  have len {l : List (Party G)} (e : l = greeted H.l.task H.l.party) : (l.flatMap fun j => (H.sent j).1).length = l.length * 1568 := by
    rw [List.length_flatMap, List.map_congr_left fun j hj => hs j (e ▸ hj)]; simp
  have ap {j} (a : j ∈ H.l.task.parties) : j ∉ H.l.task.receivers := fun b => disjoint_left.1 (disjoint_old_new so.task) a b
  rw [fields_eq ht hz, h0] at hf
  simp only [List.cons_append, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · rw [if_neg (by simp [routeOf])]; exact hn
  · have o := mem_olds.1 u
    rw [if_pos (by simp [routeOf])]
    refine len ?_
    rw [Field.targets, List.erase_of_not_mem fun a => ap o (mem_news.1 a)]
    rw [ht] at o ⊢; exact (if_pos o).symm
  · have o : H.l.party ∉ H.l.task.parties := fun a => ap a (mem_news.1 u)
    rw [if_pos (by simp [routeOf])]
    refine len ?_
    rw [ht] at o ⊢; exact (if_neg o).symm
/-- The first message leaves. -/
theorem new_spec' {task : committee.Task} {on : committee.Shared} {c : committee.Committee} {ch : channel.Channel} {g : pairs.Greeting} {m}
    (h : Base X role p false ⟨ch, task, ⟨on.name, c, on.key⟩, g, (alloc.vec.Vec.new _, alloc.vec.Vec.new _),
      (alloc.vec.Vec.new _, alloc.vec.Vec.new _), none⟩ H)
    (h0 : H.l.n = 0) (hz : role ≠ .follower → (H.sending {} ∅ false false .other).Sized X) (hm : MessageIs X role (H.sending {} ∅ false false .other) {} m) :
    Reshare.new (X := X.ext) task on c (ch, g, m) ⦃ r => bytes r.2.val = sentAt X role (H.sending {} ∅ false false .other) {} ∧
      r.1.greeting = g ∧ ∀ held, Waiting' X role p false { r.1 with held := held } (H.sending {} ∅ false false .other) ⦄ := by
  unfold Reshare.new
  simp only [uncurry_apply_pair]
  refine spec_bind (h.send plain_other (by omega) (fun f hf t => ?_) hz (fun _ => back_of_quiet X rfl) hm) fun ⟨v, c'⟩ ⟨a, b⟩ => ?_
  · rw [fields_eq h.t h.plain.2, h0] at hf
    simp only [List.cons_append, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> cases t
  simp only [uncurry_apply_pair, committee_clone, Fips.key_clone, deal_none, bind_tc_ok, spec_ok]
  exact ⟨a, trivial, fun _ => ⟨b.base.congr b.base.ch rfl rfl rfl, b.flies, b.waits, b.back, b.spread⟩⟩
theorem two_seeds (seeds : Array (Array U8 64#usize) 2#usize) {β : Type} (f : Array (Array U8 64#usize) 2#usize → Result β) :
    (do let a ← Array.index_usize seeds 0#usize; let a1 ← Array.index_usize seeds 1#usize; f (Array.make 2#usize [a, a1])) = f seeds := by
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 (show seeds.val.length = 2 from seeds.property)
  obtain rfl : seeds = Array.make 2#usize [a, b] := Std.Array.ext _ _ (by simpa using e)
  rw [show Array.index_usize (Array.make 2#usize [a, b]) 0#usize = ok a from rfl, bind_tc_ok,
    show Array.index_usize (Array.make 2#usize [a, b]) 1#usize = ok b from rfl, bind_tc_ok]
theorem first_stage {S key ρ} (h : (Task.reshare S key ρ : MoulinHelped.Task G).receivers ≠ ∅) (j : Party G) :
    (fun _ _ => afterFirst (.reshare S key ρ) j : EarlyRest G) = afterGreet (.reshare S key ρ) j := funext₂ fun _ _ => first_eq j key ρ h
theorem exists_given (kem : Dig) (seeds : List (Array U8 64#usize)) : ∃ l, Given (some kem) 0 seeds l :=
  ⟨{ host := ⟨kem, 0, fun n => seeds[n]?.elim 0 fun s => _root_.Rust.fixed 64 s.val⟩ }, rfl, rfl, by simp, rfl, fun n h => by simp [h]⟩

/-- Each call of resharing takes the step of the session program. -/
theorem reshare_claim (hw : System.Platform.numBits = 64) (hG : Laid G) (hK : Sized X.K) : ReshareClaim X G := by
  intro c ρ old new key view kem hc parts Takes keys Runs hρ
  have runs (j) : Runs j (Live X j key ρ new (_root_.Rust.fixed 64 kem.val)) := ⟨live_rounds hG hK, live_confirm hK⟩
  have oc : Ours c := hc.2.2.2.1.2.2.2.1
  have ne {S} (ok : (Task.reshare S key ρ : MoulinHelped.Task G).Ok) : (Task.reshare S key ρ : MoulinHelped.Task G).receivers ≠ ∅ := fun e => (new_eq_empty ok).1 e _ _ _ rfl
  have home {S} (ok : (Task.reshare S key ρ : MoulinHelped.Task G).Ok) {i} (hi : i ∈ S) : G.committee i = key.committee := (mem_filter.1 (ok.1 hi)).2
  refine ⟨fun share j x hx hv => ?_, fun shared hs => ⟨fun j hj hk => ⟨_, runs j, fun S task seeds l tk g => ?_⟩, fun task seeds h => ?_⟩⟩
  · have hs := hv ▸ hx.shared
    have wh : moulin_helped.committee.whole share = ok true := by
      obtain ⟨b, e, hb⟩ := spec_imp_exists (Own.whole_spec share (Own.ShareIs.whole X hG hx).2)
      rw [e, hb.2 (Own.ShareIs.whole X hG hx).1]
    -- the start at any old party i whose key comes from kem
    have start {S} {task : Slice U8} (tk : Takes S task) (seeds l) (g : Given (some (_root_.Rust.fixed 64 kem.val)) 0 seeds.val l) {i} (hi : i ∈ S) (hk : keys i = ownKey X kem) :
        Reshare.give (X := X.ext) share c kem task seeds ⦃ r => if i = j then Starts (Live X j key ρ new (_root_.Rust.fixed 64 kem.val))
          (opening X (reshareRun X.K ⟨keys, x.share, fun i => if G.committee i = ρ then [] else x.keys (G.point i)⟩ key ρ) j (.reshare S key ρ) (parts S) l) r
          else r = .Err .Task ⦄ := by
      unfold Reshare.give
      simp only [wh, Own.ours_eq, decide_eq_true oc, require_eq, bind_tc_ok, if_true, core.result.Result.Insts.CoreOpsTry.branch]
      refine spec_bind (read_reshare_spec X hw hG hs hc hρ task) fun o ⟨o1, _⟩ => ?_
      obtain ⟨t, rfl, ht⟩ := o1 S tk
      have so := ht.group.sound
      have kx {i} (hi : i ∈ S) : (if G.committee i = ρ then [] else x.keys (G.point i)) = x.keys (G.point i) := if_neg (by rw [home tk.1 hi]; exact hρ)
      refine spec_bind (placed_spec X hG hx ht.group rfl) fun ks hks => ?_
      rw [two_seeds seeds fun a => pairs.Greeting.start (X := X.ext) t share.public.committee c false kem ks a >>= _]
      refine spec_bind (greeting_start X hG hK ht rfl (d := ⟨keys, x.share, fun i => if G.committee i = ρ then [] else x.keys (G.point i)⟩)
        (registered_reshare so hs.2.1 hc) false kem ks seeds (j := i) hi hk (.inr ⟨hks _ (fun _ a => kx a) (fun a ha => if_pos (by simpa [Task.receivers, Setup.members] using ha)) i,
          fun e => by have := hx.sized (G.point i); rw [(kx hi).symm.trans e] at this; cases this⟩) g) fun r hr => ?_
      have mi : i ∈ partyList (Task.reshare S key ρ : MoulinHelped.Task G) := mem_partiesOf.2 (.inl hi)
      dsimp only at hr
      split_ifs at hr with v
      swap
      · subst hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, spec_ok]
        split_ifs with e
        subst e; rw [opening, reshareRun_eq, start_eq X _ _ so mi, if_neg v]; exact ⟨_, rfl, rfl⟩
      obtain ⟨ch, gr, m, rfl, r1, r2, r3⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (ht.group.point_party mi (r1.me_eq (by simp))) fun q hq => ?_
      by_cases e : i = j
      swap
      · rw [if_neg (by
          simp only [decide_eq_true_eq]; intro u
          exact e (point_injOn hG.ok key.committee (by simpa [Setup.members] using home tk.1 hi) (by simpa [Setup.members] using hx.home) (by rw [← hq, u, hx.index])))]
        simp only [bind_tc_ok, residual_eq, spec_ok, if_neg e]
      subst e
      rw [if_pos (decide_eq_true (UScalar.eq_of_val_eq (hq.trans hx.index.symm)))]
      simp only [bind_tc_ok, if_true]
      refine spec_bind (new_spec' (role := .live) (p := ⟨S, key, ρ, new, _root_.Rust.fixed 64 kem.val, x.share⟩)
        ⟨rfl, r1, ht, ⟨rfl, rfl⟩, ⟨hc, hs.2.2⟩, .inl rfl, fun _ a ha na u => ?_,
          fun _ u => absurd u (disjoint_left.1 (disjoint_old_new tk.1) hi), rfl⟩ rfl
        (fun _ => first_sized' (p := ⟨S, key, ρ, new, _root_.Rust.fixed 64 kem.val, x.share⟩) rfl so rfl rfl (by simp [begun, setupAt, Here.sending, Here.staged, Stream.read]) r2.sized) r3)
        fun ⟨s, u⟩ ⟨a1, a2, a4⟩ => ?_
      · exact (congrArg List.length (kx (not_greeted so rfl ha na (u.resolve_left (not_not.2 rfl))).2.1)).trans (hx.sized _)
      simp only [uncurry_apply_pair, secret_deref, secret_new, bind_tc_ok]
      refine spec_bind (to_vec_any _ fpLaws.clone _) fun v1 e1 => spec_bind (to_vec_any _ fqLaws.clone _) fun v3 e3 => (spec_ok _).2 ?_
      rw [opening, reshareRun_eq, start_eq X _ _ so mi, if_pos v, first_stage (ne tk.1)]
      exact ⟨_, u, rfl, a1, .inr ⟨S, x.share, _, _, rfl, .greet (a4 (v1, v3)) rfl (fun _ => a2 ▸ r2)
        (fun _ => ⟨by rw [e1, deref_val]; exact hx.modP, by rw [e3, deref_val]; exact hx.modQ⟩), rfl⟩⟩
    refine ⟨fun hk => ⟨_, runs j, fun S task seeds l tk hj g => by simpa using start tk seeds l g hj hk⟩, fun task seeds h => ?_⟩
    by_cases a : ∃ S i, Takes S task ∧ i ∈ S ∧ keys i = ownKey X kem
    · obtain ⟨S, i, tk, hi, hk⟩ := a
      obtain ⟨l, g⟩ := exists_given (_root_.Rust.fixed 64 kem.val) seeds.val
      have := start tk seeds l g hi hk
      have ne : i ≠ j := fun e => by subst e; exact h.elim (· hk) (· S tk hi)
      simpa only [if_neg ne] using this
    unfold Reshare.give
    simp only [wh, Own.ours_eq, decide_eq_true oc, require_eq, bind_tc_ok, if_true, core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_bind (read_reshare_spec X hw hG hs hc hρ task) fun o ⟨o1, o2⟩ => ?_
    cases o with
    | none => exact (spec_ok _).2 rfl
    | some t =>
      obtain ⟨S, tk⟩ := o2 rfl
      obtain ⟨_, ⟨⟩, ht⟩ := o1 S tk
      refine spec_bind (placed_spec X hG hx ht.group rfl) fun ks _ => ?_
      rw [two_seeds seeds fun a => pairs.Greeting.start (X := X.ext) t share.public.committee c false kem ks a >>= _]
      refine spec_bind (greeting_refuses X hG hK ht (registered_reshare ht.group.sound hs.2.1 hc) false kem ks seeds fun i hi e => a ⟨S, i, tk, hi, e⟩) fun r hr => ?_
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, spec_ok]
  · unfold Reshare.take
    simp only [Own.ours_eq, decide_eq_true oc, decide_eq_true (show Ours shared.committee from hs.2.1.2.2.2.1.2.2.2.1), require_eq, bind_tc_ok, if_true,
      core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_bind (read_reshare_spec X hw hG hs hc hρ task) fun o ⟨o1, _⟩ => ?_
    obtain ⟨t, rfl, ht⟩ := o1 S tk
    have so := ht.group.sound
    have mi : j ∈ partyList (Task.reshare S key ρ : MoulinHelped.Task G) := mem_partiesOf.2 (.inr hj)
    have no : j ∉ (Task.reshare S key ρ : MoulinHelped.Task G).parties := fun a => disjoint_left.1 (disjoint_old_new tk.1) a hj
    simp only [empty_eq, bind_tc_ok]
    rw [two_seeds seeds fun a => pairs.Greeting.start (X := X.ext) t shared.committee c true kem (alloc.vec.Vec.new U8) a >>= _]
    refine spec_bind (greeting_start X hG hK ht rfl (d := { hostKey := keys }) (registered_reshare so hs.2.1 hc) true kem _ seeds (j := j) hj hk
      (.inl ⟨rfl, fun _ => rfl⟩) g) fun r hr => ?_
    dsimp only at hr
    rw [opening, reshareRun_eq, start_eq X _ _ so mi]
    split_ifs at hr with v
    swap
    · subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, spec_ok, if_neg v]
      exact ⟨_, rfl, rfl⟩
    obtain ⟨ch, gr, m, rfl, r1, r2, r3⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_pos v]
    refine spec_bind (new_spec' (role := .live) (p := ⟨S, key, ρ, new, _root_.Rust.fixed 64 kem.val, 0⟩)
      ⟨rfl, r1, ht, ⟨rfl, rfl⟩, ⟨hc, hs.2.2⟩, .inl rfl,
        fun _ a ha na u => absurd (not_greeted so rfl ha na (u.resolve_left (not_not.2 rfl))).2.2 no, fun _ _ => rfl, rfl⟩ rfl
      (fun _ => first_sized' (p := ⟨S, key, ρ, new, _root_.Rust.fixed 64 kem.val, 0⟩) rfl so rfl rfl (by simp [begun, setupAt, Here.sending, Here.staged, Stream.read]) r2.sized) r3)
      fun ⟨s, v⟩ ⟨a1, a2, a4⟩ => (spec_ok _).2 ?_
    rw [first_stage (ne tk.1)]
    exact ⟨_, v, rfl, a1, .inr ⟨S, 0, _, _, rfl, .greet (a4 s.held) rfl (fun _ => a2 ▸ r2) (fun u => absurd u no), rfl⟩⟩
  · unfold Reshare.take
    simp only [Own.ours_eq, decide_eq_true oc, decide_eq_true (show Ours shared.committee from hs.2.1.2.2.2.1.2.2.2.1), require_eq, bind_tc_ok, if_true,
      core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_bind (read_reshare_spec X hw hG hs hc hρ task) fun o ⟨o1, o2⟩ => ?_
    cases o with
    | none => exact (spec_ok _).2 rfl
    | some t =>
      obtain ⟨S, tk⟩ := o2 rfl
      obtain ⟨_, ⟨⟩, ht⟩ := o1 S tk
      simp only [empty_eq, bind_tc_ok]
      rw [two_seeds seeds fun a => pairs.Greeting.start (X := X.ext) t shared.committee c true kem (alloc.vec.Vec.new U8) a >>= _]
      refine spec_bind (greeting_refuses X hG hK ht (registered_reshare ht.group.sound hs.2.1 hc) true kem _ seeds (h.resolve_right (· S tk))) fun r hr => ?_
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, spec_ok]
end Refine.Helped.Reshare
