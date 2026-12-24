import Refine.Seed.Proof.SessionRound.Guard
import Refine.Seed.Proof.SessionTop.Machine

/-! # One public round of the code, from the inner round -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Machine

open Aeneas Aeneas.Std Aeneas.Std.WP varve Classical Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed.Session (Member Post settle answer echo coin)
open Refine.Seed.Session.Proof Refine.Seed.SessionRound
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec

theorem round_state {st τ} {q : _root_.Seed.Session.Plan (model st) τ} {e m x m₁ y}
    (h : _root_.Seed.Session.round q e m x = some (m₁, y)) : m₁.last = some .state ↔ m.last = some .deal := by
  have se : ∀ {m' : Member (model st) τ}, settle q e m' = some (m₁, y) → (m₁.last = some .echo ∨ m₁.last = some .file) := fun h => by
    unfold settle at h
    dsimp only at h
    split_ifs at h <;> cases h
    · exact .inl rfl
    · exact .inr rfl
  unfold _root_.Seed.Session.round at h
  split at h <;> rename_i hl <;> rw [hl]
  · cases h; simp
  · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; simp
  · cases h; simp
  · unfold _root_.Seed.Session.answer at h
    dsimp only at h
    split_ifs at h
    · obtain h2 | h2 := se h <;> simp [h2]
    · cases h; simp
  · obtain h2 | h2 := se h <;> simp [h2]
  · unfold echo at h
    dsimp only at h
    split_ifs at h
    cases h; simp
  · unfold coin at h
    split_ifs at h <;> cases h <;> simp
  · obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h; simp
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; simp
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; simp
  · cases h

variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} {y : CDraws st G} {π : Pr}
  {secret : Wide → Array U8 64#usize}

theorem outcome_facts (g : Ghost y.1.1) (b : List ℕ) : match outcome (vkOf y) y.1.2 y.2.2 π g b with
    | .closed => True
    | .stop _ s => π ∉ g.spent ∧ ((g.σ.mem π).last = some .deal → ¬ s)
    | .post m _ => π ∉ g.spent ∧ Near m (g.σ.mem π) ∧ (m.last = some .state ↔ (g.σ.mem π).last = some .deal) := by
  generalize ho : outcome (vkOf y) y.1.2 y.2.2 π g b = out
  unfold outcome at ho
  dsimp only at ho
  split_ifs at ho with c1 c2
  · subst ho; trivial
  · subst ho; exact ⟨fun h => c1 (.inr (.inl h)), fun h => by rw [c2.1] at h; cases h⟩
  all_goals
    have sp : π ∉ g.spent := fun h => c1 (.inr (.inl h))
    split at ho
    · subst ho; exact ⟨sp, fun _ => id⟩
    · split at ho <;> subst ho
      · exact ⟨sp, fun h => by rw [h]; simp⟩
      · exact ⟨sp, near_round ‹_›, round_state ‹_›⟩

theorem ran_ok {α : Type} {x : Result α} {a} (h : ran x = some a) : x = .ok a := by
  unfold ran at h
  split at h
  · rename_i e; exact e.choose_spec.trans (congrArg _ (Option.some.inj h))
  · cases h
theorem ran_eq {α : Type} (a : α) : ran (.ok a) = some a := by
  obtain ⟨b, e, h⟩ := ran_of (P := (· = a)) ((spec_ok a).2 rfl)
  exact h ▸ e

/-- The state that the round reaches. -/
def reached (π : Pr) (g : Ghost y.1.1) (b : Slice U8) : Member (model st) (τ st G) :=
  match outcome (vkOf y) y.1.2 y.2.2 π g (Rust.nats b.val) with | .post m _ => m | _ => g.σ.mem π
theorem run_in (W : World y) (b) : SessionTop.run π W b =
    (W.code π <|> ran (@session.Member.new (G.ext (HA y (reached π W.ghost b) π)) (setupOf y)
      (identity y ((model st).party () (G.point π))) (word (G.point π)) (keyArr 0))).bind fun r =>
    ran (@session.Member.step (G.ext (HA y (reached π W.ghost b) π)) r (setupOf y) (identity y ((model st).party () (G.point π))) b) := rfl
theorem run_public (W : World y) (b) : SessionRound.run secret π W b =
    (W.code π <|> (ran (@session.Member.at (G.ext (HA y (reached π W.ghost b) π)) (setupOf y)
      (holderOf secret y ((model st).party () (G.point π))) (word (G.point π)) (keyArr 0))).join).bind fun r =>
    ran (@session.Member.round (G.ext (HA y (reached π W.ghost b) π)) r (setupOf y)
      (holderOf secret y ((model st).party () (G.point π))) b) := rfl

variable (fit : Fit st G secret)
include fit

/-- The identity of a process's party stands at its place. -/
theorem lists_here (μ) (j : U16) (hj : j.val = (G.point π).val) :
    @setup.Setup.lists (G.ext (HA y μ π)) (setupOf y) (holderOf secret y ((model st).party () (G.point π))) j = .ok true := by
  have ok := fit.1
  obtain ⟨p1, p2⟩ := point_range ok π
  obtain ⟨a, e, ha⟩ := spec_imp_exists (@Refine.Seed.Proof.lists_spec (G.ext (HA y μ π)) (setupOf y) (keys_ok ok y).1
    (holderOf secret y ((model st).party () (G.point π))) j _ (G.base.kemKey (y.1.1.1 (.inr ((model st).party () (G.point π)))))
    (fit.2.1 _ (like_calls y μ π) _) fun s e => e ▸ @CallsAre.kemKey_is (G.ext (HA y μ π)) _ (calls_are ok μ) s)
  rw [e, ha.2]
  have at_ : (parties st)[(G.point π).val - 1]? = some (G.point π) := by
    unfold parties
    rw [List.getElem?_map, List.getElem?_range' (by omega), Option.map_some, Nat.one_mul, Nat.add_sub_cancel' p1,
      ZMod.natCast_zmod_val]
  have all : present (parties st) (fun j => (vkOf y (.inr ((model st).party () j))).getLeft?) =
      (parties st).map fun j => (j, (G.lasting (y.2.1 (.inr ((model st).party () j)))).2) := by
    unfold present
    exact (List.filterMap_congr fun _ _ => rfl).trans (congrFun (List.filterMap_eq_map) _)
  rw [hj]
  refine ⟨p1, ⟨(G.lasting (y.2.1 (.inr ((model st).party () (G.point π))))).2, ?_, fit.2.2 _⟩, ?_⟩
  · show _ ∈ ((Rust.nats (lastingRing (st := st) (vkOf y)).parties.val).idxOf? _).bind ((lastingRing (st := st) (vkOf y)).keys.val[·]?)
    unfold lastingRing ringOf
    rw [all]
    dsimp only
    rw [vec_val (parties_fit ok (by simp)), vec_val (parties_fit ok (by simp))]
    have : Rust.nats (List.map (fun x => word x.1) ((parties st).map fun j =>
        (j, (G.lasting (y.2.1 (.inr ((model st).party () j)))).2))) = List.range' 1 st.n.val := by
      simp only [Rust.nats, List.map_map, parties]
      refine (List.map_congr_left fun i hi => ?_).trans (List.map_id _)
      have := List.mem_range'_1.1 hi
      have := ok.2.1.2.1
      exact (Refine.Seed.Proof.Games.word_val _).trans (val_cast (by omega))
    rw [this, List.idxOf?_eq_some_iff.2 ⟨(by simp; omega : (G.point π).val - 1 < _), by simp; omega, fun i hi => by simp; omega⟩]
    simp [at_]
  · have := congrArg (·[(G.point π).val - 1]?) (encapsulation_is ok y)
    simp only [List.getElem?_map, at_, Option.map_some] at this
    exact Option.map_eq_some_iff.1 this

theorem at_is (μ) : @session.Member.at (G.ext (HA y μ π)) (setupOf y) (holderOf secret y ((model st).party () (G.point π)))
      (word (G.point π)) (keyArr 0) = some <$> @session.Member.new (G.ext (HA y μ π)) (setupOf y)
        (identity y ((model st).party () (G.point π))) (word (G.point π)) (keyArr 0) := by
  have p : ∀ i s f c, @hash.process (G.ext (HA y μ π)) i s f c = .ok (keyArr 0) := fun i s f c => by
    obtain ⟨k, e, hk⟩ := spec_imp_exists ((calls_are fit.1 (y := y) (π := π) μ).2.2.2.2.2.1 i s f c)
    rw [e]
    refine congrArg _ (Std.Array.ext _ _ (List.ext_getElem (by simp) fun n h1 h2 => ?_))
    have := congrFun (hk.trans (Refine.Seed.Proof.Games.key_keyArr 0).symm) ⟨n, by simpa using h1⟩
    simp only [key, getElem!_pos, h1, h2] at this
    exact UScalar.eq_of_val_eq (congrArg Fin.val this)
  unfold session.Member.at
  rw [lists_here fit μ _ (Refine.Seed.Proof.Games.word_val _), bind_tc_ok, if_pos rfl, map_eq_pure_bind]
  unfold session.Member.new session.Member.start session.process_seed
  simp only [p]
  rfl

theorem round_is (μ) (r : session.Member) (hr : r.me.val = (G.point π).val) (b) :
    @session.Member.round (G.ext (HA y μ π)) r (setupOf y) (holderOf secret y ((model st).party () (G.point π))) b =
      if r.last = some .Deal then @session.Member.guarded (G.ext (HA y μ π)) r (setupOf y)
        (identity y ((model st).party () (G.point π))) b
      else @session.Member.step (G.ext (HA y μ π)) r (setupOf y) (identity y ((model st).party () (G.point π))) b := by
  unfold session.Member.round
  rw [wire.wipe_stack, bind_tc_ok, lists_here fit μ _ hr, bind_tc_ok, if_pos rfl]
  unfold session.Member.guarded holderOf
  simp only [@Guard.step_secret (G.ext (HA y μ π))]
  rcases r.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp

/-- A thin statement among the answers of the inner game. -/
def Kept (st : setup.Setup) (a : Option (List ℕ ⊕ Abort)) : Prop := ∃ y, a = some (.inl y) ∧ y.getD 4 0 = 3 ∧ Thin st y

theorem run_out (apart : Apart st G (vkOf y)) (W W' : World y) (hg : W'.ghost = W.ghost) (hc : W'.code π = W.code π)
    (b : Slice U8) (k : Keeps W π) (nm : ¬ Meets (vkOf y) y.1.2 y.2.2 π W.ghost (Rust.nats b.val)) (op : Open π W b) :
    if Kept st ((SessionTop.run π W b).map fun o => Log.outcome octets o.1) then
      (SessionRound.run secret π W' b).map (fun o => Log.outcome octets o.1) = some (.inr .TooFew) ∧ Halts secret π W' b
    else SessionRound.run secret π W' b = SessionTop.run π W b ∧ ¬ Halts secret π W' b := by
  have ok := fit.1
  have spec := round_spec ok apart W b k nm
  have facts := outcome_facts (π := π) W.ghost (Rust.nats b.val)
  have op' : Open π W' b := by unfold Open at op ⊢; rwa [hg]
  unfold Halts
  simp only [op', true_and]
  unfold Open at op
  rw [run_in] at spec
  rw [run_in, run_public, hg, hc]
  obtain ⟨n, sp⟩ : Near (reached π W.ghost b) (W.ghost.σ.mem π) ∧ π ∉ W.ghost.spent := by
    unfold reached
    generalize outcome (vkOf y) y.1.2 y.2.2 π W.ghost (Rust.nats b.val) = out at facts op
    rcases out with _ | _ | _
    · exact absurd rfl op
    · exact ⟨near_self _, facts.1⟩
    · exact ⟨facts.2.1, facts.1⟩
  generalize reached π W.ghost b = μ at n spec ⊢
  obtain ⟨r, er, hr, -⟩ := member_of ok k.1 n (k.2 sp).1 (k.2 sp).2
  have er' : (W.code π <|> (ran (@session.Member.at (G.ext (HA y μ π)) (setupOf y) (holderOf secret y ((model st).party () (G.point π)))
      (word (G.point π)) (keyArr 0))).join) = some r := by
    rcases c : W.code π with _ | r'
    · rw [c] at er; rw [at_is fit, ran_ok er, map_eq_pure_bind, bind_tc_ok]; exact congrArg Option.join (ran_eq (some r))
    · rw [c] at er; exact er
  rw [er] at spec
  rw [er, er', Option.bind_some, Option.bind_some, round_is fit μ r hr.1]
  rw [Option.bind_some] at spec
  have deal : r.last = some .Deal ↔ (W.ghost.σ.mem π).last = some .deal := by
    have : stepNumber r.last = number (W.ghost.σ.mem π).last := hr.2.1
    revert this
    rcases r.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rcases (W.ghost.σ.mem π).last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [stepNumber, number]
  -- what the inner round gives: its step byte, and its last step after the round of statements
  obtain ⟨o, eo, h3, h10⟩ : ∃ o, ran (@session.Member.step (G.ext (HA y μ π)) r (setupOf y)
        (identity y ((model st).party () (G.point π))) b) = some o ∧
      (∀ x, o.1 = .Ok x → ((octets x).getD 4 0 = 3 ↔ r.last = some .Deal)) ∧ (r.last = some .Deal → o.2.last ≠ some .Show) := by
    generalize outcome (vkOf y) y.1.2 y.2.2 π W.ghost (Rust.nats b.val) = out at facts op spec
    rcases out with _ | ⟨e, s⟩ | ⟨m, p⟩
    · exact absurd rfl op
    · obtain ⟨o, eo, h1, h2⟩ := spec
      refine ⟨o, eo, fun x c => (by rw [c] at h1; cases h1), fun c d => ?_⟩
      have := (h2 (facts.2 (deal.1 c))).2.1
      rw [d, show (down (vkOf y) y.1.2 (W.ghost.σ.mem π)).last = _ from deal.1 c] at this
      cases this
    · obtain ⟨-, o, eo, h1, h2⟩ := spec
      refine ⟨o, eo, fun x c => ?_, fun c d => ?_⟩
      · rw [c, sealed] at h1
        generalize signWith G _ _ = s at h1
        rcases s with _ | s
        · cases h1
        rw [show octets x = _ from Sum.inl.inj h1, deal, ← facts.2.2]
        simp only [Log.replyOf, Log.frame, headOf, Log.headOf, List.cons_append, List.getD_cons_succ, List.nil_append, List.getD_cons_zero]
        rcases m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [number]
      · have := h2.2.1
        rw [d, show (down (vkOf y) y.1.2 m).last = _ from facts.2.2.2 (deal.1 c)] at this
        cases this
  have mem : ∀ r' ∈ W.code π, r' = r := fun r' c => by rw [show W.code π = _ from c] at er; exact Option.some.inj er
  rw [eo]
  by_cases d : r.last = some .Deal
  swap
  · rw [if_neg d, eo, if_neg]
    · exact ⟨rfl, fun ⟨r', c, _, _, l, _⟩ => d (mem r' c ▸ l)⟩
    · rintro ⟨x, c, l, -⟩
      rcases o with ⟨x' | _, _⟩ <;> cases c
      exact d ((h3 x' rfl).1 l)
  rw [if_pos d]
  obtain ⟨⟨sg, v⟩, hs⟩ := Option.isSome_iff_exists.1 (show (phaseKeys (HA y μ π) st (πA y π)).isSome by
    rw [← Option.isSome_map (f := (·.2)), phase_join ok]; exact k.1.keyed (by rw [deal.1 d]; simp))
  obtain ⟨o', eo', ho'⟩ := ran_of (@Guard.passes_inv (G.ext (HA y μ π)) (HA y μ π) (setupOf y) (πA y π) _ sg _ r
    (@Session.Proof.World.mk (G.ext (HA y μ π)) _ _ _ _ _ _ _ (calls_are ok μ) (laws_calls ok y μ π) (ready ok y μ π) ⟨v, hs⟩
      (inv_re.2 (inv_near μ k.1.inv)) (holds_re.2 hr)) b d o (ran_ok eo))
  rw [eo']
  have code : r ∈ W.code π := by
    rcases c : W.code π with _ | r'
    · have := (k.2 sp).1 c; rw [deal.1 d] at this; cases this
    · exact congrArg some (mem r' c)
  split at ho' <;> rename_i t
  · obtain ⟨x, c, t⟩ := t
    rw [if_pos ⟨octets x, by simp [c, Log.outcome], (h3 x c).2 d, t⟩]
    exact ⟨by simp [ho'.1, Log.outcome], r, code, o', rfl, d, ho'.2⟩
  · subst ho'
    rw [if_neg]
    · exact ⟨rfl, fun ⟨_, _, _, c, _, l⟩ => h10 d (by cases c; exact l)⟩
    · rintro ⟨x, c, -, l⟩
      rcases o' with ⟨x' | _, _⟩ <;> cases c
      exact t ⟨x', rfl, l⟩

end Refine.Seed.SessionTop.Proof.Machine
