import Refine.Seed.Proof.SessionTop.Machine.Round
import Refine.Seed.Proof.SessionTop.Machine.Setup
import Refine.Seed.Proof.Session

/-! # One round of the code in the code's game -/

noncomputable section
namespace Refine.Seed.SessionTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed (through)
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Point Joins Dealing File dom members dealers missing
  nodes runOf pairs capsule streamTo sharing parts dealing checked receive said reopens share Whole column countedCtx
  echoCtx fileOf entries slices shownOf tableOf plain settle)
open Refine.Seed.Session.Proof
attribute [local irreducible] rising ofBlock toBlock List.ofFn lastingRing vec

open Aeneas.Std.WP
variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} {y : CDraws st G} {π : Pr}

theorem ran_of {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) : ∃ a, ran x = some a ∧ P a := by
  obtain ⟨a, e, -⟩ := spec_imp_exists h
  have : ∃ a, x = .ok a := ⟨a, e⟩
  exact ⟨_, dif_pos this, Refine.Seed.Proof.Games.of_ok h this.choose_spec⟩


theorem elim_map {α β γ : Type} (s : Option α) (f : α → β) (a : γ) (g : β → γ) :
    (s.map f).elim a g = s.elim a fun x => g (f x) := by cases s <;> rfl

/-- What the game keeps of process π while no inputs have met. -/
def Keeps (W : World y) (π : Pr) : Prop := Good y π (W.ghost.σ.mem π) ∧ (π ∉ W.ghost.spent →
  (W.code π = none → (W.ghost.σ.mem π).last = none) ∧ ∀ r ∈ W.code π,
    Holds (HA y (W.ghost.σ.mem π) π) st (πA y π) (down (vkOf y) y.1.2 (W.ghost.σ.mem π)) r)

variable (ok : Ok st G)
include ok

theorem calls_are (μ) : @CallsAre (G.ext (HA y μ π)) (HA y μ π) := ok.2.2.2.2.1 _ (like_calls y μ π)

theorem member_of {m μ : Member (model st) (τ st G)} (g : Good y π m) (n : Near μ m) {code : Option session.Member}
    (h1 : code = none → m.last = none) (h2 : ∀ r ∈ code, Holds (HA y m π) st (πA y π) (down (vkOf y) y.1.2 m) r) :
    ∃ r, (code <|> ran (@session.Member.new (G.ext (HA y μ π)) (setupOf y) (identity y ((model st).party () (G.point π)))
      (word (G.point π)) (keyArr 0))) = some r ∧ Holds (HA y μ π) st (πA y π) (down (vkOf y) y.1.2 m) r ∧
      dig r.context = ctxB y π m := by
  rcases code with _ | r
  · have hp := (mem_committee ok.2.1.2.1).1 (ok.2.2.2.1 π)
    obtain ⟨r, e, h⟩ := ran_of (@new_re st (setupOf y).keys (setupOf y).encapsulation (HA y μ π) (G.ext (HA y μ π))
      (calls_are ok μ) (identity y ((model st).party () (G.point π))) (word (G.point π)) (keyArr 0)
      (by rw [Refine.Seed.Proof.Games.word_val]; have := ok.2.1.2.1; omega))
    rw [Refine.Seed.Proof.Games.word_val] at h
    simp only [identity, Refine.Seed.Proof.Games.key_keyArr] at h
    rw [g.fresh (h1 rfl)]
    exact ⟨r, e, h, h.2.2.1⟩
  · exact ⟨r, rfl, holds_near n g.inv (h2 r rfl), (h2 r rfl).2.2.1.trans (context_is ok g)⟩

theorem sealed_is {m : Member (model st) (τ st G)} {o : Post (model st) (τ st G)} {signer v}
    (hs : phaseKeys (HA y m π) st (πA y π) = some (signer, v))
    (hc : (∃ s, o.1 = .sid s) ↔ number m.last = 1 ∨ number m.last = 10) :
    (reply (HA y m π) st (πA y π) (down (vkOf y) y.1.2 m) (identity y ((model st).party () (G.point π))).signing signer
      (postDown (vkOf y) y.1.2 (dom (p := model st) () m.joins) (G.point π) o)).elim (.inr .Signing) .inl =
    sealed (vkOf y) y.1.2 y.2.2 m π o (signWith G y.2.1 (toSign (vkOf y) y.1.2 y.2.2 m π o)) := by
  have hp := (mem_committee ok.2.1.2.1).1 (ok.2.2.2.1 π)
  have hn := ok.2.1.2.1
  have e1 : bodyBytes (HA y m π) st (πA y π) (down (vkOf y) y.1.2 m)
      (postDown (vkOf y) y.1.2 (dom (p := model st) () m.joins) (G.point π) o).2.1 =
      bodyBytes (reading (vkOf y) y.1.2 y.2.2 m) st (proc G π 0) (down (vkOf y) y.1.2 m)
        (bodyDown (vkOf y) y.1.2 (dom (p := model st) () m.joins) (G.point π) o.2.1) := by
    show bodyBytes _ _ _ _ (bodyDown _ _ _ _ o.2.1) = _
    cases o.2.1 <;> rfl
  have e2 : partsBytes (HA y m π) st (πA y π) (down (vkOf y) y.1.2 m)
      (postDown (vkOf y) y.1.2 (dom (p := model st) () m.joins) (G.point π) o) = partsOf (vkOf y) y.1.2 y.2.2 m π o := rfl
  have e3 : contextOf st (postDown (vkOf y) y.1.2 (dom (p := model st) () m.joins) (G.point π) o).1 = digestOf G o.1 := by
    show contextOf st (ctxDown _ o.1) = _
    cases o.1 <;> rfl
  have e4 : ((sig G (toSign (vkOf y) y.1.2 y.2.2 m π o).1.isRight).keygen (y.2.1 (toSign (vkOf y) y.1.2 y.2.2 m π o).1)).2 =
      some (if number m.last = 1 ∨ number m.last = 10 then (identity y ((model st).party () (G.point π))).signing else signer) := by
    have := phase_signer ok y m π hs
    unfold toSign
    rcases o with ⟨c, o⟩
    cases c
    · rw [if_pos (hc.1 ⟨_, rfl⟩)]; rfl
    all_goals rw [if_neg (mt hc.2 nofun)]; exact this
  unfold reply Log.written Log.idOf sealed signWith
  rw [e1, e2, e3, e4, show (πA y π).me % 256 = (G.point π).val from Nat.mod_eq_of_lt (by show (G.point π).val < 256; omega)]
  exact (elim_map _ _ _ _).trans rfl

theorem code_round {m μ : Member (model st) (τ st G)} (g : Good y π m) (hk : (joinKey st G (vkOf y) π).isSome)
    (n : Near μ m) {r} (h : Holds (HA y μ π) st (πA y π) (down (vkOf y) y.1.2 m) r) (b : Slice U8) {c} (hc : dig r.context = c)
    (nc : ¬ ((m.last = some .deal ∨ m.last = some .spread) ∧
      ∃ j d, Log.Clash (reading (vkOf y) y.1.2 y.2.2 m).toCalls c j (Rust.nats b.val) d)) :
    ∃ signer v, phaseKeys (HA y μ π) st (πA y π) = some (signer, v) ∧ ∃ o, ran (@session.Member.step (G.ext (HA y μ π)) r
      (setupOf y) (identity y ((model st).party () (G.point π))) b) = some o ∧
      match messages (vkOf y) y.1.2 y.2.2 m π c (Rust.nats b.val) with
      | none => o = (.Err .Malformed, r)
      | some ms => match _root_.Seed.Session.round (qA y μ π #(dom (p := model st) () m.counted)) (eA y μ π)
          (down (vkOf y) y.1.2 m) (inboxOf (reading (vkOf y) y.1.2 y.2.2 m) st (proc G π 0) (down (vkOf y) y.1.2 m) ms) with
        | none => o = (.Err (refused (vkOf y) y.1.2 y.2.2 m π ms), if number m.last = 3 ∨ number m.last = 4 then
            { r with dealt := none, held := alloc.vec.Vec.new _ } else r)
        | some (m', p) => Inv (HA y μ π) st (πA y π) m' ∧ Holds (HA y μ π) st (πA y π) m' o.2 ∧ Log.outcome octets o.1 =
            (reply (HA y μ π) st (πA y π) m' (identity y ((model st).party () (G.point π))).signing signer p).elim
              (.inr .Signing) .inl := by
  subst hc
  rw [← phase_join ok y μ π, Option.isSome_map] at hk
  obtain ⟨⟨s, v⟩, hs⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨o, e, ho⟩ := ran_of (@round_re st (setupOf y).keys (setupOf y).encapsulation _ _ _ (G.ext (HA y μ π)) _ _ _ _ b
    (calls_are ok μ) (laws_calls ok y μ π) (ready ok y μ π) hs (inv_near μ g.inv) h)
  refine ⟨s, v, hs, o, e, ?_⟩
  replace ho := ho.resolve_left fun c => nc (clash_near n c)
  have dn : (deliveredRe st (setupOf y).keys (setupOf y).encapsulation (HA y μ π) (πA y π) (down (vkOf y) y.1.2 m) r
      (Rust.nats b.val)).map _ = _ := delivered_near ok.2.1 n h (Rust.nats b.val)
  generalize deliveredRe _ _ _ _ _ _ _ _ = d at dn ho
  generalize messages _ _ _ _ _ _ _ = d' at dn
  rcases d with _ | x <;> rcases d' with _ | ms
  · exact ho
  · cases dn
  · cases dn
  have hx := Option.some.inj dn
  dsimp only at ho ⊢
  unfold refusal at ho
  rw [hx, dealers_down (eB := eB y π m.joins)] at ho
  exact ho

theorem round_spec (apart : Apart st G (vkOf y)) (W : World y) (b : Slice U8) (k : Keeps W π)
    (nm : ¬ Meets (vkOf y) y.1.2 y.2.2 π W.ghost (Rust.nats b.val)) :
    match outcome (vkOf y) y.1.2 y.2.2 π W.ghost (Rust.nats b.val) with
    | .closed => True
    | .stop e s => ∃ o ∈ run π W b, Log.outcome octets o.1 = .inr e ∧ (¬ s →
        Holds (HA y (W.ghost.σ.mem π) π) st (πA y π) (down (vkOf y) y.1.2 (W.ghost.σ.mem π)) o.2)
    | .post m p => Good y π m ∧ ∃ o ∈ run π W b,
        Log.outcome octets o.1 = sealed (vkOf y) y.1.2 y.2.2 m π p (signWith G y.2.1 (toSign (vkOf y) y.1.2 y.2.2 m π p)) ∧
        Holds (HA y m π) st (πA y π) (down (vkOf y) y.1.2 m) o.2 := by
  obtain ⟨g, k⟩ := k
  unfold run
  unfold Meets at nm
  generalize ho : outcome (vkOf y) y.1.2 y.2.2 π W.ghost (Rust.nats b.val) = out at nm ⊢
  unfold outcome at ho
  dsimp only at ho nm
  rw [show contextAt y.1.2 π W.ghost = ctxB y π (W.ghost.σ.mem π) from rfl] at ho nm
  by_cases c1 : (model st).party () (G.point π) ∈ W.ghost.σ.book.corrupt ∨ π ∈ W.ghost.spent ∨
    (π ∈ W.ghost.σ.book.wiped ∧ (W.ghost.σ.mem π).last ≠ some .gather)
  · rw [if_pos c1] at ho
    subst ho
    trivial
  rw [if_neg c1] at ho
  obtain ⟨k1, k2⟩ := k fun h => c1 (.inr (.inl h))
  clear c1 k
  generalize W.ghost.σ.mem π = m at *
  by_cases c2 : m.last = none ∧ joinKey st G (vkOf y) π = none
  · rw [if_pos c2] at ho
    subst ho
    obtain ⟨r, e, h, -⟩ := member_of ok g (near_self _) k1 k2
    have hk := phase_join ok y m π
    rw [c2.2, Option.map_eq_none_iff] at hk
    have h' : Holds (HA y m π) st (πA y π) {} r := by have := g.fresh c2.1; subst this; exact h
    obtain ⟨o, e', h1⟩ := ran_of (@stops_re st (setupOf y).keys (setupOf y).encapsulation _ _ (G.ext (HA y m π)) _ r b
      (calls_are ok m) (laws_calls ok y m π) (ready ok y m π) hk h')
    exact ⟨o, (congrArg (Option.bind · _) e).trans e', by rw [h1]; rfl, fun h => absurd trivial h⟩
  rw [if_neg c2] at ho
  have hk : (joinKey st G (vkOf y) π).isSome := by
    by_cases l : m.last = none
    · exact Option.isSome_iff_ne_none.2 fun h => c2 ⟨l, h⟩
    · exact g.keyed l
  have hb : Bytes (Rust.nats b.val) := nats_lt _
  have nc := fun h => nm (.inl h)
  generalize hm : messages (vkOf y) y.1.2 y.2.2 m π (ctxB y π m) (Rust.nats b.val) = d at ho nm
  rcases d with _ | ms
  · subst ho
    obtain ⟨r, e, h, hc⟩ := member_of ok g (near_self m) k1 k2
    obtain ⟨s, v, -, o, e', ho⟩ := code_round ok g hk (near_self m) h b hc nc
    rw [hm] at ho
    obtain rfl : o = _ := ho
    exact ⟨_, (congrArg (Option.bind · _) e).trans e', rfl, fun _ => h⟩
  dsimp only at ho
  generalize hq : _root_.Seed.Session.round _ _ m (inboxUp (vkOf y) y.1.2 y.2.2 m π ms) = q at ho
  replace hq : roundB y π m (inboxUp (vkOf y) y.1.2 y.2.2 m π ms) = q := hq
  have sim : ∀ μ, μ = ((roundB y π m (inboxUp (vkOf y) y.1.2 y.2.2 m π ms)).map (·.1)).getD m →
      _root_.Seed.Session.round (qA y μ π #(dom (p := model st) () m.counted)) (eA y μ π) (down (vkOf y) y.1.2 m)
        (inboxOf (reading (vkOf y) y.1.2 y.2.2 m) st (proc G π 0) (down (vkOf y) y.1.2 m) ms) =
        outDown (vkOf y) y.1.2 (G.point π) (roundB y π m (inboxUp (vkOf y) y.1.2 y.2.2 m π ms)) := fun μ hμ => by
    by_cases l : m.last = some .show
    · unfold roundB _root_.Seed.Session.round
      rw [show (down (vkOf y) y.1.2 m).last = m.last from rfl, l]
      rfl
    refine round_sim ok apart g hk hb hm rfl (inbox_up hb hm rfl l) hμ (fun j a p s h1 h2 h3 => ?_)
      (fun o h0 j p h1 h2 h3 => ?_) fun j a s l r k h1 h2 h3 h4 h5 => ?_
    · exact nm (.inr ⟨ms, rfl, .inl ⟨p, h2, h3, .inl ⟨j, a, s, h1⟩⟩⟩)
    · refine nm (.inr ⟨ms, rfl, .inl ⟨p, h2, h3, .inr (.inl ⟨o.1, o.2, j, ?_, h1⟩)⟩⟩)
      rw [← ho, hq.symm.trans h0]
    · exact nm (.inr ⟨ms, rfl, .inl ⟨_, h4, h5, .inr (.inr ⟨j, a, s, l, r, k, h1, h2, h3, rfl⟩)⟩⟩)
  rw [hq] at sim
  rcases q with _ | ⟨m', p⟩
  · subst ho
    obtain ⟨r, e, h, hc⟩ := member_of ok g (near_self m) k1 k2
    obtain ⟨s, v, -, o, e', ho⟩ := code_round ok g hk (near_self m) h b hc nc
    rw [hm] at ho
    dsimp only at ho
    rw [sim m rfl] at ho
    obtain rfl : o = _ := ho
    refine ⟨_, (congrArg (Option.bind · _) e).trans e', rfl, fun c => ?_⟩
    have : ¬ (number m.last = 3 ∨ number m.last = 4) := by
      revert c
      rcases m.last with _ | s
      · simp [number]
      · cases s <;> simp [number]
    dsimp only
    rw [if_neg this]
    exact h
  · subst ho
    have hr := hq
    have n : Near m' m := near_round hr
    obtain ⟨r, e, h, hc⟩ := member_of ok g n k1 k2
    obtain ⟨s, v, hs, o, e', ho⟩ := code_round ok g hk n h b hc nc
    rw [hm] at ho
    dsimp only at ho
    rw [sim m' rfl] at ho
    obtain ⟨h0, h1, h2⟩ := ho
    have l : m.last ≠ some .show := fun l => by
      unfold roundB _root_.Seed.Session.round at hr
      rw [l] at hr
      cases hr
    exact ⟨good_round ok g hb hm rfl (inbox_up hb hm rfl l) hr hk h0, o, (congrArg (Option.bind · _) e).trans e',
      h2.trans (sealed_is ok hs (round_keeps _ _ _ hr).2.2.2.2), h1⟩

end Refine.Seed.SessionTop.Proof.Machine
