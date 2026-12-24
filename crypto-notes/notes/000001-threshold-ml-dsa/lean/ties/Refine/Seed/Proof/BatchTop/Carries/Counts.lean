import Refine.Seed.Proof.BatchTop.Carries.Defs
import Refine.Seed.Proof.SessionTop.CarriesCounts

/-! # With no forgery and no meeting, each post that Log reads counts in the game, and each proof has T signers -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Block ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Wrap (ev Plain ev_bind ev_map ev_call ev_ite ev_pure)
open _root_.Refine.Seed.Session (Wide parties present)
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Host Scene Act active nameOf runOf frameOf countedOf
  context view catchUp recorded seedsIn joinsIn keyPair seedOf lift)
open _root_.Seed.Phase.Real (In DCall Peek serveD)

open _root_.Refine.Seed.SessionTop.Proof.Wrap (signedBy_ring nats_lt)
open _root_.Refine.Seed.Session.Proof (mem_present mem_rising cast_val)
open _root_.Seed.Phase.Real (Parses)

variable {st : setup.Setup} {G : Given st} {T : Posts} {Nm : Names st} {vk : Holder → Vk} {y : Y G} {g : Ghost G}

/-- A signature that passes in a round is one under the key of a party for the phase. -/
theorem passed_verify {known m t j} {b : List ℕ} (hb : ∀ x ∈ b, x < 256) {o}
    (h : o ∈ passed T Nm vk known m t j b y) :
    o.1.2 = false ∧ o.1.1 ∈ committee st ∧ (sig G false).verify (vk o.1) o.2.1 o.2.2 := by
  obtain ⟨s, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨e, -, h⟩ := List.mem_filterMap.1 h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨u, hu, e1, hw⟩ := signedBy_ring (Log.Proof.accept_some hb hp).2.2.2.1
  obtain ⟨h1, h2⟩ := mem_present.1 hu
  obtain ⟨v, hv, h2⟩ := Option.bind_eq_some_iff.1 h2
  have c : ((e.sender : ℕ) : F) = u.1 := by rw [← e1, cast_val]
  refine ⟨rfl, ?_, u.2, ?_, _, rfl, hw⟩
  · show ((e.sender : ℕ) : F) ∈ _
    rw [c]; exact (Finset.mem_sdiff.1 (mem_rising.1 h1)).1
  · show (vk ((e.sender : ℕ), false)).elim some G.base.S.phaseKey = some u.2
    rw [c, Sum.getRight?_eq_some_iff.1 hv]; exact h2

theorem forged_round {j : F} {b : Slice U8} {o}
    (h : o ∈ passed T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats b.val) y) (h1 : o.1.1 ∉ g.σ.exposed)
    (h2 : (o.1, o.2.1) ∉ g.signed) : Forged T Nm vk y g o.1 (.round j b) := by
  obtain ⟨a1, a2, a3⟩ := passed_verify (nats_lt b) h
  exact ⟨a2, by rw [Read, a1]; exact h1, o, h, rfl, by rw [a1]; exact a3, h2⟩

/-- A round that marks a forgery hands one in. -/
theorem forged_of (ok : Ok G) {c} (h : (mNext T Nm vk y g c).forged) : g.forged ∨ ∃ a, Forged T Nm vk y g a c := by
  unfold mNext at h
  cases c with
  | round j b =>
    simp only [moved] at h
    split at h
    · exact .inl h
    all_goals exact h.imp_right fun ⟨o, o1, o2, o3⟩ => ⟨_, forged_round o1 o2 o3⟩
  | game c => simp only [moved] at h; split at h <;> exact .inl h
  | _ => exact .inl h

theorem gotUp_fst {h : In (frame G).toCore Dig → Dig} {known m j s i x} :
    (gotUp h T known m j s i x).1 = bodyUp h x.id i (bodyOf (reading h T known m) st (proc G j) (bare m) s i x).1 := by
  unfold gotUp
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem body_ok {h : In (frame G).toCore Dig → Dig} {H : Calls} (hp : H.S.part [] = h (.part none)) {π m s i x d} :
    (bodyUp h d i (bodyOf H st π m s i x).1).step = s ∧ Parses h (bodyUp h d i (bodyOf H st π m s i x).1) := by
  have off : ∀ j, j ∉ (frame G).toCore.base.committee → j ∉ committee st := fun _ a => a
  unfold bodyOf
  cases s <;> dsimp only
  case join => split <;> exact ⟨rfl, trivial⟩
  case deal =>
    split
    · exact ⟨rfl, fun j a => (if_neg fun c => off j a (List.mem_toFinset.2 c)).trans hp⟩
    · exact ⟨rfl, trivial⟩
  case state => exact ⟨rfl, fun j a => if_neg fun c => off j a (Finset.mem_sdiff.1 c.2.1).1⟩
  case spread =>
    split
    · exact ⟨rfl, trivial⟩
    · split <;> exact ⟨rfl, fun j a => if_pos (off j a)⟩
  case gather => exact ⟨rfl, trivial⟩
  case decide =>
    split
    · exact ⟨rfl, trivial⟩
    · split <;> exact ⟨rfl, trivial⟩
  case reveal => split <;> exact ⟨rfl, trivial⟩
  case digits => cases Session.unpackF x.body (keys st * 44) <;> exact ⟨rfl, trivial⟩
  case spreadKeys =>
    split
    · exact ⟨rfl, trivial⟩
    · exact ⟨rfl, fun j a => if_pos (off j a)⟩
  case gatherKeys => exact ⟨rfl, trivial⟩
  case «show» => exact ⟨rfl, trivial⟩

theorem filter_all {α : Type} {o : Option α} {p : α → Bool} (h : ∀ a ∈ o, p a) : o.filter p = o := by
  cases o with
  | none => rfl
  | some a => exact Option.filter_eq_some_iff.2 ⟨rfl, h a rfl⟩

theorem shape_at {known m t j b} (k : Step → Ctx (τ G)) (s : Step) (i : F) :
    (∀ a ∈ (inboxAt y.2.2.1 T Nm vk known m t j b k).1 s i, a.2.1.step = s ∧ Parses y.2.2.1 a.2.1) ∧
    ∀ a ∈ (inboxAt y.2.2.1 T Nm vk known m t j b k).2 s i, a.2.step = s ∧ Parses y.2.2.1 a.2 := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 ha <;> dsimp only
  · rw [gotUp_fst]
    refine body_ok ?_
    show y.2.2.1 (partIn known m []) = _
    unfold partIn partUp
    dsimp only
    rw [if_pos (.inl rfl), if_pos rfl]
  · split <;> exact ⟨rfl, trivial⟩

/-- Each post of an exposed party counts. -/
theorem exposed_eq {σ : Scene F (τ G)} {known m t j b k s l} (hl : l ∈ σ.exposed) :
    ((host y).filtered σ (inboxAt y.2.2.1 T Nm vk known m t j b k)).1 s l = (inboxAt y.2.2.1 T Nm vk known m t j b k).1 s l ∧
    ((host y).filtered σ (inboxAt y.2.2.1 T Nm vk known m t j b k)).2 s l = (inboxAt y.2.2.1 T Nm vk known m t j b k).2 s l :=
  ⟨filter_all fun a ha => decide_eq_true ⟨((shape_at k s l).1 a ha).1, ((shape_at k s l).1 a ha).2, .inl hl⟩,
    filter_all fun a ha => decide_eq_true ⟨((shape_at k s l).2 a ha).1, ((shape_at k s l).2 a ha).2, .inl hl⟩⟩

/-- Each post of the inbox has its step and its shape. -/
theorem unfiltered_eq (ok : Ok G) (j : F) (b : Slice U8) :
    (host y).filtered (unfiltered g.σ) (inboxOf T Nm vk j (Rust.nats b.val) y g) = inboxOf T Nm vk j (Rust.nats b.val) y g :=
  Prod.ext (funext₂ fun _ _ => (exposed_eq (Finset.mem_univ _)).1) (funext₂ fun _ _ => (exposed_eq (Finset.mem_univ _)).2)

theorem filtered_eq (ok : Ok G) {j : F} {b : Slice U8} (hf : ∀ a, ¬ Forged T Nm vk y g a (.round j b))
    (hm : ¬ Meets T Nm vk j (Rust.nats b.val) y g) :
    (host y).filtered g.σ (inboxOf T Nm vk j (Rust.nats b.val) y g) = inboxOf T Nm vk j (Rust.nats b.val) y g := by
  have one : ∀ s l, ((host y).filtered g.σ (inboxOf T Nm vk j (Rust.nats b.val) y g)).1 s l =
      (inboxOf T Nm vk j (Rust.nats b.val) y g).1 s l ∧
      ((host y).filtered g.σ (inboxOf T Nm vk j (Rust.nats b.val) y g)).2 s l =
      (inboxOf T Nm vk j (Rust.nats b.val) y g).2 s l := fun s l => by
    by_cases hl : l ∈ g.σ.exposed
    · exact exposed_eq hl
    by_contra c
    refine hm (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨l, hl, ⟨s, not_and_or.1 c⟩, fun o ho e => ?_⟩))))))))
    by_contra n
    exact hf _ (forged_round ho (by rw [e]; exact hl) n)
  exact Prod.ext (funext₂ fun s l => (one s l).1) (funext₂ fun s l => (one s l).2)

theorem lasting_verify {j : F} {c u s} (h : Log.signedBy G.base.S.toCalls (lastingRing st vk) j.val c u s) :
    (sig G true).verify (vk (j, true)) (c, u) (some s) := by
  obtain ⟨x, hx, e, hv⟩ := signedBy_ring h
  obtain ⟨-, h2⟩ := mem_present.1 hx
  obtain rfl : x.1 = j := ZMod.val_injective _ e
  refine ⟨x.2, ?_, s, rfl, hv⟩
  rw [Sum.getLeft?_eq_some_iff.1 h2]; rfl

theorem signers_of (ok : Ok G) {k : Dig} {b : Slice U8} (hf : ∀ a, ¬ Forged T Nm vk y g a (.fix k b))
    (hm : ¬ ∃ l ∈ committee st, ¬ Host.Signed g.σ l (rootOf G k) ∧ ((l, true), rootMsg st T (rootOf G k) l.val) ∈ g.signed)
    (h : Proof G T vk (rootOf G k) b) :
    (host y).plan.T ≤ Finset.card {j ∈ (host y).plan.committee | Host.Signed g.σ j (rootOf G k)} := by
  have hn : st.n.val ≤ 128 := ok.2.1.2.1
  show st.t.val ≤ Finset.card {j ∈ committee st | Host.Signed g.σ j (rootOf G k)}
  obtain ⟨-, h2, h3⟩ := h
  dsimp only at h2 h3
  have rise := List.pairwise_map.1 (List.pairwise_cons.1 (List.isChain_iff_pairwise.1 h2)).2
  have one : ∀ i < st.t.val, ∃ j ∈ committee st, j.val = (Rust.nats b.val).getD (3310 * i) 0 ∧
      Host.Signed g.σ j (rootOf G k) := fun i hi => by
    have h := h3 i hi
    obtain ⟨x, hx, e, -⟩ := signedBy_ring h
    have hj : x.1 ∈ committee st := List.mem_toFinset.2 (mem_present.1 hx).1
    have r := (Batch.Proof.mem_committee' hn).1 hj
    refine ⟨x.1, hj, e, by_contra fun hs => hf (x.1, true) ⟨hj, fun c => hs (.inl c), _,
      List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, ?_, ?_, fun c => hm ⟨x.1, hj, hs, ?_⟩⟩⟩
    · dsimp only; rw [← e, cast_val]
    · rw [← e] at h ⊢
      unfold Log.idOf at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      exact lasting_verify h
    · rw [e]; exact c
  choose! f f1 f2 f3 using one
  rw [← Finset.card_range st.t.val]
  refine Finset.card_le_card_of_injOn f (fun i hi => ?_) fun i hi i' hi' e => ?_
  · have hi := Finset.mem_range.1 hi
    exact Finset.mem_filter.2 ⟨f1 i hi, f3 i hi⟩
  · have hi := Finset.mem_range.1 hi
    have hi' := Finset.mem_range.1 hi'
    have lt : ∀ a c, a < c → c < st.t.val → (Rust.nats b.val).getD (3310 * a) 0 < (Rust.nats b.val).getD (3310 * c) 0 :=
      fun a c h1 h2 => by
        have := List.pairwise_iff_getElem.1 rise a c (by simp; omega) (by simpa using h2) h1
        simpa using this
    have q := (f2 i hi).symm.trans ((congrArg ZMod.val e).trans (f2 i' hi'))
    rcases lt_trichotomy i i' with c | c | c
    · exact absurd q (lt _ _ c hi').ne
    · exact c
    · exact absurd q (lt _ _ c hi).ne'

end Refine.Seed.BatchTop.Proof.Wrap
