import Gyre.Records.Quantum.Proof.FollowGift
/-! # A win of game 3 is a win of the late game -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

theorem line_fit {a : Late.Line (kinds p π)} (h : a.Fit) : a.com.Fit := by
  cases a
  exacts [h, h.2]
theorem filterMap_rel {A B C : Type} {R : A → B → Prop} {l : List A} {l' : List B} (h : List.Forall₂ R l l') {f : A → Option C} {g : B → Option C}
    (e : ∀ a b, R a b → g b = f a) : l'.filterMap g = l.filterMap f := by
  induction h with
  | nil => rfl
  | cons r _ ih => rw [List.filterMap_cons, List.filterMap_cons, ih, e _ _ r]
theorem born_eq {L : List (Proc p π)} {s : State p π} {t : Late.State (kinds p π)} (h : List.Forall₂ (Marked L) s.first t.first) :
    t.born = s.born := by
  unfold Late.State.born State.born
  congr 1
  · exact congrArg (@instBEqOfDecidableEq _) (Subsingleton.elim _ _)
  · refine filterMap_rel (List.rel_reverse h) fun a b r => ?_
    obtain ⟨x, -, -, e, e'⟩ := r.job
    rw [e, e', r.sid]
    unfold job'; cases x.duty.job <;> rfl
/-- An excuse of the late game, with its set of members. -/
theorem excused_set {κ : Late.Kinds p} {s : Late.State κ} {root m} (h : s.Excused root m) : ∃ c a w B V, ∃ (line : Late.Line κ) (G : Finset (Party p)),
    line.root = root ∧ line.Fit ∧ line.com.Ok ∧ line.com.T ≤ #(p.C ∩ line.com.members) + #G ∧ ∀ j ∈ G, ∃ x ∈ s.procs, x.party = j ∧
      x.job = .sign c a w B ∧ x.line = some line ∧ ∃ rest, (Late.Claim.vouch V, rest ++ [.message m]) ∈ x.said := by
  obtain ⟨c, a, w, B, sid, V, line, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨c, a, w, B, V, line, _, h₁, h₂, h₃, h₄, fun j hj => ?_⟩
  obtain ⟨x, hx, e₁, e₂, e₃, -, e₄⟩ := (mem_filter.1 hj).2
  exact ⟨x, hx, e₁, e₂, e₃, e₄⟩
theorem count_eq {L : List (Proc p π)} {l : List Mark} {l' : List (Late.Mark (kinds p π))} (h : List.Forall₂ (Marked L) l l') :
    l'.map (·.count) = l.map (·.count) := by
  induction h with
  | nil => rfl
  | cons r _ ih => rw [List.map_cons, List.map_cons, ih, r.count]
theorem job'_sign {d : Duty p π} {c a w B} (h : job' d = .sign c a w B) : d.job = .sign a w B ∧ c = (d.who, none, 0) := by
  unfold job' at h
  cases e : d.job <;> rw [e] at h <;> cases h
  exact ⟨rfl, rfl⟩
variable [Inhabited π.kem.EK] {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {enc : Use × Digest → Bytes}
  {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
/-- A process of the late game that vouched for a message in a signing stands for a process of game 3 that holds the share and
has the approval. -/
theorem vouched (S : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2) (R : Rel T z ω u v) {y c a w B line V rest msg} (hy : y ∈ v.2.procs)
    (hj : y.job = .sign c a w B) (hl : y.line = some line) (hs : (Late.Claim.vouch V, rest ++ [.message msg]) ∈ y.said) :
    let d := T.hash (.record (T.hash (.purpose c.1.label c.1.origin c.1.parent c.1.f c.1.T c.1.ids)) c.1.links)
    y.party ∈ c.1.com.members ∧ line.com = c.1.com ∧
      (∃ k ∈ u.1.state.disk, k.1.root = line.root.name ∧ (k.1.fit ↔ line.Fit) ∧ k.1.record = c.1 ∧ k.1.committee = d ∧ (k.1.rho, k.1.t) = line.key) ∧
      ((y.party, d, line.key, msg) ∈ u.1.state.approved ∨
        c.1.com.T ≤ #(p.C ∩ c.1.com.members) + #{j ∈ c.1.com.members | (j, d, line.key, msg) ∈ u.1.state.approved}) := by
  intro d
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hy
  obtain ⟨x, hx⟩ : ∃ x, u.1.state.procs[n]? = some x := by
    have := (List.getElem?_eq_some_iff.1 hn).1; rw [R.length] at this; exact ⟨_, List.getElem?_eq_getElem this⟩
  obtain ⟨y', hy', tw⟩ := R.procs n x hx
  cases hn.symm.trans hy'
  obtain ⟨ej, rfl⟩ := job'_sign (tw.job.symm.trans hj)
  have F := S.procs n x hx
  have ed : x.duty.committee = d := by
    have e₁ := S.log _ F.task.who.purpose
    have e₂ := S.log _ F.task.who.record
    dsimp only at e₁ e₂
    rw [e₂, e₁]
  have ek : line.key = (x.duty.key.1, x.duty.key.2.1) := by
    have := tw.named
    unfold Late.Face.named keyOf at this
    rw [hl, ej] at this
    exact Option.some.inj this
  obtain ⟨k', -, e₁, e₂, e₃, e₄⟩ := tw.line a (by rw [hj]; rfl)
  cases hl.symm.trans e₁
  have hrest := tw.views _ hs
  obtain ⟨V₀, hV₀, hm⟩ : ∃ V₀ ∈ x.seen, .message msg ∈ V₀.rest := by
    cases hse : y.seen with
    | none => rw [hse] at hrest; simp at hrest
    | some W₀ =>
      have := tw.seen; rw [hse] at this
      obtain ⟨V₀, hV₀, e⟩ := Option.map_eq_some_iff.1 this.symm
      refine ⟨V₀, hV₀, ?_⟩
      simp only [Prod.mk.injEq] at e
      rw [e.2.1]; rw [hse] at hrest
      exact hrest.subset (List.mem_append_right _ (List.mem_singleton_self _))
  have hh := F.share
  rw [ej] at hh
  refine ⟨tw.party ▸ F.member, e₂, ⟨_, List.mem_of_find?_eq_some hh, e₃.symm, e₄.symm, rfl, ed, ek.symm⟩, ?_⟩
  rw [tw.party, ek, ← ed]
  exact R.backed x (List.mem_of_getElem? hx) V₀ hV₀ _ hm (by rw [ej]; nofun)
/-- The share that game 3 has noted for an honest newcomer is the slice of the vector that the late game keeps. -/
theorem released_gift (S : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2) (R : Rel T z ω u v) (hν : Function.Injective ω.2) (hc : ¬ Clash u.2)
    {x sid V} (hx : x ∈ u.1.state.procs) (h : Released u.2 x sid V) : ∃ w, v.2.gift x.party sid V = some w ∧
      ∀ j ∈ x.duty.next.com.members, j ∉ p.C → ∀ ct, Links z ct (x.duty.next.keys j) → ∀ k : Fin (5 * 256),
        u.1.gifts (sid, x.num x.party) (num x.duty.next.com j) ct k = (slice w j).getD k 0 := by
  obtain ⟨e, ⟨a, cs, job⟩, -, k₀, e₀, d, hd, s₁, s₂⟩ := h
  have D : Dealer u.1.state sid x.party x := ⟨hx, rfl, e⟩
  obtain ⟨n, hn, F⟩ := S.fine hx
  obtain ⟨b, hb, rfl⟩ := D.batch
  obtain ⟨y, hy, tw⟩ := R.procs n x hn
  obtain ⟨a', ha', b', hb', sy⟩ := forall₂_left tw.said hd
  cases hb.symm.trans hb'
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (tw.gave _ job b hb V e₀
    (List.mem_map.2 ⟨a', ha', says_shares (List.Subset.refl _) hc s₂ s₁ sy⟩))
  refine ⟨w, hw, fun j hj hC ct lk k => ?_⟩
  obtain ⟨⟨o, w'⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 hw
  obtain rfl : o = (x.party, b.sid, V) := by simpa using List.find?_some hf
  obtain ⟨x', dl, -, -, noted⟩ := R.gifts _ (List.mem_of_find?_eq_some hf)
  cases S.dealer_eq (apart_of hν) hc dl D
  have ok : x.duty.next.com.Ok := by
    have := F.task.job; rw [job] at this; obtain ⟨⟨_, _, -, q⟩, -⟩ := this; exact q.ok
  rw [show u.1.gifts _ = _ from noted, sent_member ok w' hj ct k, if_pos ⟨hC, lk⟩]
/-- Noted shares that disagree in game 3 are slices of vectors that disagree in the late game. -/
theorem split_disagree (S : Sound T z (nth ω.2) ((3 : Stage) = 3) enc u.1 u.2) (R : Rel T z ω u v) (hν : Function.Injective ω.2) (hc : ¬ Clash u.2)
    (h : Split z u.1 u.2) : v.2.Disagree := by
  obtain ⟨sid, V, c, j, fit, hC, no⟩ := h
  obtain ⟨x, hx, rel, rfl⟩ : ∃ x ∈ u.1.state.procs, Released u.2 x sid V ∧ x.duty.who.com = c := by_contra fun q =>
    no ⟨0, fun _ => ⟨c.cut_zero, fun x hx r e => (q ⟨x, hx, r, e⟩).elim⟩⟩
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
  obtain ⟨y, hy, tw⟩ := R.procs n x hn
  obtain ⟨a, cs, job⟩ := rel.2.1
  refine ⟨y, List.mem_of_getElem? hy, (x.duty.who, some x.duty.next, cs), a, sid, V, j, by rw [tw.job, job', job], tw.com ▸ fit,
    by rw [tw.batch, Option.map_map]; exact rel.1, fun ⟨P, hP⟩ => no ⟨P, fun k => ?_⟩⟩
  rw [tw.com] at hP
  refine ⟨(hP k).1, fun x' hx' r _ hj ct lk => ?_⟩
  obtain ⟨w, hw, q⟩ := released_gift S R hν hc hx' r
  rw [q j hj hC ct lk k]
  exact (hP k).2 _ w hw
omit [Inhabited π.kem.EK] in
theorem ends : Step.Ends := by
  intro p π _ T z ω enc mat Γ _ H E _ _ hν NG N y u v S R W
  obtain ⟨hc, W⟩ := W
  split at W
  · exact absurd W (by decide)
  refine W.imp (fun ⟨k, hk, hv, hf, hp, hx, hb, hn⟩ => ?_) (split_disagree S R hν hc)
  obtain ⟨k', hk', r⟩ : ∃ k' ∈ v.2.disk.find? (·.line.name = y.1), Paired k k' := by
    rcases forall₂_find (q := fun k => k.1.name = y.1) (q' := fun k => k.line.name = y.1) R.disk (fun _ _ r => by rw [r.name]) with
      e | ⟨k₁, k', e₁, e₂, r⟩
    · cases (Option.mem_def.1 hk).symm.trans e.1
    · cases (Option.mem_def.1 hk).symm.trans e₁; exact ⟨k', e₂, r⟩
  refine ⟨k', hk', by rw [r.key]; exact hv, r.fit.2 hf, fun a' ha' c a hj old ho er fit => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a₀, ha₀, m⟩ := forall₂_right R.first ha'
    obtain ⟨e, q⟩ := m.breaks c a old hj ho
    by_contra nf
    exact hp a₀ ha₀ (by rw [← e, er, r.root]) (q fit nf)
  · intro ex
    obtain ⟨c, a, w, B, V, line, G, er, fit, ok, h, hG⟩ := excused_set ex
    obtain ⟨j₀, hj₀⟩ : G.Nonempty := by
      have := line_fit fit
      have := ok.2.1
      unfold Committee.Fit at *
      exact card_pos.1 (by omega)
    obtain ⟨x₀, hx₀, -, e₁, e₂, rest₀, e₃⟩ := hG j₀ hj₀
    obtain ⟨-, ec, ⟨k₂, hk₂, f₁, f₂, f₃, f₄, f₅⟩, -⟩ := vouched S R hx₀ e₁ e₂ e₃
    refine hx ⟨k₂, hk₂, by rw [f₁, er, r.root], f₂.2 fit, ?_⟩
    rw [f₃, f₄, f₅]
    by_contra no
    refine no ((ec ▸ h).trans (Nat.add_le_add_left (card_le_card fun j hj => ?_) _))
    obtain ⟨x, hx, rfl, a₁, a₂, rest, a₃⟩ := hG j hj
    obtain ⟨b₁, -, -, b₂⟩ := vouched S R hx a₁ a₂ a₃
    exact mem_filter.2 ⟨b₁, b₂.resolve_right no⟩
  · rw [born_eq R.first]; exact hb
  · rw [count_eq R.first]; exact hn
end Gyre.Records.Typed.Lifted
