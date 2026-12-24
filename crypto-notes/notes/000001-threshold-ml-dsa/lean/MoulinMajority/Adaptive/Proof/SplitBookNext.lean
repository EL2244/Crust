import MoulinMajority.Adaptive.Proof.SplitBookEnds
/-! # The steps that follow a reply after the commit point -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {l : Ledger G} {F : Finset (Party G)} {s s' : State G} {I : SessionId G} {a : OnlineRun G}
  {P : PostCommit G (Option ReadyBatch)} {r : Broadcast G} {v : Party G → Vals} {f : Outgoing G OutputShares}
  {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}

theorem Ready.same (R : Ready g l F s a P) (tags : s.tags ⊆ s'.tags) (stored : s.stored ⊆ s'.stored) : Ready g l F s' a P :=
  have U : Up l F s l F s' := .refl tags stored
  R.imp_right fun ⟨nb, I, st, h1, h2, h3⟩ => ⟨nb, I, U.seat st, fun key share m => (h1 key share m).imp U.made U.moved, h2,
    fun f k e => ⟨U.waits st.no (h3 f k e).1, fun x => U.says ((h3 f k e).2 x)⟩⟩
theorem Seat.took (st : Seat l s a I) (r : Broadcast G) : Seat l s (a.took r) I :=
  letI := Bad.of (G := G) ∅
  ⟨((a.transcript.pre_cons r).rid (sid_facts st.sid).2).symm.trans st.sid, st.no, st.mem, st.one, st.make, st.hand⟩
theorem ready_fail (nb : ¬ Batch a.transcript) (st : Seat l s a I) : Ready g l F s a .fail := .inr ⟨nb, I, st, nofun, nofun, nofun⟩
/-- Each party of the echo outside F has tagged the transcript, with the listed entry. -/
def Vouched (F : Finset (Party G)) (s : State G) (a : OnlineRun G) (f : Outgoing G OutputShares) (v : Party G → Vals) : Prop :=
  ∀ h ∈ f.echo \ F, ∃ τ ∈ s.tags, τ.1 = h ∧ τ.2.1 = a.transcript ∧ ((h = a.party → f.lists) → τ.2.2 a.party = v h)

theorem ready_make (st : Seat l s a I) {ρ} (ht : I.1 = .keygen ρ) (W : Waits l F s I a f k) (V : Vouched F s a f v) :
    Ready g l F s (a.took r) (k r v) := by
  let _ := Bad.of (G := G) ∅
  have nb : ¬ Batch (a.took r).transcript := by show ¬ Batch a.transcript; simp [Batch, ← (sid_facts st.sid).1, ht]
  have mem := List.mem_of_getElem? st.no
  have sy {x} : Says l s ((a.took r).party, (a.took r).transcript, x) := ⟨I, mem, (st.took r).sid, fun _ _ _ e => (by cases ht.symm.trans e)⟩
  have len : (a.took r).transcript.past.length = a.transcript.past.length + 1 := rfl
  refine .inr ⟨nb, I, st.took r, ?_⟩
  rcases W.1 ρ ht with ⟨n, h⟩ | ⟨n, O, echo, old⟩
  · obtain ⟨f', k', e, he, O⟩ := h r v
    rw [e]
    refine ⟨nofun, nofun, fun f'' k'' x => ⟨⟨fun _ _ => .inr ⟨by omega, ?_, fun _ => ?_, fun y => by omega⟩,
      fun _ _ _ e => (by cases ht.symm.trans e)⟩, fun _ => sy⟩⟩
    · cases x
      rw [← n, show (a.took r).transcript.reply (a.transcript.past.length + 1) = r from a.transcript.reply_cons r]
      exact O
    · cases x; exact he
  have up : (a.took r).transcript.upto (l.L I + 1) = a.transcript.upto (l.L I + 1) := Transcript.upto_next n
  have rep : (a.took r).transcript.reply (l.L I + 1) = a.transcript.reply (l.L I + 1) := ((a.transcript.pre_cons r).reply (by omega)).symm
  have tagged : ∀ h ∈ I.1.parties \ F, s.Tagged h (a.transcript.upto (l.L I + 1)) := fun h hh => by
    rcases n.eq_or_lt with n | n
    · obtain ⟨τ, hτ, e, e', -⟩ := V h (echo n.symm ▸ hh)
      exact ⟨τ, hτ, e, e'.trans (Transcript.upto_self n.ge).symm⟩
    · exact old n h hh
  have O := O r v
  refine ⟨fun key share m => .inl ?_, fun b e => ?_, fun f' k' e => ⟨⟨fun _ _ => .inr ⟨by omega, ?_, fun y => by omega, fun _ => up ▸ tagged⟩,
    fun _ _ _ e => (by cases ht.symm.trans e)⟩, fun _ => sy⟩⟩
  · obtain ⟨h1, h2, h3, rfl⟩ := O.asks m
    refine ⟨I, ρ, a.transcript.upto (l.L I + 1), h1 ▸ st.no, ht, h1 ▸ h2, h3.trans (by rw [ht]; rfl), ?_,
      (a.transcript.rid_upto (by omega)).trans st.sid, by rw [Transcript.upto_size]; omega, tagged, ?_⟩
    · have := st.mem
      show a.party ∈ _
      rw [ht] at this ⊢
      simpa [Task.receivers] using this
    · show keyStored _ a.own.2 = keyStored _ (l.E I a.party)
      rw [Transcript.reply_upto _ (by omega)]
      simp only [keyStored, (st.make ρ ht).1, (st.make ρ ht).2]
  · have := e ▸ O.head (g := g)
    cases this; assumption
  · have := e ▸ O.head (g := g)
    rw [rep]
    cases this; assumption

theorem ready_hand (K : Kept l F s) (st : Seat l s a I) {S key ρ} (ht : I.1 = .reshare S key ρ) (W : Waits l F s I a f k)
    (V : Vouched F s a f v) (hv : f.spread = false → v = r.list) : Ready g l F s (a.took r) (k r v) := by
  let _ := Bad.of (G := G) ∅
  have na : ¬ Batch a.transcript := by simp [Batch, ← (sid_facts st.sid).1, ht]
  have nb : ¬ Batch (a.took r).transcript := na
  have mem := List.mem_of_getElem? st.no
  have len : (a.took r).transcript.past.length = a.transcript.past.length + 1 := rfl
  have old : I.1.parties = S := by rw [ht]; rfl
  have new : I.1.receivers = G.members ρ := by rw [ht]; rfl
  have apart : Disjoint S (G.members ρ) := old ▸ new ▸ disjoint_old_new (K.sessions.2 _ I st.no).1
  have same {S' key' ρ'} (e : I.1 = .reshare S' key' ρ') : S' = S ∧ key' = key ∧ ρ' = ρ := by cases ht.symm.trans e; exact ⟨rfl, rfl, rfl⟩
  have said {τ : Tag G} (hτ : τ ∈ s.tags) (e : τ.2.1 = a.transcript) := by
    have := (K.tags τ hτ (e ▸ na)).1
    exact this.imp fun J x => (Option.some.inj ((e ▸ x.2.1 : a.transcript.sid = some J).symm.trans st.sid) ▸ x.2.2 : ∀ S key ρ, I.1 = _ → _) S key ρ ht
  have last : (a.took r).transcript.reply (a.transcript.past.length + 1) = r := a.transcript.reply_cons r
  have rep {n} (h : n ≤ a.transcript.past.length) (h1 : 1 ≤ n) : (a.took r).transcript.reply n = a.transcript.reply n :=
    ((a.transcript.pre_cons r).reply (by omega)).symm
  have go {f' k'} (W : ∀ S' key' ρ', I.1 = .reshare S' key' ρ' → _) : Waits l F s I (a.took r) f' k' := ⟨fun _ e => (by cases ht.symm.trans e), W⟩
  rcases W.2 S key ρ ht with ⟨n, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, c, coin, rfl, rfl⟩ | ⟨n, key', rfl⟩
  · refine .inr ⟨nb, I, st.took r, ?_⟩
    beta_reduce
    rw [coin_form]
    refine ⟨nofun, nofun, fun f' k' e => ?_⟩
    cases e
    refine ⟨go fun _ _ _ e => ?_, fun he => ⟨I, mem, (st.took r).sid, fun _ _ _ _ => ⟨fun _ => ?_, fun y => absurd (len.symm.trans y) (by omega)⟩⟩⟩
    · obtain ⟨rfl, rfl, rfl⟩ := same e
      exact .inr (.inl ⟨by omega, rfl, by rw [show 4 = a.transcript.past.length + 1 by omega, last]; rfl⟩)
    · change a.party ∈ I.1.parties at he
      exact funext fun _ => (if_pos he).trans ((st.hand S key ρ ht).1 (old ▸ he)).1
  · rcases fitThen_eq (s := I.1.parties) (f := I.1.f) (l := v) fun c => noPool (handRows I.1 a.party key ρ a.own.1 (a.transcript.reply 4).sum
      (ResharingField.wide (c 0))) with e | ⟨c, hc, e⟩
    · exact (show coinNext _ _ _ _ _ _ r v = _ from e) ▸ ready_fail nb (st.took r)
    refine .inr ⟨nb, I, st.took r, ?_⟩
    rw [show coinNext _ _ _ _ _ _ r v = _ from e, rows_form]
    refine ⟨nofun, nofun, fun f' k' e => ?_⟩
    cases e
    have fits : fit G.point S I.1.f ((a.took r).transcript.reply 5).list = some c := by
      rw [show 5 = a.transcript.past.length + 1 by omega, last, ← hv rfl, ← old]; exact hc
    refine ⟨go fun _ _ _ e => ?_, fun he => ⟨I, mem, (st.took r).sid, fun _ _ _ e => ⟨fun y => absurd (len.symm.trans y) (by omega), fun _ => ?_⟩⟩⟩
    · obtain ⟨rfl, rfl, rfl⟩ := same e
      refine .inr (.inr (.inl ⟨by omega, c, ⟨fits, fun h hh => ?_⟩, rfl, by rw [rep (by omega) (by omega)]; rfl⟩))
      obtain ⟨τ, hτ, rfl, e', x⟩ := V h (show h ∈ I.1.parties \ F from old ▸ hh)
      refine ⟨⟨τ, hτ, rfl, e'.trans ((Transcript.upto_next n.ge).trans (Transcript.upto_self n.le)).symm⟩, ?_⟩
      obtain ⟨_, y, -⟩ := said hτ e'
      rw [← fit_spec hc _ (old ▸ (mem_sdiff.1 hh).1), ← x fun z => decide_eq_true (z ▸ old ▸ (mem_sdiff.1 hh).1), y (e' ▸ n)]
    · obtain ⟨rfl, rfl, rfl⟩ := same e
      refine ⟨c, handHeld I.1 a.party a.own.2, fits, funext fun _ => if_pos he, fun x => ?_, fun x => ?_⟩
      · obtain ⟨-, h2, h3⟩ := (st.hand _ _ _ ht).1 x
        exact ⟨_, h3, by rw [handHeld, if_pos (old ▸ x), h2]; rfl⟩
      · exact (if_neg (old ▸ x)).trans ((st.hand _ _ _ ht).2 x)
  · unfold rowsNext
    split_ifs with hr
    swap
    · exact ready_fail nb (st.took r)
    rcases fitThen_eq (s := I.1.parties) (f := I.1.f) (l := v) _ with e | ⟨x, hx, e⟩ <;> rw [e]
    · exact ready_fail nb (st.took r)
    rcases fitThen_eq (s := I.1.receivers) (f := G.f ρ) (l := v) _ with e | ⟨y, hy, e⟩ <;> rw [e]
    · exact ready_fail nb (st.took r)
    split_ifs with test
    swap
    · exact ready_fail nb (st.took r)
    refine .inr ⟨nb, I, st.took r, ?_⟩
    rw [storing_form]
    refine ⟨fun key' share m => .inr ?_, nofun, fun f' k' e => ?_⟩
    swap
    · cases e
      exact ⟨go fun _ _ _ _ => .inr (.inr (.inr ⟨by omega, _, rfl⟩)),
        fun _ => ⟨I, mem, (st.took r).sid, fun _ _ _ _ => ⟨fun y => absurd (len.symm.trans y) (by omega), fun y => absurd (len.symm.trans y) (by omega)⟩⟩⟩
    obtain ⟨rfl, rfl⟩ : key' = _ ∧ share = _ := by simpa [PartySteps.asks] using m
    have out : a.party ∉ S := disjoint_right.1 apart (new ▸ hr)
    have rows {i} (hi : i ∈ I.1.parties ∪ I.1.receivers) (hF : i ∉ F) : ∃ u, v i = ResharingField.fitSum (2944, 1280) (ResharingField.wide (c 0)) u ∧
        (i ∈ S → ∃ w, (i, key, w) ∈ s.stored ∧ u = cat (2944, 1280) w (l.E I i .blind)) ∧ (i ∉ S → u = l.E I i .keyMask) := by
      obtain ⟨τ, hτ, rfl, e', z⟩ := V i (mem_sdiff.2 ⟨hi, hF⟩)
      obtain ⟨_, -, y⟩ := said hτ e'
      obtain ⟨c', u, h1, h2, h3⟩ := y (e' ▸ n)
      obtain rfl : c' = c := Option.some.inj (h1.symm.trans (e' ▸ coin.1))
      exact ⟨u, by rw [← z fun w => decide_eq_true (w ▸ hi), h2], h3⟩
    have four : (a.transcript.upto 4).reply 4 = a.transcript.reply 4 := Transcript.reply_upto _ (by omega)
    refine ⟨I, S, key, ρ, a.transcript.upto 4, st.no, ht, rfl, new ▸ hr, (a.transcript.rid_upto (by omega)).trans st.sid,
      by rw [Transcript.upto_size]; omega, fun h hh => (coin.2 h hh).1, ?_, c, x, y, fun i hi => ⟨(coin.2 i hi).2, ?_⟩, fun i hi => ?_, four ▸ test⟩
    · show handShare _ a.own.2 = handShare _ (l.E I a.party)
      rw [four, handShare, handShare, (st.hand S key ρ ht).2 out]
    · have m := mem_sdiff.1 hi
      obtain ⟨u, h1, h2, -⟩ := rows (mem_union_left _ (old ▸ m.1)) m.2
      obtain ⟨w, h3, rfl⟩ := h2 m.1
      exact ⟨w, h3, h1.symm.trans (fit_spec hx i (old ▸ m.1))⟩
    · have m := mem_sdiff.1 hi
      obtain ⟨u, h1, -, h2⟩ := rows (mem_union_right _ (new ▸ m.1)) m.2
      obtain rfl := h2 (disjoint_right.1 apart m.1)
      exact h1.symm.trans (fit_spec hy i (new ▸ m.1))
  · refine .inr ⟨nb, I, st.took r, fun _ _ m => ?_, fun b e => ?_, nofun⟩
    · exact ((only_report (Q := fun _ _ => False) key').asks m).elim
    · cases e; rfl

theorem Kept.ready (K : Kept l F s) (ha : a ∈ s.runs) {p}
    (h : @Run.take (Bad.of F) G _ _ _ _ _ a s.tags (fun _ => False) r p = some (.inr P)) : Ready g l F s (a.took r) P := by
  obtain ⟨k, f, b, v, hk, hl, hv, rfl, own, rest⟩ := take_spec h
  rcases K.runs a ha with ⟨x, y⟩ | ⟨nb, I, st, -, w⟩
  · exact .inl ⟨x, y k hk r v⟩
  obtain ⟨f', hl', tag, W⟩ := w k hk
  cases hl.symm.trans hl'
  have V : Vouched F s a f v := fun i hi => by
    by_cases e : i = a.party
    · subst e; exact ⟨_, tag (mem_sdiff.1 hi).1, rfl, rfl, fun x => (own (x rfl)).symm⟩
    · obtain ⟨τ, hτ, h1, h2, h3⟩ := rest i hi e
      exact ⟨τ, hτ, h1, h2, fun _ => h3⟩
  rcases ht : I.1 with ρ | ⟨S, key, n⟩ | ⟨S, key, ρ⟩
  · exact ready_make st ht W V
  · exact absurd (by simp [Batch, ← (sid_facts st.sid).1, ht]) nb
  · exact ready_hand K st ht W V hv
end MoulinMajority.Adaptive.Apart
