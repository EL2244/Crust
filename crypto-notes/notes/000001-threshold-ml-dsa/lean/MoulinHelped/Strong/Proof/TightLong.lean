import MoulinHelped.Strong.Statement
import MoulinHelped.Proof.Simulation.All
/-! # The link for moves outside four-round phases, when releases wait for the fourth round -/
open Moulin.Proof.Box
noncomputable section
namespace MoulinHelped.Strong.Tight
open MoulinMajority (Vals)
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup}

section
variable (g : Oracles) (w : World G) (s : State G) (C : Crowd G) (key : KeyInfo)
structure Noted (γ : Gap G) (l : List KeyState) (d : Transcript G) : Prop where
  same : C.at d < 6 → γ.notes.lookup d = s.fast.notes.lookup d
  true : ∀ v ∈ s.fast.notes.lookup d, (C.at d = 3 → v = C.w g d key) ∧ (C.at d = 4 → ∀ τ ∈ C.live' g d key,
    gvOf (C.live' g d key) v τ = some (testShare C.t (C.pool g key).maskedKey ((C.c' g d key τ).getD 0) τ C.tot))
  done : s.Done d → (s.fast.notes.lookup d).isSome ∧ (C.at d = 3 → ∀ τ ∈ C.ts d, AtLevel C key τ l 1) ∧
    (C.at d = 4 → ∀ τ ∈ C.live' g d key, AtLevel C key τ l 2) ∧ True
structure Sided (cs : List (Crowd G)) (γ : Gap G) (l : List KeyState) : Prop where
  extra : s.fast.extra = 0 ∧ ∀ no, cs.length ≤ no → γ.extra no = 0
  noted : ∀ C ∈ cs, ∀ S key K, C.t = .batch S key K → ∀ d, C.Under d → Noted g s C key γ l d
  known : ∀ d ∈ (s.fast.notes ++ γ.notes).map (·.1) ++ s.fast.marks.map (·.1.2), ∃ C ∈ cs, C.Under d
  drawn : γ.drawn.map (·.1) = s.fast.drawn.map (·.1) ∧ ∀ x ∈ s.fast.drawn, x.1.2 ≠ 0 → x.1.1 < cs.length
  base : ∀ of, ∀ v ∈ s.fast.drawn.lookup (of, 0), of < l.length ∧ γ.drawn.lookup (of, 0) = some (v - boxKey l of)
structure Paired (ds : List (Due G)) (q p : Passed' G) (γ : Gap G) (l : List KeyState) : Prop where
  well : Well w g s ds
  joined : Joined g w s ds p γ l
  sided : Sided g s (w.crowds ds) γ l
  mirrors : Mirrors w s ds q
def Covers {β : Type} (ds : List (Due G)) (p : Passed' G) (x : PMF (β × State G)) (y : PMF ((β × State G) × List KeyState)) : Prop :=
  ∀ (F : β × State G → ℝ≥0∞) (F' : (β × State G) × List KeyState → ℝ≥0∞), (∀ r s γ l, (r, s) ∈ x.support → Joined g w s ds p γ l →
    Sided g s (w.crowds ds) γ l → F (r, s) ≤ F' ((r, s.less γ l), l)) → avg x F ≤ avg y F'
end
def Bumps : Prop := ∀ (G : Setup) g (w : World G) s ds q p γ l C (a b : OnlineRun G) r f k n, G.Ok → Paired g w s ds q p γ l →
  (w.crowds ds)[C.no]? = some C → b ∈ s.runs → b.own.1 = C.no → a = b.took r → s.Reached C a.party a.transcript →
  (C.flow g a.party a.transcript).head g = .send f k → f.step = .tag n C.keyNo (C.record a.transcript) (C.sums a.transcript) → n ≠ 2 → ¬ s.Drawn C.no n →
  ∀ (F F' : State G → ℝ≥0∞), (∀ s' p₀ γ', s' ∈ (fixed g (retagging a f.step s)).support →
    Paired g { w with committed := p₀ } s' ds q p γ' l → F s' ≤ F' (s'.less γ' l)) →
    avg (fixed g (retagging a f.step s)) F ≤ avg (fixed g (retagging (a.less γ) f.step (s.less γ l))) F'
section
variable {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState}
  {C : Crowd G} {i j : Party G} {d : Transcript G} {c : ℕ} {β : Type} {a : OnlineRun G}
theorem Sided.rise {cs : List (Crowd G)} {l' : List KeyState} {γ' : Gap G} (Y : Sided g s cs γ l) (e : s'.fast = s.fast)
    (r : Rises (G := G) l l') (e' : γ'.extra = γ.extra ∧ γ'.notes = γ.notes ∧ γ'.drawn = γ.drawn) : Sided g s' cs γ' l' := by
  obtain ⟨e1, e2, e3⟩ := e'
  refine ⟨by rw [e, e1]; exact Y.extra, fun C hC S key K ht d u => ?_, by rw [e, e2]; exact Y.known, by rw [e, e3]; exact Y.drawn,
    by rw [e, e3, r.1]; exact fun of v hv => r.2.1 of ▸ Y.base of v hv⟩
  have N := Y.noted C hC S key K ht d u
  refine ⟨by rw [e, e2]; exact N.same, by rw [e]; exact N.true, fun dn => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := N.done fun j hj => by have := dn j hj; unfold State.Marked at this ⊢; rwa [e] at this
  exact ⟨e ▸ h0, fun a τ b => r.2.2 _ _ _ _ (h1 a τ b), fun a τ b => r.2.2 _ _ _ _ (h2 a τ b), h3⟩
theorem Sided.drawn_iff {cs} (Y : Sided g s cs γ l) (no k : ℕ) : (s.less γ l).Drawn no k ↔ s.Drawn no k := by
  have h (x : List ((ℕ × ℕ) × Vals)) : (x.lookup (no, k)).isSome ↔ (no, k) ∈ x.map (·.1) := by
    simp only [List.lookup_isSome_iff, List.mem_map, beq_iff_eq, eq_comm (a := (no, k))]
  exact (h _).trans (Y.drawn.1 ▸ (h _).symm)
theorem Sided.first {l' : List KeyState} {cs : List (Crowd G)} (Y : Sided g s cs γ l) (m : Grown l l') (hG : G.Ok) (ok : C.t.Ok)
    (far : ∀ C' ∈ cs, ∀ d, C'.Under d → ¬ C.Under d) (n : ℕ) (γ₀) : Sided g s (cs ++ [C]) (γ.set n γ₀) l' := by
  refine ⟨⟨Y.extra.1, fun no h => Y.extra.2 no (by simp at h; omega)⟩, fun C' hC S key K ht d u => ?_,
    fun d hd => (Y.known d hd).imp fun _ h => ⟨List.mem_append_left _ h.1, h.2⟩,
    ⟨Y.drawn.1, fun x hx h => by have := Y.drawn.2 x hx h; simp; omega⟩, fun of v hv => ?_⟩
  · rcases List.mem_append.1 hC with hC | hC
    · have N := Y.noted C' hC S key K ht d u
      refine ⟨N.same, N.true, fun dn => ?_⟩
      obtain ⟨h0, h1, h2, h3⟩ := N.done dn
      exact ⟨h0, fun a τ b => m.atLevel (h1 a τ b), fun a τ b => m.atLevel (h2 a τ b), h3⟩
    · obtain rfl := List.mem_singleton.1 hC
      have no (x : List (Transcript G × Vals)) (h : x ⊆ s.fast.notes ++ γ.notes) : x.lookup d = none := by
        rcases e : x.lookup d with _ | v
        · rfl
        · obtain ⟨C', h1, h2⟩ := Y.known d (List.mem_append_left _ (List.mem_map.2 ⟨(d, v), h (pair_of_lookup e), rfl⟩))
          exact (far C' h1 d h2 u).elim
      have n1 := no _ (List.subset_append_left ..)
      refine ⟨fun _ => (no _ (List.subset_append_right ..)).trans n1.symm, by rw [n1]; nofun, fun dn => ?_⟩
      obtain ⟨j, hj⟩ := (keepers_card hG ok (by rw [ht])).2.2.2
      obtain ⟨y, hy, e⟩ := List.mem_map.1 (dn j (u.t ▸ hj))
      obtain ⟨C', h1, h2⟩ := Y.known d (List.mem_append_right _ (List.mem_map.2 ⟨y, hy, congrArg Prod.snd e⟩))
      exact (far C' h1 d h2 u).elim
  · obtain ⟨h1, h2⟩ := Y.base of v hv
    obtain ⟨k', e, -⟩ := m _ _ (List.getElem?_eq_getElem h1)
    exact ⟨(List.getElem?_eq_some_iff.1 e).1, m.boxKey h1 ▸ h2⟩
theorem settle_link (quiet : Says) (stores : Stores) (befores : Befores) (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l)
    (Y : Sided g s (w.crowds ds) γ l) (hC : (w.crowds ds)[C.no]? = some C) {s₀ : State G} (ha : s₀.runs[c]? = some a)
    (hn : a.own.1 = C.no) (re : s.Reached C a.party a.transcript) (en : C.t.receivers ≠ ∅ → w.Entered C.base a.party) (tags : s₀.tags = s.tags)
    (side : s₀.fast = s.fast) (gr : s.Later s₀)
    (owns : s₀.runs.map (fun b => (b.party, b.own)) = s.runs.map (fun b => (b.party, b.own)) ∨ C.at a.transcript < 4)
    (last : 4 ≤ C.at a.transcript → ∃ b ∈ s.runs, b.party = a.party ∧ b.own.1 = C.no ∧ ∃ r, a.transcript = ⟨b.transcript.task, r :: b.transcript.past⟩)
    (timed : ∀ f k, (C.flow g a.party a.transcript).head g = .send f k → Timed s C a.party a.transcript)
    (kept : ¬ ∃ p, a.result = some (some p)) (own : C.at a.transcript < 3 → ¬ s.Termed C.no a.party ∧ ∃ u, a.own.2 = C.E a.party + Pi.single .wideMask u) :
    let y := s₀.ends g c a (C.flow g a.party a.transcript)
    ∃ γ' l', onBox G g (State.settle Sim.hooks c (C.flow g a.party a.transcript) (s₀.less γ l)) l = PMF.pure ((y.1, y.2.less γ' l'), l') ∧
      Joined g w y.2 ds p γ' l' ∧ Sided g y.2 (w.crowds ds) γ' l' := by
  intro y
  set P := C.flow g a.party a.transcript with hP
  have called : (s₀.less γ l).called g (a.less γ) P = (s₀.called g a P).less γ l :=
    less_foldl _ _ fun key share m => by
      have := stores G g w s ds p γ l C a.party a.transcript hG W J hC re en key share a.own.2 m
      rwa [← hn] at this
  have t1 : (s₀.called g a P).tags = s.tags := (foldl_did_tags _ _).1.trans tags
  have s1 : (s₀.called g a P).fast = s.fast := (foldl_did_side _ _).trans side
  have g1 : s.Later (s₀.called g a P) := gr.trans (grows_called P)
  have r1 : (s₀.called g a P).runs = s₀.runs := called_runs ..
  rw [onBox_settle g l P _ (less_get ha)]
  cases hh : P.head g with
  | send f k =>
    have tm := timed f k hh
    obtain ⟨γ', l', hb, J', tk, ri, e'⟩ : ∃ γ' l', onBox G g (Sim.before (a.less γ) f.step ((s₀.called g a P).less γ l)) l =
        PMF.pure ((s₀.called g a P).less γ' l', l') ∧ Joined g w s ds p γ' l' ∧ Taken g C l' a.transcript ∧ Rises (G := G) l l' ∧
        γ'.extra = γ.extra ∧ γ'.notes = γ.notes ∧ γ'.drawn = γ.drawn := by
      by_cases hb : C.t matches .batch ..
      · obtain ⟨f', l', h1, h2, h3, h4⟩ := befores G g w s ds p γ l C a.party a.transcript hG W J hC re en (s₀.called g a P) (a.less γ) f k hb
          hh rfl hn (by rwa [r1]) last
        exact ⟨_, l', h1, h2, h3, h4, rfl, rfl, rfl⟩
      · refine ⟨γ, l, ?_, J, fun S key K ht => absurd (by rw [ht]) hb, .refl, rfl, rfl, rfl⟩
        rw [before_other (a := a.less γ) (by rwa [show (a.less γ).transcript.task = C.t from re.under.t]) _ fun n of x z e =>
          (calm_of_timed tm f k hh n of x z e).imp_right fun h => hn ▸ (Y.drawn_iff _ _).2 h]
        rfl
    have body := quiet G g w s ds p γ' l' C a.party a.transcript hG W J' hC re en trivial tk tm f k a.own.2
      (fun h0 => (own (by omega)).2) hh
    have hy : y = (s₀.called g a P).sends c a f k := by simp only [y, State.ends, ← hP, hh]
    refine ⟨γ', l', ?_, ?_, hy ▸ Y.rise s1 ri e'⟩
    · dsimp only
      rw [called, hb, PMF.pure_map, less_get (r1 ▸ ha), Option.getD_some, less_sends (by rw [← hn] at body; exact body), hy]
    · rw [hy]
      refine J'.grow (g1.trans ⟨keeps_set (s := s₀.called g a P) (c := c) (a := a) (r1 ▸ ha) rfl rfl id, fun τ m => ?_, fun _ m => m,
        fun _ _ m => m, rfl⟩) fun C' hC' j d hj u => ?_
      · show τ ∈ if _ then _ else _
        split_ifs
        exacts [List.mem_cons_of_mem _ m, m]
      · obtain ⟨τ, m, rfl, rfl⟩ := hj
        change τ ∈ if _ then _ else _ at m
        rw [t1] at m
        split_ifs at m
        · rcases List.mem_cons.1 m with rfl | m
          · obtain ⟨-, rfl⟩ := W.tidy.crowd_eq (crowd_at hC') hC u re.under
            exact .inr ⟨tk, tm⟩
          · exact .inl ⟨τ, m, rfl, rfl⟩
        · exact .inl ⟨τ, m, rfl, rfl⟩
  | done b =>
    have hy : y = (a.deposit b, { s₀.called g a P with runs := (s₀.called g a P).runs.modify c (·.ready b) }) := by
      simp only [y, State.ends, ← hP, hh]
    have ready : (a.less γ).ready b = (a.ready b).less γ ∧ (a.less γ).deposit b = a.deposit b := ready_less J hC hn re hh own
    refine ⟨γ, l, ?_, ?_, hy ▸ Y.rise s1 .refl ⟨rfl, rfl, rfl⟩⟩
    · simp only [State.ends, hh, called, hy, less_modify (r1 ▸ ha) ready.1, ready.2]; rfl
    · rw [hy]
      refine J.grow (g1.trans ⟨fun b' hb => ?_, fun _ m => m, fun _ m => m, fun _ _ m => m, rfl⟩)
        fun _ _ j d hj _ => .inl (State.Tagged.more hj (t1 ▸ fun _ m => m))
      obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 hb
      refine ⟨if c = n then b'.ready b else b', List.mem_of_getElem? (i := n) ?_, ?_⟩
      · show ((s₀.called g a P).runs.modify _ _)[n]? = _
        rw [List.getElem?_modify, hn']; rfl
      · split_ifs with e
        · subst e
          obtain rfl : a = b' := Option.some.inj ((r1 ▸ ha : (s₀.called g a P).runs[c]? = some a).symm.trans hn')
          exact ⟨rfl, rfl, fun h => absurd h kept⟩
        · exact ⟨rfl, rfl, id⟩
  | _ =>
    have hy : y = (.quiet, s₀.called g a P) := by simp only [y, State.ends, ← hP, hh]
    refine ⟨γ, l, by simp only [State.ends, hh, called, hy], ?_, hy ▸ Y.rise s1 .refl ⟨rfl, rfl, rfl⟩⟩
    rw [hy]
    exact J.grow g1 fun _ _ j d hj _ => .inl (State.Tagged.more hj (t1 ▸ fun _ m => m))
theorem covers_pure {r : β} (J : Joined g w s ds p γ l) (Y : Sided g s (w.crowds ds) γ l) :
    Covers g w ds p (PMF.pure (r, s)) (PMF.pure ((r, s.less γ l), l)) :=
  fun F F' h => by rw [Up.mean_pure, Up.mean_pure]; exact h _ _ _ _ ((PMF.mem_support_pure_iff ..).2 rfl) J Y
variable (quiet : Says) (stores : Stores) (befores : Befores) (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l)
  (Y : Sided g s (w.crowds ds) γ l)
include J Y in
theorem covers_put {c : ℕ} {a : OnlineRun G} (h : s.runs[c]? = some a) (r : Broadcast G) {x : β} :
    Covers g w ds p (PMF.pure (x, s.put c (a.took r))) (PMF.pure ((x, (s.put c (a.took r)).less γ l), l)) :=
  covers_pure (J.grow (later_took h r) fun _ _ _ _ h _ => .inl h) (Y.rise rfl .refl ⟨rfl, rfl, rfl⟩)
include quiet stores befores hG W J Y in
theorem answer_link (truth : Truth) (x : OnlineMove G) (long : ¬ (x matches .fastSign .. ∨ x matches .fastNext ..))
    (still : ∀ c r q a P, x = .next c r q → s.runs[c]? = some a → a.take s.tags (fun _ => False) r q = some (.inr P) →
      s.Undrawn g a.own.1 P) :
    Covers g w ds p (fixed g (State.answer stillHooks x s)) (onBox G g (State.answer Sim.hooks x (s.less γ l)) l) := by
  cases x with
  | ora z => exact covers_pure J Y
  | fastSign => exact absurd (.inl rfl) long
  | fastNext => exact absurd (.inr rfl) long
  | peek c r =>
    rw [fixed_peek_of g (η := stillHooks) fun _ => rfl, onBox_peek, peeked_eq (s := s) (s' := s.less γ l) (by rw [less_runs, List.getElem?_map, Option.isSome_map]) rfl]
    exact covers_pure J Y
  | look =>
    have : State.answer Sim.hooks .look (s.less γ l) = (fun r => (r.1, s.less γ l)) <$> State.answer Sim.hooks .look s := by
      simp only [State.answer, State.less, map_pure, List.map_map]; rfl
    rw [this]; exact covers_pure J Y
  | next c r q =>
    rw [answer_next, answer_next]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J Y
    | some a =>
      rw [less_get ha]
      show Covers _ _ _ _ (fixed g (match a.take s.tags _ r q with | none => _ | some (.inl x) => _ | some (.inr P) => _))
        (onBox G g (match a.take s.tags _ r q with | none => _ | some (.inl x) => _ | some (.inr P) => _) l)
      have put : (s.less γ l).put c ((a.less γ).took r) = (s.put c (a.took r)).less γ l := less_put c (a.took r)
      rcases ht : a.take s.tags (fun _ => False) r q with _ | x | P
      · exact covers_pure J Y
      · dsimp only; rw [put]; exact covers_put J Y ha r
      · dsimp only; rw [put]
        have hm := List.mem_of_getElem? ha
        obtain ⟨C, hC, hC', hn, en⟩ := W.crowd hm
        rcases (truth G g s _ hG W.tidy a hm C hC).1 r q P ht with rfl | ⟨rfl, re⟩
        · exact covers_put J Y ha r
        · have F := W.tidy.fine hC' hm hn
          have nx : C.at (a.took r).transcript = C.at a.transcript + 1 := F.under.1.at_cons r
          have waits : a.wait ≠ none := fun e => by simp [Run.take, e] at ht
          obtain ⟨γ', l', e, J', Y'⟩ := settle_link quiet stores befores hG W J Y hC' (put_get ha (a.took r)) hn re en rfl rfl
            (later_took ha r) (.inl (map_set_same _ ha rfl)) (fun _ => ⟨a, hm, rfl, hn, r, rfl⟩)
            (fun f k hf => timed_next W J hC' hm hn re (hn ▸ still c r q a _ rfl ha ht) hf)
            (fun ⟨p, hp⟩ => waits (F.kept p hp).2.2.1) fun h => own_early (a := a) W hC' hm hn (by omega)
          rw [fixed_settle g _ _ _ (put_get ha _)]
          exact e ▸ covers_pure J' Y'
  | sign c ts msg =>
    rw [answer_wave, answer_wave]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J Y
    | some a =>
      rw [less_get ha]
      show Covers _ _ _ _ (fixed g (match a.result with | some (some pool) => _ | _ => _))
        (onBox G g (match a.result with | some (some pool) => _ | _ => _) l)
      rcases hk : a.result with _ | _ | pool
      · exact covers_pure J Y
      · exact covers_pure J Y
      · show Covers _ _ _ _ (fixed g (if s.Opens a pool ts then _ else _)) (onBox G g (if s.Opens a pool ts then _ else _) l)
        split_ifs with ho
        · have hm := List.mem_of_getElem? ha
          obtain ⟨C, hC, hC', hn, en⟩ := W.crowd hm
          obtain ⟨e, re, h3, -⟩ := (truth G g s _ hG W.tidy a hm C hC).2 pool ts msg hk ho.1 ho.2.1 ho.2.2.1
          obtain ⟨-, -, -, S, key, K, hb, -⟩ := (W.tidy.fine hC' hm hn).kept pool hk
          obtain ⟨γ', l', e', J', Y'⟩ := settle_link quiet stores befores hG W J Y hC' (waved_get s c a pool ts msg) hn re en rfl rfl
            ⟨fun b hb => let ⟨b', h1, h2⟩ := keeps_set ha (a' := a.left pool ts) rfl rfl (fun _ => ⟨_, rfl⟩) b hb
              ⟨b', List.mem_append_left _ h1, h2⟩, fun _ m => m, fun _ m => m, fun _ _ m => m, rfl⟩
            (.inr (by show C.at ⟨_, _⟩ < 4; omega)) (fun h => absurd h (by show ¬ 4 ≤ C.at ⟨_, _⟩; omega))
            (fun _ _ _ nb => absurd (by rw [hb]) nb) nofun fun h => absurd h (by show ¬ C.at ⟨_, _⟩ < 3; omega)
          have wv : (s.less γ l).waved c (a.less γ) pool ts msg = (s.waved c a pool ts msg).less γ l := by
            simp only [State.waved, State.less, List.map_append, List.map_set]; rfl
          show Covers _ _ _ _ (fixed g (State.settle _ _ (_ <$> signing a.transcript.task a.party pool ts msg) _))
            (onBox G g (State.settle _ _ (_ <$> signing a.transcript.task a.party pool ts msg) _) l)
          rw [e, wv, less_runs, List.length_map, fixed_settle g _ _ _ (waved_get ..)]
          exact e' ▸ covers_pure J' Y'
        · exact covers_pure J Y
include quiet stores befores hG J Y in
theorem enter_link (enters : Enters) {a : PrepRun G} {κ I} (R : Ready w g s ds a κ I) :
    Covers g w ds p (fixed g (State.enter stillHooks (w.entryAt I a κ) s))
      (onBox G g (State.enter Sim.hooks (World.entryAt { w with committed := p } I a κ) (s.less γ l)) l) := by
  have W := R.well
  obtain ⟨no, D, v, hD, hv, he, len, up, seat, -⟩ := enters G w ds a κ I hG W.sane W.owes R.run.1 R.run.2.1 R.run.2.2
  obtain ⟨v', hv', he'⟩ := entry_other W J.rids hv he
  set C := D.crowd no (w.of no) fun j => w.committed[no]?.elim 0 (·.2 j) with hCd
  have hC : (w.crowds ds)[C.no]? = some C := by show (w.crowds ds)[no]? = _; rw [crowds_get, hD]; rfl
  obtain ⟨-, -, -, pays⟩ := W.owes.get hD
  obtain ⟨len', up'⟩ := Transcript.after_step len up fun h => by have := pays.packed h; omega
  have u : C.Under a.transcript.afterCommit := ⟨len'.ge, up'⟩
  have h0 : C.at a.transcript.afterCommit = 0 := Nat.sub_eq_zero_of_le len'.le
  have ht : a.transcript.afterCommit.task = C.t := u.t
  replace seat : a.party ∈ (a.transcript.afterCommit.task.parties ∪ a.transcript.afterCommit.task.receivers) \ G.corrupt := by
    rwa [Transcript.after_t, Task.after_old, Task.after_new]
  have fresh : ∀ b ∈ s.runs, b.party = a.party → b.own.1 ≠ no := by have := R.fresh; rwa [he] at this
  have re : s.Reached C a.party a.transcript.afterCommit := ⟨u, ht ▸ seat, fun h => absurd h.2 (by omega), fun n hn => absurd hn (by omega),
    fun k hk _ h => absurd h (by omega), fun h => absurd h.1.2 (by omega)⟩
  have en (new : C.t.receivers ≠ ∅) : w.Entered C.base a.party := by
    obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 R.run.1
    rw [← ht, Transcript.after_t, Task.after_new] at new
    rw [Transcript.after_plain (Task.plain_of_new new)] at u
    exact ⟨a, (mate_congr (u.rid (W.tidy.crowds.2 _ C hC).2.2.1)).symm.trans
      ((W.sane.runs c a hc).mate (List.ne_nil_of_length_pos (by omega))).1, by rw [R.run.2.1]; rfl⟩
  have key : ∀ j ∈ C.t.parties \ G.corrupt, s.share C.t j = some (D.key j) := (W.keys no D hD).1
  have hs := (mem_sdiff.1 seat)
  rw [he, he', enter_eq, enter_eq, fixed_bind, onBox_bind]
  set e : Entry G := ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v a.party⟩
  set e' : Entry G := ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v' a.party⟩
  have draw : onBox G g (e'.draw Sim.hooks) l = (fixed g (e.draw stillHooks)).map (·, l) := by
    unfold Entry.draw; dsimp only [e, e']; split
    · show onBox G g (if _ then _ else _) l = (fixed g (if _ then _ else _)).map _
      split_ifs
      exacts [(PMF.pure_map (·, l) 0).symm, onBox_boxed ..]
    · exact (PMF.pure_map (·, l) 0).symm
  have E : fill a.transcript.afterCommit.task a.party ((s.share a.transcript.afterCommit.task a.party).getD 0) e.out = C.E a.party := by
    rw [ht, fill_congr (y := D.key a.party) (ht ▸ hs.1) fun h => by rw [key _ (mem_sdiff.2 ⟨h, hs.2⟩)]; rfl]
    simp only [hCd, Due.crowd, hv]; rfl
  have run (x) : (s.less γ l).add (e'.run (s.less γ l) x) = (s.add (e.run s x)).less γ l := by
    have := J.due no D C _ hD hC hv' a.party (ht ▸ seat) fresh
    simp only [State.add, State.less, List.map_append, List.map_singleton, Entry.run, OnlineRun.less]
    congr 6
    show fill a.transcript.afterCommit.task a.party (((s.less γ l).share a.transcript.afterCommit.task a.party).getD 0) e'.out + _ = fill a.transcript.afterCommit.task a.party _ e.out + _ - γ no a.party
    rw [E, add_sub_right_comm, ← this, ht]
    refine congrArg (· + _) (fill_congr (ht ▸ hs.1) (fun h => ?_) _)
    rw [less_share, key _ (mem_sdiff.2 ⟨h, hs.2⟩), Option.map_some, if_pos h]; rfl
  have fl : e.flow = C.flow g a.party a.transcript.afterCommit := entry_flow W.tidy hC u h0 rfl rfl rfl
  intro F F' h
  rw [draw, Up.mean_bind, Up.mean_bind, Up.mean_map]
  refine Up.mean_mono _ fun x hx => ?_
  have tm : Timed s C a.party a.transcript.afterCommit := fun nb => by
    have l3 : C.lag 3 = _ := lag_succ C (k := 2) (by decide)
    refine ⟨fun _ hi h3 => ?_, fun h => by omega, fun k hk h => by rw [mem_Icc] at hk; unfold Crowd.lag at h; split at h <;> omega⟩
    obtain ⟨K, σ, H⟩ := J.test hC nb
    obtain ⟨⟨j, d, re', e3⟩, -⟩ := H.key h3
    obtain ⟨b, hb, e1, e2⟩ := W.tidy.testers_in hC hG nb re' (by omega) a.party (mem_sdiff.2 ⟨hi, hs.2⟩)
    exact fresh b hb e1 e2
  obtain ⟨γ', l', e1, J', Y'⟩ := settle_link quiet stores befores hG W J Y hC (add_get s (e.run s x)) rfl re en rfl rfl
    ⟨fun b hb => ⟨b, List.mem_append_left _ hb, rfl, rfl, id⟩, fun _ m => m, fun _ m => m, fun _ _ m => m, rfl⟩
    (.inr (by show C.at a.transcript.afterCommit < 4; omega)) (fun h => absurd h (by show ¬ 4 ≤ C.at a.transcript.afterCommit; omega)) (fun _ _ _ => tm) nofun
    fun _ => ⟨fun ⟨b, hb, e1, e2, _⟩ => fresh b hb e1 e2, x, congrArg (· + _) E⟩
  have e2 := fixed_settle g midWide (pad := State.ideal) e.flow _ (add_get s (e.run s x))
  rw [show e'.flow = e.flow from rfl, run, less_runs, List.length_map, e2, fl, Up.mean_pure]
  refine (h _ _ _ _ ?_ J' Y').trans_eq ((congrArg (avg · F') e1).trans (Up.mean_pure ..)).symm
  exact (PMF.mem_support_bind_iff ..).2 ⟨x, hx, by rw [e2, fl]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
end
section
open MoulinHelped.UpTag
variable {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {p q p₀ : Passed' G} {γ : Gap G} {l : List Box.KeyState}
  {C C₂ : Crowd G} {j : Party G} {d : Transcript G} {a : OnlineRun G} {k of : ℕ} {v v' β : Vals} {E : Party G → OutputShares}
theorem paired_bumped (P : Paired g w s ds q p γ l) (hC : (w.crowds ds)[C.no]? = some C) (hb : ¬ C.t matches .batch ..)
    (na : a.own.1 = C.no) (hk : k ∈ Icc 3 5) (all : ∀ j ∈ C.t.testers \ G.corrupt, ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no)
    (lt : of < l.length) (L : Lifts C v E) (W : Well { w with committed := p₀ } g (bumped s a k of β v) ds) (rids : p₀.map (·.1) = w.committed.map (·.1))
    (cs : World.crowds { w with committed := p₀ } ds = (w.crowds ds).set C.no (raised C E)) {δ : Vals}
    (three : (bumped s a k of β v).Drawn C.no 3) (H : ∃ σ, HidesTest (bumped s a k of β v) (raised C E)
      (regap γ C k of (β - boxKey l of) δ v' C.no) (boxKey l C.keyNo) σ) :
    Paired g { w with committed := p₀ } (bumped s a k of β v) ds q p (regap γ C k of (β - boxKey l of) δ v') l := by
  have J := P.joined
  have hlt := (List.getElem?_eq_some_iff.1 hC).1
  have len : p₀.length = w.committed.length := by simpa using congrArg List.length rids
  have cnt (f : SessionId G → Bool) (n : ℕ) : (p₀.take n).countP (fun y => f y.1) = (w.committed.take n).countP fun y => f y.1 := by
    simpa only [← List.map_take, List.countP_map, comp_def] using congrArg (fun x => (x.take n).countP f) rids
  have get {no C'} (h : (World.crowds { w with committed := p₀ } ds)[no]? = some C') :
      no = C.no ∧ C' = raised C E ∨ no ≠ C.no ∧ (w.crowds ds)[no]? = some C' := by
    rw [cs] at h
    by_cases e : no = C.no
    · rw [e, List.getElem?_set_self hlt] at h; exact .inl ⟨e, (Option.some.inj h).symm⟩
    · exact .inr ⟨e, (List.getElem?_set_ne (Ne.symm e)).symm.trans h⟩
  have keep {no C'} (h : (w.crowds ds)[no]? = some C') (e : no ≠ C.no) : (World.crowds { w with committed := p₀ } ds)[no]? = some C' := by
    rw [cs, List.getElem?_set_ne (Ne.symm e), h]
  have fresh {no j} (h : ∀ b ∈ (bumped s a k of β v).runs, b.party = j → b.own.1 ≠ no) : ∀ b ∈ s.runs, b.party = j → b.own.1 ≠ no :=
    fun b hb e => let ⟨b', hb', e1, e2, _⟩ := run_bumped hb; e2 ▸ h b' hb' (e1.trans e)
  have out {j} (hj : j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt) (h : ∀ b ∈ s.runs, b.party = j → b.own.1 ≠ C.no) : j ∉ C.t.testers := fun t =>
    let ⟨b, hb, e1, e2⟩ := all j (mem_sdiff.2 ⟨t, (mem_sdiff.1 hj).2⟩); h b hb e1 e2
  have batch {C'} (h : C' ∈ World.crowds { w with committed := p₀ } ds) (b : C'.t matches .batch ..) : C' ∈ w.crowds ds := by
    rcases get (crowd_at h) with ⟨-, rfl⟩ | ⟨-, h⟩
    exacts [absurd b hb, List.mem_of_getElem? h]
  refine ⟨W, ⟨J.rids.trans rids.symm, fun no D C' y hD h hy j hj fr => ?_, fun C' h => ?_, ?_, fun of' k' hk' => ?_⟩,
    ⟨?_, fun C' h S key K ht d u => ?_, fun d hd => ?_, ⟨?_, fun x hx ne => ?_⟩, fun of' y hy => ?_⟩,
    P.mirrors.rids.trans rids.symm, fun no D C' y hD h hy j hj fr => ?_⟩
  · rcases get h with ⟨rfl, rfl⟩ | ⟨e, h⟩
    · have o := out hj (fresh fr)
      refine (J.due _ D C y hD hC hy j hj (fresh fr)).trans (congrArg₂ _ ((L j (mem_sdiff.1 hj).1).trans (if_neg o)).symm ?_)
      show _ = update γ.pts C.no _ C.no j
      rw [update_self, if_neg o]
    · refine (J.due no D C' y hD h hy j hj (fresh fr)).trans (congrArg _ ?_)
      show _ = update γ.pts C.no _ no j
      rw [update_of_ne e]
  · rcases get (crowd_at h) with ⟨-, rfl⟩ | ⟨e, h⟩
    · have m {x : Output} (hx : x ≠ .tagTest) (j) := regap_other (γ := γ) (C := C) (k := k) (of := of) (β := β - boxKey l of) (v' := v') δ C.no j hx
      unfold Hides Crowd.keyNo at *
      show match C.t with | .keygen _ => _ | .batch _ key _ => _ | .reshare _ key ρ => _
      rcases ht : C.t with ρ | _ | ⟨S, key, ρ⟩ <;> rw [ht] at H
      · have K := J.make hC ht
        have ω : (raised C E).ω = C.ω := funext fun _ => congrArg (fun y : Vals => (y _).1) (raised_tot L nofun)
        have A : (raised C E).A g = C.A g := by rw [Crowd.A, ω]; rfl
        have W' : (raised C E).W g = C.W g := by rw [Crowd.W, ω]; rfl
        refine ⟨fun n => absurd three n, fun j => (m (x := .seedCoin) nofun j).trans (K.om j), fun j => ?_, fun j => ?_, fun j => ?_, K.lt,
          by rw [raised_tot L (x := .key) nofun]; exact K.tot, fun key h => K.has key (raised_made L h), fun j => (m (x := .macKeys) nofun j).trans (K.guard j), H⟩
        · rw [A, ← K.tz j]; exact congrArg _ ((reads_other fun _ hn => m hn j).2 _)
        · rw [W', ← K.more j]; exact (reads_other fun _ hn => m hn j).1 _
        · have := K.store j
          rw [← m (x := .key) nofun, ← m (x := .tieMask) nofun] at this; exact this
      · exact absurd (by rw [ht]) hb
      · have K := J.hand hC ht
        refine ⟨H, fun j hj => (K.pads j hj).imp_right (m (x := .pad) nofun j).trans, ?_⟩
        have := K.rest
        simp only [← m (x := .key) nofun, ← m (x := .pad) nofun, ← m (x := .keyMask) nofun] at this
        exact this
    · have := hides_other (a := a) (k := k) (of := of) (β := β) (v := v) (p₀ := p₀) (na ▸ e) (J.hides C' (List.mem_of_getElem? h))
      show Hides _ _ _ _ (update γ.pts C.no _ C'.no) _ _
      rwa [update_of_ne e]
  · rw [J.keys, World.of, World.of, len]; exact (cnt (·.1 matches .keygen _) _).symm
  · obtain ⟨⟨b1, b2⟩, sg, O, o1, o2⟩ := J.counted of' k' hk'
    refine ⟨⟨len ▸ b1, ?_⟩, sg, O, o1, fun x hx => ?_⟩
    · have := cnt (·.1.cap.1 = 1) w.committed.length
      rw [List.take_length, ← len, List.take_length] at this
      exact this ▸ b2
    · obtain ⟨h1, C', h2, h3, h4⟩ := o2 x hx
      refine ⟨h1, C', keep h2 fun e => hb ?_, h3, h4.imp_left fun ⟨j, d, h5, h6⟩ => ⟨j, d, reached_same (s := s) rfl h5, h6⟩⟩
      rw [e, hC] at h2; exact Option.some.inj h2 ▸ h3
  · rw [cs, List.length_set]; exact P.sided.extra
  · have N := P.sided.noted C' (batch h (by rw [ht])) S key K ht d u
    exact ⟨N.same, N.true, N.done⟩
  · obtain ⟨C', h, u⟩ := P.sided.known d hd
    by_cases e : C'.no = C.no
    · obtain rfl : C' = C := Option.some.inj ((e ▸ crowd_at h).symm.trans hC)
      exact ⟨raised C' E, cs ▸ List.mem_of_getElem? (List.getElem?_set_self hlt), u⟩
    · exact ⟨C', List.mem_of_getElem? (keep (crowd_at h) e), u⟩
  · simp only [regap, bumped, List.map_append, List.map_cons, P.sided.drawn.1, na]
    split_ifs <;> rfl
  · rw [cs, List.length_set]
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact na ▸ hlt
      · split_ifs at hx
        · cases hx
        · exact absurd (List.mem_singleton.1 hx ▸ rfl) ne
    · exact P.sided.drawn.2 x hx ne
  · have e (no) : ((of', 0) == (no, k)) = false := beq_eq_false_iff_ne.2 fun e => by
      have := congrArg Prod.snd e; have := mem_Icc.1 hk; omega
    simp only [regap, bumped, Option.mem_def, List.cons_append, List.lookup_cons, e] at hy ⊢
    split_ifs at hy ⊢
    · exact P.sided.base of' y hy
    · by_cases c : of' = of
      · subst c
        simp only [List.cons_append, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hy ⊢
        exact ⟨lt, by rw [hy]⟩
      · have e' : ((of', 0) == (of, 0)) = false := beq_eq_false_iff_ne.2 fun e => c (congrArg Prod.fst e)
        simp only [List.cons_append, List.nil_append, List.lookup_cons, e'] at hy ⊢
        exact P.sided.base of' y hy
  · rcases get h with ⟨rfl, rfl⟩ | ⟨e, h⟩
    · exact (P.mirrors.due _ D C y hD hC hy j hj (fresh fr)).trans ((L j (mem_sdiff.1 hj).1).trans (if_neg (out hj (fresh fr)))).symm
    · exact P.mirrors.due no D C' y hD h hy j hj (fresh fr)
theorem bumps (enters : Enters) (wb : WellBump) : Bumps := by
  intro G g w s ds q p γ l C a b r f κ n hG P hC hbm nb ea re hf st n2 nd F F' h
  have W := P.well
  have ok := W.tidy.ok hC
  obtain ⟨hb, hn, ha⟩ : ¬ C.t matches .batch .. ∧ n ∈ Icc 2 5 ∧ C.at a.transcript = C.lag n := by
    have D : C.Does g a.party a.transcript (.send f κ) ((C.flow g a.party a.transcript).asks g) := hf ▸ C.does g a.party a.transcript
    generalize (C.flow g a.party a.transcript).asks g = x at D
    cases D with
    | tag h1 h2 h3 => obtain ⟨rfl, -⟩ := Step.tag.inj st; exact ⟨h1, h2, h3⟩
    | _ => cases st
  have hk : n ∈ Icc 3 5 := by have := mem_Icc.1 hn; exact mem_Icc.2 ⟨by omega, this.2⟩
  have na : a.own.1 = C.no := ea ▸ nb
  have ta : a.transcript.task = C.t := re.under.t
  have past {m} (h : m < n) (h2 : 2 ≤ m) : C.lag m < C.at a.transcript := ha ▸ (lag_lt h2).2 h
  have p2 := past (m := 2) (by have := mem_Icc.1 hk; omega) le_rfl
  have hi := (re.rows 2 (by decide) hb p2).1
  have all (j) (hj : j ∈ C.t.testers \ G.corrupt) : ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no :=
    let ⟨b, h1, h2, h3, _⟩ := W.tidy.has_run hC (tagged_past hb (by decide) re p2 hj) (re.under.upto _); ⟨b, h1, h2, h3⟩
  obtain ⟨σ, H⟩ := hides_test P.joined hC hb
  obtain ⟨j₀, hj₀⟩ := card_pos.1 (Nat.zero_lt_of_lt (testers_count hG ok hb))
  have drawn {j d m} (re : s.Reached C j d) (hm : m ∈ Icc 3 5) (h : C.lag m < C.at d) : s.Drawn C.no m :=
    H.sent j₀ _ (tagged_past hb (by have := mem_Icc.1 hm; exact mem_Icc.2 ⟨by omega, this.2⟩) re h hj₀) (re.under.upto _) m hm
      (Crowd.at_upto h.le)
  have three (h : n ≠ 3) : s.Drawn C.no 3 := drawn re (by decide) (past (by have := mem_Icc.1 hk; omega) (by decide))
  have lt : C.keyNo < l.length := by
    unfold Crowd.keyNo
    rcases ht : C.t with _ | _ | _
    · exact (P.joined.make hC ht).lt
    · exact absurd (by rw [ht]) hb
    · obtain ⟨_, hk, _⟩ := P.joined.has_key hG W hC (.inr ⟨_, ht⟩); exact (List.getElem?_eq_some_iff.1 hk).1
  set x := C.record a.transcript
  set K := boxKey l C.keyNo
  have tot : totAt (s.less γ l) (a.less γ) = totAt s a - secretOf C.t.testers (G.f (land C.t)) (γ C.no) := by
    rw [eq_sub_iff_add_eq, totAt, totAt, show (a.less γ).transcript = a.transcript from rfl, show (a.less γ).party = a.party from rfl,
      show (a.less γ).own.1 = C.no from na, na, ta, home_of ok hb hi, ← total_add]
    exact funext fun y => total_congr fun j hj => by rw [Pi.add_apply, held_less (all j hj), sub_add_cancel]
  have tt (e) (h : element σ e = 0) : element (totAt (s.less γ l) (a.less γ) .tagTest) e = element (totAt s a .tagTest) e := by
    rw [tot, Pi.sub_apply, total_test hG ok hb H.test, element_sub, h, sub_zero]
  have xt : x (totAt (s.less γ l) (a.less γ)) = x (totAt s a) - K := by
    rw [tot]
    exact ((aff_record C a.transcript).sub ..).trans
      (congrArg _ (total_lin hG ok hb (aff_record C a.transcript).1 fun j hj => rec_gap enters hG W P.joined hC hb re p2 hj _))
  have base : baseAt (s.less γ l) (a.less γ) C.keyNo x = baseAt s a C.keyNo x - K := by
    unfold baseAt
    cases e : s.fast.drawn.lookup (C.keyNo, 0) with
    | some y => exact congrArg (Option.getD · _) (P.sided.base _ y e).2
    | none =>
      have : γ.drawn.lookup (C.keyNo, 0) = none := Option.not_isSome_iff_eq_none.1 (mt (lookup_keys P.sided.drawn.1 _).1 (by simp [e]))
      refine (congrArg (Option.getD · _) this).trans ?_
      rw [Option.getD_none, Option.getD_none, xt, ← MoulinMajority.cutL_apply, map_sub, MoulinMajority.cutL_apply, MoulinMajority.cutL_apply, cut_boxKey]
  have vec (u) : vecAt (s.less γ l) (a.less γ) n C.keyNo x (C.sums a.transcript) u = vecAt s a n C.keyNo x (C.sums a.transcript) u := by
    have e : errAt (s.less γ l) (a.less γ) C.keyNo x (C.sums a.transcript) = errAt s a C.keyNo x (C.sums a.transcript) := by
      rw [errAt, xt, base, tt 2 (H.calm 2 (by simp)), sub_sub_sub_cancel_right]; rfl
    simp only [vecAt, e, show (a.less γ).transcript = a.transcript from rfl]
    rw [kept_congr fun c => tt 7 (H.calm 7 (by rw [coin_of ok, if_pos (ta ▸ c)]; simp))]
  have d : UpTag.Draws s a.own.1 n := fun c => c.elim n2 (na ▸ nd)
  have d' : UpTag.Draws (s.less γ l) (a.less γ).own.1 n := fun c => c.elim n2 fun c => d (.inr ((lookup_keys P.sided.drawn.1 _).1 c))
  rw [st, retagging, retagging, fixed_retag d, fixed_retag d', Up.mean_map, Up.mean_map]
  simp only [vec, base]
  obtain ⟨δ, c1, c2, c3, c4, c5⟩ := shift_of (σ := σ) (K := K) ok hk (hand := a.transcript.task.receivers ≠ ∅) (by rw [ta]) (element (totAt s a .tagTest) 7)
    (∃ g, (errAt s a C.keyNo x (C.sums a.transcript) g).1 ≠ 0, ∃ g, (errAt s a C.keyNo x (C.sums a.transcript) g).2 ≠ 0)
    (element (C.l a.transcript) 0) fun c => (H.key (three c)).2.1
  refine (mean_shift _ n _ δ fun v => F (bumped s a n C.keyNo (baseAt s a C.keyNo x) v)).trans_le (Up.mean_mono _ fun u _ => ?_)
  have sum : vecAt s a n C.keyNo x (C.sums a.transcript) (nth u) + vecAt s a n C.keyNo x (C.sums a.transcript) δ =
      vecAt s a n C.keyNo x (C.sums a.transcript) (nth u + δ) := by simp only [vecAt, picks, only_add, kept_add]
  change _ → σ + vecAt s a n C.keyNo x (C.sums a.transcript) δ = σ at c5
  change ∀ e ∈ _, element (σ + vecAt s a n C.keyNo x (C.sums a.transcript) δ) e = _ at c1
  change element (σ + vecAt s a n C.keyNo x (C.sums a.transcript) δ) 1 = _ at c2
  change _ → C.more C.r (_ + Pi.single .tagTest (σ + vecAt s a n C.keyNo x (C.sums a.transcript) δ)) = 0 at c3
  change _ → element (σ + vecAt s a n C.keyNo x (C.sums a.transcript) δ) 4 = _ * element (σ + vecAt s a n C.keyNo x (C.sums a.transcript) δ) 1 at c4
  obtain ⟨p₀, E, L, W', rids, cs, rch⟩ := wb G g w s ds C a n (baseAt s a C.keyNo x) (nth u + δ) hG W hC hb na re hk ha
    fun j d t u e => nd (H.sent j d t u n hk e)
  rw [← sum] at L W' rch
  change F (bumped s a n _ _ (vecAt s a n C.keyNo x (C.sums a.transcript) (nth u) + vecAt s a n C.keyNo x (C.sums a.transcript) δ)) ≤ _
  have z (u) {e} (h : ¬ if n = 3 then e < 2 ∨ e = 6 ∧ a.transcript.task.receivers ≠ ∅ else e = n) (h6 : a.transcript.task.receivers ≠ ∅ → e ≠ 6) :
      element (vecAt s a n C.keyNo x (C.sums a.transcript) u) e = 0 := element_vec h h6
  have zc (u) : element (vecAt s a n C.keyNo x (C.sums a.transcript) u) C.coinAt = 0 := by
    have := mem_Icc.1 hk
    rw [coin_of ok, ← ta]
    refine z u ?_ ?_ <;> split_ifs <;> simp_all <;> omega
  have sup : bumped s a n C.keyNo (baseAt s a C.keyNo x) (vecAt s a n C.keyNo x (C.sums a.transcript) (nth u) +
      vecAt s a n C.keyNo x (C.sums a.transcript) δ) ∈ (fixed g (retagging a f.step s)).support := by
    rw [st, retagging, fixed_retag d]
    exact (PMF.mem_support_map_iff ..).2 ⟨u + fun k : Fin 128 => δ k, Up.mem_support_unif _,
      congrArg _ (by simp only [vecAt, picks, only_nth, kept_add])⟩
  have vz := sum ▸ zc (nth u + δ)
  have v0 (c : n ≠ 3) := sum ▸ z (nth u + δ) (e := 0) (by rw [if_neg c]; have := mem_Icc.1 hk; omega) fun _ => by decide
  clear z zc sum
  generalize vecAt s a n C.keyNo x (C.sums a.transcript) δ = δ' at *
  generalize hv : vecAt s a n C.keyNo x (C.sums a.transcript) (nth u) = v' at *
  have dr {m} (hm : m ≠ 0) := drawn_bumped (s := s) (a := a) (k := n) (of := C.keyNo) (β := baseAt s a C.keyNo x) (v := v' + δ')
    (no := C.no) hm
  have t3 : (bumped s a n C.keyNo (baseAt s a C.keyNo x) (v' + δ')).Drawn C.no 3 := (dr (by decide)).2 (by
    by_cases c : n = 3
    exacts [.inl (by rw [na, c]), .inr (three c)])
  rw [less_bumped (v := v' + δ') (β := baseAt s a C.keyNo x) ok hb na ta hi, add_sub_cancel_left]
  refine h _ p₀ _ sup (paired_bumped P hC hb na hk all lt L W' rids cs t3 ⟨σ + δ', test_bumped hG ok hb H L hk re ha nd drawn
    (fun m hm => (dr hm).trans (by rw [na, Prod.mk.injEq, and_iff_right rfl])) rfl rch vz v0 (fun j hj => ?_) c1 c2 c3 c4 c5⟩)
  show update γ.pts C.no _ C.no j .tagTest = _
  rw [update_self, if_pos hj, Pi.add_apply, Pi.single_eq_same, H.test j hj, smul_add]
end
theorem settle_hooks (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, State.settle hooks c p s = State.settle Sim.hooks c p s := by
  induction p with
  | ask x k ih => intro s; simp only [State.settle, ih]; rfl
  | _ => intro s; rfl
theorem enter_hooks (e : Entry G) (s : State G) : State.enter hooks e s = State.enter Sim.hooks e s := by
  rw [enter_eq, enter_eq]; simp only [settle_hooks]; rfl
theorem peek_hooks (a : OnlineRun G) (s : State G) (p : PostCommit G Unit) : State.peek hooks a s p = State.peek Sim.hooks a s p := by
  induction p with
  | ask x k ih => simp only [State.peek, ih]; rfl
  | _ => rfl
theorem answer_hooks (x : OnlineMove G) (s : State G) (long : ¬ (x matches .fastSign .. ∨ x matches .fastNext ..)) :
    State.answer hooks x s = State.answer Sim.hooks x s := by
  cases x with
  | next c r p => rw [answer_next, answer_next]; simp only [settle_hooks]
  | sign c ts msg => rw [answer_wave, answer_wave]; simp only [settle_hooks]
  | peek c r => rw [answer_peek, answer_peek]; simp only [peek_hooks]
  | fastSign => exact absurd (.inl rfl) long
  | fastNext => exact absurd (.inr rfl) long
  | _ => rfl
variable {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {q p : Passed' G} {γ : Gap G} {l : List KeyState}
theorem late_still (truth : Truth) (kept : Kept') (quiet : Says) (stores : Stores) (befores : Befores) (hG : G.Ok)
    (P : Paired g w s ds q p γ l) (y : OnlineMove G) (c : ¬ (y matches .fastSign .. ∨ y matches .fastNext ..)) (still : ∀ c r x a Q, y = .next c r x → s.runs[c]? = some a →
      a.take s.tags (fun _ => False) r x = some (.inr Q) → s.Undrawn g a.own.1 Q) (F F')
    (h : ∀ r s' γ l, Paired g w s' ds q p γ l → F (r, s') ≤ F' ((r, s'.less γ l), l)) :
    avg (fixed g (State.answer midHooks y s)) F ≤ avg (onBox G g (State.answer Sim.hooks y (s.less γ l)) l) F' := by
  have e : fixed g (State.answer midHooks y s) = fixed g (State.answer stillHooks y s) := mid_still y still
  have end' (r s' γ l) (m : (r, s') ∈ (fixed g (State.answer stillHooks y s)).support) (J : Joined g w s' ds p γ l)
      (Y : Sided g s' (w.crowds ds) γ l) : F (r, s') ≤ F' ((r, s'.less γ l), l) :=
    h r s' γ l ⟨((kept G g hG).2 w s ds P.well).2.2.2 y _ _ (fits_ideal g) _ m, J, Y, P.mirrors.later fun b hb =>
      let ⟨b', h1, h2, h3, _⟩ := (holds_answer (e ▸ m)).2 b hb; ⟨b', h1, h2, h3⟩⟩
  exact e ▸ answer_link quiet stores befores hG P.well P.joined P.sided truth y c still F F' end'
theorem late_link (truth : Truth) (kept : Kept') (quiet : Says) (stores : Stores) (befores : Befores) (bumps : Bumps)
    (hG : G.Ok) (P : Paired g w s ds q p γ l) (y : OnlineMove G) (long : ¬ (y matches .fastSign .. ∨ y matches .fastNext ..)) (F F')
    (h : ∀ r s' γ l p₀, Paired g { w with committed := p₀ } s' ds q p γ l → F (r, s') ≤ F' ((r, s'.less γ l), l)) :
    avg (fixed g (State.answer midHooks y s)) F ≤ avg (onBox G g (State.answer Sim.hooks y (s.less γ l)) l) F' := by
  by_cases still : ∀ c r x a Q, y = .next c r x → s.runs[c]? = some a → a.take s.tags (fun _ => False) r x = some (.inr Q) →
      s.Undrawn g a.own.1 Q
  · exact late_still truth kept quiet stores befores hG P y long still F F' fun r s' γ l P' => h r s' γ l w.committed P'
  simp only [State.Undrawn, not_forall, not_or] at still
  obtain ⟨c, r, x, a, Q, rfl, ha, ht, f, k, hf, n, of, x₁, y₁, st, n2, nd⟩ := still
  have hm := List.mem_of_getElem? ha
  obtain ⟨C, hC, hC', hn, -⟩ := P.well.crowd hm
  rcases (truth G g s _ hG P.well.tidy a hm C hC).1 r x Q ht with rfl | ⟨rfl, re⟩
  · cases hf
  obtain ⟨nb, hk, hl, rfl⟩ := tag_step hf st
  obtain ⟨-, rfl, rfl, rfl⟩ := Step.tag.inj st
  have asks := tag_asks hf st
  have d : UpTag.Draws s a.own.1 n := not_or.2 ⟨n2, nd⟩
  have d' : UpTag.Draws (s.less γ l) (a.less γ).own.1 n := not_or.2 ⟨n2, mt (P.sided.drawn_iff _ _).1 nd⟩
  rw [UpTag.draws_mid ha ht hf asks st d, UpTag.draws_sim (less_get ha) ht hf asks st d', Up.mean_bind, Up.mean_bind]
  refine bumps G g w s ds q p γ l C (a.took r) a r _ k n hG P hC' hm hn rfl re hf st n2 (hn ▸ nd) _ _ fun s' p₀ γ' m P' => ?_
  refine late_still truth kept quiet stores befores hG P' (.next c r x) long (fun c' r' x' a' Q' e ha' ht' => ?_) F F' fun r s γ l P => h r s γ l p₀ P
  cases e
  rw [st, retagging, UpTag.fixed_retag (a := a.took r) d] at m
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rw [UpTag.bumped, List.getElem?_map, ha] at ha'
  obtain rfl := Option.some.inj ha'
  obtain rfl := Sum.inr.inj (Option.some.inj (ht.symm.trans ((UpTag.lifted_take ..).symm.trans ht')))
  intro f' k' hf' n' _ _ _ st'
  obtain ⟨rfl, -⟩ := PartySteps.send.inj (hf.symm.trans hf')
  obtain ⟨rfl, -⟩ := Step.tag.inj (st.symm.trans st')
  rw [(UpTag.lifted_seat _).2.1]
  exact not_not.1 (UpTag.bumped_still (a := a.took r) _ _)
end MoulinHelped.Strong.Tight
