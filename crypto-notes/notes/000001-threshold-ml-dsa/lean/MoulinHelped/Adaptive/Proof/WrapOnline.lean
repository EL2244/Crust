import MoulinHelped.Adaptive.Proof.WrapLazy
import MoulinHelped.Adaptive.Proof.WrapOnSign
/-! # The moves after the commit point -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}

/-- The entry e of the game with falls, the entry e' that the static adversary makes of its blank state, and entry number i of the buffer. -/
theorem enter_pair (S : Set K g C) {s : State G} {links opened} {h : Held G} {w' : World G} {t : τ} {L : List (Task G)} {e e' : Entry G} {i : ℕ}
    {r : Broadcast G} (far : Far K C s links opened h) (homes : Homes L s) (home : Home L e.runNo e.transcript.task e.party) (inv : K.Inv t)
    (same : e' = { e with out := e'.out }) (mine : e.party ∈ C → e'.out = e.out)
    (out : e.party ∉ C → i ∉ h.used ∧ ∃ e₀ : Entry G, h.buf[i]? = some e₀.trim ∧ e₀.rehead r = e)
    (pending : e.party ∈ C → e.party ∈ e.transcript.task.parties ∪ e.transcript.task.receivers ∧
      ∃ e₀ ∈ h.buf[i]?, { e₀.rehead r with party := e.party, out := 0 } = { e with out := 0 }) :
    Pair (fun l y => y.1 = (l.1, veilS C l.2.1) ∧ y.2.1 = w' ∧ y.2.2.2 = l.2.2 ∧ K.Inv l.2.2 ∧ Far K C l.2.1 links opened y.2.2.1 ∧ Homes L l.2.1 ∧
        y.2.2.1.buf = h.buf ∧ y.2.2.1.lost = h.lost ∧ y.2.2.1.used = if e.party ∈ C then h.used else i :: h.used)
      ((K.live g C F).enter e (s, t)) (lawWith (K.static g C) (enterB g C (veilS C s) e' i r) (w', h, t)) := by
  by_cases he : e.party ∈ C
  · obtain ⟨mem, e₀, buf, head⟩ := pending he
    obtain rfl : e = e' := by rw [same, mine he]
    rw [if_pos he]
    exact enter_in S far homes home inv he mem buf head
  · obtain ⟨hi, e₀, buf, head⟩ := out he
    rw [if_neg he]
    exact enter_out S far homes home inv same he hi buf head
/-- A move after the commit point keeps the relation. -/
theorem Good.online {z : Stand G × τ} {b : Mind G} {y : World G × Held G × τ} (good : Good K C z b y) {o links} {l : Response G × State G × τ}
    {r : (Response G × State G) × World G × Held G × τ} (h : Lands K C (tasks z.1.w) links o y.1 y.2.1 y.2.1.used l r) :
    Good K C ({ z.1 with s := l.2.1, opened := o, links := links }, l.2.2)
      { b with z := { b.z with s := r.1.2, opened := o, links := veilL C links } } r.2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨by rw [good.mind, h1]; rfl, ⟨h3, h4⟩, ⟨⟨⟨good.sane.1.nodup, good.sane.1.bears, good.sane.1.tidy, good.sane.1.idle⟩, good.sane.1.seen⟩, good.sane.2⟩,
    h2 ▸ good.near, ⟨by rw [h7, h9]; exact good.buffer.len, fun i c hi => ?_, good.buffer.cover⟩, h5, h6, h8.trans good.lost⟩
  obtain ⟨a, a', κ, I, s⟩ := good.buffer.slot i c hi
  exact ⟨a, a', κ, I, h2 ▸ ⟨s.run, s.kept, h7 ▸ s.entry, h9 ▸ s.used, s.mate⟩⟩
theorem spoils_same {z z' : Stand G} (e : z'.w = z.w) : decide (z.Spoils z') = false :=
  decide_eq_false fun h => lt_irrefl _ (e ▸ h.1)
theorem through_online (x : OnlineMove G) (z : Stand G × τ) : K.through g C (.online x) z =
    (@State.answer (Bad.of z.1.fallen) G _ _ (K.hooks g C) x z.1.s z.2).map fun r => (r.1.1, { z.1 with s := r.1.2 }, r.2) := by
  show PMF.map _ (PMF.map _ (PMF.map _ (PMF.map _ _))) = _
  exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))
theorem lazy_online (x : OnlineMove G) (z : Stand G × τ) : K.lazy g C (.move (.online x)) z = K.host g C (.move (.online x)) z := PMF.pure_bind ..
theorem peek_kit [Bad] (s : State G) (c r) (t : τ) : State.answer (K.hooks g C) (.peek c r) s t = PMF.pure ((s.peeked g c r, s), t) := by
  have one (a : OnlineRun G) (p : PostCommit G Unit) : State.peek (K.hooks g C) a s p t =
      PMF.pure ((match p.head g with | .send f _ => f.step | _ => .other), t) := by
    induction p with
    | ask z k ih =>
      show ((fixed g (s.serve a z)).map _).bind _ = _
      rw [fixed_serve, PMF.pure_map, PMF.pure_bind]; exact ih _
    | _ => rfl
  rw [answer_peek, State.peeked]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> try rfl
  dsimp only; rw [onK_map, one, PMF.pure_map]; rfl
theorem follows_online (S : Set K g C) (x : OnlineMove G) (long : ¬ (x matches .fastSign .. ∨ x matches .fastNext ..)) : Follows K g C (.move (.online x)) := by
  rintro z b ⟨w', h, t⟩ good
  obtain rfl : t = z.2 := good.same.1
  have stay {x : Act G} (v : x.Reply) : Fits K C (x := x) (v, z, false) (some (v, b), w', h, z.2) := .inr ⟨b, rfl, rfl, good⟩
  have no : decide (z.1.Spoils z.1) = false := spoils_same rfl
  rw [flagged, lazy_online]
  cases x with
  | ora x =>
    show Pair _ (PMF.map _ (K.through g C _ z)) (PMF.pure _)
    rw [through_online]
    show Pair _ (PMF.map _ (PMF.map _ (PMF.map _ (PMF.map _ (PMF.pure (g x)))))) _
    simp only [PMF.pure_map, no]
    exact Pair.pure (stay _)
  | look =>
    show Pair _ (PMF.map _ (K.through g C _ z)) (PMF.pure _)
    rw [through_online]
    show Pair _ (PMF.map _ (PMF.map _ (PMF.pure _))) _
    simp only [PMF.pure_map, no]
    refine Pair.pure (.inr ⟨b, ?_, rfl, good⟩)
    have (a : OnlineRun G) : (veilO C a).log = a.log := by unfold veilO; split_ifs <;> rfl
    simp only [good.mind, veil, veilS, List.map_map, Function.comp_def, this]
  | fastSign c ts msg x => exact (long (.inl rfl)).elim
  | fastNext c r x => exact (long (.inr rfl)).elim
  | peek c r =>
    show Pair _ (PMF.map _ (K.through g C _ z)) (PMF.pure _)
    rw [through_online, @peek_kit _ _ _ _ _ (Bad.of z.1.fallen)]
    simp only [PMF.pure_map, no]
    refine Pair.pure (.inr ⟨b, ?_, rfl, good⟩)
    rw [good.mind, @peeked_eq (Bad.of C) G g z.1.s (veil C z.1).s c (by simp only [veil, veilS, List.getElem?_map, Option.isSome_map]) rfl]
  | next c r p =>
    show Pair _ (PMF.map _ (K.through g C _ z)) (lawWith _ (_ <$> nextB g C b.z.fallen b.z.s c r p) _)
    rw [through_online, lawWith_map, PMF.map_comp]
    rw [good.mind]
    refine (next_pair S good.sane.2 good.far good.homes good.same.2).remap fun l y r =>
      .inr ⟨{ b with z := { veil C z.1 with s := veilS C l.1.2 } }, by rw [r.1]; rfl, spoils_same rfl, ?_⟩
    have := good.online r
    rw [good.mind, r.1] at this
    exact this
  | sign c ts msg =>
    show Pair _ (PMF.map _ (PMF.map _ (State.open (K.hooks g C) c ts msg z.1.s z.2))) (lawWith _ (_ <$> signB g C b.z c ts msg) _)
    rw [lawWith_map, PMF.map_comp, good.mind]
    refine (sign_pair S good.far good.homes good.same.2).map fun l y r => ?_
    rcases r with ⟨e, cap⟩ | ⟨x, e, r⟩
    · exact .inl ⟨.inr (.inr fun k => not_le.2 cap k.2), .inl (by rw [e]; rfl)⟩
    · refine .inr ⟨_, by rw [e]; rfl, spoils_same rfl, ?_⟩
      have := good.online r
      rw [good.mind] at this
      exact this
end MoulinHelped.Adaptive.Wrap
