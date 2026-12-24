import Moulin.Proof.Engine.TossTidy
import MoulinUnaided.Proof.Shared.Plan
open Shared.Circuit Moulin.Engine MoulinUnaided.Engine.Shared
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical Finset
variable {G : Setup} {F : Face G} {ρ : Rules G} {w w' : World G} {c : ℕ} {j : Party G} {t : Moulin.Engine.Task G} {d : Digest G}

def seenOf (w : World G) : List (Party G × Digest G × Option Echo) := w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
def Head (w : World G) (c : ℕ) (j : Party G) (t : Moulin.Engine.Task G) : Prop := ∃ a, w.runs[c]? = some a ∧ a.party = j ∧ a.dg.1 = t
def nonce (d : Digest G) (i : Party G) : Option ℕ := d.2.getLast?.bind fun r => (r.nonces i).getLeft?
def Named (w : World G) (d : Digest G) (i : Party G) : Prop := ∃ c, nonce d i = some c ∧ Head w c i d.1
def Old (w : World G) (d : Digest G) : Prop := ∀ i c, nonce d i = some c → c < w.runs.length
def Leader (w : World G) (c : ℕ) : Prop := ∃ j t, Head w c j t ∧ (honest t.old).head? = some j ∧ t.to.isSome
abbrev Tame (ρ : Rules G) (w : World G) : Prop := w.Tidy ρ
structure Level (w w' : World G) : Prop where
  length : w'.runs.length = w.runs.length
  head : ∀ c j t, Head w' c j t ↔ Head w c j t
structure Began (w w' : World G) (j : Party G) (t : Moulin.Engine.Task G) : Prop where
  length : w'.runs.length = w.runs.length + 1
  head : ∀ c j' t', Head w' c j' t' ↔ Head w c j' t' ∨ c = w.runs.length ∧ j' = j ∧ t' = t
  task : t.Ok ∧ j ∈ (t.old ∪ t.new) \ G.C
def Did (ρ : Rules G) (x : Move F) (w : World G) (y : x.Reply × World G) : Prop :=
  ∃ S H, ∃ (U : Upper F) (u u' : U.σ), (y, u') ∈ (lawU H U (Engine.Shared.answer ρ S (Engine.Shared.real ρ) x w) u).support

theorem Head.lt (h : Head w c j t) : c < w.runs.length := let ⟨_, h, _⟩ := h; (List.getElem?_eq_some_iff.1 h).1
theorem Head.unique {j' t'} (h : Head w c j t) (h' : Head w c j' t') : j = j' ∧ t = t' := by
  obtain ⟨a, e, rfl, rfl⟩ := h
  obtain ⟨b, e', rfl, rfl⟩ := h'
  obtain rfl := Option.some.inj (e.symm.trans e')
  exact ⟨rfl, rfl⟩
theorem seen_some {e} (h : (seenOf w)[c]? = some (j, d, e)) :
    ∃ a, w.runs[c]? = some a ∧ a.party = j ∧ a.dg = d ∧ a.wait.bind (·.1) = e := by
  simpa [seenOf] using h
theorem head_seen {e} (h : (seenOf w)[c]? = some (j, d, e)) : Head w c j d.1 :=
  let ⟨a, h, e1, e2, _⟩ := seen_some h; ⟨a, h, e1, e2 ▸ rfl⟩
theorem tame_empty (h : ρ.Ok) : Tame ρ (⟨[], [], [], []⟩ : World G) := tidy_empty h
theorem Old.mono (h : Old w d) (l : w.runs.length ≤ w'.runs.length) : Old w' d := fun i c e => (h i c e).trans_le l
theorem Level.refl (w : World G) : Level w w := ⟨rfl, fun _ _ _ => Iff.rfl⟩
theorem Level.trans {w''} (h : Level w w') (h' : Level w' w'') : Level w w'' :=
  ⟨h'.length.trans h.length, fun c j t => (h'.head c j t).trans (h.head c j t)⟩
theorem Level.same (e : w'.runs = w.runs) : Level w w' := ⟨by rw [e], fun c j t => by rw [Head, Head, e]⟩
theorem Tame.ok (h : Tame ρ w) (hc : Head w c j t) : t.Ok ∧ j ∈ (t.old ∪ t.new) \ G.C := by
  obtain ⟨a, e, rfl, rfl⟩ := hc
  exact h.sane.seat a (List.mem_of_getElem? e)
theorem Tame.fix (h : Tame ρ w) (e d v) : Tame ρ (w.fix e d v) ∧ Level w (w.fix e d v) := ⟨World.Tidy.fix h e d v, .same rfl⟩
theorem level_of_grows (g : w.Grows w') (l : w'.runs.length = w.runs.length) : Level w w' := by
  refine ⟨l, fun c j t => ⟨fun ⟨b, hb, e1, e2⟩ => ?_, fun ⟨a, ha, e1, e2⟩ => ?_⟩⟩
  · have hc : c < w.runs.length := l ▸ (List.getElem?_eq_some_iff.1 hb).1
    obtain ⟨b', hb', q⟩ := g.runs c _ (List.getElem?_eq_getElem hc)
    cases hb.symm.trans hb'
    exact ⟨_, List.getElem?_eq_getElem hc, q.seat.symm.trans e1, q.task.symm.trans e2⟩
  · obtain ⟨b, hb, q⟩ := g.runs c a ha
    exact ⟨b, hb, q.seat.trans e1, q.task.trans e2⟩
theorem moves_look {y} (h : Did (F := F) ρ .look w y) : y = (seenOf w, w) := by
  obtain ⟨S, H, U, u, u', h⟩ := h
  exact leaf_pure.1 (leaf_of_lawU H U h)
theorem Did.moves {x : Move F} {y} (h : Did ρ x w y) : ∃ s, Moves ρ s (Moulin.Engine.real ρ s) x w y.2 := by
  obtain ⟨S, H, U, u, u', h⟩ := h
  by_cases hp : Peeks w x
  · cases x <;> first | exact hp.elim | skip
    rw [answer_early _ _ _ hp] at h
    exact ⟨noStr, by rw [show y = _ from leaf_pure.1 (leaf_of_lawU H U h)]; exact .stay _ _⟩
  rw [answer_late _ _ _ hp] at h
  have m := moves_of_law (r := (y, u')) h
  refine ⟨strOf S x, ?_⟩
  cases x with
  | start j t =>
    generalize y.2 = v at m
    cases m with
    | stay => exact .stay _ _
    | start a b c => exact .start (μ := Moulin.Engine.real ρ (S t)) a b c
  | _ => exact m
theorem Tame.moves (h : Tame ρ w) {x : Move F} (hx : ∀ j t, x ≠ .start j t) {y} (m : Did ρ x w y) : Tame ρ y.2 ∧ Level w y.2 := by
  obtain ⟨s, m⟩ := m.moves
  refine ⟨World.Tidy.moves h m, level_of_grows m.grows ?_⟩
  generalize y.2 = v at m
  cases m with
  | stay => rfl
  | start => exact absurd rfl (hx _ _)
  | @reply _ c a e k r held off g v y' ha hw _ h4 =>
    obtain ⟨b, τ, e', -⟩ := after_spec (Moulin.Engine.real (F := F) ρ s) v c (v.heard (Moulin.Engine.real ρ s) a e r off) ‹Halt G _›
    rw [e', List.length_set, (fourth_if h4).1]
  | refuse | audit => exact List.length_set
  | four _ _ _ h4 => rw [h4.frame.1]
  | pass => rfl
theorem first_fly {s c x y} (h : Next ((Moulin.Engine.real (F := F) ρ s).steps ρ s c j t x).run y) : ∃ m, y = .inr m := by
  unfold Mode.steps at h
  split_ifs at h <;> (change Next (.ask (.send _) _) y at h; cases h; exact ⟨_, rfl⟩)
theorem Tame.start (h : Tame ρ w) {y} (m : Did (F := F) ρ (.start j t) w y) :
    y = (none, w) ∨ y.1.isSome ∧ Tame ρ y.2 ∧ Began w y.2 j t := by
  obtain ⟨s, m'⟩ := m.moves
  have tidy := World.Tidy.moves h m'
  obtain ⟨S, H, U, u, u', m⟩ := m
  rw [answer_late _ _ _ (show ¬ Peeks w (.start j t) from id)] at m
  by_cases hs : w.Starts ρ j t
  swap
  · rw [answer_start_not ρ _ _ hs] at m; exact .inl (leaf_pure.1 (leaf_of_lawU H U m))
  rw [answer_start ρ _ _ hs, lawU_bind, lawU_advance_quiet (Quiet.drawn j), PMF.bind_map] at m
  obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
  obtain ⟨z, hz, e⟩ := next_of_settle m
  obtain ⟨⟨a, k⟩, rfl⟩ := first_fly (s := S t) hz
  dsimp only at e
  subst e
  refine .inr ⟨rfl, tidy, by simp [World.after, World.push], fun c j' t' => ?_, hs.1, hs.2.1⟩
  simp only [Head, World.after, World.push, getElem?_set_push]
  by_cases q : c = w.runs.length
  · simp [q, Run.fresh, eq_comm]
  · simp [q]
theorem moves_gate {v y e} (m : Did (F := F) ρ (.pass c v) w y) (hy : y.1.isSome) (hs : (seenOf w)[c]? = some (j, d, e)) :
    (honest d.1.old).head? = some j := by
  obtain ⟨S, H, U, u, u', m⟩ := m
  obtain ⟨a, ha, rfl, rfl, -⟩ := seen_some hs
  have l := leaf_of_lawU H U m
  simp only [Engine.Shared.answer, Moulin.Engine.answer, ha] at l
  split_ifs at l with q
  · exact q.1
  · rw [show y = _ from leaf_pure.1 l] at hy; cases hy
theorem Tame.echo (h : Tame ρ w) {e} (hs : (seenOf w)[c]? = some (j, d, some e)) :
    j ∉ G.C ∧ nonce d j = some c ∧ Old w d ∧ (e ≠ .one → 2 ≤ d.2.length) := by
  obtain ⟨a, ha, rfl, rfl, q⟩ := seen_some hs
  obtain ⟨⟨e', k⟩, hw, rfl⟩ := Option.bind_eq_some_iff.1 q
  have m := List.mem_of_getElem? ha
  obtain ⟨left, -, hW, -⟩ := h.waits a m _ k hw
  have l := (hW.late e rfl).2
  have ne : a.dg.2 ≠ [] := fun z => by
    by_cases q : e = .one
    · have := hW.one.1 (by rw [q]); rw [z] at this; cases this
    · have := l q; rw [z] at this; cases this
  have r := List.getLast?_eq_some_getLast ne
  obtain ⟨n1, n2⟩ := h.sane.nonce c a ha _ r
  refine ⟨(mem_sdiff.1 (h.sane.seat a m).2).2, by rw [nonce, r, Option.bind_some, n1]; rfl, fun i n hn => ?_, l⟩
  rw [nonce, r, Option.bind_some] at hn
  exact n2 i n (Sum.getLeft?_eq_some_iff.1 hn)
theorem Tame.named (h : Tame ρ w) {e} (hs : (seenOf w)[c]? = some (j, d, some e)) (he : e ≠ .one) (hj : j ∈ d.1.old) :
    ∀ i ∈ d.1.old \ G.C, Named w d i := fun i hi => by
  have l := (h.echo hs).2.2.2 he
  obtain ⟨a, ha, rfl, rfl, -⟩ := seen_some hs
  have t4 := h.late a (List.mem_of_getElem? ha) l
  rw [World.Tests, if_pos (show a.party ∈ a.dg.rid.1.old from hj)] at t4
  obtain ⟨τ, hτ, e1, e2, e3⟩ := World.isSome_tag.1 (t4 i (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩))
  have e4 : τ.dg = a.dg.rid := by
    have t1 : τ.dg.1 = a.dg.rid.1 := Digest.fst_of_near (Digest.near_of_held e3)
    rwa [Digest.held, Digest.held, if_pos (t1 ▸ (mem_sdiff.1 hi).1), if_pos (show i ∈ a.dg.rid.1.old from (mem_sdiff.1 hi).1)] at e3
  obtain ⟨n, b, r, hb, b1, b2, -, r1, -, r2, -⟩ := World.Tidy.run_of_tag h hτ (by rw [e2]; nofun)
  rw [e4, Digest.getLast_rid] at r1
  exact ⟨n, by rw [nonce, r1, Option.bind_some, ← e1, r2]; rfl, b, hb, b1.trans e1, b2.trans (by rw [e4]; rfl)⟩
theorem Tame.two (h : Tame ρ w) (hs : (seenOf w)[c]? = some (j, d, some .two)) (hj : j ∈ d.1.old) : j ∈ d.1.old \ G.C ∧
    nonce d j = some c ∧ Old w d ∧ ∀ i ∈ d.1.old \ G.C, Named w d i :=
  ⟨mem_sdiff.2 ⟨hj, (h.echo hs).1⟩, (h.echo hs).2.1, (h.echo hs).2.2.1, h.named hs nofun hj⟩
end MoulinUnaided.Whole.CrsLayer.Chain
