import MoulinUnaided.Proof.Box.KeepWaveFacts
import MoulinUnaided.Proof.Box.KeepWaveFrame
open Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Keep MoulinUnaided.Box.KeepWave
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {D : Duo G} {s : State G} {c : ℕ} {a : Request G} {u : Run G} {P : Finset (Party G)} {key : StoredShare}

namespace KeepWave
theorem all_inWave {P : State G → Prop} {f : Run G → Request G → X (Option (Msg × State G))} (h : P s)
    (h' : ∀ u a, s.requests[c]? = some a → s.runs[a.run]? = some u → All (fixed O (f u a)) fun o => P (o.elim s (·.2))) :
    All (fixed O (s.inRequest c f)) fun o => P o.2 := by
  unfold State.inRequest
  cases e : s.requests[c]? with
  | none => exact All.pure h
  | some a =>
    rw [Option.elim, State.inRun, fixed_tried]
    refine All.map ?_
    cases e' : s.runs[a.run]? with
    | none => exact All.pure h
    | some u => exact h' u a e e'
theorem row_eq (F : D.Facts O) {r : ℕ} (e : D.1.s.runs[r]? = some (.batch P key)) :
    (D.holder key.of).cls.row = (Run.batch P key).row := congrArg Moulin.Proof.Class.row (F.runs r _ e).cls
end KeepWave

theorem keeps_turn (F : D.Facts O) (x : Item G) (n : ∀ u a ts y, D.1.s.led c = some (u, a) → a.attempts = .four ts → x ≠ .four y) :
    All (fixed O (answer (.turn c x) D.1.s)) fun o => (D.set o.2).Facts O := by
  refine all_inWave (P := fun s => (D.set s).Facts O) F fun u a ha e => ?_
  have am := List.mem_of_getElem? ha
  have wavy (y : Item G) : ∃ ts m, .request ts m ∈ y :: a.seen := let ⟨ts, m, h⟩ := F.wavy a am; ⟨ts, m, List.mem_cons_of_mem _ h⟩
  have cons {α : Type} {y : α} {l : List α} {p : α → Prop} (h : p y) : ∀ x ∈ y :: l, x ∈ l ∨ p x := fun x hx =>
    (List.mem_cons.1 hx).elim (fun z => .inr (z ▸ h)) .inl
  unfold State.turn
  dsimp only
  split
  · next y ts ht =>
    rw [fixed_bind, fixed_each_pure O (a := fun b i => (ts (b, i)).bind fun t =>
      (O.pick u.row a.A a.mu (wTilde u.row a.A t.rows.test.tie (y (b, i)))).map (·.c)) fun b => fixed_each_pure O fun i => by
        cases ts (b, i) with
        | none => rfl
        | some t => rw [Option.elim, fixed_map, fixed_steer, PMF.pure_map]; rfl, PMF.pure_bind]
    refine All.pure ?_
    split_ifs
    · exact F.of_turn ha (List.Subset.refl _) (fun _ => .inl) rfl rfl rfl rfl (wavy _) id fun P key e l =>
        (F.waved a am P key e l).ended ht _ _
    · refine F.of_turn ha (List.subset_cons_self ..) (cons ⟨rfl, nofun⟩) rfl rfl rfl rfl (wavy _) id fun P key e' l => ?_
      cases e.symm.trans e'
      exact (F.waved a am P key e l).picked ht (fun i t hi => by rw [uncurry, show ts (i.1, i.2) = some t from hi]; rfl)
        (fun i t => ∑ g, (digitLine (t.rows.digit g) (a.dw i) g).sigma (y i g)) _
  · next ht =>
    exact All.pure (F.of_turn ha (List.subset_cons_self ..) (cons ⟨rfl, nofun⟩) rfl rfl rfl rfl (wavy _) id fun P key e l =>
      (F.waved a am P key e l).gated ht _ _ _)
  · next ht =>
    refine All.pure (F.of_turn ha (List.Subset.refl _) (fun _ => .inl) rfl rfl rfl rfl (wavy _) id fun P key e' l => ?_)
    exact absurd rfl (n _ a _ _ (led_iff.2 ⟨ha, e', l⟩) ht)
  · exact All.pure F

theorem keeps_cover (F : D.Facts O) (ha : D.1.s.requests[c]? = some a) (e : D.1.s.runs[a.run]? = some (.batch P key))
    (l : lead P = some a.party) {ts} (ht : a.attempts = .four ts) (y) :
    All (onBox G O (D.1.cover (.batch P key) c a y ts) D.2) fun r => Duo.Facts O (r.1.2, r.2) := by
  have am := List.mem_of_getElem? ha
  have w := F.waved a am P key e l
  have lt := (F.has e).lt
  have hk := Duo.holder_at lt
  let N (_ : Tn) (τ : Moulin.Proof.Box.Attempt) (x : Moulin.Proof.Box.Stage) : Prop := (τ.stage matches .gated ..) ∨ x = τ.stage
  rw [Sim.cover, onBox_map]
  refine All.map ((onTries_all (fun S l => ∃ t', l = D.2.set key.of { D.holder key.of with tries := t' } ∧
    Moves a.run S N (D.holder key.of).tries t' ∧ t'.mus = (D.holder key.of).tries.mus) (fun _ _ => True) (fun _ _ => trivial)
    ?_ ⟨_, (set_again hk).symm, .refl, rfl⟩).mono ?_)
  · rintro S i ⟨t, ch⟩ _ n - - ⟨t', rfl, mv, mus⟩
    have last (z : Option (Vec 5 Fq)) (l) : All (onBox G O (z.elim (sample (unif _))
        fun z => pure (answered (t.y1 + z) a.ks ch + coverOn t.cover (y i))) l) (·.2 = l) := by
      cases z
      · exact All.map (All.any fun _ => rfl)
      · exact All.pure rfl
    have skip := mv.skip n fun _ _ => .inr rfl
    dsimp only
    split_ifs
    · rw [onBox_bind]
      refine (next3_all (set_at hk _) none).bind fun r hr => (last _ _).mono fun r' hr' => ⟨?_, trivial⟩
      rcases hr with hr | ⟨τ, hτ, g, hr⟩ <;> rw [hr', hr]
      · exact ⟨t', rfl, skip, mus⟩
      · exact ⟨_, List.set_set .., mv.put n ((mv.other _ i fun z => n z.2).symm.trans hτ) (.inl g) rfl, mus⟩
    · exact (last none _).mono fun r hr => ⟨⟨t', hr, skip, mus⟩, trivial⟩
  · rintro ⟨o, _⟩ ⟨⟨t', rfl, mv, mus⟩, -⟩
    refine F.of_wave ha e rfl rfl rfl rfl mv (fun i hi => ⟨l, (w.late i ?_).1⟩) (fun _ _ _ => rfl) (List.Subset.refl _)
      (fun _ => .inl) rfl rfl rfl rfl (let ⟨ts, m, h⟩ := F.wavy a am; ⟨ts, m, List.mem_cons_of_mem _ h⟩) id (.inl mus) fun _ => ?_
    · rw [ht]; exact Option.isSome_of_isSome_bind (mem_filter.1 hi).2
    refine w.covered (by rfl) (by rfl) fun i hi => ⟨?_, rfl, fun x hx => ?_⟩
    · obtain ⟨x, hx⟩ := w.boxed i hi
      obtain ⟨-, x', -, -, z⟩ := mv.duo lt hx
      exact congrArg (·.y) z
    · obtain ⟨st, x', z, z', -⟩ := mv.duo lt hx
      exact ⟨x', z', z.elim (fun z => st ▸ z.2) fun z => .inr z.2⟩

theorem keeps_reply (F : D.Facts O) (c : ℕ) (x : Item G) : Keeps O D (.turn c x) := by
  refine keeps_of_all ?_
  rcases judged_turn (m := D.1) (c := c) (ok := D.Valid) x with ⟨u, a, ts, y, e, t, rfl, j⟩ | ⟨n, j⟩
  · obtain ⟨e1, e2, e3⟩ := led_iff.1 e
    obtain ⟨P, key, e'⟩ := F.started a (List.mem_of_getElem? e1)
    cases e2.symm.trans e'
    rw [fixed_both, j]
    exact All.map (keeps_cover F e1 e2 e3 t y)
  · rw [both_play O j]
    exact All.map (keeps_turn F x n)
end MoulinUnaided.Box
