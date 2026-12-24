import MoulinUnaided.Proof.Whole.Flat.KeyUpAdd
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Kinds
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {β γ : Type} {O : (z : Ora) → z.Ans} {x : Lanes} {m : Marks G} {z : State G} {t : Bool → State G}

theorem couples_draw (p : PMF β) {f f' : β → X γ} {R : γ → γ → Prop} (h : ∀ a, Couples (fixed O (f a)) (fixed O (f' a)) R) :
    Couples (fixed O (sample p >>= f)) (fixed O (sample p >>= f')) R :=
  (Couples.same p).bind fun a _ e => e ▸ h a
theorem couples_if {c c' : Prop} {d : Decidable c} {d' : Decidable c'} {p p' : X γ} {a a' : γ} {R : γ → γ → Prop} (e : c' ↔ c)
    (h : c → Couples (fixed O p) (fixed O p') R) (h' : R a a') :
    Couples (fixed O (@ite _ c d p (pure a))) (fixed O (@ite _ c' d' p' (pure a'))) R := by
  by_cases hc : c
  exacts [by rw [if_pos hc, if_pos (e.2 hc)]; exact h hc, by rw [if_neg hc, if_neg (mt e.1 hc)]; exact .pure h']
theorem Seven.key (h : Seven m.gates x z t) {key : StoredShare} (lt : key.run < m.gates.length) :
    (t (m.gs.side key.run)).sh (m.gs.record key) = z.sh key ∧ (t (m.gs.side key.run)).sq (m.gs.record key) = z.sq key ∧
    ∀ P, (t (m.gs.side key.run)).Takes P (m.gs.record key) ↔ z.Takes P key := by
  have hp : (m.gs.pick (m.gs.side key.run) key.run).isSome := Gates.pick_isSome.2 ⟨lt, rfl⟩
  refine ⟨(h.2 _).sh hp, (h.2 _).sq hp, fun P => ?_⟩
  simp only [State.Takes, (h.2 _).mem_recs hp]; rfl
theorem Seven.taken (h : Seven m.gates x z t) {key : StoredShare} {P} (hk : z.Takes P key) (ne : (P \ G.C).Nonempty) :
    ∃ g, m.gates[key.run]? = some g ∧ g.key = key.of ∧ m.gs.side key.run = g.side :=
  let ⟨j, hj⟩ := ne; let ⟨g, e, k⟩ := h.1.recs _ (hk.2.2 j hj); ⟨g, e, k, Gates.side_of e⟩
theorem held_past (z : State G) (e : z.held z.runs.length = 0) : z.held = update z.held z.runs.length 0 := by rw [← e, update_eq_self]
theorem makes_le (gs : Gates G) (s : Bool) : gs.countP (fun g => g.side = s && g.makes) ≤ gs.countP (·.makes) :=
  List.countP_mono_left fun _ _ e => (Bool.and_eq_true_iff.1 e).2
theorem upEnter : UpEnter := fun G O m x z t rid ⟨⟨kind⟩, told, shares, given, wide⟩ h => by
  have mk : z.made = m.gates.countP (·.task.kind matches .make _) := h.1.made
  have bt := h.1.batches
  have hd := h.1.hands
  refine ⟨fun full => ?_, fun holds full ne => ?_⟩
  · unfold Join.enter
    rw [if_neg]; · rfl
    cases kind
    · exact fun k => absurd (mk ▸ k) (not_lt.2 full)
    · exact fun k => absurd (bt ▸ k.2.1) (not_lt.2 full)
    · exact fun k => absurd (hd ▸ k.2.1) (not_lt.2 full)
  cases kind with
  | make ρ =>
    have lt : z.made < G.R := mk ▸ not_le.1 full
    have own := (h.2 (decide (lane G ρ = x.1))).made
    refine couples_if (iff_of_true ((own ▸ makes_le ..).trans_lt (h.1.made ▸ lt)) lt) (fun _ => .pure ⟨rfl, nofun, fun _ => ⟨?_, ?_⟩⟩)
      ⟨rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩
    · refine h.add (g := ⟨_, _, _, _⟩) (f := true) ⟨rfl, rfl, rfl, if_pos trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨?_, rfl, rfl, if_pos trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨?_, rfl, rfl⟩ (.inl ⟨rfl, ?_, rfl, _, _, _, rfl, rfl⟩) (fun j => ?_) fun j => ?_
      · simp only [Gates.run, List.getElem?_concat_length, Option.elim]
        exact congrArg (fun k => _ ++ [Run.keygen k ρ rid]) own
      · exact mk
      · rfl
      · dsimp only; split_ifs <;> trivial
      · dsimp only; split_ifs <;> rfl
    · exact ⟨List.length_append, rfl, rfl, rfl, rfl⟩
  | batch P home no K =>
    obtain ⟨sh, sq, tk⟩ := h.key holds.2
    have cap := (h.2 (m.gs.side (recOf no).run)).caps.1
    have lt : z.batches < G.B := bt ▸ not_le.1 full
    simp only [Join.enter, aim, Join.Takes]
    refine couples_if (by
      rw [recOf_number]
      exact and_congr_right' (and_congr (iff_of_true (cap.trans_lt lt) lt) (and_congr_left' (tk P)))) (fun k => ?_)
      ⟨rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩
    rw [recOf_number]
    obtain ⟨g, hg, key, side⟩ := h.taken k.2.2.1 ne
    refine couples_draw _ fun ⟨π, π'⟩ => couples_draw _ fun dth => .pure ⟨?_, nofun, fun _ => ⟨?_, List.length_append, rfl, rfl, rfl, rfl⟩⟩
    · simp only [State.addBatch, State.start, State.entry]; erw [sh]; rfl
    · simp only [Marks.pass, hg, Option.elim]
      refine h.add (g := ⟨_, _, _, _⟩) (f := false) (H := 0)
        ⟨rfl, rfl, held_past _ (h.1.held _ h.1.length.ge), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨?_, ?_, held_past _ ((h.2 _).held' _ ((h.2 _).length h.1).ge), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨key.symm, rfl, nofun, Gates.Wrote.append ⟨g, hg, key⟩⟩ (.inr ⟨nofun, g, List.mem_of_getElem? hg, rfl, rfl, side⟩) (fun j => ?_) fun j => ?_
      · simp only [Gates.run, Gates.record_append holds.2]; rfl
      · simp only [State.addBatch, State.start]; erw [sq]; rfl
      · dsimp only; split_ifs <;> first | trivial | exact nofun
      · dsimp only; split_ifs <;> rfl
  | hand P home no ρ =>
    obtain ⟨sh, sq, tk⟩ := h.key holds.2
    have cap := (h.2 (m.gs.side (recOf no).run)).caps.2.1
    have lt : z.reshares < G.Rh := hd ▸ not_le.1 full
    simp only [Join.enter, aim, Join.Takes]
    refine couples_if (by
      rw [recOf_number]
      exact and_congr_right' (and_congr (iff_of_true (cap.trans_lt lt) lt) (and_congr_left' (tk P)))) (fun k => ?_)
      ⟨rfl, fun _ => ⟨rfl, rfl⟩, nofun⟩
    rw [recOf_number]
    obtain ⟨g, hg, key, side⟩ := h.taken k.2.2.1 ne
    refine couples_draw _ fun π => .pure ⟨?_, nofun, fun _ => ⟨?_, List.length_append, rfl, rfl, rfl, rfl⟩⟩
    · simp only [State.addReshare, State.start, State.entry, State.keep]; erw [sh]; rfl
    · simp only [Marks.pass, hg, Option.elim]
      refine h.add (g := ⟨_, _, _, _⟩) (f := true) ⟨rfl, rfl, rfl, if_pos trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨?_, rfl, rfl, if_pos trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        ⟨key.symm, rfl, nofun, Gates.Wrote.append ⟨g, hg, key⟩⟩ (.inr ⟨nofun, g, List.mem_of_getElem? hg, rfl, rfl, side⟩) (fun j => ?_) fun j => ?_
      · simp only [Gates.run, Gates.record_append holds.2]; rfl
      · dsimp only; split_ifs <;> first | trivial | exact nofun
      · dsimp only; split_ifs <;> rfl
end MoulinUnaided.Whole.Marking.Spot.Kinds
