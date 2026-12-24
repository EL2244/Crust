import Moulin.JFaceD
/-! The public successor keeps the invariant and gives the face. -/
namespace Threshold.Moulin
open E2E E2E.RO Fields MM Spec Classical
variable {o : Ops} {U : Setup} {P : SP} {π : Pub} {e : Entry} {inp msg : Bytes} {x : Nxt}

theorem no_rid (hr : π.rid.isSome) {q : Prop} (c : π.rid = none) : q := by rw [c] at hr; cases hr
theorem no_cs (hc : π.cs = none) {q : Prop} {cs} (c : π.cs = some cs) : q := by rw [c] at hc; cases hc
theorem not_ready {cs} (hc : π.cs = some cs) (h : π.hd.kind = .batch → cs.length ≠ (U.par π.hd).k + 9) : ¬ Ready U π :=
  fun ⟨_, a, b, c⟩ => by rw [hc] at a; cases a; exact h b c
theorem Nx.pinv (hI : PInv U π) (h : Nx U π inp msg e x) : PInv U x.1 := by
  cases h with
  | report | close | handed => exact hI
  | first rid rc th h =>
    exact ⟨hI.task, nofun, fun _ _ => ⟨rfl, Nat.zero_le _, fun _ => stop_pos _ _⟩, fun _ => no_cs (hI.fresh h).1, hI.idle, hI.spent⟩
  | run c th hr hc hs hn =>
    refine ⟨hI.task, no_rid hr, fun _ _ => ?_, fun _ => no_cs hc, hI.idle, hI.spent⟩
    have := hI.run hr hc
    dsimp only
    rw [List.length_append, List.length_singleton]
    exact ⟨by omega, by omega, fun k => by have : π.tr.length + 1 ≠ _ := fun e => hn ⟨e, k⟩; omega⟩
  | pass c th hr hc hp hk =>
    refine ⟨hI.task, no_rid hr, fun _ => nofun, fun cs z => ?_, fun _ => hI.idle fun ⟨_, a, _⟩ => no_cs hc a, hI.spent⟩
    cases z
    have := hI.run hr hc; have b := stop_batch hk hp.2; have k := fun z => stop_keygen (R := U.par π.hd) z π.i
    dsimp only
    rw [List.length_append, List.length_singleton]
    exact ⟨hp.2, by omega, .inl (by omega), fun _ => by omega, fun z => by have := k z; omega,
      fun z => z.elim (absurd · hk) fun z => by have := k z.1; omega⟩
  | moved c th hr hc hp hk =>
    refine ⟨hI.task, no_rid hr, fun _ => nofun, fun cs z => ?_, fun _ => hI.idle fun ⟨_, a, _⟩ => no_cs hc a, hI.spent⟩
    cases z
    have := hI.run hr hc
    dsimp only
    rw [List.length_append, List.length_singleton, hk]
    exact ⟨hp.2, by omega, .inl (by omega), nofun, nofun, fun _ => (hI.task (by rw [hk]; decide)).1⟩
  | post cs c th hr hc h =>
    obtain ⟨a1, a2, a3, -⟩ := hI.post cs hc
    have n : π.hd.kind = .batch → cs.length ≠ (U.par π.hd).k + 9 := fun z => by
      rcases h with h | h
      · rw [h.1] at z; cases z
      · omega
    refine ⟨hI.task, no_rid hr, fun _ => nofun, fun _ z => ?_, fun _ => hI.idle (not_ready hc n), hI.spent⟩
    cases z
    dsimp only
    rw [List.length_append, List.length_singleton]
    have a := a3.resolve_right fun z => n z.1 z.2.1
    rcases h with ⟨k, h⟩ | ⟨k, h⟩ <;> rw [k]
    · exact ⟨a1, by omega, .inl (by omega), nofun, fun _ => by omega, fun z => z.elim nofun fun z => by omega⟩
    · exact ⟨a1, by omega, .inl (by omega), fun _ => by omega, nofun, fun z => z.elim nofun fun z => nomatch z.1⟩
  | write cs c th k hr hc hk h =>
    obtain ⟨a1, a2, a3, -⟩ := hI.post cs hc
    have n : π.hd.kind = .batch → cs.length ≠ (U.par π.hd).k + 9 := fun z => by rw [hk] at z; cases z
    refine ⟨hI.task, no_rid hr, fun _ => nofun, fun _ z => ?_, fun _ => hI.idle (not_ready hc n), hI.spent⟩
    cases z
    dsimp only
    rw [List.length_append, List.length_singleton, hk]
    have a := a3.resolve_right fun z => n z.1 z.2.1
    exact ⟨a1, by omega, .inl (by omega), nofun, fun _ => by omega, fun _ => rfl⟩
  | ready cs c th st un wh hr hc hk h =>
    obtain ⟨a1, a2, a3, -⟩ := hI.post cs hc
    have l : (cs ++ [c]).length = (U.par π.hd).k + 9 := by rw [List.length_append, h]; rfl
    refine ⟨hI.task, no_rid hr, fun _ => nofun, fun _ z => ?_, fun z => absurd ⟨_, rfl, hk, l⟩ z, fun φ m => ?_⟩
    · cases z
      dsimp only
      have a := a3.resolve_right fun z => by omega
      exact ⟨a1, by omega, .inr ⟨hk, l, by omega⟩, fun _ => by omega, by rw [hk]; nofun, by rw [hk]; exact fun z => z.elim nofun fun z => nomatch z.1⟩
    · rw [show _ = π.ph from rfl, (hI.idle (not_ready hc fun _ => by omega)).2] at m; cases m
  | begin φ hr h hm hu hφ =>
    refine ⟨hI.task, hI.fresh, hI.run, hI.post, fun z => absurd h z, fun ψ m => ?_⟩
    rcases List.mem_append.1 m with m | m
    · exact ⟨(hI.spent ψ m).1, (hI.spent ψ m).2.1, fun a z c => (hI.spent ψ m).2.2 a z (List.mem_filter.1 c).1⟩
    · cases List.mem_singleton.1 m
      exact ⟨hφ.2.1 ▸ hm, by omega, fun a z c => of_decide_eq_true (List.mem_filter.1 c).2 (hφ.1 ▸ z)⟩
  | go φ th L hφ ho hr hL =>
    refine ⟨hI.task, hI.fresh, hI.run, hI.post, fun z => absurd (ready_of_phase hI hφ).1 z, fun ψ m => ?_⟩
    have s := hI.spent φ (List.mem_of_getElem? hφ)
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact hI.spent ψ m
    · exact ⟨s.1, by dsimp only; omega, s.2.2⟩
  | gate φ hφ ho hr =>
    refine ⟨hI.task, hI.fresh, hI.run, hI.post, fun z => absurd (ready_of_phase hI hφ).1 z, fun ψ m => ?_⟩
    have s := hI.spent φ (List.mem_of_getElem? hφ)
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact hI.spent ψ m
    · exact ⟨s.1, Nat.le_succ 3, s.2.2⟩
  | stop φ hφ | ends φ hφ =>
    refine ⟨hI.task, hI.fresh, hI.run, hI.post, fun z => absurd (ready_of_phase hI hφ).1 z, fun ψ m => ?_⟩
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact hI.spent ψ m
    · exact hI.spent φ (List.mem_of_getElem? hφ)
  | free φ j hφ =>
    refine ⟨hI.task, hI.fresh, hI.run, hI.post, fun z => absurd (ready_of_phase hI hφ).1 z, fun ψ m => ?_⟩
    have k : ∀ χ ∈ π.ph, ∀ a ∈ χ.I, a ∉ returns (π.ph.flatMap (·.I)) π.unused φ.I j := fun χ m a z c =>
      (List.mem_append.1 c).elim ((hI.spent χ m).2.2 a z) fun c =>
        (of_decide_eq_true (List.mem_filter.1 c).2).1 (List.mem_flatMap.2 ⟨χ, m, z⟩)
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact ⟨(hI.spent ψ m).1, (hI.spent ψ m).2.1, k ψ m⟩
    · have m := List.mem_of_getElem? hφ
      exact ⟨(hI.spent φ m).1, (hI.spent φ m).2.1, k φ m⟩

noncomputable def Pub.face (π : Pub) : Face :=
  ⟨π.hd, π.name, π.i, π.keyed, π.rid.isSome, π.round, if π.cs = none then π.tr.length else 0, π.cs.map (·.length),
    π.ph.map fun φ => (φ.I, φ.r, φ.picks.length, φ.over)⟩
theorem face_pub (P : SP) : face P = (pub P).face := by
  simp only [face, pub, Pub.face, List.length_map, List.map_map]; rfl
theorem face_at {t : Nat} {φ : RPhase} (h : π.ph[t]? = some φ) : π.face.phases.getD t ([], 0, 0, true) = (φ.I, φ.r, φ.picks.length, φ.over) := by
  simp only [Pub.face, List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some, Option.getD_some]
theorem Nx.face (hI : PInv U π) (h : Nx U π inp msg e x) {a : RAns K} (ha : Is P e x.2.1 a) {went : Bool}
    (hw : e = .step ∨ e = .phase ∨ e = .free → went = true) :
    ((e = .close ∨ x.2.1 = .report) ∧ (advance U π.face e inp went a).up = true ∨ x.1.face = advance U π.face e inp went a) ∧
      writes π.face e a = x.2.2.isSome := by
  cases h with
  | first rid rc th h =>
    obtain ⟨m, g, z, rfl, -⟩ := ha
    exact ⟨.inr (by simp only [advance, Pub.face, (hI.fresh h).2.2]; rfl), rfl⟩
  | run c th hr hc hs hn =>
    obtain ⟨_, _, _, rfl, -⟩ := ha
    refine ⟨.inr (by simp [advance, Pub.face, hc, hn]), decide_eq_false fun z => ?_⟩
    simp only [Pub.face, hc, Option.map_none, if_true] at z
    rcases z.2 with z | z
    · cases z.2
    · have s := stop_move (R := U.par π.hd) (i := π.i) z.1
      by_cases k : (U.par π.hd).keeps π.i
      · exact hn ⟨by have := s.1 k; omega, k⟩
      · have := s.2 k; omega
  | pass c th hr hc hp hk =>
    obtain ⟨_, _, _, rfl, -⟩ := ha
    exact ⟨.inr (by simp [advance, Pub.face, hc, hp]), by simp [writes, Pub.face, hc, hk]⟩
  | moved c th hr hc hp hk =>
    obtain ⟨_, _, _, rfl, -⟩ := ha
    have s := (stop_move (R := U.par π.hd) (i := π.i) hk).1 hp.2
    have t := (hI.task (by rw [hk]; decide)).1
    exact ⟨.inr (by simp [advance, Pub.face, hc, hp]), by simp [writes, Pub.face, hc, hk, t]; omega⟩
  | post cs c th hr hc h =>
    obtain ⟨_, _, _, rfl, -⟩ := ha
    refine ⟨.inr (by simp [advance, Pub.face, hc]), ?_⟩
    rcases h with ⟨k, h⟩ | ⟨k, h⟩ <;> simp [writes, Pub.face, hc, k]
    omega
  | write cs c th k hr hc hk h =>
    obtain ⟨_, _, _, rfl, -⟩ := ha
    exact ⟨.inr (by simp [advance, Pub.face, hc]), by simp [writes, Pub.face, hc, hk, h]⟩
  | ready cs c th st un wh hr hc hk h =>
    cases ha
    exact ⟨.inr (by simp [advance, Pub.face, hc, hk, h, hw (.inl rfl)]), rfl⟩
  | report hr =>
    obtain ⟨_, _, rfl⟩ := ha
    exact ⟨.inl ⟨.inr rfl, hr⟩, rfl⟩
  | begin φ hr h hm hu hφ =>
    obtain ⟨m, g, z, rfl, -⟩ := ha
    exact ⟨.inr (by simp [advance, Pub.face, hφ]), by simp [writes]⟩
  | go φ th L hφ ho hr hL =>
    obtain ⟨m, g, z, rfl, -⟩ := ha
    refine ⟨.inr ?_, rfl⟩
    simp only [advance, face_at hφ, if_pos hr]
    simp only [Pub.face, List.map_set, ho, hr, hL]
  | gate φ hφ ho hr =>
    obtain ⟨m, g, z, rfl, -⟩ := ha
    refine ⟨.inr ?_, rfl⟩
    simp only [advance, face_at hφ, if_neg hr]
    simp only [Pub.face, List.map_set, ho]
  | stop φ hφ =>
    cases ha
    refine ⟨.inr ?_, rfl⟩
    simp only [advance, face_at hφ, hw (.inr (.inl rfl)), if_true]
    simp only [Pub.face, List.map_set]
  | ends φ hφ =>
    cases ha
    refine ⟨.inr ?_, rfl⟩
    simp only [advance, face_at hφ, hw (.inr (.inr rfl)), if_true]
    simp only [Pub.face, List.map_set]
  | free φ j hφ =>
    obtain ⟨m, g, z, rfl, -⟩ := ha
    refine ⟨.inr ?_, rfl⟩
    simp only [advance, face_at hφ, hw (.inr (.inr rfl)), if_true]
    simp only [Pub.face, List.map_set]
  | close hr hc h =>
    obtain ⟨_, _, _, rfl, -⟩ := ha
    exact ⟨.inl ⟨.inl rfl, hr⟩, by simp [writes]⟩
  | handed hr => cases ha; exact ⟨.inr rfl, rfl⟩

/-- What the model logs for the successor x. -/
noncomputable def logP (o : Ops) (π : Pub) (e : Entry) (inp msg : Bytes) (x : Nxt) : List REv :=
  let rid := π.rid.getD default
  match x.2.1 with
  | .sealed => if e = .close then [.failed π.hd rid π.i]
      else if e = .begin then .begun π.hd rid π.i π.th (codesOf inp) msg ::
        (codesOf inp).map fun a => .started rid π.i a (pubH o (.sign π.th (codesOf inp) msg))
      else .tagged π.hd rid π.i x.1.round x.1.th :: (x.2.2.map (.wrote π.hd π.p)).toList
  | _ => []
theorem logOf_goes {r : Res} (g : Goes U P e r x) : logOf o P e inp msg r = logP o (pub P) e inp msg x := by
  obtain ⟨π', d, k⟩ := x
  obtain ⟨a, Q, f⟩ := r
  have h1 := g.pub; have h2 := g.ans; have h3 := g.file
  dsimp only at h1 h2 h3
  subst h1 h3
  cases d with
  | quiet => cases h2; rfl
  | report => obtain ⟨_, _, rfl⟩ := h2; rfl
  | sealed => obtain ⟨_, _, _, rfl, -⟩ := h2; cases f <;> rfl
  | msg n => obtain ⟨_, _, _, rfl, -⟩ := h2; rfl
theorem logOf_dies {r : Res} (d : Dies P r) : logOf o P e inp msg r = [] := by
  obtain ⟨a, Q, f⟩ := r
  rcases d.1 with h | ⟨j, h⟩ <;> cases h <;> rfl
end Threshold.Moulin
