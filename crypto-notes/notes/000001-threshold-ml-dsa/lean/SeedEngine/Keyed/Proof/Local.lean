import SeedEngine.Keyed.Proof.Keeps
import SeedEngine.Keyed.Proof.LocalParts
/-! A party reads only the labels that it asks for, so the query form is the engine. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile}

theorem mix_self (t : G.Table) : t.mix t = t := by
  rw [← table_entries (t.mix t), ← table_entries t]
  congr 1
  funext u
  rw [table_entries, entries_mix, ite_self]

theorem table_on (s : G.Real) (t : G.Table) (P : G.Program) : (s.on t).table P = t := by
  unfold Real.table Real.on
  cases s.known <;> exact mix_self t

/-- The call moves a run of party i with the program P, or starts one. -/
def Moves (X : G.Profile) (s : G.Real) : G.Call → G.H → G.Program → Prop
  | .start i x _, j, P => j = i ∧ (s.salt i).isSome ∧ ∃ y, X.parse x = some y ∧ y.prog = P
  | .join i n .., j, P | .reply i n .., j, P | .verdict i n _, j, P =>
    j = i ∧ ∃ L, (s.runs i n = .joining L ∨ s.runs i n = .live L) ∧ L.req.prog = P
  | .peek i n _, j, P => j = i ∧ ∃ y, s.joined i n = some y ∧ y.1 = P
  | _, _, _ => False

theorem core {s : G.Real} {c : G.Call} (hc : ¬ IsFix c) (t : G.Program → G.Answers) (h : G.Table) (k : Option (G.Program → G.Table))
    (hk : k.isSome = s.known.isSome)
    (hm : ∀ i P, Moves X s c i P → P.Shape X ∧ ∀ u, Has i u.key → entries ((dressed s h k).table P) u = t P u) :
    (fun r => (r.1, dressed r.2 h k)) <$> (asks X c s).via (give t) = engine X c (dressed s h k) := by
  cases c with
  | fix k => exact absurd ⟨k, rfl⟩ hc
  | hash z => simp only [asks, hashOnly_give, engine, Functor.map_map]
  | store a l v y => simp only [asks, hashOnly_give, engine, map_pure]; rfl
  | draw i =>
    simp only [asks, hashOnly_give, engine]
    have e : (dressed s h k).known.isSome = s.known.isSome := hk
    rw [e]
    split_ifs
    · simp only [Functor.map_map]; rfl
    · rfl
  | aside i n p y =>
    simp only [asks, hashOnly_give, engine]
    have e : (dressed s h k).runs = s.runs := rfl
    rw [e]
    cases s.runs i n <;> rfl
  | result i n => simp only [asks, hashOnly_give, engine, map_pure]; rfl
  | peek i n late =>
    have e : (dressed s h k).joined = s.joined := rfl
    simp only [asks, engine, e]
    cases hj : s.joined i n with
    | none => rfl
    | some y =>
      obtain ⟨a, ea, ha⟩ := reading_give t i y.1 (fun u => ∃ U, u = .seed y.2 U) (hm i y.1 ⟨rfl, y, hj, rfl⟩).2
      have e' : (s.on a).joined = s.joined := rfl
      simp only [via_bind, ea, pure_bind, hashOnly_give, map_pure, e', hj, Option.bind_some, table_on, held_congr ha]
      rfl
  | verdict i n y =>
    have e : (dressed s h k).runs = s.runs := rfl
    simp only [asks, engine, e]
    cases hr : s.runs i n with
    | live L =>
      obtain ⟨hP, hT⟩ := hm i L.req.prog ⟨rfl, L, .inr hr, rfl⟩
      obtain ⟨a, ea, ha⟩ := reading_give t i L.req.prog L.Wants hT
      have e' : (s.on a).runs = s.runs := rfl
      simp only [via_bind, ea, pure_bind, hashOnly_give, e', hr, table_on, result_congr hP ha]
      by_cases hl : L.view.len = L.req.prog.last
      · simp only [toward_congr hP ha hl.ge]
        split_ifs <;> rfl
      · simp only [hl, false_and, if_false]
        rfl
    | _ => rfl
  | join i n y entry =>
    have e : (dressed s h k).runs = s.runs := rfl
    simp only [asks, engine, e]
    cases hr : s.runs i n with
    | joining L =>
      obtain ⟨hP, hT⟩ := hm i L.req.prog ⟨rfl, L, .inl hr, rfl⟩
      obtain ⟨a, ea, ha⟩ := reading_give t i L.req.prog (fun u => L.Wants u ∨ ∃ j, u = .join L.view.rid j i) hT
      have e' : (s.on a).runs = s.runs := rfl
      have hw : AgreeOn i L.Wants a ((dressed s h k).table L.req.prog) := ha.mono fun _ => .inl
      have hj : ∑ j ∈ L.req.prog.targets.erase i, a.join L.view.rid j i =
          ∑ j ∈ L.req.prog.targets.erase i, ((dressed s h k).table L.req.prog).join L.view.rid j i :=
        sum_congr rfl fun j hj => ha (.join L.view.rid j i) (has_pair' (ne_of_mem_erase hj)) (.inr ⟨j, rfl⟩)
      simp only [via_bind, ea, pure_bind, hashOnly_give, e', hr, table_on, hj, send_congr hP hw, held_congr (wants_seed hw)]
      split_ifs
      · simp only [map_bind, map_pure]; rfl
      · rfl
    | _ => rfl
  | reply i n x entry =>
    have e : (dressed s h k).runs = s.runs := rfl
    simp only [asks, engine, e]
    cases hr : s.runs i n with
    | live L =>
      obtain ⟨hP, hT⟩ := hm i L.req.prog ⟨rfl, L, .inr hr, rfl⟩
      dsimp only
      split_ifs
      · simp only [via_bind, hashOnly_give, map_bind]
        refine congrArg _ (funext fun o => ?_)
        cases o with
        | none => rfl
        | some v =>
          obtain ⟨a, ea, ha⟩ := reading_give t i L.req.prog (Live.Wants { L with view := v }) hT
          simp only [via_bind, ea, pure_bind, hashOnly_give, map_bind, via_pure, map_pure,
            send_congr (L := { L with view := v }) hP ha]
          rfl
      · rfl
    | _ => rfl
  | start i x priv =>
    simp only [asks, engine, via_bind, hashOnly_give]
    cases hx : X.parse x with
    | none => rfl
    | some y =>
      dsimp only
      have e₁ : (dressed s h k).salt = s.salt := rfl
      have e₂ : (dressed s h k).memory = s.memory := rfl
      have e₃ : (dressed s h k).stood = s.stood := rfl
      rw [e₁, e₂, e₃]
      split_ifs with hf
      · obtain ⟨-, hT⟩ := hm i y.prog ⟨rfl, by rw [hf.2.1]; rfl, y, hx, rfl⟩
        simp only [bind_assoc, pure_bind, map_bind]
        refine congrArg _ (funext fun rid => ?_)
        obtain ⟨a, ea, ha⟩ := reading_give t i y.prog (fun u => ∃ v, u = .join rid i v) hT
        have hj : (fun v => if v ∈ y.prog.targets ∧ v ≠ i then a.join rid i v else 0) =
            fun v => if v ∈ y.prog.targets ∧ v ≠ i then ((dressed s h k).table y.prog).join rid i v else 0 := by
          funext v
          split_ifs with c
          exacts [ha (.join rid i v) (has_pair c.2) ⟨v, rfl⟩, rfl]
        simp only [via_bind, ea, pure_bind, via_pure, map_pure, hj]
        rfl
      · rfl

/-- After a step that names no streams, the mark is that of the first state. -/
theorem map_on (s : G.Real) {c : G.Call} (hc : ¬ IsFix c) (t : G.Program → G.Answers) (T : G.Table) :
    (fun r => (r.1, r.2.on T)) <$> (asks X c s).via (give t) =
      (fun r => (r.1, dressed r.2 T (s.known.map fun _ _ => T))) <$> (asks X c s).via (give t) :=
  Ends.congr (Ends.via (known_asks s hc) _) fun r hr => by
    have : (r.2.known.map fun _ (_ : G.Program) => T) = s.known.map fun _ _ => T := by
      revert hr
      cases r.2.known <;> cases s.known <;> simp
    exact congrArg (fun k => (pure (r.1, dressed r.2 T k) : Prog G.Hash (Hash.Ans G) _)) this

theorem program_of_moves {s : G.Real} {c : G.Call} {i : G.H} {P : G.Program} (h : Moves X s c i P) : c.program X s = some P := by
  cases c with
  | start j x priv => obtain ⟨-, -, y, hy, rfl⟩ := h; simp only [Call.program, hy, Option.map_some]
  | join j n y e => obtain ⟨-, L, hL | hL, rfl⟩ := h <;> simp only [Call.program, hL]
  | reply j n y e => obtain ⟨-, L, hL | hL, rfl⟩ := h <;> simp only [Call.program, hL]
  | verdict j n y => obtain ⟨-, L, hL | hL, rfl⟩ := h <;> simp only [Call.program, hL]
  | peek j n b => obtain ⟨-, y, hy, rfl⟩ := h; simp only [Call.program, hy, Option.map_some]
  | _ => exact h.elim

theorem Inv.moves {s : G.Real} (hs : Inv X s) {c : G.Call} {i : G.H} {P : G.Program} (h : Moves X s c i P) :
    i ∉ G.corrupt ∧ s.known.isSome ∧ Parsed X P := by
  have run {n} (h : ∃ L, (s.runs i n = .joining L ∨ s.runs i n = .live L) ∧ L.req.prog = P) :
      i ∉ G.corrupt ∧ s.known.isSome ∧ Parsed X P := by
    obtain ⟨L, hL, rfl⟩ := h
    obtain ⟨a, b, x, hx⟩ := hs.runs i n L hL
    exact ⟨a, b, x, _, hx, rfl⟩
  cases c with
  | start j x priv => obtain ⟨rfl, a, y, hy, e⟩ := h; exact ⟨(hs.salt _ a).1, (hs.salt _ a).2, x, y, hy, e⟩
  | join j n y e => obtain ⟨rfl, h⟩ := h; exact run h
  | reply j n y e => obtain ⟨rfl, h⟩ := h; exact run h
  | verdict j n y => obtain ⟨rfl, h⟩ := h; exact run h
  | peek j n b => obtain ⟨rfl, y, hy, rfl⟩ := h; exact hs.joined _ n y hy
  | _ => exact h.elim

theorem stepAgrees : StepAgrees := fun G _ X t P hP s c hc hp => by
  have hc' : ¬ IsFix c := fun ⟨k, e⟩ => hc k e
  rw [map_on s hc']
  refine core hc' t _ _ (by simp) fun i P' hm => ?_
  obtain rfl := hp P' (program_of_moves hm)
  exact ⟨hP, fun u _ => congrFun ((congrArg entries (table_on s _ _)).trans (entries_table _)) u⟩

/-- One step in query form, with reads answered from t, is the step of the engine on any two tables whose mix agrees with t at
programs of the profile and labels of keys that an honest holder has. -/
theorem step (hX : X.Shaped) {s : G.Real} (hs : Inv X s) {c : G.Call} (hc : ¬ IsFix c) (t : G.Program → G.Answers) (h : G.Table)
    (k : Option (G.Program → G.Table)) (hk : k.isSome = s.known.isSome)
    (ht : s.known.isSome → ∀ P j u, Parsed X P → j ∉ G.corrupt → Has j u.key → entries (h.mix (k.getD (fun _ => h) P)) u = t P u) :
    (fun r => (r.1, dressed r.2 h k)) <$> (asks X c s).via (give t) = engine X c (dressed s h k) :=
  core hc t h k hk fun i P hm => by
    obtain ⟨a, b, p⟩ := hs.moves hm
    refine ⟨?_, fun u hu => ht b P i u p a hu⟩
    obtain ⟨x, y, hy, rfl⟩ := p
    exact hX x y hy

theorem veiled_iff {j : G.H} {a : G.KeyName} (h : Has j a) : Veiled a ↔ a ∈ hiddenKeys {G.plus} := by
  rcases a with U | b | b
  · simp [Veiled, hiddenKeys]
  all_goals
    simp only [Veiled, hiddenKeys, mem_filter, mem_univ, true_and]
    exact ⟨fun q => ⟨q, h.2⟩, And.left⟩

theorem agrees : Agrees := fun G _ X hX t h ht t₀ α A => by
  have e := serve_abs_inv (fun s : G.Real => dressed s h.table (s.known.map fun _ P => (t P).table)) (I := Inv X)
    (h := fun c s => (asks X c s).via (give t)) (h' := fun c s => (naming (fun P => (t P).table) c).serve (engine X) s)
    (fun c s hs => ?_) (fun c s hs => Ends.via (inv_asks hs c) _) A (Inv.first t₀)
  · rw [via_map, via_serve, serve_via]
    refine Eq.trans ?_ (congrArg (Prod.fst <$> ·) e)
    simp only [Functor.map_map]
  · by_cases hc : IsFix c
    · obtain ⟨k, rfl⟩ := hc
      simp only [asks, hashOnly_give, engine, naming, serve_call, map_pure, dressed]
      cases s.known <;> rfl
    · have n : naming (fun P => (t P).table) c = call c := by
        cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
      rw [n, serve_call, ← step hX hs hc t _ _ (by simp) fun q P j u _ _ hj => ?_]
      · refine Ends.congr (Ends.via (known_asks s hc) _) fun r hr => ?_
        have : (r.2.known.map fun _ P => (t P).table) = s.known.map fun _ P => (t P).table := by
          revert hr
          cases r.2.known <;> cases s.known <;> simp
        exact congrArg (fun k => (pure (r.1, dressed r.2 h.table k) : Prog G.Hash (Hash.Ans G) _)) this
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 q
        simp only [hk, Option.map_some, Option.getD_some, entries_mix, entries_table]
        split_ifs with v
        exacts [(ht P u ((veiled_iff hj).1 v)).symm, rfl]

end SeedEngine.Keyed.Proof
