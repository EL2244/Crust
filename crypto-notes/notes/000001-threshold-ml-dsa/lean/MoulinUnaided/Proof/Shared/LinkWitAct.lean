import MoulinUnaided.Proof.Shared.LinkWitCom
open Common MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Engine.Shared.Carry
open Classical Finset MoulinUnaided.Engine.Witness.Walk MoulinUnaided.Engine.Witness.Enter
open Common (ofCoins Two)
open MoulinUnaided.Whole.SeedLayer (Taking lower)
open MoulinUnaided.Whole.CrsLayer (Block Tell)
open MoulinUnaided.Whole.LatticeCommit (seenOf ComKeys)
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α α' β : Type} {W : Keyed F α} {K : Taking F.numbered α'} {ρ : Moulin.Engine.Rules G}
  {OK : (z : W.K.Z) → W.K.V z} {OK' : (z : K.Z) → K.V z} {OG : Moulin.Engine.Point G → Moulin.Engine.Val G} {b₀ : Block} {s : Moulin.Engine.Crs G} {D : Finset (Fin 256)}
  {name : Moulin.Engine.Digest G → Moulin.Engine.Piece} {gate : ℕ → ℕ} {P : W.K.σ → K.σ → Prop} (H : Pair ρ OK OK' b₀ name P) {ts : List (Moulin.Engine.Task G)}
  {u u₁ : Notes G} {w : Moulin.Engine.World G} {z : W.K.σ} {v : Ledger G} {z' : K.σ} (B : Beside D gate P ts u w z v z')
  {t : Moulin.Engine.World G × W.K.σ} {c : ℕ}
variable (ρ b₀ s) in
def Reads (x : Moulin.Engine.Task G) : Prop := ∀ j, steps (Moulin.Engine.scene ρ.numbered (b₀.str b₀) (x.at 0)) j = steps (Moulin.Engine.scene ρ s x) j
theorem lookup_ofFn {β : Type} (f : Fin 4 → β) (l : List ((ℕ × Fin 4) × β)) (c' : ℕ) (n : Fin 4) :
    (List.ofFn (fun e => ((c, e), f e)) ++ l).lookup (c', n) = if c' = c then some (f n) else l.lookup (c', n) := by
  have b (x y : Fin 4) : ((c', x) == (c, y)) = decide (c' = c ∧ x = y) := Bool.eq_iff_iff.2 (by simp)
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, List.lookup_cons, b]
  by_cases e : c' = c
  · fin_cases n <;> simp [e]
  · simp [e]
include H B
theorem start_both {j x y} (hx : w.runs.length < t.1.runs.length → Fit D gate v x ∧ Reads ρ b₀ s x)
    (h : Tells W ρ s OK OG (old ρ name (.move (.start j x)) u) (w, z) (y, u₁) t) :
    Ends ρ OK' OG b₀ D gate P (new ρ D name gate (.move (.start j x)) v) v w z' y ts u₁ t := by
  have made : v.notes.made = u.made := by rw [B.notes]; rfl
  simp only [old, Whole.LatticeCommit.layer] at h
  simp only [new, Whole.CrsLayer.layer]
  split at h
  · obtain ⟨e, rfl⟩ := under_pure.1 h
    cases e
    exact ⟨v, z', by rw [if_pos (by rw [made, ← or_assoc]; exact .inl ‹_›)]; exact .pure _, B, List.prefix_rfl⟩
  rename_i free
  obtain ⟨_, _, h1, h2⟩ := under_bind.1 h
  obtain ⟨rfl, rfl⟩ := told_look h1
  obtain ⟨y₀, ⟨w₁, z₁⟩, h3, h4⟩ := under_bind.1 h2
  obtain ⟨e, S⟩ := goes_start.1 (told h3)
  dsimp only at e S
  subst e
  have len : (seenOf (world w)).length = w.runs.length := by simp [seenOf, world]
  rcases id S with ⟨no, rfl, rfl⟩ | ⟨yes, d, r, r1, r2, ey, ew⟩
  · obtain ⟨e, rfl⟩ := under_pure.1 h4
    cases e
    refine ⟨v, z', ?_, B, List.prefix_rfl⟩
    split
    · exact .pure _
    rcases v.source D gate x with _ | o
    · exact .pure _
    refine say_look.bind ((say_start (y := none) o (goes_start.2 ⟨rfl, .inl ⟨?_, rfl, rfl⟩⟩)).bind (.pure _))
    intro k
    cases o <;> simp only [Opens, at_ok, at_old, at_new, at_to, len_world, count_world] at k <;> exact no k
  have runs : w₁.runs = w.runs ++ [land (fresh j x d) r] := by rw [ew, put_runs]; simp
  have et : t.1 = w₁ ∧ t.2 = z₁ := by
    rcases y₀ with _ | b
    · rw [(under_pure.1 h4).2]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, h5, h6⟩ := under_bind.1 h4
      rw [(under_pure.1 h6).2, (under_sample.1 h5).2]; exact ⟨rfl, rfl⟩
  obtain ⟨⟨o, ho, zero⟩, rd⟩ := hx (by rw [et.1, runs]; simp)
  have mv : Says ρ OK' OG b₀ D (call (Tell.start j (x.at (moment o)) o)) (ground D (world w) z') y₀ (ground D (world w₁) z') :=
    say_start o (zero ▸ goes_start.2 ⟨rfl, S.world rfl fun _ => rd j⟩)
  have go : ¬ (j ∈ G.C ∨ ρ.nb ≤ v.notes.made.length ∨ ((Moulin.Engine.honest x.old).head? = some j ∧ x.to.isSome) ∧ G.R ≤ v.leads) := by
    rw [made, ← or_assoc]
    exact not_or.2 ⟨free, fun k => (B.sound.leads.trans_lt (yes.2.2.2 k.1)).not_ge k.2⟩
  obtain ⟨hL, n, hP⟩ := H.plain x yes.1
  obtain ⟨es, o1, o2, o3⟩ := first_stop (D := Moulin.Engine.scene ρ s x) hL hP (mem_sdiff.1 yes.2.1).1 r1 r2
  unfold Ends
  rw [if_neg go, ho, et.1, et.2]
  rcases y₀ with _ | b
  · obtain ⟨e, -⟩ := under_pure.1 h4
    cases e
    obtain rfl : r = .inl none := by rcases r with (_ | _) | _; exacts [rfl, (nomatch ey), (nomatch ey)]
    refine ⟨v, z', say_look.bind (Under.bind (by cases o <;> exact mv) (.pure _)), ⟨B.notes, B.post, ?_⟩, List.prefix_rfl⟩
    exact runs ▸ B.sound.push ⟨nofun, by simp [land, fresh], nofun, nofun⟩ (fun _ _ => ⟨fun _ => rfl, rfl⟩) ⟨rfl, rfl, rfl⟩ (Nat.le_add_right _ _)
  obtain ⟨_, _, h5, h6⟩ := under_bind.1 h4
  obtain ⟨e, -⟩ := under_pure.1 h6
  cases e
  obtain ⟨q, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (under_sample.1 h5).1
  let p (e : Fin 4) : Pledge := ((q e).1, com 0 (digits (q e).1.val) (q e).2, (q e).2)
  let m := own x j ((List.ofFn p).flatMap (·.2.1.list))
  let v₁ : Ledger G := { v with
    notes := { v.notes with made := (w.runs.length, m) :: v.notes.made
                            kept := .ofFn (fun e => ((w.runs.length, e), (p e).1, (p e).2.2)) ++ v.notes.kept }
    rings := (w.runs.length, ⟨o, 0, 0, 0⟩) :: v.rings, drawn := (w.runs.length, fun e => ((p e).1, (p e).2.1)) :: v.drawn
    leads := if (Moulin.Engine.honest x.old).head? = some j ∧ x.to.isSome then v.leads + 1 else v.leads }
  have pl (a b o n) : p ∈ (Whole.CrsLayer.pledges a b o n 0 0).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨q, PMF.mem_support_uniformOfFintype q, funext fun e => by rw [ite_self]⟩
  refine ⟨v₁, z', say_look.bind (Under.bind (by cases o <;> exact mv) ((say_ring H.keys o).bind ((say_ring H.keys _).bind
    ((Under.sample (pl _ _ _ _)).bind ?_)))), ⟨?_, B.post, ?_⟩, List.prefix_rfl⟩
  · rw [len]; exact .pure _
  · simp only [v₁, B.notes, notes, seenOf, List.length_map]
    rfl
  · refine runs ▸ B.sound.push (fine_land rfl o1 o2 (fun _ _ _ m _ => ?_) (fun k => .inr (by obtain ⟨l, e⟩ := o3 k; simp [e])) (fun _ => ⟨o, ho, zero, ?_⟩)
      fun _ k => .inl ((o3 k).imp fun l e => ⟨_, e, rfl, by simp⟩))
      (fun c ne => ⟨fun m => ?_, ?_⟩) ⟨rfl, rfl, rfl⟩ ?_
    · simp only [v₁, lookup_ofFn, if_true, Option.isSome_some]
    · simp only [v₁, List.lookup_cons_self]
    · simp only [v₁, lookup_ofFn, if_neg ne]
    · simp only [v₁, List.lookup_cons, beq_false_of_ne ne]
    · rw [Moulin.Engine.Run.Leads, (land_seat r).1, (land_seat r).2]
      dsimp only [fresh, v₁]
      split <;> simp [*]
theorem gate_both {x y} (h : Tells W ρ s OK OG (old ρ name (.move (.pass c x)) u) (w, z) (y, u₁) t) :
    Ends ρ OK' OG b₀ D gate P (new ρ D name gate (.move (.pass c x)) v) v w z' y
      (ts ++ if y.1.isSome then (w.runs[c]?.map (·.dg.1)).toList else []) u₁ t := by
  obtain ⟨y₀, h1, e⟩ := under_map.1 h
  cases e
  obtain ⟨e1, e2⟩ := goes_gate.1 (told h1)
  have sn : (seenOf (world w))[c]? = (seenOf w)[c]?.map _ := seen_world ▸ List.getElem?_map ..
  rw [show (seenOf w)[c]? = w.runs[c]?.map _ from List.getElem?_map ..] at sn
  have ew := entered_world (ρ := ρ) (ρ' := ρ.numbered) (s := s) (s' := noStr) (w := w) (c := c)
  simp only [new, Whole.CrsLayer.layer]
  rcases he : entered ρ s w c with _ | e <;> rw [he] at e2 ew
  · obtain ⟨rfl, e2⟩ := e2
    refine ⟨v, z', say_look.bind ?_, by rw [e1, e2]; simpa [passes] using B, List.prefix_rfl⟩
    rw [e1]
    split
    · split
      · exact (say (x := .pass c _) (y := none) ((goes_gate (s := noStr)).2 ⟨rfl, by rw [ew]; exact ⟨rfl, rfl⟩⟩)).bind (.pure _)
      · exact .pure _
    · exact .pure _
  obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.1 he
  split at hc
  swap
  · cases hc
  rename_i ok
  obtain ⟨o, -, -, hr⟩ := (B.sound.runs c a ha).ring (.inr (.inl ok.2.1))
  obtain ⟨z₁, p, q⟩ := H.enter _ _ _ _ _ _ B.post e2
  rw [ha] at sn ⊢
  refine ⟨_, z₁, say_look.bind (by
    simp only [sn, Option.map_some, hr]
    exact (say (x := .pass c (x, 0)) ((goes_gate (s := noStr)).2 ⟨by rw [e1, passes_world], by rw [ew]; exact p⟩)).bind (.pure _)), ?_⟩
  have runs : t.1.runs = w.runs := by rw [e1, passes]; split <;> rfl
  rw [show (dig a.dg).1.to = _ from at_to _]
  rcases y₀ with _ | f
  · exact ⟨⟨B.notes, q, by simpa [runs] using B.sound⟩, List.prefix_rfl⟩
  · exact ⟨⟨B.notes, q, runs ▸ B.sound.pass ha ok.2.1 ok.1⟩, List.prefix_append _ _⟩
theorem base_both {x : F.Q} {y} (h : Tells W ρ s OK OG (old ρ name (.move (.base x)) u) (w, z) (y, u₁) t) :
    Ends ρ OK' OG b₀ D gate P (new ρ D name gate (.move (.base (.inl x))) v) v w z' y ts u₁ t ∧ t.1 = w := by
  obtain ⟨y₀, h1, e⟩ := under_map.1 h
  cases e
  have h2 := told h1
  unfold Goes at h2
  rw [Moulin.Engine.answer] at h2
  split at h2
  · obtain ⟨r, h3, e⟩ := under_cmap.1 h2
    obtain ⟨rfl, e₁⟩ := Prod.mk.inj e
    obtain ⟨z₁, p, q⟩ := H.base x _ _ _ _ ‹_› B.post (under_ccall.1 h3)
    refine ⟨⟨v, z₁, e₁ ▸ (say (ρ := ρ) (x := .base (x, none)) (y := some r) ?_).map _, ⟨B.notes, q, e₁ ▸ B.sound⟩, List.prefix_rfl⟩, e₁⟩
    show Goes K OK' ρ.numbered noStr noStr (.base (x, none)) _ _ _ _ _
    unfold Goes
    rw [Moulin.Engine.answer, if_pos ‹_›]
    exact Under.cmap _ (under_ccall.2 p)
  · obtain ⟨e, e'⟩ := under_cpure.1 h2
    obtain ⟨rfl, e₁⟩ := Prod.mk.inj e
    refine ⟨⟨v, z', e₁ ▸ (say (ρ := ρ) (x := .base (x, none)) (y := none) ?_).map _, ⟨B.notes, e' ▸ B.post, e₁ ▸ B.sound⟩, List.prefix_rfl⟩, e₁⟩
    show Goes K OK' ρ.numbered noStr noStr (.base (x, none)) _ _ _ _ _
    unfold Goes
    rw [Moulin.Engine.answer, if_neg ‹_›]
    exact .pure _
omit H in
theorem look_both {y} (h : Tells W ρ s OK OG (old ρ name (.move .look) u) (w, z) (y, u₁) t) :
    Ends ρ OK' OG b₀ D gate P (new ρ D name gate (.move .look) v) v w z' y ts u₁ t ∧ t.1 = w ∧ y.1 = seenOf w := by
  obtain ⟨y₀, h1, e⟩ := under_map.1 h
  cases e
  obtain ⟨rfl, rfl⟩ := told_look h1
  refine ⟨⟨v, z', ?_, B, List.prefix_rfl⟩, rfl, rfl⟩
  have := (say_look (ρ := ρ) (OK' := OK') (OG := OG) (b₀ := b₀) (D := D) (w := world w) (z' := z')).map
    fun y => ((y.map fun z => (z.1, z.2.1.back, z.2.2), ([] : List ℕ)), v)
  rw [seen_world, List.map_map, List.map_id'' fun _ => by simp only [Function.comp, dig_back]] at this
  exact this
end MoulinUnaided.Engine.Shared.Carry
