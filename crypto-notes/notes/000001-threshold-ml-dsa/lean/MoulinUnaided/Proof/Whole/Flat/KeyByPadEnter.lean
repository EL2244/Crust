import MoulinUnaided.Proof.Whole.Flat.KeyByPadCalls
open Common.Hop MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open Common.Hop (fixed_bind fixed_map)
variable {G : Setup} {gs : Gates G} {x : Lanes} {s : Bool} {r r' : ℕ} {O : (z : Ora) → z.Ans} {g : Passed G}

theorem pick_cases (h : Gates.pick (gs ++ [g]) s r = some r') : gs.pick s r = some r' ∨ r = gs.length ∧ r' = gs.count s := by
  have lt := (Gates.pick_iff.1 h).1
  by_cases e : r < gs.length
  · exact .inl (Gates.pick_append e ▸ h)
  · obtain rfl : r = gs.length := by simp at lt; omega
    rw [Gates.pick_last] at h
    split_ifs at h
    exact .inr ⟨rfl, (Option.some.inj h).symm⟩
theorem count_le : gs.count s ≤ Gates.count (gs ++ [g]) s := by rw [Gates.count_append]; omega
theorem Pads.append {p : PadMap G} {t} (h : Pads gs p t) : Pads (gs ++ [g]) p t :=
  ⟨fun P r L e => h.past P r L (by simp at e; omega), fun s P r r' L e => by
    rcases pick_cases e with e | ⟨rfl, rfl⟩
    exacts [h.own s P r r' L e, by rw [h.past P _ L le_rfl, h.past' s P _ L le_rfl]], fun s P r L e => h.past' s P r L (count_le.trans e)⟩
theorem Noted.append {n : Newest G} {t} (h : Noted gs n t) : Noted (gs ++ [g]) n t :=
  ⟨fun r e => h.past r (by simp at e; omega), fun s r r' e => by
    rcases pick_cases e with e | ⟨rfl, rfl⟩
    exacts [h.own s r r' e, by rw [h.past _ le_rfl, h.past' s _ le_rfl]], fun s r e => h.past' s r (count_le.trans e)⟩
theorem Logs.append {l : CheckLayer.Log G} {t} (h : Logs gs l t) : Logs (gs ++ [g]) l t :=
  ⟨fun y e => by have := h.past y e; simp; omega, fun s => (h.own s).trans (List.filterMap_congr fun y e => by rw [Gates.pick_append (h.past y e)])⟩
theorem shared_same (z : Box.State G) (π) : (shared z π).tags = z.tags ∧ (shared z π).stored = z.stored ∧
    (shared z π).requests = z.requests ∧ (shared z π).met = z.met := by
  unfold shared; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem Seven.shared {z z' : Box.State G} {t} (h : Seven gs x z (update t s z')) (hp : gs.pick s r = some r') (e : gs.length = r + 1)
    (e' : gs.count s = r' + 1) (π) : Seven gs x (PadLayer.shared z π) (update t s (PadLayer.shared z' π)) := by
  obtain ⟨g, hg, sd⟩ := Gates.pick_gate hp
  obtain ⟨u, hu, ran⟩ := h.1.ran hg
  have n : z.runs.length - 1 = r := by rw [h.1.length, e]; rfl
  have n' : z'.runs.length - 1 = r' := by rw [h.own.length h.1, e']; rfl
  have l : z.runs.getLast? = some u := by rw [List.getLast?_eq_getElem?, n, hu]
  have l' : z'.runs.getLast? = some (gs.run r u) := by rw [List.getLast?_eq_getElem?, n', h.own.run h.1 hp, hu]; rfl
  cases u <;> simp only [PadLayer.shared, l, l', Gates.run, n, n'] <;> try exact h
  rename_i P key
  have sq := h.own.sq (key := key) (Gates.pick_isSome.2 ⟨ran.2.2.2.lt, ((h.1.record_of hg ran.2.2.2 ran.1).2).trans sd⟩)
  have := h.row hp (fun j => match z.place r j with
      | ⟨L, .entered k pool⟩ => ⟨L, .entered k { pool with ks := Box.weight Fq P j • z.sq key j + pad π P j }⟩ | m => m) fun g hg j => by
    have := h.1.shaped r g hg j
    generalize z.place r j = a at this ⊢
    rcases a with ⟨L, st⟩
    cases st <;> exact this
  refine (congrArg (fun f => Seven gs x _ (update t s { z' with place := update z'.place r' f })) (funext fun j => ?_)).mp this
  rw [h.own.member r r' hp, sq]
  dsimp only
  generalize z.place r j = a
  rcases a with ⟨L, st⟩
  cases st <;> rfl

variable {m : Marks G} {z : Post G} {u : Bool → Post G}
theorem aim_reads (x) (y : Moulin.Engine.Task (eng G)) : (aim m x y).2.old = y.old ∧ opening (aim m x y).2 = opening y := by
  rcases y with ⟨_ | _ | _⟩ <;> exact ⟨rfl, rfl⟩
theorem unpadded_side {z : Box.State G} {t} (h : Seven m.gs x z t) (e : Entered G) (hh : m.Holds e.t) :
    unpadded { e with t := (aim m x e.t).2 } (t (aim m x e.t).1) = unpadded e z := by
  rcases e with ⟨⟨_ | ⟨P, home, no, K⟩ | ⟨P, home, no, ρ⟩⟩, _⟩
  · rfl
  all_goals
    have sh := (h.2 _).sh (key := recOf no) (Gates.pick_isSome.2 ⟨hh.2, rfl⟩)
    funext j y
    simp only [unpadded, aim, State.entry, recOf_number]
    erw [sh]; rfl
def passed (v : Dig × LatticeCommit.ComKeys (eng G)) (e : Entered G) (z : Post G) (f : Party G → Option First) (z₁ : Box.State G)
    (π : Streams G (Long × Vec 5 Fq)) : Option (Party G → Option Long) × Post G :=
  let bare (j : Party G) := ((f j).map (unpadded e (seven z) j)).elim 0 fun y => vec (opening e.t y)
  (some fun j => if j ∈ e.t.old \ G.C then some (bare j + pad (fun a b => (π a b).1) e.t.old j) else none,
    z.1 ++ [(e.t.old, only e.t.old v.2)], z.2.1, z.2.2.1, ⟨(shared z₁ fun a b => (π a b).2, z.2.2.2.w.2), z.2.2.2.pads, bare⟩)
theorem enter_eq (v e) (z : Post G) : fixed O ((post G).enter v e z) = (fixed O (Join.enter v.1 e (seven z))).bind fun r =>
    r.1.elim (.pure (none, z.1, z.2.1, z.2.2.1, { z.2.2.2 with w := (r.2, z.2.2.2.w.2) })) fun f => (unif _).map (passed v e z f r.2) := by
  refine (Hop.fixed_map ..).trans ((congrArg (PMF.map _) (Hop.fixed_bind ..)).trans ((PMF.map_bind ..).trans (congrArg _ (funext ?_))))
  rintro ⟨_ | f, z₁⟩
  · exact PMF.pure_map ..
  · exact (congrArg (PMF.map _) ((Hop.fixed_map ..).trans (congrArg (PMF.map _) (fixed_draw ..)))).trans (PMF.map_comp ..)
theorem enters (U : UpEnter) : Enters := fun G O x m z u h v e => by
  have k := U G O m x (seven z) (fun s => seven (u s)) v.1 e h.1
  refine ⟨fun full => ?_, fun hh full ne => ?_⟩
  · exact (Hop.fixed_map ..).trans ((congrArg (PMF.map _) (fixed_then (k.1 full) _)).trans (PMF.pure_map ..))
  intro a
  have i := h.inside
  refine .of_eq (enter_eq ..) (enter_eq ..) ((k.2 hh full ne).bind ?_)
  rintro ⟨_ | f, z₁⟩ ⟨_, z₂⟩ ⟨rfl, no, yes⟩
  · obtain ⟨rfl, rfl⟩ := no rfl
    exact .pure ⟨rfl, (update_eq_self a.1 u).symm ▸ h⟩
  obtain ⟨sv, -, wv, tg, rc, met⟩ := yes nofun
  obtain ⟨g, hg, sd⟩ : ∃ g, (m.pass a.1 e.t).gates = m.gates ++ [g] ∧ g.side = a.1 := ⟨_, rfl, rfl⟩
  refine (Couples.same _).map ?_
  rintro π _ rfl
  have up := unpadded_side h.1 e hh
  refine ⟨?_, ?_⟩
  · simp only [passed, a, aim_reads]
    erw [up]
  have hp : Gates.pick (m.gates ++ [g]) a.1 m.gates.length = some (m.gs.count a.1) := by rw [Gates.pick_last, if_pos sd]
  have sv' := (hg ▸ sv).shared hp (by simp) (by rw [Gates.count_append, if_pos sd]) fun a b => (π a b).2
  obtain ⟨e₁, e₂, e₃, e₄⟩ := shared_same z₁ fun a b => (π a b).2
  show Later x (m.pass a.1 e.t) _ _
  refine later_of ?_ ⟨?_, ?_, h.2.1.2.2.1.trans (e₁.trans tg).symm, h.2.1.2.2.2.trans (e₄.trans met).symm⟩ ?_ fun s => ?_
  · rw [part_update (fun y : Post G => y.2)]
    show Inside (m.pass a.1 e.t).gates x _ _
    rw [hg]
    refine inside_update sv' ?_ ?_ ?_ <;> simp only [passed, update_eq_self]
    exacts [i.pads.append, i.logs.append, i.notes.append]
  · refine h.2.1.1.trans (.trans ?_ (congrArg _ (e₃.trans wv).symm))
    refine List.map_congr_left fun b hb => ?_
    obtain ⟨_, q, -⟩ := h.1.1.waves b hb
    rw [Marks.gs, Marks.gs, hg, Gates.side_append (List.getElem?_eq_some_iff.1 q).1]
  · refine h.2.1.2.1.trans (.trans ?_ (congrArg _ (e₂.trans rc).symm))
    exact List.map_congr_left fun b hb => by rw [Marks.gs, Marks.gs, hg, Gates.side_append (h.1.1.recs b hb).lt]
  · show (z.1 ++ [_]).length = (m.pass a.1 e.t).gates.length
    simp [hg, h.2.2.rings]
  · have old : ∀ s, (u s).1 = z.1.zipIdx.filterMap fun y => (Gates.pick (m.gates ++ [g]) s y.2).map fun _ => y.1 := fun s =>
      (h.2.2.rings₁ s).trans (List.filterMap_congr fun y hy => by
        rw [Gates.pick_append (by have := List.snd_lt_of_mem_zipIdx hy; rw [h.2.2.rings] at this; exact this)])
    show _ = (z.1 ++ [(e.t.old, only e.t.old v.2)]).zipIdx.filterMap fun y => (Gates.pick (m.pass a.1 e.t).gates s y.2).map fun _ => y.1
    rw [hg, List.zipIdx_append, List.filterMap_append, ← old, h.2.2.rings]
    by_cases q : s = a.1
    · subst q
      rw [update_self]
      simp [passed, hp, a, aim_reads]
    · rw [update_of_ne q]
      simp [Gates.pick_last, sd, Ne.symm q]
end MoulinUnaided.Whole.Marking.Spot.Pairs
