import MoulinUnaided.Proof.Shared.FullStep
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.CrsLayer
noncomputable section
namespace MoulinUnaided.Whole.ProtocolView
open Classical Finset MoulinUnaided.Whole.DigestLayer
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
open MoulinUnaided.Whole.BaseView (Side Later Sighted Can left Weighs can_serve)
open MoulinUnaided.Whole.SeedLayer (lower Taking)
open MoulinUnaided.Whole.CrsLayer (upper marks Block Supply Tell Cell2 Telling)
variable {G : Setup} {F : Face G} {It Pad Share Long α β : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long] {D : Finset (Fin 256)} {V : Taking F α} {S : BaseView.Side F It Pad Share Long V.σ}
  {name : Digest G → Piece} {gate : ℕ → ℕ} {ρ : Rules G} {Good : V.σ → Prop} {view : V.σ → Sighted G It} {quiet : (Low F).Q → Bool}
attribute [local irreducible] Engine.Shared.answer Moulin.Engine.answer LatticeCommit.comKeys

theorem merge_back {γ : Type} (t : Moulin.Engine.Task G) : merge (β := γ) t.back = merge t := by
  funext π π₀ a b; simp only [merge, Task.back_old]
variable (hS : Sound V S Good view quiet)
include hS
omit hS in
theorem of_init {o} (h : Can (ν V) (raise ((game D V name gate ρ).first ())) o) :
    ∃ y, Can V.ν V.init y ∧ world D V o.2 = .empty ∧ post D V o.2 = y.2 := by
  have e : (game D V name gate ρ).first () = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((layered D name gate V ρ 0 fun _ : Unit => pure none).first ()).serve ((oracles G Unit).inner V.V) () := rfl
  replace h := ((congrArg raise e).trans (raise_map _ _)) ▸ h
  obtain ⟨o₀, ho, rfl⟩ := h.map
  have h := (raise_inner V _).trans (congrArg (_ <$> ·) (flip_beside V _)) ▸ ho
  clear ho
  obtain ⟨o', ho, rfl⟩ := h.map
  obtain ⟨k, -, ho⟩ := ho.left.bind
  obtain ⟨y, hy, ho⟩ := ho.bind
  cases ho.pure
  exact ⟨y, hy, rfl, rfl⟩
theorem lawful (hρ : ρ.Ok) : (stack D V S).Lawful (game D V name gate ρ)
    (fun z => (world D V z).Tidy ρ ∧ Good (post D V z)) (sees D V view) fun z => Has (world D V z) where
  init r hr := by
    rw [Pairwise.below, Bridge.lawM_ofLaw] at hr
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨y, hy, e⟩ := of_init ⟨_, _, hb⟩
    have := hy.leaves hS.init
    exact ⟨⟨e.1 ▸ tidy_empty hρ, e.2 ▸ this.1⟩, by simp only [sees, e.1]; rfl, fun g L => (congrArg (S.pads · g L) e.2).trans (this.2 g L)⟩
  look z := by
    obtain ⟨r, h1, h2⟩ := hS.look (post D V z.1)
    have a : (game D V name gate ρ).law (.move .look) z = .pure (((sees D V view z.1).runs, []), z) := by
      rw [law_eq, host_pass rfl, server_look]
      refine (PMF.pure_map _ _).trans (congrArg (fun l => PMF.pure ((l, []), z)) (List.map_map ..))
    have b : (game D V name gate ρ).law (.move (.base (.inl S.look))) z = .pure ((some r, []), z) := by
      rw [law_eq, host_pass rfl, server, step, engine_base (F := Low F) hS.outer.1, h1]; exact PMF.pure_map _ _
    refine (run_bind (move .look) _ z).trans ?_
    rw [move, run_call, a, PMF.pure_bind, run_bind, move, run_call, b, PMF.pure_bind, run_pure]
    simp only [Option.elim_some, h2]; rfl
  free x z hx r hr := by
    have h := can_of_law hr
    rcases x with ((y | s) | _ | _ | _ | _ | _ | _) | p <;> try cases hx
    all_goals
      rw [host_pass rfl] at h
      obtain ⟨b, hb, e⟩ := h.map
      rw [← show _ = r.2.1 from congrArg Prod.snd e]
    · obtain ⟨hb, e⟩ := of_step hb
      refine Prod.ext (Prod.ext rfl ?_) rfl
      have : (b.2.1, b.2.2.1) = (z.1.1.2.1, z.1.1.2.2.1) := by
        by_cases ho : (Low F).outer (y, none)
        · obtain ⟨o, ho, e⟩ := (engine_base ho _ ▸ hb).map
          exact (congrArg Prod.snd e).symm.trans (Prod.ext rfl (ho.leaves (hS.free y _ hx)))
        · exact congrArg Prod.snd (engine_inner ho _ ▸ hb).pure
      exact Prod.ext (Prod.mk.inj this).1 (Prod.ext (Prod.mk.inj this).2 e)
    all_goals rw [still_call rfl hb]
  keeps y z hz r hr := by
    simp only [sees_digs (view := view)]
    have late {y : Later G It} (hr : r ∈ (run (game D V name gate ρ) (later V S y) z).support) :
        ((world D V r.2.1).Tidy ρ ∧ Good (post D V r.2.1)) ∧ world D V r.2.1 = world D V z.1 := by
      obtain ⟨o, ho, -, e⟩ := of_later hS hr
      rw [e]; exact ⟨⟨hz.1, (ho.leaves (hS.step y _ hz.2)).1⟩, rfl⟩
    cases y with
    | start j t => obtain ⟨o, ho, -, e⟩ := of_move hr; have := same_step hS (x := .start j t) rfl hz ho
                   rw [e]; exact ⟨this.1.1, this.2, this.1.2.1⟩
    | reply c x h f => obtain ⟨o, ho, -, e⟩ := of_move hr; have := same_step hS (x := .reply c x h f) rfl hz ho
                       rw [e]; exact ⟨this.1.1, this.2, this.1.2.1⟩
    | gate c v => obtain ⟨o, ho, -, e⟩ := of_move hr; have := of_gate hS hz ho
                  rw [e]; exact ⟨this.1.1, this.2, this.1.2.1⟩
    | other e => exact e.elim
    | _ => exact ⟨(late hr).1, congrArg digs (late hr).2, fun i d h => by
        simp only [stack, (late hr).2]; exact ⟨h, trivial⟩⟩
  has c x held off z hz r hr _ i d hc := by
    obtain ⟨o, ho, -, e⟩ := of_move hr
    have hT := (same_step hS (x := .reply c x held off) rfl hz ho).1.1.1
    rw [e] at hc ⊢
    obtain ⟨a, ha, h⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans hc)
    obtain ⟨rfl, rfl, h'⟩ : a.party = i ∧ a.dg.back = d ∧ a.wait.bind (·.1) = some .one := by simpa only [Prod.mk.injEq] using h
    obtain ⟨⟨_, k⟩, hw, rfl⟩ := Option.bind_eq_some_iff.1 h'
    have hm := List.mem_of_getElem? ha
    obtain ⟨_, -, hW, -, -, ht⟩ := hT.waits a hm _ k hw
    exact has_of_tag (fun h0 => absurd (h0 ▸ hW.one.1 rfl : [].length = 1) nofun)
      (World.nearTag_of_tag (ht _ rfl (mem_sdiff.1 (hT.sane.seat a hm).2).1))
  gate c rid z hz y hy π₀ := by
    refine (run_move _ _ z).symm ▸ redrawn (κ := fun r => if r.1.isSome then (unif _).map fun π =>
      let o := (stack D V S).regate y.2.1.1.old (merge y.2.1.1 π π₀) r.2; (some o.1, o.2) else .pure r) ?_ _ fun a b c => ?_
    · rcases host_gate (name := name) (gate := gate) (ρ := ρ) (c := c) (v := S.sid rid) z.1 with e | ⟨k, f, e⟩ <;> rw [e]
      · exact .ret _ rfl
      rw [server, step, Functor.map_map, Functor.map_map]
      rcases engine_gate (K := V) (ρ := ρ) (s := noStr) (c := c) (v := (S.sid rid, k)) (z.1.1.2.1, z.1.1.2.2.1) with
        e | ⟨a, ha, e', ⟨-, ht⟩, -, e⟩ <;> rw [e]
      · exact .ret _ rfl
      · obtain rfl : (a.party, a.dg.back, a.wait.bind (·.1)) = y := by
          simpa [sees, show (world D V z.1).runs[c]? = some a from ha] using hy
        rw [left, Hop.via_map, Functor.map_map]
        refine ((hS.gate _ e' _ π₀).via _).map _ fun ⟨o, k⟩ => ?_
        cases o
        · rw [if_neg (by exact Bool.false_ne_true), if_neg (by exact Bool.false_ne_true), if_neg (by exact Bool.false_ne_true),
            PMF.pure_map]; rfl
        · simp only [Option.map_some, Option.isSome_some, if_true, PMF.map_comp, ht, Digest.back, Task.back_old, merge_back]; rfl
    · dsimp only; split
      · rw [PMF.map_comp]; rfl
      · rw [PMF.pure_map]
  regates _ _ _ := rfl
  pads y z hz r hr := by
    cases y with
    | start j t => obtain ⟨o, ho, -, e⟩ := of_move hr
                   exact e ▸ (same_step hS (x := .start j t) rfl hz ho).1.2.2
    | reply c x h f => obtain ⟨o, ho, -, e⟩ := of_move hr
                       exact e ▸ (same_step hS (x := .reply c x h f) rfl hz ho).1.2.2
    | gate c v => obtain ⟨o, ho, -, e⟩ := of_move hr; exact e ▸ (of_gate hS hz ho).1.2.2
    | other e => exact e.elim
    | net g j x => exact pads_later hS (.net g j x) hz.2 hr
    | relay g j L => exact pads_later hS (.relay g j L) hz.2 hr
    | turn c x => exact pads_later hS (.turn c x) hz.2 hr
  fresh y z t hz := by
    cases y with
    | net r j x => exact fresh_later hS (.net r j x) z t
    | relay r j L => exact fresh_later hS (.relay r j L) z t
    | turn c x => exact fresh_later hS (.turn c x) z t
    | _ => exact (PMF.bind_pure _).symm
  repads s g L j π := ⟨rfl, by simp only [sees, hS.views], (hS.refits ..).1, (hS.refits ..).2⟩
end MoulinUnaided.Whole.ProtocolView
