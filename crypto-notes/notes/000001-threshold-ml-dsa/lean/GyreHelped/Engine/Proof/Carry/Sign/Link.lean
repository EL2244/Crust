import GyreHelped.Engine.Proof.Carry.Sign.Outs
import GyreHelped.Engine.Proof.Carry.Step.Lanes
import GyreHelped.Engine.Proof.Bare.Low
/-! # The link of a signing batch

The lanes that a batch hands off were named by an honest sender that passed it (`lane_said`), each once (`lane_unique`). A batch with
no lane handed off is linked on tables that agree on its streams (`linked_same`). A batch that passed is linked to a table moved for
a clear change that keeps the openings and gives each lane handed off its draw (`linked_moved`). -/
noncomputable section
namespace GyreHelped.Engine.SignLift
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L}

attribute [local irreducible] tapePoly clear

/-! ## The lanes handed off -/

/-- A lane taken under a run is live in the outputs of an honest sender that passed its batch. -/
theorem lane_said (hp : p.Ok) {ω : Table p L} {π : State p L} (hb : Basic E sl ω π) {r : Run p} {a : Name p} (ha : a ∈ π.lanes r) :
    (∃ y ∈ π.takes, y.2.1 = a.1) ∧ a.2.1 ∈ a.1.req.groups ∧ ∃ b y outs, b ∉ p.Ch ∧ π.member a.1.rid b = some y ∧
      y.signAt E ω y.view = .pass outs ∧ ∃ hg : a.2.1 < y.task.val,
        a.pub = some (pubOf (outs ⟨a.2.1, hg⟩) a.2.2) ∧ (outs ⟨a.2.1, hg⟩).void a.2.2 = false := by
  rw [lanes_eq] at ha
  obtain ⟨h1, -, h3⟩ := mem_lanesFrom.1 ha
  obtain ⟨t, ht, e⟩ := List.mem_map.1 h1
  obtain ⟨lab, g, l⟩ := a
  dsimp only at e h3 ⊢
  subst e
  simp only [Label.live, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq, true_and] at h3
  obtain ⟨g', hg, l', ⟨-, hl⟩, rfl, rfl⟩ := h3
  obtain ⟨-, hR, -, hs, -⟩ := hb.takes t.1 t.2.1 t.2.2 ht
  have hc : #p.Ch < #t.2.1.req.senders := by
    have h1 := hR.2.2.2.2.2
    have h2 : #t.2.1.req.senders ≤ p.M := by simpa using card_le_univ t.2.1.req.senders
    have h3 : #p.Ch ≤ p.h := hp.2.2.2.2.1
    omega
  obtain ⟨b, hb1, hb2⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨y, hy, outs, ho, -, -, hG, hP⟩ := (hb.said b _ (hs b hb1 hb2)).2
  have hgt := (hG g' hg).1
  have hpub : Name.pub (t.2.1, g', l') = some (pubOf (outs ⟨g', hgt⟩) l') := by
    unfold Name.pub
    dsimp only
    obtain ⟨i, hi⟩ : ∃ i, t.2.1.req.groups.idxOf? g' = some i :=
      Option.ne_none_iff_exists'.1 fun h => (List.idxOf?_eq_none_iff.1 h) hg
    obtain ⟨hi1, hi2, -⟩ := List.idxOf?_eq_some_iff.1 hi
    rw [hi, Option.bind_some, hP, List.getElem?_map, List.getElem?_eq_getElem hi1, hi2, Option.map_some, Option.map_some, dif_pos hgt]
    rfl
  refine ⟨⟨t, ht, rfl⟩, hg, b, y, outs, hb2, hy, ho, hgt, hpub, ?_⟩
  rw [hpub] at hl
  exact Option.some.inj hl

/-- Two lanes taken under a run with the same batch, group and lane stand at one place. -/
theorem lane_unique (hp : p.Ok) {ω : Table p L} {π : State p L} (hr : Reached H E sl ω π) {r : Run p} {a a' : Name p} {k k' : ℕ}
    (ha : (π.lanes r)[k]? = some a) (ha' : (π.lanes r)[k']? = some a') (h1 : a.1.rid = a'.1.rid) (h2 : a.2 = a'.2) : k = k' := by
  have hb := GyreHelped.Engine.Reached.basic hr
  obtain ⟨⟨y, hy, e⟩, hg, -⟩ := lane_said hp hb (List.mem_of_getElem? ha)
  obtain ⟨⟨y', hy', e'⟩, hg', -⟩ := lane_said hp hb (List.mem_of_getElem? ha')
  have := (oneLabel p L sl H E ω π hp hr).1 y hy y' hy' (by rw [e, e', h1]) ⟨a.2.1, e ▸ hg, by rw [e', h2]; exact hg'⟩
  obtain rfl : a = a' := Prod.ext (e.symm.trans (this.trans e')) h2
  obtain ⟨hk, e1⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hk', e2⟩ := List.getElem?_eq_some_iff.1 ha'
  exact ((lanes_nodup hb r).getElem_inj_iff).1 (e1.trans e2.symm)

theorem member_of {ω : Table p L} {s : State p L} (hb : Basic E sl ω s) {rid : Rid p} {n : ℕ} {y : Proc p p.κ}
    (hy : s.batches[n]? = some y) (h1 : y.run = rid.run) (h2 : y.task = rid.task) (h3 : y.nonces = some rid.nonces) :
    ∃ j, j ∉ p.Ch ∧ y.party = .inl j ∧ s.member rid j = some y := by
  obtain ⟨j, hj, hj', -, hn, -⟩ := hb.batches n y hy
  exact ⟨j, hj', hj, member_iff.2 ⟨by rw [hn _ h3]; exact hy, hj, h3, h1, h2⟩⟩

theorem twin_of_eq {Z β : Type} {V : Z → Type} {c c' : Prog Z V β} (h : c = c') (P : β → Prop) :
    TwinD (fun y y' => P y → y = y') c c' := h ▸ (TwinD.refl' c).mono fun _ _ e _ => e

/-! ## A batch with no lane handed off -/

theorem signPlan_agree {rid : Rid p} {ω ω' : Table p L} (h : BatchAgree rid ω ω') {y : Proc p p.κ} {j : Fin p.M}
    (hj : y.party = .inl j) (h1 : y.run = rid.run) (h2 : y.task = rid.task) (h3 : y.nonces = some rid.nonces)
    (W : List (Input p.κ)) : y.signPlan E ω W = y.signPlan E ω' W := by
  have e := held_agree h y h1 W
  rw [signPlan_at E ω hj h3, signPlan_at E ω' hj h3]
  unfold dealOf at e
  rw [← h2] at e
  rw [e, e]

theorem linked_same {gp n : ℕ} {π : State p L} {r : Run p} {rid : Rid p} {ω₁ : Table p L} {x : Draws p L n}
    (h : BatchAgree rid ω₁ x.1) (hno : ∀ k a, k < n → (π.lanes r)[k]? = some a → a.1.rid ≠ rid) :
    SignLinked H E sl gp n π r rid ω₁ x := by
  refine ⟨fun s mv n' y hs _ hmv hy h1 h2 h3 => twin_of_eq ?_ _, fun s y hs _ hy h1 h2 h3 => ?_, fun g => ?_⟩
  · obtain ⟨j, -, hj, -⟩ := member_of (GyreHelped.Engine.Reached.basic hs) hy h1 h2 h3
    have e := held_agree h y h1 y.view
    have e' := fun nm => streams_agree h { y with dealNamed := y.dealNamed ++ [nm] } h1 y.dealNamed.length
    unfold dealOf at e e'
    rw [← h2] at e e'
    refine answer_congr H E sl _ ω₁ x.1 hmv hy hj h3 ?_ fun nm r k c' i _ => by rw [e' nm]
    rw [signPlan_agree h hj h1 h2 h3, funext e]
  · obtain ⟨n', hy⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨j, -, hj, -⟩ := member_of (GyreHelped.Engine.Reached.basic hs) hy h1 h2 h3
    have e : y.signAt E ω₁ y.view = y.signAt E x.1 y.view := congrArg (·.run y.view) (signPlan_agree h hj h1 h2 h3 _)
    rw [e]
    exact ⟨Iff.rfl, fun o₁ o₂ e₁ e₂ g => by rw [Plan.pass.inj (e₁.symm.trans e₂)]⟩
  · have e : ∀ b, outAt E ω₁ π rid b g = outAt E x.1 π rid b g := fun b => Option.bind_congr fun y hy => by
      obtain ⟨-, hj, h3, h1, h2⟩ := member_iff.1 hy
      rw [show y.signAt E ω₁ = y.signAt E x.1 from funext fun W => congrArg (·.run W) (signPlan_agree h hj h1 h2 h3 W)]
    refine ⟨0, by simp, by simp, by simp, by simp, by simp, fun b _ o₁ o₂ e₁ e₂ => ?_, fun k a hk ha hr => (hno k a hk ha hr).elim⟩
    obtain rfl : o₁ = o₂ := Option.some.inj (e₁.symm.trans ((e b).trans e₂))
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> simp

/-! ## A batch that passed -/

section Moved
variable {π : State p L} {rid : Rid p} {ρ : Rho} {V : List (Input p.κ)} {c1 : Deal.Count}

theorem lane_low (A : Mat) (d : Vec 6 Fq) (δ : Circuit.Draw) : δ.lane A (Bare.lowD d) = δ.lane A d := by
  unfold Circuit.Draw.lane
  rw [← (Bare.readsLow d).2.2.1, ← (Bare.readsLow d).2.2.2.1]

/-- The moves of a process of a passed batch are the same on the moved table and on the simulator's. -/
theorem procs_moved (hp : p.Ok) (h : Cell E π rid ρ V c1) {e : ℕ → Fin p.κ → Fq} {ω₁ ω₂ ω' : Table p L}
    (hm : Moved E π rid ρ V e ω₂ ω') (ha : BatchAgree rid ω₁ ω') (t₂ : TrueAt E π rid ρ V ω₂)
    (ho : (Circuit.groups LinearMap.id rid.task.val (E ρ) (clear E π rid ρ V ω₂ + e)).opened = (clearRun E π rid ρ V ω₂).opened)
    {s : State p L} (hs : Reached H E sl ω₁ s) (hl : Later H E sl ω₁ s π) {mv : Move p L} {n' : ℕ} {y : Proc p p.κ}
    (hmv : mv.proc = some (.inl n')) (hy : s.batches[n']? = some y) (h1 : y.run = rid.run) (h2 : y.task = rid.task)
    (h3 : y.nonces = some rid.nonces) :
    answerWith (Q := Empty) (R := fun _ => Unit) H E sl (fun _ _ _ _ v => v) ω₁ mv s =
      answerWith (Q := Empty) (R := fun _ => Unit) H E sl (fun _ _ _ _ v => v) ω₂ mv s := by
  obtain ⟨j, hj', hj, hmem⟩ := member_of (GyreHelped.Engine.Reached.basic hs) hy h1 h2 h3
  have hc := ((GyreHelped.Engine.Reached.core hs).batch n' y hy).counted
  have ex := Later.extends H E sl ω₁ hl
  obtain ⟨y', hy', g, -⟩ := ex.member hmem
  have hV := g.view.trans (h.view j y' hy').1
  have s1 := sends_read hp h ω₁ ex hmem hc
  have s2 := sends_read hp h ω₂ ex hmem hc
  have e1 : (fun u => toLanes p.κ (tapePoly E π rid ρ V ω₂ u)) = clear E π rid ρ V ω₂ :=
    funext fun u => (clear_apply E π rid ρ V ω₂ u).symm
  have e2 : (fun u => toLanes p.κ (tapePoly E π rid ρ V ω₂ u) + e u) = clear E π rid ρ V ω₂ + e :=
    funext fun u => by rw [Pi.add_apply, clear_apply]
  have s3 := hm.sends (tapePoly E π rid ρ V ω₂) t₂.deg
    (fun b hb u hu => by rw [tapePoly_lt ω₂ hu, honestPoly_eval hp _ hb])
    (by obtain ⟨W, hW⟩ := t₂.view
        have := programShown_eq (clearRun E π rid ρ V ω₂).opened W
        rw [← hW] at this
        rw [e1, this]
        exact List.prefix_rfl)
    (by rw [e1, e2]; exact ho) j hj' y.view hV
  rw [← read_agree ha] at s3
  unfold dealOf at s1 s2
  rw [← h2] at s1 s2
  refine answer_congr H E sl _ ω₁ ω₂ hmv hy hj h3 (s1.trans (s3.symm.trans s2.symm)) fun nm r k c' i hd => ?_
  have hρ : y.pk.1 = ρ := by rw [← h.pk j y' hy', g.same.2.2.2]
  have sm := member_same (E := E) hmem hρ ω₁ y.view
  rw [hd] at sm
  cases hk : ((prog E rid ρ).skeleton p.toGeometry).run y.view <;> rw [hk] at sm <;> simp only [Hide.Same] at sm
  obtain ⟨rfl, rfl⟩ := sm
  have hdl := dealings_at _ hV hk
  rw [← (hc.deals (by rw [hj]; rfl)).1] at hdl
  have hlt : y.dealNamed.length < 2 := by
    have := (List.getElem?_eq_some_iff.1 hdl).1
    rwa [h.deals] at this
  have hcnt : cnt E rid ρ V y.dealNamed.length = ⟨r, k⟩ := by unfold cnt; rw [List.getD_eq_getElem?_getD, hdl]; rfl
  have e3 := streams_agree ha { y with dealNamed := y.dealNamed ++ [nm] } h1 y.dealNamed.length
  have e4 := hm.sent { y with dealNamed := y.dealNamed ++ [nm] } y.dealNamed.length j i h1 hlt hj'
  rw [hcnt, ← e3] at e4
  unfold dealOf at e4
  rw [← h2] at e4
  exact e4
end Moved
end GyreHelped.Engine.SignLift
