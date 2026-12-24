import MoulinHelped.Proof.Blame.EarlyBase
import MoulinHelped.Proof.KeyConsistency.AboveRevealSure
import MoulinHelped.Proof.KeyConsistency.StepWorld
import MoulinHelped.Proof.Simulation.LinkBase
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}
namespace Key
open MoulinHelped.Key.SW

private theorem total_congr {s : Finset (Party G)} {f : ℕ} {v w : Party G → OutputShares} (h : ∀ j ∈ s \ G.corrupt, v j = w j) :
    secretOf s f v = secretOf s f w := by
  unfold secretOf through
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j ?_]
  have := List.mem_toFinset.1 hj
  exact (Finset.mem_sort _).1 (List.mem_of_mem_take this)

private theorem tags_step (x : Move G) (y : Upst G) : ∀ r ∈ (upStep0 g x y).support,
    r.2.2.1.tags = y.2.1.tags ∨ ∃ τ, r.2.2.1.tags = τ :: y.2.1.tags := by
  intro r hr
  by_cases hx : ∃ yy, x = .online yy
  · obtain ⟨yy, rfl⟩ := hx
    obtain ⟨-, -, e⟩ := after_step (g := g) World.ideal0 yy y.1 y.2 r hr
    rcases e with e | ⟨D, e, -, e'⟩
    · exact .inl e
    · exact .inr ⟨_, e'⟩
  · simp only [not_exists] at hx
    obtain ⟨e, -⟩ := early_step (g := g) World.ideal0 x hx y.1 y.2 r hr
    rcases e with e | ⟨τ, e, -⟩
    · exact .inl e
    · exact .inr ⟨τ, e⟩
private theorem firstTag_none_step {x : Move G} {y : Upst G} {r : x.Reply × Upst G} (hr : r ∈ (upStep0 g x y).support)
    {I : SessionId G} (h : r.2.2.1.firstTag I = none) : y.2.1.firstTag I = none := by
  rcases tags_step x y r hr with e | ⟨τ, e⟩
  · simpa [State.firstTag, e] using h
  · rw [firstTag_cons e] at h
    cases hs : y.2.1.firstTag I <;> simp_all

theorem zero_new (keeps : Keeps) (planned : Planned) (passed : AllCommitted) (ok : G.Ok) (x : Move G) (y : Upst G)
    (hy : y.1.Sane Task.plan) : ∀ r ∈ (upStep0 g x y).support, r.2.2.2 = false → ∀ (I : SessionId G) (v : Party G → OutputShares),
      r.2.1.committed[y.1.committed.length]? = some (I, v) → I.1 matches .keygen _ → ∀ d : Transcript G, d.sid = some I →
        r.2.1.tots d .seedCoin = 0 := by
  intro r hr hl I v hno hmk d hd
  have k := keeps G Task.plan ok (planned G ok)
  have sane1 : r.2.1.Sane Task.plan := k.2.1 x _ _ hy (k.2.2 (later G g) _ x y r hr)
  rcases world_step x y r hr with e | ⟨w2, b, κ, I', v', e1, e2, hb, hk, hrid, hlk, hcase⟩
  · rw [e, List.getElem?_eq_none (le_refl _)] at hno
    cases hno
  · have hIv : (I', v') = (I, v) := by
      rw [e1, ← e2] at hno
      simpa using hno
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hIv
    have hW : ({ w2 with committed := w2.committed ++ [(I', v')] } : World G).Sane Task.plan := e1 ▸ sane1
    obtain ⟨ρ, hρ⟩ : ∃ ρ, I'.1 = .keygen ρ := by
      revert hmk; cases I'.1 <;> simp
    have hbt : b.transcript.task = .keygen ρ := (rid_task hrid).symm.trans hρ
    rcases hcase with hlost | ⟨-, aim, haim, π, hv⟩ | ⟨-, hidx⟩
    · rw [hl] at hlost; cases hlost
    · subst hv
      rw [e1, tots_new passed planned ok hW hb hk hrid hlk hbt hd Output.noConfusion]
      simp only [World.ideal0, PMF.mem_support_map_iff] at haim
      obtain ⟨u, -, rfl⟩ := haim
      simp
    · exact absurd (index_below hW hb hrid) hidx

theorem step_zero (keeps : Keeps) (planned : Planned) (passed : AllCommitted) (ok : G.Ok) (x : Move G) (z : Upst G)
    (a : ℕ → Omega) (hz : z.Inv g) (h : z.Clauses g) (ha : ∀ m, a m ≠ 0 → RevealsAt g x z m) :
    ∀ r ∈ (upStep0 g x (z.plant a)).support, r.2.2.2 = false → ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares),
      r.2.1.committed[no]? = some (I, v) → I.1 matches .keygen _ → r.2.Pending no → ∀ d : Transcript G, d.sid = some I →
        r.2.1.tots d .seedCoin = 0 := by
  intro r hr hl no I v hno hmk hpend d hd
  have sane0 : (z.plant a).1.Sane Task.plan := sane_plant z a hz.1
  have sane1 : r.2.1.Sane Task.plan := step_sane keeps planned passed ok x z a hz ha r hr
  have gr : (z.plant a).1.Grows r.2.1 := grows_step ok (planned G ok) sane0 hr
  obtain ⟨t, ht, tl⟩ : ∃ t, r.2.1.committed = (z.plant a).1.committed ++ t ∧ t.length ≤ 1 := by
    rcases world_step x (z.plant a) r hr with e | ⟨w2, b, κ, I', v', e1, e2, -⟩
    · exact ⟨[], by rw [e, List.append_nil], by simp⟩
    · exact ⟨[(I', v')], by rw [e1, ← e2], by simp⟩
  by_cases hlt : no < (z.plant a).1.committed.length
  · have hno' : (z.plant a).1.committed[no]? = some (I, v) := by
      rw [← hno, ht, List.getElem?_append_left hlt]
    have hno2 := hno'
    rw [passed_plant_get, Option.map_eq_some_iff] at hno2
    obtain ⟨⟨I1, v1⟩, hz1, e1⟩ := hno2
    have eI : I1 = I := congrArg Prod.fst e1
    rw [eI] at hz1
    obtain ⟨ρ, hρ⟩ : ∃ ρ, I.1 = .keygen ρ := by
      revert hmk; cases I.1 <;> simp
    have hpr : r.2.2.1.firstTag I = none := hpend I v hno
    have hpz : z.Pending no := by
      rw [← pending_plant z a]
      intro I2 v2 h2
      rw [hno'] at h2
      obtain rfl : I = I2 := congrArg Prod.fst (Option.some.inj h2)
      exact firstTag_none_step hr hpr
    have hI : I ∈ (z.plant a).1.committed.map (·.1) := List.mem_map.2 ⟨(I, v), List.mem_of_getElem? hno', rfl⟩
    have e2 : r.2.1.tots d = (z.plant a).1.tots d := by
      unfold World.tots
      refine total_congr fun j hj => ?_
      have hj' : j ∈ I.1.parties \ G.corrupt := by rw [rid_task hd]; exact hj
      exact keepAt_grows passed planned ok sane0 sane1 gr hI (Task.plain_of_make hρ) hd hj'
    have ha0 : a (z.keyNo no) = 0 := by
      by_contra hne
      obtain ⟨no', I', v', h1, h2, h3, h4⟩ := reveal_sure ok x z hz (ha _ hne) a r hr hl
      have hk : r.2.keyNo no = z.keyNo no := by
        rw [← keyNo_plant z a no]
        simp only [Upst.keyNo, ht, List.take_append_of_le_length hlt.le]
      obtain rfl := keyNo_inj h1 hno h3 hmk (h2.trans hk.symm)
      rw [hno] at h1
      obtain rfl : I = I' := congrArg Prod.fst (Option.some.inj h1)
      rw [hpr] at h4
      exact absurd h4 (by simp)
    have z0 := h.zero no I v1 hz1 hmk hpz d hd
    rw [e2, tots_plant z hz ok a hz1 hρ hpz hd, ha0]
    simp only [z0, Pi.add_apply, Pi.single_eq_same, zero_add]
    funext i
    simp [ofP, nth]
  · have hlen : no = (z.plant a).1.committed.length := by
      have := (List.getElem?_eq_some_iff.1 hno).1
      rw [ht, List.length_append] at this
      omega
    exact zero_new keeps planned passed ok x (z.plant a) sane0 r hr hl I v (hlen ▸ hno) hmk d hd
end Key
end MoulinHelped
