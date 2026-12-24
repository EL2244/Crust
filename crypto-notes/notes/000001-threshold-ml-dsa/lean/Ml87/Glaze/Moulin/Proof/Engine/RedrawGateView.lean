import Ml87.Glaze.Moulin.Proof.Engine.RedrawLog
-- A copy of `Moulin.Proof.Engine.RedrawGateView`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u : Secrets}
  {w : World G} {c : ℕ} {a b : Run G} {κ : Kept G}

theorem rid_upto {d : Digest G} {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ d.2.length) : (upto d n).rid = d.rid := by
  simp only [upto, Digest.rid, List.getLast?_drop]
  rw [if_neg (by omega)]
theorem upto_one {d : Digest G} (h : 1 ≤ d.2.length) : upto d 1 = d.rid := by
  obtain ⟨t, l⟩ := d
  rcases List.eq_nil_or_concat l with rfl | ⟨l, r, rfl⟩
  · simp at h
  · simp [upto, Digest.rid]
theorem upto_near {d d' : Digest G} (h : d.near = d'.near) (n : ℕ) : (upto d n).near = (upto d' n).near := by
  rw [upto, upto, Digest.length_of_near h]; exact Digest.drop_of_near h _
theorem said_of_near {d d' : Digest G} (h : d.near = d'.near) {y y' : Common G}
    (hy : y ∈ d.2.reverse[before d.1 + 1]?) (hy' : y' ∈ d'.2.reverse[before d.1 + 1]?) : y.body.y = y'.body.y := by
  obtain ⟨r', hr', e', -⟩ := Digest.fourth_of_near h hy
  rw [← e', Option.some.inj (hr'.symm.trans hy')]
theorem find_run (hw : w.Sane ρ) (ha : a ∈ w.runs) (hd : a.dg.2 ≠ []) {p : Run G → Bool} (hp : p a = true)
    (h : ∀ b, p b = true → b.party = a.party ∧ b.dg.rid.near = a.dg.rid.near) : w.runs.find? p = some a := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨a, ha, hp⟩)
  have := h b (List.find?_some hb)
  rw [hb, hw.eq_of_near ha (List.mem_of_find?_eq_some hb) this.1.symm hd this.2.symm]
theorem run_self (hw : w.Sane ρ) (ha : a ∈ w.runs) (hd : a.dg.2 ≠ []) : w.run a.dg a.party = some a :=
  find_run hw ha hd (by simp) fun b hb => by simp only [decide_eq_true_eq] at hb; exact ⟨hb.1, by rw [hb.2]⟩
theorem holds_self (hw : w.Sane ρ) (ha : a ∈ w.runs) (hd : a.dg.2 ≠ []) (hn : a.party ∈ a.dg.1.new) :
    w.holds a.dg a.party = a.given := by
  rw [World.holds, if_pos hn, find_run hw ha hd (by simp) fun b hb => by simpa using hb]; rfl
theorem run_spec {d : Digest G} {j : Party G} (h : w.run d j = some b) : b ∈ w.runs ∧ b.party = j ∧ b.dg = d :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

variable (ρ s i u) in
structure Ended (w : World G) (c : ℕ) (b : Run G) (κ : Kept G) : Prop where
  long : 2 ≤ b.dg.2.length
  given : κ.given = b.given
  seals : b.party ∈ b.dg.1.old →
    ∃ τ ∈ w.tag .one b.dg.rid b.party, τ.dealing = (scene ρ s b.dg.1).dealing b.party κ.σ (looseOf i u c b)
  lo : b.party ∈ b.dg.1.old → κ.lo = looseOf i u c b
  zero : b.party ∉ b.dg.1.old → κ.σ = 0
  fresh : c = i → b.Leads → ∀ v, κ.σ (.inl v) = u.1 v - cell (b.parts ρ s (.ph v.1)) v.2
  four : b.dg.1.to.isSome → before b.dg.1 < b.dg.2.length ∧
    w.fours.lookup (upto b.dg (before b.dg.1)).near = some κ.h.g ∧
    (∃ y ∈ b.dg.2.reverse[before b.dg.1 + 1]?, κ.h.y = y.body.y) ∧
    (b.party ∈ b.dg.1.new → κ.h.y b.party = said κ.h.g κ.given)
  ran : b.party ∈ b.dg.1.old → ∃ g₀, Ran (ρ.lay b.dg.1) κ g₀
  sound : b.Leads → (scene ρ s b.dg.1).Sound b.sums b.first b.rest κ
theorem Ended.ne (h : Ended ρ s i u w c b κ) : b.dg.2 ≠ [] := fun e => by have := h.long; simp [e] at this
theorem Logged.ended {hs : Hist G} (L : Logged ρ s i u w c b hs) (hk : b.kept = some κ) : Ended ρ s i u w c b κ := by
  obtain ⟨⟨⟨m₁, r₁⟩, h₁, ⟨m₂, r₂⟩, h₂, hg, hσ, h0, hf⟩, h4, hr⟩ := L.kept κ hk
  have l2 : 1 < hs.length := (List.getElem?_eq_some_iff.1 h₂).1
  obtain ⟨p₁, ⟨y₁, hy₁, b₁⟩, e₁, -⟩ := L.past 0 m₁ r₁ h₁
  obtain ⟨p₂, -, -, g₂, -⟩ := L.past 1 m₂ r₂ h₂
  have t1 : (hs.take 1).length = 1 := by simp; omega
  have e₂ : m₂.echo = some .one := p₂.1.2.1.2 t1
  refine ⟨by rw [← L.length]; omega, hg.trans (g₂ e₂), fun ho => ?_, fun ho => (hσ ho).2, h0, fun hc hl v => ?_, fun ht => ?_, hr,
    fun hl => L.sound hl κ hk⟩
  · have := p₂.2.2 .one e₂ (mem_union_left _ ho)
    rw [t1, upto_one (by rw [← L.length]; omega)] at this
    exact ⟨_, this, (hσ ho).1⟩
  · have hs : b.sums = r₁.body.ring := by
      rw [Run.sums, ← List.head?_reverse, List.head?_eq_getElem?, hy₁, b₁]; rfl
    rw [hf u.1 (by simp [freshOf, hc, hl]) v, Run.parts, hs, p₁.2.1 (by simp), e₁]
  · obtain ⟨⟨m₄, r₄⟩, h₄, ⟨m₅, r₅⟩, h₅, e₄, g₄, y₅, hy⟩ := h4 ht
    obtain ⟨-, -, -, -, f₄⟩ := L.past _ m₄ r₄ h₄
    obtain ⟨-, ⟨y, hy', b₅⟩, -⟩ := L.past _ m₅ r₅ h₅
    exact ⟨by rw [← L.length]; exact (List.getElem?_eq_some_iff.1 h₄).1, by rw [g₄]; exact f₄ e₄,
      ⟨y, hy', by rw [y₅, ← b₅]⟩, hy⟩
variable (h : Reach ρ s (mode (F := F) ρ s π i u false) w)
include h
theorem ended (hb : w.runs[c]? = some b) (hk : b.kept = some κ) : Ended ρ s i u w c b κ :=
  let ⟨_, L⟩ := logged h hb; L.ended hk
theorem seat_ended (ha : AtGate w c a) {j : Party G} (hj : j ∈ (a.dg.1.old ∪ a.dg.1.new) \ G.C) :
    ∃ c' b κ, w.runs[c']? = some b ∧ b.party = j ∧ b.dg.held j = a.dg.held j ∧ b.kept = some κ ∧
      Ended ρ s i u w c' b κ := by
  obtain ⟨b, hm, hs, hd, hk⟩ := gate_seat h (ha.2.2.2 j hj)
  obtain ⟨c', hc⟩ := List.getElem?_of_mem hm
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  exact ⟨c', b, κ, hc, hs, hd, hκ, ended h hc hκ⟩
theorem member_ended (ha : AtGate w c a) {j : Party G} (hj : j ∈ (a.dg.1.old ∪ a.dg.1.new) \ G.C) (ho : j ∈ a.dg.1.old) :
    ∃ c' b κ, w.runs[c']? = some b ∧ w.run a.dg j = some b ∧ b.party = j ∧ b.dg = a.dg ∧ b.kept = some κ ∧
      Ended ρ s i u w c' b κ := by
  obtain ⟨b, hb, hm, hk⟩ := gate_run h (ha.2.2.2 j hj) ho
  obtain ⟨c', hc⟩ := List.getElem?_of_mem hm
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  exact ⟨c', b, κ, hc, hb, (run_spec hb).2.1, (run_spec hb).2.2, hκ, ended h hc hκ⟩
theorem outside_zero {d : Digest G} {j : Party G} (hj : j ∉ d.1.old) :
    ((w.run d j).bind (·.kept)).elim 0 (·.σ) = 0 := by
  cases hb : w.run d j with
  | none => rfl
  | some b =>
    obtain ⟨hm, rfl, rfl⟩ := run_spec hb
    obtain ⟨c', hc⟩ := List.getElem?_of_mem hm
    cases hk : b.kept with
    | none => simp [hk]
    | some κ => simpa [hk] using (ended h hc hk).zero hj
end Moulin.Engine.Redraw
