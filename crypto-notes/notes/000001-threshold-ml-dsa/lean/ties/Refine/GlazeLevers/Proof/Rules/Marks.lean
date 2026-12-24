import Refine.GlazeLevers.Proof.Rules
import Refine.GlazeLevers.Proof.Check
import Refine.GlazeSamples.Proof.Marks
/-! # A failed digit test of a proof marks its prover -/
noncomputable section
namespace Refine.GlazeLevers.Sign.Rules
open Classical
open GlazeJoined (verified)
open GlazeSamples.Sign.Rules (kept back firsts fold_len)

/-- The verdict on the proof of place j stands at the number of its partner. -/
theorem verdict {O : GlazeSamples.Prover.Fns} {Γ : GlazeJoined.Setting} {p : Pool} {l read failed} (hp : p.run.place < p.run.size) (hT : Γ.T ≤ p.run.size)
    (hv : p.verdicts O l (verified p.run.place p.run.size Γ.T) read = some failed) {i j x} (hi : ((verified p.run.place p.run.size Γ.T).zip read)[i]? = some (j, x)) :
    let n := if p.run.place < j then j - 1 else j
    (j < p.run.size ∧ j ≠ p.run.place) ∧ n < p.run.size - 1 ∧ failed.length = p.run.size - 1 ∧ failed[n]? = O.fails x p.run.party i (l.partner p.run.ask.set[j]!) := by
  set places := verified p.run.place p.run.size Γ.T
  let key (j : ℕ) := if p.run.place < j then j - 1 else j
  have mem {j} (m : j ∈ places) : j < p.run.size ∧ j ≠ p.run.place := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 m
    have := List.mem_range'_1.1 hs
    rw [back hp (by omega) (by omega)]; split <;> omega
  have nd : (places.map key).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb e => ?_) (List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range')
    · have := mem ha; have := mem hb; simp only [key] at e; split_ifs at e <;> omega
    · have := List.mem_range'_1.1 ha; have := List.mem_range'_1.1 hb
      rw [back hp (by omega) (by omega), back hp (by omega) (by omega)] at e; split_ifs at e <;> omega
  have hj := mem (List.of_mem_zip (List.mem_of_getElem? hi)).1
  obtain ⟨len, -, each⟩ := kept (fun a : (ℕ × O.Read) × ℕ => O.fails a.1.2 p.run.party a.2 (l.partner p.run.ask.set[a.1.1]!)) (fun a => key a.1) _ 0 _ failed
    ((show (places.zip read).map (fun a => key a.1) = ((places.zip read).map Prod.fst).map key by simp) ▸ nd.sublist ((firsts _ _).map key)) hv
  have lt : key j < p.run.size - 1 := by simp only [key]; split <;> omega
  have yes := each i (j, x) hi (by simpa using lt)
  rw [Nat.zero_add] at yes
  exact ⟨hj, lt, by simpa using len, yes⟩
theorem marks : Marks := by
  intro O Γ p l read failed σ checked t write l' places hp hT es ep hv ht i j x hi bad
  obtain ⟨hj, lt, -, yes⟩ := verdict hp hT hv hi
  rw [bad] at yes
  let key (j : ℕ) := if p.run.place < j then j - 1 else j
  have size : σ.size = p.run.size := by rw [Sess.size, es]; rfl
  obtain ⟨c, e⟩ := GlazeLasting.Desk.Meet.others hp hj.1 hj.2.symm
  have lo : σ.partners.length = p.run.size - 1 := by simp [Sess.partners, Sess.others, size, ep, List.length_erase_of_mem (List.mem_range.2 hp)]
  have at' : σ.partners[key j]! = p.run.ask.set[j]! := by
    rw [getElem!_pos _ _ (lo ▸ lt)]
    simp only [Sess.partners, Sess.others, size, ep, es, List.getElem_map]
    exact congrArg (p.run.ask.set[·]!) e
  obtain ⟨-, -, tested, -, refused⟩ := Check.once
  obtain ⟨-, -, a, b⟩ := tested σ l checked failed _ ht
  have hit : failed[key j]! = true ∨ Check.Fails σ l checked (key j) := .inl (by simp [key, yes])
  exact ⟨at' ▸ b _ (lo ▸ lt) hit, fun σ' L => refused σ' L t (a.2 ⟨_, lo ▸ lt, hit⟩)⟩
theorem cleared : Cleared := by
  rintro H O Γ p l b m w k t write l' σ' L hp hT ⟨read, op, σ, -, checked, failed, -, hv, ht⟩ acc
  refine ⟨read, op, ?_, fun i j x hi => ?_⟩
  · obtain ⟨handed, hh, all⟩ := op
    rw [← all.length_eq]; simp [(GlazeSamples.Hub.framed_length hh).1, GlazeJoined.cut, verified]
  obtain ⟨-, lt, lf, yes⟩ := verdict hp hT hv hi
  have lo : failed.length = σ.partners.length := by
    by_contra c
    simp only [Check.text, Check.test, GlazeLasting.need, if_neg c, bind, Except.bind] at ht
    split at ht <;> cases ht
  obtain ⟨-, -, tested, -, refused⟩ := Check.once
  obtain ⟨-, -, a, -⟩ := tested σ l checked failed _ ht
  generalize (if p.run.place < j then j - 1 else j) = n at lt yes
  rw [← lf] at lt
  rw [← yes, List.getElem?_eq_getElem lt]
  cases e : failed[n]'lt
  · rfl
  · exact absurd acc (refused σ' L t (a.2 ⟨_, lo ▸ lt, .inl (by rw [getElem!_pos failed _ lt]; exact e)⟩))
theorem ends : Ends := by
  refine ⟨fun H S C O Γ κ s l p hp ad wn => ⟨fun y next ρ l' no tk => ?_, fun m b w k t write l' hb e len ps => completes hp ad wn hb e len ps⟩, ?_⟩
  · have hp : s.pool = some p := hp
    simp only [Signer.step, Signer.round, Signer.admitted, Signer.stored, hp, ad, wn, Option.isSome_none, Bool.false_eq_true, if_false, if_neg no, tk, Option.map_some]
    exact ⟨_, _, rfl⟩
  intro O p l places read failed σ k y checked hp es ep rd v
  have n := fold_len (fun a : (ℕ × O.Read) × ℕ => O.fails a.1.2 p.run.party a.2 (l.partner p.run.ask.set[a.1.1]!))
    (fun a => if p.run.place < a.1.1 then a.1.1 - 1 else a.1.1) _ _ _ v
  have size : σ.size = p.run.size := by rw [Sess.size, es]; rfl
  have lo : σ.partners.length = p.run.size - 1 := by simp [Sess.partners, Sess.others, size, ep, List.length_erase_of_mem (List.mem_range.2 hp)]
  have a : σ.admitted l = .ok () := by
    simp only [Check.read] at rd
    cases e : σ.admitted l with
    | error x => rw [e] at rd; cases rd
    | ok u => rfl
  simp only [Check.test, a, GlazeLasting.need, if_pos (show failed.length = σ.partners.length by rw [n, lo]; simp)]
  exact ⟨_, rfl⟩
open GlazeLasting.Sign.Rules (after_cases test_ok need_ok orElse_ok) in
theorem ready : Ready := by
  intro _ H S C O Γ κ s l c r s' l' e m u x hc hr
  subst hc hr
  rcases onBlock_cases (show s.onBlock l (.ok ()) (·.prove H O Γ κ l m u) = _ from e) with ⟨⟨_, z⟩, -⟩ | ⟨p, hp, -, -, -, y, q, h, hy, -⟩
  · cases z
  rcases after_cases h with ⟨e', z, -⟩ | ⟨⟨b, t, q₀⟩, ht, -⟩
  · subst z; cases hy
  simp only [Pool.take, test_ok, need_ok, orElse_ok] at ht
  obtain ⟨_, -, b', hb, y, hy, _, ⟨rd, -, -⟩, -⟩ := ht
  exact ⟨p, hp, b', hb, rd⟩
theorem tries : Tries := by
  intro _ σ l dg y i m h5 ad rd w tb
  obtain ⟨w, ew⟩ := Option.ne_none_iff_exists'.1 w
  have all : ∀ v : List GlazeSamples.Macs, (∀ a ∈ v, a.columns ≠ none) → ∃ t, (v.mapM fun a => GlazeLasting.due a.columns) = .ok t := by
    intro v; induction v with
    | nil => exact fun _ => ⟨_, rfl⟩
    | cons a v ih =>
      intro h
      obtain ⟨t, et⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      obtain ⟨c, ec⟩ := Option.ne_none_iff_exists'.1 (h a List.mem_cons_self)
      exact ⟨c :: t, by rw [List.mapM_cons, ec, et]; rfl⟩
  obtain ⟨t, et⟩ := all σ.keys tb
  unfold Session.testEarly
  rw [Sess.turn, GlazeLasting.need, if_pos h5, ad, rd, ew, et]
  exact ⟨_, rfl⟩

end Refine.GlazeLevers.Sign.Rules
