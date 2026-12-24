import MoulinHelped.Proof.AlgSpread
import MoulinHelped.Proof.Blame.EarlyStep
import MoulinHelped.Proof.Blame.Glob
import MoulinHelped.Proof.Blame.LateFrame
import MoulinHelped.Proof.Blame.LoadLined
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {z : St (later G g)} {t : Task G} {m : CoordRuns G}

theorem holds_of_grows {w w' : World G} (hw : w.Sane Task.plan) (hw' : w'.Sane Task.plan) (e : w.Grows w') {c : ℕ} {a : PrepRun G}
    (ha : w.runs[c]? = some a) (two : 2 ≤ a.transcript.past.length) (h0 : a.transcript.task.slots = 0) {d : Transcript G} (hd : a.transcript.sid = d.sid) :
    w'.holds d a.party = w.own a := by
  have ne : a.transcript.past ≠ [] := fun h => by simp [h] at two
  obtain ⟨b, hb, b1, b2, b3, -, b5, b4, -⟩ := e.runs c a ha
  have rid := Glob.rid_suffix b2 b3 ne
  rw [World.holds, mate_eq hw'.toTidy (List.mem_of_getElem? hb) b1 (rid ▸ Transcript.rid_isSome.2 ne) (rid.trans hd),
    ← own_of_grows hw.toTidy hw'.toTidy e ha]
  simp only [Option.elim, World.own, rid, b1, (b4 two).1 h0, (b4 two).2, b5 ne]
theorem share_mem {s : State G} {S key K j} (hj : j ∈ S) (h : (s.share (.batch S key K) j).isSome) :
    (j, key, (s.share (.batch S key K) j).getD 0) ∈ s.stored := by
  simp only [State.share, Task.parties, hj, if_true, Option.isSome_map] at h ⊢
  obtain ⟨⟨j', key', x⟩, hx⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨rfl, rfl⟩ : j' = j ∧ key' = key := by simpa using List.find?_some hx
  rw [hx]
  exact List.mem_of_find?_eq_some hx

def loadPoints (t : Task G) (κ : PrepResult G) (O : Party G → PartyState G) (u : ℕ → Vals) (j : Party G) : OutputShares :=
  Function.update (κ.out j (O j) + Pi.single .pad (padOver j (t.padSet j) (O j).streams .online)) .key
    (curve t.f (fun m => cut (2944, 1280) (u m)) (G.point j))
theorem pass_settles {S key K} {d : Transcript G} (ht : d.task = .batch S key K) (ok : d.task.Ok) (h0 : d.task.slots = 0)
    {z' : St (later G g)} (g₁ : Glob g z) (g₂ : Glob g z') {c r p a b κ I x} (h : Crosses z c r p a b κ I x z') (db : b.transcript = d)
    (hj : a.party ∈ d.task.parties \ G.corrupt) {O : Party G → PartyState G} (held : z'.1.holds d a.party = O a.party) {u : ℕ → Vals}
    (good : ¬ Bad g key u z) (hm : z.2.1.runs.length < z'.2.1.runs.length → z.2.1.runs.length ∈ m.online) :
    Settled (loadPoints d.task κ O u) d a.party z.2.1.runs.length
      (PartySteps.run g (some <$> openMaskedKey d.task a.party key (d.reply 4).word κ.revealed)) x m z'.2.1 := by
  obtain ⟨v, -, hb'⟩ := h.form
  have sb : b.party = a.party := by rw [hb']; rfl
  have ta : a.transcript.task = d.task := by rw [← db, hb']; rfl
  have mem : b ∈ z'.1.runs := by rw [h.runs]; exact List.mem_set (List.getElem?_eq_some_iff.1 h.get).1 _
  have ob : z'.1.own b = O a.party := by
    rw [← held, World.holds, mate_eq g₂.sane.toTidy mem sb (by rw [h.rid]; rfl) (by rw [db])]
    rfl
  obtain ⟨u', hu', er⟩ := enter_eval h.enter
  have zero : (z'.1.committed.lookup I).getD 0 = 0 := by
    rcases hl : z'.1.committed.lookup I with _ | v
    · rfl
    · obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 hl
      exact g₂.zero (I, v) (by simp [e'])
  have share : (z.2.1.share d.task a.party).getD 0 = curve d.task.f u (G.point a.party) := by
    have h1 := g₁.shares a (List.mem_of_getElem? h.get)
    rw [ta] at h1
    rw [ht] at h1 ok hj ⊢
    by_contra n
    exact good (.inr ⟨_, sdiff_subset_sdiff ok.1 (Subset.refl _) hj, _, share_mem (mem_sdiff.1 hj).1 h1, n⟩)
  have cs : cut (2944, 1280) (curve d.task.f u (G.point a.party)) = curve d.task.f (fun m => cut (2944, 1280) (u m)) (G.point a.party) :=
    map_curve (cutL _) ..
  generalize he : z'.1.entryAt I b κ = e at hu' er
  have e1 : e.party = a.party := by rw [← he]; exact sb
  have e2 : e.transcript = d := by rw [← he]; show b.transcript.afterCommit = d; rw [db, Transcript.after_plain h0]
  have e3 : e.revealed = κ.revealed := by rw [← he]; rfl
  have e4 : e.out = κ.out a.party (O a.party) + Pi.single .pad (padOver a.party (d.task.padSet a.party) (O a.party).streams .online) := by
    rw [← he, World.entryAt]
    simp only [ob, zero, sb, db, Pi.zero_apply, add_zero]
  have flow : e.flow = some <$> openMaskedKey d.task a.party key (d.reply 4).word κ.revealed := by
    simp only [Entry.flow, e1, e2, e3, ht]
  have own : (e.run z.2.1 u').own.2 = loadPoints d.task κ O u a.party := by
    simp only [Entry.draw, e2, ht] at hu'
    cases (PMF.mem_support_pure_iff ..).1 hu'
    simp only [Entry.run, e1, e2, e4, loadPoints, Pi.single_zero, add_zero]
    rw [← cs, ← share, ht]; rfl
  have len := (settle_frame (g := g) z.2.1.runs.length e.flow (z.2.1.add (e.run z.2.1 u'))).2.1
  rw [← er] at len
  have := settle_spec (g := g) (o := loadPoints d.task κ O u) (m := m) e.flow (add_get z.2.1 _) rfl (own.trans (congrArg _ e1.symm))
    (hm (by simp [len, State.add]))
  rw [← er, flow] at this
  simpa only [Entry.run, e1, e2] using this

theorem door_load (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {S key K} (ht : t = .batch S key K) (ok : t.Ok) (h0 : t.slots = 0)
    (hz : Reached g z) {h : RoundLog G} {c : Party G → ℕ} (tied : Tied t h c m z.1) {i : Party G} {κ : PrepResult G}
    (done : (t.plan.party t i).after h.gots = .done κ) (u : ℕ → Vals) :
    ∃ o d, d.task = t ∧ Door t g o d key u h.last (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c none (Lined t o)
      (fun j => some <$> openMaskedKey t j key (h.rounds[3]?.elim 0 (·.2.broadcast.word)) κ.revealed) m z := by
  have hb : t.Batch := ⟨ok, S, key, K, ht⟩
  have sane := (glob hG hρ hz).sane
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  obtain ⟨-, σ, -, -, -, -, hσ, -⟩ := (tied.runs j₀ hj₀).run h0 sane e
  have st := (member_done h0).1 done
  have two : 2 ≤ l.length := by
    by_contra hn
    obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots, e]; omega)
    cases st.symm.trans hσ
  obtain ⟨out, r₃, hκ, hout⟩ := done_ended (hρ t ok h0) hb.new st
  obtain ⟨d, hd⟩ : ∃ d : Transcript G, d = ⟨t, y.2.broadcast :: (h.digest t).past⟩ := ⟨_, rfl⟩
  have dt : d.task = t := by rw [hd]
  obtain ⟨O, held⟩ : ∃ O : Party G → PartyState G, ∀ {w' : World G}, w'.Sane Task.plan → z.1.Grows w' → ∀ {j}, j ∈ t.parties \ G.corrupt →
      w'.holds d j = O j := by
    refine ⟨fun j => (z.1.runs[c j]?).elim ⟨0, 0, 0⟩ z.1.own, fun hw' gr j hj => ?_⟩
    obtain ⟨-, a, ha, rfl, da, -⟩ := tied.runs j hj
    have len : a.transcript.past.length = l.length := by rw [da, (digest_gots e).2.1]
    rw [holds_of_grows sane hw' gr ha (by omega) (by rw [da]; exact h0) (Glob.rid_suffix (by rw [da, hd]; rfl) (by rw [da, hd]; exact List.suffix_cons _ _)
      fun h0 => by simp [h0] at len; omega).symm]
    simp only [ha, Option.elim]
  have word : h.rounds[3]?.elim 0 (·.2.broadcast.word) = (d.reply 4).word := by
    have : d.past.reverse = h.rounds.map (·.2.broadcast) := by simp [hd, RoundLog.digest, e]
    rw [Transcript.reply, this, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h.rounds[3]? <;> rfl
  refine ⟨loadPoints t κ O u, d, dt, ?_⟩
  rw [(digest_gots (t := t) e).2.2.2, word]
  refine (Gives.gather (fun _ z' => Reached g z' ∧ z.1.Grows z'.1 ∧ TagsStand t h y c (t.plan.sentAt t i (l.length + 1) σ).echo z'.1)
    (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => Bad g key u z ∨ Raw t g (loadPoints t κ O u) d j x.2.2 true false none
      (Lined t (loadPoints t κ O u)) (some <$> openMaskedKey t j key (d.reply 4).word κ.revealed) x.1 m z.2.1)
    (fun j hj m z₁ hI hP => Gives.visit_late (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI => have s₁ := (glob hG hρ hI.1).sane; ⟨⟨reached_steady.free hf hI.1, hI.2.1.trans (free_grows hG hρ hf s₁),
      hI.2.2.grows (free_grows hG hρ hf s₁)⟩, fun j _ y => Or.imp ((bad_steady key u).free hf) fun h => h.free hf le⟩)
    ⟨hz, .refl _, tied_ready h0 sane e tied hσ i⟩ tied.runs).mono fun y m' z' ⟨le, _, said, hd, hp⟩ => ⟨le, ?_⟩
  swap
  · by_cases hB : Bad g key u z'
    · exact .inl hB
    · exact .inr ⟨said, hd, fun j hj => (hp j hj).resolve_left hB⟩
  have g₁ := glob hG hρ hI.1
  have z₂ := reached_steady _ _ hI.1 r hr
  have g₂ := glob hG hρ z₂
  have gr := grows_step hG hρ g₁.sane hr
  have mv := moves_of hG hρ hr
  refine ⟨le_grown .., ⟨z₂, hI.2.1.trans gr, hI.2.2.grows gr⟩, ?_, fun j' hj' n => ⟨fun h => h.frame mv
    (fun r p e => n (tied_inj tied hj' hj (Move.reply.inj e).1.symm)) nofun (List.subset_append_left _ _), fun y =>
      Or.imp (fun h => bad_steady key u _ _ h r hr) fun h => h.spared (spares_early (x := .reply _ _ _) nofun hr _) (List.subset_append_left _ _)⟩⟩
  obtain ⟨-, a, ha, sa, da, -⟩ := id hP
  rcases hears_tied h0 g₁.sane hb e ((tied.formed l.length y (by simp [e])).congr (by simp [e])) (fun hl0 => by simp [hl0] at two) hj hP hσ
    (by rw [(sentAt_echo i _ σ).1]; exact hI.2.2) with h' | ⟨i, hi, h'⟩
  swap
  · obtain ⟨μ', hy⟩ := mv
    exact .inr (.inr (.inl ⟨⟨i, hi, (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm⟩, nofun⟩))
  rw [(member_done h0).2 st] at h'
  obtain ⟨a', b, κ', I, x⟩ := (strict_reply hr).resolve_left fun n => n.2 κ h'
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans x.get)
  obtain rfl : κ = κ' := PartySteps.done.inj (Sum.inr.inj (Option.some.inj (h'.symm.trans x.hears)))
  by_cases hB : Bad g key u r.2
  · exact .inl hB
  obtain ⟨v, -, hb'⟩ := x.form
  have db : b.transcript = d := by rw [hb', heard, da, hd]; rfl
  have mem : b ∈ r.2.1.runs := by rw [x.runs]; exact List.mem_set (List.getElem?_eq_some_iff.1 ha).1 _
  refine .inr (.inr (.inr ⟨?_, nofun, ?_⟩))
  · obtain ⟨c', hc'⟩ := g₂.firm (Bool.eq_false_iff.2 fun h => hB (.inl h)) b mem (by rw [hb']; rfl) (by rw [db, dt]; exact hb.new)
      (by rw [db, dt]; exact h0)
    simp only [db, World.points, dt] at hc'
    rw [hκ]
    exact lined_entry hout r₃ ⟨c', fun j hj => by rw [← held g₂.sane (hI.2.1.trans gr) hj]; exact hc' j hj⟩ _ _
  · subst sa
    rw [← dt]
    exact pass_settles (dt.trans ht) (dt ▸ ok) (dt ▸ h0) g₁ g₂ x db (dt ▸ hj) (held g₂.sane (hI.2.1.trans gr) hj)
      (fun h => hB (bad_steady key u _ _ h r hr)) fun h => by simp [h]
end MoulinHelped
