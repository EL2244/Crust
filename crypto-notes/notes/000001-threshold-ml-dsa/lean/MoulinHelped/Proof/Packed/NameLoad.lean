import MoulinHelped.Proof.Blame.Load
import MoulinHelped.Proof.Packed.CallLined
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Name
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {z : St (later G g)} {t : Task G} {m : CoordRuns G}

theorem holds_of_grows' {w w' : World G} (hw : w.Sane Task.plan) (hw' : w'.Sane Task.plan) (e : w.Grows w') {c : ℕ}
    {a : PrepRun G} (ha : w.runs[c]? = some a) (ten : (if a.transcript.task.slots = 0 then 2 else 10) ≤ a.transcript.past.length) {d : Transcript G}
    (hd : a.transcript.sid = d.sid) : w'.holds d a.party = w.own a := by
  have two : 2 ≤ a.transcript.past.length := by split_ifs at ten <;> omega
  have ne : a.transcript.past ≠ [] := fun h => by simp [h] at two
  obtain ⟨b, hb, b1, b2, b3, -, b5, b4, -⟩ := e.runs c a ha
  have rid := Glob.rid_suffix b2 b3 ne
  rw [World.holds, mate_eq hw'.toTidy (List.mem_of_getElem? hb) b1 (rid ▸ Transcript.rid_isSome.2 ne) (rid.trans hd),
    ← own_of_grows hw.toTidy hw'.toTidy e ha]
  simp only [Option.elim, World.own, rid, b1, e.handed ha hb ten, (b4 two).2, b5 ne]
theorem share_after {s : State G} (hk : t.slots ≠ 0) {j : Party G} (hj : j ∈ t.holders) : s.share t.afterCommit j = s.share t j := by
  obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed hk
  have hj' : j ∈ S := Task.holders_subset _ hj
  simp only [Task.afterCommit, State.share, Task.parties, hj, hj', if_true]

theorem lock_done (ok : Ok t) {h : RoundLog G} {l : List ((Party G → Message G) × View G)} {y : (Party G → Message G) × View G}
    (e : h.rounds = l ++ [y]) (short : l.length < 18) {i : Party G} (hi : i ∈ t.holders) {κ : PrepResult G}
    (done : (t.plan.party t i).after h.gots = .done κ) :
    let d : Transcript G := ⟨t, y.2.broadcast :: (h.digest t).past⟩
    l.length = 17 ∧ Goes t d.reply 17 ∧ κ = ended t d.reply ∧ ∀ j ∈ t.holders, (t.plan.party t j).after h.gots = .done κ := by
  intro d
  have hg : d.gots = h.gots := by simp [d, Transcript.gots, (digest_gots (t := t) e).2.2.1]
  have hn : d.past.length = l.length + 1 := by simp [d, (digest_gots (t := t) e).2.1]
  have st (j : Party G) := stages G t ok t.plan j d rfl
  obtain ⟨s1, s2, s3⟩ := st i
  simp only [hg, hn] at s1 s2 s3
  have n18 : 18 ≤ l.length + 1 := by
    by_contra lt
    by_cases go : Goes t d.reply (l.length + 1)
    · obtain ⟨⟨k, hk⟩, -⟩ := s1 (by omega) go
      cases done.symm.trans hk
    · rw [s3 (by rwa [min_eq_left (by omega)])] at done; cases done
  have go : Goes t d.reply 17 := by
    by_contra go
    rw [s3 (by rwa [min_eq_right (by omega)])] at done; cases done
  have dn := (s2 n18 go).1
  rw [if_pos hi, done] at dn
  cases dn
  refine ⟨by omega, go, rfl, fun j hj => ?_⟩
  obtain ⟨-, s2', -⟩ := st j
  simp only [hg, hn] at s2'
  rw [(s2' n18 go).1, if_pos hj]

theorem pass_settles_packed {S key K} {d : Transcript G} (ht : d.task = .batch S key K) (ok : d.task.Ok) (hk : d.task.slots ≠ 0)
    {z' : St (later G g)} (g₁ : Glob g z) (g₂ : Glob g z') {c r p a b κ I x} (h : Crosses z c r p a b κ I x z') (db : b.transcript = d)
    (hj : a.party ∈ d.task.holders \ G.corrupt) {O : Party G → PartyState G} (held : z'.1.holds d a.party = O a.party) {u : ℕ → Vals}
    (good : ¬ Bad g key u z) (hm : z.2.1.runs.length < z'.2.1.runs.length → z.2.1.runs.length ∈ m.online) :
    Settled (loadPoints d.task κ O u) d.afterCommit a.party z.2.1.runs.length
      (PartySteps.run g (some <$> openMaskedKey d.task.afterCommit a.party key (d.afterCommit.reply 4).word κ.revealed)) x m z'.2.1 := by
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
  have hj' : a.party ∈ d.task.parties \ G.corrupt := mem_sdiff.2 ⟨Task.holders_subset _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  have share : (z.2.1.share d.task.afterCommit a.party).getD 0 = curve d.task.f u (G.point a.party) := by
    have h1 := g₁.shares a (List.mem_of_getElem? h.get)
    rw [ta] at h1
    rw [share_after hk (mem_sdiff.1 hj).1]
    rw [ht] at h1 ok hj' ⊢
    by_contra n
    exact good (.inr ⟨_, sdiff_subset_sdiff ok.1 (Subset.refl _) hj', _, share_mem (mem_sdiff.1 hj').1 h1, n⟩)
  have cs : cut (2944, 1280) (curve d.task.f u (G.point a.party)) = curve d.task.f (fun m => cut (2944, 1280) (u m)) (G.point a.party) :=
    map_curve (cutL _) ..
  obtain ⟨S', key', K', k', w', T', e'⟩ := Task.packed hk
  have kk : key' = key := by rw [ht] at e'; cases e'; rfl
  subst kk
  have hta : d.task.afterCommit = .batch d.task.holders key' ⟨K', 0, 0, T'⟩ := by rw [e']; rfl
  generalize he : z'.1.entryAt I b κ = e at hu' er
  have e1 : e.party = a.party := by rw [← he]; exact sb
  have e2 : e.transcript = d.afterCommit := by rw [← he]; show b.transcript.afterCommit = d.afterCommit; rw [db]
  have e3 : e.revealed = κ.revealed := by rw [← he]; rfl
  have e4 : e.out = κ.out a.party (O a.party) + Pi.single .pad (padOver a.party (d.task.padSet a.party) (O a.party).streams .online) := by
    rw [← he, World.entryAt]
    simp only [ob, zero, sb, db, Pi.zero_apply, add_zero]
  have flow : e.flow = some <$> openMaskedKey d.task.afterCommit a.party key' (d.afterCommit.reply 4).word κ.revealed := by
    simp only [Entry.flow, e1, e2, e3, Transcript.after_t, hta]
  have own : (e.run z.2.1 u').own.2 = loadPoints d.task κ O u a.party := by
    simp only [Entry.draw, e2, Transcript.after_t, hta] at hu'
    cases (PMF.mem_support_pure_iff ..).1 hu'
    simp only [Entry.run, e1, e2, e4, Transcript.after_t, loadPoints, Pi.single_zero, add_zero]
    rw [← cs, ← share, hta]; rfl
  have len := (settle_frame (g := g) z.2.1.runs.length e.flow (z.2.1.add (e.run z.2.1 u'))).2.1
  rw [← er] at len
  have := settle_spec (g := g) (o := loadPoints d.task κ O u) (m := m) e.flow (add_get z.2.1 _) rfl (own.trans (congrArg _ e1.symm))
    (hm (by simp [len, State.add]))
  rw [← er, flow] at this
  simpa only [Entry.run, e1, e2] using this

theorem after_reply_four {d : Transcript G} (hk : d.task.slots ≠ 0) (h3 : 3 ≤ d.past.length) : d.afterCommit.reply 4 = d.reply 7 := by
  have h3' : 3 ≤ d.past.reverse.length := by rw [List.length_reverse]; exact h3
  simp only [Transcript.afterCommit, if_neg hk, Transcript.reply, List.reverse_reverse]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_take]; omega)]
  simp [min_eq_left h3]

theorem door_load_packed (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {S key K} (ht : t = .batch S key K) (ok : t.Ok)
    (hk : t.slots ≠ 0) (hz : Reached g z) {h : RoundLog G} {c : Party G → ℕ} (tied : Tied t h c m z.1) {i : Party G} (hi : i ∈ t.holders)
    {κ : PrepResult G} (done : (t.plan.party t i).after h.gots = .done κ) (u : ℕ → Vals) :
    ∃ o d, d.task = t.afterCommit ∧ Door t.afterCommit g o d key u h.last (fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) true false c none
      (Lined t.afterCommit o) (fun j => some <$> openMaskedKey t.afterCommit j key (h.rounds[6]?.elim 0 (·.2.broadcast.word)) κ.revealed) m z t.parties := by
  have hb : t.Batch := ⟨ok, S, key, K, ht⟩
  have pok : Ok t := ⟨hG, ok, hk⟩
  have sane := (glob hG hρ hz).sane
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG ok
  obtain ⟨-, -, -, -, -, short, -⟩ := waits_run pok sane e (tied.runs j₀ hj₀)
  obtain ⟨d, hd⟩ : ∃ d : Transcript G, d = ⟨t, y.2.broadcast :: (h.digest t).past⟩ := ⟨_, rfl⟩
  obtain ⟨len, go, hκ, doneAt⟩ := lock_done pok e short hi done
  rw [← hd] at go hκ
  have dt : d.task = t := by rw [hd]
  have dk : d.task.slots ≠ 0 := dt ▸ hk
  have dlen : d.past.length = 18 := by rw [hd]; simp [(digest_gots (t := t) e).2.1, len]
  obtain ⟨O, held⟩ : ∃ O : Party G → PartyState G, ∀ {w' : World G}, w'.Sane Task.plan → z.1.Grows w' → ∀ {j}, j ∈ t.parties \ G.corrupt →
      w'.holds d j = O j := by
    refine ⟨fun j => (z.1.runs[c j]?).elim ⟨0, 0, 0⟩ z.1.own, fun hw' gr j hj => ?_⟩
    obtain ⟨-, a, ha, rfl, da, -⟩ := tied.runs j hj
    have la : a.transcript.past.length = l.length := by rw [da, (digest_gots e).2.1]
    rw [holds_of_grows' sane hw' gr ha (by rw [la, da]; show (if t.slots = 0 then 2 else 10) ≤ l.length; rw [if_neg hk]; omega)
      (Glob.rid_suffix (by rw [da, hd]; rfl) (by rw [da, hd]; exact List.suffix_cons _ _) fun h0 => by simp [h0] at la; omega).symm]
    simp only [ha, Option.elim]
  have word : h.rounds[6]?.elim 0 (·.2.broadcast.word) = (d.afterCommit.reply 4).word := by
    have : d.past.reverse = h.rounds.map (·.2.broadcast) := by simp [hd, RoundLog.digest, e]
    rw [after_reply_four dk (by omega), Transcript.reply, this, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h.rounds[6]? <;> rfl
  have echoed (j : Party G) (hj : j ∈ t.holders) : (sentAt t (h.digest t).reply j (l.length + 1)).echo = t.parties := by
    rw [sentAt_echo, if_pos (by omega), echo_holder hj]
  have sub (j : Party G) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : j ∈ t.parties \ G.corrupt := by
    rw [Task.after_old] at hj
    exact mem_sdiff.2 ⟨Task.holders_subset _ (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  have kept (j : Party G) (hj : j ∈ t.afterCommit.parties \ G.corrupt) : j ∈ t.holders := by rw [Task.after_old] at hj; exact (mem_sdiff.1 hj).1
  refine ⟨loadPoints t κ O u, d.afterCommit, by rw [Transcript.after_t, dt], ?_⟩
  rw [(digest_gots (t := t) e).2.2.2, word]
  refine (Gives.gather (fun _ z' => Reached g z' ∧ z.1.Grows z'.1 ∧ TagsStand t h y c t.parties z'.1)
    (fun j m z => Waits t h (c j) j m z.1) (fun j x m z => Bad g key u z ∨ Raw t.afterCommit g (loadPoints t κ O u) d.afterCommit j x.2.2 true
      false none (Lined t.afterCommit (loadPoints t κ O u)) (some <$> openMaskedKey t.afterCommit j key (d.afterCommit.reply 4).word κ.revealed) x.1 m z.2.1 t.parties)
    (fun j hj m z₁ hI hP => Gives.visit_late (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI => have s₁ := (glob hG hρ hI.1).sane; ⟨⟨reached_steady.free hf hI.1, hI.2.1.trans (free_grows hG hρ hf s₁),
      hI.2.2.grows (free_grows hG hρ hf s₁)⟩, fun j _ y => Or.imp ((bad_steady key u).free hf) fun h => h.free hf le⟩)
    ⟨hz, .refl _, echoed i hi ▸ tied_ready pok sane e tied i⟩ fun j hj => tied.runs j (sub j hj)).mono
      fun y m' z' ⟨le, _, said, hd, hp⟩ => ⟨le, ?_⟩
  swap
  · by_cases hB : Bad g key u z'
    · exact .inl hB
    · exact .inr ⟨said, hd, fun j hj => (hp j hj).resolve_left hB⟩
  have hj' := sub j hj
  have g₁ := glob hG hρ hI.1
  have z₂ := reached_steady _ _ hI.1 r hr
  have g₂ := glob hG hρ z₂
  have gr := grows_step hG hρ g₁.sane hr
  have mv := moves_of hG hρ hr
  refine ⟨le_grown .., ⟨z₂, hI.2.1.trans gr, hI.2.2.grows gr⟩, ?_, fun j' hj'' n => ⟨fun h => h.frame mv
    (fun r p e => n (tied_inj tied (sub j' hj'') hj' (Move.reply.inj e).1.symm)) nofun (List.subset_append_left _ _), fun y =>
      Or.imp (fun h => bad_steady key u _ _ h r hr) fun h => h.spared (spares_early (x := .reply _ _ _) nofun hr _) (List.subset_append_left _ _)⟩⟩
  obtain ⟨-, a, ha, sa, da, -⟩ := id hP
  rcases hears_tied pok g₁.sane hb e ((tied.formed l.length y (by simp [e])).congr (by simp [e])) (fun hl0 => by simp [hl0] at len)
    hj' hP (by rw [echoed j (kept j hj)]; exact hI.2.2) with h' | ⟨i', hi', h'⟩
  swap
  · obtain ⟨μ', hy⟩ := mv
    exact .inr (.inr (.inl ⟨⟨i', hi', (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm⟩, nofun⟩))
  rw [doneAt j (kept j hj)] at h'
  obtain ⟨a', b, κ', I, x⟩ := (strict_reply hr).resolve_left fun n => n.2 κ h'
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans x.get)
  obtain rfl : κ = κ' := PartySteps.done.inj (Sum.inr.inj (Option.some.inj (h'.symm.trans x.hears)))
  by_cases hB : Bad g key u r.2
  · exact .inl hB
  obtain ⟨v, -, hb'⟩ := x.form
  have db : b.transcript = d := by rw [hb', heard, da, hd]; rfl
  have mem : b ∈ r.2.1.runs := by rw [x.runs]; exact List.mem_set (List.getElem?_eq_some_iff.1 ha).1 _
  refine .inr (.inr (.inr ⟨?_, nofun, ?_⟩))
  · obtain ⟨c', hc'⟩ := g₂.packed (Bool.eq_false_iff.2 fun h => hB (.inl h)) b mem (by rw [hb']; rfl) (by rw [db]; exact dk)
    rw [hκ]
    refine Call.lined_ended pok (go 3 (by omega)) ⟨c', fun j hj => ?_⟩ _ _
    have := hc' j (by rw [db, dt]; exact hj)
    rwa [db, World.pointsK, held g₂.sane (hI.2.1.trans gr) (sub j (by rw [Task.after_old]; exact hj)), dt] at this
  · subst sa
    have hk' : a.party ∈ d.task.holders \ G.corrupt := by rw [dt]; exact mem_sdiff.2 ⟨kept _ hj, (mem_sdiff.1 hj).2⟩
    rw [← dt]
    exact pass_settles_packed (dt.trans ht) (dt ▸ ok) dk g₁ g₂ x db hk' (held g₂.sane (hI.2.1.trans gr) hj')
      (fun h => hB (bad_steady key u _ _ h r hr)) fun h => by simp [h]
end MoulinHelped.Packed.Name
