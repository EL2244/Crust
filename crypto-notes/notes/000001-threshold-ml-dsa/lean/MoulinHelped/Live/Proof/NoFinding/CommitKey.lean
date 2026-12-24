import MoulinHelped.Live.Proof.NoFinding.CommitPlain
import MoulinHelped.Live.Proof.NoFinding.Opens
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {z : St (later G g)} {t : Task G} {m : CoordRuns G}

def keyPoints (t : Task G) (κ : PrepResult G) (O : Party G → PartyState G) (j : Party G) : OutputShares :=
  κ.out j (O j) + Pi.single .pad (padOver j t.parties (O j).streams .online)
def widened (K : OutputShares) (u : Vals) : OutputShares := K + Pi.single .wideMask u
theorem lined_key {P : Plan} {out : Outputs Affine} (hout : ∀ x k, Below (if · then P.kept else 0) (out.shared x k)) (r : Broadcast G)
    {o : Party G → PartyState G} (h : ∃ c, ∀ j ∈ t.parties, P.points t j (o j) true = curve t.f c (G.point j)) :
    LinedAll t (keyPoints t (P.ended t out r) o) := by
  obtain ⟨c, hc⟩ := h
  refine lined_pi fun x => ?_
  by_cases h1 : x = .pad
  · exact ⟨0, fun j _ => by simp [h1, curve]⟩
  simp only [keyPoints, Function.update_of_ne h1, Pi.add_apply, Pi.single_eq_of_ne h1, add_zero]
  refine lined_pi fun k => ?_
  have zero (j : Party G) : (0 : Fq) = ∑ m ∈ range (t.f + 1), (G.point j : Fq) ^ m * 0 := by simp
  have at' (p : Prop) [Decidable p] (n : ℕ) (j) (hj : j ∈ t.parties) : (if p then (P.points t j (o j) true n).2 else 0) =
      ∑ m ∈ range (t.f + 1), (G.point j : Fq) ^ m * if p then (c m n).2 else 0 := by
    split_ifs
    · rw [hc j hj, vals_curve_snd]
    · simp
  cases x
  case tieMask => exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) (at' (t.attempts = 0 ∧ k < 1301) k)
  case nonce τ =>
    exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) (at' ((out.revealed τ).isSome ∧ k < 2816) (2816 * candidateOf t r τ + k))
  case macKeys =>
    let n : ℕ × ℕ := if t.attempts = 0 then (1301, 1328) else (5632 * t.attempts, t.macCount.2)
    exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) (at' (k < n.2) (n.1 + k))
  case tagTest => exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) (at' (t.attempts = 0 ∧ k < 112) (2629 + k))
  all_goals exact lined_twin (fun j hj => held_on_curve (hout _ k) (hc j hj)) fun j _ => zero j

theorem pass_settles_make {ρ} {d : Transcript G} (ht : d.task = .keygen ρ) {z' : St (later G g)} (g₂ : Glob g z') {c r p a b κ I x}
    (h : Crosses z c r p a b κ I x z') (db : b.transcript = d) {O : Party G → PartyState G} (held : z'.1.holds d a.party = O a.party)
    (hm : z.2.1.runs.length < z'.2.1.runs.length → z.2.1.runs.length ∈ m.online) : let no := (z'.1.committed.map (·.1)).idxOf I
    ∃ u, Settled (fun _ => widened (keyPoints d.task κ O a.party) u) d a.party z.2.1.runs.length
      ((fun _ => none) <$> keygenFinish d.task a.party (d.reply 1).sid no (z'.1.of no)) x m z'.2.1 := by
  intro no
  have h0 : d.task.slots = 0 := by rw [ht]; rfl
  obtain ⟨v, -, hb'⟩ := h.form
  have sb : b.party = a.party := by rw [hb']; rfl
  have mem : b ∈ z'.1.runs := by rw [h.runs]; exact List.mem_set (List.getElem?_eq_some_iff.1 h.get).1 _
  have ob : z'.1.own b = O a.party := by
    rw [← held, World.holds, mate_eq g₂.sane.toTidy mem sb (by rw [h.rid]; rfl) (by rw [db])]
    rfl
  obtain ⟨u', -, er⟩ := enter_eval h.enter
  have zero : (z'.1.committed.lookup I).getD 0 = 0 := by
    rcases hl : z'.1.committed.lookup I with _ | v
    · rfl
    · obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 hl
      exact g₂.zero (I, v) (by simp [e'])
  generalize he : z'.1.entryAt I b κ = e at er
  have e1 : e.party = a.party := by rw [← he]; exact sb
  have e2 : e.transcript = d := by rw [← he]; show b.transcript.afterCommit = d; rw [db, Transcript.after_plain h0]
  have e3 : e.runNo = no ∧ e.keyNo = z'.1.of no := by rw [← he]; exact ⟨rfl, rfl⟩
  have e4 : e.out = keyPoints d.task κ O a.party := by
    rw [← he, World.entryAt]
    simp only [keyPoints, ob, zero, sb, db, Pi.zero_apply, add_zero, Task.side_plain h0 (by rw [ht]; rfl)]
  have flow : e.flow = (fun _ => none) <$> keygenFinish d.task a.party (d.reply 1).sid no (z'.1.of no) := by
    simp only [Entry.flow, e1, e2, e3.1, e3.2, ht]
  have own : (e.run z.2.1 u').own.2 = widened (keyPoints d.task κ O a.party) u' := by
    simp only [Entry.run, e1, e2, e4, widened]
    rw [show fill d.task a.party ((z.2.1.share d.task a.party).getD 0) (keyPoints d.task κ O a.party) = keyPoints d.task κ O a.party by
      generalize keyPoints d.task κ O a.party = y; generalize (z.2.1.share d.task a.party).getD 0 = y'; rw [ht]; rfl]
  have len := (settle_frame (g := g) z.2.1.runs.length e.flow (z.2.1.add (e.run z.2.1 u'))).2.1
  rw [← er] at len
  have := settle_spec (g := g) (o := fun _ => widened (keyPoints d.task κ O a.party) u') (m := m) e.flow (add_get z.2.1 _) rfl own
    (hm (by simp [len, State.add]))
  rw [← er, flow] at this
  refine ⟨u', ?_⟩
  simp only [Entry.run, e1, e2] at this
  exact this

def passedWith (l : List (SessionId G × (Party G → OutputShares))) (I : SessionId G) : List (SessionId G × (Party G → OutputShares)) :=
  if (l.lookup I).isSome then l else l ++ [(I, 0)]
theorem passedWith_some (l : List (SessionId G × (Party G → OutputShares))) (I : SessionId G) : ((passedWith l I).lookup I).isSome := by
  unfold passedWith
  split_ifs with h
  · exact h
  · simp [List.lookup_append]
theorem crosses_passed {z' : St (later G g)} {c r p a b κ I x l} (h : Crosses z c r p a b κ I x z')
    (e : z.1.committed = l ∨ z.1.committed = passedWith l I) : z'.1.committed = passedWith l I := by
  rcases h.first with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rcases e with e | e
  · rw [h2, passedWith, ← e, if_pos h1]
  · rw [h2, e]
  · rw [h2, passedWith, ← e, if_neg (by simp [h1])]
  · have := passedWith_some l I
    rw [← e, h1] at this; cases this

theorem door_key (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {ρ} (ht : t = .keygen ρ) (op : Opens t) (hz : Reached g z) {h : RoundLog G}
    {c : Party G → ℕ} (tied : Tied t h c m z.1) {i : Party G} {κ : PrepResult G} (done : (t.plan.party t i).after h.gots = .done κ)
    (O : Party G → PartyState G) (hO : ∀ j ∈ t.parties \ G.corrupt, O j = (z.1.runs[c j]?).elim ⟨0, 0, 0⟩ z.1.own) :
    ∃ no of, ∃ d : Transcript G, d.task = t ∧
      Gives (strict G g) (gather t h.last false fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) m z fun y m' z' =>
        ∃ said, Heard t false y said m' ∧ ∀ j ∈ t.parties \ G.corrupt, Blames t j (said j) ∨ ∃ u,
          Settled (fun _ => widened (keyPoints t κ O j) u) d j (y.2.2 j).2
            ((fun _ => none) <$> keygenFinish t j (h.rounds.head?.elim 0 (·.2.broadcast.sid)) no of) (said j) m' z'.2.1 := by
  have h0 : t.slots = 0 := by rw [ht]; rfl
  have sane := (glob hG hρ hz).sane
  obtain ⟨l, y, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG op.1
  obtain ⟨a₀, σ, -, -, -, -, hσ, -⟩ := (tied.runs j₀ hj₀).run h0 sane e
  have st := (member_done h0).1 done
  have two : 2 ≤ l.length := by
    by_contra hn
    obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots, e]; omega)
    cases st.symm.trans hσ
  obtain ⟨d, hd⟩ : ∃ d : Transcript G, d = ⟨t, y.2.broadcast :: (h.digest t).past⟩ := ⟨_, rfl⟩
  have dt : d.task = t := by rw [hd]
  obtain ⟨I, hI₀⟩ : ∃ I, d.sid = some I := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 (by rw [hd]; simp))
  have held : ∀ {w' : World G}, w'.Sane Task.plan → z.1.Grows w' → ∀ {j}, j ∈ t.parties \ G.corrupt → w'.holds d j = O j := by
    intro w' hw' gr j hj
    rw [hO j hj]
    obtain ⟨-, a, ha, rfl, da, -⟩ := tied.runs j hj
    have len : a.transcript.past.length = l.length := by rw [da, (digest_gots e).2.1]
    rw [holds_of_grows sane hw' gr ha (by omega) (by rw [da]; exact h0) (Glob.rid_suffix (by rw [da, hd]; rfl) (by rw [da, hd]; exact List.suffix_cons _ _)
      fun h0 => by simp [h0] at len; omega).symm]
    simp only [ha, Option.elim]
  have rid : h.rounds.head?.elim 0 (·.2.broadcast.sid) = (d.reply 1).sid := by
    have : d.past.reverse = h.rounds.map (·.2.broadcast) := by simp [hd, RoundLog.digest, e]
    rw [Transcript.reply, this, List.getD_eq_getElem?_getD, List.getElem?_map, List.head?_eq_getElem?]
    cases h.rounds[0]? <;> rfl
  obtain ⟨L, hL⟩ : ∃ L, L = passedWith z.1.committed I := ⟨_, rfl⟩
  obtain ⟨no, hno⟩ : ∃ no, no = (L.map (·.1)).idxOf I := ⟨_, rfl⟩
  obtain ⟨of, hof⟩ : ∃ of, of = ({ z.1 with committed := L } : World G).of no := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Party G → PostCommit G (Option ReadyBatch), ∀ j, (fun _ => none) <$> keygenFinish t j (d.reply 1).sid no of = q j := ⟨_, fun _ => rfl⟩
  refine ⟨no, of, d, dt, ?_⟩
  rw [(digest_gots (t := t) e).2.2.2, rid]
  simp only [hq]
  refine (Gives.gather (fun m z' => Reached g z' ∧ z.1.Grows z'.1 ∧ TagsStand t h y c (t.plan.sentAt t i (l.length + 1) σ).echo z'.1 ∧
      (2 ≤ h.rounds.length → NamedOk t h c m z'.1))
    (fun j m z' => Waits t h (c j) j m z'.1 ∧ (z'.1.committed = z.1.committed ∨ z'.1.committed = L))
    (fun j x m z => Blames t j x.1 ∨ ∃ u, Settled (fun _ => widened (keyPoints t κ O j) u) d j x.2.2 (q j) x.1 m z.2.1)
    (fun j hj m z₁ hI hP => Gives.visit_late (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI => have s₁ := (glob hG hρ hI.1).sane; ⟨⟨reached_steady.free hf hI.1, hI.2.1.trans (free_grows hG hρ hf s₁),
      hI.2.2.1.grows (free_grows hG hρ hf s₁), fun two => NamedOk.mono (hI.2.2.2 two) (fun c' hc' a ha => free_frame hG hρ hf hc' ha) le.1⟩,
      fun j _ y => Or.imp_right fun ⟨u, h⟩ => ⟨u, h.keep (spares_free hf) le.2.1 h.1⟩⟩)
    ⟨hz, .refl _, tied_ready h0 sane e tied hσ i, namedOk_of_tied tied⟩ fun j hj => ⟨tied.runs j hj, .inl rfl⟩).mono
      fun y m' z' ⟨_, _, said, hd, hp⟩ => ⟨said, hd, hp⟩
  obtain ⟨hP, hpass⟩ := hP
  have g₁ := glob hG hρ hI.1
  have z₂ := reached_steady _ _ hI.1 r hr
  have g₂ := glob hG hρ z₂
  have gr := grows_step hG hρ g₁.sane hr
  have mv := moves_of hG hρ hr
  obtain ⟨-, a, ha, sa, da, -⟩ := id hP
  have cross {a' b κ' I' x} (x' : Crosses z₁ (c j) y.2.broadcast (y.2.priv j) a' b κ' I' x r.2) : b.transcript = d ∧ I' = I := by
    obtain rfl : a = a' := Option.some.inj (ha.symm.trans x'.get)
    obtain ⟨v, -, hb'⟩ := x'.form
    have db : b.transcript = d := by rw [hb', heard, da, hd]; rfl
    exact ⟨db, Option.some.inj (x'.rid.symm.trans (db ▸ hI₀))⟩
  have pass : r.2.1.committed = z.1.committed ∨ r.2.1.committed = L := by
    rcases strict_reply hr with ⟨n, -⟩ | ⟨a', b, κ', I', x⟩
    · rw [n.passed]; exact hpass
    · obtain ⟨-, rfl⟩ := cross x
      exact .inr (hL ▸ crosses_passed x (hL ▸ hpass))
  refine ⟨le_grown .., ⟨z₂, hI.2.1.trans gr, hI.2.2.1.grows gr, fun two' => NamedOk.mono (NamedOk.reply (hI.2.2.2 two') hj (fun a' ha' => by
      cases ha.symm.trans ha'
      intro e'
      have := (digest_gots (t := t) e).2.1
      rw [← da, e'] at this
      simp at this; omega) mv) (fun _ _ _ => id) (List.subset_append_left _ _)⟩, ?_, fun j' hj' n => ⟨fun h => ⟨h.1.frame mv
    (fun r p e => n (tied_inj tied hj' hj (Move.reply.inj e).1.symm)) nofun (List.subset_append_left _ _), pass⟩, fun y =>
      Or.imp_right fun ⟨u, h⟩ => ⟨u, h.keep (spares_early (x := .reply _ _ _) nofun hr fun _ => True) (List.subset_append_left _ _) trivial⟩⟩⟩
  rcases hears_tied_o h0 g₁.sane op hI.2.2.2 e ((tied.formed l.length y (by simp [e])).congr (by simp [e]))
    (fun hl0 => by simp [hl0] at two) hj hP hσ (by rw [(sentAt_echo i _ σ).1]; exact hI.2.2.1) with h' | ⟨i, hi, h'⟩
  swap
  · obtain ⟨μ', hy⟩ := mv
    exact .inl ⟨i, hi, (congrArg Prod.fst ((answer_reply_word _ μ' _ ha h').symm.trans hy)).symm⟩
  rw [(member_done h0).2 st] at h'
  obtain ⟨a', b, κ', I', x⟩ := (strict_reply hr).resolve_left fun n => n.2 κ h'
  obtain ⟨db, rfl⟩ := cross x
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans x.get)
  obtain rfl : κ = κ' := PartySteps.done.inj (Sum.inr.inj (Option.some.inj (h'.symm.trans x.hears)))
  have eL : r.2.1.committed = L := hL ▸ crosses_passed x (hL ▸ hpass)
  refine .inr ?_
  subst sa
  have := pass_settles_make (m := { m with
      prep := m.prep ++ List.Ico z₁.1.runs.length r.2.1.runs.length
      online := m.online ++ List.Ico z₁.2.1.runs.length r.2.2.1.runs.length })
    (dt.trans ht) g₂ x db (held g₂.sane (hI.2.1.trans gr) hj) fun h => by simp [h]
  have e1 : (r.2.1.committed.map (·.1)).idxOf I' = no := by rw [hno, eL]
  have e2 : r.2.1.of no = of := by rw [hof, World.of, World.of, eL]
  dsimp only at this
  rw [e1, e2, dt, hq] at this
  exact this

variable {h : RoundLog G} {s : FaithfulState G}
theorem commit_keygen {l : List (View G)} {j : Party G} {ρ κ} (hs : s.t = .keygen ρ) (hd : s.stepsAfter l j = .done κ) :
    s.commit l j = (κ.out j (s.holds l j) + Pi.single .pad (padOver j (Task.keygen ρ : Task G).parties (s.holds l j).streams .online),
      (fun _ => none) <$> keygenFinish (.keygen ρ) j (l.head?.elim 0 (·.broadcast.sid)) 0 0) := by
  unfold FaithfulState.commit
  rw [hd]
  simp only [hs, Task.side_plain (t := .keygen ρ) rfl rfl]
theorem rid_views : (views h).head?.elim 0 (·.broadcast.sid) = h.rounds.head?.elim 0 (·.2.broadcast.sid) := by
  simp only [views, List.head?_map]; cases h.rounds.head? <;> rfl

theorem keyDoor_of (clean : CleanRule) : KeyDoor := by
  intro G g t i h c κ m z s₀ s hG hρ op _ hz hs tied done fol ρ ht rid
  have hk : t.slots = 0 := by rw [ht]; rfl
  have st := (member_done hk).1 done
  have hs' : s.t = .keygen ρ := (follows_t fol hs).trans ht
  have hd (j : Party G) : s.stepsAfter (views h) j = .done κ := by rw [next_of_follows hs fol]; exact (member_done hk).2 st
  have en (j : Party G) : s.commit (views h) j = (κ.out j (s.holds (views h) j) + Pi.single .pad (padOver j t.parties (s.holds (views h) j).streams .online),
      (fun _ => none) <$> keygenFinish t j rid 0 0) := by rw [commit_keygen hs' (hd j), rid_views, ← ht]
  refine ⟨by rw [en], ?_⟩
  obtain ⟨no, of, d, dt, door⟩ := door_key hG hρ ht op hz tied done (joint h c z.1 s) (fun j hj => if_neg (mem_sdiff.1 hj).2)
  have three : 3 ≤ h.rounds.length := by
    by_contra hn
    obtain ⟨σ, hσ⟩ := Plan.stage_short (P := t.plan) (t := t) (γ := h.gots) (by simp [RoundLog.gots]; omega)
    cases st.symm.trans hσ
  have cl := clean G t h c m z.1 s₀ s hG hρ op (glob hG hρ hz).sane hs tied fol three
  obtain ⟨cc, hcc⟩ := Find.points_curve hG op.1 op.2 (Find.clean_agree hk cl tied.formed (by omega)) true
  obtain ⟨out, r₃, hκ, hout⟩ := done_ended (hρ t op.1 hk) op.2 st
  have lin : LinedOn t (keyPoints t κ (joint h c z.1 s)) := by
    rw [hκ]
    exact (lined_key hout r₃ ⟨cc, fun j hj => by
      rw [joint_shown hk hs tied fol three hj]; exact hcc j (by simp [Task.dealtTo, op.2, hj])⟩).on
  refine ⟨no, of, d, dt, door.mono fun y m' z' ⟨said, hd', hp⟩ => .inr ?_⟩
  have pick (j : Party G) : ∃ u : Vals, (j ∈ G.corrupt → u = 0) ∧ (j ∈ t.parties \ G.corrupt → Blames t j (said j) ∨
      Settled (fun _ => widened (keyPoints t κ (joint h c z.1 s) j) u) d j (y.2.2 j).2
        ((fun _ => none) <$> keygenFinish t j rid no of) (said j) m' z'.2.1) := by
    by_cases hj : j ∈ t.parties \ G.corrupt
    · rcases hp j hj with b | ⟨u, hu⟩
      · exact ⟨0, fun _ => rfl, fun _ => .inl b⟩
      · exact ⟨u, fun hc => absurd hc (mem_sdiff.1 hj).2, fun _ => .inr hu⟩
    · exact ⟨0, fun _ => rfl, fun h => absurd h hj⟩
  choose u hu0 hu using pick
  refine ⟨fun j => widened (keyPoints t κ (joint h c z.1 s) j) (u j), said, hd', ?_, fun j hj => ?_, hu⟩
  · obtain ⟨c', hc'⟩ := lin
    exact ⟨c', fun j hj x h1 h2 => by
      rw [← hc' j hj x h1 h2]; simp only [widened, Pi.add_apply, Pi.single_eq_of_ne h2, add_zero]⟩
  · have hc := (mem_inter.1 hj).2
    rw [en]
    simp only [hu0 j hc, widened, Pi.single_zero, add_zero, keyPoints, joint, if_pos hc]
end MoulinHelped.Live
