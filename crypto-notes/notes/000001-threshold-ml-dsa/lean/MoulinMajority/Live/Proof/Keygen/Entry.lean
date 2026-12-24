import MoulinMajority.Live.Proof.Keygen.Values
import MoulinMajority.Live.Proof.NoFinding.CommitKey
open Common.Hop
noncomputable section
namespace MoulinMajority.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {g : Oracles} {z : St (later G g)} {t : Task G} {m : CoordRuns G}

def stamp (a : OnlineRun G) : Party G × (ℕ × OutputShares) × Task G := (a.party, a.own, a.transcript.task)
def Stamps (s s' : State G) : Prop := ∀ (n : ℕ) a, s.runs[n]? = some a → ∃ b, s'.runs[n]? = some b ∧ stamp b = stamp a
theorem Stamps.refl (s : State G) : Stamps s s := fun _ a h => ⟨a, h, rfl⟩
theorem Stamps.trans {s s' s'' : State G} (h : Stamps s s') (h' : Stamps s' s'') : Stamps s s'' := fun n a ha =>
  let ⟨b, hb, e⟩ := h n a ha; let ⟨c, hc, e'⟩ := h' n b hb; ⟨c, hc, e'.trans e⟩
theorem stamps_set {s s' : State G} {c a b} {l} (h : s.runs[c]? = some a) (e : stamp b = stamp a) (e' : s'.runs = s.runs.set c b ++ l) :
    Stamps s s' := fun n x hx => by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  rw [e', List.getElem?_append_left (by simpa using lt)]
  by_cases hn : c = n
  · subst hn; cases h.symm.trans hx; exact ⟨b, List.getElem?_set_self lt, e⟩
  · exact ⟨x, (List.getElem?_set_ne hn).trans hx, rfl⟩
theorem stamps_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : Stamps s (eval g (State.settle realHooks c p s)).2 := by
  induction p generalizing s with
  | done b =>
    intro n a ha
    change ∃ b, (s.runs.modify c _)[n]? = _ ∧ _
    rw [List.getElem?_modify, ha]
    split_ifs <;> exact ⟨_, rfl, rfl⟩
  | fail => exact .refl _
  | send f k =>
    rw [State.settle]
    rcases h : s.runs[c]? with _ | a
    · exact .refl _
    · simp only [Option.elim, realHooks, pure_bind, eval_pure, h, Option.getD_some]
      exact stamps_set (l := []) h (b := (a.send f (f.body a.own.2) k s.tags).1) rfl (List.append_nil _).symm
  | ask x k ih =>
    rcases h : s.runs[c]? with _ | a
    · rw [State.settle, h]; exact .refl _
    · rw [settle_ask h]
      exact Stamps.trans (fun n y hy => ⟨y, by rw [(served_spec a x _).1]; exact hy, rfl⟩) (ih _ _)
theorem stamps_add (s : State G) (a) : Stamps s (s.add a) := fun n x hx =>
  ⟨x, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1).trans hx, rfl⟩
theorem stamps_step {x : Move G} {r} (h : r ∈ (step Task.plan (strict G g) x z).support) : Stamps z.2.1 r.2.2.1 := by
  rcases strict_step h with h | ⟨-, -, x', v, h⟩ | ⟨c, r', p, a, b, κ, I, x', h⟩
  · rw [h.above]; exact .refl _
  · rw [fixed_eval g (noDraw_answer ..), PMF.mem_support_pure_iff] at h
    rw [show r.2.2.1 = _ from congrArg Prod.snd h]
    cases x' with
    | ora z => exact .refl _
    | look => exact .refl _
    | next c r p =>
      rw [answer_next]
      split
      · exact .refl _
      · rename_i a ha
        have put := stamps_set (l := []) (s' := z.2.1.put c (a.took r)) ha (b := a.took r) rfl (List.append_nil _).symm
        split
        exacts [.refl _, put, put.trans (stamps_settle _ _ _)]
    | sign c ts msg =>
      rw [answer_wave]
      split
      · exact .refl _
      · rename_i a ha
        split
        · split_ifs
          exacts [(stamps_set (s' := State.waved ..) ha (b := a.left _ ts) rfl rfl).trans (stamps_settle _ _ _), .refl _]
        · exact .refl _
  · obtain ⟨u, -, e⟩ := enter_eval h.enter
    rw [show r.2.2.1 = _ from congrArg Prod.snd e]
    exact (stamps_add _ _).trans (stamps_settle _ _ _)
def Hold (ρ no : ℕ) (o : Party G → OutputShares) (s : State G) : Prop :=
  ∀ j ∈ G.members ρ \ G.corrupt, ∃ a ∈ s.runs, a.party = j ∧ a.own = (no, o j) ∧ a.transcript.task = .keygen ρ
theorem hold_steady (ρ no o) : Steady (strict G g) fun z => Hold ρ no o z.2.1 := fun _ _ hz _ hr j hj => by
  obtain ⟨a, ha, h⟩ := hz j hj
  obtain ⟨n, hn⟩ := List.getElem?_of_mem ha
  obtain ⟨b, hb, e⟩ := stamps_step hr n a hn
  simp only [stamp, Prod.mk.injEq] at e
  exact ⟨b, List.mem_of_getElem? hb, e.1.trans h.1, e.2.1.trans h.2.1, e.2.2.trans h.2.2⟩
theorem pass_no {z' : St (later G g)} {c r p a b κ I x} (h : Crosses z c r p a b κ I x z') :
    ∃ a', z'.2.1.runs[z.2.1.runs.length]? = some a' ∧ a'.own.1 = (z'.1.committed.map (·.1)).idxOf I := by
  obtain ⟨u, -, e⟩ := enter_eval h.enter
  obtain ⟨a', h1, h2⟩ := stamps_settle (g := g) z.2.1.runs.length (z'.1.entryAt I b κ).flow _ _ _ (add_get z.2.1 ((z'.1.entryAt I b κ).run z.2.1 u))
  rw [← e] at h1
  exact ⟨a', h1, congrArg (·.2.1.1) h2⟩

theorem door_new (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {ρ} (ht : t = .keygen ρ) (op : Opens t) (hz : MoulinMajority.Reached g z) {h : RoundLog G}
    {c : Party G → ℕ} (tied : Tied t h c m z.1) {i : Party G} {κ : PrepResult G} (done : (t.plan.party t i).after h.gots = .done κ)
    (O : Party G → PartyState G) (hO : ∀ j ∈ t.parties \ G.corrupt, O j = (z.1.runs[c j]?).elim ⟨0, 0, 0⟩ z.1.own) :
    ∃ no of, ∃ d : Transcript G, d.task = t ∧ z.1.committed.length ≤ no ∧
      Gives (strict G g) (gather t h.last false fun j => move (.reply (c j) h.last.broadcast (h.last.priv j))) m z fun y m' z' =>
        ∃ said, Heard t false y said m' ∧ ∀ j ∈ t.parties \ G.corrupt, Blames t j (said j) ∨ ∃ u,
          Settled (fun _ => widened (keyPoints t κ O j) u) d j (y.2.2 j).2
            ((fun _ => none) <$> keygenFinish t j (h.rounds.head?.elim 0 (·.2.broadcast.sid)) no of) (said j) m' z'.2.1 ∧
          no < z'.1.committed.length ∧ ∃ a, z'.2.1.runs[(y.2.2 j).2]? = some a ∧ a.own.1 = no := by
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
  have fresh : z.1.committed.lookup I = none := by
    by_contra n
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 n
    obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 hv
    obtain ⟨a, ha, hr, hk⟩ := (sane.passed.2 I).1 (by simp [e'])
    obtain ⟨n, hn⟩ := List.getElem?_of_mem ha
    have F := sane.runs n a hn
    have ta : a.transcript.task = t := by rw [← dt, ← rid_fst hr, rid_fst hI₀]
    have hj : a.party ∈ t.parties \ G.corrupt := by have := F.task.2; rwa [ta, op.2, union_empty] at this
    obtain ⟨b, σ', k, hb, sb, db, -, -, fl, -⟩ := (tied.runs _ hj).run h0 sane e
    have len : b.transcript.past.length = l.length := by rw [db, (digest_gots e).2.1]
    have rb : b.transcript.sid = some I := by
      rw [← hI₀]
      exact (Glob.rid_suffix (by rw [db, hd]; rfl) (by rw [db, hd]; exact List.suffix_cons _ _) fun h0 => by simp [h0] at len; omega).symm
    have same : a = b := Option.some.inj ((mate_eq sane.toTidy ha rfl (by rw [hr]; rfl) (d := d) (hr.trans hI₀.symm)).symm.trans
      (mate_eq sane.toTidy (List.mem_of_getElem? hb) sb (by rw [rb]; rfl) (rb.trans hI₀.symm)))
    obtain ⟨κ', hκ'⟩ := Option.isSome_iff_exists.1 hk
    have := (F.kept κ').1 hκ'
    rw [steps, ta, same, db, (digest_gots e).1, sb, fl] at this
    cases this
  have eL' : L = z.1.committed ++ [(I, 0)] := by rw [hL, passedWith, if_neg (by simp [fresh])]
  have nI : I ∉ z.1.committed.map (·.1) := fun hI => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hI
    simpa using List.lookup_eq_none_iff.1 fresh x hx
  have eno : no = z.1.committed.length := by rw [hno, eL', List.map_append, List.idxOf_append_of_notMem nI]; simp
  refine ⟨no, of, d, dt, eno.ge, ?_⟩
  rw [(digest_gots (t := t) e).2.2.2, rid]
  simp only [hq]
  refine (Gives.gather (fun m z' => MoulinMajority.Reached g z' ∧ z.1.Grows z'.1 ∧ TagsStand t h y c (t.plan.sentAt t i (l.length + 1) σ).echo z'.1 ∧
      (2 ≤ h.rounds.length → NamedOk t h c m z'.1))
    (fun j m z' => Waits t h (c j) j m z'.1 ∧ (z'.1.committed = z.1.committed ∨ z'.1.committed = L))
    (fun j x m z => Blames t j x.1 ∨ ∃ u, Settled (fun _ => widened (keyPoints t κ O j) u) d j x.2.2 (q j) x.1 m z.2.1 ∧
      no < z.1.committed.length ∧ ∃ a, z.2.1.runs[x.2.2]? = some a ∧ a.own.1 = no)
    (fun j hj m z₁ hI hP => Gives.visit_late (Gives.move fun r hr => ?_))
    (fun m m' z₁ z' hf le hI => have s₁ := (glob hG hρ hI.1).sane; ⟨⟨reached_steady.free hf hI.1, hI.2.1.trans (free_grows hG hρ hf s₁),
      hI.2.2.1.grows (free_grows hG hρ hf s₁), fun two => NamedOk.mono (hI.2.2.2 two) (fun c' hc' a ha => free_frame hG hρ hf hc' ha) le.1⟩,
      fun j _ y => Or.imp_right fun ⟨u, h, lt, a, ha, ea⟩ => ⟨u, h.keep (spares_free hf) le.2.1 h.1,
        lt.trans_le (free_grows hG hρ hf s₁).passed.length_le, a, ((spares_free hf).2 _ (List.getElem?_eq_some_iff.1 ha).1 h.1).trans ha, ea⟩⟩)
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
      Or.imp_right fun ⟨u, h, lt, a, ha, ea⟩ => ⟨u, h.keep (spares_early (x := .reply _ _ _) nofun hr fun _ => True) (List.subset_append_left _ _) trivial,
        lt.trans_le gr.passed.length_le, a, ((spares_early (x := .reply _ _ _) nofun hr fun _ => True).2 _
          (List.getElem?_eq_some_iff.1 ha).1 trivial).trans ha, ea⟩⟩⟩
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
  obtain ⟨u, hu⟩ := this
  exact ⟨u, hu, by rw [eL, eL', eno]; simp, e1 ▸ pass_no x⟩

variable {h : RoundLog G} {c : Party G → ℕ} {w : World G} {s₀ s : FaithfulState G}
theorem joint_keys (hs : s₀.t = t) (tied : Tied t h c m w) (fol : Follows t s₀ h s) (two : 2 ≤ h.rounds.length) :
    ∀ i ∈ t.parties, ∀ j ∈ t.parties, i ≠ j → (joint h c w s i).streams j = ((joint h c w s j).streams i).swap := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, h.rounds[0]? = some y₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have T (i) (hi : i ∈ t.parties \ G.corrupt) : ∃ U : Table G, ∀ j, (joint h c w s i).streams j = (if j ∈ G.corrupt then (s.T i j, s.T j i) else (U i j, U j i)) ∧
      U = ((h.digest t).sid.bind (w.tables.lookup ·)).getD 0 := by
    obtain ⟨-, b, hb, sb, db, -, -, nm, -⟩ := tied.runs i hi
    obtain ⟨-, b', hb', -, -, no⟩ := namedOk_of_tied tied two i hi
    cases hb.symm.trans hb'
    refine ⟨_, fun j => ⟨?_, rfl⟩⟩
    simp only [joint, if_neg (mem_sdiff.1 hi).2, hb, Option.elim, World.own, db, sb]
    split_ifs with hj
    · rw [nm y₀ hy₀ two, fol.named y₀ hy₀ i j hj]; rfl
    · rw [no j hj]; rfl
  intro i hi j hj _
  by_cases ci : i ∈ G.corrupt <;> by_cases cj : j ∈ G.corrupt
  · simp [joint, ci, cj, FaithfulState.holds]
  · obtain ⟨U, e⟩ := T j (mem_sdiff.2 ⟨hj, cj⟩); rw [(e i).1]; simp [joint, ci, FaithfulState.holds]
  · obtain ⟨U, e⟩ := T i (mem_sdiff.2 ⟨hi, ci⟩); rw [(e j).1]; simp [joint, cj, FaithfulState.holds]
  · obtain ⟨U, e⟩ := T i (mem_sdiff.2 ⟨hi, ci⟩); obtain ⟨U', e'⟩ := T j (mem_sdiff.2 ⟨hj, cj⟩)
    rw [(e j).1, (e' i).1, (e j).2, (e' i).2]; simp [ci, cj]
theorem first_sum (hG : G.Ok) (op : Opens t) {o : Party G → OutputShares} (ho : LinedOn t o) (pad : ∑ j ∈ t.parties, o j .pad = 0)
    (wide : ∀ j ∈ t.parties ∩ G.corrupt, o j .wideMask = 0) :
    ∑ j ∈ t.parties, cut (1301, 1301) (((1, -1) : Twin) • (weightIn t.dealers.toFinset j • movedValues (o j) - o j .wideMask) + o j .pad) =
      cut (1301, 1301) (((1, -1) : Twin) • (movedValues (secretOf t.parties t.f o) - ∑ j ∈ t.parties \ G.corrupt, o j .wideMask)) := by
  have movedB : Blind movedValues := fun o => by
    have e1 := blind_name .key nofun nofun o
    have e2 := blind_name .tieMask nofun nofun o
    dsimp only at e1 e2
    unfold movedValues; rw [e1, e2]
  obtain ⟨A, hA, e⟩ := ho.through hG op.1 lin_moved movedB
  have sub : t.dealers.toFinset ⊆ t.parties := dealers_subset t
  have card := dealers_card hG op.1
  rw [if_pos op.2] at card
  have e1 : ∑ j ∈ t.parties, weightIn t.dealers.toFinset j • movedValues (o j) = movedValues (secretOf t.parties t.f o) := by
    rw [← e, ← sum_subset sub fun j _ hj => by simp [weightIn, hj], ← show curve t.f A 0 = A 0 by simp [curve, sum_range_succ'],
      ← through_curve ((point_injOn hG _).mono (coe_subset.2 (sub.trans op.1.1))) (fun a _ => (point_le hG a).2) (by omega)]
    exact sum_congr rfl fun j hj => by rw [weightIn, if_pos hj, hA j (sub hj)]
  have e2 : ∑ j ∈ t.parties, o j .wideMask = ∑ j ∈ t.parties \ G.corrupt, o j .wideMask :=
    (sum_subset sdiff_subset fun j hj hn => wide j (mem_inter.2 ⟨hj, by simpa [hj] using hn⟩)).symm
  change ∑ j ∈ t.parties, cutL _ _ = cutL _ _
  rw [← map_sum, sum_add_distrib, pad, add_zero, ← smul_sum, sum_sub_distrib, e1, e2]
end MoulinMajority.Live
