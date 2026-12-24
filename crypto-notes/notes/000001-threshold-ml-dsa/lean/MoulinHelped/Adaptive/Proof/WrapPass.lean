import MoulinHelped.Adaptive.Proof.WrapPassForm
import MoulinHelped.Adaptive.Proof.WrapPassNear
import MoulinHelped.Adaptive.Proof.WrapPassHelp
import MoulinHelped.Adaptive.Proof.WrapPassEnter
import MoulinHelped.Adaptive.Proof.WrapExtra
/-! # Replies that pass the commit point -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {z : Stand G} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}
  {w' : World G} {slots : List ℕ} {h : Held G} {t : τ}
variable {p₀ : Private G}

theorem passing_of (K : Kit G τ) (g : Oracles) (C : Finset (Party G)) (t : τ) (fit : G.Fit) (sane : z.Sane)
    (hears : hearsAt z c r (z.names c p₀) = some (.inr (.done κ))) :
    ∃ a I, Passing z c r (z.names c p₀) a κ I ∧ (z.w.tables.lookup I).isSome := by
  let _ := Bad.of z.fallen
  obtain ⟨a, T⟩ := Fallen.takes_of_hears sane.tidy hears
  have long : 2 ≤ a.transcript.past.length := by
    by_contra hn
    obtain ⟨s, k, bd, hk, -, -, e, -⟩ := T.step
    obtain ⟨s', k', e'⟩ := Fallen.early_fly sane.tidy T.get (by omega) hk r r.list
    cases e.trans e'
  have past : a.transcript.past ≠ [] := List.length_pos_iff.1 (by omega)
  obtain ⟨I, sid⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 past)
  have table : (z.w.tables.lookup I).isSome := by
    have := ((sane.tidy.runs c a T.get).mate past).2
    simp only [World.index, sid, Option.bind_some, List.isSome_idxOf?, List.mem_map, List.mem_reverse] at this
    obtain ⟨y, hy, rfl⟩ := this
    exact List.lookup_isSome_iff.2 ⟨y, hy, by simp⟩
  refine ⟨a, I, ⟨sane, T.get, hears, long, sid, ?_⟩, table⟩
  obtain ⟨x, hx⟩ := (K.lazy g C (.move (.reply c r p₀)) (z, t)).support_nonempty
  have h := lazy_sane fit _ (z := (z, t)) sane x hx
  rw [lazy_pass rfl T.get hears long sid table] at hx
  obtain ⟨t', -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  exact ⟨⟨h.nodup, h.bears, h.tidy, h.idle⟩, h.seen⟩
theorem Passing.inside (P : Passing z c r p a κ I) : passed z.fallen a r p κ ∈ (marked z.w c (passed z.fallen a r p κ) I).runs :=
  List.mem_of_getElem? P.mem
theorem Passing.spoils (fit : G.Fit) (P : Passing z c r p a κ I) (s : State G) :
    z.Spoils { z with w := marked z.w c (passed z.fallen a r p κ) I, s := s } ↔ ¬ (z.w.committed.lookup I).isSome ∧
      ¬ soundAt z.fallen (marked z.w c (passed z.fallen a r p κ) I) (passed z.fallen a r p κ).transcript := by
  let _ := Bad.of z.fallen
  have sid := (passed_sid₂ (F := z.fallen) (r := r) (p := p) (κ := κ) P.long).trans P.sid
  by_cases old : (z.w.committed.lookup I).isSome
  · exact iff_of_false (fun e => by simpa [marked, old] using e.1) fun e => e.1 old
  have last : (marked z.w c (passed z.fallen a r p κ) I).committed = z.w.committed ++ [(I, 0)] := by rw [marked_new old]
  refine ⟨fun ⟨_, I', hI, b, hb, e, kept, bad⟩ => ⟨old, fun good => bad ?_⟩, fun e => ⟨?_, (I, 0), ?_, _, P.inside, sid, rfl, e.2⟩⟩
  · have : I' = (I, 0) := by simpa [last] using (Option.mem_def.1 hI).symm
    subst this
    exact (World.TidyF.sound_pass (P.after.ok fit) P.after.tidy P.inside hb rfl kept (e.trans sid.symm)).2 good
  · show _ < (marked ..).committed.length
    simp [last]
  · show (marked ..).committed.getLast? = _
    simp [last]

variable (K g C) in
/-- The game with falls from the entry on. -/
def tailP (z : Stand G) (c : ℕ) (a₂ : PrepRun G) (κ : PrepResult G) (I : SessionId G) (t : τ) : PMF (Response G × (Stand G × τ) × Bool) :=
  let w₃ := marked z.w c a₂ I
  ((K.live g C z.fallen).enter (@World.entryAt (Bad.of z.fallen) G w₃ I a₂ κ) (z.s, t)).map fun x =>
    (x.1, ({ z with w := w₃, s := x.2.1 }, x.2.2), false || decide (z.Spoils { z with w := w₃, s := x.2.1 }))
theorem tail_dead (fit : G.Fit) (P : Passing z c r p a κ I) (new : ¬ (z.w.committed.lookup I).isSome)
    (bad : ¬ soundAt z.fallen (marked z.w c (passed z.fallen a r p κ) I) (passed z.fallen a r p κ).transcript) :
    ∀ l ∈ (tailP K g C z c (passed z.fallen a r p κ) κ I t).support, Dead C l.2 := fun l hl => by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
  exact .inl (by simpa using (P.spoils fit _).2 ⟨new, bad⟩)
theorem tail_pair (S : Set K g C) (s : z.fallen ⊆ C) (P : Passing z c r p a κ I) (inv : K.Inv t)
    (R : Ready C z.fallen (marked z.w c (passed z.fallen a r p κ) I) w' slots h c (passed z.fallen a r p κ))
    (far : Far K C z.s z.links z.opened h) (homes : Homes (tasks z.w) z.s) (lost : h.lost = false)
    (snd : ¬ (z.w.committed.lookup I).isSome → soundAt C ((marked z.w c (passed z.fallen a r p κ) I).frozen z.fallen C) (passed z.fallen a r p κ).transcript) :
    Pair (Fits K C (x := .move (.reply c r p₀))) (tailP K g C z c (passed z.fallen a r p κ) κ I t)
      (lawWith (K.static g C) (tailB g C z c r (passed z.fallen a r p κ) κ I slots) (w', h, t)) := by
  have ex := extra_iff S.fit S.bears P.after s P.inside rfl
  unfold tailB
  dsimp only
  by_cases give : ¬ (z.w.committed.lookup I).isSome ∧
      ¬ Extra C z.fallen (veilW C (marked z.w c (passed z.fallen a r p κ) I)) (passed z.fallen a r p κ).transcript
  · rw [if_pos give]
    refine Pair.all fun l hl y hy => .inl ⟨tail_dead S.fit P give.1 (fun e => give.2 (ex.1 e).2) l hl, .inl ?_⟩
    rw [mem_lawWith_pure.1 hy]
  · rw [if_neg give, lawWith_map]
    refine (pass_enter S s P inv R far homes lost rfl).map fun l y e => .inr ⟨_, ?_, ?_, e.2⟩
    · exact congrArg (fun v => some (v, _)) e.1
    · refine (Bool.false_or _).trans (decide_eq_false fun b => ?_)
      have b := (P.spoils S.fit _).1 b
      exact b.2 (ex.2 ⟨snd b.1, not_not.1 fun n => give ⟨b.1, n⟩⟩)

/-- Run c' passes in the static game first. -/
theorem pass_first (S : Set K g C) (s : z.fallen ⊆ C) (P : Passing z c r p a κ I) (inv : K.Inv t) (N : Near C z.fallen z.w w' slots)
    (B : Buffer C z.w w' slots h) (far : Far K C z.s z.links z.opened h) (homes : Homes (tasks z.w) z.s) (lost : h.lost = false)
    {c' : ℕ} {b b' : PrepRun G} {p' : Private G} (hb : z.w.runs[c']? = some b) (hb' : w'.runs[c']? = some b') (out : b.party ∉ C)
    (free : c' ∉ slots) (same : b.transcript = a.transcript) (hc : c' = c ∨ a.party ∈ C)
    (hears : @World.hears (Bad.of C) G w' c' r p' = some (.inr (.done κ))) : let a₂ := passed z.fallen a r p κ
    Pair (Fits K C (x := .move (.reply c r p₀)))
      ((if (z.w.committed.lookup I).isSome then PMF.pure t else
        K.first (World.frozen { z.w with runs := z.w.runs.set c a₂ } z.fallen C) a₂ κ t).bind (tailP K g C z c a₂ κ I))
      (lawWith (K.static g C) ((call (Move.reply c' r p') : Calls G _) >>= fun _ => tailB g C z c r a₂ κ I (slots ++ [c'])) (w', h, t)) := by
  intro a₂
  have tr : b'.transcript = a.transcript := (N.twin hb hb' out free).transcript.trans same
  obtain ⟨T, -, T', hT', -⟩ := N.read I ⟨b, List.mem_of_getElem? hb, out, same ▸ P.sid⟩
  have R := ready_new (p' := p') S.fit s P N B hb hb' out free same hc
  have far' (e lost) : Far K C z.s z.links z.opened { h with buf := e, lost := lost } := ⟨far.runs, far.tags, far.stored, far.sessions, far.spent, far.ghosts, far.fast⟩
  have tr₂ : (passed C b' r p' κ).transcript = a₂.transcript := by
    show (⟨b'.transcript.task, r :: b'.transcript.past⟩ : Transcript G) = ⟨a.transcript.task, r :: a.transcript.past⟩
    rw [tr]
  rw [lawWith_call_seq, static_pass hb' hears (tr ▸ P.long) (tr ▸ P.sid) (by rw [Option.mem_def.1 hT']; rfl),
    show (w'.committed.lookup I).isSome = (z.w.committed.lookup I).isSome by rw [N.committed]]
  by_cases old : (z.w.committed.lookup I).isSome
  · rw [if_pos old, if_pos old, PMF.pure_bind, PMF.pure_bind]
    exact tail_pair S s P inv (R _) (far' _ _) homes lost fun e => absurd old e
  rw [if_neg old, if_neg old]
  have mates := mates_new (p' := p') S.fit s P N B hb hb' out free same hc (Option.not_isSome_iff_eq_none.1 old)
  have snd : soundAt C { w' with runs := w'.runs.set c' (passed C b' r p' κ) } (passed C b' r p' κ).transcript ↔
      soundAt C ((marked z.w c a₂ I).frozen z.fallen C) a₂.transcript := by
    rw [tr₂, marked_new old]
    refine @World.sound_congr G Task.plan _ _ (Bad.of C) _ fun j hj => ?_
    have e := mates j (by simpa using (mem_sdiff.1 hj).2)
    have k (w : World G) : @World.holds (Bad.of C) G w a₂.transcript j = ((w.peerRun a₂.transcript j).map (ownAt C w)).getD ⟨0, 0, 0⟩ := by
      unfold World.holds; rcases w.peerRun a₂.transcript j with _ | x <;> rfl
    exact (k _).trans ((congrArg (Option.getD · _) e).trans (k _).symm)
  split_ifs with good
  · rw [S.fine.first_congr (World.frozen { z.w with runs := z.w.runs.set c a₂ } z.fallen C)
      { w' with runs := w'.runs.set c' (passed C b' r p' κ) } a₂ _ κ (congrArg List.length N.committed) tr₂ mates,
      PMF.bind_map]
    exact Pair.draw _ fun t' ht' => tail_pair S s P (S.fine.first_inv _ _ _ _ inv t' ht') (R _) (far' _ _) homes lost fun _ => snd.1 good
  · rw [PMF.pure_bind]
    refine Pair.all fun l hl y hy => .inl ⟨?_, .inr (lawWith_inv (Inv := fun y => y.2.1.lost = true) (fun x s => lost_stays x) _ rfl y hy)⟩
    obtain ⟨t', -, hl⟩ := (PMF.mem_support_bind_iff ..).1 hl
    exact tail_dead S.fit P old (fun e => good (snd.2 ((extra_iff S.fit S.bears P.after s P.inside rfl).1 e).1)) l hl

theorem reply_pass {z : Stand G × τ} {b : Mind G} {y : World G × Held G × τ} (S : Set K g C) (good : Good K C z b y) {κ}
    (h : hearsAt z.1 c r (z.1.names c p) = some (.inr (.done κ))) :
    Pair (Fits K C) (flagged (K.lazy g C) (.move (.reply c r p)) (z, false)) (lawWith (K.static g C) (play g C (.move (.reply c r p)) b) y) := by
  obtain ⟨z, t⟩ := z
  obtain ⟨z', slots⟩ := b
  obtain ⟨w', h', t'⟩ := y
  obtain ⟨rfl, ⟨rfl, inv⟩, ⟨sane, s⟩, N, B, far, homes, lost⟩ : z' = veil C z ∧ (t' = t ∧ K.Inv t) ∧ (z.Sane ∧ z.fallen ⊆ C) ∧
      Near C z.fallen z.w w' slots ∧ Buffer C z.w w' slots h' ∧ Far K C z.s z.links z.opened h' ∧ Homes (tasks z.w) z.s ∧ h'.lost = false :=
    ⟨good.mind, good.same, good.sane, good.near, good.buffer, good.far, good.homes, good.lost⟩
  obtain ⟨a, I, P, table⟩ := passing_of K g C t' S.fit sane h
  obtain ⟨o, e⟩ := play_pass (g := g) (C := C) (slots := slots) rfl P.run P.hears P.long P.sid table
  have l : flagged (K.lazy g C) (.move (.reply c r p)) ((z, t'), false) = (if (z.w.committed.lookup I).isSome then PMF.pure t' else
      K.first (World.frozen { z.w with runs := z.w.runs.set c (passed z.fallen a r (z.names c p) κ) } z.fallen C)
        (passed z.fallen a r (z.names c p) κ) κ t').bind (tailP K g C z c (passed z.fallen a r (z.names c p) κ) κ I) :=
    (congrArg (PMF.map _) (lazy_pass rfl P.run P.hears P.long P.sid table)).trans
      ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.map_comp ..)))
  rw [l, e]
  have rest (old : (z.w.committed.lookup I).isSome) (hc : a.party ∈ C ∨ c ∈ slots) :=
    tail_pair (p₀ := p) S s P inv (ready_old S.fit s P N B old hc) far homes lost fun e => absurd old e
  by_cases ha : a.party ∈ C
  · rw [if_pos ha]
    by_cases old : (z.w.committed.lookup I).isSome
    · rw [if_pos old, if_pos old, PMF.pure_bind]; exact rest old (.inl ha)
    · obtain ⟨b, b', hb, hb', out, free, same, hears⟩ := helper_passes S.fit S.bears s P N B (Option.not_isSome_iff_eq_none.1 old) ha
      rw [if_neg old (e := _ >>= _), helper_veil]
      exact pass_first S s P inv N B far homes lost hb hb' out free same (.inr ha) hears
  · rw [if_neg ha]
    by_cases hc : c ∈ slots
    · have old := slot_old P N B P.run P.sid hc
      rw [if_pos hc, if_pos old, PMF.pure_bind]; exact rest old (.inr hc)
    · obtain ⟨a', ha'⟩ := N.get P.run
      rw [if_neg hc]
      exact pass_first S s P inv N B far homes lost P.run ha' ha hc rfl (.inl rfl) (N.hears s P.run ha hc P.hears rfl rfl)
end MoulinHelped.Adaptive.Wrap
