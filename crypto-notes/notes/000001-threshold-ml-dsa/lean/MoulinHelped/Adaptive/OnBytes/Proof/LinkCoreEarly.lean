-- Counterpart under static corruption: `MoulinHelped.Proof.LinkCoreEarly`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCoreLate
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep.Core
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking.Core
open Moulin.Proof.Box (Ora X)
variable {G : Setup}
attribute [local instance] noBad

theorem follows_live {O Q β : Type} {R : Q → Type} {ok : List (Broadcast G) → Outgoing G O → Prop} {call : Q → Prop} {ans : (x : Q) → R x → Prop}
    {fin : List (Broadcast G) → β → Prop} {p : PartySteps G O Q R β} : ∀ past live live',
    Follows (fun now _ m => ok now m) call ans fin p past live → Follows (fun now _ m => ok now m) call ans fin p past live' := by
  induction p with
  | done b => exact fun _ _ _ h => h
  | fail => exact fun _ _ _ _ => trivial
  | send m k ih => exact fun past _ _ h => ⟨h.1, fun r x => ih r x _ _ _ (h.2 r x)⟩
  | ask x k ih => exact fun past _ _ h => ⟨h.1, fun y a => ih y _ _ _ (h.2 y a)⟩
theorem cut_zero (n : ℕ × ℕ) : cut n 0 = 0 := by funext i; simp [cut]
theorem mem_echoOf {t : Task G} {i : Party G} {f : Field G} (h : i ∈ f.senders t) : i ∈ echoOf t i f := by
  unfold echoOf; split_ifs <;> simp [h]
theorem passAt_after {t : Task G} (h : t.slots ≠ 0) : passAt t.afterCommit = 17 := by obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed h; rfl
theorem passAt_ne (t : Task G) : (if t.slots = 0 then passAt t else 17) ≠ 19 := by
  split_ifs
  · cases t <;> simp only [passAt] <;> first | omega | (split_ifs <;> omega)
  · omega
theorem moved_grown {l : Link G} {z z' : Stand G} (h : z.s.runs.length < z'.s.runs.length) :
    (moved l z z').task = l.task.afterCommit ∧ (moved l z z').n = if l.task.slots = 0 then l.n else 17 := by
  split_ifs with c
  exacts [by rw [Task.after_plain c]; exact moved_plain c, moved_turn h c]
theorem enter_spec (shapes : Shapes) (okG : G.Fit) {l : Link G} (k0 : l.task.slots = 0) (ok : l.task.Ok) (hi : l.party ∈ l.task.parties ∪ l.task.receivers) (h0 : l.attempts = 0)
    (v : Vals) (w : World G) (x : Entry G) (s : State G) (hs : x.party = l.party) (ht : x.transcript.task = l.task) (hn : x.transcript.past.length = passAt l.task)
    (tidy : Tidy x.out) {I : SessionId G} (hI : ¬ (x.transcript.task matches .batch ..) → x.transcript.sid = some I) (mI : I ∈ w.committed.map (·.1)) (no : x.runNo = (w.committed.map (·.1)).idxOf I)
    (of : x.keyNo = (w.committed.take x.runNo).countP (·.1.1 matches .keygen _)) :
    Leaves (fun r => ∃ o, Tidy o ∧ let a : OnlineRun G := ⟨x.party, x.transcript, (x.runNo, o), [], none, none⟩
      Settled (okLate l) (Numbers w x.transcript) (fun now b => b.isSome → l.attempts = 0 ∧ l.task.receivers = ∅ ∧ now.length = 19 ∧ l.task.attempts ≠ 0) s.runs.length a x.transcript.past 0
        { s with runs := s.runs ++ [a] } r.1 r.2) (State.enter (hooks fun _ => pure v) x s) := by
  have F := ((shapes G l.task l.party okG ok hi).2 x.transcript.past k0).1 hn
  have fits (now lv) (m : Outgoing G OutputShares) (o : Fields l.task l.party now lv m) : okLate l now lv m := fun taken => by
    simp only [fieldsAt, h0, if_pos]; exact o
  obtain ⟨j, ⟨t, past⟩, n, f, told, out⟩ := x
  dsimp only at hs ht hn tidy no of F hI ⊢
  subst hs; rw [← ht] at F
  have at' (a : OnlineRun G) : ({ s with runs := s.runs ++ [a] } : State G).runs[s.runs.length]? = some a := by simp
  cases t with
  | keygen ρ =>
    refine leaves_mono (settle_spec _ _ _ (at' _) (follows_map (fin := fun _ _ => True) _ (fun _ _ _ u => by simp at u) _ _
      (follows_mono (base := []) (fun now lv m _ o => fits now lv m (ht ▸ o)) (fun y o => ?_) (fun _ _ o => o) _ _ (Nat.zero_le _) (F _ n f))))
      fun _ u => ⟨_, tidy_congr tidy (by simp), u⟩
    cases y <;> first | trivial | exact ⟨I, hI (by simp), mI, o.1.trans no, by rw [o.2.1, o.1]; exact ⟨of, o.2.2⟩⟩
  | batch S key K =>
    have tr : l.task.attempts ≠ 0 := by rw [← ht] at ok ⊢; have := ok.2.2.2.1; show K.attempts ≠ 0; omega
    refine leaves_mono (settle_spec _ _ _ (at' _) (follows_map (fin := fun now _ => now.length = 19) _ (fun _ _ u _ => ⟨h0, ht ▸ rfl, u, tr⟩) _ _
      (follows_mono (base := []) (fun now lv m _ o => fits now lv m (ht ▸ o)) (fun y o => ?_) (fun _ _ o => o) _ _ (Nat.zero_le _) (F _ told))))
      fun _ u => ⟨_, tidy_congr tidy (by simp), u⟩
    cases y <;> trivial
  | reshare S key ρ =>
    refine leaves_mono (settle_spec _ _ _ (at' _) (follows_map (fin := fun _ _ => True) _ (fun _ _ _ u => by simp at u) _ _
      (follows_mono (base := []) (fun now lv m _ o => fits now lv m (ht ▸ o)) (fun y o => ?_) (fun _ _ o => o) _ _ (Nat.zero_le _) (F n))))
      fun _ u => ⟨_, ?_, u⟩
    · cases y <;> first | trivial | exact ⟨I, hI (by simp), mI, by rw [o]; exact no, by rw [o]⟩
    · by_cases c : l.party ∈ S <;> simp [Tidy, c, cut_zero]
theorem numbers_after {w : World G} {d : Transcript G} {key : KeyInfo} (h : Numbers w d.afterCommit key) : Numbers w d key := by
  by_cases c : d.task.slots = 0
  · rwa [Transcript.after_plain c] at h
  · obtain ⟨S, key', K, k, w, T, e⟩ := Task.packed c
    obtain ⟨I, -, -, -, u⟩ := h
    rw [Transcript.after_t, e] at u; exact u.elim
def passedAt (w : World G) (I : SessionId G) : World G := if (w.committed.lookup I).isSome then w else { w with committed := w.committed ++ [(I, 0)] }
theorem passedAt_spec (w : World G) (I : SessionId G) : (passedAt w I).runs = w.runs ∧ (passedAt w I).tags = w.tags ∧
    w.committed <+: (passedAt w I).committed ∧ I ∈ (passedAt w I).committed.map (·.1) ∧
    ((∀ y ∈ w.committed, y.2 = 0) → ∀ y ∈ (passedAt w I).committed, y.2 = 0) := by
  unfold passedAt; split_ifs with c
  · refine ⟨rfl, rfl, List.prefix_rfl, ?_, id⟩
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 c
    obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
    rw [e]; simp
  · exact ⟨rfl, rfl, List.prefix_append .., by simp, fun h y m => (List.mem_append.1 m).elim (h y) fun m => by simp_all⟩
def entryOf [Bad] (w : World G) (I : SessionId G) (b : PrepRun G) (κ : PrepResult G) : Entry G := let no := (w.committed.map (·.1)).idxOf I; let o := w.own b
  ⟨b.party, b.transcript.afterCommit, no, (w.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
    κ.out b.party o + Pi.single .pad (padOver b.party (b.transcript.task.padSet b.party) o.streams .online) + (w.committed.lookup I).getD 0 b.party⟩
theorem pass_run [Bad] (η : Hooks G X) (w : World G) (b : PrepRun G) (κ : PrepResult G) {I : SessionId G} (h : b.transcript.sid = some I) (s : State G) :
    (w.commit (mode η fun _ _ _ => pure 0) b κ).run s =
      State.enter η (entryOf (passedAt w I) I b κ) s >>= fun x => pure ((x.1, passedAt w I), x.2) := by
  rw [World.commit, h]; unfold passedAt
  by_cases c : (w.committed.lookup I).isSome = true
  · simp only [Option.elim, if_pos c]; rfl
  · simp only [Option.elim, if_neg c]; rfl
theorem lookup_zero {l : List (SessionId G × (Party G → OutputShares))} (h : ∀ y ∈ l, y.2 = 0) (I : SessionId G) : (l.lookup I).getD 0 = 0 := by
  rcases e : l.lookup I with _ | v
  · rfl
  · obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
    exact h (I, v) (by rw [e]; simp)
end MoulinHelped.Adaptive.OnBytes.Linking.Keep.Core
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking.Core MoulinHelped.Adaptive.OnBytes.Linking.Keep.Core
theorem stepsEarly (shapes : Shapes) : StepsEarly := by
  intro G g l l' e a r p dd v z y z' okG ok hi ha ⟨ht, hs, hn, _, _, m, f, hw, hl, _, F⟩ e1 e2 e3 e4 e5 e6 ⟨e7, e8⟩ zero mv
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨fs, w, s, op, lk⟩ := z
  letI : Bad := Bad.of (Stand.fallen ⟨fs, w, s, op, lk⟩)
  let mk (w : World G) (s : State G) : Stand G := ⟨fs, w, s, op, lk⟩
  let d : Transcript G := ⟨l.task, r :: a.transcript.past⟩
  have off (e' : ℕ) (n : l'.runBelow ≠ .inl e') : e ≠ e' := fun c => n (c ▸ e6)
  have stay {z' : Stand G} (h : z'.s = s) : (moved l' (mk w s) z').runBelow = .inl e := by unfold moved; simp [h, e6, mk]
  have calm (b : PrepRun G) (tags : List (Tag G)) (y : Response G) (went : Prop) (sub : w.tags ⊆ tags) (sb : b.party = a.party)
      (db : b.transcript = if went then d else a.transcript) (still : ∀ c, y = .sent c → went ∧ l'.n < passAt l'.task ∧ WaitsEarly { l' with last := c } b ∧
        ∀ q ∈ (l.task.rounds.getD l'.n []).find? Field.Tags, l'.party ∈ q.senders l'.task → (l'.party, d, c.entry) ∈ tags) :
      Stepped' l' d went (mk w s) (mk { w with runs := w.runs.set e b, tags := tags } s) y := by
    have at' := stay (z' := (mk { w with runs := w.runs.set e b, tags := tags } s)) rfl
    obtain ⟨mt, mn⟩ := moved_stay (l := l') (z := mk w s) (z' := (mk { w with runs := w.runs.set e b, tags := tags } s)) (by simp [mk])
    refine ⟨rfl, ⟨sub, List.prefix_rfl, List.length_set .., fun e' n => List.getElem?_set_ne (off e' n)⟩, ⟨fun _ u => u, le_rfl, fun _ _ _ => rfl⟩,
      fun _ _ => rfl, fun e' c a' u => ?_, id, fun c => (c (at'.trans e6.symm)).elim, .inl rfl, fun c e' u u' => ?_, fun e' c => by simp [at'] at c,
      fun c u taken q hq sq => ?_⟩
    · cases e6.symm.trans c; cases ha.symm.trans u; exact ⟨b, List.getElem?_set_self lt, sb, db⟩
    · cases at'.symm.trans u'; exact ⟨(still c u).1, (still c u).2.1, b, List.getElem?_set_self lt, (still c u).2.2.1⟩
    · have lt' : d.past.length < passAt d.task := by
        have := (still c u).2.1; rw [e1, e3, ← hn] at this; exact this
      rw [if_pos lt']
      refine (still c u).2.2.2 q ?_ (mt ▸ sq)
      have : (moved l' (mk w s) (mk { w with runs := w.runs.set e b, tags := tags } s)).attempts = 0 := e4
      simpa only [Link.fields, this, if_pos, mt, mn, e1] using hq
  refine of_leaves _ (P := fun x : Response G × Stand G => Stepped' l' d (∃ q, a.heard r p = some (.inr q)) (mk w s) x.2 x.1) ?_ _ mv
  refine leaves_map' (p := replyEarly e r p dd v w s) (P := fun x : Response G × GameState G =>
    Stepped' l' d (∃ q, a.heard r p = some (.inr q)) (mk w s) (mk x.2.1 x.2.2) x.1) ?_ fun _ u => u
  rcases heard_cases r p hw hl with ⟨x, hu, n⟩ | ⟨u, hu⟩
  · simp only [replyEarly, show w.runs[e]? = some a from ha, hu]
    exact calm _ _ _ _ (fun _ u => u) rfl (by simp) fun c u => (n c u).elim
  simp only [replyEarly, show w.runs[e]? = some a from ha, hu]
  have F' := follows_live _ _ 0 (F.2 r u)
  have db : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) = d := by rw [ht]
  generalize f r u = q at F'
  generalize ((⟨if a.transcript.past.length = 0 then p.named else a.own.1.named, a.transcript.task.receives a.transcript.past.length a.own.1.received p.received, ∅⟩ :
    Private G), if a.transcript.past.length = 1 then dd else a.own.2) = own
  cases q with
  | ask x _ => exact x.elim
  | fail => exact calm _ _ _ _ (fun _ u => u) rfl (by simpa using db) fun c u => nomatch u
  | send m' f' =>
    refine calm _ _ _ _ (fun x u => ?_) rfl (db.trans (if_pos ⟨_, rfl⟩).symm) fun c u => ?_
    · show x ∈ (if _ then _ else _); split_ifs
      exacts [List.mem_cons_of_mem _ u, u]
    cases u
    have len : (r :: a.transcript.past).length = l'.n := by simp [hn, e3]
    refine ⟨by simp, by rw [← len, e1]; exact F'.1.1, ⟨ht.trans e1.symm, hs.trans e2.symm, len, e4, e5, m', f', rfl, rfl, ⟨_, rfl, rfl⟩, ?_⟩,
      fun q hq sq => ?_⟩
    · show Follows (okEarly l'.task l'.party) _ _ (fun past (κ : PrepResult G) => past.length = passAt l'.task ∧ (∀ o, Tidy (κ.out l'.party o) ∧ (l'.task matches .keygen _ → κ.out l'.party o .wideMask = 0)) ∧ ¬ Leaver l'.task l'.party) _ _ _
      rw [e1, e2]; exact F'
    · have sh := F'.1.2.1
      rw [len] at sh; unfold Shaped at sh; rw [Option.mem_def.1 hq] at sh
      show _ ∈ (if _ then _ else _)
      rw [if_pos (by rw [sh.1]; show a.party ∈ _; rw [hs, ← e2, ← e1]; exact mem_echoOf sq), e2, ← hs, ← db]
      exact List.mem_cons_self
  | done κ =>
    let b : PrepRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own := own, result := some κ }
    let w₁ : World G := { w with runs := w.runs.set e b }
    obtain ⟨I, hI⟩ : ∃ I, b.transcript.sid = some I := by
      unfold Transcript.sid; rw [List.getLast?_eq_some_getLast (List.cons_ne_nil r a.transcript.past)]; exact ⟨_, rfl⟩
    obtain ⟨p1, p2, p3, p4, p5⟩ := passedAt_spec w₁ I
    have len : (r :: a.transcript.past).length = l'.n := by simp [hn, e3]
    have pa : l'.n = passAt l'.task := by rw [← len, e1]; exact F'.1
    have la' : d.afterCommit.past.length = if l'.task.slots = 0 then l'.n else 17 := by
      split_ifs with c
      exacts [by rw [Transcript.after_plain (d := d) (e1 ▸ c : l.task.slots = 0)]; exact len, after_length (d := d) (e1 ▸ c : l.task.slots ≠ 0) (len.trans (pa.trans (passAt_packed c)))]
    have la : b.transcript.afterCommit.past.length = passAt l'.task.afterCommit := by
      rw [show b.transcript = d from db, la']; split_ifs with c
      exacts [by rw [Task.after_plain c]; exact pa, (passAt_after c).symm]
    have hi' : l'.party ∈ l'.task.afterCommit.parties ∪ l'.task.afterCommit.receivers := by
      have := F'.2.2; rw [Task.after_old, Task.after_new, e1, e2]
      simp only [Leaver, mem_sdiff, mem_union] at this hi ⊢; tauto
    show Leaves _ (_ <$> (w₁.commit (mode (hooks fun _ => pure v) fun _ _ _ => pure 0) b κ).run s)
    rw [pass_run _ _ _ _ hI]
    refine leaves_map' (P := fun x : (Response G × World G) × State G =>
        Stepped' l' d (∃ q, some (Sum.inr (PartySteps.done κ)) = some (Sum.inr q : Response G ⊕ PreCommit G (PrepResult G))) (mk w s) (mk x.1.2 x.2) x.1.1)
      (Hop.leaves_bind (enter_spec shapes okG (l := { l' with task := l'.task.afterCommit }) l'.task.after_k (@Task.Ok.after (Bad.of ∅) _ _ okG (e1 ▸ ok)) hi' e4 v
        (passedAt w₁ I) _ s (hs.trans e2.symm) (by rw [e1, ← ht]; exact b.transcript.after_t) la (tidy_congr (F'.2.1 ((passedAt w₁ I).own b)).1 ?_)
        (fun u => ?_) p4 rfl rfl) fun x ⟨o, tidy, S⟩ => ?_) fun _ u => u
    · simp [entryOf, lookup_zero (p5 zero), b, hs]
    · by_cases c : b.transcript.task.slots = 0
      · show b.transcript.afterCommit.sid = some I; rw [Transcript.after_plain c]; exact hI
      · obtain ⟨S, key, K, k, w, T, e⟩ := Task.packed c
        exact absurd (by show (b.transcript.afterCommit.task matches .batch ..) = true; rw [Transcript.after_t, e]; rfl) u
    have grow : x.2.runs.length = s.runs.length + 1 := by simpa using S.length
    have at' : (moved l' (mk w s) (mk (passedAt w₁ I) x.2)).runBelow = .inr s.runs.length := by unfold moved; simp [grow, mk]
    obtain ⟨mt, mn⟩ := moved_grown (l := l') (z := mk w s) (z' := (mk (passedAt w₁ I) x.2)) (by show s.runs.length < x.2.runs.length; omega)
    have L := later_of (d := d.afterCommit) at' (by rw [e7, ← db]; unfold okLate at S ⊢; rw [mt]; exact S) (hs.trans e2.symm)
      (congrArg Transcript.afterCommit db) tidy (by simp) (by rw [if_pos e4, mn]; exact la') (by rw [mt]; exact l'.task.after_k)
    refine ⟨rfl, ⟨p2 ▸ fun _ u => u, p3, by rw [p1]; exact List.length_set .., fun e' n => by rw [p1]; exact List.getElem?_set_ne (off e' n)⟩,
      ⟨S.tags, by rw [grow]; exact Nat.le_succ _, fun e' u _ => (S.other e' u.ne).trans (List.getElem?_append_left u)⟩,
      fun _ _ => by rw [show x.2.fast = s.fast from S.side], fun e' c a' u => ?_, fun _ => p5 zero, fun _ => ⟨by simp, by simp [e6], pa, by rw [e1, e2]; exact F'.2.2⟩, ?_, fun c e' _ u => by simp [at'] at u, fun e' c => ?_,
      fun c u taken q hq sq => ?_⟩
    · cases e6.symm.trans c; cases ha.symm.trans u
      exact ⟨b, by rw [Option.mem_def, p1]; exact List.getElem?_set_self lt, rfl, by simpa using db⟩
    · exact S.recs.imp id fun ⟨x, u, v⟩ => ⟨by simp [at'], fun x' u' => by
        cases u.symm.trans u'; exact db ▸ numbers_after v⟩
    · cases at'.symm.trans c
      obtain ⟨a', m', f1, f2, f3, f4, f5⟩ := L.1
      refine ⟨a', m', f1, f2, f3, fun u => ⟨(f4 u).1, (f4 u).2.1, ?_⟩, fun b v n => by rw [if_neg (by simp [e8])]; exact f5 b v n⟩
      split
      · have := ((f4 u).2.2 _ ‹_›).1
        rw [mn, pa] at this; exact (passAt_ne _ this).elim
      · simp
    · rw [if_neg (by show ¬ (r :: a.transcript.past).length < passAt l.task; rw [len, pa, e1]; exact lt_irrefl _)]
      exact L.2 c u taken q hq sq
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
