import MoulinMajority.Proof.LinkFindEmptyAll
import MoulinMajority.WithoutKeyFile.Proof.GateEarly
import MoulinMajority.WithoutKeyFile.Proof.GateFindEnd
import MoulinMajority.WithoutKeyFile.Proof.GateWpM
open MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.Linking.Keep
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Finding MoulinMajority.ByteBlame.Road.Empty
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {g : Fix'} {N : ℕ} {z z' : Road.St G} {m : ByteBlame.CoordRuns G} {l : Link G} {t : Task G} {h : ByteBlame.RoundLog G} {i j : Party G} {ω : Ledger G}
  {E : Party G → ℕ} {L : Party G → Link G} {key : KeyInfo}

theorem yields_then {α β : Type} {p : ByteBlame.Coordinator G α} {a} {f : α → HubM G β} {Q} (u : Yields k g p z a) (v : GivesM k g N (f a) m z ω Q) :
    GivesM k g N (up p >>= f) m z ω Q := GivesM.then (u _ _ v)
variable (F : Road.Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) (td : Tied z.2) (b : Batch t)
include F ok law hz td b
theorem end_rule {y : Road.Flown G} {word c} (H : Holding g t h y word) (R : Road.Ready g y.1 t h key y.2.1 c L m z) (two : 2 ≤ h.length)
    (e : l.task = t ∧ l.sid = y.1.sid ∧ l.ditherSalt = y.1.ditherSalt) (free : h.length ≠ lockAt t)
    (u : ∀ z' o, Good k g z' → Tied z'.2 → Grown g z z' → On z.2 z'.2 → ¬ Out g N z' ω → ¬ Cleaned g l (h ++ [y]) L z (sh z'.2) o) :
    Gives k g (ByteBlame.RoundLog.discloseAndReplay l (h ++ [y]) c) m z fun x _ z' => Done g N key (.inl x) z' ω := by
  obtain ⟨rfl, e2, e3⟩ := e
  refine (gives_on (ending_clean (L := L) F ok law hz b two (e3 ▸ H.nu two) free fun j hj => ?_) td).mono fun x _ z' ⟨⟨g₁, gr, v⟩, on, td'⟩ => ?_
  · obtain ⟨a1, a2, -, a4⟩ := R.waits j hj
    obtain ⟨w1, w2, -⟩ := R.written.wrote j (H.task ▸ hj)
    exact ⟨a1, a2, w1, R.open H.task (H.n ▸ free) hj, w2.t.trans H.task, w2.rid.trans e2.symm, w2.nu.trans e3.symm, w2.n.trans H.n, a4⟩
  · exact v.elim done_some fun ⟨o, v⟩ => .inr (.inl (by_contra fun n => u z' o g₁ td' gr on n v))
theorem audit_rule {y : Road.Flown G} {word c r p} (fm : Formed' g t h) (A : Answers g t h y word) (R : Road.Ready g y.1 t h key y.2.1 c L m z)
    (three : y.1.n = 3) (hr : h[2]?.map (·.2.2.2) = some r) (au : y.1.audited = r.audited) (ef : ∀ j ∈ t.parties \ G.corrupt, E j = (L j).first)
    (led : Led k g N y.1 (h ++ [y]) E z ω) (rest : GivesM k g N p m z ω fun e _ => Done g N key e) :
    GivesM k g N (auditM y.1 h (h ++ [y]) y.2.1 r c p) m z ω fun e _ => Done g N key e := by
  have H := A.holds
  obtain rfl := H.task
  have len : h.length = 3 := H.n.symm.trans three
  have y1 := yields_filterM (y.1.task.rounders.sort (· ≤ ·)) fun i => fails_is (h := h) (l := y.1) (i := i) F ok law hz (seedsAt y.1 y.2.1 i)
  have y2 := yields_mapM (y.1.task.rounders.sort (· ≤ ·)) fun i => (yields_mapM (seedsAt y.1 y.2.1 i) fun x =>
    (dithers_yields (l := y.1) (i := i) F ok law hz (x.2, x.1)).map (x.1, ·)).map (i, ·)
  unfold auditM
  refine yields_then y1 (GivesM.ite (fun n => GivesM.pure (done_some (.inl n))) fun n => yields_then y2 (GivesM.ite (fun fail => ?_) fun _ => rest))
  rw [not_not, List.filter_eq_nil_iff] at n
  refine GivesM.then ((end_rule (N := N) (ω := ω) F ok law hz td b H R (by omega) ⟨rfl, rfl, rfl⟩ (lock_far (by omega)) fun z' o =>
    audit_bad F ok hz td b fm A R three hr au ef led n fail).mono fun _ _ _ u => GivesM.pure u)
omit td b in
theorem wording_clear (b : Batch l.task) (tr : l.attempts = 0) {r M} {Q : Bytes → ByteBlame.CoordRuns G → Road.St G → Prop}
    (u : ∀ word, WordFits l word → (l.n = 10 → word = cleared l h M) → Q word m z) : Gives k g (wording key l h r M) m z Q := by
  by_cases n : l.n = 10
  · have e : wording key l h r M = pure (cleared l h M) := by
      unfold wording; rw [if_neg (by omega), if_neg (by split_ifs <;> omega)]
    have w : WordFits l (cleared l h M) := by
      have := wording_rule (key := key) (h := h) (r := r) (M := M) (m := m) (Q := fun x _ _ => WordFits l x) F ok law hz b tr fun _ => id
      rwa [e] at this
    rw [e]; exact u _ w fun _ => rfl
  · exact wording_rule F ok law hz b tr fun word w => u word w fun e => (n e).elim
theorem word_rule {M r c} (S : Stands' l t h i) (hi : i ∈ t.parties) (fm : Formed' g t h) (R : Road.Ready g l t h key M c L m z) (ef : ∀ j ∈ t.parties \ G.corrupt, E j = (L j).first)
    (led : Led k g N l h E z ω) (first : h.length = 1 → ∃ I L₀, Under t h l.sid L₀ I z.2 ∧ ∀ j ∈ t.parties \ G.corrupt, E j = (L₀ j).first)
    {Q : Bytes → ByteBlame.CoordRuns G → Road.St G → Ledger G → Prop} (u : ∀ word ω' E', WordFits l word → (t.slots ≠ 0 → h.length = 10 → word = cleared l h M) → (∀ j ∈ t.parties \ G.corrupt, E' j = (L j).first) →
      (let y : Road.Flown G := (l, M, viewOf l h M word, heardAs g l (cutOf l (viewOf l h M word)) (viewOf l h M word).common noWires)
      Led k g N (y.next g) (h ++ [y]) E' z ω') → Q word m z ω') : GivesM k g N (wordM key l h M r) m z ω Q := by
  obtain rfl := S.task
  have fs := batch_fields b S.tries
  obtain ⟨S', key', ⟨K, k', w'⟩, et⟩ := b.form
  have fit {x : Bytes} (n : l.n = 1 ∨ l.n = 2) (hx : x.length = 64) : WordFits l x :=
    ⟨fun n e => hx.trans (fs _ e).1.symm, fun n e => by have := (fs _ e).2; split_ifs at this <;> omega, fun n e => by have := (fs _ e).2; omega⟩
  have wd' {x : Bytes} (n : l.n = 1 ∨ l.n = 2) (hx : x.length = 64) : (cutOf l (viewOf l h M x)).word = x := by
    rw [viewOf, cut_of b R.fitted (fit n hx)]
    refine word_eq (n := 64) ?_
    rw [Link.fields, if_pos S.tries, et]; rcases n with n | n <;> rw [n] <;> cases k' <;> simp [Task.rounds]
  unfold wordM
  refine GivesM.ite (fun n1 => GivesM.mark fun nu hn => ?_) fun n1 => GivesM.ite (fun n2 => GivesM.mark fun dr hn => ?_) fun n2 =>
    GivesM.up (wording_clear F ok law hz b S.tries fun word wf cl => u word ω E wf (fun _ n => cl (S.n.trans n)) ef ?_)
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hn
    have len : h.length = 1 := S.n.symm.trans n1
    obtain ⟨I, L₀, U, e₀⟩ := first len
    rw [Led, if_pos len.le] at led
    obtain ⟨j, lj, cur⟩ := led
    obtain ⟨po, lk⟩ := U.poised j lj
    rw [← e₀ j lj.1] at po lk
    set h₁ : ByteBlame.RoundLog G := h ++ [(l, M, viewOf l h M (.replicate 64 0), ({} : Broadcast G))] with hh
    have hm : (h₁.map fun e => ({ e.1 with task := l.task }, e.2)) = h₁ := (List.map_congr_left fun e me => by
      rcases List.mem_append.1 me with me | me
      · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 me; obtain ⟨_, H, -⟩ := fm n e hn; rw [← H.task]
      · cases List.mem_singleton.1 me; rfl).trans (List.map_id' _)
    obtain ⟨q1, q2, q3⟩ := note_nu (g := g) (N := N) (nu := List.ofFn d) cur lk po U.first.1 hm
    refine u _ _ (runOf' z.2.2.firsts I) (fit (.inl n1) List.length_ofFn) (fun _ n => by omega) (fun j hj => (U.runs j hj).trans ((e₀ j hj).symm.trans (ef j hj))) ?_
    intro y
    have at0 : (h ++ [y])[0]? = h₁[0]? := by rw [hh, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    have oc (n) (e : n < 2) : RoundLog.octets (h ++ [y]) n = h₁.octets n := by
      funext i; obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · simp only [RoundLog.octets, at0]
      · simp only [RoundLog.octets, hh, ← len, List.getElem?_concat_length]; rfl
    have rid := (next_facts (g := g) y).2.1 (show l.n ≠ 0 by omega)
    have nu : (y.next g).ditherSalt = List.ofFn d := ((next_facts y).2.2.2 n1).trans (wd' (.inl n1) List.length_ofFn)
    rw [Led, if_neg (by rw [List.length_append, len]; simp)]
    refine ⟨ownAt z.2.1.1 (seen g (sh z.2)) l h₁ (runOf' z.2.2.firsts I), _, Pinned.congr (l := l) (H := h₁) ⟨z, I, hz, td, .refl _, .refl _, U.first,
      fun i hi => ?_, fun j hj => ?_, q1, fun _ => ⟨rfl, rfl⟩⟩ rfl rid (by funext i; simp only [nonceAt, at0]) (oc 1 (by omega))
      (fun j => by
        rw [hh, handedAt_append, handedAt_append]
        exact congrArg (fun x => l.task.receives 1 0 (l.task.receives _ _ x))
          (handed_word b R.fitted (fit (.inl n1) List.length_ofFn) (fit (.inl n1) List.length_replicate))), q2,
      by rw [nu]; exact List.length_ofFn, ?_, ?_, ?_, ?_, by rw [if_pos (by rw [List.length_append, len]; rfl), nu]; exact q3⟩
    · have := U.nonces i hi; simpa only [nonceAt, hh, List.getElem?_append_left (show 0 < h.length by omega)] using this
    · obtain ⟨-, -, -, -, -, a, ha, -, -, -, u6, -, u7, -⟩ := R.waits j hj
      obtain ⟨w1, w2, -⟩ := R.written.wrote j hj
      refine ⟨a, by rw [U.runs j hj, ← e₀ j hj, ef j hj]; exact ha, fun e => (by rw [e, len] at u6; cases u6), fun i m => ?_⟩
      obtain ⟨x, hx, -⟩ := u7 len.ge i (by rwa [w1, w2.t]); rw [hx]; rfl
    · rfl
    · exact (ofFn_getD U.first.1).trans rid.symm
    · funext i c; simp only [seedAt, at0, oc 0 (by omega)]; rfl
    · rfl
  · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hn
    have len : h.length = 2 := S.n.symm.trans n2
    rw [Led, if_neg (by omega)] at led
    obtain ⟨o₁, θ, pin, a1, a2, a3, a4, a5, a6, due⟩ := led
    rw [if_pos len] at due
    refine u _ _ E (fit (.inr n2) List.length_ofFn) (fun _ n => by omega) ef ?_
    intro y
    have at' (n) (e : n < 2) : (h ++ [y])[n]? = h[n]? := List.getElem?_append_left (by omega)
    have rid := (next_facts (g := g) y).2.1 (show l.n ≠ 0 by omega)
    have nu := (next_facts (g := g) y).2.2.1 n1
    have runs (i) (hi : i ∈ l.task.rounders \ G.corrupt) : ∃ a ∈ (wd z.2).runs[E i]?, 2 ≤ a.transcript.past.length := by
      have hj := mem_sdiff.2 ⟨Find.mem_old_of_rounder (mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩
      obtain ⟨-, -, -, -, -, a, ha, -, -, -, u6, -⟩ := R.waits i hj
      exact ⟨a, ef i hj ▸ ha, by omega⟩
    rw [Led, if_neg (by rw [List.length_append]; omega)]
    refine ⟨o₁, θ, pin.congr rfl rid (by funext i; simp only [nonceAt, at' 0 (by omega)]) (by funext i; simp only [RoundLog.octets, at' 1 (by omega)])
      (fun i => handed_push len.ge), a1, nu ▸ a2, a3, a4.trans rid.symm,
      by rw [a5]; funext i c; simp only [seedAt, RoundLog.octets, at' 0 (by omega)]; rfl, a6, ?_⟩
    rw [if_neg (by rw [List.length_append, len]; simp), nu]
    refine ⟨List.ofFn d, fun i => ((wd z.2).runs[E i]?).elim 0 (·.own.2), fun y' e => ?_, fun i hi => (runs i hi).imp fun a u => ⟨u.1, u.2, by simp only [show (wd z.2).runs[E i]? = some a from u.1]; rfl⟩,
      fun q => ?_⟩
    · rw [← len, List.getElem?_concat_length] at e; cases e
      have e3 : (Road.took g l (cutOf l (viewOf l h M (List.ofFn d))) (viewOf l h M (List.ofFn d)).common).n = 3 := congrArg (· + 1) n2
      have e4 : (Road.took g l (cutOf l (viewOf l h M (List.ofFn d))) (viewOf l h M (List.ofFn d)).common).sid = l.sid := rid
      simp only [y, heardAs, e3, e4, b.old.tries, ne_eq, not_false_eq_true, and_self, if_true, wd' (.inr n2) List.length_ofFn, Bound.rows, a3, a4]
      exact ⟨rfl, rfl⟩
    · simp only [noted, Ledger.note, due, Bool.or_eq_true, decide_eq_true_eq]
      exact .inr ⟨_, rfl, a3 ▸ runs, q⟩
  · intro y
    rcases Nat.eq_zero_or_pos l.n with n0 | n0
    · obtain rfl := List.length_eq_zero_iff.1 (S.n.symm.trans n0)
      rw [Led, if_pos (by simp)] at led ⊢; exact led
    · exact led.push (by have := S.n; omega) rfl ((next_facts y).2.1 (show l.n ≠ 0 by omega)) ((next_facts y).2.2.1 n1)
theorem flight_rule {w r c task} {f : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} (S : Stands' l t h i) (few : Find.Few t) (hi : i ∈ t.signers) (fm : Formed' g t h)
    (R : Road.Ready g l t h key (cutAll l w) c L m z) (ef : ∀ j ∈ t.parties \ G.corrupt, E j = (L j).first) (led : Led k g N l h E z ω)
    (first : h.length = 1 → ∃ I L₀, Under t h l.sid L₀ I z.2 ∧ ∀ j ∈ t.parties \ G.corrupt, E j = (L₀ j).first)
    (hr : l.n = 3 → h[2]?.map (·.2.2.2) = some r ∧ l.audited = r.audited)
    (ih : ∀ (y : Road.Flown G) word ω' E', y.1 = l → Answers g t h y word → Road.Ready g y.1 t h key y.2.1 c L m z → (∀ j ∈ t.parties \ G.corrupt, E' j = (L j).first) →
      Led k g N (y.next g) (h ++ [y]) E' z ω' → GivesM k g N (earlyM key task (f y.2.2.2 y.2.2.2.list) (y.next g) (h ++ [y]) y.2.2.1 y.2.2.2 c) m z ω'
        fun e _ => Done g N key e) :
    let M := cutAll l w
    GivesM k g N (wordM key l h M r >>= fun word => up (taking l (viewOf l h M word)) >>= fun u =>
      let h' : ByteBlame.RoundLog G := h ++ [(l, M, viewOf l h M word, u.2.1)]
      let p := earlyM key task (f u.2.1 u.2.1.list) u.1 h' (viewOf l h M word) u.2.1 c
      if l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (Road.bodies l.task M) then up (h'.discloseAndReplay l c) >>= fun y => pure (.inl y) else
      if l.n = 3 then auditM l h h' M r c p else p) m z ω fun e _ => Done g N key e := by
  intro M
  refine GivesM.bind (word_rule F ok law hz td b S (t.keepers_subset hi) fm R ef led first fun word ω' E' wf cl ef' led' =>
    yields_then (taking_yields F ok law hz (S.task ▸ b) _) ?_)
  dsimp only
  let y : Road.Flown G := (l, M, viewOf l h M word, heardAs g l (cutOf l (viewOf l h M word)) (viewOf l h M word).common noWires)
  have A : Answers g t h y word := ⟨⟨S.task, S.seat ▸ t.keepers_subset hi, S.n, S.tries, S.start, S.live, S.last, S.nu, R.fitted, wf, ⟨_, rfl⟩, rfl,
    S.audited⟩, rfl, cl⟩
  have p := ih y word ω' E' rfl A R ef' led'
  have back (n : 2 ≤ l.n) : Led k g N l (h ++ [y]) E' z ω' := led'.back (by rw [List.length_append, ← S.n]; omega)
    rfl ((next_facts (g := g) y).2.1 (show l.n ≠ 0 by omega)).symm ((next_facts (g := g) y).2.2.1 (show l.n ≠ 1 by omega)).symm
  refine GivesM.ite (fun two => ?_) fun _ => GivesM.ite (fun three => ?_) fun _ => p
  · have len := S.n.symm.trans two.1
    obtain rfl := S.task
    exact GivesM.then ((end_rule (N := N) (ω := ω') F ok law hz td b A.holds R len.ge ⟨rfl, rfl, rfl⟩ (lock_far (by omega)) fun z' o =>
      fail_bad F ok b few fm A len.ge ef' (back two.1.ge) hi (.inr ⟨len, two.2⟩)).mono fun _ _ _ u => GivesM.pure u)
  · exact audit_rule (y := y) F ok law hz td b fm A R three (hr three).1 (hr three).2 ef' (back (by omega)) p
omit hz td in
theorem early_rule (rf : RepliesFirst) (few : Find.Few t) (hi : i ∈ t.signers) (task) (p : PreCommit G (PrepResult G)) : ∀ (h : ByteBlame.RoundLog G) (y : Road.Flown G) word c L E m z ω, Good k g z →
    Tied z.2 → y.1.party = i → Formed' g t h → Answers g t h y word → Road.Ready g y.1 t h key y.2.1 c L m z → (∀ j ∈ t.parties \ G.corrupt, E j = (L j).first) →
    Led k g N (y.next g) (h ++ [y]) E z ω → p = (t.plan.party t i).after (gots (h ++ [y])) →
    GivesM k g N (earlyM key task p (y.next g) (h ++ [y]) y.2.2.1 y.2.2.2 c) m z ω fun e _ => Done g N key e := by
  induction p with
  | ask x f => exact x.elim
  | done κ => intro h y word c L E m z ω _ _ _ _ _ _ _ _ _; rw [earlyM]; exact GivesM.pure (.inr (.inr nofun))
  | fail =>
    intro h y word c L E m z ω hz td seat fm A R ef led e
    have H := A.holds
    have fl := F.staged G t ok.1 b
    have two : 2 ≤ h.length := by have := fl.fail i _ (gots_eq ▸ e.symm); simp at this; omega
    have n := H.n
    rw [show earlyM key task .fail (y.next g) (h ++ [y]) y.2.2.1 y.2.2.2 c = up (ByteBlame.RoundLog.discloseAndReplay (y.next g) (h ++ [y]) c) >>= fun x => pure (.inl x) by
      rw [earlyM] <;> first | rfl | nofun]
    refine GivesM.then ((end_rule (l := y.next g) (N := N) (ω := ω) F ok law hz td b H R two ⟨H.task, (next_facts y).2.1 (by omega), (next_facts y).2.2.1 (by omega)⟩
      (fun len => ?_) fun z' o => ?_).mono fun _ _ _ u => GivesM.pure u)
    · obtain ⟨j₀, h₀⟩ := honest_nonempty ok.1 b.1
      obtain ⟨-, -, -, -, -, a, -, -, -, -, -, ⟨x, f, -, -, v3, -⟩, -⟩ := R.waits j₀ h₀
      obtain ⟨s', f', fly⟩ := fl.same _ i _ _ _ (gots_eq ▸ v3)
      obtain ⟨κ, all⟩ := fl.lock (h.map (·.2.2.2)) (by simpa using len)
      rw [gots_append, PartySteps.after_append, gots_eq, fly, PartySteps.after_fly_cons, PartySteps.after_nil, (all i s' f' fly).2.2 hi] at e
      cases e
    · obtain rfl := H.task
      exact fail_bad (l := y.next g) F ok b few fm A two ef led hi (.inl e.symm)
  | send s f ih =>
    intro h y word c L E m z ω hz td seat fm A R ef led e
    have H := A.holds
    have S := stands_next F ok b H
    have n0 : (y.next g).n ≠ 0 := by simp [next, Road.took]
    rw [fly_eq]
    simp only [n0, if_false, decide_false]
    have one : Gives k g (ByteBlame.gather (y.next g) y.2.2.1 false fun j => .reply (c j) y.2.2.1.common (y.2.2.1.own j)) m z fun w _ z' => h = [] →
        ¬ (ByteBlame.sortMessages (y.next g) w.1 fun j d => (parts (y.next g) j d).isSome).Nonempty → ∃ I, Under t (h ++ [y]) (y.next g).sid L I z'.2 := by
      by_cases q : h = []
      · subst q; exact (rf G k g ok law t key y word c L i s f m z hz b H R e.symm).mono fun _ _ _ u _ => u
      · exact Gives.mono (Q := fun _ _ _ => True) Wp.trivial fun _ _ _ _ u => (q u).elim
    refine GivesM.then ((gives_on (gives_and (reply_rule F ok law hz b H R e.symm) (gives_and (reply_kin F ok law hz b H R e.symm) one)) td).mono
      fun w m₁ z₁ ⟨⟨⟨g₁, _, _, u⟩, ⟨gr, kin⟩, un⟩, on, td₁⟩ => GivesM.ite (fun q => GivesM.pure (done_some q)) fun some' => ?_)
    obtain ⟨L', R'⟩ := u some'
    have ef' (j) (hj : j ∈ t.parties \ G.corrupt) : E j = (L' j).first := (ef j hj).trans (kin some' j hj _ (R'.waits j hj).2.1).symm
    refine flight_rule F ok law g₁ td₁ b (seat ▸ S) few hi (fm.push A) R' ef' (led.later gr on)
      (fun q => (un (by simpa using q) some').imp fun I u => ⟨L, u, ef⟩) (fun three => ?_) fun y' word' ω' E' e' H' R'' ef'' led' =>
        ih _ _ _ y' word' c L' E' m₁ z₁ ω' g₁ td₁ (e' ▸ seat) (fm.push A) H' R'' ef'' led' ?_
    · have n2 : h.length = 2 := H.n.symm.trans (Nat.succ.inj three)
      exact ⟨by rw [← n2, List.getElem?_concat_length]; rfl, (if_pos three).trans (by rw [H.heard])⟩
    · rw [gots_append (h := h ++ [y]), PartySteps.after_append, ← e, PartySteps.after_fly_cons, PartySteps.after_nil]
omit ok law hz td b in
theorem earlyM_of (sf : StartsFirst) (rf : RepliesFirst) : EarlyM := fun G k g ok law N S key K i roster name m z ω => by
  intro t hz td sorted b few hi one p
  obtain ⟨s, f, e⟩ : ∃ s f, t.plan.party t i = .send s f := ⟨_, _, rfl⟩
  refine GivesM.bind (GivesM.mark fun _ _ => ?_)
  rw [e, fly_eq]
  simp only [if_true, decide_true]
  refine GivesM.then ((gives_on (gives_and (start_rule (l := { party := i, task := t, parts := p, runBelow := .inl 0, first := 0, keys := 0 }) F ok law hz rfl b
    sorted one rfl rfl) (sf G k g ok law _ _ m z hz)) td).mono fun w m₁ z₁ ⟨⟨⟨g₁, u⟩, fst⟩, on, td₁⟩ => ?_)
  rcases u with bad | ⟨-, -, u⟩
  · exact (WpM.steady (I := fun z _ => Good k g z ∧ Road.Bad g (key, []) z) (fun _ x z y z' u v =>
      ⟨good_steady F ok law x z y z' u.1 v, u.2.grown (F.frames G k g ok law x z y z' u.1 v).1⟩) (fun _ _ _ _ u => u) ⟨g₁, bad⟩).mono fun _ _ _ u => .inl u.2
  refine GivesM.ite (fun q => GivesM.pure (done_some q)) fun some' => ?_
  obtain ⟨L, R⟩ := u some'
  obtain ⟨j, hj, least⟩ := (t.parties \ G.corrupt).exists_min_image id (honest_nonempty ok.1 b.1)
  have fly : (t.plan.party t i).after (gots []) = .send s f := (PartySteps.after_nil _).trans e
  refine flight_rule (h := []) (E := fun j => (L j).first) F ok law g₁ td₁ b ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun u => absurd u (by simp),
    fun _ u => absurd u (notMem_empty _)⟩ few hi nofun R (fun _ _ => rfl) ?_ nofun nofun fun y word ω' E' e' H R' ef led =>
      early_rule F ok law b rf few hi _ _ [] y word _ L E' m₁ z₁ ω' g₁ td₁ (by rw [e']) nofun H R' ef led ?_
  · rw [Led, if_pos (by simp)]
    exact ⟨j, ⟨hj, least⟩, congrArg some (fst some' j ⟨hj, least⟩ _ (R.waits j hj).2.1).symm⟩
  · rw [gots_append, PartySteps.after_append, fly, PartySteps.after_fly_cons, PartySteps.after_nil]
end MoulinMajority.WithoutKeyFile.Gate.Empty
