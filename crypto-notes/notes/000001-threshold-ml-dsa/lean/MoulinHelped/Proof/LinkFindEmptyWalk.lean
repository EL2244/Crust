import MoulinHelped.Proof.LinkFindEmptyLast
import MoulinHelped.Proof.Programs.All
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Finding
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {g : Fix'} {N : ℕ} {z z' : St G} {m : CoordRuns G} {l : Link G} {t : Task G} {h : RoundLog G} {i j : Party G} {ω : Ledger G}
  {E : Party G → ℕ} {L : Party G → Link G} {key : KeyInfo}

def wordM (key : KeyInfo) (l : Link G) (h : RoundLog G) (M : Party G → Parts G) (r : Broadcast G) : HubM G Bytes :=
  if l.n = 1 then Finding.mark (.nu l (h ++ [(l, M, viewOf l h M (.replicate 64 0), ({} : Broadcast G))])) else if l.n = 2 then Finding.mark .dr
  else Finding.up (wording key l h r M)
def auditM (l : Link G) (h h' : RoundLog G) (M : Party G → Parts G) (r : Broadcast G) (c : Party G → ℕ) (p : HubM G (Result G)) : HubM G (Result G) :=
  Finding.up ((l.task.rounders.sort (· ≤ ·)).filterM fun i => h.fails l i (seedsAt l M i)) >>= fun names =>
    if names ≠ [] then pure (.inl { blamed := names }) else
    Finding.up ((l.task.rounders.sort (· ≤ ·)).mapM fun i => (i, ·) <$> (seedsAt l M i).mapM fun x => (x.1, ·) <$> dithers l i x.1 x.2) >>= fun d =>
      if ¬ ((typed l.task h).audit l.task r fun i => { toCoordinator := (M i).toCoordinator, seeds := fun c => ((d.lookup i).getD []).lookup c }).2 then
        Finding.up (h'.discloseAndReplay l c) >>= fun y => pure (.inl y) else p
theorem fly_eq (task s f v r c) : earlyM key task (.send s f) l h v r c =
    Finding.up (gather l v (l.n = 0) fun j => if l.n = 0 then .start j task else .reply (c j) v.common (v.own j)) >>= fun y =>
      let x := sortMessages l y.1 fun j d => (parts l j d).isSome; let c := if l.n = 0 then y.2 else c; let M := cutAll l y.1
      if x.Nonempty then pure (.inl x) else wordM key l h M r >>= fun word => Finding.up (taking l (viewOf l h M word)) >>= fun u =>
        let h' : RoundLog G := h ++ [(l, M, viewOf l h M word, u.2.1)]
        let p := earlyM key task (f u.2.1 u.2.1.list) u.1 h' (viewOf l h M word) u.2.1 c
        if l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (bodies l.task M) then Finding.up (h'.discloseAndReplay l c) >>= fun y => pure (.inl y) else
        if l.n = 3 then auditM l h h' M r c p else p := by
  rw [earlyM]
  congr 1
  funext ⟨w, at'⟩
  refine if_congr Iff.rfl rfl ?_
  unfold wordM wording
  by_cases a : l.n = 1
  · simp only [if_pos a]; rfl
  by_cases b : l.n = 2
  · simp only [if_neg a, if_pos b]; rfl
  simp only [if_neg a, if_neg b, if_neg (show ¬ (l.n = 1 ∨ l.n = 2) by omega)]
  by_cases c : l.n = (if l.task.slots = 0 then 3 else 6)
  · simp only [if_pos c]; rfl
  · simp only [if_neg c]; rfl
variable (k g N) in
def Led (l : Link G) (H : RoundLog G) (E : Party G → ℕ) (z : St G) (ω : Ledger G) : Prop :=
  if H.length ≤ 1 then ∃ j, Least l.task j ∧ ω.cur = some (E j) else ∃ o₁ θ, Pinned k g N l H E o₁ z ω.guess ∧
    (Find.Few l.task ∧ Find.BadOf l.task (Find.totalsOf l.task o₁) → ω.totals) ∧ l.ditherSalt.length = 64 ∧ θ.t = l.task ∧ List.ofFn θ.rid = l.sid ∧
    (θ.src = fun i c => pick fun e => Finding.Low N e ∧ (cellAt g e "seed" (seedAt l H i c)).read 0 192 = (H.octets 0 i).getD c []) ∧
    (θ.X = fun i c => both (after (2816 * c) (l.task.plan.additiveShare l.task i (o₁ i)))) ∧ if H.length = 2 then ω.due = some (θ, l.ditherSalt, E) else
      ∃ dr d, (∀ y ∈ H[2]?, y.2.2.2.audited = (θ.rows g dr).audited ∧ y.2.2.2.rows = (θ.rows g dr).rows) ∧
        (∀ i ∈ l.task.rounders \ G.corrupt, ∃ a ∈ (wd z.2).runs[E i]?, 2 ≤ a.transcript.past.length ∧ a.own.2 = d i) ∧ (θ.Past g l.ditherSalt dr d → ω.row)
theorem Led.later {H} (u : Led k g N l H E z ω) (gr : Grown g z z') (on : On z.2 z'.2) : Led k g N l H E z' ω := by
  unfold Led at u ⊢; split_ifs at u ⊢
  · exact u
  · obtain ⟨o, θ, a, b⟩ := u; exact ⟨o, θ, a.later gr on, b⟩
  · obtain ⟨o, θ, a, b1, b2, b3, b4, b5, b6, dr, d, c1, c2, c3⟩ := u
    refine ⟨o, θ, a.later gr on, b1, b2, b3, b4, b5, b6, dr, d, c1, fun i hi => ?_, c3⟩
    obtain ⟨x, hx, n, e⟩ := c2 i hi; obtain ⟨x', hx', s⟩ := on.kept.1 _ x hx
    exact ⟨x', hx', n.trans s.2.2.1, (s.2.1 n).trans e⟩
theorem handed_push {H : RoundLog G} {y} (n : 2 ≤ H.length) : t.receives 1 0 (handedAt t (H ++ [y]) i) = t.receives 1 0 (handedAt t H i) := by
  rw [handedAt_append, Find.hands_later n]
theorem Led.push {H l' y} (u : Led k g N l H E z ω) (n : 3 ≤ H.length) (t : l'.task = l.task) (r : l'.sid = l.sid) (nu : l'.ditherSalt = l.ditherSalt) :
    Led k g N l' (H ++ [y]) E z ω := by
  have at' (k) (e : k < 3) : (H ++ [y])[k]? = H[k]? := List.getElem?_append_left (by omega)
  have e1 : nonceAt (H ++ [y]) = nonceAt H := by funext i; simp only [nonceAt, at' 0 (by omega)]
  have e2 (k) (e : k < 3) : RoundLog.octets (H ++ [y]) k = H.octets k := by funext i; simp only [RoundLog.octets, at' k e]
  unfold Led at u ⊢
  rw [if_neg (show ¬ H.length ≤ 1 by omega)] at u; rw [if_neg (show ¬ (H ++ [y]).length ≤ 1 by rw [List.length_append]; omega)]
  obtain ⟨o, θ, a, b⟩ := u
  rw [if_neg (show ¬ H.length = 2 by omega)] at b
  refine ⟨o, θ, a.congr t r e1 (e2 1 (by omega)) (fun i => handed_push (by omega)), ?_⟩
  rw [if_neg (show ¬ (H ++ [y]).length = 2 by rw [List.length_append]; omega), t, r, nu, at' 2 (by omega), e2 0 (by omega)]
  simpa only [seedAt, at' 0 (by omega), t] using b
abbrev Done (g : Fix') (N : ℕ) (key : KeyInfo) (e : Result G) (z : St G) (ω : Ledger G) : Prop := Bad g (key, []) z ∨ Out g N z ω ∨ ∀ y ∈ e.getLeft?, y.Nonempty
theorem done_some {x : Finding G} (h : x.Nonempty) : Done g N key (.inl x) z ω := .inr (.inr fun _ e => Option.some.inj e ▸ h)
variable (F : Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z) (td : Tied z.2) (b : Batch t)
include F ok law hz td b
omit F ok law hz td in
theorem sent_at (hk : t.slots = 0) {H : RoundLog G} {o} (rp : Replayed t H o) (n) (hi : i ∈ t.parties) {x} (e : H[n]? = some x) (one : 1 ≤ n) : ∃ σ, At t.attempts σ n ∧
    t.plan.stage t (gots (H.take n)) = some (.inl σ) ∧ Find.sentAt t o (H.map (·.2.2.2)) i n = (t.plan.sentAt t i (n + 1) σ).body (o i) := by
  obtain ⟨s, f, a1, a2, -⟩ := rp i hi n x one e
  obtain ⟨σ, st, rfl⟩ := (member_fly hk).1 ⟨f, a1⟩
  have ln : (gots (H.take n)).length = n := gots_length.trans (List.length_take_of_le (List.getElem?_eq_some_iff.1 e).1.le)
  exact ⟨σ, ln ▸ stage_at b hk st, st, by rw [Find.sentAt, a2, ln]; rfl⟩
omit F law hz td in
theorem told_two {H : RoundLog G} {o y₂} (fm : Formed' g t H) (rp : Replayed t H o) (e₂ : H[2]? = some y₂) (hi : i ∈ t.rounders) :
    (bodies t y₂.2.1 i).toCoordinator = t.plan.roundingMessage t i (o i) := by
  obtain ⟨S, key', ⟨K, k', w⟩, et⟩ := b.form
  have ho := Find.mem_old_of_rounder hi
  obtain ⟨word, h, -⟩ := fm 2 y₂ e₂
  have no : ∀ x ∈ y₂.2.1 i, x.1 ≠ .packed 2 := fun x m u => by
    have := List.mem_map_of_mem (f := (·.1)) m
    rw [(h.fitted.formed (h.task ▸ ho)).1, (fields_at e₂ h).2, u, et] at this
    cases k' <;> simp [Task.rounds] at this
  have e : (Find.sentAt t o (H.map (·.2.2.2)) i 2).toCoordinator = t.plan.roundingMessage t i (o i) := by
    by_cases hk : t.slots = 0
    · obtain ⟨σ, a, -, e⟩ := sent_at b hk rp 2 ho e₂ (by omega)
      rw [e]; cases σ <;> first | (cases a; done) | (exact absurd a.1 (by omega)) | rfl
    · obtain ⟨_, _, -, -, e, -⟩ := said_at ⟨ok.1, b.1, hk⟩ rp (by omega) e₂ ho
      rw [e]; rfl
  rw [bodies, body_told no, told_true b fm rp (s := t.rounders.sort (· ≤ ·)) (x := [(true, 2816 * t.candidates)]) (k := 2) (by omega) e₂
    (by rw [et]; cases k' <;> simp [Task.rounds, Task.candidates, Task.audits, Task.attempts]; omega) rounders_olds
    (by rw [et]; cases k' <;> simp [Task.rounds]) ((mem_sort _).2 hi), e, Plan.roundingMessage, if_pos hi]
  exact ((Core.van_cut _ _).mono (by simp [Form.span, span]) (by simp [Form.span, span])).cut.symm
omit F law hz td in
theorem told_three {o y y₂} (len : h.length = 3) (fm : Formed' g t (h ++ [y])) (rp : Replayed t (h ++ [y]) o) (e₂ : h[2]? = some y₂) (hi : i ∈ t.holders) :
    (y.2.1 i).toCoordinator = (t.plan.audit t i (o i) y₂.2.2.2).toCoordinator := by
  obtain ⟨S, key', ⟨K, k', w⟩, et⟩ := b.form
  have e₃ : (h ++ [y])[3]? = some y := by rw [← len]; exact List.getElem?_concat_length
  rw [told_true b fm rp (s := t.holders.sort (· ≤ ·)) (x := [(false, 40), (true, 40)]) (k := 2) (by omega) e₃
    (by rw [et]; cases k' <;> simp [Task.rounds] <;> rfl) (fun _ u => mem_olds.2 (t.holders_subset ((mem_sort _).1 u)))
    (by rw [et]; cases k' <;> simp [Task.rounds]) ((mem_sort _).2 hi)]
  replace hi := t.holders_subset hi
  by_cases hk : t.slots = 0
  swap
  · obtain ⟨_, _, -, -, e, -⟩ := said_at ⟨ok.1, b.1, hk⟩ rp (by omega) e₃ hi
    rw [e, said, sentAt_show le_rfl (by omega), replyAt_eq ((List.getElem?_append_left (by omega)).trans e₂)]
    exact ((Core.van_cut _ _).mono (by simp [Form.span, span]) (by simp [Form.span, span])).cut.symm
  obtain ⟨σ, a, st, e⟩ := sent_at b hk rp 3 hi e₃ (by omega)
  rw [e]
  cases σ <;> first | (cases a; done) | skip
  rename_i r₃ first _ _
  obtain rfl : first = true := a.2.2.2.2 rfl
  obtain rfl : r₃ = y₂.2.2.2 := by
    rw [List.take_left' len] at st
    obtain ⟨a₀, a₁, a₂, rfl⟩ := List.length_eq_three.1 len
    cases e₂
    simp only [gots, List.map_cons, List.map_nil, Plan.stage, b.old.new, if_true, Plan.engineStage] at st
    split_ifs at st; split at st
    · cases st
    · cases st; rfl
    · have := check_at (K := 0) st; have := this.2.1; omega
  simp only [Plan.sentAt, b.old.tries, ne_eq, not_false_eq_true, and_self, if_true]
  exact ((Core.van_cut _ _).mono (by simp [Form.span, span]) (by simp [Form.span, span])).cut.symm
omit law b in
theorem seeds_three {y : Flown G} {word c o o₁ r} (b : Batch y.1.task) (H : Holding g y.1.task h y word) (R : Ready g y.1 y.1.task h key y.2.1 c L m z) (three : y.1.n = 3)
    (au : y.1.audited = r.audited) (cnt : #r.audited = y.1.task.audits ∧ r.audited ⊆ range y.1.task.candidates) (g₁ : Good k g z') (td' : Tied z'.2)
    (on : On z.2 z'.2) (no : ¬ Out g N z' ω) (cl : Cleaned g y.1 (h ++ [y]) L z (sh z'.2) o) (pin : Pinned k g N y.1 (h ++ [y]) E o₁ z ω.guess)
    (b2 : y.1.ditherSalt.length = 64) (n : ∀ i ∈ y.1.task.rounders.sort (· ≤ ·), ¬ ((seedsAt y.1 y.2.1 i).any fun p => decide ((seen g (sh z.2) "seed"
      (p.2 :: seedAt y.1 h i p.1)).read 0 192 ≠ (h.octets 0 i).getD p.1 [])) = true) (hi : i ∈ y.1.task.parties) :
    (fun c => ((((y.1.task.rounders.sort (· ≤ ·)).map fun i => (i, (seedsAt y.1 y.2.1 i).map fun x => (x.1, dithAt g (sh z.2) y.1 i (x.2, x.1)))).lookup i).getD
      []).lookup c) = (y.1.task.plan.audit y.1.task i (o i) r).seeds := by
  have len : h.length = 3 := H.n.symm.trans three
  let s := sh z.2
  funext c
  simp only [Plan.audit]
  by_cases hr : i ∈ y.1.task.rounders
  swap; · rw [if_neg (by simp [hr]), (List.lookup_eq_none_iff (k := i) (l := List.map _ _)).2 fun p mp => by
      obtain ⟨a, ma, rfl⟩ := List.mem_map.1 mp; simpa using fun e : i = a => hr (e ▸ (mem_sort _).1 ma)]; rfl
  rw [lookup_map _ ((mem_sort _).2 hr), Option.getD_some]
  obtain ⟨xs, mx, ex⟩ : ∃ xs, (.octets (y.1.task.rounders.sort (· ≤ ·)), xs) ∈ y.2.1 i ∧ (y.2.1 i).octets = xs :=
    ⟨_, octets_mem (by rw [(H.fitted.formed hi).1, Link.fields, if_pos H.tries, three]; exact (batch_octets b).2.2), rfl⟩
  have fl := (H.fitted.formed hi).2 _ mx
  simp only [sentForm, Field.senders, mem_sort, hr, not_true, if_false, three, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at fl
  have long : ∀ x ∈ xs, x.length = 64 := fun x m => by
    obtain ⟨q, lt, rfl⟩ := List.getElem_of_mem m
    have := fl.get (fl.length_eq ▸ lt) lt; simp only [List.get_eq_getElem, List.getElem_replicate] at this; exact this.bytes
  have keys : (seedsAt y.1 y.2.1 i).map (·.1) = r.audited.sort (· ≤ ·) := by
    rw [seedsAt, ex, au, List.map_fst_zip]; rw [length_sort, cnt.1, ← fl.length_eq, List.length_replicate]
  split_ifs with q
  swap
  · refine List.lookup_eq_none_iff.2 fun p mp => ?_
    obtain ⟨x, mx', rfl⟩ := List.mem_map.1 mp
    have : x.1 ∈ r.audited := (mem_sort _).1 (keys ▸ List.mem_map_of_mem mx')
    simpa using fun e : c = x.1 => q ⟨hr, e ▸ this⟩
  obtain ⟨⟨c', x⟩, mx', rfl⟩ := List.mem_map.1 (keys ▸ (mem_sort (· ≤ ·)).2 q.2 : c ∈ (seedsAt y.1 y.2.1 i).map (·.1))
  rw [Cells.lookup_nodup (b := dithAt g s y.1 i (x, _)) (by rw [List.map_map]; exact keys ▸ sort_nodup ..) (List.mem_map.2 ⟨_, mx', rfl⟩)]
  refine congrArg some ?_
  have hc := mem_range.1 (cnt.2 q.2)
  have hx := long x (ex ▸ (List.of_mem_zip mx').2)
  have pass := n i ((mem_sort _).2 hr); simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, not_not] at pass
  by_cases ci : i ∈ G.corrupt
  · obtain ⟨z₁, I, -, -, -, on₁, ⟨r64, f, mf, u⟩, nn, -⟩ := pin
    obtain ⟨x', x1, x2, x3⟩ := cl.seeds i hr _ hc
    simp only [Out, not_or, not_lt] at no
    have K32 := cands_le b
    have at0 : (h ++ [y])[0]? = h[0]? := List.getElem?_append_left (by omega)
    have p' : (seen g s "seed" (x :: seedAt y.1 (h ++ [y]) i c')).read 0 192 = (RoundLog.octets (h ++ [y]) 0 i).getD c' [] := by
      simpa only [seedAt, RoundLog.octets, at0] using pass _ mx'
    rw [x3, corrupt_dith ok g₁ td' no.1 no.2.1 b ⟨r64, f, (on₁.trans on).firsts.subset mf, u⟩ (mem_inter.2 ⟨hi, ci⟩) (nn i (mem_inter.2 ⟨hi, ci⟩)) b2
      (by omega) x1 x2, corrupt_dith ok hz td (on.names.length_le.trans no.1) (mt (collided_on on) no.2.1) b ⟨r64, f, on₁.firsts.subset mf, u⟩
      (mem_inter.2 ⟨hi, ci⟩) (nn i (mem_inter.2 ⟨hi, ci⟩)) b2 (by omega) hx p']
  · have hj := mem_sdiff.2 ⟨hi, ci⟩
    obtain ⟨-, at', -, u1, -, a, ha, -, -, -, -, -, -, u8, -⟩ := R.waits i hj
    obtain ⟨w1, w2, -, -, w5⟩ := R.written.wrote i hj
    have p2 := w5 _ mx
    rw [if_pos (by simp [Field.senders, w1, hr])] at p2
    simp only [Piece, w2.n, three, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, w2.audited] at p2
    have sh' := List.forall₂_zip p2.2 (show _ ∈ _ by rw [← ex]; exact mx')
    have len' : (L i).seeds.length = y.1.task.candidates := by
      have := (made_early hz (List.mem_of_getElem? at') u1).2.seeds.2.2
      simpa only [stat, w1, w2.t, if_pos hr] using this
    obtain ⟨v, v1, v2⟩ := u8.1 (by omega) _ (len' ▸ hc)
    rw [← (cl.has i hj a ha).2.2 le_rfl _ hc hr, v1, dithAt, if_neg fun e => (by rw [e] at b2; cases b2), w2.t]
    refine congrArg (fun x => ditherOf y.1.task.roundingRow (nth x)) (funext fun n => ?_)
    exact F.seenOf G g _ _ _ _ _ _ hz.2.2 sh' (by have := v2 n; simp only [Link.dither, w1, w2.t, w2.rid, w2.nu] at this; exact this) (by decide)
omit law b in
theorem audit_bad {y : Flown G} {word c r o} (b : Batch y.1.task) (fm : Formed' g y.1.task h) (A : Answers g y.1.task h y word)
    (R : Ready g y.1 y.1.task h key y.2.1 c L m z) (three : y.1.n = 3) (hr : h[2]?.map (·.2.2.2) = some r) (au : y.1.audited = r.audited)
    (ef : ∀ j ∈ y.1.task.parties \ G.corrupt, E j = (L j).first) (led : Led k g N y.1 (h ++ [y]) E z ω)
    (n : ∀ i ∈ y.1.task.rounders.sort (· ≤ ·), ¬ ((seedsAt y.1 y.2.1 i).any fun p => decide ((seen g (sh z.2) "seed"
      (p.2 :: seedAt y.1 h i p.1)).read 0 192 ≠ (h.octets 0 i).getD p.1 [])) = true)
    (fail : ¬ ((typed y.1.task h).audit y.1.task r fun i => { toCoordinator := (y.2.1 i).toCoordinator, seeds := fun c => ((((y.1.task.rounders.sort (· ≤ ·)).map
      fun i => (i, (seedsAt y.1 y.2.1 i).map fun x => (x.1, dithAt g (sh z.2) y.1 i (x.2, x.1)))).lookup i).getD []).lookup c }).2)
    (g₁ : Good k g z') (td' : Tied z'.2) (gr : Grown g z z') (on : On z.2 z'.2) (no : ¬ Out g N z' ω) :
    ¬ Cleaned g y.1 (h ++ [y]) L z (sh z'.2) o := fun cl => by
  have H := A.holds
  have len : h.length = 3 := H.n.symm.trans three
  have fm' := fm.push A
  obtain ⟨y₂, e₂, rfl⟩ := Option.map_eq_some_iff.1 hr
  have e₂' : (h ++ [y])[2]? = some y₂ := (List.getElem?_append_left (by omega)).trans e₂
  have cnt := audited_true b fm' e₂'
  rw [Led, if_neg (by rw [List.length_append]; omega)] at led
  obtain ⟨o₁, θ, pin, -, b2, b3, b4, b5, b6, led⟩ := led
  rw [if_neg (by rw [List.length_append]; omega)] at led
  obtain ⟨dr, d, c1, c2, c3⟩ := led
  have two : 2 ≤ (h ++ [y]).length := by rw [List.length_append]; omega
  have told : ∃ x ∈ (typed y.1.task h).rounds[2]?, ∀ i ∈ y.1.task.rounders, (x.1 i).toCoordinator = y.1.task.plan.roundingMessage y.1.task i (o i) :=
    ⟨(bodies y.1.task y₂.2.1, { broadcast := y₂.2.2.2 }), by rw [typed, List.getElem?_map, e₂]; rfl, fun i hi => told_two ok b fm' cl.replay e₂' hi⟩
  have sent (i) (hi : i ∈ y.1.task.holders) := And.intro (told_three ok b len fm' cl.replay e₂ hi)
    (seeds_three F ok hz td b H R three au cnt g₁ td' on no cl pin b2 n (y.1.task.holders_subset hi))
  have row : ∃ n < 40, ¬ Find.RowOk y.1.task (Find.rowSum y.1.task y₂.2.2.2 (Find.residues y.1.task o) n) := by
    by_cases hk : y.1.task.slots = 0
    · exact Find.auditTrue G y.1.task o _ _ _ ok.1 b.1 (Nat.pos_of_ne_zero b.old.tries) hk (cl.agree b hk fm' two) (Task.audits_plain hk ▸ cnt.1)
        (Task.cands_plain hk ▸ cnt.2) told (fun i hi => sent i (Task.holders_plain hk ▸ hi)) fail
    · have T := cl.true F ⟨ok.1, b.1, hk⟩ b fm' two
      exact Find.auditAny G y.1.task o _ _ _ ok.1 b.1 (Nat.pos_of_ne_zero b.old.tries)
        (fun i hi j hj => T.keys i (Find.mem_old_of_rounder hi) j (Find.mem_old_of_rounder hj)) (cx_fit ⟨ok.1, b.1, hk⟩ T two) cnt.1 cnt.2 told sent fail
  exact no (.inr (.inr (.inr (.inl (c3 (past_of F ok b g₁ td' gr on no pin cl ef b2 b3 b4 b5 b6 (c1 _ e₂').1 (c1 _ e₂').2
    (fun i hi => (c2 i hi).imp fun _ u => ⟨u.1, u.2.2⟩) cnt row))))))
omit law hz td b in
theorem fail_bad {y : Flown G} {word o} (b : Batch l.task) (few : Find.Few l.task) (fm : Formed' g l.task h) (A : Answers g l.task h y word) (two : 2 ≤ h.length)
    (ef : ∀ j ∈ l.task.parties \ G.corrupt, E j = (L j).first) (led : Led k g N l (h ++ [y]) E z ω) (hi : i ∈ l.task.holders)
    (fail : (l.task.plan.party l.task i).after (gots (h ++ [y])) = .fail ∨ h.length = 2 ∧ ¬ (typed l.task h).SquaresOk l.task (bodies l.task y.2.1))
    (g₁ : Good k g z') (td' : Tied z'.2) (gr : Grown g z z') (on : On z.2 z'.2) (no : ¬ Out g N z' ω) :
    ¬ Cleaned g l (h ++ [y]) L z (sh z'.2) o := fun cl => by
  have fm' := fm.push A
  have long : 2 ≤ (h ++ [y]).length := by rw [List.length_append]; omega
  rw [Led, if_neg (by omega)] at led
  obtain ⟨o₁, θ, pin, a1, -⟩ := led
  refine no (.inr (.inr (.inl (a1 ⟨few, bad_back F ok b g₁ td' gr on no pin cl ef ?_⟩))))
  by_cases hk : l.task.slots = 0
  · rw [Find.BadOf, Find.totalsOf, if_pos hk, if_pos hk]
    refine Find.trueRun_of (by exact planned) G _ o _ ok.1 b.1 (Nat.pos_of_ne_zero b.old.tries) hk (cl.agree b hk fm' long)
      (replies_true F ok.1 b fm' cl.replay hk) i (l.task.holders_subset hi) ?_
    rw [List.map_map]; exact fail.resolve_right fun u => u.2 fun _ _ s hs => by omega
  have pk : Packed.Ok l.task := ⟨ok.1, b.1, hk⟩
  rw [Find.BadOf, Find.totalsOf, if_neg hk, if_neg hk]
  by_contra hb
  have T := trueRun G _ pk _ _ _ long (cl.true F pk b fm' long) hb
  rcases fail with e | ⟨len, bad⟩
  · exact (Find.stage_of pk i _).2 hi (by rw [List.map_map]; exact e) (by rw [List.length_map]; exact T.2.1)
  · have rd := (reads_true pk b fm' cl.replay (n := 2) (by omega) (by omega) (by rw [← len]; exact List.getElem?_concat_length)).1 le_rfl
    rw [List.take_left' len] at rd
    exact bad fun g hg s hs => by rw [rd]; exact T.1 g hg s hs
end MoulinHelped.ByteBlame.Road.Empty
