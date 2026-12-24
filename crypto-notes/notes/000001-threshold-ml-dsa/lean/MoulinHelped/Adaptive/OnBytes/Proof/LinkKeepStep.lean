-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepStep`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPut
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l l₀ : Link G} {r : Broadcast G} {p : Private G} {c : ℕ}

def plus (σ : Mach G) (l : Link G) (r : Broadcast G) : Mach G := (σ.1, { σ.2 with seen := (if l.n = 1 then
  ((l.task.partyList ++ l.task.receiverList).filterMap (r.nonces · |>.getRight?)).take 256 else []) ++ σ.2.seen })
theorem plus_marked (σ : Mach G) (l : Link G) (m r) : plus σ l (marked m r) = plus σ l r := by cases m <;> rfl
theorem still_plus (i : Inv k g s σ) : Still k g s σ (plus σ l r) := by
  have h : Grows s σ s (plus σ l r) := grows_aside s rfl (fun _ m => m) (List.subset_append_right ..) (fun _ m => m) (fun _ m => m)
    List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl (fun _ m => m) fun _ m => m
  exact still_of i h rfl rfl rfl (i.1.grow h i.1.calm)
variable (k g s σ) in
structure Primed (c : ℕ) (l₀ l : Link G) (r : Broadcast G) (p : Private G) : Prop where
  inv : Inv k g s σ
  old : Rides g s σ l₀ ∧ l₀.isOpen
  slot : s.links[c]? = some { l₀ with isOpen := false }
  same : stat l = stat l₀ ∧ l.runBelow = l₀.runBelow ∧ l.attempts = l₀.attempts ∧ l.start = l₀.start ∧ l.live = l₀.live ∧ l.n = l₀.n + 1
  short : l.fast = l₀.fast
  chain : ∀ d : Transcript G, l₀.n = 0 ∧ d.past = [] ∨ Digests g s σ l₀ d → Digests g s σ l ⟨l₀.task, r :: d.past⟩
  first : l₀.n = 0 → Ready g s σ l r ∧ (∀ y ∈ σ.2.firsts, y.1 ≠ l.first) ∧ ∀ j i, r.nonces j = .inl i → i < (wd σ).runs.length
  later : 1 ≤ l₀.n → l.sid = l₀.sid ∧ l.keys = l₀.keys ∧ l.runs = l₀.runs ∧ l.apart = l₀.apart
  nu : (l.n ≠ 2 → l.ditherSalt = l₀.ditherSalt) ∧ (l.n = 2 → l.seeds ≠ [] → l.ditherSalt ≠ []) ∧ (l.n = 3 → l.audited = r.audited)
  cut : ∃ common private' x bad s₀ u m, l₀.cut common private' = some x ∧ Checked σ l₀ x bad ∧ r = marked m (l.common x s₀ u common) ∧
    p = ⟨fun _ => none, l.received x, bad⟩
  lost : l₀.n = 0 → (∀ j ∈ others l, j ∈ fl σ → KeysLost s σ l j) ∧ ∀ j ∈ l.apart, j ∈ fl σ ∨ l.task matches .keygen _
  past : l.past = r :: l₀.past
  fell : l.fallen = fl σ
  rid : l.rid = if l₀.n = 0 then (⟨l₀.task, [r]⟩ : Transcript G).sid else l₀.rid
  wide : if l.n = 23 ∧ l.task matches .keygen _ then ∃ x, l.wide = some x ∧ σ.2.Unused x ∧ (∀ o ∈ origins s, x ∉ o.seeds) ∧
    (sh σ).namesOf[x]? = some (some (k.host l.party)) else l.wide = l₀.wide
namespace Primed
variable (P : Primed k g s σ c l₀ l r p)
include P
theorem t_eq : l.task = l₀.task := congrArg (·.task) P.same.1
theorem seat_eq : l.party = l₀.party := congrArg (·.party) P.same.1
theorem first_eq : l.first = l₀.first := congrArg (·.first) P.same.1
theorem standing : l₀.party ∉ fl σ := (P.old.1.1 P.old.2).2.2
theorem origin : stat (back l₀) ∈ origins s := List.mem_map.2 ⟨_, List.mem_of_getElem? P.slot, rfl⟩
theorem here {e} (h : l₀.runBelow = .inl e) : orig l₀ = l₀.task := by have R := P.old.1.2; rw [h] at R; exact R.2.1.2
theorem made {e} (h : l₀.runBelow = .inl e) : Made k s σ (stat l₀) := back_eq (P.here h) ▸ (P.inv.1.made _ P.origin).1
theorem snap (u : Snap σ l₀) (n : 1 ≤ l₀.n) : Snap σ l := by
  obtain ⟨y, m, a1, a2, a3, a4, a5, a6, a7⟩ := u; obtain ⟨b1, b2, b3, b4⟩ := P.later n
  exact ⟨y, m, a1.trans P.first_eq.symm, a2.trans (congrArg (fun x : Link G => ({ x with task := y.2.2.task } : Link G)) P.same.1.symm),
    a3.trans b1.symm, a4.trans b2.symm, a5.trans b3.symm, a6.trans b4.symm, by unfold Turn; rw [P.t_eq, P.seat_eq, P.same.2.1]; exact a7⟩
theorem agreed (u : ∀ j ∈ others l₀, j ∉ fl σ → Mate σ l₀ j) (n : 1 ≤ l₀.n) : Agreed σ l := fun j m c => by
  obtain ⟨b1, b2, -⟩ := P.later n
  obtain ⟨y, my, a1, a2, a3⟩ := u j (by simpa only [others, Link.others, P.t_eq, P.seat_eq] using m) c
  exact ⟨y, my, a1, a2.trans b1.symm, by simpa only [pairOf, b2, P.seat_eq] using a3⟩
theorem owned (y : Bytes) (o e : MoulinMajority.Vals) : Primed k g s σ c l₀ { l with ctx := y, owed := o, extra := e } r p :=
  ⟨P.inv, P.old, P.slot, P.same, P.short, P.chain, fun n => let ⟨⟨a, b, c, d, e⟩, u⟩ := P.first n; ⟨⟨a, b, c, d, e⟩, u⟩, P.later, P.nu, P.cut, P.lost,
    P.past, P.fell, P.rid, P.wide⟩
theorem logged (fa : Facts) (ok : k.Ok) (x : ¬ Excused σ) {H O Q β : Type} {R : Q → Type} (a : Run G H O Q R β) {tidy}
    (u : Snap σ l₀) (d : Digests g s σ l₀ a.transcript) (e : a.party = l₀.party) (sp : ∀ y ∈ a.log.head?, Shaped l₀.task l₀.party tidy l₀.fields y.1) :
    letI := Bad.of (fl σ); Logged a (tagsAt σ a.transcript) (Mate σ l₀) r p := by
  obtain ⟨common, private', y, bad, s₀, v, m, c1, c2, rfl, rfl⟩ := P.cut
  have := fa.logs G k g s σ ok P.inv.1 x H O Q β R a l₀ l common private' y bad tidy v u d e c1 c2 (P.old.1.1 P.old.2).1
    (P.inv.1.brief { l₀ with isOpen := false } (List.mem_of_getElem? P.slot)) sp P.t_eq P.seat_eq P.standing
  unfold Logged at this ⊢; rw [marked_list]; exact this
end Primed
theorem chain_len {t p nb rid y n tr st past} (c : Chain g s σ t p nb rid y n tr st past) :
    past.length = (if tr = 0 then n else n + 1) ∧ st ≤ n := by
  induction c with
  | base => simp
  | pass _ hk _ ih => exact ⟨after_length hk ih.1, Nat.zero_le _⟩
  | view _ _ _ _ _ _ _ _ _ _ _ ih => rw [List.length_cons, ih.1]; split_ifs <;> omega
  | wave ts msg _ _ _ c _ _ _ ih => rw [List.length_cons, ih.1, if_pos rfl, if_neg (mt List.length_eq_zero_iff.1 c)]; omega
theorem digest_len {d} (h : Digests g s σ l d) : d.past.length = (if l.attempts = 0 then l.n else l.n + 1) ∧ l.start ≤ l.n :=
  let ⟨_, c⟩ := h.2.2; chain_len c
theorem Logged.imp [Bad] {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {tags ok ok'} (h : Logged a tags ok r p)
    (u : ∀ y ∈ a.log.head?, ∀ j ∈ y.1.echo.erase a.party, j ∉ G.corrupt → ok j → ok' j) : Logged a tags ok' r p :=
  fun y m j n b c => ⟨u y m j n c (h y m j n b c).1, (h y m j n b c).2⟩
theorem fails_iff [Bad] {H O Q β : Type} {R : Q → Type} (a : Run G H O Q R β) (s : Bool) (j : Party G) : (j ∈ p.spoiled ∨ j ∉ G.corrupt ∧ (False ∨
    ∀ τ ∈ univ.toList.flatMap fun j => ([(j, a.transcript, fun _ => r.list j), (j, a.transcript, fun _ => p.received false j)] : List (Tag G)),
      ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = (if s then p.received false else r.list) j))) ↔ j ∈ p.spoiled := by
  refine or_iff_left fun ⟨_, h⟩ => ?_
  cases s
  · exact h.resolve_left id (j, a.transcript, fun _ => r.list j) (List.mem_flatMap.2 ⟨j, by simp, by simp⟩) ⟨rfl, rfl, rfl⟩
  · exact h.resolve_left id (j, a.transcript, fun _ => p.received false j) (List.mem_flatMap.2 ⟨j, by simp, by simp⟩) ⟨rfl, rfl, rfl⟩
theorem heard_open [Bad] {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {m b f} (w : a.wait = some f) (h : a.log.head? = some (m, b)) :
    (m.echo = ∅ → m.lists = false → ∃ y, a.heard r p = some (.inr y)) ∧ ∀ q, a.heard r p = some (.inr q) →
      q = f r (if m.spread then p.received false else r.list) ∧ ∀ j ∈ m.echo.erase a.party, j ∉ p.spoiled := by
  simp only [Run.heard, Run.take, w, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, fails_iff]
  refine ⟨fun e e' => by simp only [e, e', Bool.false_eq_true, false_and, if_false, erase_empty, filter_empty, min_empty]; exact ⟨_, rfl⟩, fun q u => ?_⟩
  split_ifs at u <;>
  · rcases e : ((m.echo.erase a.party).filter (· ∈ p.spoiled)).min with _ | j
    · have e' := Finset.min_eq_top.1 e
      refine ⟨?_, fun j mj n => by simpa [e'] using mem_filter.2 (show j ∈ _ ∧ j ∈ p.spoiled from ⟨mj, n⟩)⟩
      simp_all [Option.elim]
    · simp_all [Option.elim]
theorem echo_sub {O : Type} {tidy} {F} {m : Outgoing G O} (h : Shaped l.task l.party tidy F m) (F2 : F = l.task.rounds.getD 2 []) (ok : l.task.Ok) :
    ∀ j, (j ∈ m.echo.erase l.party → j ∈ others l) ∧ (¬ Leaver l.task l.party → j ∈ others l → j ∈ m.echo.erase l.party) := by
  obtain ⟨f, e, u⟩ := dealt_echo (t := l.task)
  rw [Shaped, F2, e] at h
  have : f.senders l.task ⊆ l.task.partyList ++ l.task.receiverList := by
    revert e; rcases l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp [Task.rounds, Field.Tags] <;> rintro rfl <;> simp [Field.senders]
  intro j; rw [h.1, echoOf, others, Link.others, (all_nodup ok).mem_erase_iff]
  split_ifs with c
  · simp [c]
  · rw [mem_erase, List.mem_toFinset]; exact ⟨fun v => ⟨v.1, this v.2⟩, fun _ v => ⟨v.1, u j v.2⟩⟩
theorem knows (u : Snap σ l) {e} (e1 : e = l.first) {nu} (n : nu = (σ.2.seconds.lookup e).elim [] (·.ditherSalt)) {e'} (h : l.runBelow = .inl e') :
    σ.2.Knows e { l with ditherSalt := nu } := by
  obtain ⟨y, m, a1, a2, a3, -, a5, -, a7⟩ := u
  exact ⟨⟨y, m, a1.trans e1.symm, congrArg (·.party) a2, (a7.left h).symm, a3, a5, congrArg (·.seeds) a2⟩, n⟩
theorem Primed.calm (fa : Facts) (ok : k.Ok) (x : ¬ Excused σ) (P : Primed k g s σ c l₀ l r p) (y : Response G) :
    σ.2.Places σ.1.1 (sh σ) (.step l r p) y ∧ σ.2.Steps σ.1.1 (.step l r p) := by
  obtain ⟨-, e1, e2, e3, e4, e5⟩ := P.same
  have R := P.old.1.2; have W := P.wide
  letI := Bad.of (fl σ)
  simp only [Watch.Places, Watch.Steps, e1]
  rcases e : l₀.runBelow with e' | e' <;> rw [e] at R <;> dsimp only [Sum.elim] at R ⊢
  · have M := P.made e
    obtain ⟨rfl, -, R⟩ := R
    obtain ⟨a, ma, ⟨w1, w2, w3, w4, w5, m, f, w6, w7, -, w8⟩, b1, b2, b3, b4, b5, b6, b7, b8⟩ := R P.old.2
    obtain ⟨⟨-, sp, ls, -⟩, nx⟩ := w8
    have fe : l₀.fields = l₀.task.rounds.getD a.transcript.past.length [] := by rw [Link.fields, if_pos w4, w3]
    obtain ⟨h1, h2⟩ := heard_open (r := r) (p := p) w6 w7
    refine ⟨?_, a, ma, by simp [w6], w2.trans P.seat_eq.symm, w1.trans P.t_eq.symm, P.t_eq ▸ M.ok, by omega, fun n => h1 ?_ (ls (by omega)),
      ?_, fun n => ?_, fun _ => ?_, ?_, fun mk κ h => ?_⟩
    · refine ⟨?_, nofun⟩
      rintro _ ⟨⟩
      refine ⟨fun n => P.first_eq ▸ fa.freshly G k g s σ ok P.inv.1 x l r (P.first (by omega)).1 (P.first (by omega)).2.1
        (P.seat_eq ▸ P.standing) (P.lost (by omega)).1, fun n => ?_, P.seat_eq ▸ P.standing, fun x' mx => ?_⟩
      · have := Option.not_isSome_iff_eq_none.1 (mt b6.1 (by omega))
        exact ⟨knows (P.snap (b3 (by omega)).1 (by omega)) P.first_eq.symm (by rw [this]; rfl) (e1.trans e), this, P.nu.2.1 n⟩
      · split_ifs at W with u
        swap; · rw [W, b7] at mx; cases mx
        obtain ⟨x₀, ex, un, -⟩ := W
        rw [ex] at mx; cases mx
        obtain ⟨y, my, a1, a2, -⟩ := (b3 (by omega)).1
        refine ⟨un, b8.1, ⟨y, my, a1, (congrArg (·.party) a2).trans P.seat_eq.symm⟩, fun a' ma' κ h o => ?_⟩
        cases ma.symm.trans ma'
        have := nx r (if m.spread then p.received false else r.list); rw [← (h2 _ h).1] at this
        exact w2 ▸ (this.2.1 o).2 (P.t_eq ▸ u.2)
    · have : (l₀.task.rounds.getD a.transcript.past.length []).find? Field.Tags = none := by
        obtain e | e : a.transcript.past.length = 0 ∨ a.transcript.past.length = 1 := by omega
        all_goals rw [e]; rcases l₀.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl
      rwa [Shaped, this] at sp
    · rcases Nat.eq_zero_or_pos l₀.n with n | n
      · intro y' my j mj; rw [w7] at my; cases my
        have : (l₀.task.rounds.getD a.transcript.past.length []).find? Field.Tags = none := by rw [w3, n]; rcases l₀.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl
        rw [Shaped, this] at sp; simp [sp] at mj
      · have := P.logged fa ok x a (b3 n).1 (b3 n).2 w2 fun y my => by rw [w7] at my; cases my; exact fe ▸ sp
        rw [tagsAt, if_pos (by rw [w1, w3]; exact b1)] at this
        refine Logged.imp this fun y' my j mj cj u n3 => ?_
        rw [w7] at my; cases my
        obtain ⟨v1, v2⟩ := fa.unnamed G k g s σ ok P.inv.1 x l₀ j (b3 n).1
          ((echo_sub sp (by rw [w3, show l₀.n = 2 by omega]) M.ok j).1 (w2 ▸ mj)) (corrupt_of (fl σ) ▸ cj) P.standing u
        exact ⟨v1, w2 ▸ v2 a ma⟩
    · obtain ⟨u1, -, u3⟩ := P.first (by omega)
      exact ⟨by rw [w2, ← P.seat_eq, ← P.first_eq]; exact u1.own, u3, (P.lost (by omega)).2, fun j mj cj => ((P.lost (by omega)).1 j mj cj).2.1⟩
    · have M' : Made k s σ (stat l) := P.same.1 ▸ M
      rw [w2, ← P.seat_eq]; exact M'.seeds.2.2
    · split_ifs at W with u
      · obtain ⟨x₀, ex, -⟩ := W; exact iff_of_true (by rw [ex]; rfl) u
      · exact iff_of_false (by rw [W, b7]; nofun) u
    · have := nx r (if m.spread then p.received false else r.list); rw [← (h2 _ h).1] at this
      rw [P.t_eq] at mk; have n := this.1; revert mk n; rw [List.length_cons, w3, ← e5]
      cases l₀.task <;> simp [passAt]
  · obtain ⟨a, ma, b1, b2, b3, b4, b5, b6, b7, bp, b8⟩ := R
    have b9 := b8 P.old.2
    rw [P.short]; split_ifs at b9 ⊢ with sh
    · have n0 := b3.2.1.1
      have tr : l.attempts ≠ 0 := fun u => by have := b3.2.1.2; simp [sh, kindOf, ← e2, u] at this
      obtain ⟨u1, u2⟩ := fa.padsCalm G k g s σ ok P.inv.1 x l _ (P.snap b2 n0) (P.chain a.transcript (.inr b3)) (P.agreed b4 n0) tr (P.t_eq ▸ b5.2)
        (P.seat_eq ▸ P.standing) P.fell
      have bp' : l₀.past = a.transcript.past := by rwa [if_neg (by rw [← e2]; exact tr)] at bp
      have sg : l.party ∈ l.task.signers := by rw [P.t_eq, P.seat_eq]; exact b9.2
      exact ⟨⟨nofun, fun _ _ => ⟨fun _ => u1, fun j mj => (u1 sg).2.2.2.2.1 j (by have := mem_of_mem_erase mj; rw [P.fell] at this; exact this)⟩⟩, sg, a, ma, b1.trans P.seat_eq.symm, b3.1.trans P.t_eq.symm,
        P.past.trans (congrArg _ bp'), P.fell, fun _ => by rw [P.t_eq]; exact u2⟩
    obtain ⟨m, f, live, w1, w2, -, w4, w5⟩ := b9
    refine ⟨⟨nofun, fun _ u => absurd u sh⟩, fun a' ma' => ?_⟩
    obtain rfl : a = a' := Option.some.inj (ma.symm.trans ma')
    obtain ⟨len, -⟩ := digest_len b3
    have := P.logged fa ok x a b2 b3 b1 fun y my => by
      rw [w2] at my; cases my
      have := w5.1 l₀.taken; rw [w4] at this
      rwa [fields_eq, show l₀.n = if l₀.attempts = 0 then a.transcript.past.length else a.transcript.past.length - 1 by split_ifs at len ⊢ <;> omega]
    rw [tagsAt, if_neg (by rw [b3.1]; have := b5.1; split_ifs at len <;> omega)] at this
    exact Logged.imp this fun _ _ _ _ _ _ => trivial
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
