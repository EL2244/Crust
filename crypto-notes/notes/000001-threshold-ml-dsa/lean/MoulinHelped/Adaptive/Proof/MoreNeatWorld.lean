import MoulinHelped.Adaptive.Proof.MoreNeatWorldCrowd
/-! # The sessions that have passed their commit points, and the entries -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
  {cs cs₁ : List (Crowd G)} {L L₁ : Links G} {op op₁ : List (Party G × Task G × ℕ)} {a a₁ b : OnlineRun G} {c c' : ℕ}

theorem crowds_redo : crowds (redo w ω) = crowds w :=
  crowds_map (φ := redoRun w ω) rfl rfl (fun x => by unfold redoRun; split_ifs <;> rfl) fun x => by unfold redoRun; split_ifs <;> rfl
theorem crowds_without : crowds (z.without i).w = crowds z.w := crowds_map (φ := z.leave i) rfl rfl (fun _ => rfl) fun _ => rfl
theorem roster_of_tidy (fit : G.Fit) (tidy : z.Tidy) : Roster z.w := @roster_of G z.w (Bad.of z.fallen) (tidy.ok fit) tidy.tidy
theorem crowds_grow (fit : G.Fit) (tidy : z.Tidy) (tidy₁ : z₁.Tidy) (gr : z.w.Grows z₁.w) : crowds z.w <+: crowds z₁.w := by
  refine List.prefix_iff_getElem?.2 fun no lt => ?_
  obtain ⟨I, x, κ, hI, hx, kept, sid, e⟩ := @crowd_run G z.w _ no (Bad.of z.fallen) (tidy.ok fit) tidy.tidy (List.getElem?_eq_getElem lt)
  obtain ⟨c, hc, f⟩ := @Fallen.fine_of_mem (Bad.of z.fallen) G _ _ _ tidy.tidy hx
  obtain ⟨b, hb, -, -, -, -, -, -, -, same⟩ := gr.runs c x hc
  rw [same (@Fallen.idle_of_kept (Bad.of z.fallen) G _ _ _ _ f (by rw [kept]; rfl))] at hb
  have hI₁ : z₁.w.committed[no]? = some I := by
    obtain ⟨m, e⟩ := gr.passed
    rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hI).1, hI]
  rw [e]
  exact @crowd_of_run G z₁.w x κ no I (Bad.of z₁.fallen) (tidy₁.ok fit) tidy₁.tidy hI₁ (List.mem_of_getElem? hb) kept sid
theorem Came.grows {no : ℕ} (h : Came w no i) (gr : w.Grows w₁) : Came w₁ no i := by
  obtain ⟨I, hI, a, ha, seat, sid, kept⟩ := h
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  obtain ⟨b, hb, party, task, past, -, -, -, res, -⟩ := gr.runs c a hc
  have ne : a.transcript.past ≠ [] := fun e => by simp [Transcript.sid, e] at sid
  refine ⟨I, ?_, b, List.mem_of_getElem? hb, party.trans seat, (Fallen.sid_of_suffix task past ne).trans sid, by rw [res kept]; exact kept⟩
  obtain ⟨m, e⟩ := gr.passed
  rw [← e, Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hI).1]; exact hI
theorem came_without {no : ℕ} {k : Party G} : Came (z.without i).w no k ↔ Came z.w no k := by
  simp only [Came, without_runs, List.mem_map]
  exact exists_congr fun I => and_congr Iff.rfl
    ⟨fun ⟨_, ⟨a, ha, rfl⟩, e⟩ => ⟨a, ha, e⟩, fun ⟨a, ha, e⟩ => ⟨_, ⟨a, ha, rfl⟩, e⟩⟩
theorem roster_without (h : Roster z.w) : Roster (z.without i).w := by
  have told : Told (z.without i).w = Told z.w := by
    funext no τ
    simp only [Told, without_runs, List.mem_map]
    exact propext (exists_congr fun I => and_congr Iff.rfl
      ⟨fun ⟨_, ⟨a, ha, rfl⟩, e⟩ => ⟨a, ha, e⟩, fun ⟨a, ha, e⟩ => ⟨_, ⟨a, ha, rfl⟩, e⟩⟩)
  refine ⟨?_, ?_⟩ <;> rw [crowds_without]
  · rw [told]; exact h.one
  · exact h.apart
/-- The entry e comes from a pass in the move from z to z₁. -/
structure Enters (z z₁ : Stand G) (e : Entry G) (C : Crowd G) : Prop where
  crowd : (crowds z₁.w)[e.runNo]? = some C
  under : C.Under e.transcript ∧ C.at e.transcript = 0
  told : e.revealed = C.told
  seat : e.party ∈ C.t.parties ∪ C.t.receivers ∧ e.party ∉ z.fallen
  came : Came z₁.w e.runNo e.party ∧ ¬ Came z.w e.runNo e.party
  word : C.t matches .batch .. → (e.transcript.reply 4).word = (C.base.reply 4).word
section
variable {x : PrepRun G} {κ : PrepResult G} {r : Broadcast G} {p : Private G} {n₀ : Notes G}
theorem reply_run [Bad] {q} (ha : w.runs[c]? = some x) (h : w.hears c r p = some (.inr q)) : ∃ (w₀ : World G) (n₀ : Notes G) (v : ℕ → Pair), w₀.runs = w.runs ∧ w₀.committed = w.committed ∧
    ((answer Task.plan (givenAt ω F D) (.reply c r p) w).run s).run n = ((w₀.settle (givenAt ω F D) c (heard x r p v) q).run s).run n₀ := by
  have one (d : Transcript G) : ∃ (w₀ : World G) (n₀ : Notes G), w₀.runs = w.runs ∧ w₀.committed = w.committed ∧
      ((w.drawn (givenAt ω F D) d).run s).run n = pure ((w₀, s), n₀) := by
    unfold World.drawn
    cases d.sid with
    | none => exact ⟨w, n, rfl, rfl, rfl⟩
    | some I =>
      dsimp only
      split_ifs
      exacts [⟨w, n, rfl, rfl, rfl⟩,
        ⟨{ w with tables := (I, (ω n.coins.length).T) :: w.tables }, { n with coins := n.coins ++ [ω n.coins.length] }, rfl, rfl, rfl⟩]
  have two (w₀ : World G) (n₀ : Notes G) : ∃ v,
      ((if Draws x then (givenAt ω F D).dither w₀ (took x r) else pure x.own.2).run s).run n₀ = pure ((v, s), n₀) := by
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨w₀, n₀, rn, cm, e₁⟩ := one ⟨x.transcript.task, r :: x.transcript.past⟩
  obtain ⟨v, e₂⟩ := two w₀ n₀
  refine ⟨w₀, n₀, v, rn, cm, ?_⟩
  simp only [answer_reply _ _ _ ha h, StateT.run_bind, e₁, e₂, pure_bind]
theorem goes_commit [Bad] {J : SessionId G} {out} (sid : x.transcript.sid = some J)
    (go : Goes (box G g) (((w.commit (givenAt ω F D) x κ).run s).run n) l τ (((out, w₁), s₁), n₁) l₁) :
    w₁.runs = w.runs ∧ J ∈ w₁.committed.map (·.1) ∧ ∃ o n₂ l₂ τ₂,
      Goes (box G g) (@State.enter (Bad.of F) G _ _ (Sim.hooksAt D) { w₁.entryAt J x κ with out := o } s n₂) l₂ τ₂ ((out, s₁), n₁) l₁ := by
  rw [pass_eq _ _ sid, World.firstAt] at go
  split_ifs at go with old
  · rw [pure_bind] at go
    obtain ⟨⟨⟨r', s'⟩, n'⟩, go', e⟩ := goes_map.1 (show Goes (box G g) ((fun y : (Response G × State G) × Notes G => (((y.1.1, w), y.1.2), y.2)) <$>
      (givenAt ω F D).enter (w.entryAt J x κ) s n) l τ _ l₁ from by simp only [StateT.run_map] at go; exact go)
    cases e
    obtain ⟨y, hy, e⟩ := List.lookup_isSome_iff.1 old
    exact ⟨rfl, List.mem_map.2 ⟨y, hy, (beq_iff_eq.1 e).symm⟩, _, _, _, _, go'⟩
  · rw [bind_map_left, StateT.run_bind, StateT.run_bind, goes_bind] at go
    obtain ⟨τ₁, τ₂, ⟨⟨v, s₂⟩, n₂⟩, l₂, -, g₁, g₂⟩ := go
    obtain rfl : s₂ = s := by
      change Goes _ (Option.elim _ _ _) _ _ _ _ at g₁
      cases e : (w.index x.transcript).bind fun k => n.coins[k]?.map (k, ·) <;> rw [e] at g₁
      · cases (goes_pure.1 g₁).2.1; rfl
      · obtain ⟨_, -, e⟩ := goes_map.1 g₁
        cases e; rfl
    obtain ⟨⟨⟨r', s'⟩, n'⟩, go', e⟩ := goes_map.1 (show Goes (box G g) ((fun y : (Response G × State G) × Notes G =>
        (((y.1.1, ({ w with committed := w.committed ++ [(J, v)] } : World G)), y.1.2), y.2)) <$>
      (givenAt ω F D).enter (World.entryAt { w with committed := w.committed ++ [(J, v)] } J x κ) s₂ n₂) l₂ τ₂ _ l₁ from by
        simp only [StateT.run_map] at g₂; exact g₂)
    cases e
    exact ⟨rfl, by simp, _, _, _, _, go'⟩
theorem enters_pass {J : SessionId G} {v o} (fit : G.Fit) (tidy : z.Tidy) (st : z.Steps z₁) (ha : z.w.runs[c]? = some x) (wait : x.wait ≠ none)
    (runs : z₁.w.runs = z.w.runs.set c { @heard (Bad.of z.fallen) G x r p v with result := some κ })
    (sid : Transcript.sid ⟨x.transcript.task, r :: x.transcript.past⟩ = some J) (mem : J ∈ z₁.w.committed.map (·.1)) :
    ∃ C, Enters z z₁ { @World.entryAt (Bad.of z.fallen) G z₁.w J { @heard (Bad.of z.fallen) G x r p v with result := some κ } κ with out := o } C := by
  have tidy₁ := tidy.step st
  have gr := tidy.grows st
  generalize hb : ({ @heard (Bad.of z.fallen) G x r p v with result := some κ } : PrepRun G) = b at runs
  have dg : b.transcript = ⟨x.transcript.task, r :: x.transcript.past⟩ := by rw [← hb]; rfl
  have seat : b.party = x.party := by rw [← hb]; rfl
  have kept : b.result = some κ := by rw [← hb]
  have mb : b ∈ z₁.w.runs := runs ▸ List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1)
  rw [← dg] at sid
  obtain ⟨u, at'⟩ : ∃ u, z₁.w.committed[(z₁.w.committed.map (·.1)).idxOf J]? = some (J, u) := by
    have lt := List.idxOf_lt_length_of_mem mem
    have e := List.getElem_idxOf lt
    rw [List.getElem_map] at e
    rw [List.length_map] at lt
    exact ⟨_, by rw [List.getElem?_eq_getElem lt]; exact congrArg some (Prod.ext e rfl)⟩
  have stand : x.party ∉ z.fallen := fun h => wait (tidy.idle x (List.mem_of_getElem? ha) (by rwa [corrupt_of]))
  have old : ¬ Came z.w ((z₁.w.committed.map (·.1)).idxOf J) b.party := by
    rintro ⟨I, hI, a, ma, pa, sa, ka⟩
    obtain ⟨m, e⟩ := gr.passed
    have : z₁.w.committed[(z₁.w.committed.map (·.1)).idxOf J]? = some I := by
      conv_lhs => enter [1]; rw [← e]
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hI).1]; exact hI
    cases at'.symm.trans this
    have long := (@passed_long G z₁.w b κ (Bad.of z₁.fallen) (tidy₁.ok fit) tidy₁.tidy mb kept).2.1
    let _ := Bad.of z.fallen
    have ne : x.transcript.past ≠ [] := fun e => by rw [dg, e] at long; simp at long
    have sx : x.transcript.sid = some J := (Fallen.sid_of_suffix (d := x.transcript) (d' := b.transcript) (by rw [dg]) (by rw [dg]; exact List.suffix_cons _ _) ne).symm.trans sid
    obtain rfl := named_unique tidy.tidy.named ma (List.mem_of_getElem? ha) (pa.trans seat) (by rw [sa]; rfl) (sa.trans sx.symm)
    exact wait (Fallen.idle_of_kept (tidy.tidy.runs c a ha) ka)
  let _ := Bad.of z₁.fallen
  have hG := tidy₁.ok fit
  obtain ⟨r', e, -, four⟩ := after_base (no := (z₁.w.committed.map (·.1)).idxOf J) hG tidy₁.tidy mb kept
  have t : (crowdBy ((z₁.w.committed.map (·.1)).idxOf J) b).t = b.transcript.task.afterCommit := Transcript.after_t _
  have told : (crowdBy ((z₁.w.committed.map (·.1)).idxOf J) b).told = κ.revealed := by rw [crowdBy, kept]; rfl
  have got := crowd_of_run hG tidy₁.tidy at' mb kept sid
  have keeper := tidy₁.tidy.keeper hG mb kept
  generalize crowdBy ((z₁.w.committed.map (·.1)).idxOf J) b = C at e four t told got
  refine ⟨C, got, ?_, told.symm, ⟨?_, fun h => stand (seat ▸ (h : b.party ∈ z.fallen))⟩, ⟨⟨_, at', b, mb, rfl, sid, by rw [kept]; rfl⟩, old⟩, fun batch => ?_⟩
  · show C.Under b.transcript.afterCommit ∧ C.at b.transcript.afterCommit = 0
    rw [e]
    exact ⟨⟨le_rfl, (Transcript.upto_next le_rfl).trans (Transcript.upto_self le_rfl)⟩, Nat.sub_self _⟩
  · show b.party ∈ _
    rwa [t, Task.after_old, Task.after_new]
  · show (b.transcript.afterCommit.reply 4).word = _
    have l := four (by
      rw [← Task.after_new, ← t]
      generalize C.t = t' at batch
      cases t' <;> first | rfl | cases batch)
    rw [e, ← (Transcript.pre_cons C.base r').reply (k := 4) (by omega)]
end
/-- A move before the commit point changes the state before it, and makes one entry at most. -/
theorem world_form {x : Move G} {r : x.Reply} (fit : G.Fit) (tidy : z.Tidy) (early : ∀ y, x ≠ .online y)
    (go : Goes (box G g) (moveAt ω D x z n) l τ ((r, z₁), n₁) l₁) : z₁ = { z with w := z₁.w } ∨ ∃ e C n₂ l₂ τ₂ r₂ s₁, Enters z z₁ e C ∧
      Goes (box G g) (@State.enter (Bad.of z.fallen) G _ _ (Sim.hooksAt D) e z.s n₂) l₂ τ₂ ((r₂, s₁), n₁) l₁ ∧ z₁ = { z with w := z₁.w, s := s₁ } := by
  have st := go.steps
  let _ := Bad.of z.fallen
  cases x with
  | online y => exact absurd rfl (early y)
  | look => cases (goes_pure.1 go).2.1; exact .inl rfl
  | start i t =>
    simp only [moveAt, Stand.move, begin_eq] at go
    cases (goes_pure.1 go).2.1; exact .inl rfl
  | abort c =>
    simp only [moveAt, Stand.move, host, answer_stop] at go
    cases (goes_pure.1 go).2.1; exact .inl rfl
  | reply c r' p =>
    rcases hy : z.w.hears c r' (z.names c p) with _ | y | q
    · simp only [moveAt, Stand.move, host, answer_reply_none _ _ _ hy] at go
      cases (goes_pure.1 go).2.1; exact .inl rfl
    · obtain ⟨a, ha⟩ := hears_inl hy
      simp only [moveAt, Stand.move, host, answer_reply_word _ _ _ ha hy] at go
      cases (goes_pure.1 go).2.1; exact .inl rfl
    obtain ⟨a, ha, take, -⟩ := hears_inr.1 hy
    obtain ⟨k, -, -, hk, -⟩ := take_inr.1 take
    obtain ⟨w₀, n₀, v, rn, cm, e⟩ := reply_run (ω := ω) (F := z.fallen) (D := D) (s := z.s) (n := n) ha hy
    simp only [moveAt, Stand.move, host, StateT.run_map, Functor.map_map] at go
    rw [e, goes_map] at go
    obtain ⟨⟨⟨⟨out, w₁⟩, s₁⟩, n₂⟩, go, e⟩ := go
    cases e
    cases q with
    | ask y => exact y.elim
    | send o k => cases (goes_pure.1 go).2.1; exact .inl rfl
    | fail => cases (goes_pure.1 go).2.1; exact .inl rfl
    | done κ =>
      obtain ⟨J, sid⟩ : ∃ J, Transcript.sid ⟨a.transcript.task, r' :: a.transcript.past⟩ = some J :=
        Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 (List.cons_ne_nil _ _))
      rw [settle_done] at go
      obtain ⟨runs, mem, o, n₃, l₂, τ₂, go'⟩ := goes_commit (J := J) sid go
      obtain ⟨C, en⟩ := enters_pass (o := o) fit tidy st ha (by rw [hk]; nofun) (runs.trans (by rw [← rn])) sid mem
      exact .inr ⟨_, C, n₃, l₂, τ₂, _, s₁, en, go', rfl⟩
end MoulinHelped.Adaptive.More
