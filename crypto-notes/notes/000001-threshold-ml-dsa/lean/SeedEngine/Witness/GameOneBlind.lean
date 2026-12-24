import SeedEngine.Witness.GameSmall
/-! # Control in the game: one blind for all targets

Holders 0, 1 and 2 run a batch with one open place, whose value is zero. The coordinator returns 1 to the honest holders 1 and 2.
The messages of Verdict toward the corrupt holder 0 sum to the blinded error. If all targets have one blind, this sum is also
what the test of holder 1 holds, so the coordinator takes it out of the reply, and holder 1 passes with the false value. -/
noncomputable section
namespace SeedEngine.Witness.OneBlind
open Common Finset Function Classical Setting Proof.Promise Witness.Small

/-- The program: one open place with the value zero, and no output. -/
abbrev batch : G.Program := prog {0, 1, 2} Role.opened.get none fun _ => none

/-- The profile with this one program. -/
abbrev X : G.Profile := profile fun _ => batch

/-- The MAC toward a target in the answer to a start. -/
def mac (m : Option (G.Dg × (G.H → G.Mac))) (v : Fin 4) : G.Mac := (m.map fun y => y.2 v).getD 0

/-- The message of Verdict toward a target. -/
def told : G.Sent → Fin 4 → G.Ver
  | .verdict m, w => m w
  | _, _ => 0

/-- The batch with the false reply 1. The reply to Verdict for holder 1 is the message toward it less the messages toward
holder 0. -/
def play : Prog G.Call (Call.Ans G) Unit := do
  let _ ← call (Call.fix fun _ => zero)
  let a : Option Dg ← call (Call.draw (G := G) 1)
  let b : Option Dg ← call (Call.draw (G := G) 2)
  let x : Name := ⟨false, ![default, a.getD default, b.getD default, default], default, (default, false)⟩
  let m₁ ← call (Call.start (G := G) 1 x 0)
  let m₂ ← call (Call.start (G := G) 2 x 0)
  let _ ← call (Call.join (G := G) 1 1 (mac m₂ 1) fun _ => ())
  let _ ← call (Call.join (G := G) 2 1 (mac m₁ 2) fun _ => ())
  let v₁ ← call (Call.reply (G := G) 1 1 1 ())
  let v₂ ← call (Call.reply (G := G) 2 1 1 ())
  let _ ← call (Call.verdict (G := G) 1 1 (told v₂ 1 - told v₁ 0 - told v₂ 0))
  pure ()

/-- The event: holder 1 passes, and its result shows the value 1 at the open place, whose true value is zero. -/
def attack : Prog G.Call (Call.Ans G) Prop := do
  play
  let r ← call (Call.result (G := G) 1 1)
  pure (∃ out : G.Result, r = some out ∧ out.shown () = (1 : Z))

/-! ## The variant -/
section Relabel
variable {H : Setting} [H.Chosen] {Y : H.Profile} {F : H.Dg → H.Table → H.Table} {s : H.Real} {T : Tb H}

theorem table_eq (s : H.Real) (t : H.Table) {Q : H.Program} :
    ({ s with hid := t, known := some fun _ => t } : H.Real).table Q = t := mix_self t

theorem relabel_plain {c Q} (hc : runOf s c = none) (h : Ends (engine Y c s) T Q) : Ends (relabel F Y c s) T Q := by
  simpa only [relabel, hc] using h

theorem relabel_join {i n y entry L Q} (hL : s.runs i n = .joining L) (hd : L.req.prog.dealers = ∅)
    (hy : y = ∑ j ∈ L.req.prog.targets.erase i, (F L.view.rid (s.table L.req.prog)).join L.view.rid j i)
    (h : let t := F L.view.rid (s.table L.req.prog)
      let o := sending Y L t i (entry (L.req.prog.early i (Program.held i (t.src L.view.rid))))
      Q (o.1, { s with runs := put s.runs i n (.live o.2), joined := put s.joined i n (some (L.req.prog, L.view.rid)) }) T) :
    Ends (relabel F Y (.join i n y entry) s) T Q :=
  ends_relabel (L := L) (by simp only [runOf, hL]) (ends_join hL hd (by rw [table_eq]; exact hy) (by rw [table_eq]; exact h))

theorem relabel_reply {i n e entry L m Q} (hL : s.runs i n = .live L) (hd : L.req.prog.dealers = ∅)
    (hb : ∀ c, L.req.prog.blocks c = []) (lt : L.view.len < L.req.prog.last)
    (hm : Y.read L.req.prog (L.view.len + 1) e = some m)
    (own : ∀ x, L.req.prog.when x = L.view.len + 1 → L.req.prog.owner x = some i →
      L.req.prog.keep (L.view.len + 1) m x = L.sent x)
    (test : ∀ r e, L.req.prog.test r e)
    (h : ∀ a T', T' (.chain (L.view.len + 1) L.view.now e) = some a → Grows T T' →
      let o := sending Y
        { L with view := L.view.snoc (L.req.prog.keep (L.view.len + 1) m) (a.1, L.req.prog.coins (L.view.len + 1) a.2) }
        (F L.view.rid (s.table L.req.prog)) i entry
      Q (o.1, { s with runs := put s.runs i n (.live o.2) }) T') :
    Ends (relabel F Y (.reply i n e entry) s) T Q :=
  ends_relabel (L := L) (by simp only [runOf, hL]) (ends_reply hL hd hb lt hm own test (by rw [table_eq]; exact h))

theorem relabel_verdict {i n y L Q} (hL : s.runs i n = .live L) (len : L.view.len = L.req.prog.last)
    (got : ∀ p, L.req.prog.target p = some i → (L.got p).isSome)
    (hy : ∀ c ∈ Y.rings L.req.prog, y c + L.toward Y (F L.view.rid (s.table L.req.prog)) i i c = 0)
    (h : let out := L.result (F L.view.rid (s.table L.req.prog)) i
      Q ((), { s with
        runs := put s.runs i n (.passed L.view.rid out)
        memory := update s.memory i (update (s.memory i) L.view.now out.held) }) T) :
    Ends (relabel F Y (.verdict i n y) s) T Q :=
  ends_relabel (L := L) (by simp only [runOf, hL]) (ends_verdict hL len got (by rw [table_eq]; exact hy) (by rw [table_eq]; exact h))
end Relabel

/-- The streams with one blind for all targets. -/
def flat (t : G.Table) : G.Table := { t with blind := fun n U w => t.blind n U (univ.min' ⟨w, mem_univ w⟩) }

theorem send_round {L : G.Live} (hP : L.req.prog = batch) (h : L.view.len = 0) (t j) :
    (sending X L t j ()).2 = { L with sent := L.message t j () 0 } := by
  rw [sending, if_pos (by rw [h, hP, last_eq]; exact one_pos)]

theorem send_verdict {L : G.Live} (hP : L.req.prog = batch) (h : L.view.len = 1) (t j) : sending X L t j () =
    (.verdict fun w => if j ∈ L.req.prog.preparers ∧ w ∈ L.req.prog.targets ∧ w ≠ j then L.toward X t w j else 0, L) := by
  rw [sending, if_neg (by rw [h, hP, last_eq]; exact lt_irrefl _)]

/-- The reply that is formed from the messages meets the test of holder 1. -/
theorem cancels {L₁ L₂ : G.Live} (h₁ : L₁.req.prog = batch) (h₂ : L₂.req.prog = batch) (e : L₁.view = L₂.view) (t : G.Table) :
    let u := flat (t.mix zero)
    L₂.toward X u 1 2 (.odd ()) - L₁.toward X u 0 1 (.odd ()) - L₂.toward X u 0 2 (.odd ()) + L₁.toward X u 1 1 (.odd ()) = 0 := by
  intro u
  have z : ∀ g w l, u.verdict g w s(l, 0) = 0 := fun g w l => (verdict_mix t g w l 0).trans (if_neg fun k => k.2 rfl)
  rw [(toward_eq h₁ (w := 0) (by decide) (z _ _)).1, (toward_eq h₁ (w := 1) (by decide) (z _ _)).1,
    (toward_eq h₂ (w := 0) (by decide) (z _ _)).2, (toward_eq h₂ (w := 1) (by decide) (z _ _)).2, e]
  simp only [u, flat]
  ring

theorem join_sum (t : G.Table) (rid) : (∑ j ∈ batch.targets.erase 1, (flat (t.mix zero)).join rid j 1 = (t.mix zero).join rid 2 1) ∧
    ∑ j ∈ batch.targets.erase 2, (flat (t.mix zero)).join rid j 2 = (t.mix zero).join rid 1 2 := by
  have e1 : batch.targets.erase 1 = {0, 2} := by decide
  have e2 : batch.targets.erase 2 = {0, 1} := by decide
  rw [e1, e2, sum_pair (by decide), sum_pair (by decide)]
  simp only [flat, join_mix t rid 0, ne_eq, not_true, false_and, if_false, zero_add, and_self]

theorem play_real (t : G.Table) : Runs (relabel (fun _ => flat) X) play (begin t) (fun _ => none) fun _ s _ =>
    ∃ rid out, s.runs 1 1 = .passed rid out ∧ out.shown () = (1 : Z) := by
  have own : ∀ {i : Fin 4} {m m' : G.Msg} x, batch.when x = 0 + 1 → batch.owner x = some i → m x = m' x := fun x h o =>
    nomatch (owned h o).1
  have one : 1 = batch.last := last_eq.symm
  have lt : 0 < batch.last := one ▸ one_pos
  have c : (update (update (0 : Fin 4 → ℕ) 1 ((0 : Fin 4 → ℕ) 1 + 1)) 2 (update (0 : Fin 4 → ℕ) 1 ((0 : Fin 4 → ℕ) 1 + 1) 2 + 1)) =
    ![0, 1, 1, 0] := by decide
  refine runs_call.2 (relabel_plain rfl (ends_fix ?_))
  refine runs_call.2 (relabel_plain rfl (ends_draw (by decide) rfl fun a => ?_))
  refine runs_call.2 (relabel_plain rfl (ends_draw (by decide) rfl fun b => ?_))
  dsimp only [begin]
  erw [c]
  refine runs_call.2 (relabel_plain rfl (ends_start rfl (fits (by decide) ..) fun rid T₁ k₁ _ => ?_))
  refine runs_call.2 (relabel_plain rfl (ends_start rfl (fits (by decide) ..) fun rid' T₂ k₂ g₂ => ?_))
  obtain rfl := g₂.eq k₁ k₂
  dsimp only [opening, mac, Option.map_some, Option.getD_some, Option.bind_none, Option.map_none, Option.getD_none]
  rw [if_pos (by simp), if_pos (by simp)]
  refine runs_call.2 (relabel_join rfl rfl (join_sum t rid').1.symm ?_)
  refine runs_call.2 (relabel_join rfl rfl (join_sum t rid').2.symm ?_)
  dsimp only [Real.table]
  rw [send_round rfl rfl, send_round rfl rfl]
  dsimp only
  refine runs_call.2 (relabel_reply rfl rfl (fun _ => rfl) lt rfl own
    (fun _ _ => trivial) fun d T₃ k₃ _ => ?_)
  refine runs_call.2 (relabel_reply rfl rfl (fun _ => rfl) lt rfl own
    (fun _ _ => trivial) fun d' T₄ k₄ g₄ => ?_)
  obtain rfl := g₄.eq k₃ k₄
  dsimp only [Real.table]
  rw [send_verdict rfl rfl, send_verdict rfl rfl]
  refine runs_call.2 (relabel_verdict rfl one nofun (fun c hc => ?_) ?_)
  · obtain rfl := mem_singleton.1 hc
    simp only [told, Pi.sub_apply]
    rw [if_pos (by simp), if_pos (by simp), if_pos (by simp)]
    exact cancels rfl rfl rfl t
  · refine ⟨_, _, rfl, ?_⟩
    exact replies_snoc (T := {0, 1, 2}) (ρ := .opened) (a := none) (out := fun _ => none) nofun (fun _ => batch) rid' 1 _
      (d'.1, d'.2.1) rfl

/-! ## The functionality -/

theorem run_zero (h : G.Hand) (x named r) : batch.run h x named r () = (0 : Z) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have f : batch.Formed () := trivial
    rw [Program.run.eq_2]
    dsimp only
    split_ifs
    · simp [Program.truth, Program.form, Program.linear, Program.masked]
    · exact ih

/-- All records run the one program, and all results show zero. -/
def Shows (s : G.Func) : Prop :=
  (∀ rid B, s.records rid = some B → B.req.prog = batch) ∧ ∀ i n out, s.stand i n = .passed out → out.shown () = (0 : Z)

theorem shows_move {s T c a s'} (h : Shows s) (m : Move X matching s T c a s') : Shows s' := by
  have rec' : ∀ {rid} {B' : G.Record}, B'.req.prog = batch → ∀ rid' B'', update s.records rid (some B') rid' = some B'' →
      B''.req.prog = batch := fun {rid B'} k rid' B'' e => by
    by_cases n : rid' = rid
    · subst n; rw [update_self] at e; cases e; exact k
    · rw [update_of_ne n] at e; exact h.1 _ _ e
  have st : ∀ {i n} {b : G.Stand}, (∀ out, b = .passed out → out.shown () = (0 : Z)) →
      ∀ j m out, put s.stand i n b j m = .passed out → out.shown () = (0 : Z) := fun {i n b} k j m out e => by
    rcases put_cases s.stand i n b j m with ⟨-, -, e'⟩ | ⟨-, e'⟩
    exacts [k _ (e'.symm.trans e), h.2 _ _ _ (e'.symm.trans e)]
  cases m with
  | start i x priv y rid B hx _ _ hB =>
    refine ⟨rec' ?_, st nofun⟩
    obtain rfl := Option.some.inj hx
    rcases hB with hB | ⟨-, rfl⟩
    exacts [h.1 _ B hB, rfl]
  | go => exact ⟨h.1, st nofun⟩
  | fail => exact ⟨h.1, st nofun⟩
  | name rid e B hB => exact ⟨rec' (h.1 _ B hB), h.2⟩
  | spoil rid B hB => exact ⟨rec' (h.1 _ B hB), h.2⟩
  | enter i n e offset rid r B x y u _ _ hB => exact ⟨rec' (h.1 _ B hB), st nofun⟩
  | pass i n g e got y rid r B x _ hB =>
    refine ⟨rec' (h.1 _ B hB), st fun out k => ?_⟩
    cases k
    simp only [Record.result, Record.run, h.1 _ B hB]
    exact run_zero ..
  | _ => exact h

theorem shows_step (c a s s') (h : Shows s.1) (k : Step X matching s s' c a) : Shows s'.1 := by
  have mv : ∀ {u u'}, Moves X matching u u' → Shows u.1 → Shows u'.1 := fun k => k.inv fun _ _ _ _ _ => shows_move
  cases c with
  | store => exact shows_move h k.1
  | draw => exact shows_move h k.1
  | start => obtain ⟨b, u, m, -, k, -⟩ := k; exact mv k (shows_move h m)
  | result => exact k.2 ▸ h
  | peek => exact k.2 ▸ h
  | _ => exact mv k h

theorem no_calls {α : Type} (p : Prog G.Call (Call.Ans G) α) : p.Calls (fun _ => false) 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask c k ih => exact ⟨le_rfl, ih⟩

/-- **One blind for all targets.** The environment wins: in the variant holder 1 always passes with the false value, and in each
use of the functionality it never does. -/
theorem control : Wins X matching (sharedBlind G X) attack := by
  refine wins (fun _ => good_plain (ρ := .opened) (out := fun _ => none) nofun (Subset.refl _) _ nofun) (fun _ => not_linked) ?_ (fun t => ?_) fun t => ?_
  · repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  · refine Runs.bind ((play_real t).mono fun _ s T ⟨rid, out, e, k⟩ => runs_call.2 (relabel_plain rfl (ends_result ⟨out, ?_, k⟩)))
    rw [e]; rfl
  · refine Always.bind ((always_inv (J := Shows) (fun c a s s' _ => shows_step c a s s') (no_calls play)
      ⟨fun _ _ k => (by cases k), fun _ _ _ k => (by cases k)⟩).mono
      fun _ s h => always_call.2 fun a s' k => ?_)
    rintro ⟨out, e, one⟩
    rw [k.1] at e
    have : s.1.stand 1 1 = .passed out := by
      revert e; cases s.1.stand 1 1 <;> simp [outcome]
    exact zero_ne_one ((h.2 _ _ _ this).symm.trans one)

/-- The theorem fails for this variant. -/
theorem fails : ¬ RealizesWith sharedBlind := control.not_realizes

end SeedEngine.Witness.OneBlind
