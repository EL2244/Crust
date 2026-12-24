import SeedEngine.Witness.GameSmall
/-! # Control in the game: the test on addresses

A first batch gives out two wires, with the values 0 and 1 and with unlike addresses. The program of a second batch names the
address of the first wire and gives out the wire that it carries. The request lists the other wire as its source. With no test on
addresses both batches pass, and the second one gives out the value 1. -/
noncomputable section
namespace SeedEngine.Witness.Address
open Common Finset Function Classical Setting Proof.Promise Witness.Small
open scoped ENNReal

/-- The outputs of the first batch: the constants 0 and 1, with their index as the local part of the address. -/
def made (o : Bool) : Option (G.Output res) := some ⟨wire 0 false fun _ => if o then 1 else 0, some o, univ⟩

/-- The outputs of the second batch: the carried wire. -/
def passed (_ : Bool) : Option (G.Output res) := some ⟨wire 0 true 0, none, univ⟩

/-- The address of the first wire of the batch with this name. -/
def place (rid : Dg) : G.Address := ⟨rid, false, (), univ⟩

/-- The two programs. -/
def P (x : Name) : G.Program :=
  if x.choice then prog {0, 1, 2} Role.idle.get (some (place x.item)) passed else prog {0, 1, 2} Role.idle.get none made

/-- The messages of Verdict in an answer. -/
def toward : G.Sent → Fin 4 → G.Ver
  | .verdict m => m
  | _ => 0

/-- Join, the round and Verdict for run number `n` of holders 1 and 2, with an honest coordinator. It returns the result of
holder 1. -/
def finish (n : ℕ) (y₁ y₂ : G.Mac) : Prog G.Call (Call.Ans G) (Option G.Result) := do
  let _ ← call (Call.join (G := G) 1 n y₁ fun _ => ())
  let _ ← call (Call.join (G := G) 2 n y₂ fun _ => ())
  let v₁ : G.Sent ← call (Call.reply (G := G) 1 n 0 ())
  let v₂ : G.Sent ← call (Call.reply (G := G) 2 n 0 ())
  let _ ← call (Call.verdict (G := G) 1 n (toward v₂ 1))
  let _ ← call (Call.verdict (G := G) 2 n (toward v₁ 2))
  call (Call.result (G := G) 1 n)

/-- One batch. It returns the name and the result of holder 1. -/
def batch (n : ℕ) (name : (Fin 4 → Dg) → Name) : Prog G.Call (Call.Ans G) (Option (Dg × G.Result)) := do
  let a : Option Dg ← call (Call.draw (G := G) 1)
  let b : Option Dg ← call (Call.draw (G := G) 2)
  let x := name ![default, a.getD default, b.getD default, default]
  let m₁ : Option (Dg × (Fin 4 → G.Mac)) ← call (Call.start (G := G) 1 x 0)
  let m₂ : Option (Dg × (Fin 4 → G.Mac)) ← call (Call.start (G := G) 2 x 0)
  match m₁, m₂ with
  | some m₁, some m₂ => do
    let r ← finish n (m₂.2 1) (m₁.2 2)
    pure (r.map (m₁.1, ·))
  | _, _ => pure none

/-- The environment. Its event: after the first batch holder 1 holds the value 0 at the address that the second program names,
and the second batch passes and gives it the value 1. -/
def attack : Prog G.Call (Call.Ans G) Prop := do
  let _ ← call (Call.fix fun _ => zero)
  match ← batch 1 fun s => ⟨false, s, default, default⟩ with
  | none => pure False
  | some (rid, out) => do
    let r ← batch 2 fun s => ⟨true, s, rid, out.digest, true⟩
    pure ((∃ h, out.held () false = some h ∧ h.address = some (place rid) ∧ h.value = some 0) ∧
      ∃ y h, r = some y ∧ y.2.held () false = some h ∧ h.value = some 1)

theorem good (x : Name) : (P x).Good (matching (P x)) (profile P) := by
  unfold P
  split_ifs
  · refine good_plain (ρ := .idle) nofun (Subset.refl _) _ fun o u e => ?_
    obtain rfl := Option.some.inj e
    exact ⟨⟨fun _ _ _ _ => ⟨_, rfl, rfl⟩, fun _ l => l.elim⟩, fun j _ => ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => mem_univ j⟩⟩
  · refine good_plain (ρ := .idle) nofun (Subset.refl _) _ fun o u e => ?_
    obtain rfl := Option.some.inj e
    exact ⟨⟨nofun, fun _ l => l.elim⟩, fun j _ => ⟨fun _ _ _ _ _ => rfl, nofun⟩⟩

theorem batch_calls (n name) : (batch n name).Calls (fun _ => true) 11 := by
  refine ⟨by simp, fun a => ⟨by simp, fun b => ⟨by simp, fun m₁ => ⟨by simp, fun m₂ => ?_⟩⟩⟩⟩
  rcases m₁ with _ | m₁ <;> rcases m₂ with _ | m₂ <;> simp [finish, Prog.Calls, call, bind, Prog.bind, pure]

theorem calls : attack.Calls (fun _ => true) 40 := by
  refine Prog.Calls.bind_le (a := 1) (b := 11 + 11) (.call_one _) (fun _ => .bind (batch_calls ..) fun r => ?_) (by decide)
  rcases r with _ | ⟨rid, out⟩
  exacts [trivial, Prog.Calls.bind (b := 0) (batch_calls ..) fun _ => trivial]

/-! ## The variant -/

theorem ends_loose {X : G.Profile} {s : G.Real} {T i x priv y Q} (hx : X.parse x = some y) (hf : Loosely y i priv s)
    (h : ∀ rid T', T' (.name x) = some rid → Grows T T' →
      Q (some (rid, fun v => if v ∈ y.prog.targets ∧ v ≠ i then (s.table y.prog).join rid i v else 0),
        { s with salt := update s.salt i none, runs := put s.runs i (s.count i) (.joining (opening s i y priv rid)) }) T') :
    Ends (noAddress G X (.start i x priv) s) T Q := by
  simp only [noAddress, hx, if_pos hf]
  exact h

section Steps
variable {s : G.Real} {T : Tb G} {n : ℕ} {a out} {rid : Dg} {i : Fin 4} {L : G.Live}

theorem join_step {y Q} (hL : s.runs i n = .joining L) (p : L.req.prog = prog {0, 1, 2} Role.idle.get a out) (v : L.view = ⟨rid, []⟩)
    (hy : y = ∑ j ∈ ({0, 1, 2} : Finset (Fin 4)).erase i, (s.table L.req.prog).join rid j i)
    (h : ∀ o m jn, Q (o, { s with runs := put s.runs i n (.live { L with sent := m }), joined := jn }) T) :
    Ends (noAddress G (profile P) (.join i n y fun _ => ()) s) T Q := by
  refine ends_join (X := profile P) hL (by rw [p]) (by rw [hy, v]; congr 2; rw [p]) ?_
  have : L.view.len < L.req.prog.last := by rw [p, v, last_eq]; exact Nat.one_pos
  simp only [sending, if_pos this]
  exact h _ _ _

/-- The view after the round. -/
def whole (a : Option G.Address) (out : Bool → Option (G.Output res)) (rid : Dg) (d : G.Dg × G.Coins × G.Tail) : G.View :=
  View.snoc ⟨rid, []⟩ ((prog {0, 1, 2} Role.idle.get a out).keep 1 fun | .prog _ => (0 : Z) | _ => 0) (d.1, d.2.1)

theorem reply_step {Q} (hL : s.runs i n = .live L) (p : L.req.prog = prog {0, 1, 2} Role.idle.get a out) (v : L.view = ⟨rid, []⟩)
    (hi : i ∈ ({0, 1, 2} : Finset (Fin 4)))
    (h : ∀ d T' m, T' (.chain 1 rid (0 : Z)) = some d → Grows T T' →
      (∀ w ∈ ({0, 1, 2} : Finset (Fin 4)), w ≠ i →
        m w = Live.toward (profile P) { L with view := whole a out rid d } (s.table L.req.prog) w i) →
      Q (.verdict m, { s with runs := put s.runs i n (.live { L with view := whole a out rid d }) }) T') :
    Ends (noAddress G (profile P) (.reply i n (0 : Z) ()) s) T Q := by
  obtain ⟨⟨_, _, _⟩, _, _, _, _, _, _, _⟩ := L
  obtain rfl := p
  obtain rfl := v
  refine ends_reply (X := profile P) hL rfl (fun _ => rfl) (Nat.one_pos.trans_eq (last_eq (ρ := .idle)).symm) rfl
    (fun x k o => by cases (owned (ρ := .idle) k o).1) (fun _ _ => trivial) fun d T' k g => ?_
  simp only [sending]
  rw [if_neg fun k => lt_irrefl 1 (k.trans_eq (last_eq (ρ := .idle)))]
  exact h d T' _ k g fun w hw ne => if_pos ⟨hi, hw, ne⟩

theorem finish_runs {L₁ L₂ : G.Live} {y₁ y₂} (hk : s.known = some fun _ => zero) (r1 : s.runs 1 n = .joining L₁)
    (r2 : s.runs 2 n = .joining L₂)
    (p1 : L₁.req.prog = prog {0, 1, 2} Role.idle.get a out) (p2 : L₂.req.prog = prog {0, 1, 2} Role.idle.get a out)
    (v1 : L₁.view = ⟨rid, []⟩) (v2 : L₂.view = ⟨rid, []⟩) (e1 : y₁ = (s.table L₁.req.prog).join rid 2 1)
    (e2 : y₂ = (s.table L₂.req.prog).join rid 1 2) :
    Runs (noAddress G (profile P)) (finish n y₁ y₂) s T fun r s' _ => ∃ v : G.View, v.rid = rid ∧
      r = some (Live.result { L₁ with view := v } (s.table L₁.req.prog) 1) ∧ s'.known = (some fun _ => zero) ∧ s'.count = s.count ∧
      s'.memory 1 v.now = (Live.result { L₁ with view := v } (s.table L₁.req.prog) 1).held ∧
      s'.memory 2 v.now = (Live.result { L₂ with view := v } (s.table L₂.req.prog) 2).held := by
  have tb (Q : G.Program) : s.table Q = s.hid.mix zero := by simp only [Real.table, hk, Option.getD_some]
  have n12 : ¬ ((1 : Fin 4) = 2 ∧ n = n) := by simp
  have n21 : ¬ ((2 : Fin 4) = 1 ∧ n = n) := by simp
  have h0 : ∀ Q g w l, (s.table Q).verdict g w s(l, 0) = 0 := fun Q g w l => by rw [tb, verdict_mix, if_neg (by simp)]
  refine runs_call.2 (join_step r1 p1 v1 ?_ fun _ m₁ _ => ?_)
  · rw [show ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} by decide, sum_pair (by decide), e1, tb, join_mix _ _ 0, if_neg (by simp),
      zero_add]
  refine runs_call.2 (join_step (L := L₂) (by dsimp only; rw [put_ne (G := G) _ _ n21]; exact r2) p2 v2 ?_ fun _ m₂ _ => ?_)
  · rw [show ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} by decide, sum_pair (by decide), e2]
    show _ = (s.table L₂.req.prog).join rid 0 2 + (s.table L₂.req.prog).join rid 1 2
    rw [tb, join_mix _ _ 0, if_neg (by simp), zero_add]
  refine runs_call.2 (reply_step (L := { L₁ with sent := m₁ }) (by dsimp only; rw [put_ne (G := G) _ _ n12, put_self]) p1 v1 (by decide)
    fun d T₁ u₁ k₁ _ w₁ => ?_)
  refine runs_call.2 (reply_step (L := { L₂ with sent := m₂ }) (by dsimp only; rw [put_ne (G := G) _ _ n21, put_self]) p2 v2 (by decide)
    fun d' T₂ u₂ k₂ g₂ w₂ => ?_)
  obtain rfl := g₂.eq k₁ k₂
  have t1 := fun w hw => toward_eq (P := P) (L := { L₁ with sent := m₁, view := whole a out rid d' }) p1
    (t := s.table L₁.req.prog) (w := w) hw (h0 _ _ _)
  have t2 := fun w hw => toward_eq (P := P) (L := { L₂ with sent := m₂, view := whole a out rid d' }) p2
    (t := s.table L₂.req.prog) (w := w) hw (h0 _ _ _)
  have z (L : G.Live) (p : L.req.prog = prog {0, 1, 2} Role.idle.get a out) (o W v b) :
      L.req.prog.blinded (.odd ()) o W v b = 0 := by rw [p]; exact blinded_zero (ρ := .idle) nofun ..
  simp only [z _ p1, z _ p2, zero_add, zero_sub] at t1 t2
  refine runs_call.2 (ends_verdict (X := profile P) (L := { L₁ with sent := m₁, view := whole a out rid d' })
    (by dsimp only; rw [put_ne (G := G) _ _ n12, put_self]) (by rw [p1, last_eq]; rfl) (fun _ k => by rw [p1] at k; cases k) (fun c hc => ?_) ?_)
  · obtain rfl := mem_singleton.1 (rings_eq (ρ := .idle) p1 ▸ hc)
    exact (congrArg₂ (· + ·) ((congrFun (w₂ 1 (by decide) (by decide)) _).trans (t2 1 (by decide)).2) (t1 1 (by decide)).1).trans
      (by rw [tb, tb, neg_add_cancel])
  refine runs_call.2 (ends_verdict (X := profile P) (L := { L₂ with sent := m₂, view := whole a out rid d' })
    (by dsimp only; rw [put_ne (G := G) _ _ n21, put_self]) (by rw [p2, last_eq]; rfl) (fun _ k => by rw [p2] at k; cases k) (fun c hc => ?_) ?_)
  · obtain rfl := mem_singleton.1 (rings_eq (ρ := .idle) p2 ▸ hc)
    exact (congrArg₂ (· + ·) ((congrFun (w₁ 2 (by decide) (by decide)) _).trans (t1 2 (by decide)).1) (t2 2 (by decide)).2).trans
      (by rw [tb, tb, add_neg_cancel])
  refine ends_result (X := profile P) ⟨whole a out rid d', rfl, ?_, hk, rfl, ?_, ?_⟩
  · dsimp only
    rw [put_ne (G := G) _ _ n12, put_self]; rfl
  · dsimp only
    rw [update_of_ne (by decide), update_self, update_self]; rfl
  · dsimp only
    rw [update_self, update_self]; rfl
end Steps

/-- A batch passes if both holders hold the source. -/
theorem batch_runs {s : G.Real} {T n a out src} {name : (Fin 4 → Dg) → Name} (hk : s.known = some fun _ => zero)
    (c1 : s.count 1 = n) (c2 : s.count 2 = n) (hP : ∀ σ, P (name σ) = prog {0, 1, 2} Role.idle.get a out) (hs : ∀ σ, (name σ).salt = σ)
    (hc : ∀ σ, (name σ).source = src) (hm : a.isSome → ∀ i, i = 1 ∨ i = 2 → (s.memory i src.1 () src.2).isSome) :
    Runs (noAddress G (profile P)) (batch (n + 1) name) s T fun r s' _ => ∃ (L₁ L₂ : G.Live) (t : G.Table),
      L₁.req.prog = prog {0, 1, 2} Role.idle.get a out ∧ L₂.req.prog = prog {0, 1, 2} Role.idle.get a out ∧
      L₁.vals () () = (a.bind fun _ => s.memory 1 src.1 () src.2).bind (·.value) ∧
      r = some (L₁.view.rid, L₁.result t 1) ∧ s'.known = (some fun _ => zero) ∧ s'.count 1 = n + 1 ∧ s'.count 2 = n + 1 ∧
      s'.memory 1 L₁.view.now = (L₁.result t 1).held ∧ s'.memory 2 L₁.view.now = (L₂.result t 2).held := by
  refine runs_call.2 (ends_draw (X := profile P) (by decide) (by simp [hk]) fun a₁ => ?_)
  refine runs_call.2 (ends_draw (X := profile P) (by decide) (by simp [hk]) fun a₂ => ?_)
  dsimp only [Option.getD_some]
  have e := hP ![default, a₁, a₂, default]
  have es := hs ![default, a₁, a₂, default]
  have ec := hc ![default, a₁, a₂, default]
  generalize name ![default, a₁, a₂, default] = x at e es ec
  refine runs_call.2 (ends_loose rfl ⟨by simp [e], by simp [es], by simp [e], fun _ l => l.elim,
    fun _ _ k => by rw [e] at k; simpa [ec] using hm k 1 (.inl rfl), fun _ _ _ _ _ _ => rfl⟩ fun rid T₁ h₁ _ => ?_)
  refine runs_call.2 (ends_loose rfl ⟨by simp [e], by simp [es], by simp [e], fun _ l => l.elim,
    fun _ _ k => by rw [e] at k; simpa [ec] using hm k 2 (.inr rfl), fun _ _ _ _ _ _ => rfl⟩ fun rid' T₂ h₂ g₂ => ?_)
  obtain rfl := g₂.eq h₁ h₂
  refine Runs.bind ((finish_runs (rid := rid') (a := a) (out := out) ?_
    (L₁ := opening s 1 ⟨P x, x.salt, fun _ _ => x.source⟩ 0 rid') (L₂ := opening s 2 ⟨P x, x.salt, fun _ _ => x.source⟩ 0 rid')
    ?_ ?_ e e rfl rfl ?_ ?_).mono ?_)
  · exact hk
  · dsimp only
    rw [put_ne _ _ (by simp), update_of_ne (by decide), update_self, c1, put_self]; rfl
  · dsimp only
    rw [update_self, update_of_ne (show (2 : G.H) ≠ 1 by decide), c2, put_self]; rfl
  · exact if_pos ⟨by simp [e], by decide⟩
  · exact if_pos ⟨by simp [e], by decide⟩
  · rintro _ s' _ ⟨v, hv, rfl, k, c, m1, m2⟩
    subst hv
    refine ⟨{ opening s 1 ⟨P x, x.salt, fun _ _ => x.source⟩ 0 v.rid with view := v },
      { opening s 2 ⟨P x, x.salt, fun _ _ => x.source⟩ 0 v.rid with view := v }, s.table (P x), e, e, ?_, rfl, k,
      by simp [c, c1], by simp [c, c2], m1, m2⟩
    simp only [opening, e, ec]

theorem real (t : G.Table) : Runs (noAddress G (profile P)) attack (begin t) (fun _ => none) fun a _ _ => a := by
  refine runs_call.2 (ends_fix (X := profile P) ?_)
  refine Runs.bind ((batch_runs (n := 0) (a := none) (out := made) (src := default) rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) nofun).mono ?_)
  rintro _ s _ ⟨L₁, L₂, tb, p1, p2, -, rfl, k, c1, c2, m1, m2⟩
  have held : ∀ (L : G.Live) t i o, L.req.prog = prog {0, 1, 2} Role.idle.get none made → ∃ y, (L.result t i).held () o =
      some ⟨some ⟨L.view.rid, o, (), univ⟩, y, some (if o then 1 else 0)⟩ := fun L t i o p => by
    simp only [Live.result, p, made, Option.map_some, mem_univ, if_true]
    rw [wire_none (ρ := .idle)]
    exact ⟨_, by simp; rfl⟩
  refine Runs.bind ((batch_runs (n := 1) (a := some (place L₁.view.rid)) (out := passed) (src := (L₁.view.now, true)) k c1 c2
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ i hi => ?_).mono ?_)
  · rcases hi with rfl | rfl
    · obtain ⟨y, e⟩ := held L₁ tb 1 true p1
      simp only [m1, e, Option.isSome_some]
    · obtain ⟨y, e⟩ := held L₂ tb 2 true p2
      simp only [m2, e, Option.isSome_some]
  rintro _ s' _ ⟨L, _, tb', p, -, v, rfl, -⟩
  obtain ⟨y, e⟩ := held L₁ tb 1 true p1
  simp only [m1, e, Option.bind_some, if_true] at v
  obtain ⟨y₀, e₀⟩ := held L₁ tb 1 false p1
  have : ∃ h, (L.result tb' 1).held () false = some h ∧ h.value = some 1 := by
    simp only [Live.result, p, passed, Option.map_some, mem_univ, if_true]
    rw [wire_none (ρ := .idle)]
    exact ⟨_, rfl, by simp [Program.mine, Program.knows, place, Live.world, v]⟩
  obtain ⟨h, h1, h2⟩ := this
  exact ⟨⟨_, e₀, rfl, rfl⟩, _, h, rfl, h1, h2⟩

/-! ## The functionality -/

/-- Each record runs one of the two programs, and the address of an output holds its index. -/
def Tagged (s : G.Func) : Prop :=
  (∀ rid B, s.records rid = some B → ∃ x, B.req.prog = P x) ∧
  ∀ g m o b v, s.made g = some m → m () o = some (some b, v) → b.tag = o

theorem move_tagged {s s' : G.Func} {T c b} (h : Tagged s) (m : Move (profile P) matching s T c b s') : Tagged s' := by
  have keep : ∀ rid (B' : G.Record), (∃ x, B'.req.prog = P x) → ∀ rid' B, update s.records rid (some B') rid' = some B →
      ∃ x, B.req.prog = P x := fun rid B' k rid' B e => by
    by_cases n : rid' = rid
    · subst n; rw [update_self] at e; exact Option.some.inj e ▸ k
    · rw [update_of_ne n] at e; exact h.1 _ _ e
  cases m with
  | start i x priv y rid B e _ _ r =>
    refine ⟨keep _ _ ?_, h.2⟩
    rcases r with r | ⟨-, rfl⟩
    · exact h.1 _ B r
    · obtain rfl := Option.some.inj e; exact ⟨x, rfl⟩
  | name rid e B r => exact ⟨keep _ _ (h.1 _ B r), h.2⟩
  | enter i n e offset rid r B x y u _ _ k => exact ⟨keep _ _ (h.1 _ B k), h.2⟩
  | spoil rid B r => exact ⟨keep _ _ (h.1 _ B r), h.2⟩
  | pass i n g e got y rid r B x _ k =>
    refine ⟨keep _ _ (h.1 _ B k), fun g' m o b v e1 e2 => ?_⟩
    by_cases n : g' = g
    · subst n
      obtain ⟨z, hz⟩ := h.1 _ B k
      simp only [update_self, Option.some.injEq] at e1
      subst e1
      simp only [Record.outputs, hz, P] at e2
      split_ifs at e2
      · simp [passed] at e2
      · simp only [made, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
        rw [← e2.1]
    · simp only [update_of_ne n] at e1; exact h.2 _ _ _ _ _ e1 e2
  | _ => exact h

theorem step_tagged {s s' c b} (h : Tagged s.1) (k : Step (profile P) matching s s' c b) : Tagged s'.1 := by
  have inv : ∀ {u u'}, Moves (profile P) matching u u' → Tagged u.1 → Tagged u'.1 := fun m =>
    m.inv fun _ _ _ _ _ j k => move_tagged j k
  cases c with
  | store k' l => exact l.elim
  | draw i => exact move_tagged h k.1
  | start i x priv => obtain ⟨_, u, m, -, ms, -⟩ := k; exact inv ms (move_tagged h m)
  | result i n => exact k.2 ▸ h
  | peek i n late => exact k.2 ▸ h
  | _ => exact inv k h

theorem none_marked {α : Type} (p : Prog G.Call (Call.Ans G) α) : p.Calls (fun _ => false) 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask c k ih => exact ⟨le_rfl, ih⟩

theorem ideal (t) : Always (profile P) matching attack (first t, fun _ => none) fun a _ => ¬ a := by
  refine always_call.2 fun _ s₀ k => ?_
  refine Always.bind ((always_inv (J := Tagged) (fun _ _ _ _ _ => step_tagged) (none_marked _)
    (step_tagged (s := (first t, fun _ => none)) ⟨nofun, nofun⟩ k)).mono fun r s h => ?_)
  rcases r with _ | ⟨rid, out⟩
  · exact id
  refine Always.bind (always_call.2 fun a s₁ k₁ => always_call.2 fun b s₂ k₂ =>
    always_call.2 fun m₁ s₃ ⟨c, u, m, _, _, e⟩ => always_call.2 fun m₂ s₄ _ => ?_)
  have h₂ := step_tagged (step_tagged h k₁) k₂
  have : c = none := by
    generalize u.1 = u₁ at m
    cases m with
    | refuse => rfl
    | again => rfl
    | start _ _ _ y _ _ p f =>
      obtain rfl := Option.some.inj p
      have := f.2.2.2.2.1 () () (place rid) rfl
      simp only [addresses] at this
      split_ifs at this
      simp only [Option.bind_eq_some_iff] at this
      obtain ⟨⟨b, v⟩, ⟨m, e1, e2⟩, rfl⟩ := this
      cases h₂.2 _ _ _ _ _ e1 e2
  obtain rfl : m₁ = none := by simpa [this] using e
  exact fun ⟨_, _, _, k, _⟩ => nomatch k

/-- **Control: the test on addresses.** -/
theorem control : Wins (profile P) matching (noAddress G (profile P)) attack :=
  wins good (fun x => by unfold P; split_ifs <;> exact not_linked (ρ := .idle)) calls real ideal

theorem fails : ¬ RealizesWith noAddress := control.not_realizes

end SeedEngine.Witness.Address
