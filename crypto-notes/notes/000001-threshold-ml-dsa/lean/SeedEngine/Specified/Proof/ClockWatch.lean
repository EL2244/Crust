import SeedEngine.Specified.Proof.ClockBase
import SeedEngine.Keyed.Proof.Origin
/-! Code whose runs can be followed from public values: looks at the state against looks at the notes of the layer. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open Keyed.Proof (Hp Within answer_holds hp_leaves Ends.seq Ends.pure)
open scoped ENNReal
set_option linter.unusedSectionVars false

section General
variable {O α β σ : Type} {RO : O → Type} {h : (c : O) → σ → PMF (RO c × σ)}

theorem hp_bind {p : Prog O RO α} {f : α → Prog O RO β} {s : σ} {P : α → σ → Prop} {P' : β → σ → Prop} (a : Hp h p s P)
    (b : ∀ x t, P x t → Hp h (f x) t P') : Hp h (p >>= f) s P' := by
  induction p generalizing s with
  | ret x => exact b _ _ a
  | draw l k ih => exact fun y => ih y (a y)
  | ask y k ih => exact fun r hr => ih _ (a r hr)

theorem hp_map {p : Prog O RO α} {f : α → β} {s : σ} {P : α → σ → Prop} {P' : β → σ → Prop} (a : Hp h p s P)
    (b : ∀ x t, P x t → P' (f x) t) : Hp h (f <$> p) s P' := hp_bind a b

theorem hp_mem {p : Prog O RO α} {s : σ} {P : α → σ → Prop} (a : Hp h p s P) : ∀ r ∈ (lawWith h p s).support, P r.1 r.2 := by
  induction p generalizing s with
  | ret x => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (a b) r hb
  | ask x k ih => intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (a y hy) r hb
end General

variable {G : Setting} [G.Chosen] {X : G.Profile} {α β σ : Type}

variable (X) in
/-- The notes after a call with the answer `a`, where `g` is the new digest after a reply that a run has taken. -/
def watchNext : (c : G.Call) → Watch G → Call.Ans G c → G.Dg → Watch G
  | .draw i, w, a, _ => if a.isSome then { w with count := update w.count i (w.count i + 1) } else w
  | .start i x _, w, a, _ =>
    match a, X.parse x with
    | some a, some y => { w with runs := put w.runs i (w.count i) (some ⟨⟨y.prog, a.1, a.1⟩, 0, false, ∅⟩) }
    | _, _ => w
  | .join i n .., w, a, _ => w.move i n false fun t => if a = .stop then none else some { t with live := true }
  | .reply i n .., w, a, g => w.move i n true fun t => if a = .stop then none else some { t with stage.now := g, len := t.len + 1 }
  | .aside i n p _, w, _, _ => w.move i n true fun t =>
      if t.stage.prog.target p = some i ∧ p ∉ t.got then some { t with got := insert p t.got } else none
  | .verdict i n _, w, _, _ => w.move i n true fun _ => none
  | _, w, _, _ => w

/-- The call of the chain that the layer adds. -/
def watchAsks : (c : G.Call) → Watch G → Call.Ans G c → Option (ℕ × G.Dg × G.Str)
  | .reply i n e _, w, a => (w.runs i n).bind fun t => if t.live ∧ a ≠ .stop then some (t.len + 1, t.stage.now, e) else none
  | _, _, _ => none

theorem watch_put_same (s : G.H → ℕ → β) (i : G.H) (n : ℕ) : put s i n (s i n) = s := by simp [put]

theorem move_idle {w : Watch G} {i : G.H} {n : ℕ} {b : Bool} {f : Trail G → Option (Trail G)}
    (h : ∀ t, w.runs i n = some t → t.live ≠ b) : w.move i n b f = w := by
  have e : ((w.runs i n).bind fun t => if t.live = b then f t else some t) = w.runs i n := by
    cases k : w.runs i n with
    | none => rfl
    | some t => exact if_neg (h t k)
  rw [Watch.move, e, watch_put_same]

theorem watch_eq (c : G.Call) (w : Watch G) : watch X c w = call c >>= fun a => (watchAsks c w a).elim
    (pure (a, watchNext X c w a (Classical.arbitrary _))) fun z =>
      (fun h : G.Dg × G.Coins × G.Tail => (a, watchNext X c w a h.1)) <$> call (Call.hash (.chain z.1 z.2.1 z.2.2)) := by
  cases c with
  | reply i n e y =>
    simp only [watch, watchAsks, watchNext]
    refine bind_congr fun a => ?_
    cases k : w.runs i n with
    | none => exact congrArg (fun v => pure (a, v)) (move_idle fun t e => by rw [k] at e; cases e).symm
    | some t =>
      simp only [Option.bind_some]
      split_ifs with h s s
      · exact absurd s h.2
      · rfl
      · rfl
      · have l : ∀ t', w.runs i n = some t' → t'.live ≠ true := fun t' e b => by
          rw [k] at e; cases e; exact h ⟨b, s⟩
        simp only [Option.elim, move_idle l]
  | _ => rfl

variable (X) in
/-- The notes `w'` follow from `w`, the answer, and the digest that the table `T` holds. -/
def WatchFollows (c : G.Call) (w : Watch G) (a : Call.Ans G c) (T : G.oracle.σ) (w' : Watch G) : Prop :=
  (watchAsks c w a = none → w' = watchNext X c w a (Classical.arbitrary _)) ∧
    ∀ z, watchAsks c w a = some z → ∃ h : G.Dg × G.Coins × G.Tail, T (.chain z.1 z.2.1 z.2.2) = some h ∧ w' = watchNext X c w a h.1

theorem follows_plain {c : G.Call} {w w' : Watch G} {a : Call.Ans G c} (T : G.oracle.σ) (n : watchAsks c w a = none)
    (e : w' = watchNext X c w a (Classical.arbitrary _)) : WatchFollows X c w a T w' :=
  ⟨fun _ => e, fun z k => by rw [n] at k; cases k⟩

variable (X) in
/-- The notes are a function `abs` of the state of the code, on the states of an invariant. -/
structure WatchFit (e : (c : G.Call) → σ → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ)) (st : Staging G σ) (abs : σ → Watch G)
    (J : σ → Prop) : Prop where
  hash : ∀ z s, e (.hash z) s = (·, s) <$> call z
  look : ∀ s i n, st s i n = ((abs s).runs i n).map (·.stage)
  step : ∀ c s T, J s → Hp G.oracle.answer (e c s) T fun r T' => J r.2 ∧ WatchFollows X c (abs s) r.1 T' (abs r.2)

variable {e : (c : G.Call) → σ → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ)} {st : Staging G σ} {abs : σ → Watch G} {J : σ → Prop}

theorem watch_run (fit : WatchFit X e st abs J) (B : Looker G α) (φ : α → ℝ≥0∞) {s : σ} (hs : J s) (T : G.oracle.σ) :
    mean (lawWith G.oracle.answer (B.serve (looking e st) s) T) (fun r => φ r.1.1) =
      mean (lawWith G.oracle.answer ((B.serve (watching X) (abs s)).serve e s) T) fun r => φ r.1.1.1 := by
  induction B using Prog.induction_do generalizing s T with
  | hp a => simp only [serve_pure, mean_lawWith_pure]
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, ih _ hs]
  | hc c f ih =>
    rcases c with c | ⟨i, n⟩
    · simp only [serve_seq, serve_call, looking, watching, watch_eq, bind_assoc, mean_lawWith_seq]
      refine mean_congr _ fun r hr => ?_
      obtain ⟨j, no, yes⟩ := hp_mem (fit.step c s T hs) r hr
      rw [ih _ j]
      cases k : watchAsks c (abs s) r.1.1 with
      | none => simp only [Option.elim, serve_pure, mean_lawWith_pure, ← no k]
      | some z =>
        obtain ⟨h, a, b⟩ := yes z k
        have o : G.oracle.answer (.chain z.1 z.2.1 z.2.2) r.2 = .pure (h, r.2) := ro_some (Hash.law G) a
        simp only [Option.elim, serve_map, serve_call, fit.hash, mean_lawWith_map, lawWith_call, o, mean_pure, ← b]
    · simp only [serve_seq, serve_call, looking, watching, pure_bind, ih _ hs, fit.look]

theorem watch_law (fit : WatchFit X e st abs J) {s : σ} (hs : J s) (h₀ : abs s = ⟨0, fun _ _ => none⟩) (B : Looker G α) :
    lookLaw e st s B = G.oracle.law (Prod.fst <$> (watched X B).serve e s) := ext_mean fun φ => by
  let T : G.oracle.σ := fun _ => none
  have one {γ : Type} (p : Prog G.Hash (Hash.Ans G) γ) (ψ : γ → ℝ≥0∞) :
      mean (G.oracle.law p) ψ = mean (lawWith G.oracle.answer p T) fun r => ψ r.1 := by
    rw [Env.mean_law]; exact mean_pure _ _
  rw [lookLaw, watched, one, one, serve_map, mean_lawWith_map, mean_lawWith_map, mean_lawWith_map, ← h₀]
  exact watch_run fit B φ hs _

/-! ## Tools for the step -/

/-- The notes on a run with this program, view and private replies. -/
def trailOf (live : Bool) (P : G.Program) (v : G.View) (got : (p : G.Place) → Option (G.kind (G.sort p)).V) : Trail G :=
  ⟨⟨P, v.rid, v.now⟩, v.len, live, {p | (got p).isSome}⟩

theorem put_through {γ : Type} (tr : β → γ) (r : G.H → ℕ → β) (i : G.H) (n : ℕ) (b : β) :
    (fun j m => tr (put r i n b j m)) = put (fun j m => tr (r j m)) i n (tr b) := by
  funext j m
  unfold put
  by_cases c : j = i
  · subst c
    by_cases d : m = n <;> simp [d]
  · simp [c]

theorem move_put (tr : β → Option (Trail G)) {r : G.H → ℕ → β} (k : G.H → ℕ) {i : G.H} {n : ℕ} {b : β} {l : Bool}
    {f : Trail G → Option (Trail G)} {t : Trail G} (h : tr (r i n) = some t) (hl : t.live = l) (hb : tr b = f t) :
    (⟨k, fun j m => tr (put r i n b j m)⟩ : Watch G) = Watch.move ⟨k, fun j m => tr (r j m)⟩ i n l f := by
  simp only [Watch.move, h, Option.bind_some, if_pos hl, put_through tr, hb]

theorem trail_first (P : G.Program) (rid : G.Dg) : trailOf false P ⟨rid, []⟩ (fun _ => none) = ⟨⟨P, rid, rid⟩, 0, false, ∅⟩ := by
  simp [trailOf, View.now, View.len]

theorem trail_aside (i : G.H) (P : G.Program) (v : G.View) (got : (p : G.Place) → Option (G.kind (G.sort p)).V) (p : G.Place) :
    (P.target p = some i ∧ got p = none ↔ (trailOf true P v got).stage.prog.target p = some i ∧ p ∉ (trailOf true P v got).got) ∧
      ∀ y, trailOf true P v (update got p (some y)) = { trailOf true P v got with got := insert p (trailOf true P v got).got } := by
  refine ⟨by simp [trailOf], fun y => ?_⟩
  simp only [trailOf, Trail.mk.injEq, true_and]
  ext x
  by_cases c : x = p
  · subst c; simp
  · simp [c]

/-- A view that a party takes holds the digest of its call of the chain. -/
theorem hp_chain (T : G.oracle.σ) (P : G.Program) (j : G.H) (v : G.View) (m : G.Msg) (x : G.Str) :
    Hp G.oracle.answer (advance call X P j v m x) T fun o T' => ∀ v', o = some v' → v'.rid = v.rid ∧ v'.len = v.len + 1 ∧
      ∃ h : G.Dg × G.Coins × G.Tail, T' (.chain (v.len + 1) v.now x) = some h ∧ v'.now = h.1 := by
  unfold advance
  dsimp only
  split
  · exact nofun
  · split
    · exact nofun
    · refine Hp.call_seq fun r hr => ?_
      refine (hp_leaves (P := fun o => ∀ v', o = some v' → v'.rid = v.rid ∧ v'.len = v.len + 1 ∧ v'.now = r.1.1) ?_ r.2).mono
        fun o T' a v' k => ⟨(a.1 v' k).1, (a.1 v' k).2.1, r.1, a.2 _ _ (answer_holds hr), (a.1 v' k).2.2⟩
      have fin (b : Prop) [Decidable b] (d : G.Step) : ∀ v', (if b then none else
          some (⟨v.rid, v.steps ++ [(d, r.1.1)]⟩ : G.View)) = some v' →
          v'.rid = v.rid ∧ v'.len = v.len + 1 ∧ v'.now = r.1.1 := by
        intro v' k
        split_ifs at k
        obtain rfl := Option.some.inj k
        simp [View.len, View.now]
      repeat' first | exact Ends.pure (fin _ _) | refine Ends.seq _ fun _ => ?_ | split

/-- After a reply that a live run has taken. -/
theorem follows_reply {w w' : Watch G} {i : G.H} {n : ℕ} {x : G.Str} {y : G.Entry} {a : G.Sent} {T : G.oracle.σ} {t : Trail G}
    {h : G.Dg × G.Coins × G.Tail} (hw : w.runs i n = some t) (hl : t.live = true) (ha : a ≠ .stop)
    (hT : T (.chain (t.len + 1) t.stage.now x) = some h) (e : w' = watchNext X (.reply i n x y) w a h.1) :
    WatchFollows X (.reply i n x y) w a T w' := by
  have k : watchAsks (.reply i n x y) w a = some (t.len + 1, t.stage.now, x) := by simp [watchAsks, hw, hl, ha]
  refine ⟨fun c => (by rw [k] at c; cases c), fun z c => ?_⟩
  rw [k] at c
  cases c
  exact ⟨h, hT, e⟩

theorem asks_stop (w : Watch G) (i : G.H) (n : ℕ) (x : G.Str) (y : G.Entry) : watchAsks (.reply i n x y) w .stop = none := by
  simp [watchAsks]

end SeedEngine.Specified.Proof
