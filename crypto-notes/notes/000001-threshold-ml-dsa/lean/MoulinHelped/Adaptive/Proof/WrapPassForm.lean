import Common.Tools.Law
import MoulinHelped.Adaptive.Proof.WrapPassDefs
import MoulinHelped.Adaptive.Proof.WrapForm
/-! # A pass of the commit point: closed forms -/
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

theorem took_sid₂ (long : 2 ≤ a.transcript.past.length) : (took a r).transcript.sid = a.transcript.sid := by
  obtain ⟨j, ⟨t, past⟩, _⟩ := a
  cases past with
  | nil => simp at long
  | cons x l => simp [took, Transcript.sid, List.getLast?_cons_cons]
theorem passed_sid₂ (long : 2 ≤ a.transcript.past.length) : (passed F a r p κ).transcript.sid = a.transcript.sid := took_sid₂ long
theorem not_draws (long : 2 ≤ a.transcript.past.length) : ¬ Draws a := fun e => by omega
theorem marked_old {w : World G} (old : (w.committed.lookup I).isSome) : marked w c a I = { w with runs := w.runs.set c a } := by
  simp only [marked, old, if_true]
theorem marked_new {w : World G} (new : ¬ (w.committed.lookup I).isSome) :
    marked w c a I = { w with runs := w.runs.set c a, committed := w.committed ++ [(I, 0)] } := by
  simp only [marked, new, if_false, Bool.false_eq_true]

theorem lazy_pass {p₀ : Private G} (hp : p = z.names c p₀) (run : z.w.runs[c]? = some a) (hears : hearsAt z c r p = some (.inr (.done κ)))
    (long : 2 ≤ a.transcript.past.length) (sid : a.transcript.sid = some I) (table : (z.w.tables.lookup I).isSome) :
    let a₂ := passed z.fallen a r p κ; let w₃ := marked z.w c a₂ I
    K.lazy g C (.move (.reply c r p₀)) (z, t) =
      (if (z.w.committed.lookup I).isSome then PMF.pure t else K.first (World.frozen { z.w with runs := z.w.runs.set c a₂ } z.fallen C) a₂ κ t).bind
        fun t' => ((K.live g C z.fallen).enter (@World.entryAt (Bad.of z.fallen) G w₃ I a₂ κ) (z.s, t')).map
          fun x => (x.1, { z with w := w₃, s := x.2.1 }, x.2.2) := by
  intro a₂ w₃
  have sid' : (took a r).transcript.sid = some I := (took_sid₂ long).trans sid
  rw [lazy_plain, ← hp, through_go (z := (z, t)) run hears, drawP_old sid' table, dithP_not (not_draws long), PMF.pure_bind, PMF.pure_bind]
  · show PMF.map _ (@World.commit (Bad.of z.fallen) G _ _ { z.w with runs := z.w.runs.set c a₂ } (K.liveMode g C z.fallen) a₂ κ (z.s, t)) = _
    refine (congrArg (PMF.map _) (live_commit (a := a₂) (I := I) sid')).trans ((PMF.map_bind ..).trans ?_)
    by_cases old : (z.w.committed.lookup I).isSome
    · simp only [old, if_true, PMF.pure_bind, PMF.map_comp, w₃, marked_old old]; rfl
    · simp only [old, if_false, Bool.false_eq_true, PMF.bind_map, w₃, marked_new old]
      congr 1; funext t'
      exact PMF.map_comp ..
  · rintro I' ⟨a', ha', out, -, e, unread⟩
    cases run.symm.trans ha'
    exact unread ⟨a, List.mem_of_getElem? run, out, (took_sid₂ long).symm.trans e⟩
theorem static_pass (run : w'.runs[c]? = some a) (hears : @World.hears (Bad.of C) G w' c r p = some (.inr (.done κ)))
    (long : 2 ≤ a.transcript.past.length) (sid : a.transcript.sid = some I) (table : (w'.tables.lookup I).isSome) :
    let a₂ := passed C a r p κ; let w₂ : World G := { w' with runs := w'.runs.set c a₂ }; let w₃ := marked w' c a₂ I
    let h' (b : Bool) : Held G := { h with buf := h.buf ++ [(@World.entryAt (Bad.of C) G w₃ I a₂ κ).trim], lost := b }
    K.static g C (.reply c r p) (w', h, t) = if (w'.committed.lookup I).isSome then PMF.pure (.quiet, w₃, h' h.lost, t) else
      if soundAt C w₂ a₂.transcript then (K.first w₂ a₂ κ t).map fun t' => (.quiet, w₃, h' h.lost, t') else PMF.pure (.quiet, w₃, h' true, t) := by
  intro a₂ w₂ w₃ h'
  have sid' : (took a r).transcript.sid = some I := (took_sid₂ long).trans sid
  rw [static_go run hears, drawP_old sid' table, dithP_not (not_draws long), PMF.pure_bind, PMF.pure_bind]
  show PMF.map _ (@World.commit (Bad.of C) G _ _ w₂ (K.heldMode g C) a₂ κ (h, t)) = _
  refine (congrArg (PMF.map _) (held_commit (a := a₂) (I := I) sid')).trans ?_
  by_cases old : (w'.committed.lookup I).isSome
  · simp only [w₂, old, if_true, h', w₃, marked_old old]; exact PMF.pure_map ..
  · simp only [old, if_false, Bool.false_eq_true, h', w₃, marked_new old, show (w₂.committed.lookup I).isSome = (w'.committed.lookup I).isSome from rfl]
    split_ifs
    · exact PMF.map_comp ..
    · exact PMF.pure_map ..

variable (g C) in
/-- What the static adversary does once the static game holds an entry of the session. -/
def tailB (z : Stand G) (c : ℕ) (r : Broadcast G) (a₂ : PrepRun G) (κ : PrepResult G) (I : SessionId G) (slots : List ℕ) :
    Calls G (Option (Response G × Mind G)) := let w₃ := marked z.w c a₂ I
  if ¬ (z.w.committed.lookup I).isSome ∧ ¬ Extra C z.fallen (veilW C w₃) a₂.transcript then pure none else
  (fun y => some (y.1, ⟨{ veil C z with w := veilW C w₃, s := y.2 }, slots⟩)) <$>
    enterB g C (veilS C z.s) (@World.entryAt (Bad.of z.fallen) G (veilW C w₃) I (veilP C a₂) κ)
      (if a₂.party ∉ C then slots.idxOf c else slots.findIdx fun n => (z.w.runs.set c a₂)[n]?.bind (·.transcript.sid) = some I) r
variable (g C) in
def passC (b : Mind G) (w : World G) (c : ℕ) (a : PrepRun G) (κ : PrepResult G) (r : Broadcast G) : Calls G (Option (Response G × Mind G)) :=
  a.transcript.sid.elim (pure (some (.quiet, { b with z := { b.z with w := w } }))) fun I => do
    let new := ¬ (w.committed.lookup I).isSome
    let w' := if new then { w with committed := w.committed ++ [(I, 0)] } else w
    let slots ← if a.party ∉ C then pure (if c ∈ b.slots then b.slots else b.slots ++ [c]) else
      if new then (fun _ => b.slots ++ [helper C w I]) <$> (call (Move.reply (helper C w I) r blank) : Calls G _) else pure b.slots
    if new ∧ ¬ Extra C b.z.fallen w' a.transcript then pure none else
    let i := if a.party ∉ C then slots.idxOf c else slots.findIdx fun n => w.runs[n]?.bind (·.transcript.sid) = some I
    (fun y => some (y.1, ⟨{ b.z with w := w', s := y.2 }, slots⟩)) <$> enterB g C b.z.s (@World.entryAt (Bad.of b.z.fallen) G w' I a κ) i r
theorem passB_eq (b : Mind G) (w : World G) {x : PrepRun G} (e : { a with result := some κ } = x) :
    passB g C b w c a κ r = passC g C b { w with runs := w.runs.set c x } c x κ r := by subst e; rfl
theorem passC_eq {a₂ : PrepRun G} (sid : a₂.transcript.sid = some I) : let w := veilW C { z.w with runs := z.w.runs.set c a₂ }
    passC g C ⟨veil C z, slots⟩ w c (veilP C a₂) κ r =
      if a₂.party ∈ C then (if (z.w.committed.lookup I).isSome then tailB g C z c r a₂ κ I slots else
        (call (Move.reply (helper C w I) r blank) : Calls G _) >>= fun _ => tailB g C z c r a₂ κ I (slots ++ [helper C w I]))
      else tailB g C z c r a₂ κ I (if c ∈ slots then slots else slots ++ [c]) := by
  intro w
  have e₃ (n : ℕ) : w.runs[n]?.bind (·.transcript.sid) = (z.w.runs.set c a₂)[n]?.bind (·.transcript.sid) := by
    show ((z.w.runs.set c a₂).map (veilP C))[n]?.bind _ = _
    rw [List.getElem?_map]; rcases (z.w.runs.set c a₂)[n]? with _ | x <;> simp
  have e₄ : (if ¬ (z.w.committed.lookup I).isSome then { w with committed := z.w.committed ++ [(I, 0)] } else w) = veilW C (marked z.w c a₂ I) := by
    by_cases old : (z.w.committed.lookup I).isSome
    · rw [if_neg (not_not.2 old), marked_old old]
    · rw [if_pos old, marked_new old]; rfl
  simp only [passC, veilP_transcript, sid, Option.elim, veilP_party, show w.committed = z.w.committed from rfl, e₃, e₄]
  by_cases ha : a₂.party ∈ C
  · by_cases old : (z.w.committed.lookup I).isSome
    · rw [if_neg (not_not.2 ha), if_neg (not_not.2 old), if_pos ha, if_pos old, pure_bind]; rfl
    · rw [if_neg (not_not.2 ha), if_pos old, if_pos ha, if_neg old]; rfl
  · rw [if_pos ha, if_neg ha, pure_bind]; rfl
theorem play_pass {p₀ : Private G} (hp : p = z.names c p₀) (run : z.w.runs[c]? = some a) (hears : hearsAt z c r p = some (.inr (.done κ)))
    (long : 2 ≤ a.transcript.past.length) (sid : a.transcript.sid = some I) (table : (z.w.tables.lookup I).isSome) :
    let a₂ := passed z.fallen a r p κ
    ∃ o, play g C (.move (.reply c r p₀)) ⟨veil C z, slots⟩ =
      if a.party ∈ C then (if (z.w.committed.lookup I).isSome then tailB g C z c r a₂ κ I slots else
        let c' := helper C (veilW C { z.w with runs := z.w.runs.set c a₂ }) I
        (call (Move.reply c' r blank) : Calls G _) >>= fun _ => tailB g C z c r a₂ κ I (slots ++ [c']))
      else if c ∈ slots then tailB g C z c r a₂ κ I slots
      else (call (Move.reply c r (told C o p)) : Calls G _) >>= fun _ => tailB g C z c r a₂ κ I (slots ++ [c]) := by
  intro a₂
  have sid' : (took (veilP C a) r).transcript.sid = some I := by
    rw [took_sid₂ (by simpa using long), veilP_transcript, sid]
  have e₁ : ({ @heard (Bad.of z.fallen) G (veilP C a) r p (veilP C a).own.2 with result := some κ } : PrepRun G) = veilP C a₂ := by
    by_cases ha : a.party ∈ C
    · rw [veilP_in ha, veilP_in (a := a₂) ha]; rfl
    · rw [veilP_out ha, veilP_out (a := a₂) ha]; rfl
  have e₂ : (veilW C z.w).runs.set c (veilP C a₂) = (z.w.runs.set c a₂).map (veilP C) := by simp only [veilW, List.map_set]
  have e₃ (n : ℕ) : ((z.w.runs.set c a₂).map (veilP C))[n]?.bind (·.transcript.sid) = (z.w.runs.set c a₂)[n]?.bind (·.transcript.sid) := by
    rw [List.getElem?_map]; rcases (z.w.runs.set c a₂)[n]? with _ | x <;> simp
  have s₂ : (veilP C a₂).transcript.sid = some I := by rw [veilP_transcript, passed_sid₂ long, sid]
  have nd : ¬ ((veilP C a).party ∈ C ∧ Draws (veilP C a)) := fun e => not_draws (by simpa using long) e.2
  have pa : (veilP C a₂).party = a.party := veilP_party
  refine ⟨ownAt z.fallen (veilW C z.w) (@heard (Bad.of z.fallen) G (veilP C a) r p (veilP C a).own.2), ?_⟩
  have e : passB g C ⟨veil C z, slots⟩ (veilW C z.w) c (@heard (Bad.of z.fallen) G (veilP C a) r p (veilP C a).own.2) κ r = _ :=
    (passB_eq _ _ e₁).trans ((congrArg (passC g C _ · c _ κ r) (congrArg (fun l => { veilW C z.w with runs := l }) e₂)).trans
      (passC_eq ((passed_sid₂ long).trans sid)))
  rw [play, replyB]
  simp only [names_veil, ← hp, veil_runs, run, hears_veil, hears, Option.map_some, Option.elim, Sum.elim_inr]
  rw [law_draws_old sid' (by show ((veilW C z.w).tables.lookup I).isSome; rw [lookup_veil]; simpa using table), pure_bind, if_neg nd, pure_bind]
  have hp' : (veil C z).names c p₀ = p := names_veil.trans hp.symm
  simp only [veilP_party]
  by_cases ha : a.party ∈ C
  · rw [if_neg (fun e => e.1 ha), if_pos ha, pure_bind]
    exact e.trans (if_pos ha)
  · rw [if_neg ha]
    by_cases hc : c ∈ slots
    · rw [if_neg (fun e => e.2 hc), if_pos hc, pure_bind]
      exact e.trans ((if_neg ha).trans (by rw [if_pos hc]))
    · rw [if_pos ⟨ha, hc⟩, if_neg hc, hp']
      exact congrArg _ (funext fun _ => e.trans ((if_neg ha).trans (by rw [if_neg hc])))
end MoulinHelped.Adaptive.Wrap
