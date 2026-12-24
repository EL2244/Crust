import Refine.RangeKeys.Proof.Game.BlindAnswer2
/-! # The reduction gives the reply of a step -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

variable {Y : Setting} {g : Group} {W : World (frame Y g)} {κ : Fin Y.U} {l : Fin Y.n} {m m' : Model Y} {O : Oracles}

theorem mirrors_hello (p : Plain Y g.a O) {me seed lasting} (t : Told' W κ l m m' O .idle (.hello me seed lasting)) :
    Mirrors W κ l m m' O .idle .idle (.hello me seed lasting) := by
  have e : acts g κ l .idle (.hello me seed lasting) = pure (next .greeted (hello O g me seed lasting)) := by
    rw [p.hello_eq, ← (plain_tabled (blank Y) g.a κ []).hello_eq]; rfl
  simp only [Told', Mirrors, step, e] at t ⊢
  generalize hello O g me seed lasting = r at t ⊢
  cases r <;> (obtain rfl : m' = m := t; exact ⟨_, yields_pure _, rfl⟩)
theorem mirrors_join (p : Plain Y g.a O) {x : Greeted} {id sh τ lives seed lasting rnd}
    (t : Told' W κ l m m' O (.greeted x) (.join id sh τ lives seed lasting rnd)) :
    Mirrors W κ l m m' O (.greeted x) (.greeted x) (.join id sh τ lives seed lasting rnd) := by
  have e : acts g κ l (.greeted x) (.join id sh τ lives seed lasting rnd) =
      pure (next .joined (x.join O g id sh τ lives seed lasting rnd)) := by
    rw [p.join_eq, ← (plain_tabled (blank Y) g.a κ []).join_eq]; rfl
  simp only [Told', Mirrors, step, e] at t ⊢
  generalize x.join O g id sh τ lives seed lasting rnd = r at t ⊢
  cases r <;> (obtain rfl : m' = m := t; exact ⟨_, yields_pure _, rfl⟩)

/-- On each call but a dealing, the reduction makes the moves that the step makes in the model, and gives its reply. An
honest dealer's dealing is good or missing, and from a corrupt dealer the stream is that of the fixed functions. -/
theorem mirrors (hY : Y.Ok) (hF : (frame Y g).Ok) (hl : l ∉ Y.C) {x x' : Local} {c : Call} (hc : ∀ z r s t u, x = .joined z → c ≠ .deal r s t u)
    (plays : Plays W κ l m x) (blind : Blind W κ l m x x') (plain : Plain Y g.a O) (reads : Reads W κ O x.sid)
    (streams : ∀ i, ¬ Honest (Y := Y) i → 1 ≤ i → i ≤ Y.n → ∀ secret n, (∃ z req, x = .dealt z ∧ c = .check req) →
      stream O x.sid i (l.val + 1) secret n = stream (based Y g.a) x.sid i (l.val + 1) secret n)
    (calm : ∀ z req, x = .dealt z → c = .check req → z.place g req (g.n + 1) = req.length → ∀ i ∈ g.parties, Honest (Y := Y) i →
      z.verdicts O g req i ≠ .complaint)
    (after : Plays (W.after κ l x (step O g x c).1) κ l m' (step O g x c).1) (le : m.1.Le m'.1)
    (known : (m'.1.proc κ l).known = knownAfter O g (m.1.proc κ l).known x c (step O g x c).1)
    (told : Told' W κ l m m' O x c) : Mirrors W κ l m m' O x x' c := by
  /- a call that the state does not offer -/
  have idle : step O g x c = (x, none) → W.after κ l x x = W → acts g κ l x' c = pure (x', none) → Mirrors W κ l m m' O x x' c :=
    fun e e' e'' => by
      simp only [Told', e] at told
      have : m' = m := by
        cases c <;> try exact told
        exact (if_neg (by cases x <;> first | exact _root_.id | exact fun k => k.1 k.2)).mp told
      subst this
      simp only [Mirrors, e, e', e'']
      exact ⟨x', yields_pure _, blind⟩
  cases x with
  | idle =>
    cases c with
    | hello =>
      obtain rfl : x' = _ := blind; exact mirrors_hello plain told
    | _ => obtain rfl : x' = _ := id blind; exact idle rfl rfl rfl
  | greeted =>
    cases c with
    | join =>
      obtain rfl : x' = _ := blind; exact mirrors_join plain told
    | _ => obtain rfl : x' = _ := id blind; exact idle rfl rfl rfl
  | joined =>
    cases c with
    | deal =>
      exact absurd rfl (hc _ _ _ _ _ rfl)
    | _ => obtain rfl : x' = _ := id blind; exact idle rfl rfl rfl
  | dealt =>
    cases c with
    | check =>
      obtain rfl : x' = _ := blind
      exact mirrors_check hF.2.2.2.1.symm plays plain (fun i a b d se n => streams i a b d se n ⟨_, _, rfl, rfl⟩) (calm _ _ rfl rfl) told
    | _ => obtain rfl : x' = _ := id blind; exact idle rfl rfl rfl
  | checked =>
    cases c with
    | echoDeal =>
      obtain rfl : x' = _ := blind; exact mirrors_echoDeal plain told
    | _ => obtain rfl : x' = _ := id blind; exact idle rfl rfl rfl
  | echoed =>
    cases c with
    | spares =>
      obtain rfl : x' = _ := blind; exact mirrors_spares hF plays plain told
    | _ => obtain rfl : x' = _ := id blind; exact idle rfl rfl rfl
  | spared =>
    cases c with
    | echoPlan =>
      obtain rfl : x' = _ := blind; exact mirrors_echoPlan plain told
    | _ => obtain rfl : x' = _ := id blind; exact idle rfl rfl rfl
  | planned =>
    cases c with
    | openKey =>
      obtain rfl : x' = _ := blind; exact mirrors_openKey hF plays plain told
    | _ => obtain rfl : x' = _ := id blind; exact idle rfl rfl rfl
  | opened =>
    cases c with
    | vouch =>
      exact mirrors_vouch hY hF plays blind plain reads known le told
    | _ => obtain ⟨π, hπ, rfl⟩ := id blind; exact idle rfl rfl rfl
  | signer =>
    cases c with
    | request =>
      exact mirrors_request blind plain reads le known told
    | «open» =>
      exact mirrors_open blind plain told
    | answer =>
      exact mirrors_answer hY hF plays blind plain reads le known told
    | forget =>
      exact mirrors_forget blind told
    | _ => obtain ⟨π, hπ, rfl⟩ := id blind; exact idle rfl rfl rfl
  | gone =>
    cases c with
    | _ => obtain rfl : x' = _ := id blind; exact idle rfl rfl rfl

end Refine.RangeKeys.Code
