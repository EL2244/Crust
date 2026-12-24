import Bridge.Proof.Answer
import Bridge.Proof.Group
import Bridge.Proof.Family
/-! The reduction wins whenever the adversary does. -/
noncomputable section
namespace Bridge
open Threshold Threshold.Moulin Skel Function Classical
open Common.Threshold (Command Note Log Config Event Model Move Goal onOracles)
variable {Ξ σ : Type} {m₀ : Machine XQ σ} {m : Ξ → Machine XQ σ} {W : Moulin.Num → Com} {verify : Bytes → Bytes → Bytes → Orc (Option Bool)}
variable {g : Config (scheme m₀ m W verify)} {t : Track m₀ m W verify} {w : World σ} {i : Id} {run : ℕ} {x : Input Ξ}

/-! ## The end of the game -/

theorem key_length : P.pkLen + 1 = 33 + 320 * P.k := by decide +kernel
theorem honest_iff {w : Log (scheme m₀ m W verify)} {h c} : (model m₀ m W verify).Honest w h c ↔ ¬ w.Corrupt c := by
  simp [Model.Honest, Log.Party, model, Model.static]
theorem Good.ends (h : Good g t w) (hW : ∀ d, (W d).Fit) {f : Forged Ξ} (born : g.log.Born f.origin)
    (new : ∀ d, ¬ (model m₀ m W verify).Trivial g.log g.log.Approved false ⟨f.origin.key, com (plain W) d⟩ f.msg 1)
    (named : ∀ i, ¬ (g.state i).misnamed) :
    ¬ w.NoGood W ∧ w.Born m₀ (Octets.nat f.origin.key) ∧ ¬ w.Signed W (Octets.nat f.origin.key) (Octets.nat f.msg) := by
  refine ⟨fun k => ?_, ?_, fun k => ?_⟩
  · obtain ⟨p, a, q, b, c, d, e⟩ := forked hW h.said k
    exact e (congrArg _ (List.inj_on_of_nodup_map h.fresh a b (Prod.ext c d)))
  · obtain k | ⟨c, -, j, -, n, aux, k, k'⟩ := born
    · exact k.elim
    obtain ⟨p, e, r⟩ | ⟨r, e⟩ := h.noted j n _ k'
    · have s := h.shown j n
      cases e' : t.procs j n with
      | none => simp [e, e'] at s
      | some y => exact ⟨p, List.mem_of_getElem? ((h.place _ _ _ e').trans e), r.1, by
          have := r.2; rwa [key_length] at this⟩
    · cases h.once _ _ _ _ k e
  · obtain ⟨d, L, nd, len, k⟩ := approved k
    refine new d (len.trans ?_)
    rw [← List.toFinset_card_of_nodup nd, ← Finset.card_image_of_injective _ (Prod.mk_right_injective d)]
    refine Finset.card_le_card fun c hc => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨lt, k⟩ := k j (List.mem_toFinset.1 hj)
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 lt), ?_⟩
    by_cases bad : j ∈ (W d).bad
    · exact .inr (by rw [honest_iff, not_not]; exact (h.bad _).2 bad)
    obtain ⟨A, a, b⟩ := k ⟨lt, bad⟩
    obtain z | ⟨n, r, s, e1, e2, e3⟩ := h.begun _ b a
    · exact absurd z (named _)
    have inj : Injective Octets.nat := List.map_injective_iff.2 Fin.val_injective
    exact .inl ⟨r, ⟨by rw [e1, inj e2], inj e3⟩, _, rfl, n, s⟩

variable (m₀ m W verify) in
/-- The goal runs the verifier, and a win implies the conditions of unexcused. -/
def Sound (win : Goal (scheme m₀ m W verify) (Forged Ξ)) : Prop := ∀ f g, (∀ i, g.log.Corrupt i ↔ i.2 ∈ (W i.1).bad) →
  ∃ φ : Prop → Prop, win f g = ((scheme m₀ m W verify).verify () f.origin.key f.msg f.sig).bind (fun v => .ret (φ v)) ∧
    ∀ v, φ v → v ∧ g.log.Born f.origin ∧
      ∀ d, ¬ (model m₀ m W verify).Trivial g.log g.log.Approved false ⟨f.origin.key, com (plain W) d⟩ f.msg 1
theorem sound_unexcused : Sound m₀ m W verify (unexcused m₀ m W verify) := fun _ _ _ => ⟨_, rfl, fun _ h => h⟩
theorem sound_atHome (hW : ∀ d, (W d).Fit) : Sound m₀ m W verify (atHome m₀ m W verify) := fun f g bad => by
  refine ⟨_, by simp only [atHome, Model.unapproved, Model.forged, Model.valid, bind_eq, assoc]; rfl, ?_⟩
  rintro v ⟨⟨⟨a, b, -⟩, c⟩, e⟩
  refine ⟨a, b, fun d k => ?_⟩
  by_cases o : f.origin = ⟨f.origin.key, com (plain W) d⟩
  · exact c _ (o ▸ .first) k
  refine absurd (le_trans k ?_) (few (hW d)).not_ge
  refine le_trans (Finset.card_le_card (t := (W d).bad.toFinset.image (d, ·)) fun p hp => ?_) (Finset.card_image_le.trans (List.toFinset_card_le _))
  obtain ⟨h1, ⟨r, ⟨r1, r2⟩, r3⟩ | h2⟩ := Finset.mem_filter.1 hp
  · exact absurd ((e p r r3 (by rw [r1]) r2).symm.trans r1) o
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h1
    rw [honest_iff, not_not] at h2
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.2 ((bad _).1 h2))

/-! ## The play -/
variable [Inhabited Ξ]

theorem Par.wins {Q A α β : Type} {R : α → β → Prop} {T : Prog Q A α} {T' : Prog Q A β} (h : Par R T T') {f}
    (hf : ∀ a b, R a b → Wins (f a)) : Wins (T.bind f) := by
  induction h with
  | ret r => exact hf _ _ r
  | ask _ ih => exact ih
  | coin d _ ih => exact ⟨d, ih⟩
variable (m₀ m W verify) in
/-- The rest of Moulin/Game from the world w. -/
def rest (B : Prog (Cmd XQ × Ξ) Ans Forgery) (w : World σ) : Orc Bool :=
  (B.via (fun w c => step (m c.2) W w c.1) w).bind fun r => won m₀ W r.2 verify r.1
theorem rest_ask (c k) : rest m₀ m W verify (.ask c k) w = (step (m c.2) W w c.1).bind fun r => rest m₀ m W verify (k r.1) r.2 :=
  bind_assoc' ..
theorem wins_rest (hm : Family m₀ m) {B} (h : Whole B) (f : w.flag = true) : Wins (rest m₀ m W verify B w) := by
  induction B generalizing w with
  | ret a => show Wins (won ..); rw [won, if_pos f]; rfl
  | ask c k ih => rw [rest_ask]; exact (flagged (hm _).2 f _).wins fun r _ e => ih _ (h _) e
  | coin d k ih => exact ⟨h.1, fun b => ih b (h.2 b) f⟩
theorem whole_relay (x : Move (scheme m₀ m W verify)) (t) : Whole (relay x t) := by
  cases x <;> simp only [relay]
  · intro a; cases a <;> trivial
  all_goals repeat' split
  all_goals first | trivial | exact fun _ => trivial
theorem whole_down {α : Type} {A : Common.Prog (Move (scheme m₀ m W verify)) Move.Reply α} (h : Rational A) (t) : Whole (down A t) := by
  induction A generalizing t with
  | ret a => trivial
  | draw p k ih => exact ⟨by rw [dif_pos h.1]; exact mass_of_pmf h.1.choose_spec, fun b => ih b (h.2 b) t⟩
  | ask x k ih => exact (whole_relay x t).bind fun r => ih _ (h _) _
abbrev out (f : Forged Ξ) : Forgery := (f.origin.key, f.msg, f.sig)

theorem follows (hm : Family m₀ m) (hv : ∀ k M s, Whole (verify k M s)) (hW : ∀ d, (W d).Fit) {win} (hw : Sound m₀ m W verify win)
    {A : Common.Prog (Move (scheme m₀ m W verify)) Move.Reply (Forged Ξ)} (hA : Rational A) (h : w.flag = true ∨ Good g t w) :
    Dom ((A.serve (model m₀ m W verify).answer g).bind fun r => named m₀ m W verify win r.1 r.2)
      (rest m₀ m W verify ((down A t).map out) w) := by
  induction A generalizing g t w with
  | ret f =>
    obtain h | h := h
    · exact .sure (wins_rest hm trivial h)
    obtain ⟨φ, e, k⟩ := hw f g h.bad
    show Dom ((win f g).bind _) (won ..)
    rw [e, won]
    split
    · exact .sure rfl
    simp only [assoc, Functor.map, Function.comp_def]
    split
    · exact (whole_par (hv ..)).dom fun a b e => .ret fun z => by obtain ⟨_, ⟨⟩, z⟩ := (k _ z.1).1; simpa [← e] using z
    · rename_i n
      refine .lost ?_
      generalize up _ = T
      induction T with
      | ret a => exact fun z => n (h.ends hW (k _ z.1).2.1 (k _ z.1).2.2 z.2)
      | draw _ _ ih => exact ih
      | ask _ _ ih => exact ih
  | draw p k ih =>
    refine .both (d := if h : ∃ d, p.map some = pmf d then h.choose else .zero) ?_ fun b => ih b (hA.2 b) h
    rw [dif_pos hA.1]; exact hA.1.choose_spec
  | ask x k ih =>
    obtain h | h := h
    · exact .sure (wins_rest hm ((whole_down hA t).map _) h)
    have go (r g t w) (h : w.flag = true ∨ Good g t w) := ih r (g := g) (t := t) (w := w) (hA r) h
    rw [Common.Prog.serve, assoc, down, Prog.map, bind_assoc']
    cases x with
    | oracle q => exact .ask fun y => go y g t w (.inr h)
    | corrupt j =>
      simp only [Model.answer, model, Model.static, false_and, if_false]
      exact go none g t w (.inr h)
    | step j n x =>
      by_cases a : ¬ g.log.Corrupt j ∧ (model m₀ m W verify).allows g.log j n x ∧ (x.isLeft → ∀ c, ¬ g.log.Started j n c)
      · by_cases f : Fits (plain W) j n x
        · rw [answer_step a f]
          simp only [relay, h.log, if_pos a, if_pos f, Prog.bind, rest_ask]
          refine .left fun _ => ?_
          rw [assoc]
          refine (effect (hm _).2 (mt (h.bad j).2 a.1) (fits_own f) (h.near f a.2.2)).dom fun r r' e => ?_
          have e1 : r'.1 = r.1 := let ⟨_, _, e, _⟩ := e; e
          rw [e1]
          obtain z | ⟨z, z'⟩ := h.effected hm f a.2.1 a.2.2 e
          · exact .sure (wins_rest hm ((whole_down (hA _) _).map _) z)
          · rw [z]
            have : (t.after j (handle n (move x).1) (move x) (events r.1)).log = g.log := by
              rw [← h.log, Track.after]; repeat' split
              all_goals rfl
            rw [this]
            exact go _ _ _ _ (.inr z')
        · simp only [relay, Model.answer, if_pos (h.log ▸ a), if_pos a, Party.act, if_neg f]
          refine .left fun _ => ?_
          have := go (some (.seen [], [])) _ _ _ (.inr (h.refused (a := .seen []) a.2.2))
          refine cast (congrArg (Dom · _) ?_) this
          show _ = (Common.Prog.serve ..).bind _
          congr; exact Subsingleton.elim ..
      · simp only [relay, Model.answer, if_neg (h.log ▸ a), if_neg a]
        exact go none g t w (.inr h)
    | ideal c x =>
      by_cases a : ∀ i ∈ c, g.log.Corrupt i
      · simp only [relay, Model.answer, h.log, if_pos a]
        have n : ¬ ∃ i ∈ c, ¬ g.log.Corrupt i := fun ⟨i, b, k⟩ => k (a i b)
        have kk : t.keys = g.shared.keys := h.keys'.trans h.keys.symm
        rcases c with _ | j
        · simp only [Board.serve, if_neg n, kk]; exact go _ g t w (.inr h)
        have b := a j rfl
        cases x with
        | read => simp only [Board.serve, if_neg n, kk]; exact go _ g t w (.inr h)
        | post _ _ => simp only [Board.serve, if_neg n, kk, if_pos b]; exact go _ g t w (.inr h)
        | claim key =>
          have nh : ¬ Honest W j := fun z => z.2 ((h.bad j).1 b)
          simp only [Board.serve, if_neg n, kk, Prog.bind, rest_ask, step, b, nh, true_and, not_false_eq_true, h.keys]
          split
          · rename_i z
            simp only [if_pos (show w.ek j = none ∧ key.length = ekLen from z)]
            refine go _ _ _ _ (.inr ?_)
            exact { h with log := rfl, keys := (upd_eq ..).symm, keys' := (upd_eq ..).symm }
          · rename_i z
            simp only [if_neg (show ¬ (w.ek j = none ∧ key.length = ekLen) from z), h.keys]
            exact go (some ⟨w.ek, []⟩) g { t with log := g.log, keys := w.ek } w (.inr { h with log := rfl, keys' := rfl })
      · simp only [relay, Model.answer, h.log, if_neg a]
        exact go none g t w (.inr h)

omit [Inhabited Ξ] in
theorem good_start : Good (m₀ := m₀) (m := m) (W := W) (verify := verify) ⟨⟨(), (corrupt W).toList.map .corrupt⟩, fun _ => {}, ⟨fun _ => none, []⟩⟩
    { log := ⟨(), (corrupt W).toList.map .corrupt⟩ } (start σ) := by
  refine ⟨rfl, fun i => ?_, rfl, rfl, fun _ => rfl, fun _ => rfl, by simp [start], rfl, fun _ _ => rfl, nofun, nofun, nofun, ?_, ?_, nofun,
    List.nodup_nil, nofun, nofun⟩
  · obtain ⟨d, j⟩ := i; simp [Log.Corrupt, corrupt]
  · simp [Log.Started]
  · simp [Log.Noted]

theorem counts {α : Type} {cost : Cmd XQ × Ξ → ℕ} {o} (h : ∀ x c, Sends x c → cost c ≤ (o x).toNat)
    {A : Common.Prog (Move (scheme m₀ m W verify)) Move.Reply α} {n} (k : A.Calls o n) (t) {β} (f : α → β) : ((down A t).map f).Budget cost n := by
  induction A generalizing n t with
  | ret a => trivial
  | draw p _ ih => exact fun b _ => ih b (k b) t
  | ask x _ ih =>
    have go (r t c) (s : Sends x c) := (ih r (k.2 r) t).mono (m := n - cost c) (by have := h x c s; omega)
    have le (c) (s : Sends x c) := (h x c s).trans k.1
    have go' (r t) := (ih r (k.2 r) t).mono (m := n) (by omega)
    rw [down, Prog.map, bind_assoc']
    cases x <;> simp only [relay]
    · exact ⟨le _ rfl, fun a => by cases a <;> exact go _ _ _ rfl⟩
    all_goals repeat' split
    all_goals first | exact go' _ _ | exact ⟨le _ ⟨_, rfl⟩, fun _ => go _ _ _ ⟨_, rfl⟩⟩ | exact ⟨le _ rfl, fun _ => go _ _ _ rfl⟩

omit [Inhabited Ξ] in
theorem game_eq (C : Finset Id) (win : Goal (scheme m₀ m W verify) (Forged Ξ)) (A) : (model m₀ m W verify).game C win A =
    ((A ((), fun i => if i ∈ C then some {} else none)).serve (model m₀ m W verify).answer
      ⟨⟨(), C.toList.map .corrupt⟩, fun _ => {}, ⟨fun _ => none, []⟩⟩).bind fun r => win r.1 r.2 := by
  show (Common.Prog.serve ..).bind _ = _
  congr!

theorem budget_zero {Q A α : Type} {c : Q → ℕ} {T : Prog Q A α} (h : T.Budget (fun x => min (c x) 1) 0) : T.Budget c 0 := by
  induction T with
  | ret => trivial
  | ask x k ih => exact ⟨by have := h.1; dsimp only at this; omega, fun a => by simpa using ih a (by simpa using h.2 a)⟩
  | coin d k ih => exact fun b s => ih b (h b s)

omit [Inhabited Ξ] in
theorem contained : Contained := fun Ξ σ _ m₀ m W verify A => by
  refine ⟨fun hm hv hW hA win hw => ?_, fun cost o n h k => counts h k _ _, fun cost o h k => budget_zero (counts (fun x c s => ?_) k _ _)⟩
  swap
  · by_cases e : cost c = 0
    · simp [e]
    · simp [h x c s e]
  rw [Model.adv, played, game_eq]
  refine Dom.le (follows hm hv hW ?_ hA (.inr good_start))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  exacts [sound_unexcused, sound_atHome hW]
theorem onProgram : OnProgram := fun code W A =>
  have h := contained Unit _ (codeMachine code) (fun _ => codeMachine code) W Fips.verify A
  ⟨fun hW hA win hw => played_one .. ▸ h.1 (family_code code) whole_verify hW hA win hw,
    fun cost o n a b => budget_mapQ (h.2.1 (fun c => cost c.1) o n a b)⟩
theorem counted : Counted := fun _ _ _ _ _ _ _ cost h x c s => by
  have one (c) : cost c ≤ (decide (cost c ≠ 0)).toNat := by
    have : cost c ≤ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Cmd.isXof, Cmd.isCall, Cmd.isMake, Cmd.isKeyRun, Cmd.isKeygen] <;>
        repeat' split
      all_goals omega
    by_cases e : cost c = 0 <;> simp [e, this]
  have aim (g c) : cost (aimed g c) = cost c := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> cases c <;> rfl
  unfold Sends at s
  split at s
  · subst s; exact one _
  · obtain ⟨g, rfl⟩ := s; exact (aim ..).trans_le (one _)
  · subst s; exact one _
  · exact s.elim
theorem fixed_up {α β : Type} {O : XQ → E2E.Y} {T : Orc α} {v : α} (h : Gives O T v) (f : Option α → β) :
    Common.fixed O (f <$> up T) = .pure (f (some v)) := by
  induction T with
  | ret a => cases h; rfl
  | ask q k ih => exact ih _ h
  | coin => exact h.elim
theorem judged (h : SameVerify) : Judged := fun _ _ _ _ _ O b pk M s hb hM => by
  have := h O b pk M s hb
  rw [if_neg fun k => hM k.2] at this
  exact (fixed_up this _).trans (by simp)

end Bridge
