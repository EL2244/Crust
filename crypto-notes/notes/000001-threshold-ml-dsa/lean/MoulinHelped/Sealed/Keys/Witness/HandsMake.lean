import MoulinHelped.Sealed.Keys.Witness.AmongRounds
import MoulinHelped.Sealed.Keys.Witness.Once
import MoulinHelped.Witness.Runs.RestKey
import MoulinHelped.Witness.Runs.MoreZero
/-! # A key generation among the machines of one committee -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority
open MoulinHelped.Sessions (types pairOf Need Mac Memory Out Batch Phase hear send)
open MoulinHelped.Sealed.Seen (wants needsAt tagsAt Stand On sent each_after put_at)
open MoulinHelped.Witness (servedLog EveryL Served L V D own' nextBody Calm lq lateAt LCalm lateSpread lateView lateGot Calm1L keyQ)
open Shared.Games Moulin.Proof
variable {G : Setup} {W : Wire G} {o : Tables G} {dec : Bytes → Inner G} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G}
  {N n d p : ℕ} {c : Config (layered W)} {x : Dig × (Party G → Said G)} {th rid : Dig} {i : Party G} {t : Task G} {M : Task G → Dig → Prop}
  {u : Party G → OutputShares} {D₀ : Transcript G}

/-- The values y at the parties of s, and z at the others. -/
def within {γ : Type} (s : Finset (Party G)) (z : γ) (y : Party G → γ) (j : Party G) : γ := if j ∈ s then y j else z
theorem Now.mono {P P' : Party G → Memory G → Prop} {v b b' E E' R R' Z Z'} (h : Now o dec p t rid d M P v b E R Z c x)
    (hP : ∀ i ∈ everyone t, ∀ m, P i m → P' i m) (hb : b = b') (hE : E = E') (hR : R = R') (hZ : Z = Z') : Now o dec p t rid d M P' v b' E' R' Z' c x := by
  subst hb hE hR hZ
  exact ⟨h.tidy, fun i u v => let ⟨a, h₁, h₂, h₃, h₄⟩ := h.seat i u v; ⟨a, h₁, h₂, hP i u _ h₃, h₄⟩, h.carry, h.recs, h.free, h.line, h.said⟩
/-- After the commit point party j holds the values u j and has sent the first message of q j. -/
def Holding (u : Party G → OutputShares) (q : Party G → PostCommit G (Option ReadyBatch)) (j : Party G) (m : Memory G) : Prop :=
  ∃ a s k, m.batch.isSome ∧ m.phases 0 = some a ∧ a.party = j ∧ a.own = u j ∧ q j = .send s k ∧ On a s k
theorem late_inner {q q' : Party G → PostCommit G (Option ReadyBatch)} {m : Memory G} (hd : ¬ Departs i t) (h : Holding u q i m) {P} (ev : EveryL P Served (q i)) {v y handed l z}
    {b b' : Party G → Message G} {E E' : Party G → Finset (Party G)}
    (e : ∀ s k, q i = .send s k → l = (if s.spread then handed false else y.list) ∧ b i = s.body (u i) ∧ l i = (b i).entry i ∧
      (∀ j ∈ s.echo, j ∈ E j ∧ l j = (b j).entry i) ∧ q' i = (servedLog (ora o) (k y l)).2 ∧ z = firstStore (u i) (servedLog (ora o) (k y l)).1)
    (e' : ∃ s k, q' i = .send s k ∧ E' i = s.echo ∧ b' i = s.body (u i)) (slim : Narrow (b' i)) :
    ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits ∧ ∃ m', (∀ th', eval (needsAt (inner o) i (bare G i) rid th th')
      (replied i t m v rid 0 y handed fun j => tagsAt (inner o) 0 th E b j i) = ((.sent (b' i), tagsAt (inner o) 0 th' E' b' i), m', z)) ∧
      m'.batch.isSome ∧ Narrow (b' i) ∧ Holding u q' i m' := by
  obtain ⟨a, s, k, hb, hp, hi, ow, eq, hon⟩ := h
  obtain ⟨e₁, e₂, e₃, e₄, e₅, rfl⟩ := e s k eq
  obtain ⟨s', k', f₁, f₂, f₃⟩ := e'
  rw [eq] at ev
  refine ⟨by simp [Proc.waits, hp, hon.1], { m with phases := update m.phases 0 (some ⟨a.party, ⟨t, y :: a.transcript.past⟩, a.own,
    (s', s'.body a.own) :: a.log, some k', a.result⟩) }, fun th' => ?_, hb, slim, _, s', k', hb, put_at .., hi, ow, f₁, rfl, rfl⟩
  rw [late_step hd hp hi hon e₁ (by rw [e₂, ow]) e₃ e₄]
  refine (eval_onward (s := s') (k := k') { a with transcript := ⟨t, y :: a.transcript.past⟩, wait := none } (ev.2 _ _) (e₅.symm.trans f₁) hi f₂
    (b := b') (by rw [f₃, ← ow])).trans ?_
  dsimp only; rw [show firstStore a.own = firstStore (u i) by rw [ow]]
theorem on_lq {B P g S} {q₀ : Party G → PostCommit G (Option ReadyBatch)} (j) (h : EachOn B P (q₀ j)) : ∀ n, EachOn B P (lq g t S u q₀ n j)
  | 0 => on_served _ h
  | n + 1 => by
    have ih : EachOn B P (lq g t S u q₀ n j) := on_lq j h n
    cases e : lq g t S u q₀ n j with
    | send s k => rw [e] at ih; rw [Witness.lq_succ_of_fly _ _ _ _ _ e]; exact on_served _ (ih.2 _ _)
    | _ => rw [show lq g t S u q₀ (n + 1) j = lq g t S u q₀ n j by simp only [lq] at e ⊢; rw [lateAt, e]]; exact ih
theorem mute_finish (t : Task G) (i sid no of) : EachOn (· = 0) (fun b => b.toCoordinator = 0) (keygenFinish t i sid no of) := by
  have lst (s e x st) : EachOn (· = (0 : OutputShares)) (fun b : Message G => b.toCoordinator = 0) (listing i s e x st : PostCommit G _) :=
    ⟨fun _ _ => rfl, fun _ _ => trivial⟩
  unfold keygenFinish openChecked openBatched
  refine (on_exchange fun _ _ => rfl).bind fun ⟨r, _⟩ => ?_
  refine EachOn.bind ((lst _ _ _ _).bind fun _ => (on_fitted ..).bind fun _ => trivial) fun ω => ?_
  refine EachOn.bind (fun _ => trivial) fun A => EachOn.bind (fun _ => trivial) fun g => EachOn.bind (EachOn.bind (on_exchange fun o u => ?_) fun ⟨_, l⟩ =>
    (on_fitted ..).bind fun own => (lst _ _ _ _).bind fun _ => (on_fitted ..).bind fun _ => trivial) fun ⟨_, _⟩ =>
      (on_require _).bind fun _ => (on_require _).bind fun _ => EachOn.bind ?_ fun _ _ => ⟨fun _ _ => rfl, fun _ _ _ => trivial⟩
  swap
  · have one (x z) : EachOn (· = (0 : OutputShares)) (fun b : Message G => b.toCoordinator = 0)
        (do pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers x z)) 0) : PostCommit G Vals) :=
      (lst _ _ _ _).bind fun _ => (on_fitted ..).bind fun _ => trivial
    unfold tagTest
    exact (one _ _).bind fun _ => (one _ _).bind fun _ => (one _ _).bind fun _ => (one _ _).bind fun _ => on_require _
  subst u; funext k; simp [cut, publicVectorShares, ofP, Moulin.Engine.nth, both, ringMul]
theorem view_on (S : Finset (Party G)) (hs : t.slots = 0) (q : Party G → PostCommit G (Option ReadyBatch)) {sp} (e : sp = decide (lateSpread S q)) (j) :
    (lateView t S u q).broadcast = common t sp (fun j => Sealed.Seen.bodyOf (q j) (u j)) {} ∧
      lateGot t S u q j = if sp then handedTo t sp (fun j => Sealed.Seen.bodyOf (q j) (u j)) j false else (common t sp (fun j => Sealed.Seen.bodyOf (q j) (u j)) {}).list := by
  subst e
  have e : lateView t S u q = Witness.honest t (decide (lateSpread S q)) (fun j => Sealed.Seen.bodyOf (q j) (u j)) {} :=
    congrArg (Witness.honest t _ · {}) (funext fun j => by cases q j <;> rfl)
  have : (lateView t S u q).broadcast = common t (decide (lateSpread S q)) (fun j => Sealed.Seen.bodyOf (q j) (u j)) {} := by
    simp only [e, Witness.honest, formReply, if_pos hs]; rfl
  refine ⟨this, ?_⟩
  rw [lateGot, this, e]; simp only [decide_eq_true_eq]; rfl

theorem all_born : everyone (born G) = (born G).parties := union_empty _
theorem tag_born (d) : tagging (born G) d = everyone (born G) := by
  rw [all_born]; show taggers _ d = _; unfold taggers; split_ifs <;> rfl
theorem joint_born (all : (born G).dealers.toFinset = (born G).parties) (sp) (b : Party G → Message G) :
    joint (born G) (everyone (born G)) sp (within (everyone (born G)) {} b) = common (born G) sp b {} := by
  refine congrArg₂ (fun s l => ({ sum := s, list := l } : Broadcast G)) ?_ (funext fun j => ?_)
  · rw [all]; exact sum_congr all_born fun j m => by rw [within, if_pos (all_born ▸ m)]
  · by_cases u : j ∈ (born G).parties <;> simp [within, all_born, u]
attribute [local irreducible] Plan.engine
/-- The premises on the table, the code and the course of the run. -/
structure FitOn (W : Wire G) (o : Tables G) (dec) (T : Table G) (δ) (r : ℕ → Broadcast G) (N : ℕ) : Prop where
  (flat : Flat o) (all : (born G).dealers.toFinset = (born G).parties) (honest : G.corrupt = ∅) (wire : W.Undoes dec) (wide : ∀ x, wideOf (o (.inr (.wide x))) = 0)
  (calm : Calm (born G) T δ r N) (bare : ∀ n ≠ 0, r n = {}) (engine : ∀ i, Each Narrow ((born G).plan.engine (born G) i))
theorem early_on (h : FitOn W o dec T δ r N) (h0 : n ≠ 0) (hn : n < N) (mi : i ∈ everyone (born G)) {m v} (u : Early T δ r n i m) :
    let t := born G; let b := within (everyone t) {} (bodies T δ r n)
    ∃ a' : Batch G, a'.party = i ∧ a'.transcript.past.length = n + 1 ∧ a'.own = own' t T δ i ∧ ∀ th',
      let z := eval (needsAt (inner o) i (bare G i) 0 th th') (replied i t m v 0 0 (joint t (everyone t) false b) (handedTo t false b i)
          fun j => tagsAt (inner o) 0 th (within (everyone t) ∅ (tagSets T δ r n)) b j i)
      (∀ s k, Witness.after t i (L t T δ r (n + 1)) = .send s k → let y := eval (needsAt (inner o) i (bare G i) 0 th th') (send t false a' (.send s k))
        z = (y.1, { batch := some y.2 }, none)) ∧
      ∀ κ, Witness.after t i (L t T δ r (n + 1)) = .done κ → z = eval (needsAt (inner o) i (bare G i) 0 th th') (entered i t m v 0 0 a' κ) := by
  intro t b
  rw [show joint t (everyone t) false b = _ from joint_born h.all false _]
  have mi' : i ∈ t.parties := all_born ▸ mi
  have bj (j) (m : j ∈ t.parties) : b j = bodies T δ r n j := if_pos (all_born ▸ m)
  obtain ⟨x, s, k, e, hi, len, ow, af, hon⟩ := u
  have body (j s k) (e : Witness.after t j (L t T δ r n) = .send s k) : bodies T δ r n j = s.body (own' t T δ j) := by simp only [bodies, nextBody, t, e]
  have cm : common t false (bodies T δ r n) {} = (V t T δ r n).broadcast := by rw [← h.bare n h0]; rfl
  have nx : k (common t false (bodies T δ r n) {}) (common t false (bodies T δ r n) {}).list = Witness.after t i (L t T δ r (n + 1)) := by
    rw [Witness.after_succ, af, cm]; exact (PartySteps.after_nil _).symm
  have own : b i = s.body x.own := by
    rw [bj i mi', body i s k af, ow, ownAt]; split_ifs with u
    · subst u
      obtain ⟨k', u⟩ := Witness.after_one t T δ r i rfl
      cases af.symm.trans u; rfl
    · rfl
  obtain ⟨s₁, k₁, e₁, sp, sub⟩ := h.calm.fly n hn i mi'
  cases af.symm.trans e₁
  have lst (j) (m : j ∈ t.parties) : (common t false (bodies T δ r n) {}).list j = (bodies T δ r n j).entry j := if_pos ⟨m, nofun⟩
  have := fun th' => early_step (o := o) (t := t) (v := v) (w := 0) (rid := 0) (th := th) (th' := th') (y := common t false (bodies T δ r n) {})
    (handed := handedTo t false b i) (E := within (everyone t) ∅ (tagSets T δ r n)) e hi hon sp own ((lst i mi').trans (by rw [bj i mi'])) ?_ (u := own' t T δ i) ?_
  · rw [nx] at this
    exact ⟨⟨x.party, ⟨t, common t false (bodies T δ r n) {} :: x.transcript.past⟩, own' t T δ i, x.log, none, x.result⟩, hi, congrArg (· + 1) len, rfl, this⟩
  · intro j m
    have mj := sub m
    obtain ⟨s', k', e', -, -⟩ := h.calm.fly n hn j mj
    refine ⟨by
      rw [within, if_pos (all_born ▸ mj)]
      simp only [tagSets, Sealed.Seen.echoOf, show Witness.after (born G) j _ = _ from e', ← h.calm.echo n hn i mi' j mj _ _ _ _ af e', m], ?_⟩
    rw [lst j mj, bj j mj, body j s' k' e']
    by_cases u : n = 1
    · subst u
      obtain ⟨_, u⟩ := Witness.after_one t T δ r j rfl
      cases e'.symm.trans u; rfl
    · rw [← h.calm.entry n hn j mj _ _ e' i, Witness.own_ge_two t T δ r h.honest (by omega) j rfl]
  · rw [len, ow, ownAt, Task.hands_plain rfl]
    by_cases u : n = 1
    · subst u
      simp only [if_true]
      refine congrArg₂ (PartyState.mk _) (funext₂ fun z j => ?_) (if_neg fun v => v.2 rfl)
      show _ = (b j).deal z i
      by_cases mj : j ∈ t.parties
      · rw [bj j mj, bodies, Witness.nextBody_one t T δ r _ j rfl]; rfl
      · rw [show b j = {} from if_neg (all_born ▸ mj)]
        exact if_neg fun v => mj (h.all ▸ List.mem_toFinset.2 v.1)
    · simp only [u, if_false]; rfl
theorem not_batch (S key K) : born G ≠ .batch S key K := fun e => nomatch e
theorem not_ends (i d) : ¬ Ends (born G) i d := fun ⟨⟨_, _, _, e⟩, _⟩ => nomatch e
variable (o dec M T δ r) in
abbrev BeforeOn (n : ℕ) := Now (W := W) o dec 0 (born G) 0 n M (Early T δ r n) 0 (within (everyone (born G)) {} (bodies T δ r n))
  (within (everyone (born G)) ∅ (tagSets T δ r n)) (fun _ => []) fun _ => none
theorem before_on (h : FitOn W o dec T δ r N) (hM : M (born G) 0) (h0 : n ≠ 0) (hn : n + 1 < N) (b : BeforeOn o dec T δ r M n c x) :
    ∃ x' c', ran o (roundOn W dec 0 (born G) false x) c = (x', c') ∧ BeforeOn o dec T δ r M (n + 1) c' x' := by
  refine round_on (z := fun _ => none) h.flat h.wire h.wide not_batch hM (tag_born _) (tag_born _) (not_ends · _) b false (fun i mi m u => ⟨u.waits, ?_⟩)
    fun j mj => ⟨if_neg mj, if_neg mj, rfl⟩
  obtain ⟨s, k, e, -⟩ := h.calm.fly (n + 1) hn i (all_born ▸ mi)
  have body : within (everyone (born G)) {} (bodies T δ r (n + 1)) i = s.body (own' (born G) T δ i) := by simp only [within, if_pos mi, bodies, nextBody, e]
  obtain ⟨a', hi, len, ow, z⟩ := early_on (th := x.1) (v := 0) h h0 (by omega) mi u
  refine ⟨{ batch := some { a' with wait := some k, log := (s, s.body a'.own) :: a'.log } }, fun th' => ((z th').1 _ _ e).trans ?_, rfl, ?_,
    _, s, k, rfl, hi, len, by rw [ownAt, if_neg (by omega)]; exact ow, e, rfl, rfl⟩
  · rw [sent keyed_bare false hi (E := within (everyone (born G)) ∅ (tagSets T δ r (n + 1))) (b := within (everyone (born G)) {} (bodies T δ r (n + 1)))
      (by simp only [within, if_pos mi, tagSets, Sealed.Seen.echoOf, e]) (by rw [body, ow])]
  · obtain ⟨γ, v⟩ := after_engine (T := T) (δ := δ) (r := r) (n := n + 1) (by omega) i
    have := each_after (h.engine i) γ; rw [← v, e] at this; rw [body]; exact this.1 _
theorem befores_on (h : FitOn W o dec T δ r N) (hM : M (born G) 0) (b : BeforeOn o dec T δ r M 1 c x) : ∀ k, k + 1 < N →
    ∃ x' c', ran o (roundsOn W dec 0 (born G) k x) c = (x', c') ∧ BeforeOn o dec T δ r M (k + 1) c' x'
  | 0, _ => ⟨x, c, rfl, b⟩
  | k + 1, hn => by
    obtain ⟨x', c', e, b'⟩ := befores_on h hM b k (by omega)
    obtain ⟨x'', c'', e', b''⟩ := before_on h hM (Nat.succ_ne_zero _) hn b'
    exact ⟨x'', c'', (ran_then o e).trans e', b''⟩
variable (o u D₀) in
abbrev course (n : ℕ) := lateAt (ora o) (born G) (born G).parties u (keyQ (born G) D₀) n
variable (o u D₀) in
abbrev stage (n : ℕ) := lq (ora o) (born G) (born G).parties u (keyQ (born G) D₀) n
variable (o dec M u D₀) in
abbrev AfterOn (n d : ℕ) := Now (W := W) o dec 0 (born G) 0 d M (Holding u (stage o u D₀ n)) 0
  (within (everyone (born G)) {} fun j => Sealed.Seen.bodyOf (stage o u D₀ n j) (u j)) (within (everyone (born G)) ∅ fun j => Sealed.Seen.echoOf (stage o u D₀ n j))
theorem slim_stage {j s k} (e : stage o u D₀ n j = .send s k) (brief : Brief (u j)) : Narrow (s.body (u j)) := by
  have := on_lq (g := ora o) (t := born G) (S := (born G).parties) (u := u) (q₀ := keyQ (born G) D₀) j ((on_finish _ _ _ _ _).bind fun _ => trivial) n
  rw [show lq _ _ _ _ _ _ _ = _ from e] at this; exact this.1 _ brief
theorem commit_on (h : FitOn W o dec T δ r (n + 1)) (hM : M (born G) 0) (h0 : n ≠ 0) {κ : PrepResult G}
    (done : ∀ j ∈ (born G).parties, Witness.after (born G) j (L (born G) T δ r (n + 1)) = .done κ)
    (hu : ∀ j ∈ (born G).parties, u j = κ.out j (own' (born G) T δ j) + Pi.single .pad (padOver j (born G).parties (own' (born G) T δ j).streams .online))
    (sid : (D₀.reply 1).sid = 0) (brief : ∀ j ∈ (born G).parties, Brief (u j)) (b : BeforeOn o dec T δ r M n c x) :
    ∃ x' c', ran o (roundOn W dec 0 (born G) false x) c = (x', c') ∧ AfterOn o dec M u D₀ 0 (n + 1) (fun _ => []) (fun _ => none) c' x' := by
  refine round_on (z := fun _ => none) h.flat h.wire h.wide not_batch hM (tag_born _) (tag_born _) (not_ends · _) b false (fun i mi m v => ⟨v.waits, ?_⟩)
    fun j mj => ⟨if_neg mj, if_neg mj, rfl⟩
  have mi' : i ∈ (born G).parties := all_born ▸ mi
  obtain ⟨s, k, e, -⟩ := Witness.keyQ_fly (born G) D₀ i
  have e₀ : stage o u D₀ 0 i = .send s k := by simp only [stage, lq, lateAt, e]; rfl
  have q : ((fun _ => none) <$> keygenFinish (born G) i 0 (code 0) (code 0) : PostCommit G (Option ReadyBatch)) = .send s k := by
    rw [← e, keyQ, sid, show code 0 = 0 by simp [code, Nat.ofDigits_eq_foldr, List.ofFn_const]]
  have body : within (everyone (born G)) {} (fun j => Sealed.Seen.bodyOf (stage o u D₀ 0 j) (u j)) i = s.body (u i) := by simp only [within, if_pos mi, e₀, Sealed.Seen.bodyOf]
  obtain ⟨a', hi, len, ow, z⟩ := early_on (th := x.1) (v := 0) h h0 (by omega) mi v
  refine ⟨⟨some a', update m.phases 0 (some ⟨i, a'.transcript, u i, [(s, s.body (u i))], some k, none⟩)⟩, fun th' => ((z th').2 _ (done i mi')).trans ?_, rfl,
    body ▸ slim_stage e₀ (brief i mi'), _, s, k, rfl, put_at .., rfl, rfl, e₀, rfl, rfl⟩
  simp only [entered]
  rw [q, ow, pad_born, ← hu i mi', Pi.single_zero, add_zero]
  exact eval_onward (P := Calm1L (born G)) (s := s) (k := k) _ (e ▸ Witness.everyL_keyQ (born G) D₀ i) rfl rfl
    (E := within (everyone (born G)) ∅ fun j => Sealed.Seen.echoOf (stage o u D₀ 0 j)) (b := within (everyone (born G)) {} fun j => Sealed.Seen.bodyOf (stage o u D₀ 0 j) (u j))
    (by simp only [within, if_pos mi, e₀, Sealed.Seen.echoOf]) body
theorem late_on (h : FitOn W o dec T δ r N) (hM : M (born G) 0) {K} (calm : LCalm (ora o) (born G) (born G).parties u (keyQ (born G) D₀) K) (hn : n + 1 < K)
    (brief : ∀ j ∈ (born G).parties, Brief (u j)) (out : ∀ j ∉ (born G).parties, u j = 0) {sp}
    (hsp : sp = decide (lateSpread (born G).parties (stage o u D₀ n))) {l Z} (b : AfterOn o dec M u D₀ n d l Z c x) :
    let z := within (everyone (born G)) none fun j => firstStore (u j) (course o u D₀ (n + 1) j).1
    ∃ x' c', ran o (roundOn W dec 0 (born G) sp x) c = (x', c') ∧
      AfterOn o dec M u D₀ (n + 1) (d + 1) (fun j => l j ++ (z j).toList) (fun j => (z j).map (·.1)) c' x' := by
  intro z
  refine round_on (z := z) h.flat h.wire h.wide not_batch hM (tag_born _) (tag_born _) (not_ends · _) b sp (fun i mi m v => ?_)
    fun j mj => ⟨if_neg mj, if_neg mj, if_neg mj⟩
  have mi' : i ∈ (born G).parties := all_born ▸ mi
  have hn' : n < K := by omega
  let b₀ (j) := Sealed.Seen.bodyOf (stage o u D₀ n j) (u j)
  obtain ⟨s', k', e', -⟩ := calm.fly (n + 1) hn i mi'
  have body : within (everyone (born G)) {} (fun j => Sealed.Seen.bodyOf (stage o u D₀ (n + 1) j) (u j)) i = s'.body (u i) := by simp only [within, if_pos mi, stage, e', Sealed.Seen.bodyOf]
  rw [joint_born h.all]
  refine late_inner (o := o) (t := born G) (rid := 0) (th := x.1) (q' := stage o u D₀ (n + 1)) stays_born v
    (Witness.lateAt_every (born G) (ora o) _ u D₀ n i).1 (v := 0) (y := common (born G) sp b₀ {}) (handed := handedTo (born G) sp (within (everyone (born G)) {} b₀) i)
    (l := lateGot (born G) (born G).parties u (stage o u D₀ n) i) (z := z i) (b := within (everyone (born G)) {} b₀)
    (E := within (everyone (born G)) ∅ fun j => Sealed.Seen.echoOf (stage o u D₀ n j)) (E' := within (everyone (born G)) ∅ fun j => Sealed.Seen.echoOf (stage o u D₀ (n + 1) j))
    (fun s k e => ?_) ⟨s', k', e', by simp only [within, if_pos mi, stage, e', Sealed.Seen.echoOf], body⟩
    (body ▸ slim_stage e' (brief i mi'))
  obtain ⟨_, _, e₁, sub, spr⟩ := calm.fly n hn' i mi'
  cases e.symm.trans e₁
  have bj (j s k) (mj : j ∈ (born G).parties) (e : stage o u D₀ n j = .send s k) : within (everyone (born G)) {} b₀ j = s.body (u j) := by
    simp only [within, if_pos (all_born ▸ mj), b₀, e, Sealed.Seen.bodyOf]
  have nx : course o u D₀ (n + 1) i = servedLog (ora o) (k (common (born G) sp b₀ {}) (lateGot (born G) (born G).parties u (stage o u D₀ n) i)) := by
    rw [course, lateAt, show (lateAt (ora o) (born G) (born G).parties u (keyQ (born G) D₀) n i).2 = .send s k from e, ← (view_on _ rfl _ hsp i).1]; rfl
  refine ⟨?_, bj i _ _ mi' e, by rw [bj i _ _ mi' e]; exact (calm.entry n hn' i mi' _ _ e i mi').symm, fun j m => ?_, congrArg Prod.snd nx,
    by rw [← nx]; exact if_pos mi⟩
  · rw [show s.spread = sp by rw [hsp, Bool.eq_iff_iff, decide_eq_true_eq]; exact spr, (view_on _ rfl _ hsp i).2]
    cases sp
    · rfl
    refine funext fun j => congrArg (codeword _ · _) ?_
    by_cases mj : j ∈ everyone (born G)
    · rw [within, if_pos mj]
    rw [within, if_neg mj]
    have := on_lq (g := ora o) (t := born G) (S := (born G).parties) (u := u) (q₀ := keyQ (born G) D₀) j ((mute_finish _ _ _ _ _).bind fun _ => trivial) n
    show (Sealed.Seen.bodyOf (stage o u D₀ n j) (u j)).toCoordinator = 0
    cases f : stage o u D₀ n j with
    | send s k => rw [show lq _ _ _ _ _ _ _ = _ from f] at this; exact this.1 _ (out j (all_born ▸ mj))
    | _ => rfl
  · have mj := sub m
    obtain ⟨s₂, k₂, e₂, -⟩ := calm.fly n hn' j mj
    exact ⟨by rw [within, if_pos (all_born ▸ mj)]; simp only [stage, e₂, Sealed.Seen.echoOf]; exact calm.echo n hn' i mi' j mj _ _ _ _ e e₂ ▸ m,
      by rw [bj j _ _ mj e₂]; exact (calm.entry n hn' j mj _ _ e₂ i mi').symm⟩
end MoulinHelped.Sealed.Keys.Seen
