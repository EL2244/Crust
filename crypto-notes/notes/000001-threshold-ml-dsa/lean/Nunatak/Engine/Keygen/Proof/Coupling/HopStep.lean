import Nunatak.Engine.Keygen.Proof.Coupling.HopCode
/-! # One step of an honest party

A step of an honest party under the simulator's host is coupled to the step over the table of points (`hop_step`). Rounds 0
and 1 and the start of round 2 call ML-KEM alone. In round 2 the dealer and the first signer read the honest pair's record
before any call of the oracles under its keys, and from round 3 on the record is drawn. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {α β : Type}

theorem evalOn_bind {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (p : Prog Q R α) (f : α → Prog Q R β) :
    evalOn g (p >>= f) = evalOn g (f (evalOn g p)) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask x k ih => exact ih _

/-- The code of round 2 once the pair keys are formed. -/
def pDeal (st : PState G κ) : PProg G κ (Outbox G κ × PState G κ) :=
  if st.role = 0 then do
    let xA ← st.digits 0
    let xB ← st.digits 1
    let o₁ ← st.dealtOne
    let o₂ := dealtTwo xA xB o₁
    let (lv, g) ← st.prove 0 (u₀ xA) (negDealt o₁) (v₀ xB) (negDealt o₂) 0 (.inl o₂)
    pure (← st.sendWith 2 [(st.roles 1, .digests g), (st.roles 2, .dealt o₂ lv)], st)
  else if st.role = 1 then do
    let o₁ ← st.dealtOne
    let xC ← st.digits 2
    let sA ← st.seedPiece 0
    let d₁ := dOf o₁ xC sA
    let δ₁ ← st.held 0 o₁
    let (lv, g) ← st.prove 1 (uOf o₁) (negPiece sA) (vOf xC) (negPiece d₁) δ₁ (.inr d₁)
    pure (← st.sendWith 2 [(st.roles 0, .digests g), (st.roles 2, .signer δ₁ d₁ lv)], st)
  else pure (fun _ => none, st)
theorem round₂_eq (st : PState G κ) (inbox : Outbox G κ) : st.round₂ inbox = start₂ st inbox >>= fun ss =>
    ask (shaAt st inbox) >>= fun sid => kem (.derive (third st.me (st.me + 1)) ss.1 sid) >>= fun k₁ =>
      kem (.derive (third st.me (st.me + 2)) ss.2 sid) >>= fun k₂ => pDeal (keyed st inbox sid k₁ k₂) := by
  simp only [PState.round₂, start₂, bind_assoc, pure_bind]; rfl

variable [Fintype Yb] [Nonempty Yb]

theorem Site.Sim.deal {X : Site G κ Yb} {st : PState G κ} (h : X.Has st) (h2 : st.role ≠ 2) :
    X.Sim (deal st X.val) (pDeal st) := by
  unfold Couple.deal pDeal
  rw [← bind_pure_comp]
  rcases role_cases st.role with e | e | e
  · simp only [if_pos e, A.dealer₂, bind_assoc]
    exact skip (.digits h 0) <| skip (.digits h 1) <| skip (.dealtOne h) <| (prove h _ _ _ _ _ _ _).bind fun ⟨_, _⟩ =>
      (sendWith h _ _).bind fun _ => ret _
  · have e' : st.role ≠ 0 := by rw [e]; decide
    simp only [if_neg e', if_pos e, A.first₂, bind_assoc]
    exact skip (.dealtOne h) <| skip (.digits h 2) <| skip (.seedPiece h 0) <| (held h _ _).bind fun _ =>
      (prove h _ _ _ _ _ _ _).bind fun ⟨_, _⟩ => (sendWith h _ _).bind fun _ => ret _
  · exact absurd e h2

variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)
  (coins : Party → Party → κ.Coins) (u : Str32) (i : Party)

theorem serve_bind (p : PProg G κ α) (f : α → PProg G κ β) (tb : Tables G Yb) :
    (p >>= f).run.serve (ans F c coins u i) tb = p.run.serve (ans F c coins u i) tb >>= fun r => match r.1 with
      | some x => (f x).run.serve (ans F c coins u i) r.2 | none => pure (none, r.2) := by
  rw [run_bind', serve_seq]; congr 1; funext r; rcases r with ⟨_ | _, _⟩ <;> rfl
theorem serve_kem (x : PCall G κ) (f : x.Reply → PProg G κ β) (tb : Tables G Yb) :
    (kem x >>= f).run.serve (ans F c coins u i) tb =
      ans F c coins u i x tb >>= fun r => (f r.1).run.serve (ans F c coins u i) r.2 := by
  rw [serve_bind]; simp only [kem, OptionT.run_lift, serve_seq, serve_call, bind_assoc, serve_pure, pure_bind]

theorem serve_values (st : PState G κ) (p : Party) (f : KRec G → PProg G κ β) (tb : Tables G Yb) :
    (st.valuesAt p >>= f).run.serve (ans F c coins u i) tb = ans F c coins u i (.seed p (st.keys p) st.sid) tb >>= fun r =>
      (f r.1).run.serve (ans F c coins u i) r.2 := serve_kem F c coins u i (.seed p (st.keys p) st.sid) f tb
theorem lookupRec_again {N : Type} (T : N → Option (Yb × KRec G)) (x : N)
    (g : (Yb × KRec G) × (N → Option (Yb × KRec G)) → OProg G κ α) :
    (lookupRec T x >>= fun v => lookupRec v.2 x >>= g) = lookupRec T x >>= g := by
  rcases e : T x with _ | w <;> simp [lookupRec, e]

/-! ## Code that calls ML-KEM alone -/

/-- The program gives its value on the answers of ML-KEM, with no call of the oracles and no draw. -/
def Const (p : PProg G κ α) : Prop :=
  ∀ tb, p.run.serve (ans F c coins u i) tb = pure (evalOn (kemAns c coins u i) p.run, tb)
namespace Const
variable {F c coins u i}
theorem ret (a : α) : Const F c coins u i (pure a) := fun _ => rfl
theorem fail : Const F c coins u i (failure : PProg G κ α) := fun _ => rfl
theorem bind {p : PProg G κ α} {f : α → PProg G κ β} (h : Const F c coins u i p) (h' : ∀ a, Const F c coins u i (f a)) :
    Const F c coins u i (p >>= f) := fun tb => by
  rw [serve_bind, h, pure_bind, run_bind', evalOn_bind]
  cases evalOn (kemAns c coins u i) p.run
  · rfl
  · exact h' _ tb
theorem need (b : Prop) : Const F c coins u i (need b) := by unfold Keygen.need; split_ifs; exacts [ret _, fail]
theorem mapM {f : α → PProg G κ β} (h : ∀ a, Const F c coins u i (f a)) (l : List α) : Const F c coins u i (l.mapM f) := by
  induction l with
  | nil => exact ret _
  | cons x l ih => simp only [List.mapM_cons]; exact (h x).bind fun _ => ih.bind fun _ => ret _
theorem keypair (j : Party) : Const F c coins u i (kem (.keypair j)) := fun _ => rfl
theorem encaps (j : Party) (ek : κ.EK) : Const F c coins u i (kem (.encaps j ek)) := fun _ => rfl
theorem decaps (j : Party) (ct : κ.CT) : Const F c coins u i (kem (.decaps j ct)) := fun _ => rfl
variable (st : PState G κ) (inbox : Outbox G κ)
theorem round₀ : Const F c coins u i st.round₀ := (mapM keypair _).bind fun _ => ret _
theorem round₁ : Const F c coins u i (st.round₁ inbox) :=
  (need _).bind fun _ => (need _).bind fun _ =>
    (mapM (fun j => by split; exacts [(encaps _ _).bind fun _ => ret _, fail]) _).bind fun _ => ret _
theorem shared (cs : Party → Option (Cts κ)) (j : Party) : Const F c coins u i (st.shared cs j) := by
  unfold PState.shared
  split_ifs <;> split
  exacts [decaps _ _, fail, (encaps _ _).bind fun _ => ret _, fail]
theorem start₂ : Const F c coins u i (start₂ st inbox) :=
  (need _).bind fun _ => (need _).bind fun _ => (shared _ _ _).bind fun _ => (shared _ _ _).bind fun _ => ret _
end Const

/-! ## The first read of the honest pair's record -/

/-- Reading the honest pair's record at the name `s` before the program changes nothing. -/
def First (s : Str64) (p : PProg G κ α) : Prop :=
  ∀ tb : Tables G Yb, p.run.serve (ans F c coins u i) tb =
    lookupRec (tb.2 s) (.inr s) >>= fun v => p.run.serve (ans F c coins u i) (tb.1, update tb.2 s v.2)
variable {F c coins u i} in
theorem First.hit {st : PState G κ} {p : Party} (hp : p = c) (f : KRec G → PProg G κ α) :
    First F c coins u i st.sid (st.valuesAt p >>= f) := fun tb => by
  simp only [serve_values, ans, if_pos hp, bind_map_left, update_self, update_idem]
  exact (lookupRec_again _ _ _).symm
variable {F c coins u i} in
theorem First.miss {st : PState G κ} {p : Party} (hp : p ≠ c) {f : KRec G → PProg G κ α}
    (h : First F c coins u i st.sid (f (known F st p))) : First F c coins u i st.sid (st.valuesAt p >>= f) := fun tb => by
  simp only [serve_values, ans, if_neg hp, pure_bind]
  exact h tb
theorem first_deal {st : PState G κ} (hc : st.me ≠ c) (h2 : st.role ≠ 2) : First F c coins u i st.sid (pDeal st) := by
  have hme : st.roles st.role = st.me := by simp [PState.role]
  have hr : ∀ a, st.roles.symm c = a → st.roles a = c := fun a e => by rw [← e]; simp
  unfold pDeal
  rcases role_cases st.role with e | e | e
  · simp only [if_pos e, PState.digits, PState.values, bind_assoc, pure_bind]
    by_cases h : st.lacker 0 = c
    · exact .hit h _
    refine .miss h (.hit ?_ _)
    rcases role_cases (st.roles.symm c) with a | a | a
    · exact absurd (by rw [← hme, e, hr _ a]) hc
    · exact hr _ a
    · exact absurd (hr _ a) h
  · have e' : st.role ≠ 0 := by rw [e]; decide
    simp only [if_neg e', if_pos e, PState.digits, PState.dealtOne, PState.values, bind_assoc, pure_bind]
    by_cases h : st.lacker 0 = c
    · exact .hit h _
    refine .miss h (.hit ?_ _)
    rcases role_cases (st.roles.symm c) with a | a | a
    · exact hr _ a
    · exact absurd (by rw [← hme, e, hr _ a]) hc
    · exact absurd (hr _ a) h
  · exact absurd e h2

/-! ## The step -/

variable {T : Table G κ Yb} {O : OTab G κ} {k : ℕ} {tb : Tables G Yb}

theorem fixes_pub (x : Call G κ) : Fixes (Yb := Yb) (fun z => z.run ≠ none) (at' (.pub x)) := .point (by simp [Pt.run])

/-- The setting of a party's code once the record `w` is drawn. -/
def ctxAt (st : PState G κ) (m : Mirror T k tb) {w : Yb × KRec G} (hw : tb.2 st.sid (.inr st.sid) = some w) : Site G κ Yb :=
  ⟨F, c, k, coins, u, i, tb, st.sid, st.keys, w, T, hw, by rw [m.keys, hw]; rfl⟩
theorem ctxAt_val (st : PState G κ) (m : Mirror T k tb) {w : Yb × KRec G} (hw : tb.2 st.sid (.inr st.sid) = some w) :
    (ctxAt F c coins u i st m hw).val = valsAt F c st (plainOf w.2) := by
  funext p; by_cases h : p = c <;> simp [Site.val, Site.recs, ctxAt, valsAt, known, h]

theorem hop_code (t : Tie T O) (m : Mirror T k tb) {st : PState G κ} {w : Yb × KRec G}
    (hw : tb.2 st.sid (.inr st.sid) = some w) {a : (Party → Plain G) → AProg G α} {p : PProg G κ α}
    (h : ∀ X : Site G κ Yb, X.Has st → X.Sim (a X.val) p) :
    Hop (fun a b => a.1 = b.1.1 ∧ Tie a.2 b.2 ∧ Mirror a.2 k b.1.2)
      (runCode F c k st (a (valsAt F c st (plainOf w.2)))) T (p.run.serve (ans F c coins u i) tb) O := by
  rw [← ctxAt_val F c coins u i st m hw]
  refine (h (ctxAt F c coins u i st m hw) ⟨rfl, rfl⟩ T O (.refl _) t).mono_support fun x hx y _ _ r => ?_
  rw [r.1]
  exact ⟨rfl, r.2, m.congr fun z hz _ => fixes_runCode F c k st _ T x hx z (by simp [hz])⟩

theorem hop_derive (t : Tie T O) (m : Mirror T k tb) (p : Party) (ss : Str32) (s : Str64) :
    Hop (fun a b => a.1 = b.1.1 ∧ Tie a.2 b.2 ∧ Mirror a.2 k b.1.2) (derive F c k p ss s) T
      (ans F c coins u i (.derive p ss s) tb) O := by
  simp only [derive, ans]
  split_ifs
  · rw [← id_map (at' _)]
    refine Until.map ((hop_look t tb.1 (.inr s) (z := .pair k s) _ unif_pair (m.pair s) rfl (by simp)).mono ?_)
    rintro _ ⟨⟨w, N⟩, O'⟩ - ⟨rfl, e, t'⟩
    dsimp only at e; subst e
    refine ⟨rfl, t', fun s' => ?_, fun s' => by simpa using m.vals s', fun s' => by simpa using m.keys s',
      fun s' x => by simpa using m.batch s' x⟩
    by_cases h : s' = s
    · subst h; simp
    · simpa [h] using m.pair s'
  · exact Until.pure ⟨rfl, t, m⟩

theorem hop_deal (t : Tie T O) (m : Mirror T k tb) {st : PState G κ} (hc : st.me ≠ c) (h2 : st.role ≠ 2) :
    Hop (fun a b => a.1 = b.1.1 ∧ Tie a.2 b.2 ∧ Mirror a.2 k b.1.2)
      (readRec false k st.sid >>= fun v => runCode F c k st (deal st (valsAt F c st v))) T
      ((pDeal st).run.serve (ans F c coins u i) tb) O := by
  rw [first_deal F c coins u i hc h2]
  refine Until.bind hit_sticky (hop_record t m st.sid) ?_
  rintro ⟨_, T⟩ ⟨⟨w, N⟩, O⟩ - ⟨rfl, hw, t, m⟩
  exact hop_code F c coins u i t m (st := st) (w := w) (by dsimp only at hw ⊢; exact hw) (a := deal _)
    fun X h => .deal h h2

variable {c} in
/-- From round 3 on the honest pair's record is drawn before a party runs its code. -/
theorem Good.drawn_at {r : Run G κ Yb} (g : Good c T k r) {i : Party} (hi : i ≠ c) {bad : Option (Msg G κ)} {honest : Bool}
    (h3 : 3 ≤ (r.party i).stage) (he : ¬ ((r.party i).stage = 3 ∧ (r.party i).role = 2 ∧
      ¬ A.Expects (r.party i) (inboxOf c r i bad honest) [(r.party i).roles 0, (r.party i).roles 1])) :
    T (.vals k (r.party i).sid) ≠ none := by
  by_cases h : r.roles.symm i ≠ 2 ∨ 4 ≤ (r.party i).stage
  · exact g.drawn i h3 h
  obtain ⟨h1, h2⟩ := not_or.1 h
  rw [not_not] at h1
  have hs : (r.party i).stage = 3 := by omega
  have hx : A.Expects (r.party i) (inboxOf c r i bad honest) [(r.party i).roles 0, (r.party i).roles 1] := by
    by_contra hn; exact he ⟨hs, (g.role i).trans h1, hn⟩
  have hj : r.roles.symm (third i c) ≠ 2 := fun e => (third_ne hi).1 (r.roles.symm.injective (e.trans h1.symm))
  have hm : third i c ∈ [(r.party i).roles 0, (r.party i).roles 1] := by
    rw [g.roles]
    rcases role_cases (r.roles.symm (third i c)) with a | a | a
    · simp [← a]
    · simp [← a]
    · exact absurd a hj
  obtain ⟨msg, hmsg⟩ := Option.isSome_iff_exists.1 ((hx _ (by rw [g.me]; exact (third_ne hi).1)).2 hm)
  obtain ⟨e1, e2⟩ := inboxOf_third hi hmsg
  have := g.sent_lt _ _ _ (by rw [e1]; simp)
  rw [e2.resolve_left (by omega)]
  exact g.drawn _ (by omega) (Or.inl hj)

/-- **One step** of honest party `i` of run `k`. -/
theorem hop_step {r : Run G κ Yb} (g : Good c T k r) {i : Party} (hi : i ≠ c) (t : Tie T O) (m : Mirror T k tb) (ext : Over)
    (bad : Option (Msg G κ)) (honest : Bool) :
    Hop (fun a b => a.1 = b.1.1 ∧ Tie a.2 b.2 ∧ Mirror a.2 k b.1.2)
      (pStep F c expandA false k r i ext (inboxOf c r i bad honest)) T
      (((r.party i).step ext expandA (inboxOf c r i bad honest)).run.serve (ans F c r.coins r.key i) tb) O := by
  generalize hib : inboxOf c r i bad honest = inbox
  unfold pStep
  dsimp only
  split_ifs with h0 h1 h2 h3
  · rw [show (r.party i).step ext expandA inbox = (r.party i).round₀ by simp only [PState.step, h0], Const.round₀]
    exact Until.pure ⟨rfl, t, m⟩
  · rw [show (r.party i).step ext expandA inbox = (r.party i).round₁ inbox by simp only [PState.step, h1], Const.round₁]
    exact Until.pure ⟨rfl, t, m⟩
  · rw [show (r.party i).step ext expandA inbox = (r.party i).round₂ inbox by simp only [PState.step, h2], round₂_eq,
      serve_bind, Const.start₂, pure_bind]
    unfold step₂
    dsimp only
    cases evalOn (kemAns c r.coins r.key i) (start₂ (r.party i) inbox).run with
    | none => exact Until.pure ⟨rfl, t, m⟩
    | some ss =>
    dsimp only
    rw [show ∀ x (f : Call.Reply x → PProg G κ _), ask x >>= f = kem (.oracle x) >>= f from fun _ _ => rfl, serve_kem]
    simp only [ans, bind_map_left]
    refine Until.bind hit_sticky ((hop_pub t (shaAt (r.party i) inbox)).mono_support
      (Rel' := fun a b => a.1 = b.1 ∧ Tie a.2 b.2 ∧ Mirror a.2 k tb) fun a ha _ _ _ x => ⟨x.1, x.2.2,
        m.congr fun z hz _ => fixes_pub _ T a ha z (by simp [hz])⟩) ?_
    rintro ⟨sid, T⟩ ⟨_, O⟩ - ⟨rfl, t, m⟩
    rw [serve_kem]
    refine Until.bind hit_sticky (hop_derive F c r.coins r.key i t m _ _ _) ?_
    rintro ⟨k₁, T⟩ ⟨⟨_, tb⟩, O⟩ - ⟨rfl, t, m⟩
    rw [serve_kem]
    refine Until.bind hit_sticky (hop_derive F c r.coins r.key i t m _ _ _) ?_
    rintro ⟨k₂, T⟩ ⟨⟨_, tb⟩, O⟩ - ⟨rfl, t, m⟩
    dsimp only at t m ⊢
    split_ifs with e
    · have : pDeal (keyed (r.party i) inbox sid k₁ k₂) = pure (fun _ => none, keyed (r.party i) inbox sid k₁ k₂) := by
        have e' : (keyed (r.party i) inbox sid k₁ k₂).role = 2 := e
        unfold pDeal; rw [if_neg (by rw [e']; decide), if_neg (by rw [e']; decide)]
      rw [this]; exact Until.pure ⟨rfl, t, m⟩
    exact hop_deal F c r.coins r.key i t m (st := keyed (r.party i) inbox sid k₁ k₂) (by rw [← g.me i] at hi; exact hi) e
  · have : ((r.party i).step ext expandA inbox).run = pure none := by
      have r0 : (r.party i).role ≠ 0 := by rw [h3.2.1]; decide
      have r1 : (r.party i).role ≠ 1 := by rw [h3.2.1]; decide
      simp only [PState.step, h3.1, PState.round₃, if_neg r0, if_neg r1, PState.expect, need]
      rw [if_neg (by simpa only [A.Expects] using h3.2.2)]; rfl
    rw [this]; exact Until.pure ⟨rfl, t, m⟩
  · subst hib
    have h3' : 3 ≤ (r.party i).stage := by omega
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (g.drawn_at hi h3' h3)
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 ((m.vals _).symm.trans hv)
    exact hop_skip hv (hop_code F c r.coins r.key i t m hw (a := fun val => A.step _ val ext expandA _)
      fun X h => .step h expandA h3' _)

end Nunatak.Engine.Keygen.Couple
