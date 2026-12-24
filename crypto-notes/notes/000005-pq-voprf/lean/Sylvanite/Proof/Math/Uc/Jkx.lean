import Sylvanite.Proof.Math.Uc.JkxBooks
/-! With one input per request, the protocol over Spec/Uc/Functionality realises the functionality of Spec/Uc/Jkx
(Fig. 3 of JKX18) with both amendments. -/
open ENNReal
namespace Sylvanite.Final.Uc.Jkx
open _root_.Sylvanite.Comp Model Privacy
variable {Q O : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  {W : World Q R O} (X : Uc.Simulator M W Leak) (v : Bool) (lim : ℕ∞) (tag : Bytes) {len : ℕ}
  {free : Q → Prop} {α : Type}

noncomputable def inner : ∀ q : (M.E ⊕ Q) ⊕ Uc.Call free, X.σ × Fn →
    W.M.Prog (SumR (SumR M.RE R) (Uc.Call.Ans R Leak) q × (X.σ × Fn))
  | .inl q, s => Uc.sim X (.inl q) s
  | .inr q, s => functionality S X v lim q s

noncomputable def ours (q : (M.E ⊕ Q) ⊕ Call free len) (s : Parties × X.σ × Fn) :
    W.M.Prog (SumR (SumR M.RE R) (Call.Ans R Leak) q × Parties × X.σ × Fn) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$>
    (wrapH (protocol S.reqId tag true) q s.1).sim (inner S X v lim) s.2

def Inv (len : ℕ) (s : Parties × X.σ × Fn) (t : (Parties × Inner X) × State) : Prop :=
  t.1.2.1 = s.2.1 ∧ t.1.2.2.1 = blank s.2.2 ∧ t.2.out = [] ∧ Core tag s.2.2 t.2 t.1.2.2.2 ∧
    Rest S.reqId tag len s.1 s.2.2 t.1.1 t.2

theorem ask_sim (q : Uc.Call free) (s) :
    (ask (M := M) q).sim (inner S X v lim) s = functionality S X v lim q s := sim_ask ..

variable {S X v lim tag}

theorem failed_stays (q : (M.E ⊕ Q) ⊕ Call free len) (s u) (h : s.1.failed) :
    ∀ o ∈ ((ours S X v lim tag q s).run W.M.step u).support, o.1.2.1.failed := by
  have : wrapH (M := M) (protocol (Leak := Leak) S.reqId tag true) q s.1 =
      (fun o => (o.1, { o.2 with failed := true })) <$> wrapH (protocol S.reqId tag true) q s.1 := by
    obtain ⟨⟨_, _, _, _, _, _⟩, _⟩ := s
    cases h
    rcases q with q | _ | (_ | _ | _ | _) | (_ | n | _ | n) <;> simp only [wrapH, protocol] <;>
      (try split) <;> (try split) <;> simp [pure_def, map_def, bind_assoc']
  rw [ours, this]
  simp only [sim_map, Functor.map_map, run_map, PMF.support_map]
  rintro _ ⟨o, -, rfl⟩; rfl

variable {p p' : Parties} {f : Fn} {J : State} {c : ℕ} {t : X.σ}

abbrev Goal (S : Scheme Q R Leak) (X : Uc.Simulator M W Leak) (v : Bool) (lim : ℕ∞) (tag : Bytes)
    (q : (M.E ⊕ Q) ⊕ Call free len) (s : Parties × X.σ × Fn) (t : (Parties × Inner X) × State) : Prop :=
  Track (fun o => o.2.1.failed) (fun o o' => o.1 = o'.1 ∧ Inv S X tag len o.2 o'.2)
    (ours S X v lim tag q s) (step both (srv tag) (simulator S X v lim tag len) q t)

variable (ho : J.out = []) (hc : Core tag f J c) (hr : Rest S.reqId tag len p f p' J)
include ho hc hr

theorem step_adv (q : M.E ⊕ Q) :
    Goal (free := free) (len := len) S X v lim tag (.inl q) (p, t, f) ((p', t, blank f, c), J) := by
  have : ours (free := free) (len := len) S X v lim tag (.inl q) (p, t, f) =
      (fun o => (o.1, p, o.2)) <$> Uc.sim X (.inl q) (t, f) := by
    simp only [ours, wrapH, alone_ask, sim_map, Functor.map_map]
    erw [sim_ask]; rfl
  simp only [Goal, this, step, Jkx.sim, simulator, sim_map, Functor.map_map]
  exact (run_track (.inl q) t hc).map (fun _ => False.elim) fun a b ⟨e, e', h⟩ =>
    ⟨e, e'.symm, h.1, h.2.2.2.out.trans ho, h.2.1, hr.after h⟩

theorem step_hash (q h) :
    Goal (free := free) (len := len) S X v lim tag (.inr (.hash q h)) (p, t, f) ((p', t, blank f, c), J) := by
  simp only [Goal, ours, wrapH, protocol, sim_map, step, Functor.map_map]
  erw [ask_sim]; simp only [functionality, Functor.map_map]
  exact (Track.refl _).map (fun _ => False.elim) fun a b e => ⟨e, rfl, rfl, ho, hc, hr⟩

omit ho in
theorem inv_of : Inv S X tag len (p, t, f) ((p', t, blank f, c), { J with out := [] }) :=
  ⟨rfl, rfl, rfl, hc.out, { hr with }⟩

omit ho in
theorem inv_mk {g} (e : g = blank f) :
    Inv S X tag len (p, t, f) ((p', t, g, c), { J with out := [] }) := e ▸ inv_of hc hr

theorem step_init :
    Goal (free := free) (len := len) S X v lim tag (.inr (.party .init)) (p, t, f) ((p', t, blank f, c), J) := by
  simp only [Goal, ours, wrapH, protocol, step, receive, hr.inited]
  split_ifs with hi
  · exact Track.pure ⟨by simp [flush, ho], inv_of hc hr⟩
  have h0 := hc.early (hr.inited ▸ hi)
  rw [sim_map]; erw [ask_sim]
  simp only [sim_map, sim_bind, functionality, Jkx.sim, simulator, react,
    map_bind, bind_map_left, Functor.map_map]
  refine Track.weaken (run_then (J := { J with inited := true, tx := 0 }) (.inr (.key none)) t
    ⟨hc.corrupt, hc.only, hc.other, fun _ => h0.le, fun _ => h0, hc.new⟩ ?_)
  rintro ⟨l, k⟩ t g c' J' hc' hg hJ
  have e : (blank g).keys = g.keys ∧ (blank g).held = g.held ∧ (blank g).named = g.named := ⟨rfl, rfl, rfl⟩
  simp only [e]
  generalize hk : k.filter (fun k => some k.2 ∉ g.keys ∧ some k.2 ∉ g.held ∧ g.named.lookup k.1 = none) = k'
  rcases k' with _ | ⟨pk, r⟩
  · exact Track.pure (.inl (by simp))
  have hh : some r ∉ g.held := by
    have := (Option.filter_eq_some_iff.1 hk).2
    simp only [decide_eq_true_eq] at this; exact this.2.1
  exact Track.pure (.inr ⟨by simp [flush, hJ.out, ho], inv_of (f := { g with keys := _, named := _ })
    { hc' with } (((hr.next hg (.refl _)).init hi hh (J' := { J with inited := true, tx := 0 })
      rfl rfl rfl rfl).frame hJ rfl rfl rfl rfl)⟩)

theorem step_offline (x) :
    Goal (free := free) (len := len) S X v lim tag (.inr (.party (.offline x))) (p, t, f) ((p', t, blank f, c), J) := by
  simp only [Goal, ours, wrapH, protocol, step, receive, hr.inited]
  split_ifs with hi
  · exact Track.pure ⟨by simp [flush, ho], inv_of hc hr⟩
  have hk : ¬ f.keys[0]?.join = none := by simp_all [hr.keys]
  rw [sim_map]; erw [ask_sim]
  simp only [sim_map, sim_bind, functionality, if_neg hk, Jkx.sim, simulator, react,
    map_bind, bind_map_left, Functor.map_map, if_true]
  erw [x.2]
  refine run_then (.inr (.permit 0 tag len)) t hc ?_
  rintro ⟨l, ok⟩ t g c' J' hc' hg hJ
  cases ok
  · exact Track.stop (by simp) _
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, Functor.map_map]
    refine (Track.refl _).map (fun _ => False.elim) fun a b e => ⟨by simp [flush, e, hJ.out, ho], ?_⟩
    exact inv_of hc'.out { hr.next hg hJ with }

theorem step_eval (n sv x) :
    Goal (free := free) (len := len) S X v lim tag (.inr (.party (.eval n sv x))) (p, t, f) ((p', t, blank f, c), J) := by
  simp only [Goal, ours, wrapH, protocol, step, receive, ne_eq, ← hr.uIdle]
  split_ifs with hi
  · refine Track.pure ⟨?_, inv_of ?_ (hr.eval hi x.2)⟩
    · simp [flush, State.evalBy, (hr.uIdle n).1 hi, ho]
    · rw [State.evalBy, if_pos ((hr.uIdle n).1 hi)]
      exact hc.congr rfl rfl ⟨rfl, rfl⟩ le_rfl (by simp) (by simp) (by simp)
  · exact Track.pure ⟨by simp [flush, ho], inv_of hc hr⟩

theorem step_sndr (n) :
    Goal (free := free) (len := len) S X v lim tag (.inr (.party (.sndr n))) (p, t, f) ((p', t, blank f, c), J) := by
  simp only [Goal, ours, wrapH, protocol, step, receive, ne_eq, ← hr.sIdle, hr.inited]
  split_ifs with hi
  · exact Track.pure ⟨by simp [flush, ho], inv_of hc hr⟩
  · simp only [not_or, not_not, Bool.not_eq_true', Bool.not_eq_false] at hi
    refine Track.pure ⟨?_, inv_of ?_ (hr.sndr hi.1 hi.2)⟩
    · simp [flush, State.sndrBy, (hr.sIdle n).1 hi.2, ho]
    · rw [State.sndrBy, if_pos ((hr.sIdle n).1 hi.2)]
      exact hc.congr rfl rfl ⟨rfl, rfl⟩ le_rfl (by simp) (by simp) (by simp)

theorem step_compromise :
    Goal (free := free) (len := len) S X v lim tag (.inr (.adv .compromise)) (p, t, f) ((p', t, blank f, c), J) := by
  simp only [Goal, ours, wrapH, protocol, step, receive, hr.inited]
  split_ifs with hi
  · exact Track.pure ⟨by simp [flush, ho], inv_of hc hr⟩
  have hk : ¬ f.keys[0]?.join = none := by simp_all [hr.keys]
  rw [sim_map]; erw [ask_sim]
  simp only [sim_map, functionality, if_neg hk, Jkx.sim, simulator, react, Functor.map_map]
  rw [map_def, map_def]
  refine run_then (f := { f with corrupt := 0 :: f.corrupt })
    (J := { J with inited := p.inited, compromised := true }) (.inr (.corrupt 0)) t
    ⟨by simp, by simpa using hc.only, hc.other, by simp, fun e => hc.early (hr.inited ▸ e), hc.new⟩ ?_
  intro r t g c' J' hc' hg hJ
  exact Track.pure ⟨by simp [flush, hJ.out, ho],
    inv_of hc' (Rest.next (by exact { hr with inited := rfl }) hg hJ)⟩

theorem step_req (hn : S.nOut = 1) (n req) :
    Goal (free := free) (len := len) S X v lim tag (.inr (.adv (.req n req))) (p, t, f) ((p', t, blank f, c), J) := by
  have e : p'.sender n = p.sender n := by rw [hr.sender]
  simp only [Goal, ours, wrapH, protocol, step, receive, Jkx.sim, simulator, react, e]
  split_ifs with hw
  · exact Track.pure ⟨by simp [flush, ho], inv_of hc hr⟩
  rw [not_not] at hw
  have hk : ¬ f.keys[0]?.join = none := by simp [hr.keys, (hr.sWait n hw).2]
  rw [sim_map]; erw [ask_sim]
  simp only [sim_map, sim_bind, functionality, if_neg hk, map_bind, bind_map_left, Functor.map_map]
  refine run_then (.inr (.accept 0 tag req)) t hc ?_
  rintro ⟨l, ok⟩ t g c' J' hc' hg hJ
  replace hr := hr.next hg hJ
  cases ok
  · exact Track.pure ⟨by simp [flush, hJ.out, ho], inv_of hc' (hr.refuse hw)⟩
  simp only [Bool.not_true, Bool.false_eq_true, if_false, sim_bind, send, sim_ask, act, pure_def, pure_bind',
    map_bind, blank_grant, hn]
  rw [show Sum.inl (p'.ref, S.reqId req) = Sum.inl (p.ref, S.reqId req) by rw [hr.ref]]
  refine run_then (.inr (.respond 0 tag req)) t (hc'.answer hr hw) ?_
  intro resp t g₂ c₂ J₂ hc₂ e₂ hJ₂
  refine Track.pure ⟨?_, ?_⟩
  · simp [flush, hJ₂.out, State.prefixS, (hr.sWait n hw).1, hJ.out, ho]
  · refine inv_of (f := { g₂ with answers := ((0, tag, req), resp) :: g₂.answers }) { hc₂ with } ?_
    exact (hr.answer hw).frame hJ₂ (by rw [e₂, grant_eq]) (by rw [e₂, grant_eq]) (by rw [e₂, grant_eq])
      (by rw [e₂, grant_eq])

theorem step_key (n pk) :
    Goal (free := free) (len := len) S X v lim tag (.inr (.adv (.key n pk))) (p, t, f) ((p', t, blank f, c), J) := by
  simp only [Goal, ours, wrapH, protocol, step, receive, Jkx.sim, simulator, react, hr.user]
  rcases hu : p.user n with _ | x | j <;> simp only [Stage.blank]
  · exact Track.pure ⟨by simp [flush, ho], inv_of hc hr⟩
  swap
  · exact Track.pure ⟨by simp [flush, ho], inv_of hc hr⟩
  rw [sim_bind]; erw [ask_sim]
  simp only [sim_map, sim_bind, functionality, map_bind, bind_map_left, Functor.map_map, bind_assoc, pure_bind]
  refine run_then (.inr (.load (.full pk none))) t hc ?_
  rintro ⟨l, r⟩ t g c' J' hc' hg hJ
  replace hr := hr.next hg hJ
  erw [ask_sim]
  have e : (blank g).wanted (.full pk none) = g.wanted (.full pk none) := rfl
  simp only [functionality, e]
  generalize r.filter (fun r => (g.wanted (.full pk none)).all (· = r)) = r
  have hh : (g.held ++ [r])[p.count]?.join = r := by simp [← hr.held]
  simp only [hh]
  rcases r with _ | r
  · refine Track.pure ⟨by simp [flush, hJ.out, ho], ?_⟩
    have := inv_of (S := S) (X := X) (t := t) (by exact { hc' with }) (hr.start hu (r := none) (nm := g.named) none (by simp))
    simpa [blank, flush, naming] using this
  have e₁ : (blank g).sessions.length = g.sessions.length := by simp [blank]
  have e₂ : List.map List.length [x] = [len] := by simp [(hr.uWait n x hu).2]
  simp only [sim_bind, map_bind, bind_assoc]
  rw [e₁, e₂, show p'.count + 1 - 1 = p.count from hr.count]
  refine run_then (f := { g with held := g.held ++ [some r], named := naming (.full pk none) (some r) ++ g.named })
    (.inr (.start _ _ tag [len])) t { hc' with } ?_
  rintro ⟨l', req⟩ t g₂ c₂ J₂ hc₂ e₂ hJ₂
  simp only [blank_fresh, List.length_singleton]
  generalize hq : req.filter (fun req => g₂.fresh S.reqId r tag req ∧ 1 = S.nOut) = req'
  have hr₂ := hr.frame (g := { g with tickets := g₂.tickets }) hJ₂ rfl rfl rfl rfl
  rcases req' with _ | req'
  · refine Track.pure ⟨by simp [flush, hJ₂.out, hJ.out, ho], 
      inv_mk (f := { g₂ with sessions := g₂.sessions ++ [none] }) { hc₂ with } ?_ (by simp [blank])⟩
    exact (hr₂.start hu (r := some r) (nm := []) none (by simp)).frame (.refl _)
      (by rw [e₂]) (by rw [e₂]) (by rw [e₂]; rfl) (by rw [e₂])
  · have hf : g₂.fresh S.reqId r tag req' := by
      have := (Option.filter_eq_some_iff.1 hq).2
      simp only [decide_eq_true_eq] at this; exact this.1
    have st := hr₂.start hu (r := some r) (nm := []) (some (r, req')) (by
      rintro _ ⟨⟩; exact ⟨rfl, by rw [e₂] at hf; exact hf⟩)
    have hu₂ := (hr₂.uWait n x hu).1
    have nu : Sum.inl (r, S.reqId req') ∉ J₂.used := fun m => by
      rw [e₂] at hf
      simp only [Fn.fresh, Bool.and_eq_true, Bool.not_eq_true'] at hf
      rcases hr₂.used _ _ m with e | e
      · exact absurd (e.symm.trans hf.1) (by simp)
      · have := hf.2; erw [e.1] at this; exact absurd (e.2.symm.trans this) (by simp)
    refine Track.pure ⟨by simp [flush, act, State.prefixU, hu₂, nu, hJ₂.out, hJ.out, ho],
      inv_mk (f := { g₂ with sessions := g₂.sessions ++ [some ⟨r, tag, req', [x], true⟩] })
        (J := J₂.prefixU (n, false) (.inl (r, S.reqId req'))) ?_ ?_ (by simp [blank])⟩
    · simp only [State.prefixU, hu₂, if_neg nu]
      exact hc₂.congr rfl rfl ⟨rfl, rfl⟩ le_rfl (by simp) (by simp) (by simp)
    · exact st.frame (.refl _) (by rw [e₂]) (by rw [e₂]) (by rw [e₂]; rfl) (by rw [e₂])

omit ho in
theorem deliver_track {n x q i g} {s : Session} (hq : J.user (n, false) = .record x q)
    (hv : f.owner s.ref = some 0 → f.served S.reqId 0 tag (S.reqId s.req) → q = none)
    (hi : i ≠ .own 0 ∧ g = f ∨ i = .own 0 ∧ f.owner s.ref = some 0 ∧
      (f.served S.reqId 0 tag (S.reqId s.req) ∧ g = f ∨ f.spend 0 tag 1 = some g)) :
    Track (fun _ => False) (fun y o => o.2.out = J.out ++ [.eval n (W.bytes y)] ∧ Core tag g o.2 o.1 ∧
        Rest S.reqId tag len p g p' o.2)
      (read (W := W) (i, tag, x)) ((deliver tag n i (blank g) c).sim (act both (srv tag)) J) := by
  have fin : ∀ {J' : State} {c'}, J'.user (n, false) = .record x q → J'.out = J.out →
      Rest S.reqId tag len p g p' J' → (i = .own 0 → q ≠ none → J'.tx ≠ 0) →
      Core tag g (if i = .own 0 ∧ q ≠ none then { J' with tx := J'.tx - 1 } else J') c' →
      Track (fun _ => False) (fun y o => o.2.out = J.out ++ [.eval n (W.bytes y)] ∧ Core tag g o.2 o.1 ∧
        Rest S.reqId tag len p g p' o.2) (read (W := W) (i, tag, x))
        (((fun _ => c') <$> send (.rcv n false (i, tag))).sim (act both (srv tag)) J') := by
    intro J' c' h₁ h₂ h₃ h₄ h₅
    have : ¬ (i = .own 0 ∧ J'.tx = 0 ∧ q ≠ none) := fun e => h₄ e.1 e.2.2 e.2.1
    simp only [send, sim_map, sim_ask, act, State.rcv, h₁, Prod.mk.injEq, and_true, if_neg this,
      Functor.map_map, Bool.false_eq_true, if_false]
    rw [← id_map (read _)]
    simp only [Functor.map_map]
    refine (Track.refl _).map (fun _ => id) fun a b e => ⟨?_, h₅.out, ?_⟩
    · split_ifs <;> simp [e, h₂]
    · split_ifs <;> exact { h₃ with }
  have hg : g = { f with tickets := g.tickets } := by
    rcases hi with ⟨-, rfl⟩ | ⟨-, -, ⟨-, rfl⟩ | e⟩
    · rfl
    · rfl
    · unfold Fn.spend at e; split_ifs at e <;> cases e <;> rfl
  have hcor : (blank g).corrupt = f.corrupt := by rw [hg]; rfl
  simp only [deliver, hcor]
  split_ifs with h0
  · obtain ⟨u1, u2, u3⟩ := hc.new c le_rfl
    have cm := hc.corrupt.1 h0
    have no : ¬ ∃ m y, J.user (m, false) = .record y (some (.inr c)) := fun ⟨m, y, e⟩ => by
      obtain ⟨_, _, e, -⟩ := hr.record m y _ e; cases e
    have us : ∀ m, (J.user (m, false)).ok (.inr c) = J.user (m, false) := fun m => by
      rcases e : J.user (m, false) with _ | _ | ⟨y, z⟩ <;> simp only [User.ok]
      rw [if_neg]; rintro rfl; exact no ⟨m, y, e⟩
    have gf : g = f := by
      rcases hi with ⟨-, e⟩ | ⟨-, -, ⟨-, e⟩ | e⟩
      exacts [e, e, by rw [Fn.spend, if_pos h0] at e; exact (Option.some.inj e).symm]
    subst gf
    simp only [send, sim_bind, sim_map, sim_ask, act, pure_def, pure_bind', cm, and_self, if_true,
      State.sndrBy, u2, State.prefixS, Function.update_self, ne_eq, not_true_eq_false, if_false, no,
      map_pure, bind_assoc]
    refine fin (c' := c + 1) ((us n).trans hq) (by simp) (hr.frame ⟨rfl, cm.symm, by simp, by simp [us], by simp, by simp⟩
      rfl rfl rfl rfl) (by simp) ?_
    split_ifs <;> refine ⟨by simp [h0], hc.only, hc.other, by simp, hc.early, fun m hm => ?_⟩ <;>
      · obtain ⟨a₁, a₂, a₃⟩ := hc.new m (by omega)
        have : m ≠ c := by omega
        simp [a₁, a₂, a₃, this]
  · have nc : ¬ J.compromised := fun e => h0 (hc.corrupt.2 e)
    rw [pure_bind]
    refine fin hq rfl (hr.next hg (.refl _)) ?_ ?_
    · rintro rfl hn
      rcases hi with e | ⟨-, o, e | e⟩
      · exact absurd rfl e.1
      · exact absurd (hv o e.1) hn
      · have := hc.tx nc
        rw [Fn.spend, if_neg h0] at e; split_ifs at e; omega
    · rcases hi with ⟨e, rfl⟩ | ⟨rfl, o, ⟨e, rfl⟩ | e⟩
      · rwa [if_neg fun h => e h.1]
      · rwa [if_neg fun h => h.2 (hv o e)]
      · rw [Fn.spend, if_neg h0] at e; split_ifs at e; cases e; split_ifs <;>
          refine ⟨hc.corrupt, hc.only, fun i t e => by simp [hc.other i t e], fun e => ?_,
            fun e => by simp [hc.early e], hc.new⟩ <;>
          · have := hc.tx e; simp; omega

theorem step_resp (n resp) :
    Goal (free := free) (len := len) S X v lim tag (.inr (.adv (.resp n resp))) (p, t, f) ((p', t, blank f, c), J) := by
  simp only [Goal, ours, wrapH, protocol, step, receive, Jkx.sim, simulator, react, hr.user]
  rcases hu : p.user n with _ | x | j <;> simp only [Stage.blank]
  · exact Track.pure ⟨by simp [flush, ho], inv_of hc hr⟩
  · exact Track.pure ⟨by simp [flush, ho], inv_of hc hr⟩
  rw [sim_map]; erw [ask_sim]
  have e : (blank f).sessions[j]?.join = (f.sessions[j]?.join).map fun s => { s with inputs := [[]] } := by
    simp only [blank, List.getElem?_map]; rcases f.sessions[j]? with _ | _ | _ <;> rfl
  simp only [functionality, e]
  rcases hs : f.sessions[j]?.join with _ | s
  · exact Track.pure ⟨by simp [flush, ho], inv_of hc hr⟩
  have : (blank f).rejected = f.rejected := rfl
  simp only [Option.map_some, this]
  by_cases hl : lim ≤ f.rejected
  · rw [if_pos hl, if_pos hl]; exact Track.pure ⟨by simp [flush, ho], inv_of hc hr⟩
  rw [if_neg hl, if_neg hl]
  simp only [sim_map, sim_bind, map_bind, bind_map_left, Functor.map_map]
  refine run_then (.inr (.finish j resp)) t hc ?_
  rintro ⟨l, d⟩ t g c' J' hc' hg hJ
  replace hr := hr.next hg hJ
  replace hs : g.sessions[j]?.join = some s := by rw [hg]; exact hs
  obtain ⟨x, q, hx, hq, -, hv⟩ := (hr.uRun n j hu).2 s hs
  have ht := (hr.tags s (List.mem_of_getElem? (Option.join_eq_some_iff.1 hs))).1
  replace hr := hr.close hs
  set g₁ : Fn := { g with sessions := g.sessions.set j (some { s with isOpen := false }) } with hg₁
  replace hc' : Core tag g₁ J' c' := { hc' with }
  have e : ({ blank g with sessions := (blank g).sessions.set j (some
      { ({ s with inputs := [[]] } : Session) with isOpen := false }) } : Fn) = blank g₁ := by
    simp [blank, hg₁, List.map_set]
  simp only [e, blank_settle v s hx]
  have : (if s.isOpen then (g₁.settle S.reqId v s resp d).map (Prod.map id blank) else none) =
      (if s.isOpen then g₁.settle S.reqId v s resp d else none).map (Prod.map id blank) := by
    split_ifs <;> rfl
  rw [this]
  rcases hz : (if s.isOpen then g₁.settle S.reqId v s resp d else none) with _ | ⟨is, g₂⟩
  · exact Track.pure ⟨by simp [flush, hJ.out, ho], inv_mk (f := { g₁ with rejected := g₁.rejected + 1 })
      { hc' with } { hr with } (by simp [blank, hg₁, List.map_set])⟩
  split_ifs at hz
  obtain ⟨i, rfl, hi⟩ := hr.settle hx ht hz
  have := deliver_track (W := W) hc' hr hq hv hi
  simp only [hx, ht, List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Option.map_some,
    Prod.map, id, List.headD_cons, sim_map, Functor.map_map, bind_pure_comp]
  exact this.map (fun _ => False.elim) fun y o e =>
    ⟨by simp [flush, e.1, hJ.out, ho], inv_of e.2.1 e.2.2⟩

omit ho hc hr

/-- Unless the server fails, Fig. 3 with the simulator built from `X` shows the environment what the
protocol shows it in the ideal world of Spec/Uc/Functionality. -/
theorem ideal_lift (hn : S.nOut = 1) (Z : Env M free len Leak α) :
    Lift (fun o y => o.2 = true ∨ o.1 = y) 0 (Uc.ideal S X v lim (under S.reqId tag true Z))
      (ideal both (srv tag) (simulator S X v lim tag len) Z) := by
  have e : Uc.ideal S X v lim (under S.reqId tag true Z) = (W.M.run
      (Z.sim (ours S X v lim tag) ({}, X.init, {}))).map fun o => (o.1, o.2.1.failed) := by
    have : Uc.ideal S X v lim (under S.reqId tag true Z) = W.M.run (Prod.fst <$>
        (under S.reqId tag true Z).sim (inner S X v lim) (X.init, {})) := by
      unfold Uc.ideal; congr 3
    rw [this, under, wrap_eq, sim_map, sim_sim, ← run_map']
    simp only [Functor.map_map]; rfl
  rw [e, ideal, run_map']
  refine Lift.map_iff (Track.run (Inv S X tag len) (·.1.failed) (fun q s u => failed_stays q s u) ?_ Z
    ⟨rfl, rfl, rfl, ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩, ?_⟩)
  · rintro q ⟨p, t, f⟩ ⟨⟨p', _, _, c⟩, J⟩ ⟨e₁, e₂, ho, hc, hr⟩ -
    cases e₁; cases e₂
    rcases q with q | _ | (_ | _ | _ | _) | (_ | _ | _ | _)
    exacts [step_adv ho hc hr _, step_hash ho hc hr _ _, step_init ho hc hr, step_offline ho hc hr _,
      step_eval ho hc hr _ _ _, step_sndr ho hc hr _, step_compromise ho hc hr, step_key ho hc hr _ _,
      step_req ho hc hr hn _ _, step_resp ho hc hr _ _]
  · constructor <;> simp [Stage.blank, simulator]

theorem real_map {β} (g : α → β) (Z : Uc.Env M free Leak α) :
    real S lim (g <$> Z) = (real S lim Z).map g := by
  simp only [real, serve_map, run_map', PMF.map_comp]; rfl

theorem ideal_map {β} (g : α → β) (Z : Uc.Env M free Leak α) :
    Uc.ideal S X v lim (g <$> Z) = (Uc.ideal S X v lim Z).map g := by
  simp only [Uc.ideal, sim_map, run_map', PMF.map_comp]; rfl

theorem adv_le_of_lift {r i : PMF (Bool × Bool)} {j : PMF Bool} {ε : ℝ≥0∞}
    (h : Lift (fun o y => o.2 = true ∨ o.1 = y) 0 i j)
    (hε : ∀ g : Bool × Bool → Bool, adv (r.map g) (i.map g) ≤ ε) :
    adv (r.map Prod.fst) j ≤ ε + Pr r (·.2 = true) := by
  refine adv_le_of_close (Close.of_le fun E => ?_)
  classical
  have a : Pr r (fun o => E o.1 ∧ o.2 ≠ true) ≤ Pr i (fun o => E o.1 ∧ o.2 ≠ true) + ε := by
    have := (le_add_adv (r.map fun o => decide (E o.1 ∧ o.2 ≠ true)) _).trans
      (add_le_add le_rfl (hε _))
    simpa only [← pr_true_eq, Pr_map, decide_eq_true_eq] using this
  have b : Pr i (fun o => E o.1 ∧ o.2 ≠ true) ≤ Pr j E := by
    simpa using h.pr_le (E := fun o => E o.1 ∧ o.2 ≠ true) (E' := E) fun o y e m =>
      (e.resolve_left m.2) ▸ m.1
  rw [Pr_map, ← add_assoc]
  refine le_trans (Pr_mono _ fun o _ m => ?_) ((Pr_or r (fun o => E o.1 ∧ o.2 ≠ true) _).trans
    (add_le_add (a.trans (add_le_add b le_rfl)) le_rfl))
  by_cases o.2 = true <;> simp [*]

/-- The protocol realises Fig. 3 with both amendments. The error is that of the simulation theorem
for the environment joined with the protocol, plus the probability that the real server fails. -/
theorem realises (hn : S.nOut = 1) (Z : Env M free len Leak Bool) {ε : ℝ≥0∞}
    (hε : ∀ g : Bool × Bool → Bool, ucAdv S X v lim (g <$> under S.reqId tag true Z) ≤ ε) :
    adv ((real S lim (under S.reqId tag true Z)).map Prod.fst)
        (ideal both (srv tag) (simulator S X v lim tag len) Z) ≤
      ε + Pr (real S lim (under S.reqId tag true Z)) (·.2 = true) :=
  adv_le_of_lift (ideal_lift hn Z) fun g => by rw [← real_map, ← ideal_map]; exact hε g

end Sylvanite.Final.Uc.Jkx
