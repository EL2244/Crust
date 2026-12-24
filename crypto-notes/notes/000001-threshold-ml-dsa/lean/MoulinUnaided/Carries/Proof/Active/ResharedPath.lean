import MoulinUnaided.Carries.Witness.ActiveReshare
import MoulinUnaided.Proof.Active.ResharedPath
/-! # Steps of honest parties beside a corrupt one, along the path of the resharing

On the path, each opening is the default one, `G` answers one fixed pair, and the keys with party 2 are the default key. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Reshared
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Suite MoulinUnaided.Joined MoulinUnaided.Played
open Moulin.Engine (Crs Tossed)
open IdealSigner (Oracle)
open Middle (Table)
open MoulinUnaided.Witness (mem_pure mem_unif)
open _root_.MoulinUnaided.Joined.Path (bump fixed_map')
open _root_.MoulinUnaided.Joined.WirePath (Said)
open MoulinUnaided.Active.Reshared
open MoulinUnaided.OneKey.Played (On On.pure On.bind On.map On.split On.draw bad)
attribute [local irreducible] layout handed Engine.crs

variable (T : Tools G₅)
abbrev WiredC : Scheme τ (Opened T) (Opened.Ans T) := (openedC caps T limits 5).onWire T.suite (fun x => .ask (.inl x) .ret)
  ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩
abbrev modelC : Model (WiredC T) := wired (τ := τ) (boardC caps T limits 5)
abbrev CfgC := Config (WiredC T)
variable {T}
def hostC (x : Move (Real (closedC caps T limits 5) T.suite)) (c : CfgC T) : Prog (Opened T) (Opened.Ans T) (x.Reply × CfgC T) :=
  ((upC x).via (carry (τ := τ))).serve (modelC T).answer c
variable (σ : Streams T) {α β : Type}
def CanC {α : Type} (p : MovesC T α) (c : CfgC T) (P : α → CfgC T → Prop) : Prop := ∃ a c', Walk (rel σ) (p.serve hostC c) () (a, c') () ∧ P a c'
def GetsC {α : Type} (p : NetC T α) (c : CfgC T) (P : α → CfgC T → Prop) : Prop := CanC σ p.run c fun r c' => ∃ a, r = some a ∧ P a c'
abbrev P₅C (T : Tools G₅) := openedC caps T limits 5
variable {σ}

/-! ## Channel code -/
theorem code_onC {i : ℕ} (hi : i ≠ 2) {p : T.suite.Code α} {a} (h : Cx σ i p a) (z) {N} (t : Tame N) :
    ∃ N', Tame N' ∧ Goes σ (((P₅C T).code T.suite p).serve ((WiredC T).link bad i) (z, N, ())) (a, z, N', ()) := by
  induction p generalizing N with
  | ret b => cases h; exact ⟨N, t, .ret _ _⟩
  | draw d k ih =>
    cases h with | draw b hb h => obtain ⟨N', t', o⟩ := ih b h t; exact ⟨N', t', .draw b hb o⟩
  | ask y k ih =>
    cases h with | ask r _ hy h =>
    obtain ⟨N₁, t₁, o₁⟩ : ∃ N₁, Tame N₁ ∧ Goes σ (Suite.serve (src T) bad (some i) y (N, ())) (r, N₁, ()) := by
      cases y with
      | stream j x =>
        obtain ⟨rfl, ok⟩ := hy
        refine ⟨N, t, ?_⟩
        simp only [Suite.serve, if_neg hi, flow, t.2]
        split_ifs with q
        exacts [.ret _ _, .ask _ () ⟨ok q, rfl⟩ (.ret _ _)]
      | G a j r' => cases hy; exact hash_goes _ _ _ _ t
      | key => exact hy.elim
    obtain ⟨N', t', o⟩ := ih _ h t₁
    exact ⟨N', t', Goes.bind (a := (r, z, N₁, ())) (o₁.map fun r : y.Ans × T.suite.Net × Unit => (r.1, z, r.2)) o⟩

/-! ## The party's own code -/
theorem party_onC {i ok} {e : T.suite.Proof} {g} (g₁ : ∀ z, g (.inl (.inl z)) = .ask (.inl (.inl (.inl z))) .ret)
    (g₂ : ∀ y, g (.inl (.inr y)) = .ask (.inl (.inr y)) .ret) (g₃ : ∀ y, g (.inr y) = .ask (.inr y) .ret) {p : Party α} {b t r}
    (h : Runs σ.tab i ok e p b t r) (o live coins N) :
    Goes σ ((((p.via (JoinedWhole.pass caps T.engine)).via g).serve ((P₅C T).inStep T.suite (fun x => .ask (.inl x) .ret) ok e) t).serve
      ((WiredC T).link bad i) ((o, (b, live), coins), N)) ((r.1, r.2.2), (o, (r.2.1, live), coins), N) := by
  induction p generalizing b t with
  | ret a => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .ret _ _
  | draw d k ih => obtain ⟨a, ha, h⟩ := On.draw.1 h; exact .draw a ha (ih a h)
  | ask y k ih =>
    rcases y with (y | _ | ⟨sid, u, new⟩) | y <;> simp only [Prog.via, JoinedWhole.pass, Prog.bind, g₁, g₂, g₃]
    · exact .ask (σ.tab y) () rfl (ih _ h)
    · exact ih _ h
    · obtain ⟨a, ha, h⟩ := On.split (p := own i ok e (.inl (.inr (.fetch sid u new))) (b, t)) h
      rw [own, map_eq_pure_bind] at ha
      obtain ⟨c, hc, ha⟩ := ha.split
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
      refine Walk.bind (a := (c.1, (o, (c.2.1, live), coins), N)) ?_ (ih _ h)
      show Goes σ (_ <$> Prog.via _ (_ <$> _)) _
      rw [via_map]
      exact ((on_goes hc).map _).map _
    · exact ih _ h
theorem step_onC {i n ok} (hi : i ≠ 2) {e : T.suite.Proof} {x m R b r} (hx : x.isRight → n ∈ R) (o) {live : Lives} (coins N)
    (ho : (asked x).elim True fun y => live y.1 y.2) (h : Runs σ.tab i ok e (Machine.step i n m x) b [] r) :
    Goes σ ((((P₅C T).step i n x () (m, R)).serve ((P₅C T).inStep T.suite (fun x => .ask (.inl x) .ret) ok e) []).serve ((WiredC T).link bad i)
      ((o, (b, live), coins), N)) (((r.1.1, r.1.2, insert n R), r.2.2), (o, (r.2.1, live), coins), N) := by
  show Goes σ (Prog.serve _ (Prog.serve _ (Prog.via ?g ((closedC caps T limits 5).step i n x () (m, R))) _) _) _
  have go := (party_onC (σ := σ) (g := ?g) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h o live coins N).map
    fun u => (((u.1.1.1, u.1.1.2, insert n R), u.1.2), u.2)
  rw [← serve_map ((WiredC T).link bad i) _ (fun u : (_ × Machine) × Said => ((u.1.1, u.1.2, insert n R), u.2)),
    ← serve_map _ _ (fun u : _ × Machine => (u.1, u.2, insert n R)), ← via_map] at go
  rw [show (closedC caps T limits 5).step i n x () (m, R) = _ from if_neg fun h => h.2 (hx h.1)]
  cases e' : asked x with
  | none => exact (congrArg (fun p => Goes σ (Prog.serve _ (Prog.serve _ (Prog.via _ p) _) _) _) (if_pos trivial)).mpr go
  | some y =>
    rw [e'] at ho
    refine Walk.bind (a := ((∃ j ∈ some i, ¬ bad j) ∧ live y.1 y.2, (o, (b, live), coins), N)) (.ret _ _) ?_
    exact (congrArg (fun p => Goes σ (Prog.serve _ (Prog.serve _ (Prog.via _ p) _) _) _) (if_pos ⟨⟨i, rfl, hi⟩, ho⟩)).mpr go

/-! ## Moves of the relay -/
variable {c : CfgC T}
theorem CanC.then {p : MovesC T α} {k : α → MovesC T β} {P P'} (h : CanC σ p c P) (i : ∀ a c, P a c → CanC σ (k a) c P') : CanC σ (p >>= k) c P' := by
  obtain ⟨a, c', hr, h⟩ := h
  obtain ⟨a', c'', hr', h⟩ := i _ _ h
  exact ⟨a', c'', by rw [serve_seq]; exact hr.bind hr', h⟩
theorem CanC.pure {a : α} {P} (h : P a c) : CanC σ (pure a) c P := ⟨a, c, .ret _ _, h⟩
theorem CanC.mono {p : MovesC T α} {P P' : α → _ → Prop} (h : CanC σ p c P) (i : ∀ a c, P a c → P' a c) : CanC σ p c P' :=
  let ⟨a, c', hr, h⟩ := h; ⟨a, c', hr, i _ _ h⟩
theorem GetsC.then {p : NetC T α} {k : α → NetC T β} {P P'} (h : GetsC σ p c P) (i : ∀ a c, P a c → GetsC σ (k a) c P') : GetsC σ (p >>= k) c P' :=
  CanC.then (p := p.run) h fun _ c ⟨a, e, q⟩ => by subst e; exact i a c q
theorem GetsC.pure {a : α} {P} (h : P a c) : GetsC σ (pure a) c P := CanC.pure ⟨a, rfl, h⟩
theorem GetsC.mono {p : NetC T α} {P P' : α → _ → Prop} (h : GetsC σ p c P) (i : ∀ a c, P a c → P' a c) : GetsC σ p c P' :=
  CanC.mono h fun _ c ⟨a, e, q⟩ => ⟨a, e, i a c q⟩
theorem GetsC.need {x : Option α} {a} {k : α → NetC T β} {P} (e : x = some a) (h : GetsC σ (k a) c P) : GetsC σ (needC x >>= k) c P := by
  subst e; exact h
theorem CanC.lift {p : MovesC T α} {P} (h : CanC σ p c P) : GetsC σ (OptionT.lift p) c P := h.then fun a _ q => .pure ⟨a, rfl, q⟩
theorem can_resourceC {y r z'} (h : Goes σ ((WiredC T).ideal c.log.Corrupt none y c.shared) (r, z')) :
    CanC σ (resourceC y) c fun a c' => a = some r ∧ c' = { c with shared := z' } := by
  refine ⟨_, _, ?_, rfl, rfl⟩
  rw [resourceC, serve_call]
  show Goes σ (((modelC T).answer (.ideal none y) c).bind fun r => .ret (r.1, r.2)) _
  rw [Model.answer, if_pos nofun]
  exact Walk.bind (h.map _) (.ret _ _)
/-- Party 2 is corrupt, party `i` started runs below `k i` alone, and none of them signs. -/
structure AtC (u : Rest T) (c : CfgC T) (k : ℕ → ℕ) (m : ℕ → Machine) (l : ℕ → T.suite.Local) (b : Prep) : Prop where
  corrupt : c.log.Corrupt = (· = 2)
  started : ∀ i n t, c.log.Started i n t → n < k i ∧ ∀ r, t ≠ .sign r
  state : ∀ i, (c.state i).1.1 = m i ∧ (c.state i).2 = l i ∧ ∀ n < k i, n ∈ (c.state i).1.2
  shared : c.shared.1 = (u.1, (b, u.2.1), u.2.2)
  tame : Tame c.shared.2.1
theorem plain_startedC {w : Log (WiredC T)} {i n t} : (plain w).Started i n t ↔ w.Started i n t := by
  simp only [Log.Started, plain, List.mem_map]
  constructor
  · rintro ⟨_, _, ⟨_, _, x | x, o, l⟩ | _, h, e⟩ <;> cases e; exact ⟨_, _, h⟩
  · rintro ⟨o, l, h⟩; exact ⟨_, _, _, h, rfl⟩
variable {u k m l b}
theorem can_hashC (A : AtC u c k m l b) (a j r) :
    GetsC σ (.mk (resourceC (.inr (.G a j r)))) c fun y c' => y = (default, 0) ∧ AtC u c' k m l b := by
  obtain ⟨N, t, o⟩ := hash_goes (σ := σ) none a j r A.tame
  refine (can_resourceC (r := (default, 0)) (z' := (c.shared.1, N, ())) ?_).mono fun _ _ ⟨e, e'⟩ =>
    ⟨_, e, rfl, e' ▸ ⟨A.corrupt, A.started, A.state, A.shared, t⟩⟩
  rw [A.corrupt]; exact o.map fun r => (r.1, c.shared.1, r.2)
theorem can_drawC {μ : PMF α} {a} (h : a ∈ μ.support) : GetsC σ (OptionT.lift (sample μ)) c fun r c' => r = a ∧ c' = c :=
  CanC.lift ⟨a, c, .draw a h (.ret _ _), rfl, rfl⟩
theorem can_goC {i n x} (hi : i ≠ 2) {e : T.suite.Proof} {ok l₁ o nt m' b' acts ms l₂} (A : AtC u c k m l b) (hx : Due (k i) n x e)
    (h₁ : Cx σ i (hear i (l i) e) (ok, l₁)) (h₂ : Runs σ.tab i ok e ((m i).step i n x) b [] (((o, nt), m'), b', acts))
    (h₃ : Cx σ i (emitAll (emit i n e) acts l₁) (ms, l₂)) : GetsC σ (goC i n x e) c fun r c' => r = (ms, nt) ∧
      AtC u c' (bump k i x) (update m i m') (update l i l₂) b' := by
  obtain ⟨w, st, z, N, ⟨⟩⟩ := c
  obtain ⟨W, W', S, rfl, t⟩ := A
  dsimp only at W W'
  have ho : (asked x).elim True fun y => u.2.1 y.1 y.2 := by
    rcases hx with ⟨t, rfl, no, -⟩ | ⟨q, -⟩
    · cases t <;> first | trivial | exact absurd rfl (no _)
    · cases x; exacts [(nomatch q), trivial]
  have ok' : ¬ w.Corrupt i ∧ (modelC T).allows w i n (x.map id (·, e)) ∧ ((x.map id (·, e)).isLeft → ∀ t, ¬ w.Started i n t) := by
    refine ⟨W ▸ hi, ?_, fun q t s => ?_⟩
    · refine (Set.encard_le_encard (t := ∅) fun y hy => ?_).trans (Set.encard_empty.trans_le zero_le')
      obtain ⟨h', S, msg, hy | ⟨j, n', q⟩⟩ := hy
      · rcases hx with ⟨t, rfl, no, -⟩ | ⟨q, -⟩
        exacts [no _ (Sum.inl.inj hy), by cases x <;> cases q; cases hy]
      · exact (W' _ _ _ (plain_startedC.1 q)).2 _ rfl
    · rcases hx with ⟨_, -, -, q', -⟩ | ⟨q', -⟩
      · have := (W' _ _ _ s).1; omega
      · cases x
        exacts [(nomatch q'), nomatch q]
  have e₁ : (x.map id (·, e)).elim (fun _ => .none) (·.2) = e := by
    rcases hx with ⟨_, rfl, -, -, q⟩ | ⟨q, -⟩
    exacts [q.symm, by cases x <;> cases q; rfl]
  have e₂ : (x.map id (·, e)).map id (·.1) = x := by cases x <;> rfl
  have es : st i = ((m i, (st i).1.2), l i) := Prod.ext (Prod.ext (S i).1 rfl) (S i).2.1
  obtain ⟨N₁, t₁, o₁⟩ := code_onC hi h₁ (u.1, (b, u.2.1), u.2.2) t
  obtain ⟨N₂, t₂, o₂⟩ := code_onC hi h₃ (u.1, (b', u.2.1), u.2.2) t₁
  have run : Goes σ (((WiredC T).step i n (x.map id (·, e)) () (st i)).serve ((WiredC T).link bad i) ((u.1, (b, u.2.1), u.2.2), N, ()))
      ((((o, ms), nt), (m', insert n (st i).1.2), l₂), (u.1, (b', u.2.1), u.2.2), N₂, ()) := by
    rw [es]
    simp only [e₁, e₂]
    erw [serve_seq]
    refine Walk.bind o₁ ?_
    erw [serve_seq]
    refine Goes.bind (a := (((((o, nt), m', insert n (st i).1.2), acts), (u.1, (b', u.2.1), u.2.2), N₁, ()))) ?_ ?_
    · show Goes σ (Prog.serve _ (Prog.serve _ ((P₅C T).step i n x () (m i, (st i).1.2)) _) _) _
      refine step_onC (r := (((o, nt), m'), b', acts)) hi (fun q => ?_) u.1 u.2.2 (N₁, ()) ho h₂
      rcases hx with ⟨_, rfl, -⟩ | ⟨-, q'⟩
      exacts [(nomatch q), (S i).2.2 _ q']
    erw [serve_seq]
    exact Walk.bind o₂ (.ret _ _)
  have grow (j) : k j ≤ bump k i x j := by
    unfold bump; split_ifs
    · by_cases q : j = i
      exacts [by subst q; simp, (update_of_ne q ..).ge]
    · rfl
  have now : n < bump k i x i := by
    rcases hx with ⟨_, rfl, -, rfl, -⟩ | ⟨-, q⟩
    exacts [by simp [bump], q.trans_le (grow i)]
  refine ⟨some (ms, nt), ⟨w.add (.step i n (x.map id (·, e)) (o, ms) nt), update st i ((m', insert n (st i).1.2), l₂), (u.1, (b', u.2.1), u.2.2), N₂, ()⟩,
    ?_, _, rfl, rfl, ?_, fun j n' t ⟨o', l', s⟩ => ?_, fun j => ?_, rfl, t₂⟩
  · rw [goC, OptionT.run_mk, serve_map, serve_call]
    refine Walk.map (a := (some ((o, ms), nt), _)) _ ?_
    show Goes σ (((modelC T).answer (.step i n (x.map id (·, e))) _).bind fun r => .ret (r.1, r.2)) _
    rw [Model.answer, if_pos ok']
    refine Goes.bind (a := (some ((o, ms), nt), _)) (Goes.bind (a := ()) (.draw () (mem_pure _) (.ret _ _)) ?_) (.ret _ _)
    dsimp only
    rw [W]
    exact Walk.bind run (by convert Walk.pure _ _)
  · exact (funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left fun e => (by cases e), List.mem_cons_of_mem _⟩).trans W
  · rcases List.mem_cons.1 s with s | s
    · obtain ⟨rfl, rfl, q, -⟩ := Event.step.inj s
      refine ⟨now, ?_⟩
      rcases hx with ⟨_, rfl, no, -⟩ | ⟨q', -⟩
      exacts [Sum.inl.inj q ▸ no, by cases x <;> cases q'; cases q]
    · exact (W' j n' t ⟨o', l', s⟩).imp_left (·.trans_le (grow j))
  · by_cases q : j = i
    · subst q
      refine ⟨by simp, by simp, fun n' hn => ?_⟩
      simp only [update_self, Set.mem_insert_iff]
      by_cases en : n' = n
      · exact .inl en
      refine .inr ((S j).2.2 _ ?_)
      rcases hx with ⟨_, rfl, -, rfl, -⟩ | ⟨q, -⟩
      · rw [show bump k j (.inl _) = update k j (k j + 1) from if_pos rfl, update_self] at hn; omega
      · cases x <;> cases q; exact hn
    · have : bump k i x j = k j := by unfold bump; split_ifs; exacts [update_of_ne q .., rfl]
      simp only [update_of_ne q, this]; exact S j
end MoulinUnaided.OneKey.Reshared
