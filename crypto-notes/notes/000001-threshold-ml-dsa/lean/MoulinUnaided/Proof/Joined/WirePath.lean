import MoulinUnaided.Proof.Joined.PathGame
/-! # Steps of two honest parties on the engine and on real messages, along one path

On the path, the key of the pair is the default key, each opening is the default one, and `G` answers one fixed pair. -/
noncomputable section
namespace MoulinUnaided.Joined.WirePath
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Suite
open Moulin.Engine (Crs World Tossed)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps table mem_pure mem_then mem_unif Shown One)
open _root_.MoulinUnaided.Joined.Path (pair clean str fixed_map' bump)
attribute [local irreducible] layout handed Engine.crs

abbrev J := joined caps pair ∅ 2 4
variable {f : Functions} {α β : Type}
abbrev Cfg (f : Functions) := Config (Real J (suite f))
abbrev Net (f : Functions) := Prog (Move (Real J (suite f))) Move.Reply
abbrev Tabs (f : Functions) := (suite f).Net × ((suite f).Handle → Option (suite f).K)
abbrev Said := List (Act rounds Val F)
/-- The program can give `a` on the fixed oracles. -/
def On (p : Prog Oracle Oracle.Answer α) (a : α) : Prop := a ∈ (fixed table p).support
theorem On.pure (a : α) : On (pure a) a := mem_pure a
theorem On.bind {p : Prog Oracle Oracle.Answer α} {k : α → Prog Oracle Oracle.Answer β} {a b} (h : On p a) (h' : On (k a) b) : On (p >>= k) b :=
  mem_then a h h'
theorem On.map {p : Prog Oracle Oracle.Answer α} {a} (h : On p a) (g : α → β) : On (g <$> p) (g a) := by
  rw [On, fixed_map']; exact (PMF.mem_support_map_iff ..).2 ⟨a, h, rfl⟩
theorem On.split {p : Prog Oracle Oracle.Answer α} {k : α → Prog Oracle Oracle.Answer β} {b} (h : On (p >>= k) b) : ∃ a, On p a ∧ On (k a) b :=
  (PMF.mem_support_bind_iff ..).1 (Middle.fixed_bind' table p k ▸ h)
theorem On.draw {d : PMF β} {k : β → Prog Oracle Oracle.Answer α} {a} : On (.draw d k) a ↔ ∃ b ∈ d.support, On (k b) a :=
  PMF.mem_support_bind_iff ..

/-! ## Channel code -/
def flow (f : Functions) (x : (suite f).Input) : (suite f).Stream := f.prf default ((suite f).hashed x)
def tab (f : Functions) : (y : (suite f).Prim) → y.Ans | .stream _ x => flow f x | .G .. => (default, 0) | .key .. => ()
def Tame (T : Tabs f) : Prop := (∀ x y, T.1.G x = some y → y = (default, 0)) ∧ ∀ h k, T.2 h = some k → k = default
theorem lookup_on {X Y : Type} [Fintype Y] [Nonempty Y] {U : X → Option Y} {y₀ : Y} (h : ∀ x y, U x = some y → y = y₀) (x : X) :
    ∃ U', (∀ x y, U' x = some y → y = y₀) ∧ On (lookup U x) (y₀, U') := by
  unfold lookup
  split
  · rename_i y e; obtain rfl := h _ _ e; exact ⟨U, h, .pure _⟩
  · refine ⟨update U x (some y₀), fun x' y e => ?_, On.draw.2 ⟨y₀, mem_unif _, .pure _⟩⟩
    by_cases c : x' = x
    · subst c; rw [update_self] at e; exact (Option.some.inj e).symm
    · rw [update_of_ne c] at e; exact h _ _ e
theorem prim_on (i : ℕ) (y : (suite f).Prim) {T : Tabs f} (h : Tame T) :
    ∃ T', Tame T' ∧ On (Suite.serve (suite f).keyed clean (some i) y T) (tab f y, T') := by
  cases y with
  | stream j x =>
    obtain ⟨U, hU, o⟩ := lookup_on h.2 ((suite f).handle i j x)
    refine ⟨(T.1, U), ⟨h.1, hU⟩, ?_⟩
    simp only [Suite.serve, if_neg (id : ¬ clean i), if_neg (id : ¬ clean j)]
    exact (o.map _).map _
  | G a j r =>
    obtain ⟨U, hU, o⟩ := lookup_on h.1 (a, j, r)
    exact ⟨({ T.1 with G := U }, T.2), ⟨hU, h.2⟩, o.map _⟩
  | key n i' j k =>
    simp only [Suite.serve]
    refine ⟨_, ?_, .pure _⟩
    exact h
/-- Channel code on the path. -/
def cx (p : (suite f).Code α) : Prog Oracle Oracle.Answer α := p.via fun y => pure (tab f y)
theorem code_on (i : ℕ) {p : (suite f).Code α} {a} (h : On (cx p) a) (z) {T : Tabs f} (t : Tame T) :
    ∃ T', Tame T' ∧ On ((J.code (suite f) p).serve ((Real J (suite f)).link clean i) (z, T)) (a, z, T') := by
  induction p generalizing T with
  | ret b => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨T, t, .pure _⟩
  | draw d k ih =>
    obtain ⟨b, hb, h⟩ := On.draw.1 h
    obtain ⟨T', t', o⟩ := ih b h t
    exact ⟨T', t', On.draw.2 ⟨b, hb, o⟩⟩
  | ask y k ih =>
    obtain ⟨T₁, t₁, o₁⟩ := prim_on i y t
    obtain ⟨T', t', o⟩ := ih _ h t₁
    exact ⟨T', t', On.bind (o₁.map fun r => (r.1, z, r.2)) o⟩

/-! ## The party's own code -/
def host (i : ℕ) (ok : Prop) (e : (suite f).Proof) : (y : (Oracle ⊕ Ask) ⊕ Act rounds Val F) → Prep × Said →
    Prog Oracle Oracle.Answer (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds) y × Prep × Said)
  | .inl (.inl z), s => (·, s) <$> call z
  | .inl (.inr (.fetch sid t new)), s => (fun r => (r.1, r.2.1, s.2)) <$> (protocol caps).ideal clean (some i) (.fetch sid t new) (s.1, 0)
  | .inl (.inr (.name ..)), s => pure ((), s)
  | .inr y, s => pure ((Suite.answer ok e y s.2).1, s.1, (Suite.answer ok e y s.2).2)
abbrev Runs (i : ℕ) (ok : Prop) (e : (suite f).Proof) (p : Party α) (b : Prep) (t : Said) (r : α × Prep × Said) : Prop :=
  On (p.serve (host i ok e) (b, t)) r
theorem party_on {i ok} {e : (suite f).Proof} {p : Party α} {b t r} (h : Runs i ok e p b t r) (o live coins) (T : Tabs f) :
    On (((p.via (pass caps pair ∅ 2)).serve (J.inStep (suite f) (fun x => call x) ok e) t).serve ((Real J (suite f)).link clean i)
      ((o, (b, live), coins), T)) ((r.1, r.2.2), (o, (r.2.1, live), coins), T) := by
  induction p generalizing b t with
  | ret a => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .pure _
  | draw d k ih => obtain ⟨a, ha, h⟩ := On.draw.1 h; exact On.draw.2 ⟨a, ha, ih a h⟩
  | ask y k ih =>
    rcases y with (y | _ | ⟨sid, u, new⟩) | y
    · exact ih _ h
    · exact ih _ h
    · obtain ⟨a, ha, h⟩ := On.split (p := host i ok e (.inl (.inr (.fetch sid u new))) (b, t)) h
      rw [host, map_eq_pure_bind] at ha
      obtain ⟨c, hc, ha⟩ := ha.split
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
      refine On.bind (a := (c.1, (o, (c.2.1, live), coins), T)) ?_ (ih _ h)
      show On (_ <$> Prog.via _ (_ <$> _)) _
      rw [via_self]
      exact (hc.map _).map _
    · exact ih _ h
theorem runs_law {i ok} {e : (suite f).Proof} {p : Party α} {b t r} :
    Runs i ok e p b t r ↔ r ∈ (lawWith (fun y s => fixed table (host i ok e y s)) p (b, t)).support := by rw [Runs, On, Middle.fixed_serve]
theorem step_on {i n ok} {e : (suite f).Proof} {x m R b r} (hx : x.isRight → n ∈ R) (o) {live : Lives} (coins) (T : Tabs f)
    (ho : (asked x).elim True fun y => live y.1 y.2) (h : Runs i ok e (Machine.step i n m x) b [] r) :
    On (((J.step i n x () (m, R)).serve (J.inStep (suite f) (fun x => call x) ok e) []).serve ((Real J (suite f)).link clean i)
      ((o, (b, live), coins), T)) (((r.1.1, r.1.2, insert n R), r.2.2), (o, (r.2.1, live), coins), T) := by
  have go := (party_on h o live coins T).map fun u => (((u.1.1.1, u.1.1.2, insert n R), u.1.2), u.2)
  rw [← serve_map ((Real J (suite f)).link clean i) _ (fun u : (_ × Machine) × Said => ((u.1.1, u.1.2, insert n R), u.2)),
    ← serve_map _ _ (fun u : _ × Machine => (u.1, u.2, insert n R))] at go
  rw [show J.step i n x () (m, R) = _ from if_neg fun h => h.2 (hx h.1)]
  cases e' : asked x with
  | none => exact (congrArg (fun p => On (Prog.serve _ (Prog.serve _ p _) _) _) (if_pos trivial)).mpr go
  | some y =>
    rw [e'] at ho
    refine On.bind (a := ((∃ j ∈ some i, ¬ clean j) ∧ live y.1 y.2, (o, (b, live), coins), T)) (.pure _) ?_
    exact (congrArg (fun p => On (Prog.serve _ (Prog.serve _ p _) _) _) (if_pos ⟨⟨i, rfl, id⟩, ho⟩)).mpr go

/-! ## Moves of the relay -/
def Can (p : Net f α) (c : Cfg f) (P : α → Cfg f → Prop) : Prop := ∃ r, On (p.serve (wired (board caps pair ∅ 2 4)).answer c) r ∧ P r.1 r.2
variable {c : Cfg f}
theorem Can.then {p : Net f α} {k : α → Net f β} {P P'} (h : Can p c P) (i : ∀ a c, P a c → Can (k a) c P') : Can (p >>= k) c P' := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h⟩ := i _ _ h
  exact ⟨r', by rw [serve_seq]; exact hr.bind hr', h⟩
theorem Can.pure {a : α} {P} (h : P a c) : Can (pure a) c P := ⟨(a, c), .pure _, h⟩
theorem Can.mono {p : Net f α} {P P' : α → _ → Prop} (h : Can p c P) (i : ∀ a c, P a c → P' a c) : Can p c P' :=
  let ⟨r, hr, h⟩ := h; ⟨r, hr, i _ _ h⟩
/-- A relay that stops when something that it waits for is missing. -/
abbrev Stops (f : Functions) := OptionT (Net f)
def need (x : Option α) : Stops f α := OptionT.mk (pure x)
/-- A step of party `i` in its run `n` on the reply `x` with the proof `e`: what it lists, and its messages. -/
def go (i n : ℕ) (x : Command τ ⊕ In) (e : (suite f).Proof) : Stops f (Shown × List (suite f).Msg) :=
  OptionT.mk (Option.map (·.1) <$> call (Move.step (S := Real J (suite f)) i n (x.map id (·, e))))
/-- The relay can go on to a state that meets `P`, with nothing missing. -/
def Goes (p : Stops f α) (c : Cfg f) (P : α → Cfg f → Prop) : Prop := Can p.run c fun r c' => ∃ a, r = some a ∧ P a c'
theorem Goes.then {p : Stops f α} {k : α → Stops f β} {P P'} (h : Goes p c P) (i : ∀ a c, P a c → Goes (k a) c P') : Goes (p >>= k) c P' :=
  Can.then (p := p.run) h fun _ c ⟨a, e, q⟩ => e ▸ i a c q
theorem Goes.pure {a : α} {P} (h : P a c) : Goes (pure a) c P := Can.pure ⟨a, rfl, h⟩
theorem Goes.mono {p : Stops f α} {P P' : α → _ → Prop} (h : Goes p c P) (i : ∀ a c, P a c → P' a c) : Goes p c P' :=
  Can.mono h fun _ c ⟨a, e, q⟩ => ⟨a, e, i a c q⟩
theorem Goes.need {x : Option α} {k : α → Stops f β} {a P} (e : x = some a) (h : Goes (k a) c P) : Goes (need x >>= k) c P :=
  Goes.then (P := fun b c' => b = a ∧ c' = c) (Can.pure ⟨a, e, rfl, rfl⟩) fun _ _ ⟨q, q'⟩ => q ▸ q' ▸ h
theorem Can.lift {p : Net f α} {P} (h : Can p c P) : Goes (OptionT.lift p) c P := Can.then h fun a _ q => .pure ⟨a, rfl, q⟩
/-- The log: no party is corrupt, party `i` started the runs below `k i` on the commands `cmd`, and the notes. -/
structure Told (cmd : ℕ → Command τ) (w : Log (Real J (suite f))) (k : ℕ → ℕ) (notes : List (ℕ × ℕ × Note τ)) : Prop where
  corrupt : w.Corrupt = clean
  started : ∀ i n t, w.Started i n t ↔ n < k i ∧ t = cmd n
  noted : ∀ i n y, w.Noted i n y ↔ (i, n, y) ∈ notes
abbrev Rest := (Crs (pair.setup ∅ 2) × World (pair.setup ∅ 2)) × Lives × Tossed (pair.setup ∅ 2)
structure At (cmd : ℕ → Command τ) (u : Rest) (c : Cfg f) (k : ℕ → ℕ) (notes) (m : ℕ → Machine) (l : ℕ → (suite f).Local) (b : Prep) : Prop where
  told : Told cmd c.log k notes
  state : ∀ i, (c.state i).1.1 = m i ∧ (c.state i).2 = l i ∧ ∀ n < k i, n ∈ (c.state i).1.2
  shared : c.shared.1 = (u.1, (b, u.2.1), u.2.2)
  tame : Tame c.shared.2
theorem plain_started {w : Log (Real J (suite f))} {i n t} : (plain w).Started i n t ↔ w.Started i n t := by
  simp only [Log.Started, plain, List.mem_map]
  constructor
  · rintro ⟨_, _, ⟨_, _, x | x, o, l⟩ | _, h, e⟩ <;> cases e; exact ⟨_, _, h⟩
  · rintro ⟨o, l, h⟩; exact ⟨_, _, _, h, rfl⟩
variable {cmd u k notes m l b}
theorem can_go {i n x} {e : (suite f).Proof} {ok l₁ o nt m' b' acts ms l₂} (A : At cmd u c k notes m l b) (one : One cmd)
    (hx : x = .inl (cmd n) ∧ n = k i ∧ e = .none ∨ x.isRight ∧ n < k i) (ho : (asked x).elim True fun y => u.2.1 y.1 y.2)
    (h₁ : On (cx (hear i (l i) e)) (ok, l₁)) (h₂ : Runs i ok e ((m i).step i n x) b [] (((o, nt), m'), b', acts))
    (h₃ : On (cx (emitAll (emit i n e) acts l₁)) (ms, l₂)) : Goes (go i n x e) c fun r c' => r = (o, ms) ∧
      c'.log = c.log.add (.step i n (x.map id (·, e)) (o, ms) nt) ∧
      At cmd u c' (bump k i x) (nt.map (i, n, ·) ++ notes) (update m i m') (update l i l₂) b' := by
  obtain ⟨w, st, z, T⟩ := c
  obtain ⟨W, S, rfl, t⟩ := A
  have ok' : ¬ w.Corrupt i ∧ (wired (board caps pair ∅ 2 4)).allows w i n (x.map id (·, e)) ∧
      ((x.map id (·, e)).isLeft → ∀ t, ¬ w.Started i n t) := by
    refine ⟨W.corrupt ▸ id, ?_, fun q t s => ?_⟩
    · obtain ⟨s, hs⟩ := one
      refine (Set.encard_le_encard (t := {s}) fun y hy => ?_).trans (Set.encard_singleton s).le
      obtain ⟨h', S, msg, hy | ⟨j, n', q⟩⟩ := hy
      · rcases hx with ⟨rfl, -⟩ | ⟨q, -⟩
        exacts [hs _ _ _ _ _ (Sum.inl.inj hy), by cases x <;> cases q; cases hy]
      · exact hs _ _ _ _ _ ((W.started ..).1 (plain_started.1 q)).2.symm
    · rcases hx with ⟨-, q', -⟩ | ⟨q', -⟩
      · have := ((W.started ..).1 s).1; omega
      · cases x
        exacts [(nomatch q'), nomatch q]
  have e₁ : (x.map id (·, e)).elim (fun _ => .none) (·.2) = e := by
    rcases hx with ⟨rfl, -, q⟩ | ⟨q, -⟩
    exacts [q.symm, by cases x <;> cases q; rfl]
  have e₂ : (x.map id (·, e)).map id (·.1) = x := by cases x <;> rfl
  have es : st i = ((m i, (st i).1.2), l i) := Prod.ext (Prod.ext (S i).1 rfl) (S i).2.1
  obtain ⟨T₁, t₁, o₁⟩ := code_on i h₁ (u.1, (b, u.2.1), u.2.2) t
  obtain ⟨T₂, t₂, o₂⟩ := code_on i h₃ (u.1, (b', u.2.1), u.2.2) t₁
  have run : On (((Real J (suite f)).step i n (x.map id (·, e)) () (st i)).serve ((Real J (suite f)).link clean i) ((u.1, (b, u.2.1), u.2.2), T))
      ((((o, ms), nt), (m', insert n (st i).1.2), l₂), (u.1, (b', u.2.1), u.2.2), T₂) := by
    rw [es]
    simp only [e₁, e₂]
    erw [serve_seq]
    refine On.bind o₁ ?_
    erw [serve_seq]
    refine On.bind (a := (((((o, nt), m', insert n (st i).1.2), acts), (u.1, (b', u.2.1), u.2.2), T₁))) ?_ ?_
    · show On (Prog.serve _ (Prog.serve _ (J.step i n x () (m i, (st i).1.2)) _) _) _
      refine step_on (r := (((o, nt), m'), b', acts)) (fun q => ?_) u.1 u.2.2 T₁ ho h₂
      rcases hx with ⟨rfl, -⟩ | ⟨-, q'⟩
      exacts [(nomatch q), (S i).2.2 _ q']
    erw [serve_seq]
    exact On.bind o₂ (.pure _)
  refine ⟨(some (o, ms), ⟨w.add (.step i n (x.map id (·, e)) (o, ms) nt), update st i ((m', insert n (st i).1.2), l₂), (u.1, (b', u.2.1), u.2.2), T₂⟩),
    ?_, _, rfl, rfl, rfl, ⟨?_, fun j n' t => ?_, fun j n' y => ?_⟩, fun j => ?_, rfl, t₂⟩
  · show On (Prog.serve _ (_ <$> call _) _) _
    rw [serve_map, serve_call]
    refine On.map (a := (some ((o, ms), nt), _)) ?_ _
    rw [On, Middle.answer_step _ table _ i n _ () rfl ok', W.corrupt]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, run, rfl⟩
  · exact (funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left fun e => (by cases e), List.mem_cons_of_mem _⟩).trans W.corrupt
  · have := W.started j n' t
    simp only [Log.Started, Log.add, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
    rw [this]
    rcases hx with ⟨rfl, rfl, -⟩ | ⟨q, q'⟩
    · simp only [show bump k i (.inl (cmd (k i))) = update k i (k i + 1) from if_pos rfl, Sum.map_inl, id, Sum.inl.injEq]
      by_cases e : j = i
      · subst e; rw [update_self]
        constructor
        · rintro (⟨_, _, -, rfl, e, -⟩ | ⟨h, rfl⟩); exacts [⟨by omega, e⟩, ⟨by omega, rfl⟩]
        · rintro ⟨h, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl; exacts [.inr ⟨h, rfl⟩, .inl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩]
      · simp [e]
    · cases x <;> cases q
      simp [bump]
  · have := W.noted j n' y
    simp only [Log.Noted, Log.add, List.mem_cons, or_and_right, exists_or, Event.step.injEq, List.mem_append, List.mem_map,
      Prod.mk.injEq] at this ⊢
    rw [this]
    constructor
    · rintro (⟨_, _, _, ⟨rfl, rfl, -, -, e⟩, h'⟩ | h'); exacts [.inl ⟨y, e ▸ h', rfl, rfl, rfl⟩, .inr h']
    · rintro (⟨y', h', rfl, rfl, e⟩ | h'); exacts [.inl ⟨_, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, e ▸ h'⟩, .inr h']
  · by_cases q : j = i
    · subst q
      refine ⟨by simp, by simp, fun n' hn => ?_⟩
      simp only [update_self, Set.mem_insert_iff]
      by_cases en : n' = n
      · exact .inl en
      refine .inr ((S j).2.2 _ ?_)
      rcases hx with ⟨rfl, rfl, -⟩ | ⟨q, -⟩
      · rw [show bump k j (.inl (cmd (k j))) = update k j (k j + 1) from if_pos rfl, update_self] at hn; omega
      · cases x <;> cases q; exact hn
    · have : bump k i x j = k j := by unfold bump; split_ifs; exacts [update_of_ne q .., rfl]
      simp only [update_of_ne q, this]; exact S j
end MoulinUnaided.Joined.WirePath
