import Nunatak.Engine.Keygen.Proof.Wire.Notes
import Nunatak.Engine.Keygen.Proof.Wire.Accept
/-! # The last game in the middle is the game with the ideal link

With the ideal link's verdict, each tag and pad between the honest parties is read once, at a new point, so the bytes of a
body are uniform. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Common.Channels Nunatak.Protocol Hybrids Honest
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb : Type} {L : ℕ}

theorem uniform_bytes {m : Bytes} {n : ℕ} (hn : m.length = n) (h : n ≤ L) (ψ : Bytes → ℝ≥0∞) :
    mean (unif Tag) (fun t => mean (unif (Pad L)) fun P => ψ (addPad m P ++ List.ofFn t)) =
      mean (unif (Fin (n + 32) → Fin 256)) fun x => ψ (List.ofFn x) := by
  rw [← mean_unif_congr (Fin.appendEquiv n 32), mean_unif_prod, mean_comm (unif (Fin n → Fin 256))]
  refine mean_congr _ fun t _ => ?_
  have := congrArg (mean · fun y => ψ (y ++ List.ofFn t)) (Engine.Wire.map_addPad hn h)
  simp only [mean_map] at this
  refine this.trans (mean_congr _ fun a _ => ?_)
  exact congrArg ψ (List.ofFn_fin_append a t).symm

variable [Fintype Yb] [Nonempty Yb] (C : Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Tag)
  (F : Str32 → Name → (Yb × Link L) × KRec G) (c : Party) (expandA : Rho → Mat) (T : (x : Call G κ) → x.Reply)
  (U : PrfCall (ℕ × Str64) → Rec G Yb L)
/-- The real game's host with random records, on the fixed tables. -/
abbrev hostL := under (fixL T U) (Keygen.host F c expandA modeP)
/-- A message to the corrupt party as it travels, under the name and key `l`. -/
def sealed (l : Str64 × Str32) (ρ : ℕ) (i : Party) : Option (Msg G κ) → Option (Msg G κ ⊕ Bytes)
  | some (.body hd b) => let t := Mac ((F l.2 (.inr l.1)).1.2.1 (place ρ i)) (C.heads hd ++ C.enc b)
    some (.inr (addPad (C.enc b) ((F l.2 (.inr (nm l.1 (List.ofFn t)))).1.2.2 (place ρ i)) ++ List.ofFn t))
  | o => o.map .inl
/-- What `toLink` does once it has the input for the real game. -/
def answerL (N : List (Note G κ)) (n : Note G κ) (k : ℕ) (i : Party) (bad : Option (Msg G κ)) (honest : Bool) :
    Above G κ (Yb × Link L) (Option (Party → Option (Msg G κ ⊕ Bytes)) × List (Note G κ)) := do
  match ← askReal (.deliver k i bad honest) with
  | none => pure (none, N.set k { n with stopped := update n.stopped i true })
  | some view => do
    let l := (← askReal (.link k i)).getD 0
    let a ← (travel C nm l.1 (whole (view c))).via (foe Mac F c n l (n.stage i) i i)
    let x ← List.ofFn <$> sample (unif (Fin (C.len n.roles (n.stage i) i (third i c) + 32) → Fin 256))
    let b : Option (Msg G κ ⊕ Bytes) := (view (third i c)).map fun | .msg m => .inl m | .kind _ => .inr x
    pure (some (pairUp c i a b), N.set k { n with
      stage := update n.stage i (n.stage i + 1)
      seen := update n.seen (n.stage i) (update (n.seen (n.stage i)) i (whole (view c)))
      gave := update n.gave (n.stage i - 1) (update (n.gave (n.stage i - 1)) i (bodyOf bad))
      shown := update n.shown (n.stage i) (update (n.shown (n.stage i)) i (b.bind Sum.getRight?)) })
omit [Fintype Yb] [Nonempty Yb] in
/-- No tag or pad has been read at a place whose message is still to come. -/
def Unread (k : ℕ) (r : Run G κ (Yb × Link L)) (W : Tabs₂ L) : Prop := ∀ s ρ w, ρ ≤ 8 → w ≠ c → (r.party w).stage ≤ ρ →
  (∀ y, W.2 ((k, s, place ρ w), y) = none) ∧ ∀ x, W.1 ((k, s, place ρ w), x) = none
/-- The states of the last game in the middle and of the game with the ideal link. -/
def Both (u : (List (Run G κ (Yb × Link L)) × (ℕ → Wires)) × Tabs₂ L)
    (v : List (Note G κ) × List (Run G κ (Yb × Link L)) × Unit × Unit) : Prop :=
  v.2.1 = u.1.1 ∧ v.1.length = u.1.1.length ∧
    (∀ k r, u.1.1[k]? = some r → (∃ n, v.1[k]? = some n ∧ Match F c T U k r (u.1.2 k) n) ∧ Unread c k r u.2) ∧
    ∀ k, u.1.1.length ≤ k → (u.1.2 k = fun _ _ => none) ∧ ∀ s pl, (∀ y, u.2.2 ((k, s, pl), y) = none) ∧ ∀ x, u.2.1 ((k, s, pl), x) = none

variable {C nm Mac F c expandA T U} {s : List (Run G κ (Yb × Link L))} {S : ℕ → Wires} {W W' : Tabs₂ L} {N : List (Note G κ)}
  {k : ℕ} {r r' : Run G κ (Yb × Link L)} {n n' : Note G κ} {i : Party}
theorem Both.set (h : Both F c T U ((s, S), W) (N, s, (), ())) (e : s[k]? = some r) {S' : Wires} {hd : Handle} (k₁ : hd.1 = k)
    (a : At hd W W') (m : Match F c T U k r' S' n') (u : Unread c k r' W') :
    Both F c T U ((s.set k r', update S k S'), W') (N.set k n', s.set k r', (), ()) := by
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have f₁ (z : Handle × Str64) (h : z.1.1 ≠ k) : W'.1 z = W.1 z := a.2.2.1 z fun x => h (x ▸ k₁)
  have f₂ (z : Handle × Bytes) (h : z.1.1 ≠ k) : W'.2 z = W.2 z := a.2.2.2 z fun x => h (x ▸ k₁)
  refine ⟨rfl, by simpa using h.2.1, fun j q e' => ?_, fun j l => ?_⟩ <;> dsimp only at *
  · by_cases b : k = j
    · subst b
      rw [List.getElem?_set_self lt] at e'
      cases e'
      rw [update_self]
      exact ⟨⟨n', List.getElem?_set_self (h.2.1 ▸ lt), m⟩, u⟩
    rw [List.getElem?_set_ne b] at e'
    rw [List.getElem?_set_ne b, update_of_ne (Ne.symm b)]
    refine ⟨(h.2.2.1 j q e').1, fun s' ρ w l hw st => ?_⟩
    obtain ⟨g₁, g₂⟩ := (h.2.2.1 j q e').2 s' ρ w l hw st
    exact ⟨fun y => (f₂ _ (Ne.symm b)).trans (g₁ y), fun y => (f₁ _ (Ne.symm b)).trans (g₂ y)⟩
  · rw [List.length_set] at l
    have b : j ≠ k := by omega
    rw [update_of_ne b]
    exact ⟨(h.2.2.2 j l).1, fun s' pl => ⟨fun y => (f₂ _ b).trans (((h.2.2.2 j l).2 s' pl).1 y),
      fun y => (f₁ _ b).trans (((h.2.2.2 j l).2 s' pl).2 y)⟩⟩
theorem hostL_oracle (x : Call G κ) (u) : lawWith (hostL F c expandA T U) (askOracle x) u = .pure (T x, u) := by
  simp only [askOracle, lawWith_call, under, Keygen.host, lawWith_map, (fixes_plain T U 0).oracle, PMF.pure_map]
theorem hostL_link (k : ℕ) (i : Party) (u) : lawWith (hostL F c expandA T U) (askReal (.link k i)) u =
    .pure ((u.1[k]?).bind fun r => linkOf c r i, u) := by
  simp only [askReal, lawWith_call, under, Keygen.host, lawWith_pure, PMF.pure_map]
theorem hostL_deliver (e : s[k]? = some r) (a : ¬ (i = c ∨ (r.party i).done)) (bad : Option (Msg G κ)) (honest : Bool) :
    lawWith (hostL F c expandA T U) (askReal (.deliver k i bad honest)) (s, (), ()) =
      (stepLaw F c expandA T U k r i (inboxOf c r i bad honest)).map fun y =>
        (y.1.map fun x => showAll c x.1, s.set k (y.2.after i (r.party i).stage y.1), (), ()) := by
  simp only [askReal, lawWith_call, under, Keygen.host, e, if_neg a, lawWith_seq, (fixes_plain T U k).step, PMF.bind_map,
    PMF.map_bind, lawWith_pure, comp, PMF.pure_map]
  rfl
theorem joint_rest (h : Both F c T U ((s, S), W) (N, s, (), ())) (e : s[k]? = some r) (m : Match F c T U k r (S k) n)
    (a : ¬ (i = c ∨ (r.party i).done)) {ib : Option (Outbox G κ)} {bad : Option (Msg G κ)} {honest : Bool}
    (hib : ib.elim (.pure (none, r)) (stepLaw F c expandA T U k r i) = stepLaw F c expandA T U k r i (inboxOf c r i bad honest))
    (Φ : _ → ℝ≥0∞) (Φ' : _ → ℝ≥0∞) (ag : ∀ o u v, Both F c T U u v → Φ (o, u) = Φ' (o, v)) :
    mean (lawWith (zHost L) (rest C nm Mac F c expandA T U k r (S k) i ib) W)
        (fun y => Φ (y.1.1, (s.set k y.1.2.1, update S k y.1.2.2), y.2)) =
      mean (lawWith (hostL F c expandA T U) (answerL C nm Mac F c N n k i bad honest) (s, (), ()))
        fun y => Φ' (y.1.1, y.1.2, y.2) := by
  have hi : i ≠ c := fun x => a (.inl x)
  obtain ⟨n₁, n₂, -⟩ := third_facts i c hi
  have un := (h.2.2.1 k r e).2
  have lt := (List.getElem?_eq_some_iff.1 e).1
  rw [rest, answerL, mean_lawWith_seq, mean_lawWith_seq, hostL_deliver e a, mean_map,
    show lawWith (zHost L) (ib.elim _ _) W = (ib.elim (.pure (none, r)) (stepLaw F c expandA T U k r i)).map (·, W) by
      cases ib; exacts [(PMF.pure_map (·, W) (none, r)).symm, rfl], hib, mean_map]
  refine mean_congr _ fun y hy => ?_
  obtain ⟨e₁, ok⟩ := step_ok F c expandA T U k r i (m.placed i).1 hi _ y hy
  obtain ⟨o, q⟩ := y
  dsimp only at e₁ ok ⊢
  generalize q.tables = Tb at e₁
  subst e₁
  rcases o with _ | x
  · simp only [Option.elim_none, Option.map_none, mean_lawWith_pure]
    refine ag _ _ _ (h.set e (hd := (k, 0, place 0 0)) rfl (.refl ..) (m.stop i _ Tb) fun s' ρ w l hw st => un s' ρ w l hw ?_)
    by_cases b : w = i
    · simpa only [b, Run.after, update_self, PState.stop] using st
    · simpa only [Run.after, update_of_ne b] using st
  replace ok := ok x rfl
  have mine : (Run.after { r with tables := Tb } i (r.party i).stage (some x)).party i = x.2 := update_self ..
  have later {W' : Tabs₂ L} (a : At (k, x.2.sid, place (r.party i).stage i) W W') (l : (r.party i).stage ≤ 8 ∨ W' = W) :
      Unread c k (Run.after { r with tables := Tb } i (r.party i).stage (some x)) W' := fun s' ρ w lρ hw st => by
    have st' : (r.party w).stage ≤ ρ ∧ (w = i → (r.party i).stage < ρ) := by
      by_cases b : w = i
      · rw [b, mine, ok.stage] at st; rw [b]; exact ⟨by omega, fun _ => by omega⟩
      · exact ⟨by simpa only [Run.after, update_of_ne b] using st, fun x => absurd x b⟩
    obtain ⟨g₁, g₂⟩ := un s' ρ w lρ hw st'.1
    rcases l with l | rfl
    · have ne : (k, s', place ρ w) ≠ (k, x.2.sid, place (r.party i).stage i) := fun z => by
        obtain ⟨z₁, z₂⟩ := place_inj lρ l (congrArg (·.2.2) z)
        have := st'.2 z₂
        omega
      exact ⟨fun y => (a.2.2.2 _ ne).trans (g₁ y), fun y => (a.2.2.1 _ ne).trans (g₂ y)⟩
    · exact ⟨g₁, g₂⟩
  have seal₁ (st : PState G κ) (o : Option (Msg G κ)) : fixed (foeAns Mac F c T U k st i (r.party i).stage i)
      (travel C nm st.sid o) = .pure (sealed C nm Mac F (st.sid, st.keys (third i c)) (r.party i).stage i o) := by
    rcases o with _ | _ | _ | _ <;> rfl
  have seal₂ (l : Str64 × Str32) (o : Option (Msg G κ)) : (travel C nm l.1 o).via (foe Mac F c n l (r.party i).stage i i) =
      pure (sealed C nm Mac F l (r.party i).stage i o) := by
    rcases o with _ | _ | _ | _ <;> rfl
  have seal₃ : sealed C nm Mac F ((linkOf c (Run.after { r with tables := Tb } i (r.party i).stage (some x)) i).getD 0)
      (r.party i).stage i (x.1 c) = sealed C nm Mac F (x.2.sid, x.2.keys (third i c)) (r.party i).stage i (x.1 c) := by
    by_cases b : (r.party i).stage ≤ 1
    · have := ok.cast b c
      revert this
      rcases x.1 c with _ | _ | _ | _ <;> first | exact fun _ => rfl | exact nofun
    · rw [linkOf, mine, if_pos ⟨hi, by rw [ok.stage]; omega⟩]; rfl
  have seen : whole (showAll c x.1 c) = x.1 c := by unfold showAll shown; cases x.1 c <;> simp [whole]
  have fin := fun o => m.step hi Tb ok o
  simp only [m.roles, show inboxOf c r i bad honest c = bad from if_pos rfl] at fin
  simp only [Option.elim_some, Option.map_some, mine, seal₁, mean_lawWith_sample_seq, mean_pure, (m.stage i hi).1,
    m.roles]
  rw [mean_lawWith_seq (h := hostL F c expandA T U), hostL_link, mean_pure]
  simp only [List.getElem?_set_self lt, Option.bind_some, seal₂, seen, seal₃, pure_bind, bind_map_left, mean_lawWith_sample_seq,
    mean_lawWith_pure]
  rcases e₂ : x.1 (third i c) with _ | y | y | ⟨hd, b⟩
  iterate 3
    simp only [showAll, shown, e₂, if_neg n₁, Option.map_none, Option.map_some, mean_const, travel, via_pure, pure_bind,
      mean_lawWith_pure]
    exact ag _ _ _ (h.set e (hd := (k, x.2.sid, place (r.party i).stage i)) rfl (.refl ..) (fin _) (later (.refl ..) (.inr rfl)))
  have s₂ : 2 ≤ (r.party i).stage := by
    by_contra z
    have := ok.cast (by omega) (third i c)
    rw [e₂] at this; cases this
  have me : x.2.me = i := ok.base.1.trans (m.placed i).1
  obtain ⟨_, _, e', due, -⟩ := ((ok.gave s₂) (third i c) (by rwa [me])).2 _ e₂
  cases e'
  rw [me, ok.base.2.1, (m.placed i).2] at due
  obtain ⟨g₁, g₂⟩ := un x.2.sid _ i due.round.2 hi le_rfl
  simp only [showAll, shown, e₂, if_neg n₁, Option.map_some, travel, wrap, map_bind, map_pure, via_bind, via_call, via_pure,
    pairAns, bind_assoc, pure_bind, mean_lawWith_call_seq, both, tabled, mean_map, peek_new (g₁ _), peek_new (g₂ _),
    mean_lawWith_pure]
  refine Eq.trans ?_ (uniform_bytes (n := C.len n.roles (n.stage i) i (third i c))
    ((C.reads _ _ _ _ _ due).1.trans (by rw [m.roles, (m.stage i hi).1])) (C.len_le ..) fun z => Φ' (some (pairUp c i
      (sealed C nm Mac F (x.2.sid, x.2.keys (third i c)) (r.party i).stage i (x.1 c)) (some (.inr z))), N.set k
      ⟨r.roles, update n.stage i ((r.party i).stage + 1), n.stopped,
        update n.seen (r.party i).stage (update (n.seen (r.party i).stage) i (x.1 c)),
        update n.gave ((r.party i).stage - 1) (update (n.gave ((r.party i).stage - 1)) i (bodyOf bad)),
        update n.shown (r.party i).stage (update (n.shown (r.party i).stage) i (some z))⟩,
      s.set k (Run.after { r with tables := Tb } i (r.party i).stage (some x)), (), ()))
  refine mean_congr _ fun t _ => mean_congr _ fun P _ => ?_
  have at' : At (k, x.2.sid, place (r.party i).stage i) W (put W.1 (_, nm x.2.sid (List.ofFn t)) P,
      put W.2 (_, C.heads hd ++ C.enc b) t) := Wrapped.at (C := C) (nm := nm) (m := some (Msg.body (κ := κ) hd b))
    (.inr ⟨hd, b, t, P, rfl, rfl, puts_new (g₁ _) t, puts_new (g₂ _) P⟩)
  exact ag _ _ _ (h.set e rfl at' (fin _) (later at' (.inl due.round.2)))
theorem layer_deliver (bad : Option (Msg G κ)) (honest : Bool) (xs : Party → Option Bytes) (e : N[k]? = some n) :
    layer C nm Mac F c (.inr (.deliver k i bad honest xs)) N = if i = c ∨ n.stopped i ∨ 10 ≤ n.stage i then pure (none, N) else
      input C nm Mac F c n k i bad honest xs >>= fun y => answerL C nm Mac F c N n k i y.1 y.2 := by
  simp only [layer, e]; rfl
theorem joint_deliver (h : Both F c T U ((s, S), W) (N, s, (), ())) (e : s[k]? = some r) (m : Match F c T U k r (S k) n)
    (a : ¬ (i = c ∨ (r.party i).done)) (bad : Option (Msg G κ)) (honest : Bool) (xs : Party → Option Bytes)
    (Φ : _ → ℝ≥0∞) (Φ' : _ → ℝ≥0∞) (ag : ∀ o u v, Both F c T U u v → Φ (o, u) = Φ' (o, v)) :
    mean (lawWith (zHost L) (midDeliver C nm Mac F c expandA T U .ideal k r (S k) i bad honest xs) W)
        (fun y => Φ (y.1.1, (s.set k y.1.2.1, update S k y.1.2.2), y.2)) =
      mean (lawWith (hostL F c expandA T U) (input C nm Mac F c n k i bad honest xs >>= fun y =>
        answerL C nm Mac F c N n k i y.1 y.2) (s, (), ())) fun y => Φ' (y.1.1, y.1.2, y.2) := by
  have hi : i ≠ c := fun x => a (.inl x)
  unfold midDeliver input
  dsimp only
  rw [(m.stage i hi).1, m.shown]
  split
  · rw [pure_bind]; exact joint_rest h e m a rfl Φ Φ' ag
  rename_i h3
  replace h3 : 3 ≤ (r.party i).stage := by omega
  have foe' (x : LCall G) : lawWith (hostL F c expandA T U) (foe Mac F c n ((r.party i).sid, (r.party i).keys (third i c))
      ((r.party i).stage - 1) i c x) (s, (), ()) = .pure (foeAns Mac F c T U k (r.party i) i ((r.party i).stage - 1) c x, s, (), ()) := by
    rcases x with y | y | b
    exacts [rfl, rfl, expected_eq m hi (fun x => a (.inr (.inl x))) h3 (fun x => hostL_oracle x _) b]
  have halt : (none : Option (Outbox G κ)).elim (.pure (none, r)) (stepLaw F c expandA T U k r i) =
      stepLaw F c expandA T U k r i (inboxOf c r i (some (.cts [])) false) :=
    (rest_fails (S := S k) m.placed hi h3 fun st' tk => by
      obtain ⟨_, _, e', -⟩ := (tk c (by rw [(m.placed i).1]; exact hi.symm)).2.2 _ (if_pos rfl)
      cases e').symm
  simp only [bind_assoc, pure_bind, recv, mean_lawWith_sample_seq]
  rw [mean_lawWith_seq (h := hostL F c expandA T U), hostL_link, mean_pure]
  simp only [e, Option.bind_some, linkOf, if_pos (And.intro hi h3), Option.getD_some]
  rw [mean_lawWith_seq, law_via foe', mean_map, m.roles, ← (m.placed i).2]
  refine mean_congr _ fun b _ => ?_
  unfold verdict
  rcases b with _ | b
  · exact joint_rest h e m a halt Φ Φ' ag
  by_cases v : xs (third i c) = none ∨ xs (third i c) = S k ((r.party i).stage - 1) (third i c)
  · simp only [if_pos v]
    refine joint_rest h e m a ?_ Φ Φ' ag
    refine congrArg (stepLaw F c expandA T U k r i) (funext fun j => ?_)
    simp only [pairUp, inboxOf, if_neg (third_facts i c hi).1, if_true]
  · simp only [if_neg v]
    exact joint_rest h e m a halt Φ Φ' ag
theorem joint_host (x : Call G κ ⊕ Ask G κ Yb) (u) (v) (h : Both F c T U u v) : Joint (Both F c T U)
    (under (zHost L) (midHost C nm Mac F c expandA T U .ideal) x u) (under (hostL F c expandA T U) (layer C nm Mac F c) x v) := by
  obtain ⟨⟨s, S⟩, W⟩ := u
  obtain ⟨N, s', ⟨⟩, ⟨⟩⟩ := v
  obtain rfl : s = s' := h.1.symm
  rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · simp only [under, midHost, layer, lawWith_map, hostL_oracle, lawWith_pure, PMF.pure_map]
    exact .pure h
  · intro Φ Φ' ag
    simp only [under, midHost, layer, askReal, Keygen.host, Run.draw, map_bind, map_pure, bind_assoc, pure_bind, mean_map,
      mean_lawWith_call_seq, mean_lawWith_sample_seq, mean_lawWith_pure]
    refine mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_congr _ fun _ _ => ag _ _ _
      ⟨rfl, by simpa using h.2.1, fun k r e => ?_, fun k l => h.2.2.2 k (by simp at l; dsimp only; omega)⟩
    dsimp only at e ⊢
    by_cases l : k < s.length
    · rw [List.getElem?_append_left l] at e
      rw [List.getElem?_append_left (h.2.1 ▸ l)]
      exact h.2.2.1 k r e
    have lt := (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : k = s.length := by simp only [List.length_append, List.length_singleton] at lt; omega
    rw [List.getElem?_concat_length] at e
    cases e
    refine ⟨⟨_, by rw [← show N.length = s.length from h.2.1, List.getElem?_concat_length], fun _ => ⟨rfl, rfl⟩, rfl,
      (h.2.2.2 _ le_rfl).1.symm, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ l => absurd l (by simp [PState.init]), fun _ _ _ l => absurd l (by simp [PState.init])⟩,
      fun s' ρ w _ _ _ => (h.2.2.2 _ le_rfl).2 _ _⟩
  · cases e : s[k]? with
    | none =>
      have : N[k]? = none := List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.1 e; have := h.2.1; dsimp only at this; omega)
      simp only [under, midHost, layer, e, this, lawWith_pure, PMF.pure_map]
      exact .pure h
    | some r =>
      obtain ⟨⟨n, e', m⟩, -⟩ := h.2.2.1 k r e
      have d : (i = c ∨ n.stopped i ∨ 10 ≤ n.stage i) ↔ (i = c ∨ (r.party i).done) := by
        by_cases hi : i = c
        · simp [hi]
        · rw [(m.stage i hi).1, (m.stage i hi).2]; rfl
      simp only [under, midHost, e, layer_deliver bad honest xs e']
      by_cases a : i = c ∨ (r.party i).done
      · simp only [if_pos a, if_pos (d.2 a), lawWith_pure, PMF.pure_map]
        exact .pure h
      intro Φ Φ' ag
      simp only [if_neg a, if_neg (mt d.1 a), mean_map, mean_lawWith_map]
      exact joint_deliver h e m a bad honest xs Φ Φ' ag
  · simp only [under, midHost, layer, askReal, Keygen.host, lawWith_map, lawWith_call, lawWith_pure, PMF.pure_map]
    exact .pure h
  · have := Fixes.batch (F := F) (c := c) (expandA := expandA) (fixes_plain T U) k i p x s ((), ())
    simp only [under, midHost, layer, askReal, lawWith_map, lawWith_call, lawWith_pure, this, PMF.pure_map, Option.map_bind]
    convert Joint.pure h using 4
    simp only [comp]
    split <;> rfl
  · simp only [under, midHost, layer, askReal, Keygen.host, lawWith_map, lawWith_call, lawWith_pure, PMF.pure_map]
    exact .pure h
/-- On fixed tables, the last game in the middle is the game with the ideal link, played by `toLink`. -/
theorem mid_ideal (B : Adversary G κ Yb) : midWins C nm Mac F c expandA T U .ideal B =
    wins (fixL T U) (playWith F c expandA modeP (toLink C nm Mac F c B)) ((), ()) := by
  rw [midWins, playWith, toLink, wins_serve, wins_serve, wins_serve]
  exact wins_eq joint_host B ⟨rfl, rfl, fun _ _ e => by simp at e, fun _ _ => ⟨rfl, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩⟩

end Nunatak.Engine.Keygen.Wire
