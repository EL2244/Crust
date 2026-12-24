import SeedEngine.Setup.Proof.FollowRuns
/-! Off the bad events, the ideal world follows the game with moved keys. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Setting
open Function hiding eval
open scoped ENNReal
variable {G : Setting} {O : Type}
namespace Follow

/-- The state of the ideal step mirrors the runs. -/
structure Mirror (s : G.State (G.Link O)) (F : G.Func) : Prop where
  opened : ∀ m, F.opened m = owner' (s m)
  name : ∀ m, F.name m = (s m).input.map fun p => G.hashName p.2
  stored : ∀ m, F.stored m ↔ ∃ r, s m = .stored r
  echoed : Echoed s
  named : ∀ n k t, F.named n = some (k, t) → ∃ x ∈ s.names, G.hashName x = n ∧ Copies s x k t
  has : ∀ m r, s m = .stored r → (F.named r.head.name).isSome

/-- A move at one run that stores nothing. -/
theorem Mirror.move {s : G.State (G.Link O)} {F : G.Func} (h : Mirror s F) {m b} (a : After s (update s m b)) (nb : ∀ r, b ≠ .stored r)
    (ns : ∀ r, s m ≠ .stored r) {o n} (ho : o = update F.opened m (owner' b))
    (hn : n = update F.name m (b.input.map fun p => G.hashName p.2)) : Mirror (update s m b) { F with opened := o, name := n } := by
  have old {m' r} (e : update s m b m' = .stored r) : s m' = .stored r := by
    by_cases c : m' = m
    · subst c; rw [update_self] at e; exact absurd e (nb r)
    · rwa [update_of_ne c] at e
  subst ho hn
  refine ⟨fun m' => ?_, fun m' => ?_, fun m' => (h.stored m').trans ⟨fun ⟨r, e⟩ => ⟨r, a.stored _ _ e⟩, fun ⟨r, e⟩ => ⟨r, old e⟩⟩,
    fun m' r e l x y => a.matched (h.echoed m' r (old e) l x y), fun n k t e => ?_, fun m' r e => h.has m' r (old e)⟩
  · by_cases c : m' = m
    · subst c; simp
    · simp [update_of_ne c, h.opened]
  · by_cases c : m' = m
    · subst c; simp
    · simp [update_of_ne c, h.name]
  · obtain ⟨x, p, q, w⟩ := h.named n k t e
    exact ⟨x, a.names p, q, w.after a⟩

theorem Mirror.still {s : G.State (G.Link O)} {F : G.Func} (h : Mirror s F) {m b} (a : After s (update s m b)) (nb : ∀ r, b ≠ .stored r)
    (ns : ∀ r, s m ≠ .stored r) (ho : owner' b = owner' (s m)) (hn : b.input = (s m).input) : Mirror (update s m b) F :=
  h.move a nb ns (by rw [ho, ← h.opened, update_eq_self]) (by rw [hn, ← h.name, update_eq_self])

theorem mirror_step (ok : G.Ok) {g : Fn G (G.Link O)} {s F T} {c : G.Step (G.Link O)} {a : Call.Ans (.inl c)} {s' W}
    (mv : Move g s (.inl c) a s' W) (h : Mirror s F) (good : Good s') (nf : ¬ Forges (.inl c) (s, T) a) :
    Mirror s' (told c a s' F) ∧ ∀ n v, F.named n = some v → (told c a s' F).named n = some v := by
  have aft := after_move mv
  cases mv with
  | idle _ na =>
    have : told c (refusal (.inl c)) s F = F := by
      cases c with
      | start m i τ =>
        refine if_neg fun k => na ⟨?_, k.2⟩
        have := (h.opened m).symm.trans k.1
        cases e : s m <;> rw [e] at this <;> first | rfl | cases this
      | finish m macs => simp only [told, refusal]; split <;> simp
      | _ => rfl
    rw [this]; exact ⟨h, fun _ _ e => e⟩
  | start m i τ a e ci hi =>
    have : told (.start m i τ) (some a) (update s m (.salted i τ a)) F = { F with opened := update F.opened m (some (i, τ)) } :=
      if_pos ⟨by rw [h.opened, e]; rfl, ci, hi⟩
    rw [this]
    exact ⟨h.move aft nofun (by simp [e]) rfl (by
      rw [show (Run.salted i τ a : G.Run (G.Link O)).input = (s m).input by rw [e]; rfl, ← h.name, update_eq_self]), fun _ _ e => e⟩
  | name m salts i τ e =>
    have : told (.name m salts) (some ⟨i, τ, G.hashName (naming τ salts)⟩) (update s m (.named i (naming τ salts))) F =
        { F with name := update F.name m (some (G.hashName (naming τ salts))) } := by
      refine if_pos ⟨by rw [h.name, e]; rfl, i, τ, by rw [h.opened, e]; rfl, fun m' i' τ' a b => ?_⟩
      rw [h.name, Option.map_eq_some_iff] at a
      obtain ⟨⟨j, x⟩, p, q⟩ := a
      have mine : (update s m (.named i (naming τ salts)) m).input = some (i, naming τ salts) := by rw [update_self]; rfl
      obtain rfl := good.named (aft.names ⟨m', j, p⟩) ⟨m, i, mine⟩ q
      rw [h.opened, owner_of_input p] at b
      cases b
      refine ⟨rfl, ?_⟩
      rintro rfl
      obtain rfl := good.once (aft.input _ _ p) mine
      rw [e] at p; cases p
    rw [this]
    exact ⟨h.move aft nofun (by simp [e]) (by
      rw [show owner' (Run.named i (naming τ salts) : G.Run (G.Link O)) = owner' (s m) by rw [e]; rfl, ← h.opened, update_eq_self]) rfl,
      fun _ _ e => e⟩
  | deal m links i x r e d => subst d; exact ⟨h.still aft nofun (by simp [e]) (by rw [e]; rfl) (by rw [e]; rfl), fun _ _ e => e⟩
  | echo m got u r e d => subst d; exact ⟨h.still aft nofun (by simp [e]) (by rw [e]; rfl) (by rw [e]; rfl), fun _ _ e => e⟩
  | finish m macs r e =>
    by_cases p : Passes g r macs
    swap
    · simp only [if_neg p, told, update_self] at aft ⊢
      exact ⟨h.still aft nofun (by simp [e]) (by rw [e]; rfl) (by rw [e]; rfl), fun _ _ e => e⟩
    simp only [if_pos p, told, update_self] at aft good ⊢
    set s' := update s m (Run.stored r) with hs
    have now : s' m = .stored r := update_self ..
    have inp (m') : (s' m').input = (s m').input := by
      by_cases c : m' = m
      · rw [c, now, e]; rfl
      · rw [hs, update_of_ne c]
    have own (m') : owner' (s' m') = owner' (s m') := by
      by_cases c : m' = m
      · rw [c, now, e]; rfl
      · rw [hs, update_of_ne c]
    have cases' {m' u} (k : s' m' = .stored u) : (m' = m ∧ u = r) ∨ s m' = .stored u := by
      by_cases c : m' = m
      · rw [c, now] at k; cases k; exact .inl ⟨c, rfl⟩
      · rw [hs, update_of_ne c] at k; exact .inr k
    have ech : Echoed s' := fun m' u k l x y => aft.matched (by
      rcases cases' k with ⟨-, rfl⟩ | k
      · exact by_contra fun z => nf ⟨p, u, e, l, x, y, z⟩
      · exact h.echoed m' u k l x y)
    have : storeF m (namedKeys s' r.named) (namedStreams s' r.named) F = { F with
        stored := update F.stored m True
        named := update F.named r.head.name (some ((F.named r.head.name).getD (namedKeys s' r.named, namedStreams s' r.named))) } := by
      have a : F.opened m = some (r.party, r.named.1) := by rw [h.opened, e]; rfl
      have b : F.name m = some r.head.name := by rw [h.name, e]; rfl
      simp only [storeF, a, b]
      refine if_pos fun j x y => ?_
      obtain ⟨n, u, k, z, w⟩ := ech.all now x y
      have := input_of_sent k
      exact ⟨n, by rw [h.opened, ← own, owner_of_input this, w, z], by rw [h.name, ← inp, this, z]; rfl⟩
    rw [this]
    have grow (n v) (k : F.named n = some v) : update F.named r.head.name
        (some ((F.named r.head.name).getD (namedKeys s' r.named, namedStreams s' r.named))) n = some v := by
      by_cases c : n = r.head.name
      · subst c; simp [k]
      · rwa [update_of_ne c]
    refine ⟨⟨fun m' => (h.opened m').trans (own m').symm, fun m' => by rw [inp]; exact h.name m', fun m' => ?_, ech,
      fun n k t z => ?_, fun m' u k => ?_⟩, grow⟩
    · by_cases c : m' = m
      · subst c; simp [now]
      · simp only [hs, update_of_ne c]; exact h.stored m'
    · cases w : F.named n with
      | some v =>
        obtain rfl : v = (k, t) := Option.some.inj ((grow n v w).symm.trans z)
        obtain ⟨x, a, b, c⟩ := h.named n k t w
        exact ⟨x, aft.names a, b, c.after aft⟩
      | none =>
        by_cases c : n = r.head.name
        · subst c
          simp only [update_self, w, Option.getD_none, Option.some.injEq, Prod.mk.injEq] at z
          exact ⟨r.named, names_of_sent (sent_of_stored now), rfl, z.1 ▸ z.2 ▸ ech.copies ok now⟩
        · simp only [update_of_ne c, w] at z; cases z
    · rcases cases' k with ⟨-, rfl⟩ | k
      · simp
      · obtain ⟨v, w⟩ := Option.isSome_iff_exists.1 (h.has m' u k)
        dsimp only; rw [grow _ v w]; rfl

/-- The entries for labels of other steps. -/
def other (T : Plains G O) (o : O) (x : G.Named) (a : Sym2 G.H) (y : G.X) : Option (G.Out y) := T (o, x, a, .inr y)
def stream (U : Draws G) (n : G.Dg) (a : Sym2 G.H) (y : G.X) : Option (G.Out y) := U (.inr (n, a, y))

def putP (T : Plains G O) (z : O × G.Plain) (v : z.2.Ans) : Plains G O := @update _ _ (fun _ _ => propDecidable _) T z (some v)
def putU (U : Draws G) (z : G.Draw) (v : z.Ans) : Draws G := @update _ _ (fun _ _ => propDecidable _) U z (some v)
theorem putP_self (T : Plains G O) (z v) : putP T z v z = some v := @update_self _ _ (fun _ _ => propDecidable _) _ _ _
theorem putP_ne (T : Plains G O) {z z'} (h : z' ≠ z) (v) : putP T z v z' = T z' :=
  @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ h _ _
theorem putU_self (U : Draws G) (z v) : putU U z v z = some v := @update_self _ _ (fun _ _ => propDecidable _) _ _ _
theorem putU_ne (U : Draws G) {z z'} (h : z' ≠ z) (v) : putU U z v z' = U z' :=
  @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ h _ _
def peekP (T : Plains G O) (o : O) (x : G.Named) (a : Sym2 G.H) (y : G.X) : PMF (G.Out y × Plains G O) :=
  ro (fun y : O × G.Plain => unif y.2.Ans) (o, x, a, .inr y) T
def peekU (U : Draws G) (n : G.Dg) (a : Sym2 G.H) (y : G.X) : PMF (G.Out y × Draws G) := ro (Draw.law G) (.inr (n, a, y)) U
def peekS (U : Draws G) (n : G.Dg) : PMF ((G.S → G.K) × Draws G) := ro (Draw.law G) (.inl n) U
theorem peekP_some {T : Plains G O} {o x a y v} (h : other T o x a y = some v) : peekP T o x a y = .pure (v, T) := ro_some _ h
theorem peekP_none {T : Plains G O} {o x a y} (h : other T o x a y = none) :
    peekP T o x a y = (unif (G.Out y)).map fun v => (v, putP T (o, x, a, .inr y) v) := ro_none _ h
theorem peekU_some {U : Draws G} {n a y v} (h : stream U n a y = some v) : peekU U n a y = .pure (v, U) := ro_some _ h
theorem peekU_none {U : Draws G} {n a y} (h : stream U n a y = none) :
    peekU U n a y = (unif (G.Out y)).map fun v => (v, putU U (.inr (n, a, y)) v) := ro_none _ h
theorem peekS_some {U : Draws G} {n v} (h : U (.inl n) = some v) : peekS U n = .pure (v, U) := ro_some _ h
theorem peekS_none {U : Draws G} {n} (h : U (.inl n) = none) (k : G.S → G.K) :
    peekS U n = (unif (G.S → G.K)).map fun v => (k + v, putU U (.inl n) (k + v)) :=
  (ro_none _ h).trans ((congrArg (PMF.map _) (unif_map_add k).symm).trans (PMF.map_comp _ _ _))

/-- The draws of the ideal step mirror the moves and the entries for other steps. -/
structure Tables (s : G.State (G.Link O)) (F : G.Func) (T : Plains G O) (D : Moves G) (U : Draws G) : Prop where
  seeds : ∀ n, (D n = none ∧ U (.inl n) = none) ∨ ∃ k t δ, F.named n = some (k, t) ∧ D n = some δ ∧ U (.inl n) = some (k + δ)
  pin : ∀ n a o x y, Pin s n a o x → stream U n a y = other T o x a y
  back : ∀ n a y, stream U n a y ≠ none → ∃ o x, Pin s n a o x
  forth : ∀ o x a y, other T o x a y ≠ none → Pin s (G.hashName x) a o x

theorem Tables.step {s s' : G.State (G.Link O)} {F F' T T' D U} (h : Tables s F T D U) (aft : After s s') (good : Good s')
    (ech : Echoed s') (grow : ∀ n v, F.named n = some v → F'.named n = some v) (e : ∀ z, ¬ IsOwn z → T' z = T z) :
    Tables s' F' T' D U := by
  have same (o x a y) : other T' o x a y = other T o x a y := e _ (by simp [IsOwn])
  refine ⟨fun n => (h.seeds n).imp_right fun ⟨k, t, δ, a, b⟩ => ⟨k, t, δ, grow _ _ a, b⟩, fun n a o x y p => ?_,
    fun n a y k => let ⟨o, x, p⟩ := h.back n a y k; ⟨o, x, p.after aft⟩, fun o x a y k => (h.forth o x a y (same .. ▸ k)).after aft⟩
  rw [same]
  by_cases c : ∃ o x, Pin s n a o x
  · obtain ⟨o', x', p'⟩ := c
    obtain ⟨rfl, rfl⟩ := p.unique good ech (p'.after aft)
    exact h.pin _ _ _ _ _ p'
  · rw [by_contra fun k : ¬ stream U n a y = none => c (h.back n a y k),
      by_contra fun k : ¬ other T o x a y = none => c ⟨o, x, p.name ▸ h.forth o x a y k⟩]

theorem Tables.read {s : G.State (G.Link O)} {F T D U} (h : Tables s F T D U) (good : Good s) (ech : Echoed s) {n a o x}
    (p : Pin s n a o x) (y) (v : G.Out y) :
    Tables s F (putP T (o, x, a, .inr y) v) D (putU U (.inr (n, a, y)) v) := by
  refine ⟨fun n' => by rw [putU_ne U (show (Sum.inl n' : G.Draw) ≠ .inr (n, a, y) from nofun)]; exact h.seeds n',
    fun n' a' o' x' y' p' => ?_, fun n' a' y' k => ?_, fun o' x' a' y' k => ?_⟩
  · by_cases c : (n', a', y') = (n, a, y)
    · cases c
      obtain ⟨rfl, rfl⟩ := p.unique good ech p'
      exact (putU_self U (.inr (n, a, y)) v).trans (putP_self T (o, x, a, .inr y) v).symm
    · refine (putU_ne U (fun k => c (Sum.inr.inj k)) _).trans ((h.pin _ _ _ _ _ p').trans
        (putP_ne T (z := (o, x, a, .inr y)) (z' := (o', x', a', .inr y')) (fun k => c ?_) v).symm)
      cases k
      rw [p.name, p'.name]
  · by_cases c : (n', a', y') = (n, a, y)
    · cases c; exact ⟨o, x, p⟩
    · exact h.back n' a' y' fun w => k ((putU_ne U (fun k => c (Sum.inr.inj k)) _).trans w)
  · by_cases c : ((o', x', a', .inr y') : O × G.Plain) = (o, x, a, .inr y)
    · cases c; exact p.name ▸ p
    · exact h.forth o' x' a' y' fun w => k ((putP_ne T c v).trans w)

theorem Mirror.kept {s : G.State (G.Link O)} {F : G.Func} (h : Mirror s F) (good : Good s) {m r} (e : s m = .stored r) :
    ∃ k t, F.named r.head.name = some (k, t) ∧ F.kept m = some (r.head, k, t) ∧ Copies s r.named k t := by
  obtain ⟨⟨k, t⟩, w⟩ := Option.isSome_iff_exists.1 (h.has m r e)
  obtain ⟨x, a, b, c⟩ := h.named _ k t w
  obtain rfl := good.named a (names_of_sent (sent_of_stored e)) b
  refine ⟨k, t, w, ?_, c⟩
  have a : F.opened m = some (r.party, r.named.1) := by rw [h.opened, e]; rfl
  have b : F.name m = some r.head.name := by rw [h.name, e]; rfl
  simp [Func.kept, a, b, w, (h.stored m).2 ⟨r, e⟩]; rfl

theorem Mirror.unkept {s : G.State (G.Link O)} {F : G.Func} (h : Mirror s F) {m} (e : ¬ ∃ r, s m = .stored r) : F.kept m = none := by
  simp [Func.kept, mt (h.stored m).1 e]

theorem left_read {m l y} {s : G.State (G.Link O)} {r} (h : s m = .stored r) (hl : l ∈ r.peers) (q : Quiet s(r.party, l)) (D T f) :
    left (.inr (.read m l y)) (D, (s, T), f) =
      (peekP T (r.links l).1 r.named s(r.party, l) y).map fun d => (some d.1, D, (s, d.2), f ∨ False) := by
  rw [left_pass rfl, mid_read h hl, if_pos q]; exact PMF.map_comp _ _ _
theorem right_read {m l y} {F : G.Func} {h k t} (e : F.kept m = some (h, k, t)) (hl : l ∈ (G.holders h.terms).erase h.party)
    (cl : l ∉ G.corrupt) (u : G.State (G.Link O) × Plains G O) (U) :
    right (.inr (.read m l y)) (u, F, U) = (peekU U h.name s(h.party, l) y).map fun a => (some a.1, u, F, a.2) := by
  simp only [right_look, step, e, if_pos hl, if_neg cl, lawWith, PMF.map_bind, lawWith_pure, PMF.pure_map]
  rfl

/-- The relation between both games. -/
def Inv (u : Moves G × (G.State (G.Link O) × Plains G O) × Prop) (w : (G.State (G.Link O) × Plains G O) × G.Func × Draws G) : Prop :=
  w.1.1 = u.2.1.1 ∧ (∀ z, IsOwn z → u.2.1.2 z = w.1.2 z) ∧ Mirror u.2.1.1 w.2.1 ∧ Tables u.2.1.1 w.2.1 u.2.1.2 u.1 w.2.2
/-- The bad events. -/
def Bad (u : Moves G × (G.State (G.Link O) × Plains G O) × Prop) : Prop := ¬ Good u.2.1.1 ∨ u.2.2

theorem move_of_mid {c : G.Call (G.Link O)} {s T r} (hr : r ∈ (mid c (s, T)).support) : ∃ g W, Move g s c r.1 r.2.1 W :=
  let ⟨_, hg⟩ := exists_fits r.2.2
  let ⟨_, W, h, _⟩ := mid_move hr hg
  ⟨_, W, h⟩

theorem passes (c : G.Call (G.Link O)) : (∃ m, c = .inr (.result m)) ∨ moving c = .ask (.inl c) .ret := by
  rcases c with c | m | _
  exacts [.inr rfl, .inl ⟨m, rfl⟩, .inr rfl]

theorem stays (c : G.Call (G.Link O)) (u) (b : Bad u) : ∀ r ∈ (left c u).support, Bad r.2 := by
  obtain ⟨D, ⟨s, T⟩, f⟩ := u
  intro r hr
  rcases passes c with ⟨m, rfl⟩ | h
  · by_cases e : ∃ r, s m = .stored r
    · rw [left_result e.choose_spec, PMF.mem_support_map_iff] at hr
      obtain ⟨_, -, rfl⟩ := hr
      exact b.imp_right .inl
    · rw [left_none e, PMF.mem_support_pure_iff] at hr
      subst hr; exact b.imp_right .inl
  · rw [left_pass h, PMF.mem_support_map_iff] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    obtain ⟨g, W, mv⟩ := move_of_mid hx
    refine b.imp (fun n k => n ?_) .inl
    have f : Fine s := by_contra fun z => unfine_move mv z k.fine
    exact ⟨f, fun z => k.names ((after_move mv).named2 z), fun z => k.salts (repeat_move mv f z)⟩

theorem one (ok : G.Ok) (c : G.Call (G.Link O)) (u w) (i : Inv u w) (nb : ¬ Bad u) :
    Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (left c u) (right c w) := by
  obtain ⟨D, ⟨s, T⟩, f⟩ := u
  obtain ⟨⟨s₀, T'⟩, F, U⟩ := w
  obtain ⟨es, own, mir, tab⟩ := i
  have good : Good s := not_not.1 fun k => nb (.inl k)
  dsimp only at es own mir tab
  subst s₀
  rcases c with c | m | ⟨m, l, y⟩
  · rw [left_pass rfl, right_step]
    refine .map ((coupled_left (mid_frame c s own) fun r hr => move_of_mid hr).mono ?_ le_rfl le_rfl)
    rintro ⟨a, s', S⟩ ⟨_, _, S'⟩ ⟨⟨rfl, rfl, e, e'⟩, g, W, mv⟩
    refine or_iff_not_imp_left.2 fun k => ?_
    have good' : Good s' := not_not.1 fun z => k (.inl z)
    obtain ⟨p, q⟩ := mirror_step ok mv mir good' fun z => k (.inr (.inr z))
    exact ⟨rfl, rfl, e, p, tab.step (after_move mv) good' p.echoed q e'⟩
  · rw [right_look]
    by_cases e : ∃ r, s m = .stored r
    swap
    · simp only [left_none e, step, mir.unkept e, lawWith_pure, PMF.pure_map]
      exact .pure (.inr ⟨rfl, rfl, own, mir, tab⟩)
    obtain ⟨r, e⟩ := e
    obtain ⟨k, t, nm, kp, cp⟩ := mir.kept good e
    have same (δ : G.S → G.K) : moved δ r.result = ⟨r.head, fun U => if r.head.party ∈ G.members r.head.terms U then
        some (if Hidden r.head.terms U then (k + δ) U else k U) else none⟩ := by
      simp only [moved, Live.result, Result.mk.injEq, true_and]
      funext V
      by_cases z : r.party ∈ G.members r.named.1 V
      · rw [if_pos z, if_pos (show r.head.party ∈ G.members r.head.terms V from z), Pi.add_apply, cp.keys ok good mir.echoed e z]; rfl
      · rw [if_neg z, if_neg (show ¬ r.head.party ∈ G.members r.head.terms V from z)]; rfl
    simp only [left_result e, step, kp, lawWith, PMF.map_bind, lawWith_pure, PMF.pure_map]
    change Coupled _ 1 0 _ ((peekS U r.head.name).bind _)
    rcases tab.seeds r.head.name with ⟨a, b⟩ | ⟨k', t', δ, a, b, d⟩
    · rw [ro_none _ a, peekS_none b k, PMF.map_comp, PMF.bind_map]
      refine .map ((Coupled.refl (unif (G.S → G.K))).mono ?_ le_rfl le_rfl)
      rintro δ _ rfl
      refine .inr ⟨congrArg some (same δ), rfl, own, mir, fun n => ?_, ?_, ?_, tab.forth⟩
      · by_cases z : n = r.head.name
        · subst z; exact .inr ⟨k, t, δ, nm, by simp, putU_self U (.inl r.head.name) _⟩
        · simpa [update_of_ne z, putU_ne U (show (Sum.inl n : G.Draw) ≠ .inl _ from fun q => z (Sum.inl.inj q))] using tab.seeds n
      · exact fun n a o x y p => (putU_ne U (by nofun) _).trans (tab.pin n a o x y p)
      · exact fun n a y z => tab.back n a y fun q => z ((putU_ne U (by nofun) _).trans q)
    · cases nm.symm.trans a
      rw [ro_some _ b, peekS_some d, PMF.pure_map, PMF.pure_bind]
      exact .pure (.inr ⟨congrArg some (same δ), rfl, own, mir, tab⟩)
  · by_cases e : ∃ r, s m = .stored r
    swap
    · rw [left_pass rfl, right_look, mid_idle (c := .inr (.read m l y)) fun ⟨r, z, _⟩ => e ⟨r, z⟩]
      simp only [step, mir.unkept e, lawWith_pure, PMF.pure_map]
      exact .pure (.inr ⟨rfl, rfl, own, mir, tab⟩)
    obtain ⟨r, e⟩ := e
    obtain ⟨k, t, nm, kp, cp⟩ := mir.kept good e
    by_cases hl : l ∈ r.peers
    swap
    · rw [left_pass rfl, right_look, mid_idle (c := .inr (.read m l y)) fun ⟨u, z, q⟩ => hl (by cases e.symm.trans z; exact q)]
      simp only [step, kp, if_neg (show ¬ l ∈ (G.holders r.head.terms).erase r.head.party from hl), lawWith_pure, PMF.pure_map]
      exact .pure (.inr ⟨rfl, rfl, own, mir, tab⟩)
    have me := (good.party (sent_of_stored e)).1
    by_cases cl : l ∈ G.corrupt
    · rw [left_pass rfl, right_look, mid_read e hl]
      simp only [step, kp, if_pos (show l ∈ (G.holders r.head.terms).erase r.head.party from hl)]
      rw [if_neg fun q : Quiet s(r.party, l) => q l (by simp) cl, if_pos cl, lawWith_pure, PMF.pure_map, PMF.pure_map]
      exact .pure (.inr ⟨congrArg some (cp.streams good e l y).symm, rfl, own, mir, tab⟩)
    have p : Pin s r.head.name s(r.party, l) (r.links l).1 r.named := ⟨m, r, l, e, hl, cl, rfl, rfl, rfl, rfl⟩
    have eq := tab.pin _ _ _ _ y p
    rw [left_read e hl (by simp [Quiet, me, cl]), right_read kp hl cl, show r.head.party = r.party from rfl]
    cases z : stream U r.head.name s(r.party, l) y with
    | some v =>
      rw [peekP_some (eq.symm.trans z), peekU_some z, PMF.pure_map, PMF.pure_map]
      exact .pure (.inr ⟨rfl, rfl, own, mir, tab⟩)
    | none =>
      rw [peekP_none (eq.symm.trans z), peekU_none z]
      refine .map (.map ((Coupled.refl (unif (G.Out y))).mono ?_ le_rfl le_rfl))
      rintro v _ rfl
      exact .inr ⟨rfl, rfl, fun z hz => (putP_ne T (by rintro rfl; simp [IsOwn] at hz) _).trans (own z hz), mir,
        tab.read good mir.echoed p y v⟩

end Follow
open Follow

theorem follow (ok : G.Ok) : Follow G O := fun α A E => by
  rw [mean_left A _ fun a u => ind (E a ∧ ¬ (Named2 u.1.1 ∨ Repeat u.1.1 ∨ u.2)), mean_right]
  refine le_trans (mean_ind_mono _ fun r hr k => ?_) (run_while stays (one ok) A E ⟨rfl, fun _ _ => rfl,
    ⟨fun _ => rfl, fun _ => rfl, fun _ => by simp, nofun, nofun, nofun⟩, fun _ => .inl ⟨rfl, rfl⟩, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ h => absurd rfl h, fun _ _ _ _ h => absurd rfl h⟩)
  have fine : Fine r.2.2.1.1 := lawWith_inv (Inv := fun u => Fine u.2.1.1) (fun c ⟨D, ⟨s, T⟩, f⟩ h r hr => by
    rcases passes c with ⟨m, rfl⟩ | e
    · by_cases e : ∃ r, s m = .stored r
      · rw [left_result e.choose_spec, PMF.mem_support_map_iff] at hr
        obtain ⟨_, -, rfl⟩ := hr; exact h
      · rw [left_none e, PMF.mem_support_pure_iff] at hr
        subst hr; exact h
    · rw [left_pass e, PMF.mem_support_map_iff] at hr
      obtain ⟨x, hx, rfl⟩ := hr
      obtain ⟨g, W, mv⟩ := move_of_mid hx
      exact mv.fine h) A fine_blank r hr
  exact ⟨k.1, fun b => b.elim (fun n => n ⟨fine, fun z => k.2 (.inl z), fun z => k.2 (.inr (.inl z))⟩) fun z => k.2 (.inr (.inr z))⟩

end SeedEngine.Setup.Proof
