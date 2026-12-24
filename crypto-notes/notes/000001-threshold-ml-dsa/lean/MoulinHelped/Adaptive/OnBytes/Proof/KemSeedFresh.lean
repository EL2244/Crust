import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedTied
import MoulinHelped.Adaptive.OnBytes.Proof.ByteApart
/-! # From the box of late bytes to the unseeded safe -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.KemSeed.Fresh
open Classical Function Shared.Games Common Common.Hop OnLaw
open Common.Hop.Key (avg_bind' avg_mono)
open scoped ENNReal
variable {G : Setup} (k : Kit G) (g : Fix) {β γ : Type}

section
variable {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)}
theorem vbind (fin : γ → σ → ℝ≥0∞) (p : Prog Q R β) (f : β → Prog Q R γ) (s : σ) :
    val h fin (p >>= f) s = val h (fun a s => val h fin (f a) s) p s := by unfold val; rw [lawWith_bind', avg_bind']
theorem vmap (fin : γ → σ → ℝ≥0∞) (p : Prog Q R β) (f : β → γ) (s : σ) : val h fin (f <$> p) s = val h (fun a => fin (f a)) p s := by
  unfold val; rw [lawWith_map', Key.avg_map]
theorem vpure (fin : β → σ → ℝ≥0∞) (a : β) (s : σ) : val h fin (pure a) s = fin a s := val_ret ..
theorem vfresh (fin : Bytes → σ → ℝ≥0∞) (n : ℕ) (s : σ) : val h fin (fresh n) s = avg (unif (Fin n → Fin 256)) fun c => fin (List.ofFn c) s :=
  (val_draw ..).trans (congrArg _ (funext fun _ => val_ret ..))
end
abbrev vL (F : β → Ring G × Late → ℝ≥0∞) (p : Sq G β) (u : Ring G × Late) := val (overBox k g lateHost) F p u
abbrev vR (F : β → Ring G → ℝ≥0∞) (p : Sf G β) (r : Ring G) := val (overRing k g) F p r

/-- A call that leaves the list of encapsulations and the source alone. -/
def Calm : RingCall G ⊕ Fun ⊕ ℕ × Bytes → Prop
  | .inl (.enc ..) | .inr (.inr _) => False | .inr (.inl (.g w _)) => w ≠ label "source" | _ => True
def Still (P : β → Prop) : Sf G β → Prop | .ret a => P a | .draw .. => False | .ask x j => Calm x ∧ ∀ r, Still P (j r)
theorem Still.bind {P : β → Prop} {P' : γ → Prop} {p : Sf G β} {f : β → Sf G γ} (h : Still P p) (h' : ∀ a, P a → Still P' (f a)) : Still P' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q j ih => exact h
  | ask x j ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Still.map {P' : γ → Prop} {p : Sf G β} {f : β → γ} (h : Still (fun _ => True) p) (h' : ∀ a, P' (f a)) : Still P' (f <$> p) :=
  h.bind fun a _ => h' a
theorem still_each (n : ℕ) {f : Fin n → Sf G β} (h : ∀ i, Still (fun _ => True) (f i)) : Still (fun _ => True) (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ _ => (ih fun i => h i.succ).bind fun _ _ => trivial
theorem still_g {w : String} (m : w ∈ labels) (n : w ≠ "source") (y) : Still (G := G) (fun _ => True) (Safe.gAt w y) :=
  ⟨fun e => n (List.inj_on_of_nodup_map MoulinHelped.Byte.labels_apart m (by decide) e), fun _ => trivial⟩
theorem input_ne {x : StreamId} {y} (h : x.input = some y) : y.1 ≠ "source" := by
  obtain ⟨u, b, i, j⟩ := x
  cases u <;> cases b <;> cases h <;> simp
theorem ring_made {y : RingCall G} (c : Calm (.inl y)) (r : Ring G) : ∀ q ∈ (ringLaw k g y r).support, q.2.made = r.made := by
  intro q m
  unfold ringLaw Ring.answer at m
  cases y with
  | enc => exact c.elim
  | theirs h ct y =>
    simp only [Ring.step] at m
    split at m <;> (obtain rfl := (PMF.mem_support_pure_iff ..).1 m; rfl)
  | _ => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; rfl
theorem lift_le {P : β → Prop} {p : Sf G β} (h : Still P p) {F F'} (b : Late) (l : List (Capsule G))
    (c : ∀ a r, P a → r.made = l → F a (r, b) ≤ F' a r) (r : Ring G) (e : r.made = l) : vL k g F (lift p) (r, b) ≤ vR k g F' p r := by
  induction p generalizing r with
  | ret a => exact (val_ret ..).trans_le ((c a r h e).trans_eq (val_ret ..).symm)
  | draw q j ih => exact h.elim
  | ask z j ih =>
    refine le_of_le_of_eq ?_ (val_ask ..).symm
    rcases z with y | f | z
    · refine (val_ask ..).trans_le ?_
      simp only [overBox, overRing, Key.avg_map]
      exact avg_le_avg fun q m => ih _ (h.2 _) _ ((ring_made k g h.1 r q m).trans e)
    · refine (val_ask ..).trans_le ((avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm))
      rw [funAt_other g fun y q => by subst q; exact h.1 rfl]
      exact ih _ (h.2 _) _ e
    · exact h.1.elim
def Same (s s' : Safe G) : Prop := s'.sources = s.sources ∧ s'.opened = s.opened ∧ s'.pos = s.pos ∧ s'.owner = s.owner
/-- The calls whose code reads neither the source nor the flag. -/
def quiet : SecretCall G → Bool | .ask (.g ..) | .source _ | .nonce | .seed | .enc _ | .fall .. => false | _ => true
theorem quiet_still (s : Safe G) {x : SecretCall G} (q : quiet x) : Still (fun y => Same s y.2) (s.answer k false x) := by
  have o : Same s s := ⟨rfl, rfl, rfl, rfl⟩
  have prf (key w y) : Still (G := G) (fun _ => True) (Safe.prfAt key w y) := ⟨trivial, fun _ => trivial⟩
  cases x with
  | ask f =>
    cases f with
    | g => cases q
    | hash y => exact ⟨trivial, fun _ => o⟩
    | prf key w y =>
      refine Still.map ?_ fun _ => o
      simp only [Safe.ask]; split_ifs
      exacts [⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩]
  | hash y => exact ⟨trivial, fun _ => o⟩
  | hedge y n => exact o
  | pair h ct n x y =>
    refine Still.bind (P := fun _ => True) ?_ fun _ _ => ⟨trivial, fun _ => o⟩
    cases s.kems.getD n (.inr []) <;> exact ⟨trivial, fun _ => trivial⟩
  | outside h ct y => exact ⟨trivial, fun _ => o⟩
  | run n y => exact (prf ..).map fun _ => o
  | tag n y => exact (prf ..).map fun _ => o
  | check n y τ => exact (prf ..).map fun _ => o
  | commitHash n key y => exact (still_g (by cases key <;> decide) (by cases key <;> decide) _).map fun _ => o
  | onlinePad n y h => exact (prf ..).map fun _ => o
  | draws n x =>
    simp only [Safe.answer]
    cases e : x.input with
    | none => exact o
    | some y => exact (still_g (Byte.input_ok e).1 (input_ne e) _).map fun _ => o
  | dither n y r => exact (still_each 8 fun _ => still_g (by decide) (by decide) _).map fun _ => o
  | wide n => exact (still_each 4 fun _ => still_g (by decide) (by decide) _).map fun _ => o
  | disclose n l => exact o
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [Safe.answer]
      cases e : x.input with
      | none => exact o
      | some y => exact (still_g (Byte.input_ok e).1 (input_ne e) _).map fun _ => o
    · exact (prf ..).map fun _ => o
  | _ => cases q
theorem quiet_up (s : Safe G) {x : SecretCall G} (q : quiet x) :
    SafeS.answer k (up s) x = lift ((fun y => (y.1, up y.2)) <$> s.answer k false x) := by
  cases x with
  | ask f =>
    cases f with
    | g => cases q
    | hash y => rfl
    | prf key w y => simp only [SafeS.answer, Safe.answer, Safe.ask]; split_ifs <;> rfl
  | pair h ct n x y =>
    simp only [SafeS.answer, Safe.answer, show (up s).kems = s.kems from rfl]
    cases s.kems.getD n (.inr []) <;> rfl
  | source | nonce | seed | enc | fall => cases q
  | hash | hedge | outside | disclose => rfl
  | draws n x =>
    refine congrArg lift ?_
    simp only [Safe.answer]
    cases x.input
    · rfl
    · simp only [Option.elim, Safe.drawn, Functor.map_map, show (up s).names = s.names from rfl]
  | refused n x =>
    refine congrArg lift ?_
    rcases x with x | ⟨y, h⟩ <;> simp only [Safe.answer]
    · cases x.input
      · rfl
      · simp only [Option.elim, Functor.map_map, show (up s).names = s.names from rfl]
    · simp only [Functor.map_map, show (up s).pairs = s.pairs from rfl]
  | run n y => exact congrArg lift (by simp only [Safe.answer, Functor.map_map]; rfl)
  | _ =>
    refine congrArg lift ?_
    simp only [Safe.answer, Safe.drawn, Functor.map_map, show (up s).names = s.names from rfl, show (up s).pairs = s.pairs from rfl]
variable {s : Safe G} {r : Ring G} {b : Late}
theorem next_left (T : Tied s r b) (L : Live s b) {n : ℕ} (n0 : 0 < n) (n1 : n ≤ 2 ^ 25) (F) : vL k g F (SafeS.next (up s) n) (r, b) =
    avg (unif (Fin n → Fin 256)) fun c => F (List.ofFn c, { up (roomed s n) with pos := (roomed s n).pos + n }) (r, readB (roomedB s n b) n (List.ofFn c)) := by
  have le := roomed_le (s := s) n1
  obtain ⟨live, pos, -⟩ := (T.room L n).2 (by omega)
  have e : vL k g F (SafeS.next (up s) n) (r, b) = vL k g F (.ask (.inr (.read n)) fun x => .ret (x, { up (roomed s n) with pos := (roomed s n).pos + n }))
      (r, roomedB s n b) := by
    unfold SafeS.next roomed roomedB
    rw [show (up s).pos = s.pos from rfl]
    split_ifs
    · rw [up_started]
      exact (val_ask ..).trans ((Key.avg_map ..).trans (avg_pure ..))
    · rfl
  rw [e]
  refine (val_ask ..).trans ((Key.avg_map ..).trans ?_)
  simp only [boxLaw, lateHost, if_pos (show (roomedB s n b).live = true ∧ (roomedB s n b).pos + n ≤ 2 ^ 25 from ⟨live, pos ▸ le⟩), val_ret]
  rw [fixed_map, Key.avg_map]
  exact (avg_bind' ..).trans (congrArg _ (funext fun _ => avg_pure ..))
theorem room_eq (s : Safe G) (n : ℕ) : s.room false n = pure (roomed s n) := by unfold Safe.room roomed; split_ifs <;> rfl
theorem next_right (n : ℕ) (F) : vR k g F (s.next false n) r =
    avg (unif (Fin n → Fin 256)) fun c => F (List.ofFn c, (roomed s n).note n (.inr (List.ofFn c))) r := by
  unfold Safe.next
  rw [room_eq, pure_bind, if_neg Bool.false_ne_true]
  exact (vmap ..).trans (vfresh ..)
theorem next_le (T : Tied s r b) (L : Live s b) {n : ℕ} (n0 : 0 < n) (n1 : n ≤ 2 ^ 25) {F F'}
    (c : ∀ x s' b', Tied s' r b' → Live s' b' → F (x, up s') (r, b') ≤ F' (x, s') r) :
    vL k g F (SafeS.next (up s) n) (r, b) ≤ vR k g F' (s.next false n) r := by
  rw [next_left k g T L n0 n1, next_right]
  have le := roomed_le (s := s) n1
  refine avg_mono _ fun x => ?_
  obtain ⟨t, l⟩ := (T.room L n).1.note (T.room L n).2 (by omega) n (.inr (List.ofFn x)) nofun
  exact le_of_eq_of_le (by rw [up_note]; rfl) (c _ _ _ t l)
theorem reveal_up {n : ℕ} {x : Source G} (e : s.sources[n]? = some x) : SafeS.reveal (up s) n =
    .ask (.inr (.tell n)) fun c => .ret { up s with sources := (up s).sources.set n { clear x with coin := some c } } := by
  have e1 : (up s).sources[n]? = some (clear x) := by simp [up, e]
  unfold SafeS.reveal; rw [e1]; rfl
theorem reveal_new {n : ℕ} {x : Source G} (e : s.sources[n]? = some x) (c : x.coin = none) (coins) :
    Safe.reveal coins s n = (fun c => shown s n x c (x.items.flatMap (·.elim coins id))) <$> fresh 64 := by
  unfold Safe.reveal; rw [e, Option.filter_some, if_pos (by simp [c])]; rfl
theorem reveal_old {n : ℕ} {x : Source G} (e : s.sources[n]? = some x) {v} (c : x.coin = some v) (coins) : Safe.reveal coins s n = pure s := by
  unfold Safe.reveal; rw [e, Option.filter_some, if_neg (by simp [c])]; rfl
theorem tell_new {n : ℕ} {t y : Bytes} (e : b.calls[n]? = some (t, none, y)) : lateHost (.tell n) b = (fun c => (c, { b with
    live := false, calls := b.calls.set n (t, some c, y), opened := b.opened ++ [(c, n, t, y)] })) <$> fresh 64 := by
  simp only [lateHost, e]
theorem tell_old {n : ℕ} {t c y : Bytes} (e : b.calls[n]? = some (t, some c, y)) : lateHost (.tell n) b = .ret (c, { b with live := false }) := by
  simp only [lateHost, e]
theorem avg_fresh {Z : Type} {V : Z → Type} (t : (z : Z) → V z) (n : ℕ) (f : Bytes → β) (F : β → ℝ≥0∞) :
    avg (fixed t (f <$> fresh n)) F = avg (unif (Fin n → Fin 256)) fun c => F (f (List.ofFn c)) :=
  (avg_bind' ..).trans (congrArg _ (funext fun _ => avg_pure ..))
theorem reveal_le (h : Party G) (N : List ℕ) {F F'} (c : ∀ s' b', Tied s' r b' → F (up s') (r, b') ≤ F' s' r) :
    ∀ s b, Tied s r b → (∀ n ∈ N, ∃ x ∈ s.sources[n]?, x.owner = some h) → vL k g F (N.foldlM SafeS.reveal (up s)) (r, b) ≤
      vR k g F' (N.foldlM (Safe.reveal fun n => (r.made[n]?.filter (·.sender = h)).elim [] (·.coins)) s) r := by
  induction N with
  | nil => exact fun s b T _ => (val_ret ..).trans_le ((c s b T).trans_eq (val_ret ..).symm)
  | cons n N ih =>
    intro s b T o
    obtain ⟨x, e, own⟩ := o n (List.mem_cons_self ..)
    replace e : s.sources[n]? = some x := e
    have e2 : b.calls[n]? = some (entry r x) := by simp [T.calls, e]
    rw [List.foldlM_cons, List.foldlM_cons]
    refine (vbind ..).trans_le (le_of_le_of_eq ?_ (vbind ..).symm)
    rw [reveal_up e]
    refine (val_ask ..).trans_le ((Key.avg_map ..).trans_le ?_)
    rcases coin : x.coin with _ | v
    · have hd : x.items.flatMap (·.elim (fun n => (r.made[n]?.filter (·.sender = h)).elim [] (·.coins)) id) = (entry r x).2.2 :=
        flat_congr fun m i => by
          obtain ⟨d, u, w⟩ := T.items x (List.mem_of_getElem? e) m i
          have : d.sender = h := (Option.some.inj (own.symm.trans w)).symm
          rw [coinsAt, Option.mem_def.1 u, Option.filter_some, if_pos (by simp [this])]
      have e3 : b.calls[n]? = some ((entry r x).1, none, (entry r x).2.2) := by rw [e2, ← coin]; rfl
      rw [reveal_new e coin, hd, boxLaw, tell_new e3, avg_fresh]
      refine le_of_le_of_eq (avg_mono _ fun v => (val_ret ..).trans_le ?_) ((vmap ..).trans (vfresh ..)).symm
      refine le_of_eq_of_le (by rw [up_shown]) (ih _ _ (T.show e (List.ofFn v)) fun m i => ?_)
      obtain ⟨y, u, w⟩ := o m (List.mem_cons_of_mem _ i)
      by_cases mn : n = m
      · subst mn
        exact ⟨{ x with coin := some (List.ofFn v) }, by simp [shown, (List.getElem?_eq_some_iff.1 e).1], own⟩
      · exact ⟨y, by simpa [shown, List.getElem?_set_ne mn] using u, w⟩
    · have e3 : b.calls[n]? = some ((entry r x).1, some v, (entry r x).2.2) := by rw [e2, ← coin]; rfl
      rw [reveal_old e coin, boxLaw, tell_old e3]
      refine (avg_pure ..).trans_le ((val_ret ..).trans_le (le_of_le_of_eq ?_ (val_ret ..).symm))
      have same : (up s).sources.set n { clear x with coin := some v } = (up s).sources := by
        rw [← coin]
        obtain ⟨l, u⟩ := List.getElem?_eq_some_iff.1 (show (up s).sources[n]? = some (clear x) by simp [up, e])
        exact (congrArg _ u.symm).trans (List.set_getElem_self l)
      exact le_of_eq_of_le (by dsimp only; rw [same]) (ih s { b with live := false } ⟨T.calls, T.opened, T.items⟩ fun m i => o m (List.mem_cons_of_mem _ i))
theorem getD_ofFn {n : ℕ} (c : Fin n → Fin 256) : (fun x : Fin n => (List.ofFn c).getD (↑x) 0) = c := by funext x; simp
theorem ge' {a b c : ℝ≥0∞} (e : b = c) (h : a ≤ c) : a ≤ b := e ▸ h
theorem ask_fun (F : β → Ring G → ℝ≥0∞) (f : Fun) (j) : vR k g F (.ask (.inr (.inl f)) j) r = vR k g F (j (funAt g f)) r :=
  (val_ask ..).trans (avg_pure ..)
theorem ask_cell (F : β → Ring G → ℝ≥0∞) (c : ℕ × Bytes) (j) : vR k g F (.ask (.inr (.inr c)) j) r = vR k g F (j (g (.inr (.inr c)))) r :=
  (val_ask ..).trans (avg_pure ..)
theorem step_le (x : SecretCall G) (T : Tied s r b) (L : Live s b) {F F'}
    (c : ∀ y s' r' b', Tied s' r' b' → Live s' b' → F (y, up s') (r', b') ≤ F' (y, s') r') :
    vL k g F (SafeS.answer k (up s) x) (r, b) ≤ vR k g F' (s.answer k false x) r := by
  by_cases q : quiet x
  · rw [quiet_up k s q, lift, Hop.via_map]
    refine (vmap ..).trans_le (lift_le k g (quiet_still k s q) b r.made (fun a r' u e => ?_) r rfl)
    exact c _ _ _ _ ((T.same u.1 u.2.1).grow (e ▸ List.prefix_rfl)) (L.same u.1 u.2.2.1 u.2.2.2)
  cases x with
  | ask f =>
    cases f with
    | g w y =>
      simp only [SafeS.answer, Safe.answer, Safe.ask]
      split_ifs with hw
      · refine (val_ask ..).trans_le ((Key.avg_map ..).trans_le ?_)
        simp only [boxLaw, lateHost, T.opened, hw, true_and]
        cases s.opened.find? fun x => encode [x.1] <+: y
        · refine (avg_pure ..).trans_le ((val_ret ..).trans_le (ge' (ask_fun ..) ?_))
          refine ge' (val_ret ..) ?_
          rw [funAt_source g hw]; exact c _ _ _ _ T L
        · refine (avg_pure ..).trans_le ((val_ret ..).trans_le (ge' (ask_cell ..) ?_))
          exact ge' (val_ret ..) (c _ _ _ _ T L)
      · simp only [hw, false_and, decide_false, List.find?_eq_none.2 fun _ _ => Bool.false_ne_true]
        refine (val_ask ..).trans_le ((avg_pure ..).trans_le ((val_ret ..).trans_le (ge' (ask_fun ..) ?_)))
        refine ge' (val_ret ..) ?_
        rw [funAt_other g fun _ e => hw (by cases e; rfl)]; exact c _ _ _ _ T L
    | _ => exact absurd rfl q
  | source h =>
    obtain ⟨t, l⟩ := Tied.start (s := { s with owner := some h }) (T.same rfl rfl)
    refine (val_ask ..).trans_le ((Key.avg_map ..).trans_le ((avg_pure ..).trans_le ((val_ret ..).trans_le (le_of_le_of_eq ?_ (val_ret ..).symm))))
    have := c () _ _ _ t l
    rw [up_started] at this; exact this
  | nonce => exact next_le k g T L (by norm_num) (by norm_num) fun x s' b' t l => c _ _ _ _ t l
  | seed =>
    refine (vmap ..).trans_le (le_of_le_of_eq (next_le k g T L (by norm_num) (by norm_num) fun x s' b' t l => ?_) (vmap ..).symm)
    exact c _ { s' with names := s'.names ++ [x], namesOf := s'.namesOf ++ [s'.owner] } _ _ (t.same rfl rfl) (l.same rfl rfl rfl)
  | enc h =>
    rcases h with h | key
    swap
    · refine (vmap ..).trans_le (le_of_le_of_eq (next_le k g T L (by norm_num) (by norm_num) fun x s' b' t l => ?_) (vmap ..).symm)
      exact c _ { s' with kems := s'.kems ++ [.inr (List.ofFn (k.K.enc key (x.getD · 0)).2)] } _ _ (t.same rfl rfl) (l.same rfl rfl rfl)
    simp only [SafeS.answer, Safe.answer, show (up s).owner = s.owner from rfl]
    rcases own : s.owner with _ | j
    · exact (val_ret ..).trans_le ((c _ _ _ _ T L).trans_eq (val_ret ..).symm)
    simp only [Option.elim, Bool.false_eq_true, if_false]
    refine (vbind ..).trans_le (le_of_le_of_eq ?_ (val_ask ..).symm)
    by_cases m : r.May k j h
    · refine (next_left k g T L (by norm_num) (by norm_num) _).trans_le ?_
      simp only [overRing, ringLaw, Ring.answer, Ring.step, if_pos m]
      refine ge' (avg_bind' ..) (avg_mono _ fun v => ge' (avg_pure ..) ?_)
      have e : (fun i : Fin 32 => (List.ofFn v).getD i 0) = v := getD_ofFn v
      refine (val_ask ..).trans_le ((Key.avg_map ..).trans_le ?_)
      simp only [ringLaw, Ring.answer, Ring.step, if_pos m, e, room_eq]
      refine (avg_pure ..).trans_le ((val_ret ..).trans_le (le_of_le_of_eq ?_ (val_ret ..).symm))
      let y := k.K.enc (k.K.gen (r.seeds h)).1 v
      let r' : Ring G := { r with made := r.made ++ [⟨j, h, y.1, List.ofFn y.2, List.ofFn v⟩] }
      have at' : r'.made[r.made.length]? = some ⟨j, h, y.1, List.ofFn y.2, List.ofFn v⟩ := by simp [r']
      have le := roomed_le (s := s) (n := 32) (by norm_num)
      obtain ⟨t, l⟩ := ((T.room L 32).1.grow (r' := r') (List.prefix_append ..)).note (T.room L 32).2 (by omega) 32 (.inl r.made.length)
        fun n u => by cases u; exact ⟨_, at', (roomed_owner 32).trans own⟩
      rw [Sum.elim_inl, coinsAt, at'] at t l
      let z := (roomed s 32).note 32 (.inl r.made.length)
      refine le_of_eq_of_le ?_ (c _ { z with kems := z.kems ++ [.inl r.made.length] } r' _ (t.same rfl rfl) (l.same rfl rfl rfl))
      have u := up_note (s := roomed s 32) 32 (.inl r.made.length)
      exact congrArg (fun w : Safe G => F (some (y.1, w.kems.length), { w with kems := w.kems ++ [.inl r.made.length] }) _) u.symm
    · simp only [overRing, ringLaw, Ring.answer, Ring.step, if_neg m]
      refine ge' (avg_pure ..) ?_
      refine ge' (vmap ..) (next_le k g T L (by norm_num) (by norm_num) fun x s' b' t l => ?_)
      refine (val_ask ..).trans_le ((Key.avg_map ..).trans_le ?_)
      simp only [ringLaw, Ring.answer, Ring.step, if_neg m]
      exact (avg_pure ..).trans_le ((val_ret ..).trans_le (c _ _ _ _ t l))
  | fall h set pads =>
    refine (val_ask ..).trans_le ((Key.avg_map ..).trans_le ((avg_pure ..).trans_le ((vmap ..).trans_le (ge' (val_ask ..) ?_))))
    refine ge' (avg_pure ..) ?_
    refine ge' (vbind ..) ?_
    have e : ((List.range (up s).sources.length).filter fun n => ∃ x ∈ (up s).sources[n]?, x.owner = some h) =
        (List.range s.sources.length).filter fun n => ∃ x ∈ s.sources[n]?, x.owner = some h := by
      simp only [up, List.length_map, List.getElem?_map]
      exact List.filter_congr fun n _ => by cases s.sources[n]? <;> simp [clear]
    rw [e]
    refine ge' (val_ret ..) ?_
    refine ge' (vbind ..) ?_
    let r' : Ring G := { r with
      down := r.down ++ [h]
      shown := r.shown ++ (List.range r.made.length).filter fun n => n ∉ r.shown ∧ ∃ c ∈ r.made[n]?, c.sender = h ∨ c.host = h }
    have T' : Tied s r' b := T.grow List.prefix_rfl
    refine reveal_le k g (r := r') h _ (fun s' b' t => ?_) s b T' fun n m => of_decide_eq_true (List.mem_filter.1 m).2
    refine ge' (val_ret ..) ?_
    rw [coinsOf_up]
    exact c _ { s' with pos := 2 ^ 25 } _ _ (t.same rfl rfl) fun p => absurd p (lt_irrefl _)
  | _ => exact absurd rfl q
end MoulinHelped.Adaptive.OnBytes.KemSeed.Fresh
namespace MoulinHelped.Adaptive.OnBytes.KemSeed
open Common Common.Hop OnLaw Fresh
def Rel {G : Setup} (_ : OnLaw.Fix) (u : (Safe G × Ring G) × Late) (t : Safe G × Ring G) : Prop :=
  u.1.1 = up t.1 ∧ u.1.2 = t.2 ∧ Tied t.1 t.2 u.2 ∧ Live t.1 u.2
theorem rel_first {G : Setup} (g : OnLaw.Fix) (r : Ring G) : Rel g (({}, r), {}) ({}, r) :=
  ⟨rfl, rfl, ⟨rfl, rfl, fun _ m => nomatch m⟩, fun p => absurd p (lt_irrefl _)⟩
theorem late_on {G : Setup} (k : Kit G) (C : Linking.Caller G) :
    (Game.on law (start k fun r => ((({} : Safe G), r), ({} : Late))) (hostU k lateHost) fun a _ => pure a).chance C ≤
      (Game.on law (start k fun r => (({} : Safe G), r)) (hostS k false) fun a _ => pure a).chance C := by
  refine on_le (V := Ans) law Rel ?_ ?_ ?_ C
  · intro g F F' c
    rw [start, start, fixed_map, fixed_map, Key.avg_map, Key.avg_map]
    exact Key.avg_mono _ fun y => c _ _ _ (rel_first g y.2)
  · rintro g x ⟨⟨s₀, r₀⟩, b⟩ ⟨s, r⟩ F F' ⟨e, e', T, L⟩ c
    obtain rfl : s₀ = up s := e
    obtain rfl : r₀ = r := e'
    rw [fixed_hostU, fixed_hostS, Key.avg_map, Key.avg_map]
    exact step_le k g x T L (F := fun a u => F (a.1, (a.2, u.1), u.2)) (F' := fun a r => F' (a.1, a.2, r)) fun y s' r' b' t l => c _ _ _ ⟨rfl, rfl, t, l⟩
  · exact fun _ _ _ _ _ => le_rfl
theorem lateFresh : LateFresh := fun _ k C => by
  have a := chance_upper k lateHost {} C
  have b := chance_safe k false C
  unfold late
  rw [a, b]; exact late_on k C
end MoulinHelped.Adaptive.OnBytes.KemSeed
