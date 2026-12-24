import Graupel.Moves.Witness.LimitCode
/-! # The key stores in a move, and the reduction to one capsule -/
noncomputable section
namespace Graupel.Reshare.Moves.Control.Paths
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {α Z : Type} {R : Z → Type}

/-! ## Reads of the PRF -/
/-- The stores v' have the log of v with more events that meet ok, and all else of v. -/
def Ext (ok : Event L kem.CT → Prop) (v v' : Vault L kem) : Prop := ∃ l, v' = { v with log := l ++ v.log } ∧ ∀ e ∈ l, ok e
theorem Ext.refl {ok} (v : Vault L kem) : Ext ok v v := ⟨[], rfl, nofun⟩
theorem Ext.trans {ok} {v v' v'' : Vault L kem} (h : Ext ok v v') (h' : Ext ok v' v'') : Ext ok v v'' := by
  obtain ⟨l, rfl, a⟩ := h; obtain ⟨l', rfl, b⟩ := h'
  exact ⟨l' ++ l, by simp, fun e m => (List.mem_append.1 m).elim (b e) (a e)⟩
section
variable {B : Rule R ℕ} {M : Means L kem R} {value : (x : PrfIn kem.CT) → ℕ → x.Ans → ℕ → Prop}
  (hp : ∀ k x m, Walk B (M.pub k x) m fun z => value x m z.1 z.2) (hs : ∀ v h k x m, Walk B (M.secret v h k x) m fun z => value x m z.1 z.2)
include hp hs
theorem walk_asked (v : Vault L kem) (k x m) : Walk B (v.ask M k x) m fun z => value x m z.1.1 z.2 ∧ z.1.2 = v.note (.asked k x) := by
  unfold Vault.ask
  cases v.shown k x
  exacts [Walk.map ((hp ..).mono fun _ a => ⟨a, rfl⟩), Walk.map ((hs ..).mono fun _ a => ⟨a, rfl⟩)]
theorem walk_read {ok} (v : Vault L kem) (d u k x m) (used : ∀ h k x b, ok (.used h k x b))
    (asked : ok (.asked k x) ∨ ∃ h, v.label d u = some h ∧ v.Hidden h) :
    Walk B (v.read M d u k x (M.secret v · k x) id) m fun z => value x m z.1.1 z.2 ∧ Ext ok v z.1.2 := by
  unfold Vault.read
  split
  · rename_i h e
    refine walk_ite (fun _ => Walk.map ((hs ..).mono fun _ a => ⟨a, ?_⟩)) fun n => Walk.map ((walk_asked hp hs ..).mono fun z a => ⟨a.1, ?_⟩)
    · dsimp only; split_ifs
      exacts [.refl v, ⟨[_], rfl, by simpa using used ..⟩]
    · exact ⟨[_, _], a.2, by simpa using ⟨asked.resolve_right fun ⟨_, e', c⟩ => n (Option.some.inj (e.symm.trans e') ▸ c), used ..⟩⟩
  · rename_i e
    exact Walk.map ((walk_asked hp hs ..).mono fun z a => ⟨a.1, [_], a.2, by simpa using asked.resolve_right fun ⟨_, e', _⟩ => nomatch e.symm.trans e'⟩)
end
theorem store_draw (i me fresh d view) (g : Ring kem) : ∃ u k, store F i (.draw me fresh d view) g =
    (·, g) <$> call (R := Need.Ans) (.prf u k (.draw me fresh d view)) := by
  unfold store; dsimp only; split_ifs <;> exact ⟨_, _, rfl⟩
theorem store_coins (i ρ me fresh k t dest) (g : Ring kem) : ∃ u κ, store F i (.send ρ me fresh k t dest) g =
    call (R := Need.Ans) (.prf u κ (.capsule me fresh k t)) >>= fun c => call (R := Need.Ans) (.wrap dest c) >>= fun y =>
      pure (y.1, { g with sent := put g.sent ρ k (some y) }) := by
  unfold store; dsimp only; split_ifs <;> exact ⟨_, _, rfl⟩
def Paired : KeyCall L kem.CT → Prop | .send .. | .link .. => True | _ => False
def Bare : PrfIn kem.CT → Prop | .pair .. | .capsule .. => False | _ => True
/-- All calls but send and link read the PRF on inputs with no capsule, and they keep the capsules that wait. -/
theorem store_plain {i x} {g : Ring kem} (a : ¬ Paired x) :
    Only (fun n => ∃ u k x, n = .prf u k x ∧ Bare x) (store F i x g) ∧ Leaves (·.2.sent = g.sent) (store F i x g) := by
  have one {u k x} (a : Bare x) : Only (fun n : Need L kem.CT => ∃ u k x, n = .prf u k x ∧ Bare x) (call (R := Need.Ans) (.prf u k x)) :=
    only_call ⟨_, _, _, rfl, a⟩
  rcases x with _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩ | _
  case draw => obtain ⟨_, _, e⟩ := store_draw (F := F) i _ _ _ _ g; rw [e]; exact ⟨Only.map (one (by trivial)), fun _ => rfl⟩
  any_goals first | exact (a trivial).elim | exact ⟨Only.map (one (by trivial)), fun _ => rfl⟩
  · refine ⟨Only.bind (only_each fun j => ?_) fun _ => Only.map (one (by trivial)), leaves_skip fun _ _ => rfl⟩
    split_ifs; exacts [only_pure, one trivial]

/-! ## The stores of the reduction -/
variable (s : Seat L) (slot : ℕ) (y : kem.CT × Key) (r : L.Place) (ek : Seat L → kem.EK)
/-- Coins of a capsule cost one, and they do not give the problem's capsule. -/
def coins : (x : PrfIn kem.CT) → ℕ → x.Ans → ℕ → Prop
  | .capsule _ _ k _ => fun m u m' => m' = m - 1 ∧ (0 < m → (kem.encaps (ek (place r k)) u).1 ≠ y.1)
  | _ => fun m _ m' => m' = m
def coinSpot : Spot L kem.CT → Prop | .own (.inl (_, .capsule ..)) => True | _ => False
def badSpot : (z : Spot L kem.CT) → z.Ans → Prop
  | .own (.inl (_, .capsule _ _ k _)) => fun u => (kem.encaps (ek (place r k)) u).1 = y.1
  | _ => fun _ => False
abbrev ground := sparing (fun _ : kem.CT => Option Key) coinSpot (badSpot y r ek)
abbrev tables : Means L kem (Two (fun _ : kem.CT => Option Key) (Spot.Ans (L := L) (CT := kem.CT))) := tabled fun z => call (Sum.inr z)
theorem walk_own (h x m) : Walk (ground y r ek) (call (Sum.inr (Spot.own (.inl (h, x))))) m fun z => coins y r ek x m z.1 z.2 :=
  ⟨trivial, fun _ _ e => by cases x <;> first | exact (if_neg id).mp e | exact (if_pos trivial).mp e⟩
theorem walk_secret (v h k x m) : Walk (ground y r ek) (tables.secret v h k x) m fun z => coins y r ek x m z.1 z.2 := by
  have own := walk_own y r ek (.inr h) x m
  have base (c) (x : PrfInput) : Walk (ground y r ek) (match x with
      | .pad i j k x => Wide.part k <$> call (Sum.inr (Spot.pad c ((k, x), i, j))) | .gate i j d l => call (Sum.inr (Spot.gate ((i, j), d, l)))
      | .coins i s u x => call (Sum.inr (Spot.coins ⟨c, i, s, u, x⟩)) : Prog _ _ x.Ans) m fun z => z.2 = m := by
    cases x <;> exact ⟨trivial, fun _ _ e => (if_neg id).mp e⟩
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rcases x with _ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ <;> first
    | exact own | exact walk_ite (fun _ => base ..) fun _ => own | exact walk_ite (fun _ => ⟨trivial, fun _ _ e => (if_neg id).mp e⟩) fun _ => own
def Mild : Event L kem.CT → Prop | .asked _ x => sentIn x ≠ some y.1 | .wrapped .. => False | _ => True
/-- No call of the PRF names the problem's capsule. While no machine has fallen, each capsule that waits has its receiver,
and a placed capsule is in the log. -/
structure Good (live : Bool) (v : Vault L kem) : Prop where
  (miss : ∀ k x, .asked k x ∈ v.log → sentIn x ≠ some y.1) (keys : v.keys = ek) (start : ∀ d, (v.start d).sent = fun _ _ => none)
  (none : live → v.fallen = ∅) (dest : live → ∀ d r k, ((v.ring d).sent r k).isSome → (v.dest d r k).isSome)
  (placed : live → slot < v.toward s → ∃ a, .wrapped y.1 y.2 a s true ∈ v.log)
def needs (d : Seat L) (ek' : Seat L → kem.EK) : Rule (Need.Ans (L := L) (CT := kem.CT)) (Vault L kem × ℕ) :=
  ⟨fun | .prf u _ x => fun a => sentIn x ≠ some y.1 ∨ ∃ h, a.1.label d u = some h ∧ a.1.Hidden h | _ => fun _ => True, fun
    | .prf _ _ x => fun a w a' => coins y r ek x a.2 w a'.2 ∧ Ext (Mild y) a.1 a'.1
    | .wrap dest u => fun a w a' => w = (if dest = s ∧ a.1.toward s = slot then y else kem.encaps (if dest ∈ a.1.fallen then ek' dest else a.1.keys dest) u) ∧
        a' = (a.1.note (.wrapped w.1 w.2 d dest (dest ∉ a.1.fallen)), a.2)
    | .unwrap _ => fun a _ a' => a' = a⟩
variable {s slot y r ek}
theorem Good.more {b v} (h : Good s slot y ek b v) {v' : Vault L kem} {l} (log : v'.log = l ++ v.log) (mild : ∀ e ∈ l, Mild y e) (keys : v'.keys = v.keys)
    (start : v'.start = v.start) (none : v'.fallen = v.fallen) (dest : b → ∀ d r k, ((v'.ring d).sent r k).isSome → (v'.dest d r k).isSome) :
    Good s slot y ek b v' := by
  refine ⟨fun k x m => (List.mem_append.1 (log ▸ m)).elim (mild _) (h.miss k x), keys.trans h.keys, start ▸ h.start, none ▸ h.none, dest,
    fun t p => (h.placed t ?_).imp fun _ m => log ▸ List.mem_append_right _ m⟩
  rwa [Vault.toward, log, List.countP_append, List.countP_eq_zero.2 fun e m => by have := mild e m; cases e <;> simp_all [Mild], zero_add] at p
theorem Good.ext {b v v'} (h : Good s slot y ek b v) (e : Ext (Mild y) v v') : Good s slot y ek b v' := by
  obtain ⟨l, rfl, a⟩ := e
  exact h.more rfl a rfl rfl rfl h.dest
theorem put_some {β : Type} {f : ℕ → Number → Option β} {γ : Type} {g : ℕ → Number → Option γ} (h : ∀ r k, (f r k).isSome → (g r k).isSome) {r k a b}
    (e : a.isSome → b.isSome) (r' k') : (put f r k a r' k').isSome → (put g r k b r' k').isSome := by
  by_cases p : r' = r
  · subst p; by_cases q : k' = k
    · subst q; simpa [put] using e
    · simpa [put, q] using h r' k'
  · simpa [put, p] using h r' k'
section
variable {v : Vault L kem} {d : Seat L} {ek' : Seat L → kem.EK} {n m : ℕ} (h : Good s slot y ek true v)
include h
theorem Good.hidden (a) : v.Hidden a := by simp [Vault.Hidden, h.none rfl]
theorem Good.ring {g : Ring kem} {D} (a : ∀ r k, (g.sent r k).isSome → (D r k).isSome) (d' ρ k) :
    ((update v.ring d g d').sent ρ k).isSome → (update v.dest d D d' ρ k).isSome := by
  by_cases e : d' = d
  · subst e; simpa using a ρ k
  · simpa [e] using h.dest rfl d' ρ k
theorem Good.ring' {g : Ring kem} (a : ∀ r k, (g.sent r k).isSome → ((v.ring d).sent r k).isSome) (d' ρ k) :
    ((update v.ring d g d').sent ρ k).isSome → (v.dest d' ρ k).isSome := by
  simpa using h.ring (d := d) (fun r k i => h.dest rfl d r k (a r k i)) d' ρ k
theorem store_send {ρ me fresh k t} (pos : 0 < m) : let x := KeyCall.send ρ me fresh k t (place r k)
    Walk (needs s slot y r ek d ek') (store F d.2 x (v.ring d)) (v, m) fun z => (place r k ≠ s → z.1.1 ≠ y.1) ∧
      z.2.2 = m - 1 ∧ Good s slot y ek true (v.after z.2.1 d z.1.2 x) := by
  obtain ⟨_, _, e⟩ := store_coins (F := F) d.2 ρ me fresh k t (place r k) (v.ring d)
  dsimp only
  rw [e]
  refine walk_ask (Or.inl nofun) ?_
  rintro u ⟨_, m'⟩ ⟨⟨rfl, good⟩, l, rfl, mild⟩
  refine walk_ask trivial ?_
  rintro w _ ⟨e, rfl⟩
  have g := h.ext ⟨l, rfl, mild⟩
  simp only [h.none rfl, notMem_empty, if_false, h.keys] at e
  refine ⟨fun ne => ?_, rfl, fun k x m => g.miss k x (by simpa [Vault.after, Vault.note] using m), h.keys, h.start, h.none,
    fun _ => h.ring (put_some (h.dest rfl d) (by simp [h.none rfl])), fun _ p => ?_⟩
  · rw [e, if_neg fun c => ne c.1]; exact good pos
  · by_cases old : slot < Vault.toward { v with log := l ++ v.log } s
    · exact (g.placed rfl old).imp fun _ => .tail _
    have : place r k = s ∧ Vault.toward { v with log := l ++ v.log } s = slot := by
      simp only [Vault.toward, Vault.after, Vault.note, List.countP_cons, decide_eq_true_eq] at p old ⊢
      split_ifs at p with c
      exacts [⟨c, by omega⟩, (old p).elim]
    replace e := e.trans (if_pos (by exact this))
    exact ⟨d, by simp [Vault.after, Vault.note, e, this.1, h.none rfl]⟩
theorem store_link {ρ me k t got} (ne : k ≠ me) (other : d ≠ s → got ≠ y.1)
    (opens : d = s → got = y.1 → ((v.ring d).sent ρ k).isSome → slot < v.toward s) : let x := KeyCall.link ρ me k t got
    Walk (needs s slot y r ek d ek') (store F d.2 x (v.ring d)) (v, m) fun z => z.2.2 = m ∧ Good s slot y ek true (v.after z.2.1 d z.1.2 x) := by
  have fin {v' : Vault L kem} (e : Ext (Mild y) v v') {g : Ring kem} (sub : ∀ r k, (g.sent r k).isSome → ((v.ring d).sent r k).isSome) :
      Good s slot y ek true (v.after v' d g (.link ρ me k t got)) := by
    obtain ⟨l, rfl, mild⟩ := e
    unfold Vault.after
    dsimp only
    split <;> exact h.more rfl mild rfl rfl rfl fun _ => h.ring' sub
  unfold store
  dsimp only
  cases e : (v.ring d).sent ρ k with
  | none => exact ⟨rfl, fin (.refl v) fun _ _ => id⟩
  | some c =>
    obtain ⟨d', e'⟩ := Option.isSome_iff_exists.1 (h.dest rfl d ρ k (by rw [e]; rfl))
    refine walk_ask (Or.inr ⟨_, by rw [Vault.label, e']; rfl, h.hidden _⟩) ?_
    rintro _ ⟨v₁, _⟩ ⟨rfl, e₁ : Ext _ v v₁⟩
    refine walk_ask trivial ?_
    rintro _ _ rfl
    refine walk_ask ?_ ?_
    · by_cases same : got = y.1
      · have own : d = s := by_contra fun ne => other ne same
        obtain ⟨a, m⟩ := (h.ext e₁).placed rfl (by
          obtain ⟨l, rfl, -⟩ := e₁
          exact (opens own same (by rw [e]; rfl)).trans_le (by simp [Vault.toward]))
        obtain ⟨label, found⟩ := Option.isSome_iff_exists.1 (List.findSome?_isSome_iff.2 ⟨_, m, by simp [same, own]⟩ : (v₁.label d (.got got)).isSome)
        exact Or.inr ⟨_, found, (h.ext e₁).hidden _⟩
      · refine Or.inl fun i => same ?_
        rcases lt_or_gt_of_ne ne with c | c <;> simpa [sentIn, c, c.not_gt] using i
    rintro _ ⟨v₂, _⟩ ⟨rfl, e₂ : Ext _ v₁ v₂⟩
    refine ⟨rfl, fin (e₁.trans e₂) fun r' k' i => ?_⟩
    simpa [put] using put_some (f := (v.ring d).sent) (fun _ _ => id) (a := none) (b := (v.ring d).sent ρ k) nofun r' k' i
theorem store_rest {x} (a : ¬ Paired x) :
    Walk (needs s slot y r ek d ek') (store F d.2 x (v.ring d)) (v, m) fun z => z.2.2 = m ∧ Good s slot y ek true (v.after z.2.1 d z.1.2 x) := by
  obtain ⟨only, same⟩ := store_plain (F := F) (i := d.2) (g := v.ring d) a
  refine ((only.keeps (I := fun z => z.2 = m ∧ Ext (Mild y) v z.1) ?_ ⟨rfl, .refl v⟩).leaves same).mono ?_
  · rintro _ z ⟨u, k, x, rfl, c⟩ i
    cases x <;> first | exact c.elim | exact ⟨Or.inl nofun, fun w z' e => ⟨e.1.trans i.1, i.2.trans e.2⟩⟩
  rintro ⟨⟨w, g⟩, _, _⟩ ⟨⟨rfl, l, rfl, mild⟩, sent⟩
  have := h.ring' (g := g) (d := d) fun r k i => sent ▸ i
  cases x
  any_goals first | exact (a trivial).elim | exact ⟨rfl, h.more rfl mild rfl rfl rfl fun _ => this⟩
  exact ⟨rfl, h.more (l := _ :: l) rfl (fun e m => (List.mem_cons.1 m).elim (· ▸ trivial) (mild e)) rfl rfl rfl fun _ => this⟩
end
end Graupel.Reshare.Moves.Control.Paths
