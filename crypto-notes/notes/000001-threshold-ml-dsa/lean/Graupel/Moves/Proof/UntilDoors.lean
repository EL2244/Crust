import Graupel.Moves.Proof.UntilSteps
/-! # Across resharing under adaptive corruption: each call keeps the real and the hidden stores alike -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z σ α : Type} {R : Z → Type} {v v' w : Vault L kem} {l l' n : List (Mark L kem.CT)}
  {e : Mark L kem.CT} {g g' : List (Event L kem.CT)} (F : Prims E L kem.CT) {s : Seat L} {ek : Seat L → kem.EK}

/-! ## Records -/
/-- Each record that the ledger lists after calm marks alone is in the log g. -/
def Covers (l : List (Mark L CT)) (g : List (Event L CT)) : Prop := ∀ y t, .event (.recorded y) :: t <:+ l → Calm t → .recorded y ∈ g
theorem Covers.mono (a : Covers l g) (i : g ⊆ g') : Covers l g' := fun y t s c => i (a y t s c)
theorem Covers.cons (a : Covers l g) (z : ∀ y, e = .event (.recorded y) → Calm l → .recorded y ∈ g) : Covers (e :: l) g := fun y t s c => by
  rcases List.suffix_cons_iff.1 s with s | s
  · cases s; exact z y rfl c
  · exact a y t s c
theorem Covers.other (a : Covers l g) (z : ∀ y, e ≠ .event (.recorded y)) : Covers (e :: l) g := a.cons fun y u _ => absurd u (z y)
theorem Covers.append (a : Covers l g) (z : ∀ y, .event (.recorded y) ∉ n) : Covers (n ++ l) g := by
  induction n with
  | nil => exact a
  | cons e n ih => exact (ih fun y m => z y (.tail _ m)).other fun y u => z y (u ▸ .head _)
theorem Covers.bad (a : Covers l g) (c : ¬ Calm l) (i : l <:+ l') : Covers l' g := by
  obtain ⟨n, rfl⟩ := i
  induction n with
  | nil => exact a
  | cons e n ih => exact ih.cons fun _ _ z => absurd (z.suffix (List.suffix_append ..)) c

/-! ## Marks beside the events -/
/-- Marks that the link between the ledger and the stores does not read. -/
def Mark.Quiet : Mark L CT → Prop | .event _ | .fell _ | .kept .. | .joined _ => False | _ => True
theorem Linked.quiet (a : Linked v l) (q : ∀ e ∈ n, e.Quiet) : Linked v (n ++ l) := by
  have no {e} (z : ¬ e.Quiet) : e ∈ n ++ l ↔ e ∈ l := List.mem_append.trans (or_iff_right fun m => z (q e m))
  exact ⟨fun e => (no id).trans (a.log e), fun s => (no id).trans (a.fell s), fun s k b c m => a.kept s k b c ((no id).1 m),
    fun rid m => a.joined rid ((no id).1 m)⟩
theorem Linked.congr (a : Linked v l) (e : w.log = v.log ∧ w.fallen = v.fallen ∧ w.origin = v.origin ∧ w.inner = v.inner) : Linked w l :=
  ⟨e.1 ▸ a.log, e.2.1 ▸ a.fell, e.1 ▸ e.2.1 ▸ e.2.2.1 ▸ a.kept, e.2.2.2 ▸ a.joined⟩
theorem Linked.keep {k b c o} (a : Linked v l) (f : s ∉ v.fallen)
    (e : w.log = v.log ∧ w.fallen = v.fallen ∧ w.origin = update v.origin s (some o) ∧ w.inner = v.inner) : Linked w (.kept s k b c :: l) where
  log y := by simpa [e.1] using a.log y
  fell y := by simpa [e.2.1] using a.fell y
  kept s' k' b' c' m := by
    rw [e.1, e.2.1, e.2.2.1]
    by_cases u : s' = s
    · exact ⟨by simp [u], fun z => absurd (u ▸ z) f⟩
    · rw [update_of_ne u]; exact a.kept _ _ _ _ (by simpa [u] using m)
  joined rid m := e.2.2.2 ▸ a.joined rid (by simpa using m)
theorem warned_quiet (x : Door L kem) : ∀ e ∈ warned l v x, e.Quiet := by
  intro e m
  cases x <;> simp only [warned, List.mem_append, List.not_mem_nil] at m
  rcases m with m | m <;> split at m <;> simp only [List.mem_singleton, List.not_mem_nil] at m <;> exact m ▸ trivial
/-- The call keeps a share. -/
def Keeps : KeyCall L CT → Prop | .keep .. => True | _ => False
variable {x : KeyCall L kem.CT}
theorem noted_quiet (o : ¬ Keeps x) (y) : ∀ e ∈ noted F v v' (.key s ek x) y, e.Quiet := by
  intro e m
  rcases x with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _
  case keep => exact (o trivial).elim
  case test => cases y <;> simp [noted] at m; obtain ⟨_, _, rfl⟩ := m; trivial
  case tag => simp [noted] at m; obtain ⟨_, _, rfl⟩ := m; trivial
  case link => simp [noted] at m; exact m.2 ▸ trivial
  all_goals simp [noted] at m
  exact m ▸ trivial
theorem after_plain (o : ¬ Keeps x) (g) : (v.after w s g x).log = w.log ∧ (v.after w s g x).fallen = w.fallen ∧
    (v.after w s g x).origin = w.origin ∧ (v.after w s g x).inner = w.inner := by
  cases x <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact (o trivial).elim | (simp only [Vault.after]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩)
theorem after_log (g) : ∃ q, (v.after w s g x).log = q ++ w.log := by
  by_cases o : Keeps x
  · cases x <;> first | exact o.elim | exact ⟨[_], rfl⟩
  · exact ⟨[], (after_plain o g).1⟩
theorem store_plain (o : ¬ Keeps x) (i g) : (store F i x g).Calls Need.coinKey 0 := by
  rcases x with _ | me | ⟨_, me⟩ | ⟨r, _, k⟩ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _
  case keep => exact (o trivial).elim
  case draw => by_cases h : me.val < 128 <;> simp only [store, h, ite_true, ite_false] <;> exact ⟨le_refl 0, fun _ => trivial⟩
  case send =>
    by_cases h : me.val < 128 <;> simp only [store, h, ite_true, ite_false] <;> exact ⟨le_refl 0, fun _ => ⟨le_refl 0, fun _ => trivial⟩⟩
  case link =>
    simp only [store]; cases g.sent r k
    exacts [trivial, ⟨le_refl 0, fun _ => ⟨le_refl 0, fun _ => ⟨le_refl 0, fun _ => trivial⟩⟩⟩]
  all_goals exact ⟨le_refl 0, fun _ => trivial⟩
theorem store_keep (i r rid handle share N) (g : Ring kem) : ∃ p : Prog (Need L kem.CT) Need.Ans (Party → Key), p.Calls Need.coinKey 0 ∧
    store F i (.keep r rid handle share N) g = p >>= fun pair => (fun c => ((), { g with held := update pair i c })) <$>
      call (Need.prf .hk g.hk (.coinKey handle (record F i share N pair))) :=
  ⟨each 128 fun j => if j = i then pure 0 else call (Need.prf (.made r (newNo j)) (g.made r (newNo j)) (.stored rid (min i j) (max i j))),
    .each (a := 0) fun _ => .ite trivial ⟨le_refl 0, fun _ => trivial⟩, by simp only [store]⟩
theorem ledger_eq {x y} (e : v'.log = g ++ v.log) : ledger F l v v' x y = noted F v v' x y ++ (g.map .event ++ (warned l v x ++ l)) := by
  simp [ledger, e]
theorem ledger_after (g n y) : n.map .event ++ (warned l v (.key s ek x) ++ l) <:+ ledger F l v (v.after (v.more n) s g x) (.key s ek x) y := by
  obtain ⟨q, e⟩ := after_log (v := v) (w := v.more n) (s := s) (x := x) g
  rw [ledger_eq F (g := q ++ n) (e.trans (List.append_assoc ..).symm), List.map_append, List.append_assoc]
  exact (List.suffix_append ..).trans (List.suffix_append ..)
theorem after_sub (m : v.More w) (g) : v.log ⊆ (v.after w s g x).log := by
  obtain ⟨q, e⟩ := after_log (v := v) (w := w) (s := s) (x := x) g
  obtain ⟨n, rfl, -⟩ := m
  exact e ▸ List.Subset.trans (List.subset_append_right ..) (List.subset_append_right ..)
theorem stores_sub (m : Means L kem R) (G : (z : Z) → σ → PMF (R z × σ)) (x : Door L kem) (v : Vault L kem) (t : σ) :
    ∀ r ∈ (lawWith G (stores F m x v) t).support, v.log ⊆ r.1.2.log := by
  intro r hr
  rcases x with ⟨s, ek, x⟩ | _ | ⟨s, _⟩ | _ | _
  · obtain ⟨y, i, rfl⟩ := mem_lawWith_map.1 hr; exact after_sub (serve_more m G s ek _ _ _ y i) _
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact List.subset_cons_self ..
  · obtain rfl := mem_lawWith_pure.1 hr
    dsimp only; cases v.origin s; exacts [List.Subset.refl _, List.subset_cons_self ..]
  all_goals obtain rfl := mem_lawWith_pure.1 hr; exact List.Subset.refl _
theorem place_congr {I I' : Option Digest → Prop} {h : Label L CT} {x : PrfIn CT} (a : ∀ s o, h = .coin s o → I o = I' o)
    (b : ∀ c o i j, h = .pair c o i j → I o = I' o) (c : ∀ rid lo hi pad, x = .point rid lo hi pad → I (some rid) = I' (some rid)) :
    place I h x = place I' h x := by
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rcases x with _ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ <;>
    first | rfl | (simp only [place]; first | rw [c _ _ _ _ rfl] | rw [a _ _ rfl] | rw [b _ _ _ _ rfl])

/-! ## One call -/
/-- The real stores v list the records, and equal the hidden stores v' while the ledger is calm. -/
def Fits (v : Vault L kem) (T : Plain kem) (v' : Vault L kem) (l : List (Mark L kem.CT)) (H : Spots L kem) : Prop :=
  Covers l v.log ∧ (Calm l → v = v' ∧ Linked v' l ∧ Tabs v'.Inner l T H)
variable {T T' : Plain kem} {H H' : Spots L kem}
theorem Fits.bad (a : Covers l v.log) (c : ¬ Calm l) (i : l <:+ l') (j : v.log ⊆ w.log) (p : Prop) : (Calm l' → p) ∧ Fits w T v' l' H :=
  ⟨fun z => absurd (z.suffix i) c, (a.bad c i).mono j, fun z => absurd (z.suffix i) c⟩
/-- Both calls end alike. -/
def Alike (l : List (Mark L kem.CT)) (v : Vault L kem) (x : Door L kem) (r : (x.Reply × Vault L kem) × Plain kem)
    (r' : (x.Reply × Vault L kem) × Spots L kem) : Prop :=
  (Calm (ledger F l v r'.1.2 x r'.1.1) → r.1.1 = r'.1.1) ∧ Fits r.1.2 r.2 r'.1.2 (ledger F l v r'.1.2 x r'.1.1) r'.2
variable {G : (z : Z) → Plain kem → PMF (R z × Plain kem)} {rd : Key → (x : PrfIn kem.CT) → Prog Z R x.Ans}
  (hG : ∀ k x T, lawWith G (rd k x) T = ro (fun z : Key × PrfIn kem.CT => z.2.dist) (k, x) T)
theorem quiet_record (q : ∀ e ∈ n, e.Quiet) (y) : .event (.recorded y) ∉ n := fun m => q _ m
include hG
theorem key_alike (o : ¬ Keeps x) (a : Linked v (warned l v (.key s ek x) ++ l)) (t : Tabs v.Inner (warned l v (.key s ek x) ++ l) T H)
    (b : Covers (warned l v (.key s ek x) ++ l) v.log) : Coupled (Alike F l v (.key s ek x)) 1 0
      (lawWith G (stores F (means rd fun _ _ => rd) (.key s ek x) v) T) (lawWith (ro Spot.law) (stores F (tabled call) (.key s ek x) v) H) := by
  rw [stores, stores, lawWith_map, lawWith_map]
  refine .map ((coupled_support (serve_next hG s ek (store_plain F o _ _) a t)).mono ?_ le_rfl le_rfl)
  rintro ⟨⟨⟨y, g⟩, w⟩, T'⟩ ⟨⟨⟨y', g'⟩, _⟩, H'⟩ ⟨⟨n, rfl, z⟩, i, i'⟩
  obtain ⟨n', e, no⟩ := serve_more _ _ s ek _ _ _ _ i'
  obtain rfl := Vault.more_inj e
  have p := after_plain (v := v) (w := v.more n) (s := s) o g'
  have q := noted_quiet F (v := v) (v' := v.after (v.more n) s g' x) (s := s) (ek := ek) o y'
  simp only [Alike, ledger_eq F p.1]
  refine ⟨fun c => (congrArg (·.1.1) (z (c.suffix (List.suffix_append ..))).1 :), ?_, fun c => ?_⟩
  · exact ((b.append (by simpa using no)).append (quiet_record q)).mono (after_sub (serve_more _ _ s ek _ _ _ _ i) _)
  · obtain ⟨⟨⟩, t'⟩ := z (c.suffix (List.suffix_append ..))
    exact ⟨rfl, ((a.more n).congr p).quiet q, by unfold Vault.Inner; rw [p.2.2.2]; exact t'.append c⟩
theorem keep_alike {r rid handle share N} (a : Linked v (warned l v (.key s ek (.keep r rid handle share N)) ++ l))
    (t : Tabs v.Inner (warned l v (.key s ek (.keep r rid handle share N)) ++ l) T H)
    (b : Covers (warned l v (.key s ek (.keep r rid handle share N)) ++ l) v.log) :
    Coupled (Alike F l v (.key s ek (.keep r rid handle share N))) 1 0
      (lawWith G (stores F (means rd fun _ _ => rd) (.key s ek (.keep r rid handle share N)) v) T)
      (lawWith (ro Spot.law) (stores F (tabled call) (.key s ek (.keep r rid handle share N)) v) H) := by
  obtain ⟨p, o, e⟩ := store_keep F s.2 r rid handle share N (v.ring s)
  rw [stores, stores, lawWith_map, lawWith_map, e, serve_seq, serve_seq, lawWith_seq, lawWith_seq]
  refine .map (coupled_bind (coupled_support (serve_next hG s ek o a t)) ?_)
  clear e
  rintro ⟨⟨pair, w⟩, T'⟩ ⟨⟨pair', _⟩, H'⟩ ⟨⟨n, rfl, z⟩, i, i'⟩
  obtain ⟨n', e, no⟩ := serve_more _ _ s ek _ _ _ _ i'
  obtain rfl := Vault.more_inj e
  have b' := b.append (n := n.map .event) (by simpa using no)
  by_cases c : Calm (n.map .event ++ (warned l v (.key s ek (.keep r rid handle share N)) ++ l))
  swap
  · refine coupled_all fun y j y' j' => ?_
    obtain ⟨m, e, -⟩ := serve_more _ _ s ek _ _ _ _ j'
    obtain ⟨m', e', -⟩ := serve_more _ _ s ek _ _ _ _ j
    obtain ⟨m'', rfl, -⟩ := serve_more _ _ s ek _ _ _ _ i
    refine Fits.bad b' c ?_ ?_ _
    · rw [e, Vault.more_more]
      refine .trans ?_ (ledger_after F (x := .keep r rid handle share N) _ (m ++ n) _)
      rw [List.map_append, List.append_assoc]; exact List.suffix_append ..
    · rw [e', Vault.more_more]
      exact List.Subset.trans (List.subset_append_right ..) (List.subset_cons_self ..)
  obtain ⟨⟨⟩, t'⟩ := z c
  let y : RunInput L := .record share fun j => if j.val < N then some (if j = s.2 then 0 else pair j) else none
  have same (k : Key) : (RunInput.record share fun j => if j.val < N then some (if j = s.2 then 0 else update pair s.2 k j) else none) = y :=
    congrArg _ (funext fun j => by by_cases u : j = s.2 <;> simp [u])
  rw [serve_map, serve_map, serve_call, serve_call, lawWith_map, lawWith_map]
  refine .map ((coupled_support (coin_next hG s ek (w := v.more n) t' (.event (.recorded y)))).mono ?_ le_rfl le_rfl)
  rintro ⟨⟨k, w⟩, T''⟩ ⟨⟨k', _⟩, H''⟩ ⟨⟨m, rfl, z'⟩, j, j'⟩
  obtain ⟨m', e, no'⟩ := supply_more _ _ s ek _ _ _ _ j'
  obtain rfl := Vault.more_inj e
  obtain ⟨m'', rfl, -⟩ := supply_more _ _ s ek _ _ _ _ j
  obtain ⟨Z, hZ, led⟩ : ∃ Z, (Z = [] ∨ Z = [.zero]) ∧ ledger F l v (v.after ((v.more n).more m) s { v.ring s with held := update pair s.2 k' }
      (.keep r rid handle share N)) (.key s ek (.keep r rid handle share N)) () = .kept s (v.ring s).hk handle (record F s.2 share N pair) ::
      (Z ++ .event (.recorded y) :: (m.map .event ++ (n.map .event ++ (warned l v (.key s ek (.keep r rid handle share N)) ++ l)))) := by
    rw [ledger_eq F (g := .recorded y :: (m ++ n)) (by simp [Vault.after, Vault.note, Vault.more, same])]
    simp only [noted, Vault.after, Vault.note, update_self, record, same, List.map_cons, List.map_append, List.append_assoc, List.cons_append]
    split; exacts [⟨_, .inr rfl, rfl⟩, ⟨_, .inl rfl, rfl⟩]
  have sub : v.log ⊆ m'' ++ (n ++ v.log) := List.Subset.trans (List.subset_append_right ..) (List.subset_append_right ..)
  refine ⟨fun _ => rfl, led ▸ ⟨?_, fun c => ?_⟩⟩
  · refine .other (.append (.cons (((b'.append (by simpa using no')).mono sub).mono (List.subset_cons_self ..)) ?_) ?_) nofun
    · rintro _ ⟨⟩ -; exact same k ▸ .head _
    · rcases hZ with rfl | rfl <;> simp
  · rcases hZ with rfl | rfl
    · obtain ⟨f, u, t''⟩ := z' c
      obtain ⟨rfl, u⟩ := Prod.mk.inj u
      exact ⟨by rw [u], (((a.more n).more m).more [.recorded y]).keep f ⟨same k ▸ rfl, rfl, rfl, rfl⟩, t''⟩
    · exact (c.tail.head (.inl (by unfold Lucky; (iterate 6 right); rfl))).elim
/-- Each call keeps the stores alike. -/
theorem door_alike (x : Door L kem) (f : Fits v T v' l H) : Coupled (Alike F l v' x) 1 0
    (lawWith G (stores F (means rd fun _ _ => rd) x v) T) (lawWith (ro Spot.law) (stores F (tabled call) x v') H) := by
  have q := warned_quiet (l := l) (v := v') x
  have b := f.1.append (quiet_record q)
  by_cases c : Calm (warned l v' x ++ l)
  swap
  · exact coupled_all fun r i r' _ => Fits.bad b c (by rw [ledger, List.append_assoc]; exact List.suffix_append ..) (stores_sub F _ _ _ _ _ r i) _
  obtain ⟨rfl, a, t⟩ := f.2 (c.suffix (List.suffix_append ..))
  rcases x with ⟨s, ek, x⟩ | ⟨k, x⟩ | ⟨s, share⟩ | ⟨rid, inner⟩ | _
  · by_cases o : Keeps x
    · cases x <;> first | exact o.elim | exact keep_alike F hG (a.quiet q) (t.append c) b
    · exact key_alike F hG o (a.quiet q) (t.append c) b
  · refine (coupled_support (ask_next hG a t [])).mono ?_ le_rfl le_rfl
    rintro r ⟨⟨y', _⟩, H'⟩ ⟨⟨n, rfl, z⟩, i, i'⟩
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 i
    obtain ⟨_, -, e⟩ := mem_lawWith_map.1 i'
    obtain rfl := Vault.more_inj (n := [.asked k x]) (congrArg (·.1.2) e)
    simp only [Alike, ledger_eq F (v := v) (v' := v.more [.asked k x]) rfl]
    exact ⟨fun c => congrArg Prod.fst (z c).1, (f.1.other (e := .event (.asked k x)) nofun).mono (List.subset_cons_self ..), fun c => ⟨rfl, a.more _, (z c).2⟩⟩
  · refine .pure ⟨fun _ => rfl, ?_⟩
    dsimp only
    rcases e : v.origin s with _ | o <;> dsimp only [Option.elim]
    · rw [ledger_eq F (g := []) (by rfl)]
      refine ⟨f.1.other nofun, fun c => ⟨rfl, ⟨by simpa [noted, warned] using a.log, by simp [noted, warned, a.fell], fun s' k b d m => ?_,
        by simpa [noted, warned, Vault.note] using a.joined⟩, t.append (l' := [_]) c⟩⟩
      have := a.kept s' k b d (by simpa [noted, warned] using m)
      exact ⟨this.1, fun z => this.2 ((mem_insert.1 z).resolve_left fun u => this.1 (u ▸ e))⟩
    · rw [ledger_eq F (g := [_]) (by rfl)]
      have a' := a.more [.used (.hk s) (v.ring s).hk (.coinKey o.2.1 (record F s.2 share o.2.2 (v.ring s).held)) true]
      refine ⟨((f.1.other (e := .event (.used ..)) nofun).other (e := .fell s) nofun).mono (List.subset_cons_self ..), fun c => ⟨rfl, ⟨by simpa [noted, warned, Vault.more, Vault.note] using a'.log,
        by simp [noted, warned, a.fell], fun s' k b d m => ?_, by simpa [noted, warned, Vault.note] using a.joined⟩, t.append (l' := [_, _]) c⟩⟩
      have := a.kept s' k b d (by simpa [noted, warned] using m)
      refine ⟨this.1, fun z => (mem_insert.1 z).elim (fun u => ?_) fun z => .tail _ (this.2 z)⟩
      subst u
      cases c.one_kept m (c.kept ⟨_, .tail _ (.head _), rfl, rfl, rfl⟩)
      exact .head _
  · refine .pure ⟨fun _ => rfl, ?_⟩
    dsimp only
    rw [ledger_eq F (g := []) (by rfl)]
    have keep {d} (z : v.inner d ≠ none) : (v.join rid inner).inner d = v.inner d := by
      by_cases e : d = rid
      · subst e; obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 z; simp [Vault.join, e]
      · exact update_of_ne e ..
    refine ⟨f.1.other nofun, fun c' => ⟨rfl, ⟨by simpa [noted, warned, Vault.join] using a.log, by simpa [noted, warned, Vault.join] using a.fell,
      by simpa [noted, warned, Vault.join] using a.kept, fun d m => ?_⟩, t.move fun k x r g => ⟨g.cons c', ?_⟩⟩⟩
    · rcases List.mem_cons.1 m with m | m
      · cases m; simp [Vault.join]
      · exact (keep (a.joined d m)).trans_ne (a.joined d m)
    · rcases r with _ | h
      · rfl
      obtain ⟨y, t, g⟩ := g
      have same {o : Option Digest} (z : ∀ d, o = some d → .joined d ∈ l) : (v.join rid inner).Inner o = v.Inner o :=
        propext (forall₂_congr fun d m => by rw [keep (a.joined d (z d m))])
      refine place_congr (fun s o e => same fun d u => c.joined g (.inl ⟨s, u ▸ e⟩))
        (fun p o i j e => same fun d u => c.joined g (.inr (.inl ⟨p, i, j, u ▸ e⟩))) fun d lo hi pad e => same fun _ u => ?_
      cases u; subst e
      exact c.joined g (.inr (.inr ⟨lo, hi, pad, Single.eq (by trivial) t⟩))
  · exact .pure ⟨fun _ => rfl, by rw [ledger_eq F (g := []) (by rfl)]; exact ⟨f.1, fun _ => ⟨rfl, a.congr ⟨rfl, rfl, rfl, rfl⟩, t⟩⟩⟩
end Graupel.Reshare.Moves
