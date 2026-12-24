import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesKeeps
/-! # The service over the KEM and the game with open keys: their tables, and the calls that keep the state -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Adaptive.OnBytes (PairPoint RingCall)
open MoulinMajority.Linking.Name (rest)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
namespace Opening

/-- The cells of the service, and the points of the KEM. -/
abbrev At (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
abbrev Lv (G : Setup) : At G ⊕ PairPoint → Type := Two (Below G) fun _ => Stream
abbrev lawL (G : Setup) : (z : At G ⊕ PairPoint) → PMF (Lv G z) := laws (belowLaw G) fun _ => unif Stream
abbrev Sent (G : Setup) := Party G × Source × Deal G × Party G
def coinsAt (x : Sent G) : At G := .inl (.inr (.coins x.1 x.2.1 x.2.2.1 x.2.2.2))
def coinsIn (T : Tab (Below G)) (x : Sent G) : Option Short := T (.inl (.inr (.coins x.1 x.2.1 x.2.2.1 x.2.2.2)))
/-- The value of a point in the table of the game. -/
def val (T : Tab (Below G)) : PairPoint → Option Stream
  | (.inl k, y) => T (.inl (.inr (.base (.half k y)))) | (.inr n, y) => T (.inl (.inr (.table n y)))
/-- The cell is no point, and holds no coins that the KEM drew. -/
def Plain (r : Rung G) : At G → Prop
  | .inl (.inr (.base (.half ..))) | .inl (.inr (.table ..)) => False
  | .inl (.inr (.coins i u t j)) => ∀ c n, ((i, u, t, j), c, some n) ∉ r.sends
  | _ => True
/-- The tables of the two games. -/
structure Held (r : Rung G) (s : Trunk G) (T : Tab (Lv G)) (T' : Tab (Below G)) : Prop where
  side : ∀ z, Plain r z → T (.inl z) = T' z
  point : ∀ x, T (.inr x) = val T' x
  fresh : ∀ x : Sent G, x.1 ∉ s.vault.fallen → r.sends.lookup x = none → coinsIn T' x = none
  keys : ∀ z ∈ s.named, ∃ u v, val T' z.mine = some u ∧ val T' z.theirs = some v ∧ r.keys.lookup (z.i, z.j, z.h) = some (joined u v)
  drawn : ∀ x c n, (x, c, some n) ∈ r.sends → ∃ (m : Short) (y : Adaptive.OnBytes.Capsule G), s.ring.made[n]? = some y ∧ y.sender = x.1 ∧ y.coins = List.ofFn m ∧
    coinsIn T' x = some m
  coins : ∀ p ∈ r.coins, coinsIn T' p.1 = some p.2
variable {r : Rung G} {s : Trunk G} {T T₁ : Tab (Lv G)} {T' T₁' : Tab (Below G)}
theorem val_ext (e : Common.Ext T' T₁') {x u} (h : val T' x = some u) : val T₁' x = some u := by
  obtain ⟨k | n, y⟩ := x <;> exact e _ _ h
theorem Held.ext (h : Held r s T T') (e : Common.Ext T' T₁') (side : ∀ z, Plain r z → T₁ (.inl z) = T₁' z) (point : ∀ x, T₁ (.inr x) = val T₁' x)
    (fresh : ∀ x : Sent G, x.1 ∉ s.vault.fallen → r.sends.lookup x = none → coinsIn T₁' x = none) : Held r s T₁ T₁' :=
  ⟨side, point, fresh, fun z m => let ⟨u, v, a, b, c⟩ := h.keys z m; ⟨u, v, val_ext e a, val_ext e b, c⟩,
    fun x c n m => let ⟨w, y, a, b, c, d⟩ := h.drawn x c n m; ⟨w, y, a, b, c, e _ _ d⟩, fun p m => e _ _ (h.coins p m)⟩
/-- The cell may be read on both sides. -/
def Free (r : Rung G) (s : Trunk G) (z : At G) : Prop := Plain r z ∧ ∀ x, z = coinsAt x → x.1 ∈ s.vault.fallen ∨ r.sends.lookup x ≠ none
theorem val_put {z : At G} (n : Plain r z) (v) (x) : val (put T' z v) x = val T' x := by
  obtain ⟨k | m, y⟩ := x <;> exact put_ne _ _ fun e => by subst e; exact n
theorem Held.put (h : Held r s T T') {z} (f : Free r s z) (n : T (.inl z) = none) (v) : Held r s (put T (.inl z) v) (put T' z v) := by
  refine h.ext (ext_update ((h.side z f.1).symm.trans n) v) (fun y p => ?_) (fun x => ?_) fun x a b => ?_
  · by_cases e : y = z
    · subst e; rw [put_self, put_self]
    · rw [put_ne _ _ fun w => e (Sum.inl.inj w), put_ne _ _ e]; exact h.side y p
  · rw [put_ne _ _ (by nofun), val_put f.1]; exact h.point x
  · exact (put_ne (y := coinsAt x) _ _ fun e => (f.2 x e.symm).elim a (· b)).trans (h.fresh x a b)
theorem Held.putPoint (h : Held r s T T') {x : PairPoint} {z : At G} (c : Stream → Below G z) (n : T' z = none) (np : ¬ Plain r z) (nc : ∀ y, coinsAt y ≠ z) (v)
    (a : val (Linking.Guess.put T' z (c v)) x = some v) (b : ∀ y, y ≠ x → val (Linking.Guess.put T' z (c v)) y = val T' y) :
    Held r s (Linking.Guess.put T (.inr x) v) (Linking.Guess.put T' z (c v)) := by
  refine h.ext (ext_update n _) (fun y p => ?_) (fun y => ?_) fun y a b => ?_
  · rw [put_ne _ _ (by nofun), put_ne _ _ fun (e : y = z) => np (e ▸ p)]; exact h.side y p
  · by_cases e : y = x
    · subst e; rw [put_self, a]
    · rw [put_ne _ _ fun w => e (Sum.inr.inj w), b y e]; exact h.point y
  · exact (put_ne (y := coinsAt y) _ _ (nc y)).trans (h.fresh y a b)
theorem mean_le' : Mean (· ≤ ·) := fun _ _ _ _ h => avg_le_avg h
/-- A point is read on both sides. -/
theorem read_both (h : Held r s T T') (x : PairPoint) {K : Stream → Prog _ (Lv G) Bool} {K' : Stream → Low G Bool}
    (u : ∀ v T₁ T₁', Held r s T₁ T₁' → Common.Ext T' T₁' → val T₁' x = some v → lazy (lawL G) (K v) T₁ true ≤ lazy (belowLaw G) (K' v) T₁' true) :
    lazy (lawL G) (.ask (.inr x) K) T true ≤ lazy (belowLaw G) (Chest.read peek x >>= K') T' true := by
  have p := h.point x
  obtain ⟨k | n, y⟩ := x
  · refine ask_two (ν := lawL G) (ν' := belowLaw G) (z := .inr (.inl k, y)) (z' := .inl (.inr (.base (.half k y)))) mean_le' (fun v => v) (PMF.map_id _)
      (Option.map_id'.trans p) (fun v e => u v T T' h (Ext.refl _) (p.symm.trans e)) fun e v => u v _ _
        (h.putPoint (z := .inl (.inr (.base (.half k y)))) (fun v => v) (p.symm.trans e) id nofun v (put_self ..) fun w c => ?_)
        (ext_update (T := T') (z := .inl (.inr (.base (.half k y)))) (p.symm.trans e) v) (put_self ..)
    obtain ⟨k' | n', y'⟩ := w
    exacts [put_ne _ _ fun e => c (by cases e; rfl), put_ne _ _ nofun]
  · refine ask_two (ν := lawL G) (ν' := belowLaw G) (z := .inr (.inr n, y)) (z' := .inl (.inr (.table n y))) mean_le' (fun v => v) (PMF.map_id _)
      (Option.map_id'.trans p) (fun v e => u v T T' h (Ext.refl _) (p.symm.trans e)) fun e v => u v _ _
        (h.putPoint (z := .inl (.inr (.table n y))) (fun v => v) (p.symm.trans e) id nofun v (put_self ..) fun w c => ?_)
        (ext_update (T := T') (z := .inl (.inr (.table n y))) (p.symm.trans e) v) (put_self ..)
    obtain ⟨k' | n', y'⟩ := w
    exacts [put_ne _ _ nofun, put_ne _ _ fun e => c (by cases e; rfl)]
theorem read_known {x : PairPoint} {u} (h : val T' x = some u) (K : Stream → Low G Bool) :
    lazy (belowLaw G) (Chest.read peek x >>= K) T' = lazy (belowLaw G) (K u) T' := by
  obtain ⟨k | n, y⟩ := x
  exacts [lazy_ask_some (V := Below G) (z := .inl (.inr (.base (.half k y)))) K h, lazy_ask_some (V := Below G) (z := .inl (.inr (.table n y))) K h]

/-! ## Code over the KEM that keeps its state -/
variable (k : Adaptive.OnBytes.Kit G)
abbrev below := Hop.under (Below G) (Adaptive.OnBytes.Ring.answer k true)
variable (g : Adaptive.OnBytes.Ring G) (r s)
/-- The code p over the KEM in the state g, and the code q of the game, give one answer. -/
def Sim (p : Rings G α) (q : Low G α) : Prop := ∀ (K : α × Adaptive.OnBytes.Ring G → Prog _ (Lv G) Bool) (K' : α → Low G Bool),
  (∀ a T T', Held r s T T' → lazy (lawL G) (K (a, g)) T true ≤ lazy (belowLaw G) (K' a) T' true) →
  ∀ T T', Held r s T T' → lazy (lawL G) (p.serve (below k) g >>= K) T true ≤ lazy (belowLaw G) (q >>= K') T' true
variable {k g r s}
theorem Sim.pure (a : α) : Sim r s k g (pure a) (pure a) := fun _ _ h => h a
theorem Sim.bind {p : Rings G α} {q : Low G α} {f : α → Rings G β} {f' : α → Low G β} (h : Sim r s k g p q) (h' : ∀ a, Sim r s k g (f a) (f' a)) :
    Sim r s k g (p >>= f) (q >>= f') := fun K K' u T T' w => by
  rw [MoulinMajority.Sessions.serve_bind', LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
  exact h _ _ (fun a => h' a K K' u) T T' w
theorem Sim.map {p : Rings G α} {q : Low G α} (f : α → β) (h : Sim r s k g p q) : Sim r s k g (f <$> p) (f <$> q) := h.bind fun _ => .pure _
theorem Sim.mapM {A : Type} {f : A → Rings G α} {f' : A → Low G α} (l : List A) (h : ∀ a ∈ l, Sim r s k g (f a) (f' a)) : Sim r s k g (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h a (.head _)).bind fun _ => (ih fun b m => h b (.tail _ m)).bind fun _ => .pure _
theorem Sim.side {z : At G} (f : Free r s z) : Sim r s k g (.ask (.inr z) .ret) (.ask z .ret) := fun K K' u T T' w =>
  ask_two (ν := lawL G) (ν' := belowLaw G) (z := .inl z) (z' := z) mean_le' (fun v => v) (PMF.map_id _) (Option.map_id'.trans (w.side z f.1))
    (k := fun v => K (v, g)) (k' := K') (fun v _ => u v T T' w) fun e v => u v _ _ (w.put f e v)
theorem sim_rd (c : Cell G) : Sim r s k g (Rung.rd c) (look c) := .side ⟨trivial, nofun⟩
theorem sim_ora (z : Ora) : Sim r s k g (Rung.ora z) (.ask (.inr z) .ret) := .side ⟨trivial, nofun⟩
theorem sim_owned (p) (u : Use G) : Sim r s k g (owned Rung.rx none p u) (owned peek none p u) := by
  rcases u with (_ | _ | _) | _ <;> exact .side ⟨trivial, nofun⟩
/-- The value under the key y in the open, over the KEM. -/
def locking (r : Rung G) (y : Dig) (u : Use G) : Rings G u.Ans := (Vault.spare r.vault y).elim (based Rung.rd Rung.rx y u) fun p => owned Rung.rx none p u
/-- The value under the key of i toward j with the name o, over the KEM. -/
def keyed (r : Rung G) (i j : Party G) (o : Option (Handle G)) (u : Use G) : Rings G u.Ans :=
  o.elim (owned Rung.rx none (pairOf i j) u) fun h => locking r ((r.keys.lookup (i, j, h)).getD 0) u
theorem ask_keyed (y) (u : Keying G) : r.ask (.keyed y u) = locking r y (.keyed u) :=
  congrArg (Option.elim _ _) (funext fun p => by cases u <;> rfl)
theorem under_eq {i j o R} {u : Keyed G} (p : u.pair = pairOf i j) : r.under i j o R u = shaped (keyed r i j o) o R u := by
  cases o with
  | some h => cases u <;> exact ask_keyed ..
  | none =>
    cases u with
    | run rid q => cases p; rfl
    | echo a b v e =>
      exact congrArg (β := Rings G MoulinMajority.Sessions.Mac) (fun x : Party G × Party G => Rung.rx (.echo none x.1 x.2 (marks none R a b) v e))
        ((facing_marks ..).symm.trans (congrArg (facing _ · _) p))
    | mark l a b v =>
      exact congrArg (β := Rings G Mark) (fun x : Party G × Party G => Rung.rx (.mark none l x.1 x.2 (nums none R a b) v))
        ((facing_nums ..).symm.trans (congrArg (facing _ · _) p))
theorem padded_eq {i j o R rid} {x : Party G × Party G} (p : pairOf x.1 x.2 = pairOf i j) :
    r.padded i j o R rid x = keyed r i j o (.pad rid (marks o R x.1 x.2)) := by
  cases o with
  | some h => rfl
  | none =>
    exact congrArg (β := Rings G Pad) (fun y : Party G × Party G => Rung.rx (.pad none rid y.1 y.2 (marks none R x.1 x.2)))
      ((facing_marks none R x.1 x.2).symm.trans (congrArg (facing _ · _) p))
variable {s₀ : Trunk G} {W : Gear G}
theorem owned_via (o p) (u : Use G) : (owned extra o p u).via ((plain false).run s₀ []) = owned peek o p u := by rcases u with (_ | _ | _) | _ <;> rfl
theorem lock_via (y) (u : Use G) : (lock s₀.vault y u).via ((plain false).run s₀ []) =
    (Vault.spare s₀.vault y).elim (based look peek y u) fun p => owned peek none p u := by
  rw [lock]; cases Vault.spare s₀.vault y
  exacts [bind_pure (m := Low G) (based look peek y u), owned_via ..]
theorem sim_lock (e : r.vault = s₀.vault) (y) (u : Use G) : Sim r s k g (locking r y u) ((lock s₀.vault y u).via ((plain false).run s₀ [])) := by
  rw [lock_via, locking, e]; cases Vault.spare s₀.vault y with
  | none => cases u; exacts [sim_rd (.base (.keyed ..)), .side ⟨trivial, nofun⟩]
  | some p => exact sim_owned p u
theorem sim_pub (e : r.vault = s₀.vault) (x : Spot G) : Sim r s k g (r.ask x) ((pub s₀.vault x).via ((plain false).run s₀ [])) := by
  by_cases c : ∃ y u, x = .keyed y u
  · obtain ⟨y, u, rfl⟩ := c; rw [ask_keyed]; exact sim_lock e y (.keyed u)
  rw [Rung.ask, pub, e]
  refine ask_both (m := Rings G) (m' := Atoms G) s₀.vault (fun _ p q => Sim r s k g p (q.via ((plain false).run s₀ []))) x (fun c _ => sim_rd c) ?_
  cases x <;> first | exact (c ⟨_, _, rfl⟩).elim | exact sim_rd (.base _)
theorem sim_key (e : r.vault = s₀.vault) {i j o} (h : ∀ z, s₀.found W i j o = some z → z ∈ s.named) (u : Use G) :
    Sim r s k g (keyed r i j o u) ((key W s₀ i j o u).via ((plain false).run s₀ [])) := by
  rcases o with _ | o
  · rw [show (key W s₀ i j none u).via ((plain false).run s₀ []) = _ from owned_via none (pairOf i j) u]; exact sim_owned _ u
  cases f : s₀.found W i j (some o) with
  | none =>
    obtain ⟨z, m, c⟩ := s₀.enter_has W i j o
    exact absurd (decide_eq_true c) (List.find?_eq_none.1 f z m)
  | some z =>
    have c : (z.i, z.j, z.h) = (i, j, o) := of_decide_eq_true (List.find?_some (p := fun z : Named G => decide ((z.i, z.j, z.h) = (i, j, o))) f)
    have : (key W s₀ i j (some o) u).via ((plain false).run s₀ []) =
        Chest.value peek z >>= fun y => (lock s₀.vault y u).via ((plain false).run s₀ []) := by
      rw [key, f, Option.elim_some]; split
      · simp only [lock_via]; exact bind_pure (m := Low G) _
      · rw [Hop.via_bind]; exact congrArg (· >>= _) (bind_pure (m := Low G) (Chest.value peek z))
    rw [this]
    intro K K' v T T' w
    obtain ⟨a, b, ha, hb, hk⟩ := w.keys z (h z f)
    simp only [Chest.value, LawfulMonad.bind_assoc, pure_bind]
    rw [read_known ha, read_known hb]
    have := sim_lock (k := k) (g := g) e (joined a b) u K K' v T T' w
    rwa [keyed, Option.elim_some, ← c, hk]
theorem sim_under (e : r.vault = s₀.vault) {i j o R} (h : ∀ z, s₀.found W i j o = some z → z ∈ s.named) (u : Keyed G) (p : u.pair = pairOf i j) :
    Sim r s k g (r.under i j o R u) ((shaped (key W s₀ i j o) o R u).via ((plain false).run s₀ [])) := by
  rw [under_eq p]; cases u <;> exact sim_key e h (.keyed _)
theorem sim_more (e : r.vault = s₀.vault) (e' : g = s₀.ring) (down : ∀ z ∈ r.vault.draws, z.i ∈ s.vault.fallen)
    (told : ∀ x c n, (x, c, some n) ∈ r.sends → x.1 ∈ s.vault.fallen → (r.coins.lookup x).isSome) (x : More G) :
    Sim r s k g (r.more x) ((more s₀.vault x).via ((plain false).run s₀ [])) := by
  cases x with
  | source | wide | context => exact .side ⟨trivial, nofun⟩
  | pad y rid n => exact sim_lock e y (.pad rid n)
  | half y x =>
    intro K K' u T T' w
    subst e'
    refine (read_both w (s₀.ring.point true y x) (K := fun v => K (v, s₀.ring)) (K' := K') fun v _ _ h _ _ => u v _ _ h).trans_eq ?_
    exact congrArg (fun p => lazy (belowLaw G) (p >>= K') T' true) (bind_pure _).symm
  | coins y t i j =>
    simp only [Rung.more, more, ← e]
    cases f : r.vault.draws.find? (·.secret = y) with
    | none => exact .side ⟨trivial, nofun⟩
    | some z =>
      simp only [Option.elim_some]; split_ifs
      swap; · exact .side ⟨trivial, nofun⟩
      have d := down z (List.mem_of_find?_eq_some f)
      cases c : r.coins.lookup (z.i, z.s, t, j) with
      | none => exact .side ⟨fun a n m => by simpa [c] using told _ a n m d, fun ⟨_, _, _, _⟩ e => by cases e; exact .inl d⟩
      | some m =>
        intro K K' u T T' w
        exact (u m T T' w).trans_eq (congrArg (· true) (lazy_ask_some (z := coinsAt (z.i, z.s, t, j)) K' (w.coins _ (mem_of_lookup c))).symm)
theorem sim_answering (e : r.vault = s₀.vault) (i : Party G) (κ : Ring G) (x : Want G)
    (h : ∀ j ∈ peers i x, ∀ z, s₀.found W i j (κ j) = some z → z ∈ s.named) :
    Sim r s k g (answering i κ Rung.ora r.ask Rung.rd (fun j => r.under i j (κ j) κ.new) x)
      ((answering i κ (fun z => atom (.ora z)) (pub s₀.vault) cell (fun j => shaped (key W s₀ i j (κ j)) (κ j) κ.new) x).via ((plain false).run s₀ [])) := by
  have one (j) (m : j ∈ peers i x) (u p) := sim_under (k := k) (g := g) (R := κ.new) e (h j m) u p
  cases x with
  | ora z => exact sim_ora z
  | hash x => exact sim_pub e (.hash x.raw)
  | pub x => rw [answering, answering, Hop.via_map]; exact (sim_pub e _).map _
  | nonce | seeds => exact sim_rd _
  | runKey j rid => exact one _ (.head _) (.run rid (pairOf i j)) rfl
  | tag j v a => exact one _ (.head _) (.echo i j v a) rfl
  | check j v a => rw [answering, answering, Hop.via_map]; exact (one j (.head _) (.echo j i v a) (Thin.pair_comm ..)).map _
  | expects v j => rw [answering, answering, Hop.via_map]; exact (one j (.head _) (.mark .view j i v) (Thin.pair_comm ..)).map _
  | due v S => rw [answering, answering, Hop.via_map, MoulinMajority.Sealed.via_mapM]; exact (Sim.mapM _ fun j m => one j m (.mark .view j i v) (Thin.pair_comm ..)).map _
  | close l v S last m =>
    rw [answering, answering, Hop.via_bind, MoulinMajority.Sealed.via_mapM]
    refine (Sim.mapM _ fun j m => one j m (.mark l i j v) rfl).bind fun _ => ?_
    rw [Hop.via_bind, MoulinMajority.Sealed.via_mapM]
    refine (Sim.mapM _ fun j m => one j m (.mark l j i v) (Thin.pair_comm ..)).bind fun due => ?_
    cases last
    · exact (sim_pub e (.cover l (total due) v (number κ.new i))).bind fun _ => .pure _
    · simp only [if_true, Hop.via_bind, MoulinMajority.Sealed.via_mapM]
      exact (Sim.mapM _ fun y _ => sim_pub e (.markHash v (number κ.new y.1) (number κ.new i) y.2)).bind fun _ =>
        (sim_pub e (.cover l (total due) v (number κ.new i))).bind fun _ => .pure _
theorem ofFn_asCt {b : Bytes} (h : b.length = 1568) : List.ofFn (asCt b) = b :=
  List.ext_getElem (by rw [List.length_ofFn, h]) fun n _ u => by rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ u
theorem forms_none (i) (l : List (Party G × Option (Handle G))) (h : ∀ x ∈ l, ∀ y ∈ x.2, (r.keys.lookup (i, x.1, y)).isSome) :
    l.foldlM (Rung.form i) r = pure r := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have : Rung.form i r x = pure r := by
      obtain ⟨a, _ | y⟩ := x
      exacts [rfl, if_pos (h _ (.head _) y rfl)]
    rw [List.foldlM_cons, this, pure_bind, ih fun x u => h x (.tail _ u)]
end Opening
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
