import RobustTables.Proof.Ahead.Bare.Defs

/-! # Cells that are drawn at the making hold the hidden values of the vault -/
noncomputable section
namespace RobustTables.Bare
open Common Common.KeyOnly MoulinTables Finset Function Classical
open MoulinTables.Wire.Locks (Both)
variable {p : Profile} {α β γ : Type} {key : Key} {d : Log} {V W : Vault p} {T : Tab Hidden} {K : Tab Cell.Val}

theorem both_binds {Rel : α → β → Prop} (μ : PMF γ) {f : γ → PMF α} {g : γ → PMF β} (h : ∀ c, Both Rel (f c) (g c)) :
    Both Rel (μ.bind f) (μ.bind g) := ⟨MoulinCores.coupled_binds μ fun c _ => (h c).1, MoulinCores.coupled_binds μ fun c _ => (h c).2⟩
/-- The vault `V` is the vault `W` of shown parts with the values of the cells. -/
structure Holds (key : Key) (d : Log) (V : Vault p) (T : Tab Hidden) (W : Vault p) (K : Tab Cell.Val) : Prop where
  apart : ∀ y, T y = K (true, y)
  coins : V.coins = W.coins
  shifts : V.shifts = W.shifts
  fresh : ∀ y ∉ d.made, K (false, y) = none
  drawn : ∀ y ∈ d.made, K (false, y) = some (hidden V y)
  nonces : ∀ a, .attempt a ∈ d.made → V.nonces a = fillNonce key (W.nonces a) (hidden V (.attempt a))
  kits : ∀ κ, .kit κ ∈ d.made → V.kits κ = fillKit (W.kits κ) (hidden V (.kit κ))
theorem run_drawn {c : Cell} {v} (h : K c = some v) (f : c.Val → Reader α) :
    lawWith (ro Cell.law) (cell c >>= f) K = lawWith (ro Cell.law) (f v) K := by
  rw [cell, lawWith_call_seq, ro_some _ h, PMF.pure_bind]
theorem run_fresh {c : Cell} (h : K c = none) (f : c.Val → Reader α) :
    lawWith (ro Cell.law) (cell c >>= f) K = (Hidden.law c.2).bind fun v => lawWith (ro Cell.law) (f v) (update K c (some v)) := by
  rw [cell, lawWith_call_seq, ro_none _ h, PMF.bind_map]
  refine congrArg _ (funext fun v => ?_)
  simp only [comp_apply]; congr!
/-- A new item changes its own entries alone. -/
theorem Holds.make (h : Holds key d V T W K) {y : Item} {V' W' : Vault p} (c : V'.coins = V.coins ∧ W'.coins = W.coins)
    (s : V'.shifts = V.shifts ∧ W'.shifts = W.shifts)
    (n : ∀ a, (.attempt a = y → V'.nonces a = fillNonce key (W'.nonces a) (hidden V' (.attempt a))) ∧
      (.attempt a ≠ y → V'.nonces a = V.nonces a ∧ W'.nonces a = W.nonces a))
    (k : ∀ κ, (.kit κ = y → V'.kits κ = fillKit (W'.kits κ) (hidden V' (.kit κ))) ∧ (.kit κ ≠ y → V'.kits κ = V.kits κ ∧ W'.kits κ = W.kits κ)) :
    Holds key { d with made := insert y d.made } V' T W' (update K (false, y) (some (hidden V' y))) := by
  have same (z : Item) (e : z ≠ y) : hidden V' z = hidden V z := by
    cases z with
    | attempt a => simp only [hidden, ((n a).2 e).1]
    | kit κ => simp only [hidden, ((k κ).2 e).1]
    | coin _ => rfl
  have off (z : Item) (e : z ≠ y) : update K (false, y) (some (hidden V' y)) (false, z) = K (false, z) :=
    update_of_ne (fun q => e (Prod.mk.inj q).2) ..
  refine ⟨fun z => (h.apart z).trans (update_of_ne (show ((true, z) : Cell) ≠ (false, y) from nofun) ..).symm, c.1.trans (h.coins.trans c.2.symm),
    s.1.trans (h.shifts.trans s.2.symm), fun z hz => ?_, fun z hz => ?_, fun a ha => ?_, fun κ hκ => ?_⟩
  · rw [off z fun e => hz (e ▸ Set.mem_insert ..)]; exact h.fresh z fun m => hz (Set.mem_insert_of_mem _ m)
  · by_cases e : z = y
    · subst e; exact update_self ..
    · rw [off z e, same z e]; exact h.drawn z (hz.resolve_left e)
  · by_cases e : .attempt a = y
    · exact (n a).1 e
    · rw [same _ e, ((n a).2 e).1, ((n a).2 e).2]; exact h.nonces a (ha.resolve_left e)
  · by_cases e : .kit κ = y
    · exact (k κ).1 e
    · rw [same _ e, ((k κ).2 e).1, ((k κ).2 e).2]; exact h.kits κ (hκ.resolve_left e)
theorem read_nonce (h : Holds key d V T W K) {a : Name} (m : .attempt a ∈ d.made) (f : Vault p → Reader α) :
    lawWith (ro Cell.law) (readNonce key a W >>= f) K = lawWith (ro Cell.law) (f { W with nonces := update W.nonces a (V.nonces a) }) K := by
  rw [readNonce, bind_map_left, run_drawn (c := (false, .attempt a)) (h.drawn _ m), ← h.nonces a m]
theorem read_kit (h : Holds key d V T W K) {κ : Name} (m : .kit κ ∈ d.made) (n) (f : Vault p → Reader α) :
    lawWith (ro Cell.law) (readKit κ { W with nonces := n } >>= f) K =
      lawWith (ro Cell.law) (f { W with nonces := n, kits := update W.kits κ (V.kits κ) }) K := by
  rw [readKit, bind_map_left, run_drawn (c := (false, .kit κ)) (h.drawn _ m), ← h.kits κ m]
/-- Uniform draws along a bijection. -/
theorem both_equiv {G : Type} [Fintype G] [Nonempty G] (e : G ≃ G) {Rel : α → β → Prop} {f : G → PMF α} {g : G → PMF β}
    (h : ∀ r, Both Rel (f r) (g (e r))) : Both Rel ((unif G).bind f) ((unif G).bind g) := by
  have := both_binds (unif G) h
  rwa [show (unif G).bind (fun r => g (e r)) = ((unif G).map e).bind g from (PMF.bind_map ..).symm, unif_map_equiv] at this
theorem seq_eq (μ : PMF α) (f : α → PMF β) : μ >>= f = μ.bind f := rfl
theorem pure_eq (a : α) : (pure a : PMF α) = PMF.pure a := rfl

theorem answer_both (x : Ask p) (a : d.Allows (.low (.inr x))) (h : Holds key d V T W K) :
    Both (fun r r' => r.1 = r'.1.1 ∧ Holds key (d.note (.low (.inr x))) r.2 T r'.1.2 r'.2) (Vault.answer key x V)
      (lawWith (ro Cell.law) (answer key true x W) K) := by
  have used (u) : Holds key { d with used := u } V T W K := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
  cases x with
  | key =>
    simp only [answer, lawWith_sample, Vault.answer, pure_eq, PMF.pure_map]
    exact Both.pure ⟨rfl, h⟩
  | complete l =>
    simp only [answer, lawWith_sample, Vault.answer, pure_eq, PMF.pure_map]
    exact Both.pure ⟨by rw [h.coins], h⟩
  | coin n =>
    simp only [answer, lawWith_sample, Vault.answer, pure_eq, seq_eq, PMF.map_bind, PMF.pure_map]
    exact both_binds _ fun κ => Both.pure ⟨trivial, h.1, by rw [h.coins], h.3, h.4, fun y m => (h.5 y m).trans (by cases y <;> rfl), h.6, h.7⟩
  | plus κ l i =>
    simp only [answer, lawWith_sample, Vault.answer, PMF.monad_map_eq_map, PMF.map_comp, h.shifts]
    exact Both.maps _ fun r => ⟨rfl, h.1, h.2, rfl, h.4, fun y m => (h.5 y m).trans (by cases y <;> rfl), h.6, h.7⟩
  | nonce b known =>
    rw [answer, early, if_pos rfl, run_fresh (c := (false, .attempt b)) (h.fresh _ a)]
    simp only [lawWith_map, lawWith_sample, PMF.map_comp, Vault.answer, Hidden.law, seq_eq, pure_eq, PMF.bind_bind, PMF.pure_bind]
    refine both_binds _ fun x => ?_
    rw [PMF.bind_comm]
    refine both_binds _ fun μ => both_equiv (Equiv.subLeft ((fun i => (product x key.2 i : Short)) - ∑ U, known U)) fun r => Both.pure ⟨rfl, ?_⟩
    have := h.make (y := .attempt b) (V' := { V with nonces := update V.nonces b ⟨⟨known, (fun i => (product x key.2 i : Short)) - ∑ U, known U - r⟩, x, r, μ⟩ })
      (W' := { W with nonces := update W.nonces b ⟨⟨known, (fun i => (product x key.2 i : Short)) - ∑ U, known U - r⟩, 0, 0, 0⟩ }) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun c => ⟨fun e => by cases e; simp [hidden, fillNonce], fun e => ⟨update_of_ne (fun q => e (by rw [q])) .., update_of_ne (fun q => e (by rw [q])) ..⟩⟩)
      fun κ => ⟨nofun, fun _ => ⟨rfl, rfl⟩⟩
    simp only [hidden, update_self] at this; exact this
  | kit κ known =>
    rw [answer, early, if_pos rfl, run_fresh (c := (false, .kit κ)) (h.fresh _ a)]
    simp only [lawWith_sample_seq, lawWith_pure, Vault.answer, Hidden.law, seq_eq, pure_eq, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    refine both_binds _ fun y => ?_
    rw [PMF.bind_comm]
    refine both_binds _ fun E => both_binds _ fun υ => both_equiv (Equiv.subRight ((E.1 : Dial) + scaledSum (fun U => (known U, υ U)) y)) fun o => ?_
    rw [Equiv.subRight_apply, ← sub_sub]
    refine Both.pure ⟨rfl, ?_⟩
    have := h.make (y := .kit κ) (V' := { V with kits := update V.kits κ ⟨⟨fun U => (known U, υ U), o - E.1 - scaledSum (fun U => (known U, υ U)) y⟩, y, E⟩ })
      (W' := { W with kits := update W.kits κ ⟨⟨fun U => (known U, υ U), o - E.1 - scaledSum (fun U => (known U, υ U)) y⟩, 0, 0⟩ }) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun c => ⟨nofun, fun _ => ⟨rfl, rfl⟩⟩)
      fun c => ⟨fun e => by cases e; simp [hidden, fillKit], fun e => ⟨update_of_ne (fun q => e (by rw [q])) .., update_of_ne (fun q => e (by rw [q])) ..⟩⟩
    simp only [hidden, update_self] at this; exact this
  | commit b C s =>
    rw [answer, read_nonce h a.1]
    simp only [lawWith_map, lawWith_sample, Vault.answer, update_self, seq_eq, pure_eq, PMF.map_bind, PMF.pure_map]
    exact both_binds _ fun y => Both.pure ⟨rfl, used _⟩
  | mask b κ c =>
    rw [answer, read_nonce h a.1.1, read_kit h a.2.1]
    simp only [lawWith_map, lawWith_sample, Vault.answer, update_self, pure_eq, PMF.pure_map]
    exact Both.pure ⟨rfl, used _⟩
  | verdict b κ c D =>
    rw [answer, read_nonce h a.1.1, read_kit h a.2.1]
    simp only [lawWith_map, lawWith_sample, Vault.answer, update_self, pure_eq, PMF.pure_map]
    exact Both.pure ⟨rfl, used _⟩
/-- A read of the table apart is a read of its cell. -/
theorem read_apart (h : Holds key d V T W K) (y : Item) : Both (fun r r' => r.1 = r'.1 ∧ Holds key d V r.2 W r'.2) (ro Hidden.law y T)
    (lawWith (ro Cell.law) (cell (true, y)) K) := by
  rw [cell, lawWith_call]
  rcases t : T y with _ | v
  · rw [ro_none _ t, ro_none _ ((h.apart y).symm.trans t)]
    refine Both.maps (Hidden.law y) fun v => ⟨rfl, fun z => ?_, h.2, h.3, fun z m => ?_, fun z m => ?_, h.6, h.7⟩
    · by_cases e : z = y
      · subst e; simp
      · exact (update_of_ne e ..).trans ((h.apart z).trans (by simp [e]))
    · exact (by simp : _ = K (false, z)).trans (h.fresh z m)
    · exact (by simp : _ = K (false, z)).trans (h.drawn z m)
  · rw [ro_some _ t, ro_some _ ((h.apart y).symm.trans t)]; exact Both.pure ⟨rfl, h⟩

theorem eager : Eager := fun p key b E e => by
  let Rel (d : Log) (s : (Vault p × Hashes) × Tab Hidden) (t : (Vault p × Hashes) × Tab Cell.Val) := s.1.2 = t.1.2 ∧ Holds key d s.1.1 s.2 t.1.1 t.2
  have step (x : Op p) (d s t) (a : d.Allows x) (h : Rel d s t) :
      Both (fun r r' => r.1 = r'.1 ∧ Rel (d.note x) r.2 r'.2) (real key b x s) (cells key true b x t) := by
    obtain ⟨⟨V, H⟩, T⟩ := s; obtain ⟨⟨W, _⟩, K⟩ := t; obtain ⟨rfl, h⟩ := h
    rcases x with (z | x) | y | y
    · simp only [real, below, under, onCells, lawWith_map, lawWith_sample, PMF.map_comp]
      exact Both.maps _ fun r => ⟨rfl, rfl, h⟩
    · simp only [real, below, under, onCells, lawWith_map, PMF.map_comp]
      exact Both.map ((answer_both x a h).mono fun r r' c => ⟨c.1, rfl, c.2⟩)
    · have shown {T K} (h : Holds key d V T W K) : Holds key (d.note (.reveal y : Op p)) V T W K := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
      simp only [real, under, onCells, lawWith_map, PMF.map_comp]
      cases b
      · rw [cell, lawWith_call, ro_some _ (h.drawn y a.1), PMF.pure_map]; exact Both.pure ⟨rfl, rfl, shown h⟩
      · exact Both.map ((read_apart h y).mono fun r r' c => ⟨c.1, rfl, shown c.2⟩)
    · cases b
      · exact (congrArg (Both _ _) (PMF.pure_map ..)).mpr (Both.pure ⟨rfl, rfl, h⟩)
      · simp only [real, under, onCells, early, Bool.and_self, if_true, bind_pure_comp, lawWith_map, PMF.map_comp]
        exact Both.map ((read_apart h y).mono fun r r' c => ⟨trivial, rfl, c.2⟩)
  have start : Rel {} (({}, fun _ => none), fun _ => none) (({}, fun _ => none), fun _ => none) :=
    ⟨rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl, nofun, nofun, nofun⟩
  exact le_antisymm (Ruled.run (fun x d s t a h => (step x d s t a h).1) e start)
    (Ruled.run (Rel := fun d t s => Rel d s t) (fun x d t s a h => (step x d s t a h).2.mono (fun _ _ c => ⟨c.1.symm, c.2⟩) le_rfl le_rfl) e start)

end RobustTables.Bare
