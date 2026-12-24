import Gyre.Party.Statement.Wide
import Gyre.Party.Witness.Honest
import Gyre.Party.Witness.HonestKept
/-! # Witness: moves of the forgery game under which four honest parties store shares of a key -/
noncomputable section
namespace Gyre.Party.Witness
open Common Classical
variable (H : Bytes → Out) (E : Rho → Mat) {Ends : Rho → Prop}

/-- The states of the game that some moves reach with a chance above zero. -/
inductive Reach (p : Engine.Setup) (κ : Fixed) (g : Table) (M : Machine) (ids links : Fin p.N → Seed) : State M → Prop
  | start : Reach p κ g M ids links ⟨[], none, [], [], []⟩
  | move {s} (x : Move) (y : x.Reply × State M) : Reach p κ g M ids links s →
      y ∈ (Env.closed.law (answer p κ g M ids links x s)).support → Reach p κ g M ids links y.2
theorem mem_pure {β : Type} (y : β) : y ∈ (Env.closed.law (pure y : Prog Empty (fun _ => Unit) β)).support := by
  show y ∈ (Env.closed.law (.ret y)).support
  simp [Env.law, Env.closed, Env.fixed, lawWith, PMF.pure_map]
theorem mem_sample {β : Type} (f : Seed → β) (v : Seed) :
    f v ∈ (Env.closed.law (f <$> sample (unif Seed) : Prog Empty (fun _ => Unit) β)).support := by
  show f v ∈ (Env.closed.law (.draw (unif Seed) fun b => .ret (f b))).support
  simp only [Env.law, Env.closed, Env.fixed, lawWith, PMF.pure_bind, PMF.support_map, PMF.support_bind, PMF.support_pure]
  exact ⟨(f v, ()), by simp only [Set.mem_iUnion]; exact ⟨v, by simp, rfl⟩, rfl⟩
theorem mem_of_eq {β : Type} (f : Seed → β) (v : Seed) {y : β} (e : f v = y) :
    y ∈ (Env.closed.law (f <$> sample (unif Seed) : Prog Empty (fun _ => Unit) β)).support := e ▸ mem_sample f v

variable (τ : ℕ → Fq)
abbrev toyMachine (Ends : Rho → Prop) (w : Bool) : Machine := { machine (world τ) H E Ends w with σ := Member, Held := Share }
abbrev Played (Ends : Rho → Prop) (w : Bool) (s : State (toyMachine H E τ Ends w)) : Prop := Reach (setupW w) toy (table τ) _ seeds seeds s
variable {H E τ} {w : Bool}
theorem honest {i : ℕ} (h : i ∈ upTo 4) : Honest (setupW w) i :=
  have := mem_upTo.1 h; ⟨⟨i - 1, by show _ < 4; omega⟩, Finset.notMem_empty _, by show i = i - 1 + 1; omega⟩
/-- The member `x` has ended, with the share that it shows on the disk of party `i`, or it is the party's process and has stored nothing. -/
def Holds (s : State (toyMachine H E τ Ends w)) (i : ℕ) (x : Member) : Prop := (Over x ∧ ∀ a ∈ x.stored, (i, a.1) ∈ s.disk) ∨
  (s.procs[i - 1]? = some (i, .keygen, x) ∧ x.stored = none ∧ s.disk.find? (·.1 = i) = none)
theorem identity_of {p p' : Engine.Setup} {κ : Fixed} {ids : Fin p.N → Seed} {ids' : Fin p'.N → Seed} {i : ℕ}
    (e : List.ofFn (Circuit.nth ids (i - 1)) = List.ofFn (Circuit.nth ids' (i - 1))) (f : Bytes) :
    identity p κ ids i f = identity p' κ ids' i f := by simp only [identity, e]
theorem identity_eq (w : Bool) (i : ℕ) : identity (setupW w) toy seeds i [] = me i :=
  identity_of (p := setupW w) (p' := setup) (ids := seeds) (ids' := seeds) rfl []
theorem deliver_one {s} (hs : Played H E τ Ends w s) {i x} (hi : 1 ≤ i) (h : Holds s i x) {b : Bytes} (short : b.length < 2 ^ 62) :
    ∃ s', Played H E τ Ends w s' ∧ Holds s' i (Member.step (world τ) H E Ends { x with stored := none } (some (me i)) b).2 ∧ ∀ j y, 1 ≤ j → j ≠ i → Holds s j y → Holds s' j y := by
  rcases h with h | ⟨h1, h2, h3⟩
  · have k := (step_kept (O := world τ) (H := H) (E := E) (Ends := Ends) { x with stored := none } (some (me i)) b).2 h.1
    exact ⟨s, hs, .inl ⟨k.2, by rw [k.1]; nofun⟩, fun _ _ _ _ h => h⟩
  rw [show ({ x with stored := none } : Member) = x by rw [← h2]]
  have k := (step_kept (O := world τ) (H := H) (E := E) (Ends := Ends) x (some (me i)) b).1 h2
  have long := short.not_ge
  generalize hy : x.step (world τ) H E Ends (some (me i)) b = y at k ⊢
  let s' : State (toyMachine H E τ Ends w) :=
    { s with procs := s.procs.set (i - 1) (i, .keygen, { y.2 with stored := none })
             disk := s.disk ++ y.2.stored.toList.map (i, ·.1) }
  have e : answer (setupW w) toy (table τ) _ seeds seeds (.deliver (i - 1) b) s = pure (y.2.stored.elim y.1 (pure ·.2), s') := by
    have e : (machine (world τ) H E Ends w).step x (identity (setupW w) toy seeds i []) b = y := by rw [identity_eq]; exact hy
    simp only [answer, if_neg long, h1, Option.elim_some, h3, s', e]; rfl
  refine ⟨s', .move (.deliver (i - 1) b) (_, s') hs (e ▸ mem_pure _), ?_, fun j z hj ne h => ?_⟩
  · cases st : y.2.stored with
    | some a => exact .inl ⟨k.resolve_left (by simp [st]), by simp [s', st]⟩
    | none =>
      refine .inr ⟨?_, st, by simpa [s', st] using h3⟩
      refine (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1).trans ?_
      rw [← st]
  · refine h.imp (fun ⟨o, h⟩ => ⟨o, fun a m => List.mem_append_left _ (h a m)⟩) fun ⟨g1, g2, g3⟩ => ⟨(List.getElem?_set_ne (by omega)).trans g1, g2, ?_⟩
    rw [List.find?_append, g3]
    cases y.2.stored <;> simp [ne.symm]
variable {dec assemble}
theorem play_round {s} (hs : Played H E τ Ends w s) {c : Lead} {xs} (h : ∀ i ∈ upTo 4, Holds s i (xs i)) :
    ∃ s', Played H E τ Ends w s' ∧ ∀ i ∈ upTo 4, Holds s' i ((round (world τ) H E Ends dec assemble me c xs).2.2 i) := by
  generalize hz : (round (world τ) H E Ends dec assemble me c xs).2.2 = zs
  have form (i) : zs i = xs i ∨ ∃ b : Bytes, b.length < 2 ^ 62 ∧
      zs i = (Member.step (world τ) H E Ends { xs i with stored := none } (some (me i)) b).2 := hz ▸ round_member me c xs i
  have all : ∀ n ≤ 4, ∃ s', Played H E τ Ends w s' ∧ ∀ i ∈ upTo 4, Holds s' i (if i ≤ n then zs i else xs i) := by
    intro n hn
    induction n with
    | zero => exact ⟨s, hs, fun i hi => by rw [if_neg (by have := mem_upTo.1 hi; omega)]; exact h i hi⟩
    | succ n ih =>
      obtain ⟨s', p, h'⟩ := ih (by omega)
      have own := h' (n + 1) (mem_upTo.2 ⟨by omega, hn⟩)
      rw [if_neg (by omega)] at own
      obtain ⟨s'', p', a, b⟩ : ∃ s'', Played H E τ Ends w s'' ∧ Holds s'' (n + 1) (zs (n + 1)) ∧
          ∀ j y, 1 ≤ j → j ≠ n + 1 → Holds s' j y → Holds s'' j y := by
        rcases form (n + 1) with e | ⟨b, l, e⟩ <;> rw [e]
        · exact ⟨s', p, own, fun _ _ _ _ h => h⟩
        · exact deliver_one p (by omega) own l
      refine ⟨s'', p', fun i hi => ?_⟩
      by_cases e : i = n + 1
      · rw [e, if_pos le_rfl]; exact a
      · rw [show (if i ≤ n + 1 then zs i else xs i) = if i ≤ n then zs i else xs i by split_ifs <;> first | rfl | omega]
        exact b i _ (mem_upTo.1 hi).1 e (h' i hi)
  obtain ⟨s', p, h'⟩ := all 4 le_rfl
  exact ⟨s', p, fun i hi => by have := h' i hi; rwa [if_pos (mem_upTo.1 hi).2] at this⟩
theorem play_drive (n : ℕ) : ∀ {s}, Played H E τ Ends w s → ∀ {c : Lead} {xs}, (∀ i ∈ upTo 4, Holds s i (xs i)) →
    ∃ s', Played H E τ Ends w s' ∧ ∀ i ∈ upTo 4, Holds s' i ((drive (world τ) H E Ends dec assemble me n c xs).2.2 i) := by
  induction n with
  | zero => exact fun hs _ _ h => ⟨_, hs, h⟩
  | succ n ih =>
    intro s hs c xs h
    obtain ⟨s', p, h'⟩ := play_round (dec := dec) (assemble := assemble) (c := c) hs h
    rw [drive]
    split
    · next e => rw [e] at h'; exact ih p h'
    · exact ⟨s', p, h'⟩
theorem play_links (n : ℕ) (hn : n ≤ 4) : Played H E τ Ends w ⟨(upTo n).reverse, none, [], [], []⟩ := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    have m := mem_sample (fun v => ((pure (linkRecord (world τ) (identity (setupW w) toy seeds (n + 1) ((List.ofFn v).take 32)) (link (n + 1)) []) :
      Except Abort Bytes), (⟨(n + 1) :: (upTo n).reverse, none, [], [], []⟩ : State (toyMachine H E τ Ends w)))) 0
    rw [show (upTo (n + 1)).reverse = (n + 1) :: (upTo n).reverse by simp [upTo, List.range'_concat, add_comm]]
    refine .move (.link (n + 1) []) (pure (linkRecord (world τ) (identity (setupW w) toy seeds (n + 1) ((List.ofFn (0 : Seed)).take 32))
      (link (n + 1)) []), _) (ih (by omega)) ?_
    simp only [answer]
    rw [if_pos ⟨honest (mem_upTo.2 ⟨by omega, hn⟩), by simp [mem_upTo], by simp⟩]
    exact m
theorem play_joins {z : ℕ → Member × Bytes} (hz : ∀ i ∈ upTo 4, join (world τ) (me i) (keyTask w) i (link i) none (fresh i) = some (z i))
    (n : ℕ) (hn : n ≤ 4) :
    Played H E τ Ends w ⟨(upTo 4).reverse, some committee, (upTo n).map fun i => (i, .keygen, (z i).1), [], []⟩ := by
  induction n with
  | zero =>
    have ok : ∀ i, Honest (setupW w) i → i ∈ (upTo 4).reverse ∧ committee.keys.getD (i - 1) [] = (identity (setupW w) toy seeds i []).vk :=
      fun i ⟨j, _, e⟩ => have hi : i ∈ upTo 4 := mem_upTo.2 (by have : j.val < 4 := j.2; omega)
        ⟨List.mem_reverse.2 hi, by rw [identity_eq]; exact ((committed τ rfl (key_valid τ)).keys i hi).1⟩
    refine .move (.record committee) (pure [], _) (play_links 4 le_rfl) ?_
    simp only [answer]
    rw [if_pos ⟨trivial, rfl, rfl, rfl, List.length_replicate .., ⟨List.length_replicate, List.length_replicate⟩, ok⟩]
    exact mem_pure _
  | succ n ih =>
    have hi : n + 1 ∈ upTo 4 := mem_upTo.2 ⟨by omega, hn⟩
    refine .move (.join (n + 1) .keygen) (pure (z (n + 1)).2, _) (ih (by omega)) ?_
    simp only [answer]
    rw [if_pos ⟨honest hi, by simp [upTo, setupW]; omega⟩]
    have e : (machine (world τ) H E Ends w).join (identity (setupW w) toy seeds (n + 1) []) committee .keygen (n + 1)
      (List.ofFn (Circuit.nth seeds (n + 1 - 1))) none (List.ofFn (0 : Seed)) = some (z (n + 1)) := by
      rw [identity_eq]; exact hz _ hi
    rw [show upTo (n + 1) = upTo n ++ [n + 1] by simp [upTo, List.range'_concat, add_comm], List.map_append]
    refine mem_of_eq _ 0 ?_
    simp only [List.find?_nil, Option.map_none]
    erw [e]; rfl
variable (H E)
theorem coded_short : Bridge.CodedFor false (setupW false) := ⟨fun _ => rfl, fun _ _ => rfl, fun B hB m lo _ => by
  have lo : 3 ≤ m := lo
  refine ⟨show (2944 + 11544) ⌈/⌉ (3 - 1) ≤ 2 ^ 23 by decide, ?_⟩
  show (2944 + B * 137077) ⌈/⌉ (m - 1) ≤ 2 ^ 23
  rw [ceilDiv_le_iff_le_mul (by omega)]
  have : 2 * 2 ^ 23 ≤ (m - 1) * 2 ^ 23 := Nat.mul_le_mul_right _ (by omega)
  omega⟩
theorem coded_wide : Bridge.CodedFor true (setupW true) := ⟨fun _ => rfl, fun _ _ => rfl, fun B hB m lo _ => by
  have lo : 3 ≤ m := lo
  refine ⟨show (2944 + 11544) ⌈/⌉ (3 - 1) ≤ 2 ^ 23 by decide, ?_⟩
  show (2944 + B * 155759) ⌈/⌉ (m - 1) ≤ 2 ^ 23
  rw [ceilDiv_le_iff_le_mul (by omega)]
  have : 2 * 2 ^ 23 ≤ (m - 1) * 2 ^ 23 := Nat.mul_le_mul_right _ (by omega)
  omega⟩
theorem ok (w : Bool) : (setupW w).Ok := ⟨show 4 ≤ 128 by decide, show 2 * 1 + 1 ≤ 3 by decide, show 3 ≤ 4 by decide,
  show (∅ : Finset (Fin 4)).card ≤ 1 by decide⟩
theorem coded (w : Bool := false) : Bridge.CodedFor w (setupW w) := by cases w; exacts [coded_short, coded_wide]
theorem sizes : Bridge.Sizes toy := ⟨fun _ => ⟨by simp only [toy, zeros, List.length_append, List.length_replicate, List.length_ofFn], trivial⟩,
  fun _ _ _ _ => ⟨_, rfl, List.length_replicate, List.length_replicate⟩, fun _ _ _ _ => ⟨_, rfl, List.length_replicate⟩,
  fun _ => List.length_replicate, fun _ _ _ _ => List.length_replicate⟩
/-- In the game on the specification, with four honest parties of which three must approve, some moves lead to a state in which
each party has stored its share of one sharing. The setup and the primitives meet the premises of the claim on bytes for that width. -/
theorem game_stores (hE : ∀ rho, Ends rho) (w : Bool := false) : ∃ (p : Engine.Setup) (κ : Fixed) (g : Table) (ids links : Fin p.N → Seed),
    (p.Ok ∧ Bridge.CodedFor w p ∧ 2 ≤ p.T ∧ p.rows ≤ 2 ^ 24 ∧ Bridge.Sizes κ) ∧ (p.N = 4 ∧ p.C = ∅) ∧
    ∃ s, Reach p κ g (machine (oracles κ g) H E Ends w) ids links s ∧
      ∃ k : Sharing, Made E k ∧ ∀ i ∈ [1, 2, 3, 4], ∃ h : Share, (i, h) ∈ s.disk ∧ h.sharing = k ∧ h.party = i := by
  obtain ⟨c, xs, n, s, rs, st, ⟨-, good⟩, h⟩ := key_run H E (fun _ _ _ _ => none) hE w
  haveI : Nonempty (Member × Bytes) := ⟨(xs 0, [])⟩
  choose! z hz ez using fun i (hi : i ∈ upTo 4) => start_member st hi
  obtain ⟨s', p, h'⟩ := play_drive (dec := decoder) (assemble := fun _ _ _ _ => none) n (play_joins (H := H) (E := E) (w := w) hz 4 le_rfl) (c := c)
    (xs := xs) fun i hi => .inr ⟨by
      have := mem_upTo.1 hi
      simp only [upTo, List.getElem?_map, List.getElem?_range' (show i - 1 < 4 by omega), Option.map_some]
      rw [show 1 + 1 * (i - 1) = i by omega, ez i hi], by
      have := hz i hi
      simp only [join] at this
      split_ifs at this
      rw [ez i hi, ← Option.some.inj this], rfl⟩
  refine ⟨setupW w, toy, _, seeds, seeds, ⟨ok w, coded w, show 2 ≤ 3 by decide, show 2 ^ 23 ≤ 2 ^ 24 by decide, sizes⟩, ⟨rfl, rfl⟩, s', p, s, good, fun i hi => ?_⟩
  obtain ⟨y, hy, e⟩ := h i hi
  exact ⟨_, ((h' i hi).resolve_right fun ⟨_, no, _⟩ => by rw [no] at hy; cases hy).2 y hy, e⟩
end Gyre.Party.Witness
