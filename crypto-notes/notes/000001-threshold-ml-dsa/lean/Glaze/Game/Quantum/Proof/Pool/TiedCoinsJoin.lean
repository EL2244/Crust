import Glaze.Game.Quantum.Proof.Pool.TiedCoins
/-! # The first step of a pool on both sides -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (Stays coin sec toss oracle mid pooling completing)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}
variable {u u' : Up Γ} {co co' : CoinSt Γ} {b b' : Bureau Γ} {c : Clerk Γ} {T : Tab (Ora₂.Ans (Γ := Γ))} {S : Finset (Party Γ.ρ)} {B : ℕ}
theorem signed_split {M : Type} [AddCommGroup M] {f f' f'' : Party Γ.ρ → M} (e : ∀ l ∈ S.erase i, f l = f' l + f'' l) :
    signed S i f = signed S i f' + signed S i f'' := by
  simp only [signed, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  rw [e l hl]; split_ifs <;> abel
/-- The pads that a member shares with cheaters, read from `f`. -/
def sharedPads (C : Finset (Party Γ.ρ)) (K : Party Γ.ρ → Party Γ.ρ → B32) (f : (z : Ora₂ Γ) → z.Ans) (id : B32) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ)
    (n : ℕ) (l : Party Γ.ρ) : Coin := if l ∈ S.erase i then (if l ∈ C then f (.pads (pairKey K i l) id (min i l) (max i l) n) else 0) else 0
/-- The seat after a join. -/
def joined (C : Finset (Party Γ.ρ)) (K : Party Γ.ρ → Party Γ.ρ → B32) (f : (z : Ora₂ Γ) → z.Ans) (id : B32) (S : Finset (Party Γ.ρ)) (B : ℕ)
    (i : Party Γ.ρ) : Seat Γ :=
  { set := S, size := B * Γ.ρ.K, coins := 0, known n := if n < B * Γ.ρ.K then signed S i (sharedPads C K f id S i n) else 0 }
theorem Core.join (a : Core g C K k (u, co, b) c (u', co', T)) (hi : i ∉ C) {p} (e : co.coins id = some p) (set : p.set = S) (blocks : p.blocks = B)
    (mem : i ∈ S) (new : i ∉ p.taken) (v) : u.seats i id = none ∧ c.chair i id = none ∧
    Core g C K k ({ u.sit i id (joined C K g.mine id S B i) with joins := (id, B) :: u.joins },
        { co with coins := update co.coins id (some (took p i v)) }, b) c
      ({ u'.sit i id (joined C K (fun z => g.extra (.pub z)) id S B i) with joins := (id, B) :: u'.joins },
        { co' with coins := update co'.coins id (some (moved g C K id (took p i v))) }, T) := by
  obtain ⟨none₁, -, none₂, none₃⟩ : u.seats i id = none ∧ u'.seats i id = none ∧ c.chair i id = none ∧ co.lam (id, i) = none :=
    (a.seats i id).resolve_right fun ⟨_, _, _, _, x⟩ => by
      obtain ⟨q, y, -, -, z, -⟩ := x.coins
      exact new (Option.some.inj (e.symm.trans y) ▸ z)
  have a' := a.take (i := i) e v
  have old {j id' p₀} (x : (u.sit i id (joined C K g.mine id S B i)).seats j id' = some p₀) : u.seats j id' = some p₀ ∨ p₀.step = 0 := by
    by_cases y : j = i ∧ id' = id
    · obtain ⟨rfl, rfl⟩ := y
      rw [seats_sit] at x; obtain rfl := Option.some.inj x; exact .inr rfl
    · exact .inl ((seats_sit_ne u _ y).symm.trans x)
  refine ⟨none₁, none₂, a'.next i id .refl (fun j id' x => ⟨seats_sit_ne _ _ x, seats_sit_ne _ _ x, rfl, rfl⟩) (.inr ⟨_, _, seats_sit .., seats_sit .., ?_⟩)
    a.board (congrArg (List.cons _) a.joins) a.tr a.tr' a'.coins a'.lam a'.fit a.lists a.keys a.key a.pair a.marks a'.pages,
    fun j id' p₀ x => (old x).elim (a.tossed j id' p₀) fun y z => by omega, fun j id' p₀ x => (old x).elim (a.checked j id' p₀) fun y z => by omega⟩
  refine ⟨hi, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ⟨took p i v, update_self .., set, blocks ▸ rfl, mem_insert_self .., mem, nofun⟩,
    fun n => ?_, fun _ => none₃, fun _ => none₂, nofun, nofun, nofun, nofun, nofun, nofun⟩
  show (if n < B * Γ.ρ.K then _ else 0) = (if n < B * Γ.ρ.K then _ else 0) + surplus g C K id S (B * Γ.ρ.K) i n
  rw [surplus]
  by_cases h : n < B * Γ.ρ.K
  · rw [if_pos h, if_pos h, if_pos (And.intro h (mem_sdiff.2 ⟨mem, hi⟩))]
    refine signed_split fun l hl => ?_
    simp only [sharedPads, if_pos hl, mem_inter, mem_of_mem_erase hl, true_and]
    split_ifs
    · rw [pairKey_comm l i]; exact (add_sub_cancel (G := Coin) _ _).symm
    · exact (add_zero _).symm
  · simp [h]
/-- The clerk after the reply to a first step. -/
def noteJoin (c : Clerk Γ) (i : Party Γ.ρ) (id : B32) (S : Finset (Party Γ.ρ)) (B : ℕ) : Said₂ Γ → Clerk Γ
  | .line own => { c with made := update (update c.made (0, id, i) (some own.2.1)) (1, id, i) (some own.2.2) }.sit i id
      { set := S, size := min (B * Γ.ρ.K) (2 ^ 16), step := 1, own }
  | _ => c
theorem note_join (y) : c.note (V := V) C i (.pool1 id S B) y = pure (y, noteJoin c i id S B y) := by cases y <;> rfl
theorem Core.unmade (a : Core g C K k (u, co, b) c (u', co', T)) (e : c.chair i id = none) (kind) : c.made (kind, id, i) = none := by
  by_contra x
  obtain ⟨v, x⟩ := Option.ne_none_iff_exists'.1 x
  obtain ⟨q, y, -⟩ := (a.marks.made _ v x).2.2.2
  simp [e] at y
theorem Core.enter (a : Core g C K k (u, co, b) c (u', co', T)) {p p'} (x : u.seats i id = some p) (x' : u'.seats i id = some p') (zero : p.step = 0)
    (set : p.set = S) (size : p.size = B * Γ.ρ.K) (blank : p.lines = 0 ∧ p.seed = 0 ∧ p.links = 0 ∧ p.commits = 0) (root e z cl cl')
    (v₀ v₁) (e₀ : v₀ = g.tab ((0, id, i), 0, g.salt (0, id, i))) (e₁ : v₁ = g.tab ((1, id, i), 0, g.salt (1, id, i)))
    (fine : ¬ ((b.fixed (0, id, i) 0 v₀).fixed (1, id, i) 0 v₁).bad) :
    Core g C K k ({ u.sit i id { p with step := 1, own := (root, v₀, v₁), entries := e } with board := z, clash := cl }, co,
        (b.fixed (0, id, i) 0 v₀).fixed (1, id, i) 0 v₁) (noteJoin c i id S B (.line (root, v₀, v₁)))
      ({ u'.sit i id { p' with step := 1, own := (root, v₀, v₁), entries := e } with board := z, clash := cl' }, co', T) := by
  obtain ⟨_, y, s⟩ := a.seat x
  obtain rfl := Option.some.inj (x'.symm.trans y)
  have none := a.unmade (s.empty zero)
  let q : Chair Γ := { set := S, size := min (B * Γ.ρ.K) (2 ^ 16), step := 1, own := (root, v₀, v₁) }
  have m₀ : Marks g C (Owner (c.sit i id q)) (c.sit i id q) b.value b.listed :=
    (a.marks.sit fun h => (h (none 2)).elim).owners (Owner.sit fun q₀ h => by simp [s.empty zero] at h)
  have n₁ : update c.made (0, id, i) (some v₀) (1, id, i) = Option.none := (update_of_ne (by simp) ..).trans (none 1)
  have m₁ := m₀.make (h := (0, id, i)) (x := 0) (cm := v₀) (none 0) (fun h => fine (.inl (.inr h))) s.honest (by simpa [shiftOf] using e₀) (fun _ => rfl)
    ⟨q, chair_sit .., nofun⟩
  have m₂ := m₁.make (h := (1, id, i)) (x := 0) (cm := v₁) n₁ (fun h => fine (.inr h)) s.honest (by simpa [shiftOf] using e₁) (fun _ => rfl)
    ⟨q, chair_sit .., nofun⟩
  have later : Later c b.value co (noteJoin c i id S B (.line (root, v₀, v₁))) (update (update b.value (0, id, i) 0) (1, id, i) 0) co :=
    ((Later.sit (q := q) fun h => (h (none 2)).elim).trans (Later.make (h := (0, id, i)) (none 0))).trans (Later.make (h := (1, id, i)) n₁)
  have old {j id' p₀} (x : (u.sit i id { p with step := 1, own := (root, v₀, v₁), entries := e }).seats j id' = some p₀) :
      u.seats j id' = some p₀ ∨ p₀.step = 1 := by
    by_cases y : j = i ∧ id' = id
    · obtain ⟨rfl, rfl⟩ := y
      rw [seats_sit] at x; obtain rfl := Option.some.inj x; exact .inr rfl
    · exact .inl ((seats_sit_ne u _ y).symm.trans x)
  refine ⟨a.next i id later (fun j id' x => ⟨seats_sit_ne _ _ x, seats_sit_ne _ _ x, chair_sit_ne _ _ x, rfl⟩) (.inr ⟨_, _, seats_sit .., seats_sit .., ?_⟩)
    rfl a.joins a.tr a.tr' a.coins a.lam a.fit ?_ a.keys a.key a.pair m₂ (a.pages.later later a.marks m₂ rfl),
    fun j id' p₀ x => (old x).elim (fun y => a.tossed' later m₂ y fun _ => rfl) fun y z => by omega,
    fun j id' p₀ x => (old x).elim (fun y => a.checked' later m₂ y fun _ => rfl) fun y z => by omega⟩
  · obtain ⟨r, r₁, -, r₂, -⟩ := _root_.id s.coins
    have small : B * Γ.ρ.K < 2 ^ 16 := size ▸ r₂ ▸ (a.fit id r r₁).2.2
    exact ⟨s.honest, s.set, s.size, rfl, rfl, s.seed, s.lam, s.links, s.trip, rfl, s.commit, s.root, s.coins, s.known, fun _ => s.free (by omega), nofun,
      fun _ => ⟨q, chair_sit .., set.symm, (min_eq_left small.le).trans size.symm, rfl, rfl, blank.1.symm, blank.2.1.symm, blank.2.2.1.symm, blank.2.2.2.symm,
        nofun, fun _ => rfl⟩,
      fun _ => ⟨by simp [noteJoin, Clerk.sit], by simp [noteJoin, Clerk.sit]⟩, nofun, nofun, nofun, nofun⟩
  · exact congrArg (fun L : Lists Γ => { L with made := update (update L.made (0, id, i) (some v₀)) (1, id, i) (some v₁) }) a.lists
theorem law_askL (sent x) (hi : i ∉ C) (s : Under Γ) : lawWith (topL g C D Qa Qr) (mid (.ask i sent x)) (s, d, ()) =
    (lawWith (lowL g C D 0) (Hybrid.asking C Qa Qr i sent x s.1) (s.2.1, s.2.2, d, ())).map fun r => (r.1.1, (r.1.2, r.2.1, r.2.2.1), r.2.2.2) := by
  rw [law_plainL fun _ => rfl, upper, if_pos hi]
theorem law_askR (sent x) (hi : i ∉ C) (t : Over Γ) : lawWith (topR g C K Qa Qr) (mid (.ask i sent x)) (t, ()) =
    (lawWith (lowR g C K) (Hybrid.asking C Qa Qr i sent x t.1) (t.2.1, t.2.2, ())).map fun r => (r.1.1, (r.1.2, r.2.1, r.2.2.1), ()) := by
  rw [law_midR, upper, if_pos hi]
/-- The call to join. -/
theorem join_both {s : Under Γ} {t : Over Γ} (a : Core g C K k s c t) (hi : i ∉ C) (sent) :
    Until (·.2.1.2.2.bad) (fun r r' => r.1 = r'.1 ∧ r.2.2 = (d, ()) ∧ Core g C K k r.2.1 c r'.2.1 ∧ (r.1 = false → r.2.1.1.seats = s.1.seats) ∧
        (r.1 = true → s.1.seats i id = none ∧ r.2.1.1.seats = (s.1.sit i id (joined C K g.mine id S B i)).seats))
      (lawWith (topL g C D Qa Qr) (mid (.ask i sent (.join id S B))) (s, d, ())) (lawWith (topR g C K Qa Qr) (mid (.ask i sent (.join id S B))) (t, ())) := by
  obtain ⟨u, co, b⟩ := s; obtain ⟨u', co', T⟩ := t
  rw [law_askL _ _ hi, law_askR _ _ hi]
  refine .map ?_
  simp only [Hybrid.asking, show u'.joins = u.joins from a.joins]
  split_ifs
  swap; · exact .pure fun _ => ⟨rfl, rfl, a, fun _ => rfl, nofun⟩
  rw [lawWith_seq, lawWith_seq, law_takeL, law_takeR]
  rcases take_both (i := i) (id := id) a.coins a.fit S B with ⟨e, e'⟩ | ⟨p, μ, e, set, blocks, mem, new, x, x'⟩
  · rw [e, e', PMF.pure_map, PMF.pure_map, PMF.pure_bind, PMF.pure_bind]; exact .pure fun _ => ⟨rfl, rfl, a, fun _ => rfl, nofun⟩
  rw [x, x', PMF.map_comp, PMF.map_comp, PMF.bind_map, PMF.bind_map]
  refine .draw _ fun v _ => ?_
  have L : Gives (lowL g C D 0) (NearL { co with coins := update co.coins id (some (took p i v)) } b d) _ fun n : Fin (B * Γ.ρ.K) => sharedPads C K g.mine id S i n :=
    .each fun n => .members (f := fun l => if l ∈ C then Hybrid.keyed (.known id i l n) else (fun _ => 0) <$> coin (.touch i id l n)) fun l hl => by
      split_ifs with y
      · exact gives_knownL a.keys (a.lists ▸ a.pages.pads) (ne_of_mem_erase hl).symm y id n
      · exact (gives_coinL ((gives_padL (ne_of_mem_erase hl).symm ⟨hi, y⟩ id n).map _)).map _
  have R : Gives (lowR g C K) (· = ({ co' with coins := update co'.coins id (some (moved g C K id (took p i v))) }, T, ())) _
      fun n : Fin (B * Γ.ρ.K) => sharedPads C K (fun z => g.extra (.pub z)) id S i n :=
    .each fun n => .members (f := fun l => if l ∈ C then Hybrid.keyed (.known id i l n) else (fun _ => 0) <$> coin (.touch i id l n)) fun l hl => by
      split_ifs with y
      · exact gives_knownR (ne_of_mem_erase hl).symm y id n
      · exact (gives_coinR ((gives_padR (ne_of_mem_erase hl).symm ⟨hi, y⟩ id n).map _)).map _
  obtain ⟨⟨_, b', _⟩, ⟨rfl, m, rfl⟩, l⟩ := L.then' NearL.refl
  simp only [comp_apply, Option.map_some]
  rw [l, R.then_eq]
  obtain ⟨n₁, -, j⟩ := a.join hi e set blocks mem new v
  refine .pure fun _ => ⟨rfl, rfl, ?_, nofun, fun _ => ⟨n₁, ?_⟩⟩
  · simpa only [joined, dite_eq_ite, show u'.joins = u.joins from a.joins] using j.kin m
  · simp only [joined, dite_eq_ite]
/-- The call to enter. -/
theorem enter_both {s : Under Γ} {t : Over Γ} (a : Core g C K k s c t) (hi : i ∉ C) (sent e) (x : s.1.seats i id = some (joined C K g.mine id S B i)) :
    Until (·.2.1.2.2.bad) (fun r r' => r.2.2 = (d, ()) ∧ ∃ own p', Core g C K k r.2.1 (noteJoin c i id S B (.line own)) r'.2.1 ∧
        r.2.1.1.seats = (s.1.sit i id { joined C K g.mine id S B i with step := 1, own, entries := e }).seats ∧
        r'.2.1.1.seats i id = some p' ∧ p'.own = own)
      (lawWith (topL g C D Qa Qr) (mid (.ask i sent (.enter id e))) (s, d, ())) (lawWith (topR g C K Qa Qr) (mid (.ask i sent (.enter id e))) (t, ())) := by
  obtain ⟨u, co, b⟩ := s; obtain ⟨u', co', T⟩ := t
  obtain ⟨p', x', s⟩ := a.seat x
  have none (kind) : b.made (kind, id, i) = none := a.lists ▸ a.unmade (s.empty rfl) kind
  rw [law_askL _ _ hi, law_askR _ _ hi]
  refine .map ?_
  simp only [Hybrid.asking, Ask.pool, show u.seats i id = _ from x, show u'.seats i id = _ from x', show u'.board = u.board from a.board]
  rw [if_pos (show (joined C K g.mine id S B i).step = 0 from rfl), if_pos (show p'.step = 0 from s.step), lawWith_sample_seq, lawWith_sample_seq]
  refine .draw _ fun r _ => ?_
  rw [lawWith_seq, law_makeL (none 0), PMF.pure_bind, lawWith_seq, law_makeL (h := (1, id, i)) (by simpa [Bureau.fixed] using none 1), PMF.pure_bind,
    (gives_makeR _ _).then_eq, (gives_makeR _ _).then_eq]
  simp only [sub_zero]
  exact .pure fun fine => ⟨rfl, _, _, a.enter x x' rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ _ _ _ _ _ _ _ rfl rfl fine, rfl, seats_sit .., rfl⟩
/-- The first step, written out. -/
theorem stepping_join (o : Hybrid.Own Γ) : Hybrid.stepping k i run (.inr (.pool1 id S B)) o =
    if o.1.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S then mid (.ask i (fun _ => none) (.join id S B)) >>= fun ok => if ok then
      sample (each (B * Γ.ρ.K) fun _ => listed (Γ.Δ.shape (Γ.Δ.rest o.2.key S i))) >>= fun v =>
        let e (n : ℕ) := if h : n < B * Γ.ρ.K then some (v ⟨n, h⟩) else none
        if ∀ n, ∀ y ∈ e n, y.1.Fits then mid (.ask i (fun _ => none) (.enter id fun n => (e n).map (·.1))) >>= fun _ =>
          (fun v => (.line (v.elim 0 (·.2)), { o.1 with pools := update o.1.pools id (some { set := S, blocks := B }) },
            { o.2 with listed := fun x => if x.1 = id then e x.2 else o.2.listed x })) <$> mid (.look i id)
        else pure (.inner .refused, o)
      else pure (.inner .refused, o)
    else pure (.inner .refused, o) := by
  simp only [Hybrid.stepping, Hybrid.within, control]
  split_ifs
  · rw [serve_seq, op, serve_call, Hybrid.operating, operate, via_bind, ask, via_call]
    swap; · nofun
    simp only [bind_map_left]
    erw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    refine congrArg (Prog.bind _) (funext fun ok => ?_)
    cases ok
    · simp
    · simp only [if_true, via_bind, via_sample]
      erw [LawfulMonad.bind_assoc]
      refine congrArg _ (funext fun v => ?_)
      split_ifs
      · simp [ask]
      · simp
  · simp
theorem Owed.more {o seats seats'} (a : Owed o seats c) {c' : Clerk Γ} (bl : c'.block = c.block) (e : (o i).1.pools id = none)
    (others : ∀ j id', ¬ (j = i ∧ id' = id) → seats' j id' = seats j id') : Owed o seats' c' := fun j id' P h => by
  rw [others j id' fun x => by simp [← x.1, ← x.2, h] at e, bl]; exact a j id' P h
theorem join_step {s : Under Γ} {t : Over Γ} {o} (a : Core g C K k s c t) (w : Owed o s.1.seats c) (hi : i ∉ C) :
    Until (·.2.1.2.2.bad) (fun r r' => r.1 = r'.1 ∧ r.2.2 = (d, ()) ∧ Core g C K k r.2.1 (noteJoin c i id S B r.1.1) r'.2.1 ∧
        Owed (update o i r.1.2) r.2.1.1.seats (noteJoin c i id S B r.1.1))
      (lawWith (topL g C D Qa Qr) (Hybrid.stepping k i run (.inr (.pool1 id S B)) (o i)) (s, d, ()))
      (lawWith (topR g C K Qa Qr) (Hybrid.stepping k i run (.inr (.pool1 id S B)) (o i)) (t, ())) := by
  rw [stepping_join]
  split_ifs with h
  swap; · exact .pure fun _ => ⟨rfl, rfl, a, w.self i⟩
  rw [lawWith_seq, lawWith_seq]
  refine (join_both a hi _).bind (fun r e => lawWith_inv stays_top _ e) ?_
  rintro ⟨ok, s₁, _⟩ ⟨_, t₁, _⟩ - ⟨rfl, rfl, a₁, no, yes⟩
  cases ok
  · exact .pure fun _ => ⟨rfl, rfl, a₁, (no rfl ▸ w).self i⟩
  obtain ⟨-, e₁⟩ := yes rfl
  have w₁ : Owed o s₁.1.seats c := w.more rfl h.1 fun j id' x => by rw [show s₁.1.seats = _ from e₁, seats_sit_ne _ _ x]
  simp only [if_true, lawWith_sample_seq]
  refine .draw _ fun v _ => ?_
  split_ifs
  swap; · exact .pure fun _ => ⟨rfl, rfl, a₁, w₁.self i⟩
  rw [lawWith_seq, lawWith_seq]
  refine (enter_both a₁ hi _ _ ((congrFun (congrFun e₁ i) id).trans (seats_sit ..))).bind (fun r e => lawWith_inv stays_top _ e) ?_
  rintro ⟨_, s₂, _⟩ ⟨_, t₂, _⟩ - ⟨rfl, own, p', a₂, e₂, x', rfl⟩
  have x := (congrFun (congrFun e₂ i) id).trans (seats_sit ..)
  rw [lawWith_map, lawWith_map, law_seatL, law_seatR, PMF.pure_map, PMF.pure_map, show s₂.1.seats i id = _ from x, show t₂.1.seats i id = _ from x']
  refine .pure fun _ => ⟨rfl, rfl, a₂, fun j id' P y => ?_⟩
  by_cases z : j = i ∧ id' = id
  · obtain ⟨rfl, rfl⟩ := z
    obtain rfl : _ = P := by simpa using y
    exact ⟨_, x, rfl, rfl, le_rfl, nofun, fun _ n => (n rfl).elim, nofun⟩
  · refine (w₁.more (c' := noteJoin c i id S B (.line p'.own)) rfl h.1 fun j id' x => by rw [show s₂.1.seats = _ from e₂, seats_sit_ne _ _ x]) j id' P ?_
    by_cases z' : j = i
    · subst z'; simpa [update_of_ne fun y => z ⟨rfl, y⟩] using y
    · simpa [update_of_ne z'] using y
theorem stepped_pool1 (S B) : Stepped g C K k D Qa Qs Qr (.step i run (.inr (.pool1 id S B))) := fun w c s d a => by
  have e : clerking (V := V) C (.inl (.step i run (.inr (.pool1 id S B)))) c = outside (.step i run (.inr (.pool1 id S B))) >>= fun y =>
      pure (y, y.elim c fun y => noteJoin c i id S B y.1) := by
    refine congrArg (Prog.bind _) (funext fun y => ?_)
    cases y
    · rfl
    · dsimp only; rw [note_join]; rfl
  rw [law_stepL, e, lawWith_seq, law_stepR, a.log.takes]
  split_ifs with h
  · rw [PMF.bind_map, a.own]
    refine .map ((join_step a.core a.owed h.1).mono fun r r' _ x => ?_)
    obtain ⟨x₁, x₂, x₃, x₄⟩ := x
    exact ⟨by rw [x₁], congrArg Prod.fst x₂, a.log.step _ (.inl (by rw [x₁])), by rw [x₁], x₁ ▸ x₄, x₁ ▸ x₃⟩
  · rw [PMF.pure_bind]; exact .pure fun _ => ⟨rfl, rfl, a⟩
end Glaze.Game.Quantum.Pool
