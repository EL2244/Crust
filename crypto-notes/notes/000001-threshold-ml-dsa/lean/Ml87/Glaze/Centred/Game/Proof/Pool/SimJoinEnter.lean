import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameSeat
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimJoinEnter` at the constants of ML-DSA-87.
/-! # The relation after a member enters its values -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ} {t : Right Γ} {i : Party Γ.ρ} {id : B32}

abbrev Listed := ℕ → Option (Entry × MeasureTheory.Measure (Vec 257))
def Ledger.joined (l : Ledger Γ) (id : B32) (S : Finset (Party Γ.ρ)) (B : Order Γ) : Ledger Γ :=
  { l with pools := update l.pools id (some { set := S, order := B }) }
def Vault.filled (v : Vault Γ) (id : B32) (d : Listed) : Vault Γ := { v with listed := fun x => if x.1 = id then d x.2 else v.listed x }
def Seat.entered (p : Seat Γ) (own : Line) (d : Listed) : Seat Γ := { p with step := 1, own, entries := fun n => (d n).map (·.1) }
def Ideal.rooted (z : Ideal Γ) (i : Party Γ.ρ) (id : B32) (root : Dig) : Ideal Γ :=
  { z with bound := update z.bound (id, i, root) ((z.bound (id, i, root)).or (some (some (some i, fun _ => none)))) }
def SecSt.drawn (z : SecSt Γ) (i : Party Γ.ρ) (id : B32) (x₀ x₁ : B32) (d₀ d₁ : Dig) : SecSt Γ := { z with
  names := update (update z.names (0, id, i) (some x₀)) (1, id, i) (some x₁)
  table := update (update z.table ((0, id, i), 0, x₀) (some d₀)) ((1, id, i), 0, x₁) (some d₁)
  made := update (update z.made (0, id, i) (some (0, d₀))) (1, id, i) (some (0, d₁)) }
def Left.entered (s : Left Γ) (i : Party Γ.ρ) (id : B32) (p : Seat Γ) (B : Order Γ) (d : Listed) (own : Line) (x₀ x₁ : B32) : Left Γ :=
  ((s.log, update s.1.2 i (Ledger.joined (s.ledger i) id p.set B, Vault.filled (s.vault i) id d)), s.hash,
    { s.up.sit i id (p.entered own d) with
      board := Ideal.rooted s.up.board i id own.1, clash := s.up.clash ∨ s.up.board.bound (id, i, own.1) ≠ none },
    s.coin, s.key, s.sec.drawn i id x₀ x₁ own.2.1 own.2.2, s.toss)
def Right.entered (t : Right Γ) (i : Party Γ.ρ) (id : B32) (r : Round Γ) (B : Order Γ) (d : Listed) (own : Line) (x₀ x₁ : B32) (q : Pool Γ) :
    Right Γ :=
  ((t.log, update t.st i (((t.st i).1.1, Ledger.joined (t.st i).1.2.1 id r.set B, (t.st i).1.2.2),
      update (t.st i).2 id (some { r with step := 1, own, secret := x₀, checkSecret := x₁ })),
    { t.stand with
      table := update (update t.stand.table (.tossCommit id i x₀) (some own.2.1)) (.checkCommit id i x₁) (some own.2.2)
      ideal := Ideal.rooted t.stand.ideal i id own.1 }),
    ⟨t.cfg.log, update t.cfg.state i ((t.cfg.state i).1, Ledger.joined (t.cfg.state i).2.1 id r.set B, Vault.filled (t.cfg.state i).2.2 id d),
      update t.cfg.shared id (some { q with entries := update q.entries i (some fun n => (d n).map (·.1)) })⟩, t.table)

theorem joined_toss (a : KeySt Γ) (b : SecSt Γ) (c : TossSt Γ) (x v n e m) :
    update (joined (a, b, c)) (.tossCommit id i x) v = joined (a, ⟨n, update b.table ((0, id, i), 0, x) v, e, m⟩, c) := by
  funext z; cases z <;> simp [joined, update_apply]
  split_ifs with h
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simp
  · rw [update_of_ne (by simpa using h)]; rfl
theorem joined_check (a : KeySt Γ) (b : SecSt Γ) (c : TossSt Γ) (x v n e m) :
    update (joined (a, b, c)) (.checkCommit id i x) v = joined (a, ⟨n, update b.table ((1, id, i), 0, x) v, e, m⟩, c) := by
  funext z; cases z <;> simp [joined, update_apply]
  split_ifs with h
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simp
  · rw [update_of_ne (by simpa using h)]; rfl

theorem Rel.entered (R : Rel C k s t) {p : Seat Γ} (hp : s.up.seats i id = some p) (zero : p.step = 0) {B : Order Γ} (size : B = p.order)
    {d : Listed} (full : ∀ n < B.size, d n ≠ none) {own : Line} (fresh : s.up.board.bound (id, i, own.1) = none) (x₀ x₁ : B32)
    {q : Pool Γ} (hq : t.cfg.shared id = some q) {r : Round Γ} (hr : (t.st i).2 id = some r) :
    Rel C k (s.entered i id p B d own x₀ x₁) (t.entered i id r B d own x₀ x₁ q) := by
  have S := R.seats
  obtain ⟨hi, mem, -, c, hc, cs, h₃⟩ := S.honest i id p hp
  have nl : s.up.lists id = none := S.no_list hc (cs ▸ mem) hi fun p' e => by cases hp.symm.trans e; omega
  obtain rfl : roundOf C s i id p = r := by rw [R.parties.stand i hi] at hr; simpa [hp] using hr
  have nn (a : Fin 3) : s.sec.names (a, id, i) = none := by_contra fun e => by
    obtain ⟨p', hp', b⟩ := (S.names a id i).1.1 e
    cases hp.symm.trans hp'; split_ifs at b <;> omega
  set s' := s.entered i id p B d own x₀ x₁ with hs'
  set t' := t.entered i id (roundOf C s i id p) B d own x₀ x₁ q with ht'
  have cases {l id' p'} (h : s'.up.seats l id' = some p') := sit_cases (u := s.up) h
  have self : s'.up.seats i id = some (p.entered own d) := sit_self ..
  have other {l id'} (h : l = i → id' ≠ id) : s'.up.seats l id' = s.up.seats l id' := sit_other h
  have split (l id') : (l = i ∧ id' = id) ∨ (l = i → id' ≠ id) := by tauto
  have seat {l id'} : s'.up.seats l id' ≠ none ↔ s.up.seats l id' ≠ none := by
    obtain ⟨rfl, rfl⟩ | e := split l id'
    exacts [by simp [self, hp], by rw [other e]]
  have bound {r} (h : s.up.board.bound r ≠ none) : s'.up.board.bound r = s.up.board.bound r :=
    update_of_ne (fun e : r = _ => h (e ▸ fresh)) ..
  have agree {id'} (e : id' ≠ id) : Up.Agree id' s.up s'.up := ⟨fun l => other fun _ => e, rfl, fun _ _ => update_of_ne (by simp [e]) ..⟩
  have ownI : s'.1.2 i = (Ledger.joined (s.ledger i) id p.set B, Vault.filled (s.vault i) id d) := update_self ..
  have ownO {l} (e : l ≠ i) : s'.1.2 l = s.1.2 l := update_of_ne e ..
  have stI : t'.cfg.state i = ((t.cfg.state i).1, Ledger.joined (t.cfg.state i).2.1 id p.set B, Vault.filled (t.cfg.state i).2.2 id d) :=
    update_self ..
  have stO {l} (e : l ≠ i) : t'.cfg.state l = t.cfg.state l := update_of_ne e ..
  have led {l id'} (h : l = i → id' ≠ id) : (s'.ledger l).pools id' = (s.ledger l).pools id' := by
    by_cases e : l = i
    · subst e; simp [Left.ledger, ownI, Ledger.joined, h rfl]
    · simp [Left.ledger, ownO e]
  have ledi : (s'.ledger i).pools id = some { set := p.set, order := B } := by simp [Left.ledger, ownI, Ledger.joined]
  have names {a l id'} (h : l = i → id' ≠ id) : s'.sec.names (a, id', l) = s.sec.names (a, id', l) := by
    have e (b : Fin 3) : (a, id', l) ≠ (b, id, i) := fun e => by cases e; exact h rfl rfl
    exact (update_of_ne (e 1) ..).trans (update_of_ne (e 0) ..)
  have made {a l id'} (h : l = i → id' ≠ id) : s'.sec.made (a, id', l) = s.sec.made (a, id', l) := by
    have e (b : Fin 3) : (a, id', l) ≠ (b, id, i) := fun e => by cases e; exact h rfl rfl
    exact (update_of_ne (e 1) ..).trans (update_of_ne (e 0) ..)
  have table {a l id' y x} (h : l = i → id' ≠ id) : s'.sec.table ((a, id', l), y, x) = s.sec.table ((a, id', l), y, x) := by
    have e (b : Fin 3) (z) : ((a, id', l), y, x) ≠ ((b, id, i), 0, z) := fun e => by cases e; exact h rfl rfl
    exact (update_of_ne (e 1 _) ..).trans (update_of_ne (e 0 _) ..)
  have shift {id'} (n x) (h : t.Shift C id' n x) : t'.Shift C id' n x := by
    by_cases e : id' = id
    · exact absurd h (R.no_shift (e ▸ nl) n x)
    · rwa [shift_congr (t := t) (t' := t') (update_of_ne e ..) rfl (fun _ => rfl) rfl fun _ _ => update_of_ne (by simp [e]) ..]
  refine ⟨R.log, ⟨R.logs.1, R.logs.2, R.logs.3, R.logs.4, R.logs.5, R.logs.6, R.logs.7, R.logs.8⟩, ?_, ?_, ?_, ?_, fun b => ?_⟩
  · have T := R.tables
    refine ⟨T.hash, T.ora, ?_, T.hidden, T.tossed, T.lists, T.coins, ?_, T.proved, T.empty, T.tr⟩
    · show update (update t.stand.table _ _) _ _ = _
      rw [T.pool, joined_toss _ _ _ _ _ s.sec.names s.sec.seen s.sec.made]; exact joined_check ..
    · show update t.stand.ideal.bound _ ((t.stand.ideal.bound _).or _) = _
      rw [T.bound]; rfl
  · refine ⟨fun l id' p' h => ?_, fun id' a ha => ?_, fun l id' p' h => ?_, fun a id' l => ?_, fun id' l x h => ?_, fun r x h => ?_,
      fun id' l => ?_, fun l id' p' h => ?_, fun r x y h hC => ?_, fun id' => ?_, S.tossed, fun l id' p' h seven => ?_, S.drawn,
      fun l hl id' h hh => ?_, fun l id' p' h => ?_, fun l hl id' h hh => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := cases h
      exacts [⟨hi, mem, by simp [Seat.entered], c, hc, cs, h₃⟩, S.honest l id' p' h]
    · simp only [seat]; exact S.taken id' a ha
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := cases h
      exacts [S.blank _ _ p hp, S.blank l id' p' h]
    · obtain ⟨rfl, rfl⟩ | e := split l id'
      · have := nn 2
        rw [self]
        fin_cases a <;> simp [s', Left.sec, Left.entered, SecSt.drawn, Seat.entered, this]
      · simp only [names e, made e, table e, other e]; exact S.names a id' l
    · obtain ⟨rfl, rfl⟩ | e := split l id'
      · refine ⟨?_, _, self, rfl⟩
        by_cases e : x = x₀
        · simp [s', Left.sec, Left.entered, SecSt.drawn, e]
        · have := S.seen id' l x (by simpa [s', Left.sec, Left.entered, SecSt.drawn, e] using h)
          rw [nn] at this; cases this.1
      · rw [names e, other e]; exact S.seen id' l x (by rwa [table e] at h)
    · have := S.rooted r x h; rwa [bound this]
    · obtain ⟨rfl, rfl⟩ | e := split l id'
      · refine ⟨fun x hx => ?_, fun p' hp' b => ?_⟩
        · obtain ⟨p', hp', b⟩ := (S.lam id' l).1 x hx
          cases hp.symm.trans hp'; omega
        · cases self.symm.trans hp'; simp [Seat.entered] at b
      · rw [other e]; exact S.lam id' l
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := cases h
      · exact ⟨fun _ => (update_self ..).trans (congrArg (Option.or · _) fresh), by simp [Seat.entered]⟩
      · obtain ⟨a, b⟩ := S.roots l id' p' h
        exact ⟨fun c => (bound (by simp [a c])).trans (a c), fun c => ⟨(b c).1, fun m hm => by rw [bound ((b c).2 m hm)]; exact (b c).2 m hm⟩⟩
    · rw [bound (S.rooted r x (by simp [show s.up.board.proved (r, x) = some y from h]))]; exact S.sound r x y h hC
    · refine ⟨(S.lists id').1, fun L hL => ?_⟩
      have e : id' ≠ id := fun e => by subst e; cases nl.symm.trans hL
      simp only [(agree e).seats, (agree e).due, (agree e).leaf]
      exact (S.lists id').2 L hL
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := cases h
      · simp [Seat.entered] at seven
      · have e : id' ≠ id := fun e => S.not_ready (e ▸ nl) h seven
        simp only [(agree e).sound]
        exact S.ready l id' p' h seven
    · obtain ⟨rfl, rfl⟩ | e := split l id'
      · cases ledi.symm.trans hh
        exact ⟨_, self, le_rfl, rfl, size, by simp, by simp⟩
      · rw [other e]; exact S.ledger l hl id' h ((led e).symm.trans hh)
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨e, h⟩ := cases h
      · simp [ledi, Seat.entered]
      · rw [led e]; exact S.entered l id' p' h
    · obtain ⟨rfl, rfl⟩ | e := split l id'
      · cases ledi.symm.trans hh
        exact ⟨by simpa [Left.vault, ownI, Vault.filled] using full, by simp⟩
      · have := S.vault l hl id' h ((led e).symm.trans hh)
        by_cases a : l = i
        · subst a; simpa [Left.vault, ownI, Vault.filled, e rfl] using this
        · simpa [Left.vault, ownO a] using this
  · have A := R.parties
    have rounds {l id'} (h : l = i → id' ≠ id) :
        (s'.up.seats l id').map (roundOf C s' l id') = (s.up.seats l id').map (roundOf C s l id') := by
      rw [other h]; congr 1; funext p'; simp only [roundOf, names h]; rfl
    refine ⟨fun l hl => ?_, fun l id' p' hp' => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl id' => ?_⟩
    · by_cases e : l = i
      · subst e
        refine (update_self ..).trans ?_
        rw [A.stand l hl, show s'.ledger l = _ from congrArg Prod.fst ownI]
        refine congrArg _ (funext fun id' => ?_)
        by_cases e : id' = id
        · subst e
          rw [update_self, self, Option.map_some]
          simp only [roundOf, s', Left.entered, SecSt.drawn, Seat.entered]
          simp
          rfl
        · rw [update_of_ne e, rounds fun _ => e]
      · refine (update_of_ne e ..).trans ((A.stand l hl).trans ?_)
        rw [show s'.ledger l = _ from congrArg Prod.fst (ownO e)]
        exact congrArg _ (funext fun id' => (rounds fun a => absurd a e).symm)
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨e, h⟩ := cases hp'
      exacts [A.held _ _ p hp, A.held l id' p' h]
    · by_cases e : l = i
      · subst e; rw [stI, Left.vault, ownI, (A.key l hl).2]; exact ⟨(A.key l hl).1, rfl⟩
      · rw [stO e, Left.vault, ownO e]; exact A.key l hl
    · by_cases e : l = i
      · subst e; rw [stI, Left.ledger, ownI]; exact A.approved l hl
      · rw [stO e, Left.ledger, ownO e]; exact A.approved l hl
    · obtain ⟨rfl, rfl⟩ | e := split l id'
      · rw [ledi, show (t'.cfg.state l).2.1.pools id' = some { set := p.set, order := B } by
          simp [stI, Ledger.joined]]
        exact .some ⟨rfl, rfl, rfl, fun _ => rfl⟩
      · rw [led e, show (t'.cfg.state l).2.1.pools id' = (t.cfg.state l).2.1.pools id' by
          by_cases a : l = i
          · subst a; simp [stI, Ledger.joined, e rfl]
          · rw [stO a]]
        exact A.pools_mono (t' := t') hl shift
  · have A := R.pools
    have qhere : t'.cfg.shared id = some { q with entries := update q.entries i (some fun n => (d n).map (·.1)) } := update_self ..
    have qthere {id'} (e : id' ≠ id) : t'.cfg.shared id' = t.cfg.shared id' := update_of_ne e ..
    refine ⟨fun id' => ?_, fun id' q' hq' => ?_⟩
    · by_cases e : id' = id
      · subst e
        exact iff_of_false (by simp [qhere]) fun a => by cases (a i).symm.trans self
      · simp only [qthere e, (agree e).seats]; exact A.absent id'
    · by_cases e : id' = id
      · subst e
        obtain rfl := Option.some.inj (qhere.symm.trans hq')
        have nl' : s'.up.lists id' = none := nl
        obtain ⟨a, ha, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := A.present id' q hq
        refine ⟨a, ha, a₁, a₂, a₃, by simp only [seat]; exact a₄, fun l => ?_, a₆,
          fun n => (a₇ n).trans (by rw [S.no_real nl, show s'.coin.real (id', n) = none from S.no_real nl n]; rfl),
          fun l hl p' hp' one z hz => ?_⟩
        · by_cases e : l = i
          · subst e; simp [hi, self, Seat.entered]
          · simp [nl', nl, e, a₅, other fun a => absurd a e]
        · obtain ⟨rfl, -, rfl⟩ | ⟨-, h⟩ := cases hp'
          · exact absurd fresh (S.rooted _ _ hz)
          · exact absurd (a₈ l hl p' h one z hz).1 (S.not_ready nl h)
      · obtain ⟨a, ha, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := A.present id' q' ((qthere e).symm.trans hq')
        refine ⟨a, ha, a₁, a₂, a₃, ?_, ?_, a₆, ?_, fun l hl p hp one z hz => ?_⟩
        · simp only [(agree e).seats]; exact a₄
        · simp only [(agree e).seats, (agree e).leaf]; exact a₅
        · simp only [(agree e).moved]; exact a₇
        · obtain ⟨b₁, b₂, x, b₃, b₄⟩ := a₈ l hl p (((agree e).seats l).symm.trans hp) one z hz
          exact ⟨b₁, b₂, x, shift _ _ b₃, b₄⟩
  · exact R.good (b.imp_left fun b => b.resolve_right (not_not.2 fresh))

end Glaze.Game.Hybrid
