import ExactSeeds.Robust.Proof.CheckSound
import ExactSeeds.Robust.Proof.Plan
/-! Uniform coins are rarely lucky. In one call a ring meets weights or a level, and never both. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Checks
open Classical Finset Function Common Engine Setup
open Shares (Rg Seat Place Product Wire)
open scoped ENNReal

section Twins
variable {Γ : Profile} {G : Engine Γ} {t : Vec 6 Fq} {u v : G.Sight} {s s' : G.Seen} {c : Rg}
variable (s s') in
/-- Two records of an attempt agree on all that rows read. -/
structure Like : Prop where
  name : s.name = s'.name
  kept : s.kept = s'.kept
  fresh : s.fresh = s'.fresh
  gate : s.gate = s'.gate
  tag : s.tag = s'.tag
  lay : s.lay = s'.lay
  slot : s.slot = s'.slot
  chal : s.c = s'.c
  doubt : s.doubt = s'.doubt
  got : s.got = s'.got
theorem Like.near (h : Like s s') : Near c s s' :=
  ⟨h.name, h.kept, h.fresh, h.tag, h.lay, h.chal, fun _ => congrFun h.got _, fun _ => congrFun h.got _⟩
/-- Rows read no coins. -/
theorem Like.row (h : Like s s') (A : Mat) (H : G.Store) (y n) : s.row A H c y n = s'.row A H c y n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := s
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := s'
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₀⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀
  cases c <;> cases y <;> rfl
variable (u v) in
/-- Two views differ in digests, weights and coins only. -/
structure Twin : Prop where
  peer : Peer u v
  seen : ∀ a, Like (v.seen a) (u.seen a)
/-- The gate and the places in doubt that a party notes at a step. -/
def gateAt (s : Step) (k : G.Task) (a : ℕ) (d : Name) : Name :=
  match s, k with
  | .low a' g, .run r _ => if a = a' then r.gates.getD g default else d
  | _, _ => d
def doubtAt (s : Step) (a : ℕ) (d : Finset (Fin (6 * 256))) : Finset (Fin (6 * 256)) :=
  match s with
  | .band a' _ D => if a = a' then D else d
  | _ => d
theorem arm_gate (y a) : ((u.arm t y).seen a).gate = gateAt ((u.arm t y).step t) u.task a (u.seen a).gate := rfl
theorem arm_doubt (y a) : ((u.arm t y).seen a).doubt = doubtAt ((u.arm t y).step t) a (u.seen a).doubt := rfl
theorem Twin.arm (h : Twin u v) (y y') : Twin (u.arm t y) (v.arm t y') := ⟨h.peer.arm y y', fun a =>
  have e := h.seen a
  ⟨e.name, e.kept, e.fresh, by rw [arm_gate, arm_gate, (h.peer.arm y y').step, h.peer.task, e.gate], e.tag, e.lay, e.slot, e.chal,
    by rw [arm_doubt, arm_doubt, (h.peer.arm y y').step, e.doubt], e.got⟩⟩
theorem Twin.test (h : Twin u v) (k a i) : Like ((v.test k a).seen i) ((u.test k a).seen i) := by
  rw [test_seen, test_seen, Sight.au, Sight.au, h.peer.mode]
  exact h.seen _
end Twins

variable {X : Setup} {V : X.Vals} {u v : X.G.Sight} {e : X.G.Msg} {y y₀ : X.G.Dg × X.G.Coins} {a m n : ℕ} {c : Rg} {k : Check}
theorem mean_coins (c : Rg) (F : X.G.Wt c × X.G.K c → ℝ≥0∞) :
    mean (unif X.G.Coins) (fun y => F (y c)) = mean (unif (X.G.Wt c × X.G.K c)) F := by
  rw [← mean_unif_congr (Equiv.piSplitAt c fun c => X.G.Wt c × X.G.K c).symm, mean_unif_prod]
  simp [Equiv.piSplitAt]
theorem mean_wt (F : X.G.Wt c → ℝ≥0∞) : mean (unif X.G.Coins) (fun y => F (y c).1) = mean (unif (X.G.Wt c)) F := by
  rw [mean_coins c fun p => F p.1, mean_unif_prod]; simp only [mean_const]
theorem mean_z (F : X.G.K c → ℝ≥0∞) : mean (unif X.G.Coins) (fun y => F (y c).2) = mean (unif (X.G.K c)) F := by
  rw [mean_coins c fun p => F p.2, mean_unif_prod]; simp only [mean_const]
theorem mean_never {α : Type} (p : PMF α) {E : α → Prop} {b : ℝ≥0∞} (h : ∀ x, ¬ E x) : mean p (fun x => ind (E x)) ≤ b :=
  mean_le p fun x _ => (ind_neg (h x)).le.trans zero_le
theorem Twin.weighted (h : Twin u v) (w : X.G.Wt c) :
    ∑ i, ∑ y with (v.test k a).covers i c y, X.G.weight c w i y * X.G.emb c (∑ t, ((v.test k a).seen i).row X.A V.store c y t) =
      ∑ i, ∑ y with (u.test k a).covers i c y, X.G.weight c w i y * X.G.emb c (∑ t, ((u.test k a).seen i).row X.A V.store c y t) := by
  simp only [(test_frame h.peer.task).2.2, (h.test k a _).row]

variable (V v c) in
/-- The weights of a test that folds hide a false row. -/
def Start : Prop := ∃ a, v.level X.t c = some (a, 0) ∧ ¬ V.Rows (v.folding X.t) c ∧ V.error (v.folding X.t) c 0 = 0
variable (V v c) in
/-- The weights of a test with no fold hide a false row. -/
def Plain : Prop := ∃ x, v.check X.t = some x ∧ ¬ x.Folds c ∧ ¬ V.Rows x c ∧ V.tested x v.last c none = 0
variable (V u e c) in
/-- The coin of a level hides an error or a false kept value. -/
def Level (y : X.G.Dg × X.G.Coins) : Prop := ∃ a n, u.level X.t c = some (a, n) ∧ V.error ((X.next u e y).test .first a) c (n + 1) = 0 ∧
  ¬ (V.error ((X.next u e y).test .first a) c n = 0 ∧
    (V.Kept ((X.next u e y).test .first a) c n → V.Kept ((X.next u e y).test .first a) c (n + 1)))

section Armed
variable {w : X.G.Coins → X.G.Sight} (tw : ∀ y y', Twin (w y) (w y')) (g : X.G.Dg)
include tw
theorem start_rare : mean (unif X.G.Coins) (fun y => ind (Start V ((w y).arm X.t (g, y)) c)) ≤ 2 / Fintype.card (X.G.K c) := by
  by_cases p : ∃ y, Start V ((w y).arm X.t (g, y)) c
  swap
  · exact mean_never _ fun y r => p ⟨y, r⟩
  obtain ⟨y₀, a, p, r, -⟩ := p
  obtain ⟨m, q, -⟩ := level_iff.1 p
  rw [folding_clock q] at r
  refine le_trans (mean_ind_mono _ fun y _ ⟨a', p', _, z⟩ => ?_) ((mean_wt _).trans_le (weights_rare V r))
  have h := (tw y₀ y).arm (t := X.t) (g, y₀) (g, y)
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (p.symm.trans (h.peer.level.symm.trans p')))
  obtain ⟨m', q', f, -⟩ := level_iff.1 p'
  rwa [folding_clock q', error_zero V shaped f.long, seen_clock rfl q', arm_wt, if_pos p', h.weighted] at z
theorem plain_rare : mean (unif X.G.Coins) (fun y => ind (Plain V ((w y).arm X.t (g, y)) c)) ≤ 2 / Fintype.card (X.G.K c) := by
  by_cases p : ∃ y, Plain V ((w y).arm X.t (g, y)) c
  swap
  · exact mean_never _ fun y r => p ⟨y, r⟩
  obtain ⟨y₀, x, p, -, r, -⟩ := p
  rw [check_eq] at p
  obtain ⟨⟨k, a⟩, q, rfl⟩ := Option.map_eq_some_iff.1 p
  refine le_trans (mean_ind_mono _ fun y _ ⟨x', p', f, _, z⟩ => ?_) ((mean_wt _).trans_le (weights_rare V r))
  have h := (tw y₀ y).arm (t := X.t) (g, y₀) (g, y)
  rw [check_eq, h.peer.due, q] at p'
  obtain rfl := Option.some.inj p'
  rwa [Vals.tested, tested_plain _ _ f, h.weighted] at z
/-- The weights of one call hide a false row of a ring with chance at most 14 over the size of its field, or 2 modulo the long prime. -/
theorem weights_luck : mean (unif X.G.Coins) (fun y => ind (Start V ((w y).arm X.t (g, y)) c ∨ Plain V ((w y).arm X.t (g, y)) c)) ≤
    (if c = .long then 2 else 14) / Fintype.card (X.G.K c) := by
  split_ifs with l
  · refine le_trans (mean_ind_mono _ fun y _ r => r.resolve_left fun ⟨a, p, _⟩ => ?_) (plain_rare (V := V) tw g)
    obtain ⟨_, -, f, -⟩ := level_iff.1 p
    exact f.long l
  · refine (mean_ind_or_le ..).trans ((add_le_add (start_rare tw g) (plain_rare tw g)).trans ?_)
    rw [← ENNReal.add_div]; gcongr; norm_num
end Armed

variable (u e y) in
/-- The view after a reply, before it takes the digest and the weights. -/
def unarmed : X.G.Sight :=
  let v := u.took X.t e (X.ch u e)
  { v with
    round := u.round + 1
    seen := fun a => { v.seen a with z := fun c n => if u.level X.t c = some (a, n) then (y.2 c).2 else (v.seen a).z c n } }
theorem unarmed_twin (y y₀) : Twin (unarmed u e y₀) (unarmed u e y) :=
  ⟨⟨rfl, rfl, rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem next_twin (y y₀) : Twin (X.next u e y₀) (X.next u e y) := (unarmed_twin y y₀).arm y₀ y
/-- The round after a level takes no weights in its ring. -/
theorem after_level (h : X.Grown u) (q : u.level X.t c = some (a, n)) (y) :
    (X.next u e y).check X.t = none ∧ ∀ b, (X.next u e y).level X.t c ≠ some (b, 0) := by
  obtain ⟨m, p, f, l, l', -⟩ := level_iff.1 q
  obtain ⟨k, p'⟩ := clock_next (e := e) (y := y) h f p l'
  refine ⟨k, fun b r => ?_⟩
  obtain ⟨m', r, -, -, -, s⟩ := level_iff.1 r
  change 0 = m' + height u c - (u.levels + 1) at s
  rcases p' with p' | p' <;> rw [p'] at r
  · cases r
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj r)
    omega
theorem same_coins (h : X.Grown u) (q : u.level X.t c = some (a, n)) (y y₀) :
    Same c n (n + 1) ((X.next u e y).test .first a) ((X.next u e y₀).test .first a) := by
  obtain ⟨m, p, -⟩ := level_iff.1 q
  have z (y) : ((X.next u e y).test .first a).seen 0 = (X.next u e y).seen a := seen_clock (u := u) (v := X.next u e y) rfl p
  obtain ⟨f1, f2, f3⟩ := test_frame (u := X.next u e y₀) (v := X.next u e y) (k := .first) (a := a) rfl
  refine ⟨f1, f2, f3, fun i => ((next_twin y y₀).test _ _ i).near, ?_, fun i l => ?_, fun _ _ _ => ?_⟩
  · rw [z, z, next_wt, next_wt, if_neg ((after_level h q y).2 a), if_neg ((after_level h q y₀).2 a)]
  · have : u.level X.t c ≠ some (a, i) := by rw [q]; simpa using l.ne'
    rw [z, z, next_z, next_z, if_neg this, if_neg this]
  · rw [z, z]; rfl
theorem level_luck (h : X.Grown u) (q : u.level X.t c = some (a, n)) (g : X.G.Dg) :
    mean (unif X.G.Coins) (fun y => ind (Level V u e c (g, y))) ≤ 14 / Fintype.card (X.G.K c) := by
  obtain ⟨m, p, f, b, b', s⟩ := level_iff.1 q
  have l := f.long
  by_cases w : ∃ y, Level V u e c y
  · obtain ⟨y₀, a', n', q', -, w⟩ := w
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (q.symm.trans q'))
    have lt : n < (((X.next u e y₀).test .first a).blocks c).length := by
      rw [test_height]
      change n < height u c
      omega
    refine le_trans (mean_ind_mono _ fun y _ ⟨a', n', q', z, _⟩ => ?_) ((mean_z _).trans_le (level_rare l lt w))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (q.symm.trans q'))
    have same := same_coins (e := e) h q (g, y) y₀
    rw [Vals.error, Test.folded, same.folded _ _ l le_rfl (Nat.le_succ _), same.levelWire _ (Nat.lt_succ_self _), same.blocks,
      seen_clock (u := u) (v := X.next u e (g, y)) rfl p, next_z, if_pos q] at z
    exact z
  · exact mean_never _ fun y r => w ⟨_, r⟩
theorem ring_rare (h : X.Grown u) (g : X.G.Dg) (c : Rg) : mean (unif X.G.Coins)
    (fun y => ind ((Start V (X.next u e (g, y)) c ∨ Plain V (X.next u e (g, y)) c) ∨ Level V u e c (g, y))) ≤
      (if c = .long then 2 else 14) / Fintype.card (X.G.K c) := by
  rcases q : u.level X.t c with _ | ⟨a, n⟩
  · refine le_trans (mean_ind_mono _ fun y _ r => r.resolve_right fun ⟨a, n, p, _⟩ => ?_)
      (weights_luck (V := V) (w := fun y => unarmed u e (g, y)) (fun _ _ => unarmed_twin _ _) g)
    rw [q] at p; cases p
  · obtain ⟨_, -, f, -⟩ := level_iff.1 q
    rw [if_neg f.long]
    refine le_trans (mean_ind_mono _ fun y _ r => ?_) (level_luck (V := V) (e := e) h q g)
    rcases r with (⟨b, p, -⟩ | ⟨x, p, -⟩) | r
    · exact absurd p ((after_level h q _).2 b)
    · rw [(after_level h q _).1] at p; cases p
    · exact r
/-- The chances of the three rings add up to the chance for one call. -/
theorem rings_rare {E : Rg → X.G.Coins → Prop}
    (h : ∀ c, mean (unif X.G.Coins) (fun y => ind (E c y)) ≤ (if c = .long then 2 else 14) / Fintype.card (X.G.K c)) :
    mean (unif X.G.Coins) (fun y => ind (∃ c ∈ univ, E c y)) ≤ .ofReal X.G.perCall := by
  refine (mean_ind_exists_le ..).trans ((sum_le_sum fun c _ => h c).trans (le_of_eq ?_))
  have pos (c) : (0 : ℝ) < Fintype.card (X.G.K c) := Nat.cast_pos.2 Fintype.card_pos
  rw [show (univ : Finset Rg) = {.two, .short, .long} from rfl, sum_insert (by simp), sum_pair (by simp), Engine.perCall,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  simp [ENNReal.ofReal_div_of_pos (pos _), add_assoc]
theorem rare : LuckRare := by
  refine fun X V g => ⟨fun u e h _ => ?_, fun z zs _ => ?_⟩
  · refine le_trans (mean_ind_mono _ fun y _ r => ?_) (rings_rare (ring_rare (V := V) (e := e) h g))
    obtain ⟨c, r⟩ | ⟨c, r⟩ := r.2
    exacts [⟨c, mem_univ c, .inl r⟩, ⟨c, mem_univ c, .inr r⟩]
  · let w : X.G.Sight := ⟨.audit ((z :: zs).map (·.1)), [], 0, 0, g, g, Classical.arbitrary _, fun a => ((z :: zs).getD a z).2.2⟩
    have tw : Twin w w := ⟨⟨rfl, rfl, rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    refine le_trans (mean_ind_mono _ fun y _ ⟨c, r⟩ => ?_) (rings_rare (E := fun c y => Start V (w.arm X.t (g, y)) c ∨ Plain V (w.arm X.t (g, y)) c)
      fun c => weights_luck (w := fun _ => w) (fun _ _ => tw) g)
    exact ⟨c, mem_univ c, r⟩
end ExactSeeds.Robust.Proof.Checks
