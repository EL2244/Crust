import Refine.OgiveGame.Witness.Three
/-! # Two pairs: a win, and a party that answers each step -/
noncomputable section
namespace Refine.Ogive.Play.Lives
open Classical Function Rust
open Common hiding part fixed
open Fips204 (part)
open _root_.Ogive (Hash Salt)
open _root_.Ogive.Pairs (State vector)
open Rime.Live.Sign (mem_unif)
open Witness (part_skip part_head part_all)
open Pairs
set_option maxRecDepth 4000
variable {slots : Bool} {Y : Pairs.Setup slots} (K : Calls Y) (h : Y.Fit)
include h

theorem terms : Y.ρ.n = 0 ∧ 2 ≤ Y.T ∧ 2 ≤ Y.team.card ∧ 2 ≤ Y.teamᶜ.card := by
  have f := h.1.2
  rw [if_neg (show (Setup.τ Y).form ≠ .three from mt (formOf_three (f := .pairs slots)).1 nofun)] at f
  have o : Y.τ.other = setOf Y.teamᶜ := Nat.eq_of_testBit_eq fun e => by
    rw [Terms.other, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, testBit_setOf']
    show (decide (e < Y.N) ^^ (setOf Y.team).testBit e) = true ↔ _
    by_cases c : e < Y.N
    · have := testBit_setOf Y.team ⟨e, c⟩
      simp only [c, decide_true, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, exists_true_left, Finset.mem_compl]
      exact not_congr this
    · have := mt (testBit_setOf' Y.team e).1 fun k => c k.1
      simp [c, this]
  exact ⟨f.1, f.2.2.2.1, size_setOf h.small _ ▸ f.2.2.2.2.2.2.2.1, size_setOf h.small _ ▸ o ▸ f.2.2.2.2.2.2.2.2⟩
theorem seated : ∃ S, _root_.Ogive.Seated (Γ := Y.Γ) (.pairs slots) S := by
  have two {G : Finset Y.Party} (k : 2 ≤ G.card) : ∃ a b, a < b ∧ a ∈ G ∧ b ∈ G := by
    obtain ⟨a, b, ha, hb, e⟩ := Finset.one_lt_card_iff.1 k
    exact (lt_or_gt_of_ne e).elim (⟨a, b, ·, ha, hb⟩) (⟨b, a, ·, hb, ha⟩)
  obtain ⟨a, b, l, ha, hb⟩ := two (terms h).2.2.1
  obtain ⟨c, d, m, hc, hd⟩ := two (terms h).2.2.2
  exact ⟨![a, b, c, d], l, m, ha, hb, Finset.mem_compl.1 hc, Finset.mem_compl.1 hd⟩
omit h in
def dealt₂ (a : Rho × Mat) : Hosted Y :=
  ⟨{ State.start with dealt := true, key := some fun _ => 0 }, [], ∅, keepers a (vector a.2 fun _ => 0) fun _ => 0, []⟩
theorem deal₂ (g a) : (some (image a.2 0), dealt₂ a) ∈ (host K g a (some 0) (.inr (.deal 0)) ⟨.start, [], ∅, keepers a 0 0, []⟩).support := by
  have z : update (fun _ : Fin 2 => (0 : Pair)) (Ogive.Pairs.hidden Y.Γ) 0 = fun _ => 0 := update_eq_self ..
  have c : Y.Γ.ρ.Checked 0 := checked_zero h.row (terms h).1
  simp only [host, Ogive.Pairs.answer, State.start, Bool.false_eq_true, if_false, Option.map_some, z, Option.filter, c, implies_true,
    decide_true, if_true, Option.getD_some]
  exact map_mem _ (pure_mem _)
theorem wins₂ (G) : ∃ g A, Drawn g ∧ 0 < wins K g G A := by
  refine ⟨calm h, fun _ => .ask (.inr (.deal 0)) fun _ => .ret ([], ⟨take 48 Rime.Live.fine, 0, fun _ => false⟩), calm_drawn h,
    pos_iff_ne_zero.2 ?_⟩
  refine bind_mem (mem_unif 0) (bind_mem (piece_zero h.row) (bind_mem (bind_mem (deal₂ K h _ _) (pure_mem _)) ?_))
  exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨_, rfl, wins_calm G _ (terms h).2.1⟩).symm
omit h
theorem send₂ {g a x s i r y k l} (hi : i ≠ Y.u) (cap : (opened (s.keepers i) s.attempts r).card ≤ Y.Qa)
    (e : @Request.run (shake g) (K.φ g) (s.keepers i) r = (some y, k)) (rest : ∀ s' : Hosted Y, s'.keepers i = k →
      s'.attempts = opened (s.keepers i) s.attempts r → Served (host K g a x) Answered l s') :
    Served (host K g a x) Answered (.inr (.send i r) :: l) s := by
  have c : ¬ (i = Y.u ∨ Y.Qa < (opened (s.keepers i) s.attempts r).card) := not_or.2 ⟨hi, not_lt.2 cap⟩
  exact ⟨_, pure_mem _, by simp only [if_neg c, e]; rfl, rest _ (by simp only [if_neg c, e, update_self])
    (by simp only [if_neg c, e, Option.isSome_some, if_true])⟩
/-- All functions that read one table give one coin. -/
theorem coin_eq {g : Y.Tables} {φ φ' n n'} (R : Reads φ n g) (R' : Reads φ' n' g) {s : Signer} {a : Pool} (hs : s.g.τ = Y.τ) (hp : a.p < 4) {key pid}
    {E : Finset Y.Party} (hl : a.links = [link key pid E]) (pl : ∀ j < 4, ∃ i : Y.Party, a.places[j]! = i.val + 1) (d : Hash) :
    coinOf φ s a (bits d) = coinOf φ' s a (bits d) := by
  have half' (j) (hj : j < 4) : half φ (link key pid E) (bits d) a.places[j]! = half φ' (link key pid E) (bits d) a.places[j]! := by
    obtain ⟨i, e⟩ := pl j hj
    rw [e]; exact (R.1 (.stream key pid E (.half d i))).trans (R'.1 (.stream key pid E (.half d i))).symm
  have far (j) (hj : j < 4) : across φ s.g.τ.form ((link key pid E).H φ "link" [le 2 a.places[j]!] 32) (bits d) =
      across φ' s.g.τ.form ((link key pid E).H φ' "link" [le 2 a.places[j]!] 32) (bits d) := by
    obtain ⟨i, e⟩ := pl j hj
    rw [e, hs, show (link key pid E).H φ _ _ _ = _ from R.1 (.stream key pid E (.link i)),
      show (link key pid E).H φ' _ _ _ = _ from R'.1 (.stream key pid E (.link i))]
    exact (R.1 (.across _ d)).trans (R'.1 (.across _ d)).symm
  simp only [coinOf, hl, List.getElem!_cons_zero]
  rw [half' _ (by omega), half' _ (by omega), far _ (by omega), far _ (by omega)]
section
variable {S : Ogive.Pairs.Seats slots Y.Γ} (h : Y.Fit) (hS : _root_.Ogive.Seated (.pairs slots) S) (q : Fin 4) (φ : Fns) (r : Salt)
  {s : Signer} (hs : s.g.τ = Y.τ ∧ s.g.gid = Y.gid ∧ s.i = S q + 1)
/-- The run after Toss. -/
def tossed (S : Ogive.Pairs.Seats slots Y.Γ) : Making :=
  ⟨Y.τ, ⟨formOf (.pairs slots), Y.gid, seats S, 1, 0⟩, S q + 1, Y.τ.places (seats S), q, 1, bits r ++ zeros 48, [], none⟩
theorem take_fresh : (bits r ++ zeros 48).take 48 = bits r := List.take_left' (by simp)
include h hS hs
theorem toss_ok (hr : r ≠ 0) : s.toss φ (Y.gid ++ (le 2 (seats S) ++ le 2 1)) (bits r ++ zeros 48) = .ok (tossed q r S, bits r) := by
  have nt : formOf (.pairs slots) ≠ .three := mt formOf_three.1 nofun
  have p (i m : ℕ) : num (Y.gid ++ (le 2 (seats S) ++ le 2 1)) (64 + i) m = num (le 2 (seats S) ++ le 2 1) i m := by
    rw [num, num, ← h.2, part_skip]
  have s2 : seats S < 256 ^ 2 := seats_lt h S
  have e : Order.read (formOf (.pairs slots)) (Y.gid ++ (le 2 (seats S) ++ le 2 1)) = .ok (tossed q r S).order := by
    unfold Order.read
    rw [need_pos (by simp [nt, h.2]), step_ok, step_pure, List.take_left' h.2, p 0, p 2, if_neg nt, num_head s2,
      ← List.append_nil (le 2 1), num_after (le_length ..) (by decide)]
    rfl
  unfold Signer.toss
  dsimp only
  rw [hs.1, hs.2.1, hs.2.2, show Y.τ.form = formOf (.pairs slots) from rfl, e, step_ok,
    need_pos ⟨rfl, ⟨serves_seats h hS, le_rfl, show 1 ≤ 4096 by decide, fun z => absurd z nt⟩, (has_seats_party h S _).2 ⟨q, rfl⟩⟩, step_ok,
    take_fresh, need_pos ⟨fun z => hr (bits_injective (z.trans (bits_zero (n := 384)).symm)), fun z => absurd z nt⟩, step_ok, step_pure, if_neg nt]
  exact congrArg (fun p => Except.ok ((⟨_, _, _, _, p, _, _, _, _⟩ : Making), _)) (idxOf_place h hS q)
omit hs in
theorem placed (j) (hj : j < 4) : ∃ i : Y.Party, (Y.τ.places (seats S))[j]! = i.val + 1 :=
  ⟨_, by rw [places_seats h hS]; exact places_get S ⟨j, hj⟩⟩
theorem join_ok (z : s.scaled = 0) : ∃ pid key, ∃ E : Finset Y.Party, (tossed q r S).join φ s (joined fun _ : Fin 4 => r) = .ok (.kept
    ⟨Y.gid, S q + 1, bits pid, seats S, Y.τ.places (seats S), q, bits pid, [link key pid E], [0], 1, 0, zeros 32, [], 0, none, zeros 32⟩) := by
  obtain ⟨pid, ep⟩ := bits_surj (n := 512) (b := (tossed q r S).order.pid φ [] (joined fun _ : Fin 4 => r)) (by simp [Order.pid, Fns.H, Mldsa.read])
  obtain ⟨l, el⟩ := placed h hS (q ^^^ 1) (Nat.xor_lt_two_pow (n := 2) q.2 (by decide))
  obtain ⟨key, ek⟩ := link_eq (φ := φ) h (i := S q) ⟨hs.1, hs.2.2⟩ l pid
  have pj : part (joined fun _ : Fin 4 => r) (48 * q) 48 = bits r := part_joined (k := 48) _ (by norm_num) q
  refine ⟨pid, key, {S q, l}, ?_⟩
  unfold Making.join
  rw [need_pos (by simp), step_ok, need_pos (by exact pj.trans (take_fresh r).symm), step_ok]
  dsimp only
  rw [step_pure, ← ep, z,
    show (tossed q r S).places[(tossed q r S).p ^^^ 1]! = _ from el, ek]
  rfl
end
theorem played₂ : Pairs.Played := fun slots Y K h hQ => by
  obtain ⟨S, hS⟩ := seated h
  obtain ⟨q, hq⟩ : ∃ q, S q ≠ Y.u := by
    by_contra c; push Not at c
    exact absurd (seated_injective hS ((c 0).trans (c 1).symm)) (show (0 : Fin 4) ≠ 1 by decide)
  let g := calm h; let a : Rho × Mat := (0, 0); let φ := K.φ g 0; let r : Salt := fun _ => 1
  let k := keepers a (vector a.2 fun _ => 0) (fun _ => 0) (S q)
  have et := toss_ok h hS q φ r (s := k.s) ⟨rfl, rfl, rfl⟩ fun z => absurd (congrFun z 0) (show (1 : ZMod 2) ≠ 0 by decide)
  obtain ⟨pid, key, E, ej⟩ := join_ok h hS q φ r (s := k.s) ⟨rfl, rfl, rfl⟩ Rime.Live.Sign.scaled_zero
  have pl := placed h hS
  let P : Pool := ⟨Y.gid, S q + 1, bits pid, seats S, Y.τ.places (seats S), q, bits pid, [link key pid E], [0], 1, 0, zeros 32, [], 0,
    none, zeros 32⟩
  have kp : (k.keep P).1 = ⟨k.s, [P], [], [], [], [P.id]⟩ := by
    rw [Keeper.keep, if_pos ⟨rfl, rfl, List.not_mem_nil, show 0 < 16 by decide, show 0 < 2 ^ 16 by decide⟩]; rfl
  have R (n) := K.reads g n (calm_drawn h)
  obtain ⟨x₁, b₂, b₃, r₀, r₁, r₃, K₁, K₂, K₃, P', d1, mu, y, e₀, e₁, e₂, e₃, ld, pp, -, -, ps, pk, pc, more⟩ :=
    to_list (R 0) 0 _ (s := k.s) (a := P) (p := q) [P.id] hS ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, rfl⟩
      ⟨List.cons_ne_nil _ _, fun G m => ⟨key, _, List.mem_singleton.1 m⟩⟩ (k := slots.toNat) (by cases slots <;> simp [_root_.Ogive.Form.Slots])
  obtain ⟨lk, co⟩ := more nofun
  obtain ⟨d, rfl⟩ := bits_surj (n := 512) (b := d1) (by omega)
  letI := shake g
  have F (n) := flags_ok (K.φ g n) (s := k.s) (a := P') (n := [P.id]) (pp ▸ q.2) lk ld
    (coin_eq (R n) (R 0) rfl (pp ▸ q.2) pk (pc ▸ pl) d) mu slots.toNat y (fun coin lc => picks (R n) 0 _ lc ld _ _) fun c => by
      rw [ps, co]; exact accept_zero h.row (terms h).1 c _
  generalize nameOf (bits d) ++ ([0, 1] ++ (coinOf (K.φ g 0) k.s P' (bits d) ++ coinOf (K.φ g 0) k.s P' (bits d))) = b₄ at F
  obtain ⟨L, z, r₄, l₁, l₂, l₃, z₁, z₂, z₃, z₄, e₄⟩ := F (((Keeper.flags (K.φ g 0) ⟨k.s, [P'], [], [], [⟨nameOf (bits d), P'.id, bits d, mu,
    slots.toNat, [y], .listed, [], bits d, 0, .new (bits d), .new⟩], [P.id]⟩ b₄).1.listOf b₄).elim 0 (·.chain.places.length))
  obtain ⟨b₅, K₅, r₅, e₅⟩ := call_ok (s := k.s) (a := P') (n := [P.id]) (l := L) (by simp [l₁]) ⟨l₂, l₃⟩ ⟨z₁, z₂, z₃, z₄⟩
  refine ⟨g, a, some 0, piece_zero h.row, calm_drawn h, seats S, S q, ([Y.gid ++ (le 2 (seats S) ++ le 2 1), joined fun _ : Fin 4 => r, head P,
    head P ++ x₁, b₂, b₃, b₄, b₅][·]!), _, deal₂ K h g a, trivial, ?_⟩
  refine ⟨_, by
    simp only [host, dealt₂, hq, reduceCtorEq, or_self, if_false, List.getElem!_cons_zero]
    exact map_mem _ (mem_unif r), by erw [et]; rfl, _, pure_mem _, trivial, ?_⟩
  erw [et]
  simp only [List.nil_append, List.getElem?_cons_zero, Option.join_some, Option.elim_some]
  erw [ej]
  have one (K : Keeper) : (opened K ∅ (.open (head P ++ x₁))).card ≤ Y.Qa := by
    have : num (head P ++ x₁) 18 1 = 1 := congrArg (·.2.2) (read_head (a := P) (by simp [P]) x₁)
    simp only [opened, this, Finset.empty_union]
    exact Finset.card_image_le.trans (by simpa using hQ)
  refine send₂ K hq (k := K₁) (Nat.zero_le _) (by
    simp only [update_self]; erw [kp]; simp only [Request.run]; erw [e₀]; simp [said]; rfl) fun s k t => ?_
  refine send₂ K hq (k := K₂) (by rw [t]; exact one _) (by rw [k]; exact congrArg said e₁) fun s₁ k₁ t₁ => ?_
  have c₁ : s₁.attempts.card ≤ Y.Qa := by rw [t₁, t]; exact one _
  refine send₂ K hq (k := K₃) c₁ (by rw [k₁]; exact congrArg done e₂) fun s₂ k₂ t₂ => ?_
  have c₂ : s₂.attempts.card ≤ Y.Qa := t₂ ▸ c₁
  refine send₂ K hq c₂ (by rw [k₂]; exact congrArg said e₃) fun s₃ k₃ t₃ => ?_
  have c₃ : s₃.attempts.card ≤ Y.Qa := t₃ ▸ c₂
  refine send₂ K hq c₃ (by rw [k₃]; exact congrArg said e₄) fun s₄ k₄ t₄ => ?_
  exact send₂ K hq (show s₄.attempts.card ≤ _ from t₄ ▸ c₃) (by rw [k₄]; exact congrArg said e₅) fun _ _ _ => trivial
theorem canWin : CanWin := ⟨fun _ K G h => wins₃ K h G, fun _ _ K G h => wins₂ K h G⟩
end Refine.Ogive.Play.Lives
