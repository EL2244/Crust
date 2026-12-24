import LargeTables.Proof.Signer.Ruled.Real
import LargeTables.Proof.Signer.Counts
import MoulinCores.Proof.Join.Figures

/-! # The game is at most the game of the signer with rules -/
noncomputable section
namespace LargeTables.Signer.Ruled
open Common Common.KeyOnly Function Classical MoulinTables
open MoulinCores (bits Good GoodMatrices)
open MoulinCores.Hash (fixed_served)
open scoped ENNReal
variable {p : Profile} {α β : Type} {g : Bytes → Out} {key : Key} {N : Counts}

/-- The call is no completion of a list. -/
def Still : Bytes ⊕ Ask p → Prop | .inr (.complete _) => False | _ => True
section Only
variable {Q : Type} {R : Q → Type} {P : Q → Prop}
theorem only_bind {c : Prog Q R α} {f : α → Prog Q R β} (h : Only P c) (hf : ∀ a, Only P (f a)) : Only P (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_call {x : Q} (h : P x) : Only P (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem only_map {c : Prog Q R α} (f : α → β) (h : Only P c) : Only P (f <$> c) := only_bind h fun _ => trivial
theorem only_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem only_mapM {γ : Type} {f : γ → Prog Q R α} (h : ∀ i, Only P (f i)) (l : List γ) : Only P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact only_bind (h x) fun _ => only_bind ih fun _ => trivial
end Only
theorem only_pick {P : Bytes ⊕ Ask p → Prop} (k l κ i) (hash' : ∀ x, P (.inl x)) (plus : P (.inr (.plus κ l i))) : Only P (pick (p := p) k l κ i) := by
  have hh (x) : Only P (hash (p := p) x) := only_call (hash' x)
  unfold pick
  split
  · trivial
  · refine only_bind (only_call plus) fun y => only_bind (only_bind (hh _) fun _ => only_bind (hh _) fun _ => trivial) fun mu => ?_
    exact only_map _ (only_each fun _ => only_map _ (only_bind (hh _) fun _ => only_bind (hh _) fun _ => trivial))

open Counting in
/-- Each act but List completes no list, and keeps the key and the signed messages. -/
theorem act_still {C : Finset p.Party} {Q : ℕ} (k : Public) (x : Call p) (hx : ∀ j l, x ≠ .list j l) (B : Book p) :
    Only Still (B.act C Q k x) ∧ Leaves (fun r => r.2.key = B.key ∧ r.2.signed = B.signed) (B.act C Q k x) := by
  have h : B.key = B.key ∧ B.signed = B.signed := ⟨rfl, rfl⟩
  cases x with
  | key | close | restart => exact ⟨trivial, h⟩
  | nonce | kit | coin => simp only [Book.act]; split_ifs; exacts [⟨trivial, h⟩, ⟨only_map _ (only_call trivial), leaves_map fun _ => h⟩]
  | commit => simp only [Book.act]; split_ifs; exacts [⟨only_map _ (only_call trivial), leaves_map fun _ => h⟩, ⟨trivial, h⟩]
  | plus => exact ⟨only_map _ (only_call trivial), leaves_map fun _ => h⟩
  | hold | take => refine ⟨trivial, ?_⟩; simp only [Book.act]; split_ifs <;> exact h
  | list l L => exact (hx _ _ rfl).elim
  | number l m toss =>
    simp only [Book.act]
    refine elim_of (P := fun c => Only Still c ∧ Leaves _ c) ⟨trivial, h⟩ fun o => ite_of (P := fun c => Only Still c ∧ Leaves _ c) ⟨?_, ?_⟩ ⟨trivial, h⟩
    · exact only_bind (only_mapM (fun i => only_pick k _ _ i (fun _ => trivial) trivial) _) fun picks => ite_of (P := Only Still) trivial
        (elim_of (P := Only Still) trivial fun r =>
        ite_of (P := Only Still) (only_bind (only_mapM (f := fun x : Position × MoulinCores.Chal => vault (.number x.1.attempt x.1.kit x.2))
          (fun _ => only_call trivial) _) fun _ => trivial) trivial)
    · exact leaves_bind _ fun picks => ite_of (P := Leaves _) h (elim_of (P := Leaves _) h fun r => ite_of (P := Leaves _) (leaves_bind _ fun _ => h) h)
  | release l m numbers count =>
    refine ⟨trivial, (leaves_pure _ _).2 ?_⟩
    cases B.next l m numbers count with
    | none => exact h
    | some o =>
      simp only [Option.elim_some]
      cases (B.send l m o).records m with
      | none => simp only [Option.elim_none]; split_ifs <;> exact h
      | some r => simp only [Option.elim_some]; split_ifs <;> exact h
  | ask m =>
    simp only [Book.act]
    refine elim_of (P := fun c => Only Still c ∧ Leaves _ c) ⟨trivial, h⟩ fun r => ?_
    split
    · split_ifs; exacts [⟨only_map _ (only_call trivial), leaves_map fun _ => h⟩, ⟨trivial, h⟩]
    · exact ⟨trivial, h⟩
  | reclaim l m i =>
    refine ⟨trivial, (leaves_pure _ _).2 ?_⟩
    dsimp only
    split_ifs <;> exact h
  | spend l y =>
    refine ⟨trivial, (leaves_pure _ _).2 ?_⟩
    dsimp only
    split <;> exact h

/-- The calls that name a value of a coin. -/
def Names : Bytes ⊕ Call p → Bool | .inr (.plus ..) | .inr (.number ..) => true | _ => false
open Counting in
/-- A step names one pair of a coin and a list at most, and only at such a call. -/
theorem step_on (C : Finset p.Party) (Q : ℕ) (x : Call p) (B : Book p) :
    ∃ e : List (Guess p), e.length ≤ (Names (.inr x)).toNat ∧ Only (On e) (Book.step C Q x B) := by
  unfold Book.step
  split
  swap
  · refine ⟨[], Nat.zero_le _, ?_⟩
    split
    · split_ifs; exacts [trivial, only_map _ (only_call trivial)]
    · trivial
  rename_i k _
  cases x with
  | key | close | restart | hold | take | release | reclaim | spend => exact ⟨[], Nat.zero_le _, trivial⟩
  | nonce | kit | coin => refine ⟨[], Nat.zero_le _, ?_⟩; simp only [Book.act]; split_ifs; exacts [trivial, only_map _ (only_call trivial)]
  | commit => refine ⟨[], Nat.zero_le _, ?_⟩; simp only [Book.act]; split_ifs; exacts [only_map _ (only_call trivial), trivial]
  | plus κ l i => exact ⟨[(κ, l)], le_rfl, only_map _ (only_call (List.mem_singleton_self _))⟩
  | list j l => refine ⟨[], Nat.zero_le _, ?_⟩; simp only [Book.act]; split_ifs; exacts [only_map _ (only_call trivial), trivial, trivial]
  | number j n toss =>
    simp only [Book.act]
    cases B.lists j n with
    | none => exact ⟨[], Nat.zero_le _, trivial⟩
    | some o =>
      refine ⟨[(toss, o.view.list)], le_rfl, ite_of (P := Only _) ?_ trivial⟩
      exact only_bind (only_mapM (fun i => only_pick k _ _ i (fun _ => trivial) (List.mem_singleton_self _)) _) fun picks => ite_of (P := Only _) trivial
        (elim_of (P := Only _) trivial fun r =>
        ite_of (P := Only _) (only_bind (only_mapM (f := fun x : Position × MoulinCores.Chal => vault (.number x.1.attempt x.1.kit x.2))
          (fun _ => only_call trivial) _) fun _ => trivial) trivial)
  | ask n =>
    refine ⟨[], Nat.zero_le _, ?_⟩
    simp only [Book.act]
    refine elim_of (P := Only _) trivial fun r => ?_
    split
    · split_ifs; exacts [only_map _ (only_call trivial), trivial]
    · trivial

/-- What one call does to the marks that the win reads. -/
theorem eager_step (x : Bytes ⊕ Ask p) (s : St p × (Name → p.Toss)) : ∀ r ∈ (withHash g (eager g key N) x s).support,
    (s.1.lost → r.2.1.lost) ∧ (s.1.seen.keyed ∨ x = .inr .key → r.2.1.lost ∨ r.2.1.seen.keyed) ∧ (Still x → r.2.1.log = s.1.log) ∧
    ∀ l, x = .inr (.complete l) → ∀ m ∈ r.2.1.log, m = l.msg ∨ m ∈ s.1.log := by
  intro r hr
  rcases x with x | x
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨id, fun e => .inr (e.resolve_right nofun), fun _ => rfl, nofun⟩
  by_cases go : s.1.Goes N x
  · by_cases pl : Plain x
    · rw [withHash, eager_plain pl go] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨a, -, b, -, d, -⟩ := other_mem pl hy
      refine ⟨fun e => (go.1 e).elim, fun e => .inr ?_, fun _ => d, by rintro l ⟨⟩; exact pl.elim⟩
      show y.2.seen.keyed
      rw [a]
      cases x <;> first | exact e.resolve_right nofun | trivial
    · cases x
      case coin =>
        rw [withHash, eager_coin go] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact ⟨id, fun e => .inr (e.resolve_right nofun), fun _ => rfl, nofun⟩
      case complete =>
        rw [withHash, eager_complete go] at hr
        obtain ⟨_, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
        refine ⟨id, fun e => .inr (e.resolve_right nofun), False.elim, ?_⟩
        rintro _ ⟨⟩ m hm
        exact (List.mem_append.1 hm).imp_left List.eq_of_mem_replicate
      all_goals exact (pl trivial).elim
  · rw [withHash, eager_no go] at hr; rw [(PMF.mem_support_pure_iff ..).1 hr]
    exact ⟨fun _ => trivial, fun _ => .inl trivial, fun _ => rfl, fun _ _ _ => .inr⟩
theorem still_run {c : Code p α} (h : Only Still c) (s : St p × (Name → p.Toss)) : ∀ r ∈ (lawWith (withHash g (eager g key N)) c s).support,
    (s.1.lost ∨ s.1.seen.keyed → r.2.1.lost ∨ r.2.1.seen.keyed) ∧ r.2.1.log = s.1.log := by
  induction c generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨id, rfl⟩
  | draw q k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b hb) s r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨a, b, d, -⟩ := eager_step x s y hy
    obtain ⟨e, f⟩ := ih y.1 (h.2 _) y.2 r hr
    exact ⟨fun i => e (i.elim (.inl ∘ a) (b ∘ .inl)), f.trans (d h.1)⟩
/-- A stored key was asked for, and each opened message is signed. -/
def Tied (B : Book p) (s : St p × (Name → p.Toss)) : Prop := (B.key ≠ none → s.1.lost ∨ s.1.seen.keyed) ∧ ∀ m ∈ s.1.log, m ∈ B.signed
variable (C : Finset p.Party) (Q : ℕ)
theorem tied_run (A : Adversary p α) : ∀ r ∈ (lawWith (withHash g (eager g key N)) (around C Q A) ({}, default)).support, Tied r.1.2 r.2 := by
  refine lawWith_serve_inv (Inv := Tied) ?_ A ⟨fun e => (e rfl).elim, nofun⟩
  rintro (x | x) B t i r hr
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    rw [hash, lawWith_call] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy]; exact i
  change r ∈ (lawWith _ (Book.step C Q x B) t).support at hr
  unfold Book.step at hr
  split at hr
  · rename_i k e
    by_cases hx : ∀ j l, x ≠ .list j l
    · obtain ⟨a, b⟩ := act_still (C := C) (Q := Q) k x hx B
      obtain ⟨c, d⟩ := lawWith_leaves b t r hr
      obtain ⟨f, h⟩ := still_run a t r hr
      exact ⟨fun n => f (i.1 (c ▸ n)), fun m hm => d ▸ i.2 m (h ▸ hm)⟩
    · push Not at hx
      obtain ⟨j, l, rfl⟩ := hx
      simp only [Book.act] at hr
      split_ifs at hr
      · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
        rw [vault, lawWith_call] at hy
        obtain ⟨a, b, -, d⟩ := eager_step (.inr (.complete l)) t y hy
        exact ⟨fun n => (i.1 n).elim (.inl ∘ a) (b ∘ .inl), fun m hm => List.mem_cons.2 ((d l rfl m hm).imp_right (i.2 m))⟩
      all_goals rw [mem_lawWith_pure.1 hr]; exact i
  · split at hr
    · split_ifs at hr
      · rw [mem_lawWith_pure.1 hr]; exact i
      · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
        rw [vault, lawWith_call] at hy
        obtain ⟨-, b, d, -⟩ := eager_step (.inr .key) t y hy
        exact ⟨fun _ => b (.inr rfl), fun m hm => i.2 m (d trivial ▸ hm)⟩
    · rw [mem_lawWith_pure.1 hr]; exact i

variable (A : Adversary p (Bytes × Sig))
theorem fixed_game : fixed (V := fun _ => Out) g (game C Q A) True = mean (ideal Stock.key) fun key =>
    mean (lawWith (withHash g (Vault.answer key)) (around C Q A) {})
      fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ r.1.2.key ≠ none ∧ r.1.1.1 ∉ r.1.2.signed) := by
  have e (key : Key) : (fun x s => fixed (V := fun _ => Out) g (keeper (p := p) key x s)) = withHash g (Vault.answer key) := by
    funext x s; rcases x with x | x
    · rfl
    · exact fixed_sample g _
  simp only [game, fixed_bind, fixed_sample, bind_true, fixed_served, e, fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl),
    PMF.pure_bind, fixed_pure, pure_true]
theorem fixed_gameAll : fixed (V := fun _ => Out) g (gameAll (ruled p N) N.caps (Prod.fst <$> around C Q A)) True =
    mean (ideal Stock.key) fun key => mean (lawWith (withHash g (signer g key N)) (around C Q A) (some ({}, {}), []))
      fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ (∃ t ∈ r.2.1, t.1.keyed) ∧ r.1.1.1 ∉ r.2.2) := by
  have e (key : Key) : (fun x s => fixed (V := fun _ => Out) g (hostAll (ruled p N) N.caps key x s)) = withHash g (signer g key N) := by
    funext x s; rcases x with x | x <;> rfl
  simp only [gameAll, fixed_bind, fixed_sample, bind_true, fixed_served, e, fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl),
    PMF.pure_bind, fixed_pure, pure_true, mean_lawWith_map]
/-- A key that fails its test is never stored. -/
theorem never_stored (h : ¬ KeyTest key.2) : ∀ r ∈ (lawWith (withHash g (Vault.answer key)) (around C Q A) {}).support, r.1.2.key = none := by
  refine lawWith_serve_inv (Inv := fun (B : Book p) _ => B.key = none) ?_ A rfl
  rintro (x | x) B t hB r hr
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact hB
  change r ∈ (lawWith _ (Book.step C Q x B) t).support at hr
  unfold Book.step at hr
  rw [hB] at hr
  dsimp only at hr
  split at hr
  · split_ifs at hr
    · rw [mem_lawWith_pure.1 hr]; exact hB
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [vault, lawWith_call] at hy
      rw [(PMF.mem_support_pure_iff ..).1 hy]; exact if_neg h
  · rw [mem_lawWith_pure.1 hr]; exact hB

theorem good_le {n n' : ℕ} (good : GoodKey key) (keep : Keeps N.tries g key.pub (around C N.tries A) {})
    (hc : Law.Calls (!Sum.isLeft ·) (around C N.tries A) n) (room : n < N.calls) (hn : Law.Calls Names A n') :
    mean (lawWith (withHash g (Vault.answer key)) (around C N.tries A) {})
      (fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ r.1.2.key ≠ none ∧ r.1.1.1 ∉ r.1.2.signed)) ≤
    mean (lawWith (withHash g (signer g key N)) (around C N.tries A) (some ({}, {}), []))
      (fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ (∃ t ∈ r.2.1, t.1.keyed) ∧ r.1.1.1 ∉ r.2.2)) + n' * (1 / Fintype.card p.Toss) := by
  have hit : mean (lawWith (withHash g (eager g key N)) (around C N.tries A) ({}, default)) (fun r => ind r.2.1.hit) ≤ n' * (1 / Fintype.card p.Toss) := by
    unfold around
    refine hit_le _ Names ?_ hn _
    rintro (x | x) B
    exacts [⟨[], Nat.zero_le _, only_map _ (only_call trivial)⟩, step_on C N.tries x B]
  refine (real_le (N := N) (fun r : (Bytes × Sig) × Book p => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ r.2.key ≠ none ∧ r.1.1 ∉ r.2.signed)) _ {} default n keep hc
    ((zero_add n).trans_lt room) id).trans ?_
  refine le_trans ?_ (add_le_add ((eager_le good (fun (r : (Bytes × Sig) × Book p) s l => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ s.keyed ∧ r.1.1 ∉ l)) _ {} default
    (fun e => e.elim id id) (Nat.zero_le _)).trans (mean_mono _ fun r _ => ?_)) hit)
  · rw [← mean_add]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨a, b⟩ := tied_run C N.tries A r hr
    by_cases lost : r.2.1.lost
    · rw [if_pos lost]; exact zero_le
    by_cases hit : r.2.1.hit
    · rw [if_neg lost, ind_pos hit]; exact (ind_le_one _).trans le_add_self
    · rw [if_neg lost, if_neg (not_or.2 ⟨lost, hit⟩)]
      exact (ind_mono fun w => ⟨w.1, (a w.2.1).resolve_left lost, fun m => w.2.2 (b _ m)⟩).trans le_self_add
  · cases e : r.2.1 with
    | none => exact zero_le
    | some t => exact ind_mono fun w => ⟨w.1, ⟨t, rfl, w.2.1⟩, w.2.2⟩

theorem ruled_le (use : StrongUse) (spread : MostSpread) (hm : GoodMatrices) (p : Profile) (C : Finset p.Party) (Q : ℕ)
    (A : Adversary p (Bytes × Sig)) (m n : ℕ) (ok : p.Ok) (hf : C.card ≤ p.f)
    (asks : Law.Calls (!Sum.isLeft ·) (around C Q A) (32 * m)) (hn : Law.Calls Names A n) : let N : Counts := ⟨Q, 32 * m + 1⟩
    Pr (game C Q A) ≤ bits 217 + bits 300 + n * p.luck + Pr (gameAll (ruled p N) N.caps (Prod.fst <$> around C Q A)) := by
  intro N
  have bad : mean (ideal Stock.key) (fun key => ind (¬ Good key.1.2 ∨ ¬ Spread key.1.2)) ≤ 1 / 2 ^ 217 + .ofReal (bits 300) := by
    refine (mean_ind_or_le ..).trans (add_le_add (MoulinCores.Hash.bad_matrices hm) ?_)
    simp only [ideal, mean_bind', mean_pure', mean_const, mean_unif_prod]
    rw [mean_ind]; exact spread
  have := Whole.lift (fun _ : Bytes => unif Out) (game C Q A) (gameAll (ruled p N) N.caps (Prod.fst <$> around C Q A)) (pure False) (pure False) 1
    ((n : ℝ≥0∞) * (1 / Fintype.card p.Toss) + (1 / 2 ^ 217 + .ofReal (bits 300))) fun g => by
      rw [fixed_false, add_zero, add_zero, one_mul, fixed_game, fixed_gameAll, ← add_assoc, ← mean_add_const]
      refine le_trans (mean_le_add_bad _ (fun _ => mean_ind_le_one ..) fun key hk good => ?_) (add_le_add_right bad _)
      have short : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
        obtain ⟨a, -, s, hs, rfl⟩ := hk
        exact Stock.key_short hs
      rw [not_or, not_not, not_not] at good
      by_cases t : KeyTest key.2
      · exact good_le (N := N) C A ⟨good.1, good.2, short.1, short.2, t⟩ (use p C Q _ A g key.pub ok hf)
          asks (Nat.lt_succ_self _) hn
      · exact (mean_le _ fun r hr => (ind_neg fun w => w.2.1 (never_stored C Q A t r hr)).le).trans zero_le
  rw [one_mul, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, ← law_eq_lazy,
    ← law_eq_lazy] at this
  have b := MoulinCores.Join.bits_pos 300
  have c : (0 : ℝ) < Fintype.card p.Toss := Nat.cast_pos.2 Fintype.card_pos
  have e : (n : ℝ≥0∞) * (1 / Fintype.card p.Toss) + (1 / 2 ^ 217 + .ofReal (bits 300)) = .ofReal (bits 217 + bits 300 + n * p.luck) := by
    rw [MoulinCores.Join.bits_ofNat 217, Profile.luck, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) b.le, ENNReal.ofReal_mul (by positivity), add_comm]
    simp only [one_div, ENNReal.ofReal_inv_of_pos c, ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 ^ 217 by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [e] at this
  rw [add_comm]
  have b' := MoulinCores.Join.bits_pos 217
  have l : 0 ≤ p.luck := by rw [Profile.luck]; positivity
  exact toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) this
theorem _root_.LargeTables.Signer.stepRuled (use : StrongUse) (spread : MostSpread) (hm : GoodMatrices) : StepRuled :=
  fun p C Q A h m n ok hf calls => ruled_le use spread hm p C Q A m n ok hf (stepCounts p C Q _ A h m n calls).2 (by
    have := calls.2.2
    convert this using 2
    rename_i x
    rcases x with x | x
    · rfl
    · cases x <;> rfl)

end LargeTables.Signer.Ruled
