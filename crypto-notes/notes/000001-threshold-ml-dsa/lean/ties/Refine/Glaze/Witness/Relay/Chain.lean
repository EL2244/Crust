import Refine.Glaze.Witness.Relay.Base
/-! # The chain of rounds -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
namespace Relay
open Reach (row Y₀ table)
variable {K : Funs Y₁} {g : Y₁.Tables} {pub : Public × Pair} (M : Bytes) (u : ℕ → Party row → Glaze.Game.Coin)
abbrev ask₅ (y : Heard₅) (n : ℕ) (i : Party row) : Request := asked ((script (Y := Y₁) Finset.univ 0 M 0 y).call Y₁.sizes i n)
/-- The state of member i before round n. -/
def before₅ (K : Funs Y₁) (g : Y₁.Tables) (s : Hosted Y₁) (n : ℕ) (i : Party row) : Signer :=
  if n = 0 then ⟨some (delivered g dl (K.X g 1) i Finset.univ 0 1 (u · i)), none, none⟩ else s.signers i Finset.univ
/-- Round n leads from c to c'. -/
def Link (K : Funs Y₁) (g : Y₁.Tables) (pub : Public × Pair) (n : ℕ) (c c' : Heard₅ × Hosted Y₁) : Prop :=
  c' ∈ (lawWith (host K g dl) (roundOf Finset.univ 0 M 0 c.1 n) c.2).support ∧ Kept₈ g pub dl 0 c'.2 ∧ (∀ m ≠ n, c'.1 m = c.1 m) ∧
    ∀ i : Party row, Steps K g dl Finset.univ (if n = 0 then 1 else 0) (ask₅ M c.1 n i) i (before₅ u K g c.2 n i) (c'.1 n i) (c'.2.signers i Finset.univ)
theorem link_of {n c} {r : (Party row → Option Bytes) × Hosted Y₁} (a : r ∈ (lawWith (host K g dl) (forMembers (Γ := Y₁.G) Finset.univ none fun i =>
      call (R := Replies Y₁) (.inr (.send i Finset.univ (ask₅ M c.1 n i)))) c.2).support) (b : Kept₈ g pub dl 0 r.2)
    (d : ∀ i, Steps K g dl Finset.univ (if n = 0 then 1 else 0) (ask₅ M c.1 n i) i (before₅ u K g c.2 n i) (r.1 i) (r.2.signers i Finset.univ)) :
    ∃ c', Link M u K g pub n c c' :=
  ⟨(update c.1 n fun j => if h : j < 8 then r.1 ⟨j, h⟩ else none, r.2), by
    rw [roundOf, Common.lawWith_map]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, a, rfl⟩, b, fun m hm => update_of_ne hm ..,
    fun i => by simpa only [update_self, dif_pos i.isLt] using d i⟩
variable (all : ∀ {s y r}, Reach.Followed g dl pub s → r ∈ (host K g dl y s).support → Reach.Followed g dl pub r.2)
include all
theorem chain {s₀ : Hosted Y₁} {p} (hu : u ∈ (Glaze.Game.Coins.deal (Γ := Y₁.G) p).support)
    (hp : p.set = Finset.univ ∧ p.blocks = 1 ∧ p.taken = ∅ ∧ p.shares = none) (h : Kept₈ g pub dl 0 s₀) (e : s₀.ideal.coins 0 = some p) (e' : s₀.asked = [])
    (e'' : ∀ i, s₀.signers i Finset.univ = ⟨none, none, none⟩) :
    ∃ c : ℕ → Heard₅ × Hosted Y₁, c 0 = (fun _ _ => none, s₀) ∧ ∀ n, Link M u K g pub n (c n) (c (n + 1)) := by
  have first : ∃ c', Link M u K g pub 0 (fun _ _ => none, s₀) c' := by
    let m := str (0 : B32) ++ two (Finset.univ : Finset (Party row)).card ++ (across (G := Y₁.G) Finset.univ (two ·)).flatten ++ two 1
    have op : opening₁ (Y := Y₁) Finset.univ m = some (0, 1) := by
      rcases e : opening₁ (Y := Y₁) Finset.univ m with _ | ⟨id, B⟩
      · exact (anyOf_none e (0, 1) ⟨by norm_num, rfl⟩).elim
      obtain ⟨hB, e⟩ := anyOf_some e
      obtain ⟨e1, e2⟩ := List.append_inj' e (by simp [two])
      obtain ⟨e1, -⟩ := List.append_inj' e1 rfl
      obtain ⟨e1, -⟩ := List.append_inj' e1 rfl
      have := congrArg number e2
      simp only [two, number_le] at this
      rw [List.ofFn_injective e1, show B = 1 by dsimp only at hB; omega]
    obtain ⟨r, a, b, d⟩ := start_mem all all_sign (by decide) op hu hp h e e'
    exact link_of M u (c := (fun _ _ => none, s₀)) a b fun i => by have := d i (Finset.mem_univ _); rwa [e''] at this
  have next (n) (c : {c : Heard₅ × Hosted Y₁ // Kept₈ g pub dl 0 c.2}) : ∃ c' : {c : Heard₅ × Hosted Y₁ // Kept₈ g pub dl 0 c.2},
      Link M u K g pub (n + 1) c.1 c'.1 := by
    obtain ⟨r, a, b, d⟩ := round_mem all all_sign le_rfl (ask₅ M c.1.1 (n + 1))
      (fun i => by rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> exact Bool.false_ne_true) (fun i m e => by
        rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> cases e
        exact Prod.ext (by rw [Session.head, List.append_assoc]; exact List.take_left' (str_length _)) (Honest.blockIn_head (b := 0) (str_length _) (by norm_num))) c.2
    obtain ⟨c', l⟩ := link_of M u a b fun i => d i (Finset.mem_univ _)
    exact ⟨⟨c', l.2.1⟩, l⟩
  choose f hf using next
  obtain ⟨c₁, l₁⟩ := first
  let t (n : ℕ) : {c : Heard₅ × Hosted Y₁ // Kept₈ g pub dl 0 c.2} := n.rec ⟨c₁, l₁.2.1⟩ f
  refine ⟨fun n => n.casesOn (fun _ _ => none, s₀) fun n => (t n).1, rfl, fun n => ?_⟩
  cases n
  exacts [l₁, hf _ _]
omit all

/-- What the steps of a chain drew and gave. -/
structure Trace (K : Funs Y₁) (g : Y₁.Tables) (pub : Public × Pair) (X : Outer) where
  c : ℕ → Heard₅ × Hosted Y₁
  link : ∀ n, Link M u K g pub n (c n) (c (n + 1))
  (seed : ℕ → Party row → B32) (tail : ℕ → Party row → Flow) (res : ℕ → Party row → Except Abort Bytes)
  plain : ∀ n i, ¬ Reach.Tailed (ask₅ M (c n).1 n i) → tail n i = fun _ => 0
  out : ∀ n (i : Party row), (c (n + 1)).1 n i = (res n i).toOption
  step : ∀ n i, (before₅ u K g (c n).2 n i).step (programsFor (Y := Y₁) X (dl i) i Finset.univ (tail n i)) (Γ₀ X) (keyFor (Y := Y₁) X (dl i) i Finset.univ)
    ((ask₅ M (c n).1 n i).call (str (seed n i))) = some (res n i, (c (n + 1)).2.signers i Finset.univ)
theorem exists_trace {X} (hX : ∀ B ≤ 1, K.X g B = X) {c} (l : ∀ n, Link M u K g pub n (c n) (c (n + 1))) : ∃ T : Trace M u K g pub X, T.c = c := by
  choose seed tail res a b d using fun n i => (l n).2.2.2 i
  exact ⟨⟨c, l, seed, tail, res, a, b, fun n i => by have := d n i; rwa [hX _ (by split <;> omega)] at this⟩, rfl⟩
variable {M u} {X : Outer} (T : Trace M u K g pub X)
theorem Trace.past {m n} (h : m < n) : (T.c n).1 m = (T.c (m + 1)).1 m := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih => rw [(T.link n).2.2.1 m (by omega), ih]
def Trace.session : Session :=
  ⟨str (0 : B32), M, set₈, 1, 0, 0, fun j => keyFor (Y := Y₁) X (dl (at8 j)) (at8 j) Finset.univ, fun j => delivered g dl (K.X g 1) (at8 j) Finset.univ 0 1 (u · (at8 j)),
    fun j => (bare X (at8 j)).nonce, fun n j => str (T.seed n (at8 j)), fun n j => T.res n (at8 j), fun n j => before₅ u K g (T.c n).2 n (at8 j)⟩
theorem Trace.heard {m n} (h : m < n) (i : Party row) : (script (Y := Y₁) Finset.univ 0 M 0 (T.c n).1).out m i = T.session.out m i := by
  simp only [Session.out, script, Trace.session, at8_val, T.past h, T.out]
  cases T.res m i <;> rfl
theorem Trace.call_eq (n) (i : Party row) : (ask₅ M (T.c n).1 n i).call (str (T.seed n i)) = T.session.call (Γ₀ X) i n := by
  rw [ask₅, ← call_past (Y := Y₁) (A := T.session) (B := script (Y := Y₁) Finset.univ 0 M 0 (T.c n).1) (Γ := Γ₀ X) ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl)
    (fun m hm j hj => by obtain ⟨i, rfl⟩ := mem_set hj; exact (T.heard hm i).symm) i ⟨rfl, show 6 * 256 = 1536 by norm_num, rfl⟩]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp only [Session.call, asked, Request.call, Trace.session, at8_val]
theorem Trace.played {n} (h : n ≠ 10) : T.session.Played (common X (T.tail 7)) (Γ₀ X) n := fun j hj => by
  obtain ⟨i, rfl⟩ := mem_set hj
  have := T.step n i
  rw [← T.call_eq]
  simp only [Trace.session, Session.outside, at8_val, before₅, Nat.succ_ne_zero, if_false] at this ⊢
  by_cases c : n = 7
  · subst c; exact (step_commit X _ i _ rfl _ _).symm.trans this
  · refine (step_plain X _ i _ _ _ _ _ ?_ _).symm.trans this
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> first | exact Bool.false_ne_true | exact (c rfl).elim | exact (h rfl).elim
theorem Trace.dealt {X : Outer} (T : Trace M u K g pub (guarded X)) (hX : K.X g 1 = guarded X) (hM : M.length < 2 ^ 32)
    (pads : ∀ a b c d e, g (.inl (.inr (.inl (.inr (.pads a b c d e))))) = (0 : Glaze.Game.Coin)) {E : Score}
    (hu : ∀ n < 12, ∀ i, u n i = if i = 0 then (E, 0) else 0) :
    T.session.Dealt (common (guarded X) (T.tail 7)) (Γ₀ (guarded X)) loose ∧
      ∀ (i : Party row), ∀ n < 12, (T.session.coins i).shares[n]! = coin (if i = 0 then (E, 0) else 0) := by
  have sh (i : Party row) (n) (hn : n < 12) : (T.session.coins i).shares[n]! = coin (if i = 0 then (E, 0) else 0) := by
    simp only [Trace.session, delivered, at8_val, pads]
    rw [range_at _ (show n < 1 * 12 by omega), hu n hn]
    simp [signed]
  refine ⟨⟨⟨⟨str_length _, hM, one_pos, show 1 < _ by norm_num, show 0 < 12 by norm_num, show 12 ≤ _ by norm_num, show 24 < _ by norm_num⟩,
    (show set₈.length = 8 ∧ set₈.length < 2 ^ 16 ∧ set₈.Pairwise (· < ·) ∧ ∀ j ∈ set₈, j < 8 ∧ j < 2 ^ 16 by decide), fun j hj => ?_,
    fun j _ l hl => ?_, fun j hj => ?_, fun j hj => ⟨rfl, nofun⟩, fun j hj => shaped _ X _, ⟨fun c s x y h => ?_, fun c k x s => ?_⟩,
    fun st x r s s' _ π h => ?_⟩, fun k hk => ⟨0, ?_⟩⟩, sh⟩
  · obtain ⟨i, rfl⟩ := mem_set hj
    simp only [Trace.session, at8_val]
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, List.length_ofFn, List.length_ofFn, rfl, show (0 : ℤ) < (row.D : ℕ) by decide, show ((row.D : ℕ) : ℤ) < q by decide, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := mem_set (List.mem_toFinset.1 ‹j ∈ _›)
    obtain ⟨b, rfl⟩ := mem_set (List.mem_toFinset.1 hl)
    have (x y : Party row) : (T.session.key x).pairs[y.val]! = str (pairs₈ (min x y) (max x y)) := by
      simp only [Trace.session, at8_val]
      exact Late.ofFn_at (fun l : Party row => str (pairs₈ (min x l) (max x l))) y
    refine (this ..).trans (Eq.trans ?_ (this ..).symm)
    rw [min_comm, max_comm]
  · obtain ⟨i, rfl⟩ := mem_set hj
    simp only [Trace.session, at8_val, delivered, hX]
    exact ⟨_, rfl, (List.length_map _).trans List.length_range⟩
  · exact of_decide_eq_true (keep (P := fun v : Bytes => decide (v.length = 64)) h)
  · show List.length (ite _ _ _) = _
    split
    exacts [‹_›, List.length_replicate]
  · exact (of_decide_eq_true (keep (P := fun π : Bytes => decide (π.length < 2 ^ 30 ∧ X.verify X.H st π ≠ some false)) h)).2
  · have e0 : ext 0 = 0 := by simp [ext, funext_iff]
    have z (F : Coin → F3) (h : ∀ x, F (coin (x, 0)) = 0) : ∑ j ∈ T.session.set.toFinset, F (T.session.coins j).shares[k]! = 0 :=
      Finset.sum_eq_zero fun j hj => by
        obtain ⟨i, rfl⟩ := mem_set (List.mem_toFinset.1 hj)
        rw [sh i k hk]; split
        exacts [h E, h 0]
    exact ⟨z (·.key) fun _ => by simp [coin, e0], (z (·.macs 0) fun _ => by simp [coin, e0]).trans (smul_zero _).symm,
      fun j => (z (·.macs j.succ) fun _ => by simp [coin, e0]).trans (smul_zero _).symm⟩
end Relay

end Refine.Glaze.Play
