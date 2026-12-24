import Moulin.Proof.Lines.Chain.DitherAll
import Moulin.Proof.Lines.Rows.Games
open Common Common.Hop Shared.Games.Lifted Shared.Gauss Moulin.Proof.Lines.Chain
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither.Mix
export Moulin.Proof.Lines.Rows (step signs reply ideal single core Tests Moves Plants Guards Dithers Tilts Sets Swaps number kind)
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open Common.Hop (val)
open scoped ENNReal

variable (κ : ℕ → Kernel)
def fillL : Blocks → PMF Blocks
  | [] => PMF.pure []
  | b :: l => (each Kit.m fun k => κ b.1 k (b.2 k)).bind fun v => (fillL l).map ((b.1, v) :: ·)
theorem mean_cons (b) (l : Blocks) (G : Blocks → ℝ≥0∞) : mean (fillL κ (b :: l)) G =
    mean (each Kit.m fun k => κ b.1 k (b.2 k)) fun v => mean (fillL κ l) fun u => G ((b.1, v) :: u) := by
  simp only [fillL, mean_bind, mean_map]
theorem mean_append (l : Blocks) (b) (G : Blocks → ℝ≥0∞) : mean (fillL κ (l ++ [b])) G =
    mean (fillL κ l) fun u => mean (each Kit.m fun k => κ b.1 k (b.2 k)) fun v => G (u ++ [(b.1, v)]) := by
  induction l generalizing G with
  | nil => simp [fillL]
  | cons a l ih => simp only [List.cons_append, mean_cons, ih]
variable {κ}
theorem keys_fill {l u : Blocks} (hu : u ∈ (fillL κ l).support) : keys u = keys l := by
  induction l generalizing u with
  | nil => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu; rfl
  | cons b l ih =>
    simp only [fillL, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hu
    obtain ⟨v, -, w, hw, rfl⟩ := hu
    exact congrArg (b.1 :: ·) (ih hw)
theorem focus {l : Blocks} {no i τ} (k : (keys l).Nodup) (h : getL l no i = some τ) (G : Blocks → ℝ≥0∞) :
    mean (fillL κ l) G = mean (κ no i τ) fun a => mean (fillL κ l) fun u => G (putL u no i a) := by
  induction l generalizing G with
  | nil => cases h
  | cons b l ih =>
    rw [get_cons] at h
    have k' := List.nodup_cons.1 k
    simp only [mean_cons, put_cons]
    by_cases e : b.1 = no
    · rw [if_pos e] at h
      rw [mean_each_update _ i, Option.some.inj h, e]
      refine mean_congr _ fun a _ => mean_congr _ fun v _ => mean_congr _ fun u hu => ?_
      rw [if_pos rfl, put_off (by rw [keys_fill hu]; exact e ▸ k'.1)]
    · rw [if_neg e] at h
      simp only [if_neg e]
      rw [mean_comm (κ no i τ)]
      exact mean_congr _ fun v _ => ih k'.2 h _
theorem rest (l : Blocks) (no i τ a) (G : Blocks → ℝ≥0∞) :
    mean (fillL κ (putL l no i τ)) (fun u => G (putL u no i a)) = mean (fillL κ l) fun u => G (putL u no i a) := by
  induction l generalizing G with
  | nil => rfl
  | cons b l ih =>
    simp only [mean_cons, put_cons]
    by_cases e : b.1 = no
    · simp only [if_pos e, if_true]
      have : (fun k => κ no k (update b.2 i τ k)) = update (fun k => κ no k (b.2 k)) i (κ no i τ) := by
        funext k; by_cases e : k = i
        · subst e; simp
        · simp [update_of_ne e]
      rw [this, e, Core.Late.mean_each_put]
      simp only [update_idem, mean_const]
      exact mean_congr _ fun v _ => ih fun u => G ((no, update v i a) :: u)
    · simp only [if_neg e]
      exact mean_congr _ fun v _ => ih fun u => G ((b.1, v) :: u)
theorem mean_put {l : Blocks} {no : ℕ} (k : (keys l).Nodup) (h : no ∈ keys l) (i τ) (G : Blocks → ℝ≥0∞) :
    mean (fillL κ (putL l no i τ)) G = mean (κ no i τ) fun a => mean (fillL κ l) fun u => G (putL u no i a) := by
  rw [focus (by rwa [keys_put]) (get_put h i τ)]
  exact mean_congr _ fun a _ => rest ..
end Moulin.Proof.Lines.Chain.Dither.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither.Mix
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal
variable {V : Type}

def fillT (κ : ℕ → Kernel) (t : Attempts) : PMF Attempts := (fillL κ t.blocks).map fun l => ⟨l, t.mus, t.drawn⟩
variable (κ κ' : ℕ → Kernel) (W : Weight)
def Fills (f f' : Attempts × Cover → ℝ≥0∞) : Prop := ∀ t set, (keys t.blocks).Nodup →
  mean (fillT κ t) (fun u => f (u, set)) ≤ W t.blocks.length t.mus.length * mean (fillT κ' t) fun u => f' (u, set)
def Step (a a' : Ans V) : Prop := ∀ F F' : Option V × Attempts × Cover → ℝ≥0∞,
  (∀ v, Fills κ κ' W (fun x => F (v, x)) fun x => F' (v, x)) → Fills κ κ' W (fun x => mean (a x) F) fun x => mean (a' x) F'
variable {κ κ' W}

theorem step_try {a a' : Ans V} {no i} {loc loc' : Loc V} (e : ∀ x, (keys x.1.blocks).Nodup → a x = onTry no i loc x)
    (e' : ∀ x, (keys x.1.blocks).Nodup → a' x = onTry no i loc' x) (h : ∀ n, LocLe (κ no i) (κ' no i) (W n) loc loc') :
    Step κ κ' W a a' := by
  intro F F' H t set k
  beta_reduce
  have run {κ : ℕ → Kernel} {a : Ans V} {loc : Loc V} (e : ∀ x, (keys x.1.blocks).Nodup → a x = onTry no i loc x) (F) :
      mean (fillT κ t) (fun u => mean (a (u, set)) F) =
      mean (fillL κ t.blocks) fun l => mean (onTry no i loc (⟨l, t.mus, t.drawn⟩, set)) F := by
    rw [fillT, mean_map]; exact mean_congr _ fun l hl => by rw [e _ (by rwa [keys_fill hl])]
  rw [run e, run e']
  cases hg : getL t.blocks no i with
  | none =>
    have off {κ : ℕ → Kernel} (loc : Loc V) (F) : mean (fillL κ t.blocks) (fun l => mean (onTry no i loc (⟨l, t.mus, t.drawn⟩, set)) F) =
        mean (fillT κ t) fun u => F (none, u, set) := by
      rw [fillT, mean_map]
      refine mean_congr _ fun l hl => ?_
      have : getL l no i = none := (get_none i).2 (by rw [keys_fill hl]; exact (get_none i).1 hg)
      simp only [onTry, this, mean_pure]
    rw [off, off]; exact H none t set k
  | some τ =>
    have mem : no ∈ keys t.blocks := by_contra fun n => by rw [(get_none i).2 n] at hg; cases hg
    have one {κ : ℕ → Kernel} (loc : Loc V) (F) : mean (fillL κ t.blocks) (fun l => mean (onTry no i loc (⟨l, t.mus, t.drawn⟩, set)) F) =
        mean (κ no i τ) fun b => mean (loc b t.mus set) fun o =>
          mean (fillL κ t.blocks) fun l => F (o.1, ⟨putL l no i o.2.1, o.2.2.1, t.drawn⟩, o.2.2.2) := by
      rw [focus k hg]
      refine mean_congr _ fun b _ => ?_
      rw [mean_comm (loc b t.mus set)]
      refine mean_congr _ fun l hl => ?_
      simp only [onTry, get_put (show no ∈ keys l by rwa [keys_fill hl]), mean_map, put_put]
    rw [one, one]
    refine h _ (fun o => mean (fillL κ t.blocks) fun l => F (o.1, ⟨putL l no i o.2.1, o.2.2.1, t.drawn⟩, o.2.2.2))
      (fun o => mean (fillL κ' t.blocks) fun l => F' (o.1, ⟨putL l no i o.2.1, o.2.2.1, t.drawn⟩, o.2.2.2)) (fun v b mus set => ?_) τ _ _
    have := H v ⟨putL t.blocks no i b, mus, t.drawn⟩ set (by rwa [keys_put])
    have len : (putL t.blocks no i b).length = t.blocks.length := List.length_map _
    simpa only [fillT, mean_map, mean_put k mem, len] using this

theorem step_block {C : Caps} {no} {blk blk' : Kit.Pub → PMF (Slot → Attempt)} {c : ℝ≥0∞}
    (h : ∀ p Ψ, mean (blk p) Ψ ≤ c * mean (blk' p) fun τ => mean (each Kit.m fun k => κ no k (τ k)) Ψ)
    (e : ∀ k τ, ∀ b ∈ (κ no k τ).support, b.e = τ.e) (e' : ∀ p, ∀ τ ∈ (blk' p).support, ∀ k, κ' no k (τ k) = PMF.pure (τ k))
    (w : ∀ n m, n < C.blocks → c * W (n + 1) m ≤ W n m) : Step κ κ' W (onBlock C no blk) (onBlock C no blk') := by
  intro F F' H t set k
  have same {κ : ℕ → Kernel} {l : Blocks} (hl : l ∈ (fillL κ t.blocks).support) :
      (l.lookup no = none ∧ l.length < C.blocks) ↔ (t.blocks.lookup no = none ∧ t.blocks.length < C.blocks) := by
    rw [lookup_none, lookup_none, ← length_keys l, keys_fill hl, length_keys]
  by_cases ok : (∃ p, t.drawn.lookup no = some p) ∧ t.blocks.lookup no = none ∧ t.blocks.length < C.blocks
  · obtain ⟨⟨p, hp⟩, ok⟩ := ok
    have run {κ : ℕ → Kernel} (blk : Kit.Pub → PMF (Slot → Attempt)) (F) : mean (fillT κ t) (fun u => mean (onBlock C no blk (u, set)) F) =
        mean (blk p) fun τ => mean (fillL κ t.blocks) fun l => F (some fun i => (τ i).e, ⟨l ++ [(no, τ)], t.mus, t.drawn⟩, set) := by
      rw [fillT, mean_map, mean_comm (blk p)]
      exact mean_congr _ fun l hl => by simp only [onBlock, hp, if_pos ((same hl).2 ok), mean_map]
    simp only [run]
    refine (h p _).trans ?_
    refine le_trans ?_ (mul_le_mul_left (w _ t.mus.length ok.2) _)
    rw [mul_assoc, ← mean_mul (blk' p) (W _ _)]
    refine mul_le_mul_right (mean_mono _ fun τ hτ => ?_) _
    have := H (some fun i => (τ i).e) ⟨t.blocks ++ [(no, τ)], t.mus, t.drawn⟩ set (by
      rw [keys, List.map_append]; exact List.Nodup.append k (List.nodup_singleton _)
        (List.disjoint_singleton.2 (lookup_none.1 ok.1)))
    simp only [fillT, mean_map, mean_append, e' p τ hτ, Core.each_pmf_pure, mean_pure, List.length_append,
      List.length_singleton] at this
    refine le_trans (le_of_eq ?_) this
    rw [mean_comm (fillL κ t.blocks)]
    refine mean_congr _ fun v hv => ?_
    rw [show (fun i => (v i).e) = fun i => (τ i).e from funext fun i => e i _ _ (Core.mem_support_each hv i)]
  · have off {κ : ℕ → Kernel} (blk : Kit.Pub → PMF (Slot → Attempt)) (F) : mean (fillT κ t) (fun u => mean (onBlock C no blk (u, set)) F) =
        mean (fillT κ t) fun u => F (none, u, set) := by
      rw [fillT, mean_map, mean_map]
      refine mean_congr _ fun l hl => ?_
      simp only [onBlock]
      rcases hp : t.drawn.lookup no with _ | p
      · exact mean_pure ..
      · simp only [if_neg fun h => ok ⟨⟨p, hp⟩, (same hl).1 h⟩, mean_pure]
    simp only [off]; exact H none t set k
theorem step_draw {C : Caps} {no} : Step κ κ' W (onDraw C no) (onDraw C no) := by
  intro F F' H t set k
  by_cases ok : t.drawn.lookup no = none ∧ t.drawn.length < C.blocks
  · have run {κ : ℕ → Kernel} (F) : mean (fillT κ t) (fun u => mean (onDraw C no (u, set)) F) =
        mean (unif Kit.Pub) fun p => mean (fillT κ ⟨t.blocks, t.mus, t.drawn ++ [(no, p)]⟩) fun u => F (some p, u, set) := by
      simp only [fillT, mean_map, onDraw, if_pos ok]
      rw [mean_comm (fillL κ t.blocks)]
    rw [run, run, ← mean_mul]
    exact mean_mono _ fun p _ => H (some p) ⟨t.blocks, t.mus, t.drawn ++ [(no, p)]⟩ set k
  · have off {κ : ℕ → Kernel} (F) : mean (fillT κ t) (fun u => mean (onDraw C no (u, set)) F) =
        mean (fillT κ t) fun u => F (none, u, set) := by
      simp only [fillT, mean_map]
      exact mean_congr _ fun l _ => by simp only [onDraw, if_neg ok, mean_pure]
    rw [off, off]; exact H none t set k

end Moulin.Proof.Lines.Chain.Dither.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither.Mix
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal
open Shared.Gauss (Chal)
variable {κ κ' : ℕ → Kernel} {W : Weight}

theorem Step.congr {V : Type} {a a' b b' : Ans V} (e : ∀ x, (keys x.1.blocks).Nodup → a x = b x)
    (e' : ∀ x, (keys x.1.blocks).Nodup → a' x = b' x) (h : Step κ κ' W b b') : Step κ κ' W a a' := by
  intro F F' H t set k
  have run {κ : ℕ → Kernel} {a b : Ans V} (e : ∀ x, (keys x.1.blocks).Nodup → a x = b x) (F) :
      mean (fillT κ t) (fun u => mean (a (u, set)) F) = mean (fillT κ t) fun u => mean (b (u, set)) F := by
    rw [fillT, mean_map, mean_map]; exact mean_congr _ fun l hl => by rw [e _ (by rwa [keys_fill hl])]
  exact (run e F).trans_le ((h F F' H t set k).trans_eq (congrArg _ (run e' F').symm))

theorem split_step (C : Caps) (g) (rho A s u) (hF : Fits) (G : ∀ k, Good k A) :
    Step (fun no => unseen (kind no).row s A) (fun _ => stripped) (ditherWeight C)
      (ans (code C .real s (kind (number u)).row ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (code C .split s (kind (number u)).row ⟨rho, A, high (image A s)⟩ (image A s)) g u) := by
  let pk : PK := ⟨rho, A, high (image A s)⟩
  have e := real_form C g s (kind (number u)).row pk (image A s) u
  have e' := split_form C g s (kind (number u)).row pk (image A s) u
  cases u with
  | draw no => exact Step.congr e e' step_draw
  | block no a =>
    exact Step.congr e e' (step_block (fun p => block_le s hF (G _) p a) (fun _ _ _ h => (unseen_support h).2)
      (fun _ _ h k => by rw [stripped, (made_blank h k).1]) fun n m l => le_of_eq (by
        rw [ditherWeight, ditherWeight, ← pow_add, show Kit.m + Kit.m * (C.blocks - (n + 1)) = Kit.m * (C.blocks - n) by
          rw [show C.blocks - n = C.blocks - (n + 1) + 1 by omega, Nat.mul_succ, add_comm]]))
  | commit no i m aw sh => exact step_try e e' fun _ => split_first s hF (pk := pk) m aw sh
  | test no i c => exact step_try e e' fun _ => split_second s c
  | release no i => exact step_try e e' fun _ => split_third s hF (pk := pk)
theorem swap_step (C : Caps) (g) (rho A s u) (hF : Fits) (G : ∀ k, Good k A) :
    Step (fun _ => stripped) (fun no => drawn (kind no).row s A) (swapWeight C)
      (ans (code C .set s (kind (number u)).row ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (code C .first s (kind (number u)).row ⟨rho, A, high (image A s)⟩ (image A s)) g u) := by
  have e := set_form C g s (kind (number u)).row ⟨rho, A, high (image A s)⟩ (image A s) u
  have e' := first_form C g s (kind (number u)).row ⟨rho, A, high (image A s)⟩ (image A s) u
  cases u with
  | draw no => exact Step.congr e e' step_draw
  | block no a =>
    refine Step.congr e e' (step_block (c := 1) (fun p Ψ => ?_) (fun k τ b hb => ?_)
      (fun p τ hτ k => drawn_made _ s A (made_blank hτ k).2) fun n m _ => (one_mul _).le)
    · rw [one_mul]
      refine mean_mono _ fun τ hτ => le_of_eq ?_
      simp only [stripped, Core.each_pmf_pure, mean_pure, (made_blank hτ _).1]
    · exact (PMF.mem_support_pure_iff _ _).1 hb ▸ rfl
  | commit no i m aw sh => exact step_try e e' fun n => swap_first hF (G _) C g s rho _ i m aw sh n
  | test no i c => exact step_try e e' fun _ => swap_second _ s A _ i c
  | release no i => exact step_try e e' fun _ => swap_third _ s A _ rho _ i
end Moulin.Proof.Lines.Chain.Dither.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither.Mix
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal

namespace OnCore
export Moulin.Proof.Lines.Chain.Dither.OnCore (start Inv)
def host (C : Caps) (m : Mode) (x : Ask) (σ : Pair × State) : Common.P (x.Reply × Pair × State) :=
  (fun y => (y.1, σ.1, y.2)) <$> reply (code C m σ.1) x σ.2
def last (good : Bool) (o : Claim) (σ : Pair × State) : Common.P Bool :=
  (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (good → ∀ k, Good k σ.2.A))) <$> ending o σ.2
theorem core_eq (C m good) : core C m good = Game.on (fun _ : Bytes => unif Out) start (host C m) (last good) := rfl
variable (C : Caps) (m : Mode) (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq) (t : Attempts) (set : Cover)
def run (x : Ask) (σ : Pair × State) : PMF (x.Reply × Pair × State) := fixed g (host C m x σ)
theorem run_f (y σ) : run C m g (.f y) σ = PMF.pure ((σ.2.set y).getD (g y), σ) := by
  simp only [run, host, reply, read]
  cases σ.2.set y <;> rfl
theorem run_opens (cls rho) : run C m g (.opens cls rho) (s, ⟨A, T, none, t, set⟩) =
    PMF.pure (some T, s, ⟨A, T, some (cls, rho), t, set⟩) := by
  simp only [run, host, reply, if_true]; rfl
theorem run_named (cls rho n) : run C m g (.opens cls rho) (s, ⟨A, T, some n, t, set⟩) =
    PMF.pure (none, s, ⟨A, T, some n, t, set⟩) := by
  simp only [run, host, reply, reduceCtorEq, if_false]; rfl
theorem run_unnamed (u) : run C m g (.use u) (s, ⟨A, T, none, t, set⟩) = PMF.pure (none, s, ⟨A, T, none, t, set⟩) := rfl
theorem run_use (u n) : run C m g (.use u) (s, ⟨A, T, some n, t, set⟩) =
    (ans (code C m s (kind (number u)).row ⟨n.2, A, high T⟩ T) g u (t, set)).map fun o => (o.1, s, ⟨A, T, some n, o.2.1, o.2.2⟩) := by
  obtain ⟨cls, rho⟩ := n
  simp only [run, host, reply, ans, fixed_map', PMF.map_comp, State.pk]
  congr 1
  funext o; cases o <;> rfl

def Dead (σ : Pair × State) : Prop := ∃ n, σ.2.named = some n ∧ ¬ ∀ k, Good k σ.2.A
theorem stay (x σ) (d : Dead σ) : ∀ r ∈ (run C m g x σ).support, Dead r.2 := by
  obtain ⟨s, A, T, _, t, set⟩ := σ
  obtain ⟨n, rfl, bad⟩ := d
  intro r hr
  cases x with
  | f y => rw [run_f] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨n, rfl, bad⟩
  | opens cls rho => rw [run_named] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨n, rfl, bad⟩
  | use u => rw [run_use] at hr; obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨n, rfl, bad⟩
theorem lost (o σ) (d : Dead σ) : fixed g (last true o σ) true = 0 := by
  obtain ⟨n, e, bad⟩ := d
  rw [last, decide_eq_false fun h => bad ((h n e).2 rfl), fixed_map', PMF.apply_eq_zero_iff]
  intro h
  obtain ⟨b, -, hb⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  simp at hb

variable (κ : Row → Pair → Mat → Kernel)
def filled (j : Pair × State) : PMF (Pair × State) := match j.2.named with
  | some _ => (fillT (fun no => κ (kind no).row j.1 j.2.A) j.2.tries).map fun t => (j.1, { j.2 with tries := t })
  | none => PMF.pure j
theorem mean_named (n) (G : Pair × State → ℝ≥0∞) : mean (filled κ (s, ⟨A, T, some n, t, set⟩)) G =
    mean (fillT (fun no => κ (kind no).row s A) t) fun u => G (s, ⟨A, T, some n, u, set⟩) := mean_map _ _ _
theorem mean_unnamed (G : Pair × State → ℝ≥0∞) : mean (filled κ (s, ⟨A, T, none, t, set⟩)) G =
    G (s, ⟨A, T, none, t, set⟩) := mean_pure _ _
theorem mean_empty (n) (G : Pair × State → ℝ≥0∞) : mean (filled κ (s, ⟨A, T, some n, ⟨[], [], []⟩, set⟩)) G =
    G (s, ⟨A, T, some n, ⟨[], [], []⟩, set⟩) := by
  simp only [mean_named, fillT, fillL, mean_map, mean_pure]
theorem mean_last (good o j) : mean (filled κ j) (fun σ => fixed g (last good o σ) true) = fixed g (last good o j) true := by
  obtain ⟨s, A, T, _ | n, t, set⟩ := j
  · exact mean_pure _ _
  · rw [mean_named, fillT, mean_map]
    exact (mean_congr _ fun _ _ => (rfl : _ = fixed g (last good o (s, ⟨A, T, some n, t, set⟩)) true)).trans (mean_const _ _)
theorem mean_f (y j) (F : (Ask.f y).Reply × Pair × State → ℝ≥0∞) :
    mean (filled κ j) (fun σ => mean (run C m g (.f y) σ) F) =
    mean (filled κ j) fun σ => F ((j.2.set y).getD (g y), σ) := by
  obtain ⟨s, A, T, _ | n, t, set⟩ := j <;> simp only [run_f, mean_pure, mean_named, mean_unnamed]
end OnCore
open Moulin.Proof.Lines.Chain.Dither.Mix.OnCore

theorem core_le (T : Tools) (C : Caps) (m m' : Mode) (κ κ' : Row → Pair → Mat → Kernel) (W : Weight)
    (one : ∀ n k, 1 ≤ W n k) (top : W 0 0 ≠ ⊤)
    (step : ∀ g rho A s u, (∀ k, Good k A) → Step (fun no => κ (kind no).row s A) (fun no => κ' (kind no).row s A) W
      (ans (code C m s (kind (number u)).row ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (code C m' s (kind (number u)).row ⟨rho, A, high (image A s)⟩ (image A s)) g u)) (B : Inner) :
    (core C m true).chance B ≤ (W 0 0).toReal * (core C m' true).chance B := by
  have a := T.fixes _ _ _ _ _ _ _ (fun _ : Bytes => unif Out) start (host C m) (last true) B
  have b := T.fixes _ _ _ _ _ _ _ (fun _ : Bytes => unif Out) start (host C m') (last true) B
  have := a.2.2 (play start (host C m) (last true) B) (play start (host C m') (last true) B) (pure false)
    (W 0 0) 0 top ENNReal.zero_ne_top fun g => by
    rw [a.1 g, b.1 g, ← Core.avg_mul]
    refine le_add_right (le_add_right (Core.avg_mono_on fun y hy => ?_))
    simp only [start, fixed_bind', fixed_sample', fixed_pure', PMF.mem_support_bind_iff] at hy
    obtain ⟨A, -, s, -, hy⟩ := hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    have := val_fill (h := run C m g) (h' := run C m' g)
      (fin := fun o σ => fixed g (last true o σ) true) (fin' := fun o σ => fixed g (last true o σ) true)
      (filled κ) (filled κ') (fun j => W j.2.tries.blocks.length j.2.tries.mus.length) Dither.OnCore.Inv Dead (stay C m g) (lost g)
      (fun o j _ => by rw [mean_last, mean_last]; exact le_mul_of_one_le_left' (one _ _)) ?_ (B A)
      (s, State.start A (image A s)) ⟨fun _ => rfl, List.nodup_nil, rfl⟩
    · rwa [State.start, mean_unnamed, mean_unnamed] at this
    rintro x F F' dead H ⟨s, A, T, n, t, set⟩ ⟨empty, k, (rfl : T = image A s)⟩
    cases x with
    | f y => rw [mean_f, mean_f]; exact H _ _ ⟨empty, k, rfl⟩
    | opens cls rho =>
      rcases n with _ | n
      · obtain rfl := empty rfl
        have := H (some (image A s)) (s, ⟨A, image A s, some (cls, rho), ⟨[], [], []⟩, set⟩) ⟨nofun, k, rfl⟩
        simpa only [mean_empty, mean_unnamed, run_opens, mean_pure] using this
      · have := H none (s, ⟨A, image A s, some n, t, set⟩) ⟨nofun, k, rfl⟩
        simpa only [mean_named, run_named, mean_pure] using this
    | use u =>
      rcases n with _ | n
      · have := H none (s, ⟨A, image A s, none, t, set⟩) ⟨empty, k, rfl⟩
        simpa only [mean_unnamed, run_unnamed, mean_pure] using this
      simp only [mean_named, run_use, mean_map]
      by_cases G : ∀ k, Good k A
      · refine step g n.2 A s u G (fun o => F (o.1, s, ⟨A, image A s, some n, o.2.1, o.2.2⟩))
          (fun o => F' (o.1, s, ⟨A, image A s, some n, o.2.1, o.2.2⟩)) (fun v t set k => ?_) t set k
        have := H v (s, ⟨A, image A s, some n, t, set⟩) ⟨nofun, k, rfl⟩
        simpa only [mean_named] using this
      · refine le_trans (mean_le _ fun _ _ => mean_le _ fun o _ => ?_) zero_le
        exact (dead (o.1, s, ⟨A, image A s, some n, o.2.1, o.2.2⟩) ⟨n, rfl, G⟩).le
  rw [core_eq, core_eq, a.2.1, b.2.1]
  simpa [lazy_pure] using this
end Moulin.Proof.Lines.Chain.Dither.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.Rows
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain.Dither
open scoped ENNReal
theorem dithers (T : Tools) : Dithers := fun hF C B => by
  have := Dither.Mix.core_le T C .real .split unseen (fun _ _ _ => stripped) (ditherWeight C)
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_dithered)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (fun g rho A s u => Dither.Mix.split_step C g rho A s u hF) B
  rwa [ditherWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_dithered)] at this
theorem swaps (T : Tools) : Swaps := fun hF C B => by
  have := Dither.Mix.core_le T C .set .first (fun _ _ _ => stripped) drawn (swapWeight C)
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_swapped)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (fun g rho A s u => Dither.Mix.swap_step C g rho A s u hF) B
  rwa [swapWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_swapped)] at this
end Moulin.Proof.Lines.Rows
end
