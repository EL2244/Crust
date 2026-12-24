import Gyre.Async.Proof.Fallback.LuckMulCore
import Gyre.Async.Proof.Signing.CoverRunNodes
import Gyre.Async.Proof.Signing.LuckGame
import Gyre.Async.Quantum.Proof.Rule.CoinTop
import Gyre.Async.Quantum.Proof.Rule.ScanTop
import Common.OracleGames.Proof.Chains
open Gyre.Async.Base.CoverRun Common Common.Coin
noncomputable section
namespace Gyre.Async.Ahead
open Classical Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Base.Luck
open Gyre.Async.Base.CoverRun (nodes)
open Common (mean ind mean_mono mean_congr mean_add mean_le)
open scoped ENNReal
variable {X Y Q σ α : Type} {R : Q → Type}

section Runs
variable {h : (x : Q) → σ → R x × σ}
theorem worth_mono {J : σ → Prop} (hJ : ∀ x s, J s → J (h x s).2) {g g' : α → σ → ℝ≥0∞}
    (hg : ∀ a s, J s → g a s ≤ g' a s) (p : Coin.Prog Q R α) : ∀ s, J s → worth h g p s ≤ worth h g' p s := by
  induction p with
  | ret a => exact hg a
  | coin n k ih => exact fun s hs => mean_mono _ fun i _ => ih i s hs
  | ask x k ih => exact fun s hs => ih _ _ (hJ x s hs)
theorem worth_add (g g' : α → σ → ℝ≥0∞) (p : Coin.Prog Q R α) :
    ∀ s, worth h (fun a s => g a s + g' a s) p s = worth h g p s + worth h g' p s := by
  induction p with
  | ret a => exact fun _ => rfl
  | coin n k ih => exact fun s => (mean_congr _ fun i _ => ih i s).trans (mean_add ..)
  | ask x k ih => exact fun s => ih _ _
theorem worth_le_one {g : α → σ → ℝ≥0∞} (hg : ∀ a s, g a s ≤ 1) (p : Coin.Prog Q R α) (s : σ) : worth h g p s ≤ 1 := by
  induction p generalizing s with
  | ret a => exact hg a s
  | coin n k ih => exact mean_le _ fun i _ => ih i s
  | ask x k ih => exact ih _ _
theorem node_here (p : Coin.Prog Q R α) : ∀ s, ∃ c, (c, s) ∈ CoverRun.nodes h p s := by
  induction p with
  | ret a => exact fun s => ⟨none, rfl⟩
  | coin n k ih => exact fun s => (ih 0 s).imp fun _ hc => Set.mem_iUnion.2 ⟨0, hc⟩
  | ask x k ih => exact fun s => ⟨some x, Set.mem_insert _ _⟩
theorem node_next {J : σ → Prop} (hJ : ∀ x s, J s → J (h x s).2) (p : Coin.Prog Q R α) : ∀ s, J s → ∀ x t,
    (some x, t) ∈ CoverRun.nodes h p s → J t ∧ ∃ c, (c, (h x t).2) ∈ CoverRun.nodes h p s := by
  induction p with
  | ret a => exact fun s _ x t hv => nomatch (Prod.ext_iff.1 hv).1
  | coin n k ih =>
    intro s hs x t hv
    obtain ⟨i, hv⟩ := Set.mem_iUnion.1 hv
    exact (ih i s hs x t hv).imp_right fun e => e.imp fun _ hc => Set.mem_iUnion.2 ⟨i, hc⟩
  | ask y k ih =>
    intro s hs x t hv
    rcases hv with hv | hv
    · obtain ⟨⟨⟩, rfl⟩ := Prod.ext_iff.1 hv
      exact ⟨hs, (node_here _ _).imp fun _ hc => Set.mem_insert_of_mem _ hc⟩
    · exact (ih _ _ (hJ y s hs) x t hv).imp_right fun e => e.imp fun _ hc => Set.mem_insert_of_mem _ hc
def play (a : α) : List Q → Coin.Prog Q R α
  | [] => .ret a
  | x :: l => .ask x fun _ => play a l
theorem stage_play (a : α) : ∀ (l : List Q) (s : σ),
    (stage h (play a l) s l.length).st = l.foldl (fun s x => (h x s).2) s
  | [], _ => rfl
  | x :: l, s => by rw [play, List.length_cons, CoverRun.stage_ask]; exact stage_play a l _
end Runs

theorem rank_of {cls : X → Prop} {pre : X → List X}
    (h : ∀ y, cls y → ∀ j z, (pre y ++ [y])[j]? = some z → ∀ u ∈ pre z, u ∈ (pre y ++ [y]).take j) :
    ∃ r : X → ℕ, ∀ y, cls y → ∀ z ∈ pre y, r z < r y := by
  refine ⟨fun y => (pre y).toFinset.card, fun y hy z hz => Finset.card_lt_card ?_⟩
  have hj : (pre y).idxOf z < (pre y).length := List.idxOf_lt_length_iff.2 hz
  have key := h y hy ((pre y).idxOf z) z (by rw [List.getElem?_append_left hj, List.getElem?_idxOf hz])
  rw [List.take_append_of_le_length hj.le] at key
  refine ⟨fun u hu => List.mem_toFinset.2 (List.mem_of_mem_take (key u (List.mem_toFinset.1 hu))), fun hs => ?_⟩
  exact lt_irrefl _ ((List.mem_take_iff_idxOf_lt hz).1 (key z (List.mem_toFinset.1 (hs (List.mem_toFinset.2 hz)))))

variable [Fintype Y] [Nonempty Y] {D : Reader X Y Q R σ} {w : ℕ}
theorem good₂_of {ε} (h : D.Good w ε) : D.Good₂ w ε :=
  ⟨fun U τ τ' x s h1 h2 _ h3 => h.loc U τ τ' x s h1 h2 h3, h.ord, h.len, h.isCall, h.before, h.badLoc, h.share, h.mono,
    h.keep, h.last⟩
theorem anew_eq (ρ : X → Y) : ∀ S : List X, Luck.anew ρ S = anew (fun _ => uY Y) ρ S
  | [] => rfl
  | x :: S => by rw [Luck.anew, anew, anew_eq ρ S]
def scanOf (D : Reader X Y Q R σ) (pt : Q → Option X) : Scan X (fun _ => Y) Q R σ :=
  ⟨D.h, D.reads, fun x _ => pt x, D.call, D.pre, D.bad, D.Ok, D.E⟩
omit [Fintype Y] [Nonempty Y] in
theorem along_of {o : Q → Bool} {pt} {S : List X} {τ : X → Y} (a : Coin.Prog Q R α) : ∀ s,
    (∀ x t, (some x, t) ∈ CoverRun.nodes (D.h τ) a s → D.reads τ x t ⊆ S) → (scanOf D pt).Along o S τ (ofCoins a) s := by
  induction a with
  | ret a => exact fun _ _ => trivial
  | coin n k ih => exact fun s hv i _ => ih i s fun x t e => hv x t (Set.mem_iUnion.2 ⟨i, e⟩)
  | ask x k ih =>
    exact fun s hv => ⟨fun _ => hv x s (Set.mem_insert _ _), ih _ _ fun y t e => hv y t (Set.mem_insert_of_mem _ e)⟩
theorem reader_le [Zero Y] {o : Q → Bool} {β : Q → Q} {ε x e : ℝ} (hε : 0 ≤ ε) (hD : D.Good₂ w (.ofReal ε))
    (pt : Q → Option X) (hβ : ∀ c, pt (β c) = pt c) (still : ∀ τ c s, o c → (D.h τ c s).2 = s)
    (ask : ∀ τ τ' c s, o c → D.Off τ τ' → (∀ y ∈ pt c, τ' y = τ y) → D.h τ' c s = D.h τ c s)
    (rank : ∃ r : X → ℕ, ∀ y, D.call y → ∀ z ∈ D.pre y, r z < r y) {a : Coin.Prog Q R α} (hR : RuleCOn β o a ε x e) {n : ℕ}
    (hn : a.Calls (fun c => !o c) n) {s : σ} (hs : D.Ok (fun _ => False) s) (S : Finset X)
    (hS : ∀ τ c t, (some c, t) ∈ CoverRun.nodes (D.h τ) a s → ∀ y ∈ D.reads τ c t, y ∈ S) :
    mean (Common.unif (S → Y)) (fun f => worth (D.h (table S f)) (fun _ t => ind (D.E (table S f) t)) a s) ≤
      .ofReal ((√(n * w * ε + e) + x) ^ 2) := by
  rw [mean_anew S S.toList (fun _ => Finset.mem_toList.1) fun τ => worth (D.h τ) (fun _ t => ind (D.E τ t)) a s]
  refine mean_le _ fun f _ => ?_
  have good : (scanOf D pt).Good (fun _ => uY Y) o w (.ofReal ε) :=
    ⟨still, ask, rank, fun U τ τ' c t _ => hD.loc U τ τ' c t, fun U τ τ' c t j _ => hD.ord U τ τ' c t j,
      fun U τ c t _ => hD.len U τ c t, fun τ c t _ => hD.isCall τ c t, fun U τ c t j y _ => hD.before U τ c t j y,
      hD.badLoc, hD.share, hD.mono, fun U τ c t _ => hD.keep U τ c t, hD.last⟩
  have key := foundOn (ρ := table S f) (S := S.toList) (fun c _ => hβ c) hε good (coinedOn.1 hR) (calls_coins _ a n hn) hs
    fun τ _ => along_of a s fun c t hv y hy => Finset.mem_toList.2 (hS τ c t hv y hy)
  simp only [val_coins, ← anew_eq] at key
  have fin : mean (Luck.anew (table S f) S.toList) (fun τ => worth (D.h τ) (fun _ t => ind (D.E τ t)) a s) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun τ _ => worth_le_one (fun _ _ => ind_le_one _) a s)
  rw [← ENNReal.ofReal_toReal fin]
  exact ENNReal.ofReal_le_ofReal (chains.2.2.2 _ _ _ _ ENNReal.toReal_nonneg key)
end Gyre.Async.Ahead
