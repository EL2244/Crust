import Cost.Witness.RangeRun
import Cost.Witness.RangeSeeds
import Cost.Proof.Range.SeedTop
/-! # A run of range keys within the caps that reaches seeds and scores -/
noncomputable section
set_option maxRecDepth 8000
namespace Cost.Range.Seeds.Witness
open Classical Common RangeKeys RangeKeys.Progress RangeKeys.Witness Val Finset Function
open ShortLived (rows Row)
open Range.Witness (gather runs_split sem_gather calls_gather calls_asks)
open Data (code)
variable {G : Setting} {X : Full.Dealing G}

/-- Dealings, takes and echoes of the deal on the lots that `d` names, with all honest dealers counted. -/
def opening (κ : Fin G.U) (d : Deal G) : Player G Unit := do
  let hs := G.Cᶜ.toList
  let u ← gather κ .deal hs
  asks κ ((hs ×ˢ hs).map fun x => ⟨x.1, .take x.2, ()⟩)
  let _ ← gather κ (.echoDeal { d with counted := G.Cᶜ, cm := fun j b => ((u j).elim 0 (·.1 b) : Dig × Cover G).1 }) hs
/-- Then a request for the seeds of party `l` and one for its scores. The terms of the output are one byte if both are answered. -/
def shower (κ : Fin G.U) (d : Deal G) (K : Fin G.D ↪ Party G) (σ : G.Γ.Sig) (l : Party G) (φ : Full.Weights G X) : Full.Adversary G X := fun i => do
  (opening κ d).via fun x => call (R := Full.Move.Reply) (.base x)
  let y : Option _ ← call (R := Full.Move.Reply) (.seeds κ l); let z : Option _ ← call (R := Full.Move.Reply) (.scores κ l φ)
  pure ⟨.of i.1 0, if y ≠ none ∧ z ≠ none then [1] else [], K, fun _ => σ, [], []⟩
/-- Four parties of which the last is corrupt, one session and three lots. -/
abbrev wider (r : Row) (L : ℕ) : Form := ⟨r, 4, 1, 1, 3, 1, 1, L, {3}, []⟩
def makers (r : Row) (L : ℕ) : Fin (wider r L).G.D ↪ Party (wider r L).G := Fin.castLEEmb (by simp [Setting.D, Setting.f])
def honest (r : Row) (L k : ℕ) (φ : Full.Weights (wider r L).G (deals (wider r L) k)) : Full.Adversary (wider r L).G (deals (wider r L) k) :=
  shower 0 ⟨∅, 0, fun _ => 0, fun _ _ => 1⟩ (makers r L) Nilas.Witness.blank 0 φ
/-- At each row and for any weights this adversary meets the caps with 17 moves, one of them for seeds, and the rules with no query. With certainty both
requests are answered, and party 0 holds a deal in which lot 2 of each honest dealer is spare. -/
def Reached : Prop := ∀ r ∈ rows, ∀ L < 2 ^ 16, ∀ k ≤ 16, ∀ φ, (wider r L).Ok ∧ 2 ≤ (wider r L).Λ ∧ #(wider r L).C ≤ (wider r L).G.f ∧
  Capped (F := wider r L) (honest r L k φ) ⟨⟨17, 2 ^ 33, 0, 2 ^ 20⟩, 1⟩ ∧ (Rules.counted 0).Bounds Full.Move.isHash (honest r L k φ) ∧
  Full.chance (honest r L k φ) (fun e => e.f.terms = [1] ∧ ∃ d, e.s.HoldsDeal 0 0 d ∧ ∀ i ∉ (wider r L).C, d.Spare i 2) = 1

/-- The oracles of the base game (lean/RangeKeys/Statement/Game.lean), read from those of the game with seeds. -/
def routed (g : (z : Full.Point G X) → z.Ans) : Oracles G
  | .h x => g (.h x) | .g e op => g (.g e op)
  | .coins e => ⟨X.shape e.2.2 (g (.draw e (g (.seed e)).1)).1, (g (.draw e (g (.seed e)).1)).2, g (.coef e)⟩
theorem base_served {α : Type} (a : Rho × Mat) (sk : Party G → G.Γ.SK) (u) (p : Player G α) : ∀ s,
    (p.via fun x => call (R := Full.Move.Reply (X := X)) (.base x)).serve (Full.host a sk) (s, u) =
      (fun y => (y.1, y.2, u)) <$> ((p.serve (host a) s).via (RangeKeys.below a.2 sk)).via Full.route := by
  induction p with
  | ret _ => exact fun _ => rfl
  | draw l k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    intro s
    change Full.host a sk (.base x) (s, u) >>= _ = _ <$> Prog.via _ (Prog.via _ (host a x s >>= _))
    rw [Common.via_bind, Common.via_bind, Full.host, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun y => ih y.1 y.2)
variable {κ : Fin G.U} {g : Oracles G} {a : Rho × Mat}
theorem runs_each {x : Ask G} {v : Party G → x.Value} {T : Party G → State G → Prop} (up : ∀ l s s', s.Le s' → T l s → T l s')
    (h : ∀ l s, Leaves (fun y => y.1 ≠ none → T l y.2) (act s κ l a x)) (ls : List (Party G)) :
    ∀ {s s'}, RangeKeys.Witness.Runs g a κ (ls.map fun l => ⟨l, x, v l⟩) s s' → ∀ l ∈ ls, T l s' := by
  induction ls with
  | nil => exact fun _ => nofun
  | cons j ls ih =>
    intro s s' r l hl
    obtain ⟨s₁, p, p'⟩ := runs_split (ts := [_]) r
    refine (List.mem_cons.1 hl).elim (fun e => e ▸ up _ _ _ (runs_le p') ?_) (ih p' l)
    generalize e : [(⟨j, x, v j⟩ : Turn G)] = m at p
    cases p with
    | nil => cases e
    | cons h₁ h₂ h₃ =>
      obtain ⟨e₁, rfl⟩ := List.cons.inj e
      cases h₃; cases e₁
      exact RangeKeys.fixed_leaves g (RangeKeys.leaves_via (h j s) (real a.2)) (some (v j), s₁) (by rw [h₂]; exact (PMF.mem_support_pure_iff _ _).2 rfl) nofun
theorem shown {E w} (hG : G.Fit E w) {d : Deal G} {r : ℕ} (P : Fin (r + 1) ↪ Party G) {K : Fin G.D ↪ Party G} (σ : G.Γ.Sig) {l : Party G} (hl : l ∉ G.C) (φ : Full.Weights G X)
    (hd : ∀ i, (d.key i).val < G.ks ∧ (∀ n, G.ks ≤ (d.kept i n).val) ∧ Set.InjOn (d.kept i) (Set.Iio G.ny)) (hP : ∀ i, P i ∉ G.C) (hK : ∀ i, K i ∈ Set.range P)
    {T : Deal G → Prop} (hT : ∀ cm, T { d with counted := G.Cᶜ, cm := cm }) :
    Full.chance (shower κ d K σ l φ) (fun e => e.f.terms = [1] ∧ ∃ d', e.s.HoldsDeal κ l d' ∧ T d') = 1 := by
  refine ShortLived.Witness.sure _ fun g => ?_
  suffices h : RangeKeys.Witness.At g (· = True) ((fun e : Ending G => e.f.terms = [1] ∧ ∃ d', e.s.HoldsDeal κ l d' ∧ T d') <$> Full.game (shower κ d K σ l φ)) from
    PMF.ext fun x => by
      by_cases e : x = True
      · subst e
        rw [PMF.pure_apply_self, PMF.apply_eq_one_iff]
        exact Set.Subset.antisymm h fun x hx => by obtain ⟨y, hy⟩ := PMF.support_nonempty (fixed g _); rw [Set.mem_singleton_iff.1 hx, ← h y hy]; exact hy
      · rw [PMF.pure_apply_of_ne _ _ e, PMF.apply_eq_zero_iff]; exact fun u => e (h x u)
  refine RangeKeys.Witness.At.bind (P := fun e => e.f.terms = [1] ∧ ∃ d', e.s.HoldsDeal κ l d' ∧ T d') ?_ fun e he => RangeKeys.Witness.At.pure (eq_true he)
  refine RangeKeys.Witness.At.any _ fun a => RangeKeys.Witness.At.any _ fun k => ?_
  let g' := routed g
  let body (e : Party G × Lot G) : Dig × Cover G := if e.1 ∈ G.C then 0 else Progress.cover g' a κ e
  let π : Plan G := ⟨{ d with counted := G.Cᶜ, cm := fun j b => (body (j, b)).1 }, r, P, K, ∑ j, (body (K j, d.key (K j))).2.1⟩
  have good (i) : (π.place none i).1 ∉ G.C := by obtain ⟨j, e⟩ := hK i; exact (show K i ∉ G.C from e ▸ hP j)
  have at' (i) : body (π.place none i) = Progress.cover g' a κ (π.place none i) := if_neg (good i)
  obtain ⟨dealt, spare, ko, s₁, r₁, true₁, -⟩ := makesKey G E w hG g' a κ π [] ⟨⟨fun i => mem_compl.2 (hP i), hK⟩, ⟨by
    have := hG.card_le; have := hG.three
    show G.f + 1 ≤ #G.Cᶜ; rw [card_compl, Fintype.card_fin]; omega, hd⟩, fun i => congrArg Prod.fst (at' i)⟩ (fun i _ hi b => congrArg Prod.fst (if_neg hi))
    (by show ∑ j, (body (K j, d.key (K j))).2.1 = _; exact sum_congr rfl fun i _ => by rw [← at' i]; rfl)
  obtain ⟨_, r₁, -⟩ := runs_split r₁; obtain ⟨_, r₁, -⟩ := runs_split r₁; obtain ⟨_, r₁, -⟩ := runs_split r₁; obtain ⟨s₃, r₁, -⟩ := runs_split r₁
  obtain ⟨_, r₁, p₃⟩ := runs_split r₁; obtain ⟨_, p₁, p₂⟩ := runs_split r₁
  have made : s₃.dealt κ l := ((runs_le p₃).dealt _ _ <| (runs_le p₂).dealt _ _ <| runs_each (T := fun l s => s.dealt κ l) (fun _ _ _ h => h.dealt _ _) (fun j s => by
    rw [act]; split_ifs
    exacts [fun h => absurd rfl h, RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ _ => by simp]) _ p₁ l (mem_toList.2 (mem_compl.2 hl)))
  have held (j) (hj : j ∉ G.C) : (s₃.proc κ j).deal = some π.deal := runs_each (T := fun l s => (s.proc κ l).deal = some π.deal) (fun _ _ _ h => (h.proc _ _).deal _) (fun j s => by
    rw [act]; split_ifs
    exacts [fun _ => by simp [State.put], fun h => absurd rfl h]) _ p₃ j (mem_toList.2 (mem_compl.2 hj))
  have holds : s₃.HoldsDeal κ l π.deal := ⟨held l hl, quorum_all held⟩
  replace p₂ := (List.map_congr_left (f := Progress.taking π.deal) (g := fun x => (⟨x.1, .take x.2, ()⟩ : Turn G)) (l := G.Cᶜ.toList ×ˢ G.Cᶜ.toList) fun x hx =>
    if_neg (mem_compl.1 (mem_toList.1 (List.mem_product.1 hx).2))) ▸ p₂
  have seen : (fun j b => (((if j ∈ G.Cᶜ.toList then some (dealt j) else none).elim 0 (·.1 b) : Dig × Cover G)).1) = fun j b => (body (j, b)).1 :=
    funext₂ fun j b => by by_cases c : j ∈ G.C <;> simp [body, c, true₁]
  have run : Progress.sem (host a) (fun i => (k i).2) g' a.2 (opening κ d) .empty = .pure ((), s₃) := by
    rw [opening, sem_then (sem_gather _ p₁), sem_then (sem_asks (ok := fun _ => True) (fun _ _ _ _ => rfl) p₂ fun _ _ => trivial), seen, sem_then (sem_gather _ p₃)]
    rfl
  refine RangeKeys.Witness.At.bind (P := fun y => y.1.terms = [1] ∧ y.2.1 = s₃) ?_ fun y hy => RangeKeys.Witness.At.any _ fun _ => RangeKeys.Witness.At.pure ⟨hy.1, π.deal, hy.2 ▸ holds, hT _⟩
  rw [shower, Common.serve_seq]
  refine RangeKeys.Witness.At.bind (P := (· = ((), s₃, ∅))) (RangeKeys.Witness.At.of_eq ?_ rfl) ?_
  · rw [base_served, Hop.fixed_map, fixed_via g (u := g') fun z => by cases z <;> rfl]
    exact (congrArg (PMF.map _) run).trans (PMF.pure_map ..)
  rintro _ rfl
  rw [Common.serve_seq, Common.serve_call, Full.host, held l hl]
  simp only [hl, holds, not_false_eq_true, and_self, if_true, bind_map_left]
  refine RangeKeys.Witness.At.any _ fun _ => ?_
  rw [Common.serve_seq, Common.serve_call, Full.host, if_pos ⟨made, Set.notMem_empty _⟩]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  exact RangeKeys.Witness.At.any _ fun _ => RangeKeys.Witness.At.any _ fun _ => RangeKeys.Witness.At.any _ fun _ => fun y hy => by
    rw [show y = _ from (PMF.mem_support_pure_iff _ _).1 hy]
    exact ⟨by simp, rfl⟩
theorem calls_shower {o : Full.Move G X → Bool} {n m m' : ℕ} {d : Deal G} {K σ l φ} (h : ∀ j x, (x = .deal ∨ (∃ i, x = .take i) ∨ ∃ d', x = .echoDeal d' ∧ d'.kept = d.kept) → (o (.base (.ask κ j x))).toNat ≤ n)
    (h₁ : (o (.seeds κ l)).toNat ≤ m) (h₂ : (o (.scores κ l φ)).toNat ≤ m') (i) : (shower κ d K σ l φ i).Calls o ((2 * #G.Cᶜ + #G.Cᶜ * #G.Cᶜ) * n + (m + m')) := by
  have one {x : Ask G} (e : x = .deal ∨ (∃ i, x = .take i) ∨ ∃ d', x = .echoDeal d' ∧ d'.kept = d.kept) := length_toList G.Cᶜ ▸ calls_gather (o := fun y => o (.base y)) (fun j => h j x e) G.Cᶜ.toList
  have two := calls_asks (κ := κ) (o := fun y => o (.base y)) (n := n) ((G.Cᶜ.toList ×ˢ G.Cᶜ.toList).map fun x => ⟨x.1, .take x.2, ()⟩) fun t ht => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
    exact h _ _ (.inr (.inl ⟨_, rfl⟩))
  rw [List.length_map, List.length_product, length_toList] at two
  have all : (opening κ d).Calls (fun y => o (.base y)) ((2 * #G.Cᶜ + #G.Cᶜ * #G.Cᶜ) * n) := by
    refine ((one (.inl rfl)).bind fun _ => two.bind fun _ => (one (by exact .inr (.inr ⟨_, rfl, rfl⟩))).bind fun _ => Prog.Calls.pure _ 0).mono (le_of_eq (by ring))
  have lift {α : Type} : ∀ {p : Player G α} {j}, p.Calls (fun y => o (.base y)) j → (p.via fun x => call (R := Full.Move.Reply (X := X)) (.base x)).Calls o j := fun {p} => by
    induction p with
    | ret => exact fun _ => trivial
    | draw _ _ ih => exact fun u b => ih b (u b)
    | ask _ _ ih => exact fun u => ⟨u.1, fun y => ih y (u.2 y)⟩
  exact (lift all).bind fun _ => ((Prog.Calls.call _).mono h₁).bind fun _ => (((Prog.Calls.call _).mono h₂).bind fun _ => Prog.Calls.pure _ 0).mono (Nat.add_zero _).le
theorem leaves_shower {d : Deal G} {K σ l} {φ : Full.Weights G X} (i) : Leaves (fun f => ∃ y, y.length ≤ 1 ∧ f = ⟨.of i.1 0, y, K, fun _ => σ, [], []⟩) (shower κ d K σ l φ i) := by
  unfold shower
  iterate 3 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
  exact ⟨_, by split_ifs <;> simp, rfl⟩
theorem reached : Reached := fun r hr L hL k hk φ => by
  have one : ∀ r ∈ rows, 1 ≤ r.cap := by decide +kernel
  have ok : (wider r L).Ok := ⟨hr, (by decide : 1 ≤ 4), (by decide : 4 ≤ 128), (by decide : 1 < 2 ^ 64), one r hr, (by decide : 3 ≤ 2 ^ 13), (by decide : 1 ≤ 2 ^ 13),
    (by decide : 1 < 2 ^ 13), hL, Nat.zero_le _⟩
  have D : (wider r L).G.D = 2 := by simp [Setting.D, Setting.f]
  have few : #(wider r L).C ≤ (wider r L).G.f := by simp [Setting.f]
  have three : #(wider r L).G.Cᶜ = 3 := (by decide : #({3} : Finset (Fin 4))ᶜ = 3)
  obtain ⟨E, hG⟩ := fit_of ok few
  have sure := shown (κ := 0) (d := ⟨∅, 0, fun _ => 0, fun _ _ => 1⟩) (r := 2) hG (Fin.castLEEmb (by decide : 3 ≤ 4)) (K := makers r L) Nilas.Witness.blank (l := 0) (by decide : (0 : Fin 4) ∉ ({3} : Finset (Fin 4))) φ
    (fun _ => ⟨Nat.one_pos, fun _ => le_rfl, fun a (ha : a < 1) b (hb : b < 1) _ => by omega⟩)
    (by decide : ∀ i : Fin 3, Fin.castLE (by decide : 3 ≤ 4) i ∉ ({3} : Finset (Fin 4))) (fun i => ⟨⟨i.val, by have := i.isLt; omega⟩, rfl⟩)
    (T := fun d => ∀ i ∉ (wider r L).C, d.Spare i 2) fun _ i hi => ⟨mem_compl.2 hi, (by decide : (2 : Fin 3) ≠ 0), fun _ _ => (by decide : (2 : Fin 3) ≠ 1)⟩
  refine ⟨ok, (by decide : 2 ≤ 3), few, ⟨⟨fun i => ?_, fun i => leaves_wider (by rintro _ ⟨_, _, rfl⟩; exact le_rfl) (leaves_shower i)⟩, fun i => ⟨?_, ?_, leaves_wider ?_ (leaves_shower i)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 0 fun i => ?_, sure⟩
  · exact ((calls_shower (n := 1) (m := 1) (m' := 1) (fun _ _ _ => le_rfl) le_rfl le_rfl i).mono (by rw [three])).law
  · exact ((calls_shower (n := 0) (m := 1) (m' := 0) (fun _ _ _ => le_rfl) le_rfl le_rfl i).mono (by rw [Nat.mul_zero])).law
  · have z {y : Full.Move (wider r L).G (deals (wider r L) k)} (h : (code y).size ≤ 2 ^ 33) (h' : Neat y) : (!y.isHash && decide (2 ^ 33 < (code y).size ∨ ¬ Neat y)).toNat ≤ 0 :=
      (congrArg Bool.toNat (Bool.and_eq_false_iff.2 (.inr (decide_eq_false (not_or.2 ⟨not_lt.2 h, not_not.2 h'⟩))))).le
    have small (l : Fin 4) (t : ℕ) (ht : t < 2 ^ 2) (v : Val) (j : ℕ) (h : j < 2 ^ 4) (e : v.size ≤ 8) :
        (pair (num t) (pair (num 2) (pair (code (0 : Fin 1)) (pair (code l) (pair (num j) v))))).size ≤ 2 ^ 33 := by
      have := Nat.size_le.2 h; have := Nat.size_le.2 ht; have : (code l).size ≤ 3 := Nilas.size_nat (k := 2) l.isLt
      have : (code (0 : Fin 1)).size = 1 := rfl
      simp only [Val.size, show Nat.size 2 = 2 by decide]; omega
    have h₁ := z (y := .seeds 0 0) (small 0 3 (by decide) _ 4 (by decide) (by decide)) trivial
    have h₂ := z (y := .scores 0 0 φ) (scores_size ok hk 0 0 φ) trivial
    refine ((calls_shower (o := fun y => !y.isHash && decide (2 ^ 33 < (code y).size ∨ ¬ Neat y)) (n := 0) (m := 0) (m' := 0) (fun l x h => ?_) h₁ h₂ i).mono (by rw [Nat.mul_zero])).law
    rcases h with rfl | ⟨j, rfl⟩ | ⟨d, rfl, e⟩
    · exact z (y := .base (.ask 0 l .deal)) (small l 0 (by decide) _ 0 (by decide) (by decide)) trivial
    · exact z (y := .base (.ask 0 l (.take j))) (small l 0 (by decide) (code j) 1 (by decide) ((Nilas.size_nat (k := 2) j.isLt).trans (by decide))) trivial
    · have := (Range.Witness.admits _ ok 0 l).1 d
      exact z (y := .base (.ask 0 l (.echoDeal d))) ((Nat.add_le_add_right (Nat.add_le_add_left this 1) 1).trans (by decide)) fun j m _ => by rw [e]
  · rintro _ ⟨y, hy, rfl⟩
    have b := Nilas.Witness.size_sig (s := Nilas.Witness.blank) (Nat.zero_le _); have d := Ladder.size_mat i.1.2
    have e : (code i.1.1).size ≤ 258 := Small.out (α := Fin 32 → Fin 256) _
    have f : (code (high 0)).size ≤ 20000 := (Small.out (high 0)).trans (by decide +kernel)
    have n : (code ([] : Bytes)).size ≤ 2 := by decide +kernel
    have n' : (code y).size ≤ 10 := by rw [bytes_size]; omega
    have k : (code (makers r L : _ → Fin 4)).size ≤ 9 := (Nilas.size_fn (b := 3) (f := (makers r L : _ → Fin 4)) fun j => Nilas.size_nat (k := 2) (makers r L j).isLt).trans (by rw [D])
    have v : (code (fun _ : Fin (wider r L).G.D => Nilas.Witness.blank)).size ≤ 80003 := (Nilas.size_fn (b := 40000) fun _ => b).trans (by rw [D])
    have l : (code ([] : List Sig)).size = 1 := rfl
    have all (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : Val) : (pair (pair x₁ (pair x₂ x₃)) (pair x₄ (pair x₅ (pair x₆ (pair x₇ x₈))))).size =
      x₁.size + x₂.size + x₃.size + x₄.size + x₅.size + x₆.size + x₇.size + x₈.size + 7 := by simp only [Val.size]; omega
    exact (all (code i.1.1) (code i.1.2) (code (high 0)) (code y) (code (makers r L : _ → Fin 4)) (code (fun _ : Fin (wider r L).G.D => Nilas.Witness.blank))
      (code ([] : Bytes)) (code ([] : List Sig))).trans_le (show _ ≤ 2 ^ 20 by omega)
  · exact ((calls_shower (n := 0) (m := 0) (m' := 0) (fun _ _ _ => le_rfl) le_rfl le_rfl i).mono (by rw [Nat.mul_zero])).law
end Cost.Range.Seeds.Witness
