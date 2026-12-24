import Seed.Proof.PhaseKemFalse
import Seed.Proof.PhaseKemPair
/-! # A jammed replay needs a key seed and coins that fail, among those that calls and rounds read -/
namespace Seed.Phase.Host
open Classical
variable {F : Type} [Field F] {τ : Types} {g : Host F τ} {σ : Scene F τ}
attribute [local irreducible] out in
theorem jammed_step {a : Act F τ} (h : (g.step σ a).jammed) : σ.jammed ∨ ∃ j x, a = .round j x ∧ g.Jammed σ j x := by
  rcases a with j | j | ⟨j, x⟩ | t <;> rw [step] at h
  · split_ifs at h <;> exact .inl h
  · exact .inl h
  · split at h
    · exact .inl h
    · exact (Bool.or_eq_true_iff.1 h).imp_right fun a => ⟨j, x, rfl, of_decide_eq_true a⟩
  · split_ifs at h <;> exact .inl h
end Seed.Phase.Host
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct α : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  {kem : Kem Sd Cn EK DK Ct K}
def newKeys (sd : Name F f → F → Bs) (σ : Scene F w.τ) : KCall w.toCore → List (KeyAt F Bs f)
  | .act (.round j x) => ((rn σ j x).1, j, sd (rn σ j x).1 j) ::
      w.base.committee.toList.filterMap fun i => (seeds σ j x i).map ((rn σ j x).1, i, ·)
  | .peek (.keySeed a) => [a] | _ => []
def newCoins (sd : Name F f → F → Bs) (σ : Scene F w.τ) : KCall w.toCore → List (CoinAt F Bs EK f)
  | .act (.round j x) => w.base.committee.toList.map (rn σ j x, j, sd (rn σ j x).1 j, ·) ++
      (w.base.committee ×ˢ w.base.committee).toList.filterMap fun p => (seeds σ j x p.1).map (rn σ j x, p.1, ·, p.2)
  | .peek (.coins a) => [a] | _ => []
def putKey (y : Drawn w Sd Cn) (a : KeyAt F Bs f) (g : Sd) : Drawn w Sd Cn :=
  ((y.1.1, fun b => if b = a then g else y.1.2.1 b, y.1.2.2), y.2)
def putCoins (y : Drawn w Sd Cn) (a : CoinAt F Bs EK f) (g : Cn) : Drawn w Sd Cn :=
  ((y.1.1, y.1.2.1, fun b => if b = a then g else y.1.2.2 b), y.2)

variable {W : World w Sd Cn} {σ : Scene F w.τ} {u : KCall w.toCore} {xs ys : List (KCall w.toCore)} {y : Drawn w Sd Cn} {o : Op w}
  {j : F} {x : Inbox F w.τ} {N : ℕ}
theorem key_new (ht : Sane W σ) {sd i s} (h : seeds σ j x i = some s) :
    ((rn σ j x).1, i, s) ∈ newKeys sd σ (.act (.round j x)) :=
  List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨i, mem_toList.2 (seeds_sig ht h).1, by rw [h]; rfl⟩)
theorem coins_new (ht : Sane W σ) {sd i s l ek} (h : seeds σ j x i = some s) (h' : (rn σ j x).2 l = some ek) :
    (rn σ j x, i, s, l) ∈ newCoins sd σ (.act (.round j x)) := List.mem_append_right _ (List.mem_filterMap.2
  ⟨(i, l), mem_toList.2 (mem_product.2 ⟨(seeds_sig ht h).1, listed_mem ht h'⟩), by rw [h]; rfl⟩)
theorem Reads.new (h : Reads W σ u o) (ht : Sane W σ) :
    (∀ n i t, o = .pk n i t ∨ (∃ d, o = .dec n i t d) → (n, i, W.at' n i t) ∈ newKeys W.x.1 σ u) ∧
      ∀ ek r i t l, o = .enc ek r i t l → (r, i, W.at' r.1 i t, l) ∈ newCoins W.x.1 σ u := by
  refine ⟨fun n i t e => ?_, fun ek r i t l e => ?_⟩
  · rcases e with e | ⟨_, e⟩ <;> cases h <;> cases e <;> first | exact List.mem_cons_self | exact key_new ht ‹_›
  · cases h <;> cases e
    · exact List.mem_append_left _ (List.mem_map.2 ⟨_, mem_toList.2 (listed_mem ht ‹_›), rfl⟩)
    · exact coins_new ht ‹_› ‹_›
theorem alike_putKey (ht : Sane (RW kem y) σ) {a g} (h : a ∉ newKeys y.1.1 σ u) :
    Akin (RW kem y) (RW kem (putKey y a g)) σ u := by
  refine ⟨fun o ho => ?_, ?_⟩
  · cases o with
    | pk n i t => exact congrArg (fun s => (kem.keygen s).1) (if_neg fun e => h
        (by rw [← e]; exact (ho.new ht).1 n i t (.inl rfl)))
    | dec n i t d => exact agree_dec rfl (congrArg (fun s => kem.decaps (kem.keygen s).2 d)
        (if_neg fun e => h (by rw [← e]; exact (ho.new ht).1 n i t (.inr ⟨d, rfl⟩))))
    | enc => exact agree_enc rfl rfl
    | vals => exact ⟨rfl, rfl⟩
    | val => exact fun _ _ _ _ => rfl
  · rcases u with (_ | _ | ⟨j, x⟩ | _) | (⟨r, i, s⟩ | b | b | ⟨n, i⟩ | _) | _ | _ <;> try trivial
    · exact fun _ => rfl
    · exact if_neg fun e => h (by rw [← e]; exact List.mem_cons_self)
    · exact .inl rfl
theorem alike_putCoins (ht : Sane (RW kem y) σ) {a g} (h : a ∉ newCoins y.1.1 σ u) :
    Akin (RW kem y) (RW kem (putCoins y a g)) σ u := by
  refine ⟨fun o ho => ?_, ?_⟩
  · cases o with
    | enc ek r i t l => exact agree_enc rfl (congrArg (kem.encaps ek)
        (if_neg fun e => h (by rw [← e]; exact (ho.new ht).2 ek r i t l rfl)))
    | pk => rfl
    | dec => exact agree_dec rfl rfl
    | vals => exact ⟨rfl, rfl⟩
    | val => exact fun _ _ _ _ => rfl
  · rcases u with (_ | _ | ⟨j, x⟩ | _) | (⟨r, i, s⟩ | b | b | ⟨n, i⟩ | _) | _ | _ <;> try trivial
    · exact fun _ => rfl
    · exact if_neg fun e => h (by rw [← e]; exact List.mem_cons_self)
    · exact .inl rfl
theorem jammed_after (h : (W.after xs).jammed) :
    ∃ j x ys, .act (.round j x) :: ys <:+ xs ∧ Jam W (W.after ys) j x := by
  induction xs with
  | nil => cases h
  | cons u xs ih =>
    have old : (W.after xs).jammed → ∃ j x ys, .act (.round j x) :: ys <:+ u :: xs ∧ Jam W (W.after ys) j x :=
      fun a => let ⟨j, x, ys, b, c⟩ := ih a; ⟨j, x, ys, b.trans (List.suffix_cons _ _), c⟩
    rcases u with a | _ | _ | _ <;> try exact old h
    rcases Host.jammed_step (g := host w W.x.1 (W.kem (.act a)) W.z) h with b | ⟨j, x, rfl, b⟩
    · exact old b
    · exact ⟨j, x, xs, List.suffix_rfl, jam_iff.1 b⟩
theorem jammed_le (hN : #w.base.committee ≤ N) (𝒜 : KAdversary w.toCore Sd Cn α) (q n : ℕ)
    (hq : 𝒜.Calls (fun _ => true) q) (hn : 𝒜.Calls roundCall n) :
    kPlay kem 𝒜 (fun _ _ σ => σ.jammed) ≤ (q + (N + 1) * n) * (q + (N + 1) ^ 2 * n) * kem.fails := by
  have same : ∀ (y y' : Drawn w Sd Cn) xs, y'.1.1 = y.1.1 → y'.2 = y.2 →
      (∀ u ys, u :: ys <:+ xs → Akin (RW kem y) (RW kem y') ((RW kem y).after ys) u) →
      (∀ u ys, u :: ys <:+ xs → krep kem y' ys u = krep kem y ys u) ∧ ∀ ys, ys <:+ xs →
        newKeys y'.1.1 ((RW kem y').after ys) = newKeys y.1.1 ((RW kem y).after ys) ∧
        newCoins y'.1.1 ((RW kem y').after ys) = newCoins y.1.1 ((RW kem y).after ys) := fun y y' xs e e' al =>
    ⟨fun u ys a => ans_congr (W := RW kem y) (W' := RW kem y') (congrArg (·.2.2) e') fun v zs b => al v zs (b.trans a),
      fun ys a => by
        rw [after_congr (W := RW kem y) (W' := RW kem y') (congrArg (·.2.2) e') fun v zs b => al v zs (b.trans a), e]
        exact ⟨rfl, rfl⟩⟩
  have := Tree.pairs_le (krep kem) (fun y : Drawn w Sd Cn => y.1.2.1) (·.1.2.2) putKey putCoins
    (fun y xs => newKeys y.1.1 ((RW kem y).after xs)) (fun y xs => newCoins y.1.1 ((RW kem y).after xs)) (Fails kem)
    roundCall (N + 1) ((N + 1) ^ 2) (fun _ _ _ => if_pos rfl) (fun y a g => Prod.ext
        (Prod.ext rfl (Prod.ext (funext fun b => by
      simp only [putKey]; split_ifs with e <;> [rw [e]; rfl]) rfl)) rfl) (fun _ _ _ => rfl) (fun _ _ _ => if_pos rfl)
    (fun y a g => Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun b => by
      simp only [putCoins]; split_ifs with e <;> [rw [e]; rfl]))) rfl) (fun _ _ _ => rfl)
    (fun y xs a g h => same y _ xs rfl rfl fun u ys b => alike_putKey tidy_after fun c => h (Tree.mem_visited b c))
    (fun y xs a g h => same y _ xs rfl rfl fun u ys b => alike_putCoins tidy_after fun c => h (Tree.mem_visited b c))
    (fun y xs u => by
      rcases u with (_ | _ | ⟨j, x⟩ | _) | (_ | _ | _ | _ | _) | _ | _ <;> try exact Nat.zero_le _
      · exact Nat.succ_le_succ ((List.length_filterMap_le _ _).trans (length_toList _ ▸ hN))
      · exact le_rfl)
    (fun y xs u => by
      rcases u with (_ | _ | ⟨j, x⟩ | _) | (_ | _ | _ | _ | _) | _ | _ <;> try exact Nat.zero_le _
      · rw [newCoins, List.length_append, List.length_map, length_toList]
        refine (add_le_add hN ((List.length_filterMap_le _ _).trans ((length_toList _).trans_le
          ((card_product _ _).trans_le (Nat.mul_le_mul hN hN))))).trans ?_
        change _ ≤ (N + 1) ^ 2
        nlinarith
      · exact le_rfl) 𝒜 q n hq hn
  rw [kPlay_eq]
  refine (Tree.toReal_mono' _ _ fun _ y xs h => ?_).trans (this.trans_eq (by push_cast; rfl))
  obtain ⟨j, x, ys, a, -, i, l, s, s', b1, b2, -, b3, -, b4⟩ := jammed_after h
  exact ⟨_, Tree.mem_visited a (key_new tidy_after b2), _, Tree.mem_visited a (coins_new tidy_after b1 b3), b4⟩
end Seed.Phase.Real
