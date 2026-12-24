import Graupel.Adaptive.Keygen.Proof.RoundsKeyed.Games
import Graupel.Adaptive.Keygen.Proof.Wire.KeyTop
/-! # All rounds under keys: guessed keys, keys that meet and collisions of the hash -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsKeyed
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Graupel.Keygen.Links (Coins CoinInput Use Tools)
open Graupel.Keygen.Links.Tables (Clash)
open Keyed (Keeps keeps_all pairOf hits broken_le hits_le mean_at one_value card_Digest kept_eq)
open Net (Base mean_draws)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {T N : ℕ} {J : Rounds.Joint N} {m : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {K : Keys m}

/-! ## Two cells at one point of the oracle -/
theorem hashed_eq {x x' : Keygen.Links.Input J.late.Name J.late.Hist} {a a'} (e : J.late.hashed x = J.late.hashed x')
    (no : ∀ d d', Reads (m := m) d (.inl (.inr (.inr (.inl (a, x))))) → Reads (m := m) d' (.inl (.inr (.inr (.inl (a', x'))))) →
      J.late.digest d = J.late.digest d' → d = d') : x = x' := by
  refine Keyed.hashed_eq (Λ := J.late) (n := default) (n' := default) e fun d d' r r' => no d d' ?_ ?_
  · obtain ⟨_, _, u⟩ := x; cases u <;> exact r
  · obtain ⟨_, _, u⟩ := x'; cases u <;> exact r'
theorem label_eq {d d' : (joint J m).late.Drawn J.late.Hist} (e : (label J m d).2 = (label J m d').2)
    (no : ∀ a a', Reads (m := m) a (.inl (.inr (.inr (.inr d)))) → Reads (m := m) a' (.inl (.inr (.inr (.inr d')))) →
      J.late.digest a = J.late.digest a' → a = a') : d = d' := by
  cases d <;> cases d' <;> simp only [label, Prod.mk.injEq, reduceCtorEq, and_false, and_true, true_and, CoinInput.errorKey.injEq,
    CoinInput.opening.injEq, CoinInput.coinKey.injEq] at e
  · rw [e.1, (Prod.mk.inj (no (_, []) (_, []) rfl rfl e.2)).1]
  · rw [e.1, no _ _ (.inl rfl) (.inl rfl) e.2.2, (Prod.mk.inj (no (_, []) (_, []) (.inr rfl) (.inr rfl) e.2.1)).1]
  · rw [e.1, no _ _ (.inl rfl) (.inl rfl) e.2.2.1, (Prod.mk.inj (no (_, []) (_, []) (.inr rfl) (.inr rfl) e.2.1)).1, e.2.2.2]
  · rw [e.1, no _ _ rfl rfl e.2.1, e.2.2]
variable (J m) in
abbrev Kept := Tab (Two (Inner.Ans J m) fun _ : Own => Coins)
def Met (t : Kept J m) (d : J.late.Hist) : Prop := ∃ z, t (.inl z) ≠ none ∧ Reads d z
def Collides (t : Kept J m) : Prop := ∃ p : J.late.Hist × J.late.Hist, Met t p.1 ∧ Met t p.2 ∧ p.1 ≠ p.2 ∧ J.late.digest p.1 = J.late.digest p.2
def Meets (K : Keys m) : Prop := ∃ p a b, a ≠ b ∧ K.1 p a = K.1 p b
theorem name_eq (apart : ¬ Meets K) {p} {a a' : Naming m} (e : a.elim (K.1 p) id = a'.elim (K.1 p) id)
    (h : a.isLeft ∨ ∃ k, a = .inr k ∧ ∀ x, K.1 p x ≠ k) (h' : a'.isLeft ∨ ∃ k, a' = .inr k ∧ ∀ x, K.1 p x ≠ k) : a = a' := by
  rcases a with v | k <;> rcases a' with v' | k'
  · exact congrArg _ (by_contra fun ne => apart ⟨p, v, v', ne, e⟩)
  · obtain ⟨_, q, r⟩ := h'.resolve_left nofun; cases q; exact absurd e (r v)
  · obtain ⟨_, q, r⟩ := h.resolve_left nofun; cases q; exact absurd e.symm (r v')
  · exact congrArg _ e
theorem clash_cases {t : Kept J m} (e : Clash (spot K) t) : Meets K ∨ ¬ (∀ z, t z ≠ none → Neat K z) ∨ Collides t := by
  by_contra no
  obtain ⟨apart, neat, fresh⟩ : ¬ Meets K ∧ (∀ z, t z ≠ none → Neat K z) ∧ ¬ Collides t := by tauto
  obtain ⟨x, x', l, l', ne, e⟩ := e
  have same {z z'} (a : t (.inl z) ≠ none) (b : t (.inl z') ≠ none) (d d') (r : Reads d z) (r' : Reads d' z')
      (q : J.late.digest d = J.late.digest d') : d = d' := by_contra fun n => fresh ⟨(d, d'), ⟨z, a, r⟩, ⟨z', b, r'⟩, n, q⟩
  have own {d : (joint J m).late.Drawn J.late.Hist} {u} (a : t (.inr u) ≠ none)
      (q : (K.2 (label J m d).2.1 (label J m d).1, (label J m d).2) = u) : False := neat _ a (by subst q; exact congrArg (K.2 _) (kind_label d))
  rcases x with ((z | y | ⟨⟨a, p⟩, x⟩ | d) | ⟨⟨a, p⟩, y⟩) | u <;> rcases x' with ((z' | y' | ⟨⟨a', p'⟩, x'⟩ | d') | ⟨⟨a', p'⟩, y'⟩) | u' <;>
    simp only [spot, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · exact ne (by rw [e])
  · exact ne (by rw [e])
  · obtain rfl := hashed_eq (congrArg Prod.snd e) (same l l')
    have h := neat _ l; have h' := neat _ l'
    obtain rfl := name_eq apart (congrArg Prod.fst e) (h.imp (·.1) fun ⟨k, q, _, r⟩ => ⟨k, q, r⟩) (h'.imp (·.1) fun ⟨k, q, _, r⟩ => ⟨k, q, r⟩)
    rcases h with ⟨q, rfl⟩ | ⟨k, rfl, q, -⟩ <;> rcases h' with ⟨q', rfl⟩ | ⟨k', r, q', -⟩
    · exact ne rfl
    · rw [r] at q; cases q
    · cases q'
    · cases Prod.swap_injective (q.trans q'.symm); exact ne rfl
  · exact ne (by rw [label_eq (d := d) (d' := d') (Prod.mk.inj e).2 (same l l')])
  · exact own l' e
  · obtain ⟨i, j, j', d, x⟩ := y
    obtain ⟨_, _, _, d', _⟩ := y'
    obtain ⟨k, q⟩ := Prod.mk.inj e
    simp only [hashed, Prod.mk.injEq] at q
    obtain ⟨rfl, rfl, rfl, q, rfl⟩ := q
    obtain rfl : d = d' := List.map_injective_iff.2 Sum.inl_injective (congrArg Prod.snd (same l l' _ _ rfl rfl q))
    obtain ⟨rfl, h⟩ := neat _ l
    obtain ⟨rfl, h'⟩ := neat _ l'
    cases name_eq apart k h h'
    exact ne rfl
  · exact own l e.symm
  · exact ne (by rw [e])

/-! ## Hidden keys -/
def mix (C : Finset Party) (K K' : Keys m) : Keys m :=
  (fun p => if p.1 ∈ C ∨ p.2 ∈ C then K.1 p else K'.1 p, fun i => if i ∈ C then K.2 i else K'.2 i)
theorem mix_mix (C : Finset Party) (K K' : Keys m) : mix C (mix C K K') (mix C K' K) = K := by
  refine Prod.ext (funext fun p => ?_) (funext fun i => ?_) <;> simp only [mix] <;> split_ifs <;> rfl
theorem remix (C : Finset Party) (φ : Keys m → ℝ≥0∞) :
    mean (unif (Keys m)) φ = mean (unif (Keys m)) fun K => mean (unif (Keys m)) fun K' => φ (mix C K K') := by
  let f (y : Keys m × Keys m) : Keys m × Keys m := (mix C y.1 y.2, mix C y.2 y.1)
  have inv : Involutive f := fun y => Prod.ext (mix_mix C y.1 y.2) (mix_mix C y.2 y.1)
  exact (mean_congr _ fun K _ => (mean_const _ _).symm).trans ((mean_unif_prod fun y : Keys m × Keys m => φ y.1).symm.trans
    ((mean_unif_equiv inv.toPerm fun y => φ y.1).symm.trans (mean_unif_prod ..)))
theorem nested {C C' : Finset Party} (s : C ⊆ C') (K K' K'' : Keys m) : mix C K (mix C' K' K'') = mix C' (mix C K K') K'' := by
  refine Prod.ext (funext fun p => ?_) (funext fun i => ?_) <;> simp only [mix] <;> split_ifs with a b <;>
    first | rfl | exact absurd (a.imp (@s _) (@s _)) b | exact absurd (s a) b
theorem rare_pair (C : Finset Party) (K : Keys m) (p k) : mean (unif (Keys m)) (fun K' =>
    ind (¬ (p.1 ∈ C ∨ p.2 ∈ C) ∧ ∃ b, (mix C K K').1 p b = k)) ≤ (true.toNat : ℝ≥0∞) * ((m + 1 : ℕ) / 2 ^ 256) := by
  have step (K' : Keys m) : (¬ (p.1 ∈ C ∨ p.2 ∈ C) ∧ ∃ b, (mix C K K').1 p b = k) → ∃ b ∈ univ, K'.1 p b = k := fun ⟨l, b, e⟩ =>
    ⟨b, mem_univ _, (congrFun (if_neg l) b).symm.trans e⟩
  refine (mean_mono _ fun K' _ => ind_mono (step K')).trans ((mean_ind_exists_le ..).trans ?_)
  have one (b : Fin (m + 1)) : mean (unif (Keys m)) (fun K' => ind (K'.1 p b = k)) ≤ 1 / 2 ^ 256 := by
    rw [mean_unif_prod]
    simp only [mean_const]
    rw [mean_at p fun f : Fin (m + 1) → Key => ind (f b = k), mean_at b fun f => ind (f = k), ← Keygen.Links.card_Key]
    exact one_value k
  refine (sum_le_sum fun b _ => one b).trans ?_
  simp [div_eq_mul_inv]
def isKeyed : Call T J m F → Bool | .pair .. | .own .. | .tag .. => true | _ => false
theorem rare (x : Call T J m F) (C : Finset Party) (K : Keys m) :
    mean (unif (Keys m)) (fun K' => ind (Hit (mix C K K') x C)) ≤ (isKeyed x).toNat * ((m + 1 : ℕ) / 2 ^ 256) := by
  cases x with
  | pair k y => exact rare_pair ..
  | tag k y => exact rare_pair ..
  | own k d =>
    have step (K' : Keys m) : Hit (T := T) (F := F) (mix C K K') (.own k d) C → K'.2 (label J m d).2.1 (label J m d).1 = k := fun ⟨l, e⟩ =>
      (congrFun (if_neg l) _).symm.trans e
    refine (mean_mono _ fun K' _ => ind_mono (step K')).trans ?_
    rw [mean_unif_prod]
    refine mean_le _ fun _ _ => ?_
    rw [mean_at (label J m d).2.1 fun f : Fin 4 → Digest => ind (f (label J m d).1 = k), mean_at (label J m d).1 fun f => ind (f = k)]
    refine (one_value k).trans ?_
    rw [card_Digest]
    simp only [isKeyed, Bool.toNat_true, Nat.cast_one, one_mul]
    exact ENNReal.div_le_div (by exact_mod_cast Nat.le_add_left 1 m) (pow_le_pow_right₀ one_le_two (by norm_num))
  | _ => simp [Hit, ind_neg, mean_const]
theorem name_mix (C : Finset Party) (K K' : Keys m) (p k) : name (mix C K K') C p k = name K C p k := by
  by_cases l : p.1 ∈ C ∨ p.2 ∈ C
  · exact congrArg (fun f : Fin (m + 1) → Key => (if e : (p.1 ∈ C ∨ p.2 ∈ C) ∧ ∃ b, f b = k then .inl e.2.choose else .inr k : Naming m)) (if_pos l)
  · rcases name_cases (K := mix C K K') C p k with ⟨a, -⟩ | ⟨a, -⟩ <;> rcases name_cases (K := K) C p k with ⟨b, -⟩ | ⟨b, -⟩
    exacts [absurd a l, absurd a l, absurd b l, a.trans b.symm]
theorem proper_mix (C : Finset Party) (K K' : Keys m) (i) : proper (mix C K K') C i = proper K C i := by
  funext names j
  unfold proper
  refine congrArg (fun g => (names j).elim Sum.inl g) (funext fun k => ite_congr rfl (fun _ => rfl) fun l => ?_)
  rw [show (mix C K K').1 (min i j, max i j) = K.1 (min i j, max i j) from if_pos ((Plays.pair_mem i j).2 (.inr (not_not.1 l)))]
theorem looks_mix (x : Call T J m F) (nf : ∀ j, x ≠ .fall j) (b : Book (N := N) m) (K K' : Keys m) :
    looks (mix b.fallen K K') x b = looks K x b := by
  cases x with
  | fall j => exact absurd rfl (nf j)
  | move x => simp only [looks, passing, proper_mix]
  | pair k y => simp only [looks, passing, pairCell]; erw [name_mix]
  | tag k y => simp only [looks, passing, tagCell]; erw [name_mix]
  | own k d =>
    have : ((label J m d).2.1 ∈ b.fallen ∧ (mix b.fallen K K').2 (label J m d).2.1 (label J m d).1 = k) ↔
        (label J m d).2.1 ∈ b.fallen ∧ K.2 (label J m d).2.1 (label J m d).1 = k :=
      and_congr_right fun l => by rw [show (mix b.fallen K K').2 (label J m d).2.1 = K.2 _ from if_pos l]
    simp only [looks, passing, this]
theorem looks_still (x : Call T J m F) (nf : ∀ j, x ≠ .fall j) (b : Book (N := N) m) :
    Keeps (fun _ => True) (·.2.fallen = b.fallen) (looks K x b) := by
  cases x with
  | fall j => exact absurd rfl (nf j)
  | move x =>
    rcases x with (x | x | x | ⟨i, _ | _⟩ | x | x | _) | _ | _ | _ | _ | _ | _ | _ | _ <;>
      first | rfl | exact (keeps_all _).map fun _ _ => rfl | exact (keeps_all _).map fun _ _ => by dsimp only; split_ifs <;> rfl
  | _ => exact (keeps_all _).map fun _ _ => rfl
variable (s : Crs (Base N))
variable (loads n) in
abbrev host (K : Keys m) := Common.under (ro (whole J m)) (layered (T := T) (F := F) loads n s (looks K))
theorem hits_small {p : Prog (Call T J m F) (Call.Ans T J m F) (Forgery types)} {qF : ℕ} (u : Law.Calls isKeyed p qF) (v) :
    mean (unif (Keys m)) (fun K => hits (host loads n s) (fun K x u => Hit K x u.1.1.fallen) K p v) ≤ qF * ((m + 1 : ℕ) / 2 ^ 256) := by
  rw [remix v.1.1.fallen]
  refine mean_le _ fun K _ => hits_le (μ := unif (Keys m)) (H := host loads n s) (hit := fun K x u => Hit K x u.1.1.fallen)
    (mix := fun u => mix u.1.1.fallen) (fun u => remix u.1.1.fallen) (fun x u => rare x u.1.1.fallen) ?_ u v K
  rintro x ⟨⟨b, w⟩, t⟩
  by_cases nf : ∃ j, x = .fall j
  · obtain ⟨j, rfl⟩ := nf
    refine ⟨_, fun _ => lawWith (ro (whole J m)) (up J m (inner T J m loads F n s (.late (.fall j)) w)) t,
      fun y => ((if y.1.1.isSome then { b with fallen := insert j b.fallen } else b, y.1.2), y.2),
      fun K y => y.1.1.map (·, fun i => K.1 (min i j, max i j), K.2 j), fun K => ?_, fun _ _ => rfl, ?_, ?_⟩
    · simp only [host, Common.under, layered, looks, passing, serve_map, lawWith_map, PMF.map_comp]
      erw [serve_move]
      refine congrArg (PMF.map · _) (funext ?_)
      rintro ⟨⟨_ | y, s'⟩, t'⟩ <;> rfl
    · rintro ⟨⟨_ | y, s'⟩, t'⟩ K K'
      · rfl
      refine congrArg (fun z => some (y, z)) (Prod.ext (funext fun i => if_pos ?_) (if_pos (mem_insert_self ..)))
      exact (Plays.pair_mem i j).2 (.inr (mem_insert_self ..))
    · intro K y _ K' K''
      refine nested ?_ ..
      dsimp only
      split_ifs
      exacts [subset_insert .., Subset.rfl]
  · have nf (j) : x ≠ .fall j := fun e => nf ⟨j, e⟩
    refine ⟨_, fun K => host loads n s K x ((b, w), t), Prod.snd, fun _ => Prod.fst, fun K => (PMF.map_id _).symm, fun K K' => ?_,
      fun _ _ _ => rfl, fun K y hy K' K'' => nested ?_ ..⟩
    · simp only [host, Common.under, layered, looks_mix x nf]
    · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      have := (((looks_still (K := K) x nf b).serve (G' := fun _ => True) (I := fun _ => True) (g := beside loads n s)
        (fun _ _ _ _ => keeps_all _) (s := w) trivial).map (P'' := fun r => r.2.1.fallen = b.fallen) fun _ e => e.1).mem z hz
      exact this.ge
variable (A : Adversary T J m F)
theorem untidy_le : mean (run (loads := loads) (c := c) (n := n) K s A) (fun r => ind ¬ ∀ z, r.2 z ≠ none → Neat K z) ≤
    hits (host loads n s) (fun K x u => Hit K x u.1.1.fallen) K (A s) ((Book.start m, Stage.start T J m F), fun _ => none) := by
  let I (u : (Book (N := N) m × Stage T J m F) × Kept J m) := Tidy K u.1 ∧ ∀ z, u.2 z ≠ none → Neat K z
  refine le_trans ?_ (broken_le (I := I) (fun x u ⟨t, l⟩ no r hr => ?_) (A s) ⟨tidy_start, fun _ l => absurd rfl l⟩)
  · rw [run, body, mean_lawWith_seq, mean_lawWith_serve]
    refine mean_mono _ fun r _ => mean_le _ fun y hy => ind_mono fun bad good => bad ?_
    have e : Stays (Neat K) (fun _ => True) (up (V := fun _ : Own => Coins) J m (ending c r.1 r.2.1.2)) :=
      Stays.via (G := fun z => Neat K (.inl z)) (Stays.via (stays ((keeps_ask (K := K) (Hop.leaves_true _)).map fun _ _ => trivial))
        fun _ g => ⟨g, fun _ => trivial⟩) fun _ g => ⟨g, fun _ => trivial⟩
    exact (e.table good.2 y hy).2
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := stays_looks (loads := loads) (n := n) s x t
    simp only [no, false_or] at this
    exact this.table l y hy
omit s A
theorem meets_le : mean (unif (Keys m)) (fun K => ind (Meets K)) ≤ 2 ^ 14 * (m + 1 : ℕ) ^ 2 / 2 ^ 256 := by
  have all (K : Keys m) : Meets K → ∃ y ∈ (univ : Finset ((Party × Party) × Fin (m + 1) × Fin (m + 1))),
      y.2.1 ≠ y.2.2 ∧ K.1 y.1 y.2.1 = K.1 y.1 y.2.2 := fun ⟨p, a, b, e⟩ => by
    simp only [mem_univ, true_and]; exact ⟨(p, a, b), e⟩
  refine (mean_mono _ fun K _ => ind_mono (all K)).trans <| (mean_ind_exists_le ..).trans
    ((sum_le_card_nsmul _ _ (1 / 2 ^ 256) fun y _ => ?_).trans (by simp [div_eq_mul_inv, sq]; norm_num))
  obtain ⟨p, a, b⟩ := y
  by_cases ne : a = b
  · simp [ne, ind_neg, mean_const]
  rw [mean_unif_prod]
  simp only [mean_const, ne_eq, ne, not_false_eq_true, true_and]
  rw [mean_at p fun f : Fin (m + 1) → Key => ind (f a = f b), ← Keygen.Links.card_Key]
  have := Keygen.Links.Plant.mean_again (W := fun _ : Fin (m + 1) => Key) a fun f => ind (f a = f b)
  have far {_ : DecidableEq (Fin (m + 1))} (v : Fin (m + 1) → Key) (w) : update v a w b = v b := update_of_ne (Ne.symm ne) ..
  simp only [update_self, far] at this
  refine le_of_eq_of_le (by convert this) ((mean_comm ..).trans_le (mean_le _ fun f _ => one_value _))
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws played body in
theorem collides_le (A : Adversary T J m F) : mean (unif (Keys m)) (fun K => mean (strings N) fun s =>
    mean (run (loads := loads) (c := c) (n := n) K s A) fun r => ind (Collides r.2)) ≤
    .ofReal (Common.collision (Env.random fun e : Empty => e.elim) (fun y => pure (J.late.hash y)) (toHash T J m loads F c n A)) := by
  rw [Common.collision, Env.ofReal_pr, Env.law_true]
  refine le_of_le_of_eq ?_ (mean_pure ..).symm
  refine le_of_le_of_eq ?_ (Channels.mean_lawWith_draw (unif (Keys m)) _ _ _).symm
  refine mean_mono _ fun K _ => le_of_le_of_eq ?_ (mean_lawWith_seq ..).symm
  refine le_of_le_of_eq ?_ (mean_lawWith_seq ..).symm
  refine le_of_le_of_eq ?_ (Channels.mean_lawWith_ret ..).symm
  refine le_of_le_of_eq ?_ (mean_lawWith_seq ..).symm
  erw [kept_eq, mean_map]
  rw [looking_eq, played_body, mean_draws]
  refine mean_mono _ fun s _ => mean_mono _ fun r _ => le_of_le_of_eq ?_ (mean_pure ..).symm
  refine le_of_le_of_eq ?_ (mean_pure ..).symm
  refine ind_mono fun ex => ?_
  have key (y) (e : y = Channels.parting J.late.hash ex.choose.1.1 ex.choose.2.1 ex.choose.1.2 ex.choose.2.2) :
      y.1 ≠ y.2 ∧ J.late.hash y.1 = J.late.hash y.2 :=
    e ▸ Channels.parting_clash J.late.hash _ _ _ _ ex.choose_spec.2.2.1 ex.choose_spec.2.2.2
  exact key (if e : Collides r.2 then Channels.parting J.late.hash e.choose.1.1 e.choose.2.1 e.choose.1.2 e.choose.2.2
    else (.inl default, .inl default)) (dif_pos ex)

/-! ## The claims -/
attribute [local irreducible] run hits in
theorem hides : Hides := fun T N J m loads E F c n A qH q qF M m' _ u => by
  have col : 0 ≤ Common.collision (Env.random fun e : Empty => e.elim) (fun y => pure (J.late.hash y)) (toHash T J m loads F c n A) :=
    Env.pr_nonneg ..
  have base : 0 ≤ Rounds.forge T (joint J m) loads F c n (unkeyed T J m F A) := Env.pr_nonneg ..
  have size : ENNReal.ofReal (searches m qF) = 2 ^ 14 * (m + 1 : ℕ) ^ 2 / 2 ^ 256 + qF * ((m + 1 : ℕ) / 2 ^ 256) := by
    rw [searches, ENNReal.ofReal_div_of_pos (by positivity), ← mul_div_assoc, ← ENNReal.add_div, add_comm (2 ^ 14 * _ : ℝ≥0∞), mul_comm (qF : ℝ≥0∞),
      show ((m : ℝ) + 1) * qF + 2 ^ 14 * (m + 1) ^ 2 = (((m + 1) * qF + 2 ^ 14 * (m + 1) ^ 2 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
    push_cast; norm_num
  beta_reduce
  rw [keyTerms, ← ENNReal.ofReal_le_ofReal_iff (by unfold searches; positivity), ENNReal.ofReal_add base (by unfold searches; positivity),
    ENNReal.ofReal_add (by unfold searches; positivity) col, rounds_eq, size]
  have one (K : Keys m) (s) : mean (run (loads := loads) (c := c) (n := n) K s A) (fun r => ind (r.1 ∨ Clash (spot K) r.2)) ≤
      mean (run (loads := loads) (c := c) (n := n) K s A) (fun r => ind r.1) + ((ind (Meets K) + hits (host loads n s)
        (fun K x u => Hit K x u.1.1.fallen) K (A s) ((Book.start m, Stage.start T J m F), fun _ => none)) +
        mean (run (loads := loads) (c := c) (n := n) K s A) fun r => ind (Collides r.2)) := by
    refine (mean_ind_or_le ..).trans (add_le_add_right ((mean_mono _ fun r _ => ind_mono clash_cases).trans ((mean_ind_or_le ..).trans ?_)) _)
    rw [mean_const, add_assoc]
    exact add_le_add_right ((mean_ind_or_le ..).trans (add_le_add_left (untidy_le s A) _)) _
  refine (forge_le A).trans ((mean_mono _ fun K _ => mean_mono _ fun s _ => one K s).trans ?_)
  simp only [mean_add, mean_const]
  refine add_le_add_right (add_le_add (add_le_add meets_le ((mean_comm ..).trans_le (mean_le _ fun s _ => hits_small s ?_ _))) (collides_le A)) _
  convert u.keyed s using 2 with x
  cases x <;> rfl
theorem costs : Costs := fun T N J m loads E F c n A qH q qF M m' _ u => by
  have pass {o : Call T J m F → Bool} {o' : Rounds.Move T (joint J m) F → Bool} {k} (h : ∀ s, Law.Calls o (A s) k)
      (e : ∀ K x b, Law.Calls (onBelow o') (looks K x b) (o x).toNat) (s) : Law.Calls o' (unkeyed T J m F A s) k := fun K _ =>
    Keygen.Whole.Counting.calls_aside _ (Law.calls_map.2 (Keygen.Whole.Counting.serve_one (e K) (h s) _))
  refine ⟨pass u.oracles ?_, pass u.hashes ?_, pass u.later ?_, pass u.early ?_⟩ <;> intro K x b <;>
    rcases x with ((x | x | x | ⟨i, _ | _⟩ | x | x | _) | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ <;>
    simp only [looks, passing, moving] <;> (try split_ifs) <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem holds_of {b} (h : Rounds.Holds b) : Holds b := fun T N J m loads E F c n A qH q qF M m' h3 u ε h1 h2 ε0 blind right =>
  (hides T N J m loads E F c n A qH q qF M m' h3 u).trans ((add_comm ..).trans_le (add_le_add_right
    (h T N _ loads E F c n _ qH q M m' h1 h2 h3 (costs T N J m loads E F c n A qH q qF M m' h3 u) ε ε0 blind right) _))
theorem fromStandard_of (h : Rounds.FromStandard) : FromStandard := fun x l =>
  ⟨fun y l' => holds_of ((h x l).1 y l'), fun p pre S a b => holds_of ((h x l).2 p pre S a b)⟩
theorem figures : Figures := fun q l => by
  have q1 : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast l
  have a := Proof.Two.Flood.le_two (x := -126.9) (-127) 1 10 1.07 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := Proof.Two.Flood.le_two (x := -106.9) (-107) 1 10 1.07 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold searches
  exact ⟨le_trans (le_trans (by gcongr) (show (((1 : ℕ) + 1) * (2 : ℝ) ^ 128 + 2 ^ 14 * ((1 : ℕ) + 1) ^ 2) / 2 ^ 256 ≤ _ by norm_num)) a,
    le_trans (le_trans (by gcongr) (show (((2 ^ 21 - 1 : ℕ) + 1) * (2 : ℝ) ^ 128 + 2 ^ 14 * ((2 ^ 21 - 1 : ℕ) + 1) ^ 2) / 2 ^ 256 ≤ _ by norm_num)) b⟩
end Graupel.Adaptive.Keygen.RoundsKeyed
