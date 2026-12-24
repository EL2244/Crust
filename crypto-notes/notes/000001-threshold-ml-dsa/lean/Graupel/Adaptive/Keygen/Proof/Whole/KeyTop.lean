import Graupel.Adaptive.Keygen.Proof.Whole.KeyGames
/-! # Many sessions under keys: the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsKeyed.Sessions
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Graupel.Keygen.Links (Lines Coins)
open Graupel.Keygen.Links.Tables (Clash)
open Keyed (Keeps keeps_all pairOf renamed halves law_left ro_right hits broken_le hits_le mean_at one_value card_Digest kept_eq)
open Net (Seat Base mean_draws)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {T N : ℕ} {J : Rounds.Joint N} {m : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n Q : ℕ}
  {K : Keys m}

theorem looks_mix (x : SessionsKeyed.Call T J m F) (nf : ∀ j, x ≠ .fall j) (b : Book (N := N) m) (K K' : Keys m) :
    looks (mix b.fallen K K') x b = looks K x b := by
  cases x with
  | fall j => exact absurd rfl (nf j)
  | move x => simp only [looks, SessionsKeyed.passing, proper_mix]
  | pair k y => simp only [looks, SessionsKeyed.passing, pairCell]; erw [name_mix]
  | tag k y => simp only [looks, SessionsKeyed.passing, tagCell]; erw [name_mix]
  | own k d =>
    have : ((label J m d).2.1 ∈ b.fallen ∧ (mix b.fallen K K').2 (label J m d).2.1 (label J m d).1 = k) ↔
        (label J m d).2.1 ∈ b.fallen ∧ K.2 (label J m d).2.1 (label J m d).1 = k :=
      and_congr_right fun l => by rw [show (mix b.fallen K K').2 (label J m d).2.1 = K.2 _ from if_pos l]
    simp only [looks, SessionsKeyed.passing, this]
theorem looks_still (x : SessionsKeyed.Call T J m F) (nf : ∀ j, x ≠ .fall j) (b : Book (N := N) m) :
    Keeps (fun _ => True) (·.2.fallen = b.fallen) (looks K x b) := by
  cases x with
  | fall j => exact absurd rfl (nf j)
  | move x =>
    rcases x with ⟨a, x | x | x | ⟨i, _ | _⟩ | x | x | _⟩ | _ | _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;>
      first | rfl | exact (keeps_all _).map fun _ _ => rfl | exact (keeps_all _).map fun _ _ => by dsimp only; split_ifs <;> rfl
  | _ => exact (keeps_all _).map fun _ _ => rfl
variable (s : Crs (Base N))
variable (loads n Q) in
abbrev host (K : Keys m) := Common.under (ro (whole J m)) (layered (T := T) (F := F) loads n Q s (looks K))
theorem hits_small {p : Prog (SessionsKeyed.Call T J m F) (SessionsKeyed.Call.Ans T J m F) (Rounds.Nonces N × Forgery types)} {qF : ℕ} (u : Law.Calls (fun x => isKeyed (plain x)) p qF) (v) :
    mean (unif (Keys m)) (fun K => hits (host loads n Q s) (fun K x u => Hit K (plain x) u.1.1.fallen) K p v) ≤ qF * ((m + 1 : ℕ) / 2 ^ 256) := by
  rw [remix v.1.1.fallen]
  refine mean_le _ fun K _ => hits_le (μ := unif (Keys m)) (H := host loads n Q s) (hit := fun K x u => Hit K (plain x) u.1.1.fallen)
    (mix := fun u => mix u.1.1.fallen) (fun u => remix u.1.1.fallen) (fun x u => rare (plain x) u.1.1.fallen) ?_ u v K
  rintro x ⟨⟨b, w⟩, t⟩
  by_cases nf : ∃ j, x = .fall j
  · obtain ⟨j, rfl⟩ := nf
    refine ⟨_, fun _ => lawWith (ro (whole J m)) (up J m (SessionsKeyed.inner T J m loads F n Q s (.fall j) w)) t,
      fun y => ((if y.1.1.isSome then { b with fallen := insert j b.fallen } else b, y.1.2), y.2),
      fun K y => y.1.1.map (·, fun i => K.1 (min i j, max i j), K.2 j), fun K => ?_, fun _ _ => rfl, ?_, ?_⟩
    · simp only [host, Common.under, layered, looks, SessionsKeyed.passing, serve_map, lawWith_map, PMF.map_comp]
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
    refine ⟨_, fun K => host loads n Q s K x ((b, w), t), Prod.snd, fun _ => Prod.fst, fun K => (PMF.map_id _).symm, fun K K' => ?_,
      fun _ _ _ => rfl, fun K y hy K' K'' => nested ?_ ..⟩
    · simp only [host, Common.under, layered, looks_mix x nf]
    · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      have := (((looks_still (K := K) x nf b).serve (G' := fun _ => True) (I := fun _ => True) (g := beside loads n Q s)
        (fun _ _ _ _ => keeps_all _) (s := w) trivial).map (P'' := fun r => r.2.1.fallen = b.fallen) fun _ e => e.1).mem z hz
      exact this.ge
variable (A : SessionsKeyed.Adversary T J m F)
theorem untidy_le (hN : N ≤ 128) : mean (run loads c n Q K s A) (fun r => ind ¬ ∀ z, r.2 z ≠ none → Neat K z) ≤
    hits (host loads n Q s) (fun K x u => Hit K (plain x) u.1.1.fallen) K (A s) ((Book.start m, SessionsKeyed.Stage.start T J m F), fun _ => none) := by
  let I (u : (Book (N := N) m × SessionsKeyed.Stage T J m F) × Kept J m) := Tidy K u.1 ∧ ∀ z, u.2 z ≠ none → Neat K z
  refine le_trans ?_ (broken_le (I := I) (fun x u ⟨t, l⟩ no r hr => ?_) (A s) ⟨tidy_start, fun _ l => absurd rfl l⟩)
  · rw [run, body, mean_lawWith_seq, mean_lawWith_serve]
    refine mean_mono _ fun r _ => mean_le _ fun y hy => ind_mono fun bad good => bad ?_
    have e : Stays (Neat K) (fun _ => True) (up (V := fun _ : Own => Coins) J m (ending c r.1 r.2.1.2)) :=
      Stays.via (G := fun z => Neat K (.inl z)) (Stays.via (G := Tidied K) (by
        unfold ManyRounds.won; cases List.lookup r.1.1 r.2.1.2.1.2.2.2
        exacts [trivial, stays ((keeps_ask (K := K) (Hop.leaves_true _)).map fun _ _ => trivial)])
        fun _ g => ⟨g, fun _ => trivial⟩) fun _ g => ⟨g, fun _ => trivial⟩
    exact (e.table good.2 y hy).2
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := stays_looks (loads := loads) (n := n) (Q := Q) s hN x t
    simp only [no, false_or] at this
    exact this.table l y hy
omit s A
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.draws SessionsKeyed.played body in
theorem collides_le (A : SessionsKeyed.Adversary T J m F) : mean (unif (Keys m)) (fun K => mean (strings N) fun s =>
    mean (run loads c n Q K s A) fun r => ind (Collides r.2)) ≤
    .ofReal (Common.collision (Env.random fun e : Empty => e.elim) (fun y => pure (J.late.hash y)) (SessionsKeyed.toHash T J m loads F c n Q A)) := by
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
theorem hides : SessionsKeyed.Hides := fun T N J m loads E F c n Q A qH q qF M m' hN u => by
  have col : 0 ≤ Common.collision (Env.random fun e : Empty => e.elim) (fun y => pure (J.late.hash y)) (SessionsKeyed.toHash T J m loads F c n Q A) :=
    Env.pr_nonneg ..
  have base : 0 ≤ ManyRounds.forge T (joint J m) loads F c n Q (SessionsKeyed.unkeyed T J m F A) := Env.pr_nonneg ..
  have size : ENNReal.ofReal (searches m qF) = 2 ^ 14 * (m + 1 : ℕ) ^ 2 / 2 ^ 256 + qF * ((m + 1 : ℕ) / 2 ^ 256) := by
    rw [searches, ENNReal.ofReal_div_of_pos (by positivity), ← mul_div_assoc, ← ENNReal.add_div, add_comm (2 ^ 14 * _ : ℝ≥0∞), mul_comm (qF : ℝ≥0∞),
      show ((m : ℝ) + 1) * qF + 2 ^ 14 * (m + 1) ^ 2 = (((m + 1) * qF + 2 ^ 14 * (m + 1) ^ 2 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
    push_cast; norm_num
  beta_reduce
  rw [SessionsKeyed.keyTerms, ← ENNReal.ofReal_le_ofReal_iff (by unfold searches; positivity), ENNReal.ofReal_add base (by unfold searches; positivity),
    ENNReal.ofReal_add (by unfold searches; positivity) col, rounds_eq, size]
  have one (K : Keys m) (s) : mean (run loads c n Q K s A) (fun r => ind (r.1 ∨ Clash (spot K) r.2)) ≤
      mean (run loads c n Q K s A) (fun r => ind r.1) + ((ind (Meets K) + hits (host loads n Q s)
        (fun K x u => Hit K (plain x) u.1.1.fallen) K (A s) ((Book.start m, SessionsKeyed.Stage.start T J m F), fun _ => none)) +
        mean (run loads c n Q K s A) fun r => ind (Collides r.2)) := by
    refine (mean_ind_or_le ..).trans (add_le_add_right ((mean_mono _ fun r _ => ind_mono clash_cases).trans ((mean_ind_or_le ..).trans ?_)) _)
    rw [mean_const, add_assoc]
    exact add_le_add_right ((mean_ind_or_le ..).trans (add_le_add_left (untidy_le s A hN) _)) _
  refine (forge_le A hN).trans ((mean_mono _ fun K _ => mean_mono _ fun s _ => one K s).trans ?_)
  simp only [mean_add, mean_const]
  refine add_le_add_right (add_le_add (add_le_add meets_le ((mean_comm ..).trans_le (mean_le _ fun s _ => hits_small s ?_ _))) (collides_le A)) _
  convert u.keyed s using 2 with x
  cases x <;> rfl
theorem costs : SessionsKeyed.Costs := fun T N J m loads E F c n Q A qH q qF M m' _ u => by
  have pass {o : SessionsKeyed.Call T J m F → Bool} {o' : ManyRounds.Move T (joint J m) F → Bool} {k} (h : ∀ s, Law.Calls o (A s) k)
      (e : ∀ K x b, Law.Calls (onBelow o') (looks K x b) (o x).toNat) (s) : Law.Calls o' (SessionsKeyed.unkeyed T J m F A s) k := fun K _ =>
    Keygen.Whole.Counting.calls_aside _ (Law.calls_map.2 (Keygen.Whole.Counting.serve_one (e K) (h s) _))
  refine ⟨pass (u.moves 0) ?_, pass (u.moves 1) ?_, pass (u.moves 2) ?_, pass (u.moves 3) ?_⟩ <;> intro K x b <;>
    rcases x with (⟨a, x | x | x | ⟨i, _ | _⟩ | x | x | _⟩ | _ | _ | (_ | _ | _ | _ | _ | _ | _ | _ | _)) | _ | _ | _ | _ <;>
    simp only [looks, SessionsKeyed.passing, SessionsKeyed.moving] <;> (try split_ifs) <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
end Graupel.Adaptive.Keygen.RoundsKeyed.Sessions
