import Faest.Proof.IdealPrp
import Faest.Proof.ProbWP
import Faest.Proof.TreeMuDefs
/-! Guessing keys against one challenge. -/
namespace Faest.Ideal.Guess
open Prog hiding pure bind
variable {κ n : Nat}

theorem lsum_unused (f : BitVec n → Rat) : lsum (unusedG n []) f / 2 ^ n = avg f := by
  rw [avg, lsum_perm (perm_elems (nodup_unusedG n []) fun a => mem_unusedG.2 (by simp)), card_bitVec, Rat.natCast_pow]
  rfl

/-- The value under a key that is not used elsewhere is uniform and independent. -/
theorem indep {k : BitVec κ} (x : BitVec n) (l : List (BitVec κ)) (hk : k ∉ l) {T : Tab κ n} (hT : WF T)
    (h : ∀ e ∈ T, e.k ≠ k) (g : BitVec n → List (BitVec n) → Rat) :
    cexp T (fun E => g (E.enc k x) (l.map (E.enc · x))) = cexp T fun E => avg fun y => g y (l.map (E.enc · x)) := by
  induction l generalizing T g with
  | nil =>
    have e : T.filter (·.k = k) = [] := List.filter_eq_nil_iff.2 fun e he => by simpa using h e he
    have c : cnt k T = 0 := List.countP_eq_zero.2 fun e he => by simpa using h e he
    have hf : find ⟨true, k, x⟩ T = none := find_none.2 fun e he e' => absurd e' (h e he)
    refine (cexp_step hT ⟨true, k, x⟩ fun y _ => g y []).trans ?_
    rw [expect_congr_on (all_lazyE hT _) (g := fun r => g r.1 []) fun r hr => cexp_const hr.1 _,
      expect_lazyE_fresh hT hf]
    simp only [used, e, c, List.map_nil]
    rw [cexp_const hT, ← lsum_unused]
    congr 1; grind
  | cons k' l ih =>
    refine (cexp_step hT ⟨true, k', x⟩ fun z E => g (E.enc k x) (z :: l.map (E.enc · x))).trans
      (Eq.trans ?_ (cexp_step hT ⟨true, k', x⟩ fun z E => avg fun y => g y (z :: l.map (E.enc · x))).symm)
    refine expect_congr_on (all_lazyE hT _) fun r hr => ih (fun h' => hk (List.mem_cons_of_mem _ h')) hr.1
      (fun e he => ?_) fun y ys => g y (r.1 :: ys)
    rcases hr.2.2 with e' | e'
    · exact h e (e' ▸ he)
    · rw [e'.2.2] at he
      rcases List.mem_cons.1 he with rfl | he
      · rw [Prp.mk_key]; exact fun e => hk (e ▸ List.mem_cons_self)
      · exact h e he

theorem gain (x : BitVec n) {l : List (BitVec κ)} (hl : l.Nodup) :
    (l.length : Rat) / 2 ^ κ * (1 - l.length / 2 ^ n) ≤
      icm (fun E : Cipher κ n => avg fun k => ind (E.enc k x ∈ l.map (E.enc · x))) -
      icm fun E : Cipher κ n => avg fun y => ind (y ∈ l.map (E.enc · x)) := by
  rw [← cexp_nil, ← cexp_nil, cexp_avg]
  have hq : cexp [] (fun E : Cipher κ n => avg fun y => ind (y ∈ l.map (E.enc · x))) ≤ l.length / 2 ^ n :=
    cexp_le WF.nil fun E _ _ => by
      have := avg_ind_le_length (p := (· ∈ l.map (E.enc · x))) _ fun _ h => h
      rwa [card_bitVec, Rat.natCast_pow, List.length_map] at this
  have h1 (k) (hk : k ∉ l) := indep x l hk WF.nil (fun _ h => nomatch h) fun y ys => ind (y ∈ ys)
  generalize cexp [] (fun E : Cipher κ n => avg fun y => ind (y ∈ l.map (E.enc · x))) = q at *
  have h2 : avg (fun k => ind (k ∈ l)) = (l.length : Rat) / 2 ^ κ := by
    have : ∀ k : BitVec κ, ind (k ∈ l) = lsum l fun a => ind (a = k) := fun k => (lsum_ind_eq_of_nodup hl k).symm
    simp only [this]
    rw [avg_lsum, lsum_congr (g := fun _ => 1 / 2 ^ κ) fun a _ => by
      rw [avg_congr fun k => ind_congr eq_comm, avg_ind_eq, card_bitVec, Rat.natCast_pow]; rfl, lsum_const]
    grind
  rw [avg_congr (g := fun k => q + (1 - q) * ind (k ∈ l)) fun k => ?_, avg_add, avg_const, avg_mul_left, h2]
  · have := Rat.mul_le_mul_of_nonneg_left hq (c := l.length / 2 ^ κ) (h2 ▸ avg_nonneg fun _ => ind_nonneg _)
    grind
  · by_cases hk : k ∈ l
    · rw [cexp_congr (g := fun _ => 1) fun E _ _ => ind_true (List.mem_map.2 ⟨k, hk, rfl⟩), cexp_const WF.nil, ind_true hk]
      grind
    · rw [h1 k hk, ind_false hk]; grind

theorem avg_sub {β : Type} [Enum β] (f g : β → Rat) : avg (fun a => f a - g a) = avg f - avg g := by
  have := avg_add (fun a => f a - g a) g
  rw [show (fun a => f a - g a + g a) = f by funext a; grind] at this
  grind

variable (C : Ctx)

def tries {S : Sig} (x : Block) (l : List C.Key) : C.Adv S (List Block) :=
  mapList (fun k => ask (S := S.cipher C.P.lam 128) (.inr ⟨true, k, x⟩)) l

def adv (l : List C.Key) : C.Adv C.MuSig Bool :=
  (ask (S := C.MuSig.cipher C.P.lam 128) (.inl (.new 0 [[(0, 0)]]))).bind fun o =>
    (ask (S := C.MuSig.cipher C.P.lam 128) (.inl (.ro ⟨.H4, C.zH4 o.1 0⟩))).bind fun a =>
      (tries C (Ctx.ivAdd (a.setWidth 128) 0 0) l).bind fun ys => .pure (decide (o.2.flatten.headD 0 ∈ ys))

theorem tries_given {S : Sig} (x l E) : (tries C (S := S) x l).given E = .pure (l.map (E.enc · x)) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [tries, mapList, given_bind] at ih ⊢
    rw [ih]; rfl

theorem prob_adv (l E) (O : (q : Ctx.MuQ C) → Prog C.O (C.MuSig.R q)) (p : Block → Prog Sig.empty Block)
    (h1 : ∀ q, O (.ro q) = ask (S := C.O) q)
    (h2 : O (.new 0 [[(0, 0)]]) = (bits 128).bind fun u => (C.hash .H4 (C.zH4 u 0) 128).bind fun iv =>
      (p (Ctx.ivAdd iv 0 0)).embed.bind fun y => .pure (u, [[y]])) :
    probROM (((adv C l).given E).lift O) = avg fun a : C.Ans =>
      (p (Ctx.ivAdd (a.setWidth 128) 0 0)).expect fun y => ind (y ∈ l.map (E.enc · (Ctx.ivAdd (a.setWidth 128) 0 0))) := by
  have e : ((adv C l).given E).lift O = (O (.new 0 [[(0, 0)]])).bind fun o => (O (.ro ⟨.H4, C.zH4 o.1 0⟩)).bind fun a =>
      .pure (decide (o.2.flatten.headD 0 ∈ l.map (E.enc · (Ctx.ivAdd (a.setWidth 128) 0 0)))) := by
    simp only [adv, given_bind, tries_given]; rfl
  rw [e, h2, probROM_eq]
  simp only [h1, Ctx.hash, bind_assoc', pure_bind', wp_bind, wp_bits, wp_embed]
  rw [avg_congr fun u => wp_ask_miss rfl _]
  simp only [wp_ask_hit (lookup_cons_self _ _ _), wp_pure, decide_eq_true_eq]
  exact avg_const _

end Faest.Ideal.Guess

namespace Faest
open Ideal Guess Prog

theorem keyGuessing : KeyGuessing := fun s T b p hp => by
  have ht : 1 ≤ (faest s T b).P.tau := by show 1 ≤ s.params.tau; cases s <;> decide
  generalize faest s T b = C at hp ht
  obtain ⟨l, hl, rfl⟩ : ∃ l : List C.Key, l.Nodup ∧ l.length = p :=
    ⟨(Enum.elems : List C.Key).take p, Enum.nodup.sublist (List.take_sublist _ _), by
      rw [List.length_take]; exact Nat.min_eq_left (by rw [← card_bitVec] at hp; exact hp)⟩
  have t0 (P : Ctx.MuQ C → Bool) (x) : (tries C (S := C.MuSig) x l).Asks P 0 := by
    have := atMost_mapList (S := C.MuSig.cipher C.P.lam 128) (p := Sum.elim P fun _ => false) (n := 0) (l := l)
      (f := fun k => ask (S := C.MuSig.cipher C.P.lam 128) (.inr ⟨true, k, x⟩)) fun k _ => atMost_ask _
    exact this
  have t1 (x) : (tries C (S := C.MuSig) x l).Calls l.length := by
    have := atMost_mapList (S := C.MuSig.cipher C.P.lam 128) (p := Sum.isRight) (n := 1) (l := l)
      (f := fun k => ask (S := C.MuSig.cipher C.P.lam 128) (.inr ⟨true, k, x⟩)) fun k _ => atMost_ask _
    rwa [Nat.mul_one] at this
  have bad : C.badNew 1 (.new 0 [[(0, 0)]]) = false := by simp [Ctx.badNew, ht]
  refine ⟨adv C l, fun o a => (t1 _).map _, ⟨Nat.le_refl _, fun o a => (t0 _ _).map _⟩, ?_, fun o a => (t0 _ _).map _, ?_⟩
  · refine atMost_query.2 ⟨fun h => ?_, fun o => ?_⟩
    · exact absurd (bad.symm.trans h) (by decide)
    · simp only [Nat.zero_sub, ite_self]; exact fun a => (t0 _ _).map _
  · have r E := prob_adv C l E (C.muReal E) (fun x => (bits C.P.lam).bind fun k => .pure (E.enc k x)) (fun _ => rfl) rfl
    have i E := prob_adv C l E C.muPerm (fun x => (lazyPerm x []).bind fun r => .pure r.1) (fun _ => rfl) (by
      simp only [Ctx.muPerm, mapList, noOracle, embed, bind_eq, pure_eq, simulate_bind, simulate_pure,
        simulate_ask (S := PrpSig) lazyPerm, bind_assoc', pure_bind']
      refine congrArg _ (funext fun u => congrArg _ (funext fun iv => ?_))
      generalize lazyPerm (Ctx.ivAdd iv 0 0) [] = z
      erw [lift_bind, lift_bind, bind_assoc', bind_assoc']
      rfl)
    have lp (x) (ys : List Block) : (lazyPerm x []).expect (fun r => ind (r.1 ∈ ys)) = avg fun y => ind (y ∈ ys) := by
      rw [expect_lazyPerm_fresh (t := []) rfl List.nodup_nil (Nat.two_pow_pos _), ← lsum_unused]
      simp only [List.map_nil, List.length_nil]
      congr 1; decide +kernel
    simp only [Ctx.icmProb, r, i, expect_bind, expect_pure, expect_bits]
    simp only [lp, icm, expect_avg_comm (β := C.Ans)]
    have := avg_mono fun a : C.Ans => gain (Ctx.ivAdd (a.setWidth 128) 0 0) hl
    rw [avg_const] at this
    refine Rat.le_trans this (Prp.le_of_eq' ?_)
    exact avg_sub _ _

end Faest
