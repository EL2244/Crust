import Refine.Pingo.Statement.BoundChain
import Refine.Pingo.Proof.Bound.Rules
import Refine.Pingo.Proof.LateSteps.Name
import Refine.Pingo.Proof.Plays.Codec
/-! # What one step of a bound form hands to the next -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn)
variable {Γ : Family} {β : Type}
namespace Bound
theorem some_of {o : Option β} {e s z s'} (h : (orElse e o s).run = some (.ok (z, s'))) : o = some z ∧ s' = s := by
  rw [run_orElse] at h; cases o <;> cases h; exact ⟨rfl, rfl⟩
theorem each_ok {ι} (f : ι → P β) : ∀ (l : List ι) {s r}, ((l.mapM f : P _) s).run = some (.ok r) → ∀ a ∈ l, ∃ s r, (f a s).run = some (.ok r)
  | [], _, _, _, _, h => nomatch h
  | c :: l, _, _, e, a, h => by
    rw [List.mapM_cons] at e
    obtain ⟨_, _, e1, e⟩ := bind_ok e
    obtain ⟨_, _, e2, -⟩ := bind_ok e
    rcases List.mem_cons.1 h with rfl | h
    exacts [⟨_, _, e1⟩, each_ok f l e2 a h]
theorem attempt_is (K : Signer Γ) {s k s'} (e : (K.attempt s).run = some (.ok (k, s'))) : k = number (s.take 2) ∧ s' = s.drop 2 := by
  obtain ⟨_, _, e1, e⟩ := bind_ok e
  obtain ⟨_, _, e2, e⟩ := bind_ok e
  rw [run_num] at e1
  rw [run_need] at e2
  split at e1 <;> cases e1
  split at e2 <;> cases e2
  cases e
  exact ⟨rfl, rfl⟩
/-- A step f of the plain kind that tests attempt and hash of its own proof, under the frame of both forms of Answer. -/
theorem names_of (K : Signer Γ) (f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block)) (x : Pool) (tr m b s) (p : Proved) (z : Except Abort Bytes × Stage)
    (hf : ∀ x q r, (f x tr m b (.proved p) q).run = some (.ok r) → number (q.take 2) = p.k ∧ (q.drop 2).take 48 = p.hash) (hb : b < 2 ^ 16) (n : ℕ)
    (e : Pingo.blocking f ((two b ++ s).take n) (.ready { x with blocks := x.blocks.set b (.proved p) } tr m) = some z) (ok : z.1.isOk) :
    number ((((two b ++ s).take n).drop 2).take 2) = p.k ∧ ((((two b ++ s).take n).drop 2).drop 2).take 48 = p.hash := by
  simp only [Pingo.blocking] at e
  split_ifs at e with c1 c2
  · cases e; cases ok
  · cases e; cases ok
  have n2 : 2 ≤ n := by simp only [List.length_take] at c1; omega
  have eb : number (((two b ++ s).take n).take 2) = b := by
    rw [List.take_take, Nat.min_eq_left n2, List.take_left' (two_length b), Pl.number_two hb]
  rw [eb] at e c2
  obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e
  rw [getElem!_pos _ b (by omega), List.getElem_set_self] at e1
  rcases y with _ | y
  · cases e2; cases ok
  · exact hf _ _ _ e1
theorem plain_names (K : Signer Γ) (O tr m b) (p : Proved) (a) (ha : Γ.seat K.j b a = K.j) (x q r)
    (e : (K.answer O x tr m b (.proved p) q).run = some (.ok r)) : number (q.take 2) = p.k ∧ (q.drop 2).take 48 = p.hash := by
  unfold Signer.answer at e
  obtain ⟨_, _, e0, e⟩ := bind_ok e
  cases e0
  obtain ⟨_, _, e0, e⟩ := bind_ok e
  cases e0
  obtain ⟨k, _, e1, e⟩ := bind_ok e
  obtain ⟨rfl, rfl⟩ := attempt_is K e1
  obtain ⟨h, _, e2, e⟩ := bind_ok e
  obtain ⟨_, _, -, e⟩ := bind_ok e
  obtain ⟨_, _, e4, -⟩ := bind_ok e
  obtain ⟨_, _, e5⟩ := each_ok _ _ e4 a (List.mem_finRange a)
  rw [if_pos ha] at e5
  obtain ⟨_, _, e6, -⟩ := bind_ok e5
  have g := needs _ _ _ _ e6
  exact ⟨g.1, (take_length e2).2.1 ▸ g.2.1⟩

theorem chained : Chained := by
  intro Γ K O
  refine ⟨fun _ _ _ _ _ _ _ _ _ h => ite_eq_right_iff.2 fun d => if_neg fun f => h ⟨d, f⟩, fun x tr m b u v y s r => ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩⟩
  · refine (show Yields (commit K O x tr b u y) fun r => ∃ l a sd cm, y = .rooted l ∧ r.2 = .committed l a sd cm from ?_) _ _ e
    cases y <;> first | exact .throw | (unfold commit; repeat' first | exact .pure ⟨_, _, _, _, rfl, rfl⟩ | refine .bind fun _ => ?_)
  · refine (show Yields (reveal K x tr b u v y) fun r => let mu := Fips204.real.h (K.tr ++ format (u, v)) 64
      (y = .idle ∧ ∃ cms sum, r.2 = .approved (content tr b mu cms sum)) ∨
        ∃ l a sd cm cms padded, y = .committed l a sd cm ∧ r.2 = .bound l a (content tr b mu cms (sumName x.pid b padded)) mu cms padded from ?_) _ _ e
    unfold reveal
    cases y <;> repeat' first | exact .throw | exact .pure (.inl ⟨rfl, _, _, rfl⟩) | exact .pure (.inr ⟨_, _, _, _, _, _, rfl, rfl⟩) | refine .bind fun _ => ?_
  · refine (show Yields (score K O x tr b y) fun r => ∃ l a ct mu cms padded picks sent, y = .bound l a ct mu cms padded ∧ r.2 = .scored l a ct picks sent from ?_) _ _ e
    cases y <;> first | exact .throw | (unfold score; repeat' first | exact .pure ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩ | refine .bind fun _ => ?_)
  · cases y <;> first | cases e | skip
    · exact .inl ⟨_, rfl⟩
    obtain ⟨_, _, e1, e⟩ := bind_ok e
    cases e1
    obtain ⟨⟨pf, g⟩, _, -, e⟩ := bind_ok e
    obtain ⟨w, _, -, e⟩ := bind_ok e
    obtain ⟨z, _, e4, e⟩ := bind_ok e
    obtain ⟨c, _, e5, e⟩ := bind_ok e
    cases e
    exact .inr ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ⟨c, (some_of e5).1, rfl⟩, z, (some_of e4).1, rfl⟩
  · rintro p v leaf rfl hb ⟨a, ha⟩
    unfold answer at e
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    cases e0
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, e1, e⟩ := bind_ok e
    cases e1
    obtain ⟨z, _, e2, e⟩ := bind_ok e
    rw [run_ends] at e2
    obtain ⟨z', e4, e3⟩ := Option.map_eq_some_iff.1 e2
    rw [(Prod.mk.inj (Except.ok.inj e3)).1] at e4
    refine names_of K _ x tr m b s { p with proof := (two b ++ s).drop (s.length - 30) ++ p.proof } z (plain_names K O tr m b _ a ha) hb _ e4 ?_
    rcases z with ⟨_ | _, _⟩
    · cases e
    · rfl
end Bound

namespace Late
open Refine.Pingo.Bound (bind_ok some_of each_ok attempt_is needs)
theorem late_names (K : Signer Γ) (O tr m b) (p : Proved) (a) (ha : Γ.seat K.j b a = K.j) (x q r)
    (e : (answered K O x tr m b (.proved p) q).run = some (.ok r)) : number (q.take 2) = p.k ∧ (q.drop 2).take 48 = p.hash := by
  unfold answered at e
  obtain ⟨_, _, e0, e⟩ := bind_ok e
  cases e0
  obtain ⟨_, _, e0, e⟩ := bind_ok e
  cases e0
  obtain ⟨k, _, e1, e⟩ := bind_ok e
  obtain ⟨rfl, rfl⟩ := attempt_is K e1
  obtain ⟨h, _, e2, e⟩ := bind_ok e
  obtain ⟨_, _, -, e⟩ := bind_ok e
  obtain ⟨_, _, e4, -⟩ := bind_ok e
  obtain ⟨_, _, e5⟩ := each_ok _ _ e4 a (List.mem_finRange a)
  rw [if_pos ha] at e5
  obtain ⟨_, _, e6, -⟩ := bind_ok e5
  have g := needs _ _ _ _ e6
  exact ⟨g.1, (take_length e2).2.1 ▸ g.2.1⟩

theorem once : Once := by
  intro Γ K O D
  have R := rules Γ K O D
  refine ⟨fun u v x tr m i f hf request h r s => ?_, fun x tr m b u y s r => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩, fun q s out y e => ?_, ?_⟩
  · have hr x tr m b y s r (e : (f x tr m b y s).run = some (.ok r)) : y.rank ≤ i ∧ i < r.1.2.rank := by
      rcases i with _ | _ | _ | _ | _ | i <;> cases hf
      · obtain ⟨h1, h2⟩ := (R.2.2.2 x tr m b u y s r).1 e; omega
      · exact Bound.steps_rank K O u v 1 _ rfl x tr m b y s r e
      · exact Bound.steps_rank K O u v 2 _ rfl x tr m b y s r e
      · obtain ⟨h1, h2, h3⟩ := (R.2.2.2 x tr m b u y s r).2.1 e; omega
      · obtain ⟨h1, h2⟩ := (R.2.2.2 x tr m b u y s r).2.2 e
        rw [h1]
        rcases h2 with ⟨_, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> simp [Bound.Held.rank]
    intro b e
    simp only [Bound.blocking] at e
    split_ifs at e with c1 c2
    · cases e; exact .inl ⟨rfl, .inl c1, by simp [Except.isOk, Except.toBool]⟩
    · cases e; exact .inl ⟨rfl, .inr c2, by simp [Except.isOk, Except.toBool]⟩
    · obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e
      rcases y with _ | ⟨y, _⟩ <;> cases e2
      · exact .inr ⟨_, _, rfl, by simp [Except.isOk, Except.toBool]⟩
      · exact .inr ⟨_, _, rfl, by simpa [Except.isOk, Except.toBool] using hr _ _ _ _ _ _ _ e1⟩
  · refine (show Yields (commit K O D x tr b u y) fun r => ∃ l a sd cm, y = .rooted l ∧ r.2 = .committed l a sd cm from ?_) _ _ e
    cases y <;> first | exact .throw | (unfold commit; repeat' first | exact .pure ⟨_, _, _, _, rfl, rfl⟩ | refine .bind fun _ => ?_)
  · cases y <;> first | cases e | skip
    · rcases ((Bound.rules Γ K O [] [] x tr []).2 b (.approved _) s r).2.1 e with h | ⟨_, _, _, _, _, _, _, h, _⟩
      · exact .inl h
      · cases h
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    rw [(some_of e0).2] at e
    obtain ⟨k, _, ek, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨⟨c, n⟩, _, ec, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨z, _, ez, e⟩ := bind_ok e
    obtain ⟨F, _, eF, e⟩ := bind_ok e
    obtain ⟨ρ, _, eρ, e⟩ := bind_ok e
    cases e
    refine .inr ⟨⟨_, _, _, _, _, _, _, rfl, rfl, rfl, (attempt_is K ek).1, rfl, ⟨_, (some_of ec).1, rfl⟩, z, (some_of ez).1, rfl⟩, ?_⟩
    rintro _ _ _ _ _ p v lf ⟨⟩ h
    obtain ⟨rfl, hv, -⟩ := Bound.Held.sealed.inj h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hv
    rw [run_ends] at eF
    obtain ⟨F', eG, e3⟩ := Option.map_eq_some_iff.1 eF
    rw [(Prod.mk.inj (Except.ok.inj e3)).1] at eG
    obtain ⟨f, ef, rfl⟩ := Option.map_eq_some_iff.1 (some_of eρ).1
    exact ⟨z, (some_of ez).1, F, eG, f, ef, rfl⟩
  · rintro p v leaf rfl hb ⟨a, ha⟩
    unfold answer at e
    obtain ⟨_, _, e0, e⟩ := bind_ok e
    cases e0
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    obtain ⟨_, _, e1, e⟩ := bind_ok e
    cases e1
    obtain ⟨z, _, e2, e⟩ := bind_ok e
    rw [run_ends] at e2
    obtain ⟨z', e4, e3⟩ := Option.map_eq_some_iff.1 e2
    rw [(Prod.mk.inj (Except.ok.inj e3)).1] at e4
    refine Bound.names_of K _ x tr m b s { p with proof := (two b ++ s).drop (s.length - 30) ++ p.proof } z (late_names K O tr m b _ a ha) hb _ e4 ?_
    rcases z with ⟨_ | _, _⟩
    · cases e
    · rfl
  · obtain ⟨x, tr, m, rfl⟩ := R.1 q s out y e
    refine ⟨x, tr, m, rfl, ?_⟩
    unfold ready at e
    obtain ⟨z, -, e⟩ := Option.map_eq_some_iff.1 e
    split at e
    · cases e; rfl
    · cases e
  · rintro q ⟨s, h⟩ (rfl | ⟨x, tr, m, rfl⟩) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
end Late

theorem meeting : Meeting := by
  intro Γ K h p j ct tr k
  have e (l x) : (K p).ofPair l x j = (K j).ofPair l x p := by
    simp only [Signer.ofPair, (h p j).1, (h j p).1, (h p j).2.1, (h p j).2.2, Finset.pair_comm]
  have f : (K p).party = (K j).party := by funext a; simp only [Signer.party, (h p j).2.1]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Signer.gate, Bound.pass, Late.tag, e, f, (h p j).1, (h j p).1]
theorem forms : Forms := by
  refine ⟨fun C desc s r h e => ?_, fun C d r e => ?_, by decide +kernel⟩
  · obtain ⟨ρ, _, e1, -⟩ := Bound.bind_ok e
    rw [run_orElse] at e1
    revert e1
    generalize hf : List.find? _ _ = o
    cases o <;> rintro ⟨⟩
    have q := List.find?_some hf
    have := (of_decide_eq_true q).2
    cases desc with
    | nil => simp at h
    | cons a t =>
      have a1 : a = 1 := by simpa [head] using congrArg List.head? this
      subst a1
      rcases h with h | h <;> exact absurd (Option.some.inj h) (by decide)
  · obtain ⟨_, _, e1, -⟩ := Bound.bind_ok e
    simp [need] at e1
    cases e1

end Refine.Pingo
