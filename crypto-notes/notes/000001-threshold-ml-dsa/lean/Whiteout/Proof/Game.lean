import Common.LowBits.Proof.Prog
import Whiteout.Statement.Simulator.Scheme
/-! # Whiteout's game is the general game -/

noncomputable section
namespace Whiteout
open Common Classical Finset Function
open scoped ENNReal
variable {N : ℕ} [NeZero N] {S : Setting N} (hS : S.Valid) {R : Rule N} (hR : R.Valid) (A : Mat)

def stateOf (s : General.S0 (ty N)) : State N :=
  ⟨logOf s.view.2, fun i d => (s.tok i d).map (Prod.map id toPair), fun i c => (s.opn i c).map toPair,
    fun i c => entry (s.led i c)⟩

def startOf (S : Setting N) (E : Setup N) : General.S0 (ty N) :=
  ⟨((E.t, seen S E), []), E.share, E.G, E.H, E.mask, fun _ _ => none, fun _ _ => none, fun _ _ => .none⟩

def Keeps (S : Setting N) (E : Setup N) (m : ℕ) (s : General.S0 (ty N)) : Prop :=
  s.view.1 = (E.t, seen S E) ∧ s.sh = E.share ∧ s.Hc = E.G ∧ s.H = E.H ∧ s.u = E.mask ∧ s.view.2.length = m

theorem put_map {α β γ δ : Type} (g : γ → δ) (f : α → β → γ) (a : α) (b : β) (x : γ) :
    (fun a' b' => g (General.upd2 f a b x a' b')) = put (fun a' b' => g (f a' b')) a b (g x) := by
  funext a' b'
  unfold General.upd2 put
  by_cases h : a' = a
  · subst h
    by_cases h' : b' = b
    · subst h'; simp
    · simp [update_of_ne h']
  · simp [update_of_ne h]

theorem nonce_eq (k : Class N) : gauss₂ √(S.P.hide₁ k) √(S.P.hide₂ k) = ((par hS hR A).Dm k 1).map toPair := by
  have e : General.Slots.rt 1 = 1 := by simp [General.Slots.rt]
  rw [gauss₂_eq (var_pos hS k).1 (var_pos hS k).2]
  simp only [par, e, one_mul]

theorem lam_eq (s : Session N) (i : Fin N) : (par hS hR A).lam s.2.1 i = lagrange s i := by
  unfold General.Par.lam lagrange
  refine prod_congr (by congr!) fun j _ => div_eq_mul_inv _ _

theorem mask_eq (u : Session N → Fin N × Fin N → Vec 5 Fq) (E : Setup N) (hE : u = E.mask) (s : Session N) (i : Fin N) :
    (par hS hR A).kmask s i + General.mask ((par hS hR A).HS s) (u s) i = maskOf S R E s i := by
  subst hE
  have key (p : Fin N → Prop) [DecidablePred p] (a b : Fin N → Vec 5 Fq) :
      ∑ j ∈ s.2.1 with p j, (if j ∈ S.corrupt then a j else b j) =
        ∑ j ∈ s.2.1 ∩ S.corrupt with p j, a j + ∑ j ∈ s.2.1 \ S.corrupt with p j, b j := by
    rw [sum_ite]
    congr 1 <;> refine sum_congr ?_ fun _ _ => rfl <;> ext j <;> simp <;> tauto
  have h1 := key (i < ·) (fun j => R.known s (i, j)) fun j => E.mask s (i, j)
  have h2 := key (· < i) (fun j => R.known s (j, i)) fun j => E.mask s (j, i)
  unfold maskOf
  simp only [ite_apply]
  rw [h1, h2, add_sub_add_comm]
  unfold General.Par.kmask General.mask General.Par.HS
  congr!

theorem challenge_eq (E : Setup N) (s : Session N) (o : Fin N → Opening) :
    ((par hS hR A).chosen s E.t ((par hS hR A).W s fun j => (s.cls, o j)) fun j =>
      E.H ((par hS hR A).pts E.t s ((par hS hR A).W s fun j => (s.cls, o j)) j)).map Subtype.val =
      challenge S R E s o := by
  unfold General.Par.chosen
  rw [Option.map_map]
  rfl

theorem step_eq (E : Setup N) (B : General.Adv (ty N)) (y : Query N) {m : ℕ} {s : General.S0 (ty N)} (h : Keeps S E m s)
    (hy : B.next s.view = toQry y) : (General.step0 (par hS hR A) B s).map stateOf = answer S A R E (stateOf s) y ∧
      ∀ s' ∈ (General.step0 (par hS hR A) B s).support, Keeps S E (m + 1) s' := by
  obtain ⟨⟨pub, hist⟩, sh, Hc, H, u, tok, opn, led⟩ := s
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  have one {a : General.S0 (ty N)} {b : State N} (e : stateOf a = b) (k : Keeps S E (hist.length + 1) a) :
      (PMF.pure a).map stateOf = pure b ∧ ∀ s' ∈ (PMF.pure a).support, Keeps S E (hist.length + 1) s' :=
    ⟨by rw [PMF.pure_map, e]; rfl, fun s' hs => by rw [PMF.mem_support_pure_iff] at hs; exact hs ▸ k⟩
  unfold General.step0 answer
  simp only [hy]
  rcases y with ⟨i, k, o⟩ | p | ⟨i, k⟩ | ⟨i, c⟩ | ⟨i, c, o⟩ | ⟨i, c⟩ <;> simp only [toQry]
  · exact one rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact one rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · by_cases hi : i ∈ S.corrupt
    · rw [if_pos hi, if_pos (show i ∈ (par hS hR A).C from hi)]
      exact one rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [if_neg hi, if_neg (show i ∉ (par hS hR A).C from hi), nonce_eq hS hR A]
      refine ⟨?_, fun s' hs => ?_⟩
      · change _ = PMF.bind (PMF.map _ _) _
        rw [PMF.map_comp, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure ?_)
        simp only [comp, stateOf]
        rw [put_map (Option.map (Prod.map id toPair))]
        rfl
      · obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [stateOf]
    rcases e : tok i (c.2.2 i) with _ | ⟨k, r⟩
    · exact one rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [Option.map_some, Prod.map, id]
      by_cases h1 : k = General.Ty.Ct.kc (τ := ty N) c ∧ (par hS hR A).chk2 led i c
      · rw [if_pos h1]
        refine one (.trans ?_ (if_pos h1).symm) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [stateOf]
        rw [put_map (Option.map (Prod.map id toPair)), put_map (Option.map toPair), put_map entry,
          show (par hS hR A).resv c = .reserved from if_pos trivial]
        rfl
      · rw [if_neg h1]
        exact one (.trans rfl (if_neg h1).symm) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [stateOf]
    rcases e : opn i c with _ | r
    · exact one rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [Option.map_some]
      split_ifs with h1 h2 h2
      · rw [← challenge_eq hS hR A]
        generalize (par hS hR A).chosen c _ _ _ = ch
        refine one ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [stateOf]
        rw [put_map (Option.map toPair), put_map entry]
        rcases ch with _ | ch
        · rw [show (par hS hR A).entryOf c none = .none from if_pos trivial]; rfl
        · rw [show (par hS hR A).entryOf c (some ch) = .settled ch from if_pos trivial]
          simp only [add_assoc]
          rw [mask_eq hS hR A _ E rfl, lam_eq]
          simp only [Option.map_some]
          rfl
      · exact absurd (fun j hj => (h1 j hj).2) h2
      · exact absurd (fun j hj => ⟨rfl, h2 j hj⟩) h1
      · exact one rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [stateOf]
    rcases e : opn i c with _ | r
    · exact one rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine one ?_ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [stateOf]
      rw [put_map (Option.map toPair), put_map entry, show (par hS hR A).entryOf c none = .none from if_pos trivial]
      rfl

theorem bind_congr_on {α β : Type} {p : PMF α} {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ha]

theorem run_eq (E : Setup N) (B : Adversary N) (n : ℕ) : ∀ m ≤ n,
    (General.run (General.step0 (par hS hR A) (lifted A R B n)) (.pure (startOf S E)) m).map stateOf = play S A R E B m ∧
      ∀ s ∈ (General.run (General.step0 (par hS hR A) (lifted A R B n)) (.pure (startOf S E)) m).support, Keeps S E m s
  | 0, _ => ⟨PMF.pure_map _ _, fun s hs => by
      rw [General.run, PMF.mem_support_pure_iff] at hs; exact hs ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | m + 1, hm => by
    obtain ⟨e, k⟩ := run_eq E B n m (by omega)
    have st (s) (hs : Keeps S E m s) := step_eq hS hR A E (lifted A R B n) (B.next E.t (seen S E) (stateOf s).log) hs (by
      simp only [lifted, hs.2.2.2.2.2, hs.1, if_pos (show m < n by omega)]; rfl)
    refine ⟨?_, fun s' hs' => ?_⟩
    · rw [General.run, PMF.map_bind, bind_congr_on fun s hs => (st s (k s hs)).1, play, ← e]
      exact (PMF.bind_map _ stateOf fun x => answer S A R E x (B.next E.t (seen S E) x.log)).symm
    · obtain ⟨s, hs, hs'⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs'
      exact (st s (k s hs)).2 s' hs'

theorem run_bind {σ : Type} (f : σ → PMF σ) (p : PMF σ) : ∀ n, General.run f p n = p.bind fun s => General.run f (.pure s) n
  | 0 => (PMF.bind_pure p).symm
  | n + 1 => by rw [General.run, run_bind f p n, PMF.bind_bind]; rfl

theorem bind_unif {X Y : Type} {i i' : Fintype X} {n n' : Nonempty X} {f g : X → PMF Y} (h : ∀ x, f x = g x) :
    (@General.unif X i n).bind f = (@PMF.uniformOfFintype X i' n').bind g := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact congrArg (PMF.bind _) (funext h)

theorem init_eq : General.init0 (par hS hR A) = (setup S A).map (startOf S) := by
  unfold setup General.init0 General.Par.keygen
  rw [show gauss₂ 64 S.P.π₂ = (par hS hR A).Dk.map toPair from
    gauss₂_eq (by norm_num) (Nat.cast_pos.2 (facts hS.1).nums.2.2.1)]
  simp only [Bind.bind, Pure.pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_map, comp_def]
  refine congrArg (PMF.bind _) (funext fun s => bind_unif fun a => bind_unif fun G => bind_unif fun H =>
    bind_unif fun u => congrArg PMF.pure ?_)
  have e : s + (par hS hR A).δ ((par hS hR A).Abar s) = s := add_zero s
  rw [e]
  rfl

/-- A forgery in Whiteout's game is a win of the lifted adversary in the general game. -/
theorem game_le (B : Adversary N) (n : ℕ) :
    (mean (setup S A) fun E => mean (play S A R E B n) fun x =>
      LowBits.oneIf (Wins A R E x.log (B.out E.t (seen S E) x.log))) ≤ General.win0 (par hS hR A) (lifted A R B n) (n + 1) := by
  rw [General.win0, General.Pr, LowBits.outer_eq, run_bind, init_eq, PMF.bind_map, LowBits.mean_bind]
  refine LowBits.mean_mono fun E => ?_
  obtain ⟨e, k⟩ := run_eq hS hR A E B n n le_rfl
  rw [← e, LowBits.mean_map, comp_apply, General.run, LowBits.mean_bind]
  refine LowBits.mean_mono_on fun s hs => ?_
  obtain ⟨⟨pub, hist⟩, sh, Hc, H, u, tok, opn, led⟩ := s
  obtain ⟨rfl, rfl, rfl, rfl, rfl, hl⟩ := k _ hs
  unfold General.step0
  simp only [lifted, hl, lt_irrefl, if_false]
  rw [LowBits.mean_pure]
  refine LowBits.oneIf_mono fun ⟨h1, h2, h3⟩ => ⟨h1, ?_, fun i c o hm => ?_⟩
  · exact List.mem_cons.2 (.inl (Prod.ext rfl (congrArg General.Rsp.ct h2.symm)))
  · rcases List.mem_cons.1 hm with h | h
    · cases h
    · exact h3 i c o.2 (List.mem_map.2 ⟨_, h, rfl⟩)

end Whiteout
end
