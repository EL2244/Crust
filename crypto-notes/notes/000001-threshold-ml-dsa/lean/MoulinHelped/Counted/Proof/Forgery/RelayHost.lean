import MoulinHelped.Counted.Proof.Forgery.RelayHeavy
import MoulinHelped.Counted.Proof.Forgery.RelayPlain
import MoulinHelped.Counted.Proof.Forgery.Thin
import MoulinHelped.Counted.Proof.Programs.RelayHost
import MoulinHelped.Counted.Proof.Programs.SafeMany
open Cost MoulinHelped.Counted.Forgery
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace MoulinHelped.Counted.Programs.Relay.Whole
open Classical Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open MoulinHelped.Counted.Programs.Safe MoulinHelped.Safe
open scoped ENNReal
variable {G : Setup} {α Q Z : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' : Code} {a : Past} {j n m m' β π : ℕ}
  {t : Shelf G} (k : Kit G)

abbrev fresh : Past := ⟨0, num 0, num 0⟩
theorem grown_zero {κ b : ℕ} : Grown κ b 0 (num 0) (num 0) :=
  have s : Since κ (num 0) (num 0) := ⟨le_rfl, ∅, le_rfl, fun _ e => (nomatch e), fun _ _ => rfl⟩
  ⟨by decide, fun _ => ⟨⟨⟨0, le_rfl, rfl⟩, Thin.lean_zero _, fun _ => ⟨0, get_zero _, Nat.zero_le _⟩, s⟩, s⟩⟩
theorem ev_start {x : Party G → Dig} (h : Ev E v BackTabs.mk backTabs c m) (h' : Ev E v x (table (sized 514)) c' m') :
    Ev E v ({ seeds := x } : Shelf G) (shelf fresh 0 0) (.comp (.pair (.num 0) (ap .put (ap .put (.num 0) (.pair (.num 0) .fst))
      (.pair (.num 1) .snd))) (.pair c c')) (m + m' + 30) := by
  refine (Ev.comp (e' := ({ seeds := x } : Shelf G)) (r' := shelf fresh 0 0) (m' := 28) (h.two h') ?_).le (by omega)
  rintro _ ⟨u, u', rfl, g, g'⟩
  have z : blocky (num 0) := fun _ => ⟨0, get_zero _, by simp⟩
  refine ⟨pair (num 0) (((num 0).put (num 0).path u).put (num 1).path u'), _, rfl, ⟨⟨le_rfl, fun _ => get_zero _, fun _ => ⟨0, get_zero _, by simp⟩⟩,
    ⟨Nat.le_add_left 1 _, rfl, fun _ => get_zero _, fun _ => (get_zero _).symm ▸ z⟩, le_rfl, Nat.zero_le _, fun i => ?_⟩,
    by simp only [Val.fst, Val.snd, Val.size, Nat.size_zero, Nat.size_one]; omega⟩
  change field fresh 0 i _ (Val.get (Val.put _ _ _) _)
  rw [get_put, get_put, get_zero]
  have f : sized 2 false (num 0) := ⟨rfl, by decide⟩
  unfold field; split <;> try simp only [num.injEq, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, zero_ne_one, if_false, if_true]
  · exact g
  · exact g'
  all_goals first | exact ⟨rfl, le_rfl⟩ | trivial | exact fun _ => (get_zero _).symm ▸ f | exact fun _ => get_zero _ |
    exact ⟨fun _ => get_zero _, fun _ _ e => nomatch e⟩ | exact ⟨grown_zero, fun _ => get_zero _, fun _ _ e => nomatch e⟩ |
    exact ⟨grown_zero, fun _ => ⟨get_zero _, fun e => absurd rfl e⟩⟩
theorem start_made : Made 70000 fun g => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) v,
    Cost.Ex E δ J v (Shelf.first k) (Cost.both hostKeys (shelf fresh 0 0)) g (2 ^ 96 + 2 ^ 94 + 4 * π + (2 ^ 16 + 4 * π) * G.n) := by
  apply Exists.intro; refine ⟨fun E β π L δ Q R J v => ?_, ?_⟩
  · apply exLe
    · apply exAs ((fun x : (Party G → Bytes) × (Party G → Dig) => (x.1, ({ seeds := x.2 } : Shelf G))) <$>
        (fun x : Party G → Dig => (fun h => (k.K.gen (x h)).1, x)) <$> sample (unif _)) rfl
      apply exMap ((Safe.first_made k).spec E β π _ _ _ δ v)
      exact fun z => ev_both (Ev.unload (f := z.a.1) inferInstance) (ev_start (backTabs_made.spec E _) inferInstance)
    · have := Nat.mul_le_mul_left G.n (Nat.size_le.2 (seats_lt (E := E)))
      have : 2 ^ 93 + 2 ^ 16 ≤ 2 ^ 94 := by decide +kernel
      revert this; generalize 2 ^ 96 = x; generalize 2 ^ 93 = y; generalize 2 ^ 94 = z; intro; nlinarith
  · exact Sized.out.trans (by decide +kernel)
def codes : List Code := List.replicate 8 (sendCode .fst) ++ [sendCode (retag 2), sendCode (retag 6), .comp (hash_made k).code whole,
  .pair (.num 0) .snd, .pair (.num 0) .snd, .comp (nonce_made k).code .snd, .comp (seed_made k).code .snd, .comp (enc_step k).code whole,
  .comp (pair_made k).code (spread 5), .comp (outside_made k).code (spread 3), .comp (run_made k).code (spread 2),
  .comp (tag_made k).code (spread 2), .comp (check_made k).code (spread 3), .comp (brief_made k).code (spread 3),
  .comp (late_made k).code (spread 3), .comp (drawsAt_made k).code (spread 2), .comp (dithAt_made k).code (spread 3),
  .comp (wide_made k).code .snd, .comp (showAt_made k).code (spread 2), .comp (refusedAt_made k).code (spread 2),
  sendCode .fst, sendCode .fst, sendCode .fst]
abbrev hostCode : Code := .comp (Cost.pick (.comp .fst .fst) (codes k) 0) (.pair (.comp .snd (.comp .snd .fst)) .snd)
theorem picked {J : Port Q R} {p : Prog Q R (α × Shelf G)} {r : Cost.Rep α} {a' : Past} {n' s f : ℕ} (i : ℕ) (e : (codes k)[i]? = some c) (ht : v.fst = num i)
    (h : Cost.Ex E δ J (pair v w) p (Cost.both r (shelf a' j n')) c m) (l : m + 1000 ≤ f) (la : a' ≤ a.next := by first | exact le_rfl | exact Past.le_next _) (ln : n' ≤ n + 160 := by omega)
    (hi : i < 32 := by omega) : Cost.Ex E δ J (pair (pair v.fst (pair (num s) v)) w) p (Cost.both r (shelf a.next j (n + 160))) (hostCode k) f := by
  have e₁ : run E (.comp .fst .fst) (pair v w) = pure (num i, 3) := congrArg (fun w => Prog.ret (w, 3)) ht
  have e₂ : run E (.pair (.comp .snd (.comp .snd .fst)) .snd) (pair (pair v.fst (pair (num s) v)) w) = pure (pair v w, 7) := rfl
  refine ((Ex.pick e₁ e h).after e₂).mono (fun _ _ g => ⟨g.1, g.2.mono la le_rfl ln g.2.2.2.2.1⟩) ?_
  have := Nat.size_le.2 (show i < 2 ^ 5 from hi)
  have := Nat.mul_le_mul (show i + 1 ≤ 32 from hi) (show 3 + 3 * i.size + 6 ≤ 24 by omega)
  omega
theorem light_host [L : Lends E G k β π] {f' : ℕ} {φ : Fees} {x : SecretCall G} (e : heavier (.inr x) = false) (hv : secCall β x v) (h : shelf a j n t w)
    (r : Room j t) (l₂ : 33 * big β + 3 * π + 2 * f' ≤ φ.ora) :
    Cost.Ex E δ (near false (big β + 2 ^ 13) f') (pair (pair v.fst (pair (num 1) v)) w)
           (t.answer k x) (Cost.both (secReply x) (shelf a.next j (n + 160))) (hostCode k) (secFee φ x) := by
  have g : Big (big β) := by have := L.large; unfold Big big; omega
  have := g.1
  have s := seat_sized (E := E) (k := k)
  cases x <;> cases e <;> dsimp only [secFee]
  case hash y => exact picked k 10 rfl hv.1 (((hash_made k).spec E δ _ f' a j n t y w _ g h hv.2).after (k := 5) rfl) (by omega)
  case hedge => exact picked k 11 rfl hv.1 (exPure (n := 3) ⟨_, _, rfl, ⟨trivial, h⟩, le_rfl⟩) (by omega)
  case source => exact picked k 12 rfl (hv ▸ rfl) (exPure (n := 3) ⟨_, _, rfl, ⟨trivial, h⟩, le_rfl⟩) (by omega)
  case nonce => exact picked k 13 rfl (hv ▸ rfl) (((nonce_made k).spec E δ _ a j n t w h).after (k := 1) rfl) (by omega)
  case seed => exact picked k 14 rfl (hv ▸ rfl) (((seed_made k).spec E δ _ a j n t w h r).after (k := 1) rfl) (by omega)
  case enc y =>
    refine picked k 15 rfl hv.1 (((enc_step k).spec E β π δ _ a j n t y w _ h r hv.2).after (k := 5) rfl) ?_
    have : 2 ^ 18 ≤ big β := by omega
    generalize 2 ^ 18 = x at *; omega
  case pair o ct i x y =>
    obtain ⟨_, _, _, _, rfl, h₂, h₃, h₄, h₅⟩ := hv
    exact picked k 16 rfl rfl (((pair_made k).spec E β π δ _ f' a j n t o ct i x y w _ _ _ _ _ g h r (s o) h₂ h₃ h₄ h₅).after (k := 51) rfl) (by omega)
  case outside o ct y =>
    obtain ⟨_, _, rfl, h₂, h₃⟩ := hv
    exact picked k 17 rfl rfl (((outside_made k).spec E β π δ _ f' a j n t o ct y w _ _ _ g h (s o) h₂ h₃).after (k := 25) rfl) (by omega)
  case run i y =>
    obtain ⟨_, _, rfl, h₁, h₂⟩ := hv
    exact picked k 18 rfl rfl (((run_made k).spec E δ _ f' a j n t i y w _ _ g h r h₁ h₂).after (k := 15) rfl) (by omega)
  case tag i y =>
    obtain ⟨_, _, rfl, h₁, h₂⟩ := hv
    exact picked k 19 rfl rfl (((tag_made k).spec E δ _ f' a j n t i y w _ _ g h h₁ h₂).after (k := 15) rfl) (by omega)
  case check i y τ =>
    obtain ⟨_, _, _, rfl, h₁, h₂, h₃⟩ := hv
    exact picked k 20 rfl rfl (((check_made k).spec E δ _ f' a j n t i y τ w _ _ _ g h h₁ h₂
      (sized_le (by unfold big; omega) h₃)).after (k := 25) rfl) (by omega)
  case commitHash i b y =>
    obtain ⟨_, _, rfl, h₁, h₃⟩ := hv
    exact picked k 21 rfl rfl (((brief_made k).spec E δ _ f' a j n t i b y w _ _ _ g h h₁ ⟨rfl, Small.out b⟩ h₃).after (k := 25) rfl) (by omega)
theorem heavy_host [L : Lends E G k β π] {f : ℕ} {φ : Fees} {x : SecretCall G} (no : ¬ Linking.Sec.isOra x) (e : heavier (.inr x) = true) (hv : secCall β x v)
    (h : shelf a j n t w) (l : 39171000000 + f ≤ φ.sec) (l' : 5916000000000 + 152 * f ≤ φ.show) :
    Cost.Ex E δ (near true (2 ^ 15) f) (pair (pair v.fst (pair (num 1) v)) w)
           (t.answer k x) (Cost.both (secReply x) (shelf a.next j (n + 160))) (hostCode k) (secFee φ x) := by
  cases x <;> cases e <;> dsimp only [secFee]
  case ask => exact absurd rfl no
  case onlinePad i y b =>
    obtain ⟨_, _, rfl, h₁, h₂⟩ := hv
    exact picked k 22 rfl rfl (((late_made k).spec E δ f a j n t i y b w _ _ _ h h₁ h₂ ⟨rfl, Small.out b⟩).after (k := 25) rfl) (by omega)
  case draws i x =>
    obtain ⟨_, rfl, h₁⟩ := hv
    exact picked k 23 rfl rfl (((drawsAt_made k).spec E δ f a j n t i x w _ _ h h₁ ⟨rfl, Small.out x⟩).after (k := 15) rfl) (by omega)
  case dither i y o =>
    obtain ⟨_, _, _, rfl, h₁, h₂, h₃⟩ := hv
    exact picked k 24 rfl rfl (((dithAt_made k).spec E δ f a j n t i y o w _ _ _ h h₁ h₂ h₃).after (k := 25) rfl) (by omega)
  case wideMask => exact picked k 25 rfl (hv ▸ rfl) (((wide_made k).spec E δ _ a j n t w h).after (k := 1) rfl) (by omega)
  case disclose i l =>
    obtain ⟨_, _, rfl, h₁, h₂, h₃⟩ := hv
    exact picked k 26 rfl rfl (((showAt_made k).spec E δ f a j n t i l w _ _ h h₁ h₂.1 h₃).after (k := 15) rfl) (by omega)
  case refused i x =>
    obtain ⟨_, _, rfl, h₁, h₂⟩ := hv
    exact picked k 27 rfl rfl (((refusedAt_made k).spec E δ f a j n t i x w _ _ h h₁ h₂).after (k := 15) rfl) (by omega)
end MoulinHelped.Counted.Programs.Relay.Whole
