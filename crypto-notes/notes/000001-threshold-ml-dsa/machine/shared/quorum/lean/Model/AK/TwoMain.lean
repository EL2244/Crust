import Model.AK.TwoAdv
import Model.AK.TwoPair
import Model.AK.TwoCorruption
import Model.AK.TwoEnc
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1} {nk cm : Nat} {cd : Codec}

theorem two_all : ∀ q : BQA K, Step2 cd nk cm q
  | .adv _ => two_adv
  | .corruption _ => by apply two_corruption
  | .q (.hash _) => two_hash
  | .q (.ro _) => two_ro
  | .q (.ek _) => by apply two_ek
  | .q (.hedge _) => two_hedge
  | .q (.derive ..) => two_derive
  | .q (.enc ..) => by apply two_enc
  | .q (.encTo ..) => by apply two_encTo
  | .q (.dec ..) => by apply two_dec
  | .q (.pair ..) => by apply two_pair
  | .q (.eval ..) => two_eval
  | .q (.check ..) => two_check
  | .q (.vkey ..) => two_vkey
  | .q (.seal ..) => two_seal
  | .q (.sum ..) => two_sum
  | .q (.mention _) => two_mention
  | .q (.tell _) => two_tell
theorem W_bind {α β : Type} (F : β → Tab (Slot K) → List (Slot K) → OSt K → Rat) (T : NP K α) (f : α → NP K β) :
    ∀ t u o, W nk cm F (T.bind f) t u o = W nk cm (fun a => W nk cm F (f a)) T t u o := by
  unfold W
  induction T with
  | ret x => intro t u o; simp only [Prog.bind, von]
  | coin d k ih => intro t u o; simp only [Prog.bind, von, ih]
  | ask q k ih => intro t u o; rcases q with (⟨b', j⟩ | ⟨b', l⟩ | j) | q <;> simp only [Prog.bind, von, ih]
theorem two_run (T : AP K Bool) : ∀ h s t u o l x b k, Rel2 (base h) s t u o l (baseX x) b k →
    W nk cm (fun v _ _ _ => ind v) (runN cd false ((T.via (fairA cd) h).map (·.1)) s) t u o ≤ X cd nk cm (fun r => ind r.1.1) (T.via boxL l) x b k := by
  induction T with
  | ret v => intro h s t u o l x b k _; simp only [Prog.via, Prog.map, Prog.bind, runN, W_ret, X_ret]; exact Rat.le_refl
  | coin d f ih =>
    intro h s t u o l x b k R
    simp only [Prog.via, Prog.map, Prog.bind, runN, W_coin, X_coin]
    exact E_mono _ fun z => ih z h s t u o l x b k R
  | ask q f ih =>
    intro h s t u o l x b k R
    by_cases c : FairA cd h q
    · have e : X cd nk cm (fun r => ind r.1.1) ((Prog.ask q f).via boxL l) x b k = X cd nk cm
          (fun r => X cd nk cm (fun r => ind r.1.1) ((f r.1.1).via boxL r.1.2) r.2.1 r.2.2.1 r.2.2.2) (boxL l q) x b k := Prog.E_run_bind ..
      rw [e]
      simp only [Prog.via, fairA, if_pos c, Prog.map, Prog.bind, runN, W_bind]
      refine two_all q h _ _ ⟨c, fun _ => X_nn (fun _ => ind_nonneg _) .., fun _ _ _ _ => W_ret _, fun a s t u o l x b k R => ?_⟩ s t u o l x b k R
      cases a <;> first | exact ih _ _ s t u o l x b k R | exact Rat.le_trans (le_of_eq' (W_ret _)) (X_nn (fun _ => ind_nonneg _) ..)
    · simp only [Prog.via, fairA, if_neg c, Prog.map, Prog.fail, Prog.bind, runN, W_coin, E_zero_dist]
      exact X_nn (fun _ => ind_nonneg _) ..
theorem fairX_run {α : Type} (T : XP K α) (g : α → Rat) : ∀ x z, ((T.via (fun s q => if FairX cd s q then .ask q fun a => .ret (a, (q, a) :: s)
    else Prog.fail) x).run (xb cd nk cm) z).E (fun r => g r.1.1) = X cd nk cm (fun r => g r.1) T x z.1 z.2 := by
  induction T with
  | ret v => intro x z; simp only [Prog.via, Prog.run, E_pure, X_ret]
  | coin d f ih => intro x z; simp only [Prog.via, Prog.run, E_bind, X_coin, ih]
  | ask q f ih =>
    intro x z
    by_cases c : FairX cd x q
    · rw [X_ask c]; simp only [Prog.via, if_pos c, Prog.bind, Prog.run, E_bind, ih]
    · simp only [Prog.via, if_neg c, Prog.fail, Prog.bind, Prog.run, E_bind, X, xst, E_zero_dist]
theorem rel2_init : Rel2 (K := K) [] {} (fun _ => none) [] {} {} [] {} ({}, []) :=
  ⟨⟨⟨fun _ _ => rfl, fun _ _ _ _ => rfl, nofun, fun _ _ h => absurd rfl h, fun _ _ _ _ => rfl, fun _ _ => rfl, nofun, fun _ _ _ h => absurd rfl h,
      fun _ _ _ h => absurd rfl h, nofun, nofun, fun _ => ⟨fun h => absurd rfl h, nofun⟩, fun _ h => absurd rfl h⟩,
    ⟨rfl, nofun, fun _ _ => Iff.rfl, nofun, nofun, fun _ _ _ _ _ => ⟨nofun, nofun⟩⟩,
    ⟨D.HF.nil, rfl, fun _ h => absurd rfl h, fun _ _ => ⟨rfl, trivial⟩, nofun, fun _ => (if_neg (by simp [kept, kindAt, makers])).symm,
      fun _ => ⟨rfl, nofun⟩, fun _ _ h => by simp [Car] at h, nofun, rfl, nofun, nofun, nofun, fun _ h => absurd rfl h⟩,
    ⟨fun _ _ _ => ⟨rfl, nofun⟩, rfl, nofun, rfl, List.nodup_nil, ⟨nofun, List.nodup_nil, nofun⟩, rfl, rfl, rfl, rfl⟩, rfl, nofun⟩,
   ⟨fun _ _ _ _ _ h => absurd rfl h, nofun, fun _ => ⟨nofun, nofun⟩⟩⟩
theorem hopTwo (K : Kem1) : StmtTwo K := fun cd nk cm T => by
  have a := two_run (cd := cd) (nk := nk) (cm := cm) T [] _ _ _ _ _ [] _ _ rel2_init
  have e := fairX_run (cd := cd) (nk := nk) (cm := cm) (onL T) ind [] ({}, {}, [])
  have f : X cd nk cm (fun r => ind r.1) (onL T) [] {} ({}, []) = X cd nk cm (fun r => ind r.1.1) (T.via boxL {}) [] {} ({}, []) := Prog.E_run_map ..
  refine Rat.le_trans a (le_of_eq' ?_)
  rw [← f, ← e]
  show _ = (((Dist.pure _).bind _).map Prod.fst).E _
  rw [E_map, E_bind]
  exact ((E_pure (α := ISt K × KX K) _ _).trans (Prog.E_run_map (xb cd nk cm) _ (Prod.fst (β := XH K)) _ fun r => ind r.1)).symm

end E2E.AK
