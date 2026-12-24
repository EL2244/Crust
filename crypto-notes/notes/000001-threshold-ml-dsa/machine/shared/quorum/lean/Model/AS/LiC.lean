import Model.AS.LiB
namespace E2E.AS.Li
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.AR
open E2E.SKC.Li (bud_fail N0 n_bind n_map n_ite n_each n_Y n_Big n_H n_Bit n_Bytes n_Ek n_hash b_Big b_map b_each n_checks n_runChecks n_keysUp n_binds n_hashes n_innerWord n_agrees n_hear n_liftB n_rhello)
attribute [local irreducible] Lift M.bind M.get loc unifT
variable {K : Kem1} {cd : Codec} {U : Setup} {cap : Caps} {E : Env} {nk cm : Nat} {σ : Sh K} {h : Nat} {P : RProc K}

theorem l0 {α : Type} {T : BP K α} (n : N0 T) : Lift (loc cd nk cm σ T) 0 := l_loc cd nk cm σ n
theorem n_newSeed (P : RProc K) (th r) : N0 (newSeed P th r) := n_ite (n_map (n_H rfl) _) trivial
theorem l_sTags {th tl v} : Lift (sTags U P th tl v) 0 := get fun _ => thn (l_each l_gam _) fun _ => ret _ _
theorem l_readS {b : ISt K} {rid l} : Lift (readS b rid l) 0 :=
  thn (l_each (fun _ => l_look _) _) fun _ => thn (l_each (fun _ => l_look _) _) fun _ => ret _ _
theorem l_teach {v l} : Lift (teach σ v l) 0 :=
  thn (l_each (fun _ => by split; exact l_learn _ _; exact fail _) _) fun _ => ret _ _
theorem l_join {rid} : Lift (join U cap σ P rid) 0 :=
  ite (ret _ _) (get fun _ => thn (ite (ret _ _) (l_idl _)) fun _ => thn (l_idl _) fun a => by
    split
    · exact thn l_readS fun _ => thn (l_idl _) fun _ => ret _ _
    · exact fail _)
theorem l_burn1 {rid j} : Lift (burn1 U cap rid σ j) 0 := by
  unfold burn1; split
  · exact fail _
  · refine thn l_join fun _ => thn (l_idl _) fun a => ?_
    split
    · exact get fun _ => thn l_teach fun _ => ret _ _
    · exact fail _
theorem l_burnAll {rid} : ∀ (l : List Id) (σ : Sh K), Lift (burnAll U cap rid l σ) 0
  | [], _ => ret _ _
  | _ :: l, _ => thn l_burn1 fun σ => l_burnAll l σ
theorem l_burn {rid hd} : Lift (burn U cap σ rid hd) 0 := ite (ret _ _) (ite (fail _) (thn (l_burnAll _ _) fun _ => ret _ _))
theorem l_byHand {rid} : Lift (byHand U P rid) 0 :=
  get fun _ => thn l_readS fun _ => thn (l_each (fun _ => l_look _) _) fun _ => ret _ _
theorem l_pass {ρ : Rec K} {x} : Lift (pass U cap σ ρ x) 0 :=
  thn l_join fun _ => get fun _ => thn (l_idlMsg _ _) fun _ => thn (ite (ret _ _) l_teach) fun _ => ret _ _
theorem l_advance {n} {ρ : Rec K} : Lift (advance U cap σ n ρ) 0 := by
  unfold advance; dsimp only
  refine thn ?_ fun _ => thn l_sTags fun _ => thn (l_patch _ _) fun _ => ret _ _
  split
  · exact ret _ _
  · exact ite (fail _) (ite (ite (fail _) (thn l_byHand fun _ => ret _ _)) l_pass)
theorem l_speak {rid i q w} : Lift (speak σ rid i q w) 0 := thn (l_idlMsg _ _) fun _ => ret _ _
theorem l_padvance {n} {ρ : PRec K} : Lift (padvance U σ n ρ) 0 :=
  thn l_speak fun _ => thn l_sTags fun _ => thn (l_patch _ _) fun _ => ret _ _
theorem l_before {w n} : Lift (before U cap σ w n) 0 := by
  unfold AR.before; split <;> split
  · exact l_burn
  · exact fail _
  · exact thn l_advance fun _ => ret _ _
  · exact fail _
  · exact thn l_padvance fun _ => ret _ _
  · exact fail _
theorem l_vtags {y w} : ∀ (l : List Id) (σ : Sh K), Lift (sVtags cd U cap nk cm P y w l σ) 0
  | [], _ => ret _ _
  | _ :: l, _ => get fun _ => thn (by split; exact ret _ _; exact l_before; exact fail _) fun _ =>
      thn (l0 (n_Big rfl)) fun _ => thn (l_vtags l _) fun _ => ret _ _
theorem l_emit {ρ : Rec K} {ph hs} : Lift (sEmit cd U cap nk cm σ h ρ ph hs) 0 := by
  unfold sEmit; dsimp only
  refine thn (l0 (n_hashes ..)) fun _ => thn (l_vtags _ _) fun _ => thn (l0 (n_H rfl)) fun _ => get fun _ =>
    thn (ite (ret _ _) ?_) fun _ => thn (l0 (n_Bytes rfl)) fun _ => ret _ _
  generalize look (X := KN K) (Y := Inner) _ _ = o
  cases o
  · exact l_advance
  · exact ret _ _
theorem l_fin {rid} : Lift (sFin cd U cap nk cm σ h P rid) 0 :=
  ite (ret _ _) (thn (l0 (n_hashes ..)) fun _ => thn (l_vtags _ _) fun _ => thn (l0 (n_H rfl)) fun _ => get fun _ =>
    thn (ite (ret _ _) l_burn) fun _ => thn (l0 (n_Bytes rfl)) fun _ => ret _ _)
theorem l_no {j n} : Lift (sNo σ h P j) n := ret _ _
theorem l_ok {v} {k : (Id → Vec) → SP K} {n} (hk : ∀ e, Lift (k e) n) : Lift (sOk σ h P v k) n := by
  unfold sOk; split
  · exact l_no
  · exact l_no
  · exact hk _
theorem l_receive {x sum rc} {k : Common → Y → Vec → SP K} {n} (hk : ∀ c t v, Lift (k c t v) n) :
    Lift (sReceive cd U nk cm σ h P x sum rc k) n := by
  unfold sReceive; dsimp only
  exact thn (l0 (n_Big rfl)) fun _ => thn (l0 (n_ite trivial (n_Bit rfl))) fun _ =>
    ite l_no (thn (l0 (n_hash rfl)) fun _ => get fun _ => hk _ _ _)
theorem l_echo {th nm sent len x} {k : (Id → Vec) → Priv → SP K} {n} (hk : ∀ v p, Lift (k v p) n) :
    Lift (sEcho cd U nk cm σ h P th nm sent len x k) n := thn (l0 (n_checks ..)) fun _ => ite l_no (l_ok fun _ => hk _ _)
theorem l_spread {th nm sent x} {k : (Id → Vec) → Priv → SP K} {n} (hk : ∀ v p, Lift (k v p) n) :
    Lift (sSpread cd U nk cm σ h P th nm sent x k) n := thn (l0 (n_checks ..)) fun _ => ite l_no (l_ok fun _ => hk _ _)
theorem l_once {rid i x} : Lift (once σ rid i x) 0 := ite (ret _ _) (thn (l_idl _) fun _ => ret _ _)
theorem l_write {rid cs k x} : Lift (sWrite cd U cap nk cm σ h P rid cs k x) 0 := thn l_once fun _ => l_emit
theorem l_last {rid x sum rc} : Lift (sLast cd U nk cm σ h P rid x sum rc) 0 :=
  l_receive fun _ _ _ => l_echo fun _ _ => by
    split
    · exact thn (ite (ret _ _) (thn (l_idl _) fun _ => ret _ _)) fun _ => ret _ _
    · exact fail _
theorem up {α : Type} {T : M K α} (a : Lift T 0) (n : Nat) : Lift T n := mono a (Nat.zero_le _)
theorem l_keygen {rid cs x sum rc} : Lift (sKeygen cd U cap E nk cm σ h P rid cs x sum rc) 86 :=
  ite (up l_last _) (l_receive fun _ _ _ => ite (ite l_no (up l_emit _)) (ite
    (l_echo fun _ _ => bind (m := 0) (l_loc cd nk cm σ (b_each (fun _ => b_Big _) (List.range 86))) fun _ => l_emit)
    (ite (l_spread fun _ _ => up l_emit _) (l_echo fun _ _ => ite l_no (up l_write _)))))
theorem l_batch {rid cs x sum rc} : Lift (sBatch cd U cap nk cm σ h P rid cs x sum rc) 0 :=
  ite (ret _ _) (l_receive fun _ _ _ => ite (l_spread fun _ _ => l_emit) (l_echo fun _ _ => thn l_once fun _ => ret _ _))
theorem l_run {rid x sum rc} : Lift (sRun cd U cap nk cm σ h P rid x sum rc) 0 := by
  refine ite (ret _ _) (l_receive fun _ _ _ => ite l_no (thn (l0 (n_newSeed ..)) fun _ => thn (l0 (n_innerWord ..)) fun _ =>
    thn (l0 (n_runChecks ..)) fun _ => ?_))
  dsimp only; split
  · exact ret _ _
  · exact ret _ _
  · refine ite (get fun _ => l_emit) ?_
    split
    · exact ite (fail _) l_emit
    · exact ite (fail _) l_emit
    · exact l_write
    · exact fail _
theorem l_first {ns cts rc} : Lift (sFirst cd U cap nk cm σ h P ns cts rc) 0 := by
  unfold sFirst; dsimp only
  refine thn (l0 (n_keysUp ..)) fun u => ?_
  split
  · exact l_no
  · exact thn (l0 (n_binds ..)) fun _ => get fun _ => thn l_readS fun _ => thn (l_idlMsg _ _) fun _ => ret _ _
theorem l_pVtags {y o} : ∀ (l : List Id) (σ : Sh K), Lift (pVtags cd U cap nk cm P y o l σ) 0
  | [], _ => ret _ _
  | _ :: l, _ => get fun _ => thn (by generalize dueAt _ _ = d; split; exact ret _ _; exact l_before; exact fail _) fun _ =>
      thn (l0 (n_Big rfl)) fun _ => thn (l_pVtags l _) fun _ => ret _ _
theorem l_seal {ρ : PRec K} {th G Q} : Lift (sSeal cd U cap nk cm σ h ρ th G Q) 0 := by
  unfold sSeal; dsimp only
  exact thn (l_pVtags _ _) fun _ => thn (l0 (n_H rfl)) fun _ => get fun _ =>
    thn (ite (ret _ _) l_padvance) fun _ => thn (l0 (n_Bytes rfl)) fun _ => ret _ _
theorem l_begin {rid cs k ms I m} : Lift (sBegin cd U cap nk cm σ h P rid cs k ms I m) 0 := by
  unfold sBegin; dsimp only
  exact ite (ret _ _) (thn (l0 (n_liftB _)) fun _ => thn (l0 (n_hash rfl)) fun _ => thn (l0 (n_hash rfl)) fun _ => l_seal)
theorem l_unseal {φ tags} : Lift (sUnseal cd U cap nk cm σ P φ tags) 0 := by
  unfold sUnseal; dsimp only
  exact ite (ret _ _) (thn (l0 (n_each (fun _ => n_Bit rfl) _)) fun _ => ite (ret _ _) (thn (l_pVtags _ _) fun _ => ret _ _))
theorem l_seeds {κ} : ∀ (l : List Id) (σ : Sh K), Lift (seedsOf κ l σ) 0
  | [], _ => ret _ _
  | _ :: l, _ => thn l_speak fun _ => l_seeds l _
theorem l_shut {rid i I y} : Lift (sShut σ rid i I y) 0 := thn (l_idlMsg _ _) fun _ => ret _ _
theorem l_one {rid cs k t φ x sum} : Lift (sOne cd U E nk cm σ h P rid cs k t φ x sum) 0 := by
  unfold sOne; dsimp only
  refine thn (l0 (n_Bit rfl)) fun _ => ite (ret _ _) (thn (l0 (n_checks ..)) fun _ => thn l_speak fun _ =>
    ite (ret _ _) (thn (l_seeds _ _) fun _ => thn (l0 (n_liftB _)) fun o => ?_))
  cases o with
  | none => exact ret _ _
  | some L => exact thn (l0 (n_hash rfl)) fun _ => thn l_speak fun _ => thn l_sTags fun _ => ret _ _
theorem l_two {rid cs t φ x lk} : Lift (sTwo cd U nk cm σ h P rid cs t φ x lk) 0 := by
  unfold sTwo; dsimp only
  exact thn (l0 (n_checks ..)) fun _ => ite (ret _ _) (thn l_speak fun _ =>
    thn (l_each (fun _ => thn l_shut fun _ => ret _ _) _) fun _ => ret _ _)
theorem l_check {rid φ j ys} : Lift (sCheck U σ P rid φ j ys) 0 := by
  unfold sCheck
  exact ite (ret _ _) (thn l_speak fun _ => get fun _ =>
    thn (l_each (fun _ => ite (ret _ _) (thn (l_gam _) fun _ => ret _ _)) _) fun _ => ret _ _)
theorem l_sFree {rid t φ g b x} : Lift (sFree σ h P rid t φ g b x) 0 := by
  unfold sFree; dsimp only
  exact ite (ret _ _) (ite (ret _ _) (thn l_speak fun _ => ite l_no (thn (l_each (fun _ => l_shut) _) fun _ => ret _ _)))
theorem l_phase {t f} (hf : ∀ P rid cs k φ, Lift (f P rid cs k φ) 0) : Lift (sPhase σ h t f) 0 := by
  unfold sPhase; split
  · split
    · exact ite (ret _ _) (hf ..)
    · exact ret _ _
  · exact ret _ _
theorem l_hear {p nm x} : Lift (sHear cd U nk cm σ p nm x) 0 :=
  pt fun x => ⟨_, thn (l0 (n_hear (ag := agreesS x.2.L)
    (fun k st => by unfold agreesS; split; exact n_ite trivial (n_agrees ..); exact n_agrees ..) U σ.w p nm _)) fun a => ret (a, σ) _, rfl⟩

theorem l_step (np : Nat) (named : Bool) (σ : Sh K) (q : RCmd K) :
    Lift (sstep0 cd U cap E np nk cm named σ q) (q.isRo + 86 * q.isMsg) := by
  have easy : ∀ (q : RCmd K) (n m : Nat), Budget SKC.Li.isTie (rstep U cap E np named σ.w q) n → n ≤ m →
      Lift (asIs cd nk cm σ (rstep U cap E np named σ.w q)) m := fun _ n _ a e =>
    mono (bind (m := 0) (l_loc cd nk cm σ a) fun _ => ret _ _) e
  cases q with
  | hash x => exact easy (.hash x) 0 _ (n_map (n_Y rfl) _) (Nat.zero_le _)
  | ro c => exact easy (.ro c) 1 _ (b_map (b_Big _) _) (Nat.le_refl _)
  | ek p => exact easy (.ek p) 0 _ (n_map (n_Ek _) _) (Nat.zero_le _)
  | setEk p e => exact easy (.setEk p e) 0 _ trivial (Nat.zero_le _)
  | okRun p x => exact easy (.okRun p x) 0 _ trivial (Nat.zero_le _)
  | approve p x => exact easy (.approve p x) 0 _ (n_ite trivial trivial) (Nat.zero_le _)
  | withdraw p x => exact easy (.withdraw p x) 0 _ trivial (Nat.zero_le _)
  | task p hd name per seed =>
    refine easy (.task p hd name per seed) 0 _ (n_ite trivial (n_ite (bud_fail _ _) (n_ite (n_rhello ..) ?_))) (Nat.zero_le _)
    split
    · exact n_rhello ..
    · trivial
  | drop h => refine easy (.drop h) 0 _ ?_ (Nat.zero_le _); simp only [rstep]; split <;> trivial
  | copy h =>
    refine easy (.copy h) 0 _ ?_ (Nat.zero_le _)
    simp only [rstep]; split
    · exact n_ite (bud_fail _ _) trivial
    · trivial
  | handed h tags =>
    refine easy (.handed h tags) 0 _ ?_ (Nat.zero_le _)
    simp only [rstep]; split
    · exact n_ite trivial (n_ite trivial (n_bind (n_each (fun _ => n_Bit rfl) _) fun _ => trivial))
    · trivial
  | first h ns cts rc =>
    simp only [sstep0]; split
    · exact ite (ret _ _) (up l_first _)
    · exact ret _ _
  | fin h =>
    simp only [sstep0]; split
    · split
      · exact up l_fin _
      · exact ret _ _
    · exact ret _ _
  | reply h x sum rc =>
    simp only [sstep0]; split
    · split
      · exact up l_run _
      · split
        · exact mono l_keygen (by simp [RCmd.isMsg])
        · exact up l_batch _
        · exact up l_last _
      · exact ret _ _
    · exact ret _ _
  | request h ms I m =>
    simp only [sstep0]; split
    · split
      · exact up l_begin _
      · exact ret _ _
    · exact ret _ _
  | «unseal» h t tags => exact up (l_phase fun _ _ _ _ _ => l_unseal) _
  | phase h t x sum lk => exact up (l_phase fun _ _ _ _ _ => ite l_one (ite l_two (ret _ _))) _
  | check h t j ys => exact up (l_phase fun _ _ _ _ _ => l_check) _
  | free h t g b x => exact up (l_phase fun _ _ _ _ _ => l_sFree) _
  | hear p nm x => exact up l_hear _

end E2E.AS.Li
