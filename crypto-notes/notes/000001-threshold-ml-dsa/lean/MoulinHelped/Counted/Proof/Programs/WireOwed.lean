import MoulinHelped.Counted.Proof.Programs.LateOwes
import MoulinHelped.Counted.Proof.Programs.WireFacts
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' : Code} {a m m' β π : ℕ} {l : Link G}

def accOf : Step → Option (ℕ → Option Fp) | .accept y => some y | _ => none
def shutOf : Step → Option (ℕ → Option Fp) | .release y => some y | _ => none
theorem evAcc {x : Step} (h : Ev E v x step c m) : Ev E v (accOf x) (maybe (table (maybe fp))) (.comp (tagIs 4) c) (m + 30 + 1) := h.comp fun w u => by
  cases x
  exacts [evTagIs 4 0 u.2 (by decide) (by decide) nofun fun _ => rfl, evTagIs 4 1 u.2 (by decide) (by decide) nofun fun _ => rfl,
    evTagIs 4 2 u.2.1 (by decide) (by decide) nofun fun _ => rfl, evTagIs 4 3 u.2.1 (by decide) (by decide) nofun fun _ => rfl,
    evTagIs 4 4 u.2.1 (by decide) (by decide) (fun _ => ⟨_, rfl, u.2.2⟩) nofun, evTagIs 4 5 u.2.1 (by decide) (by decide) nofun fun _ => rfl,
    evTagIs 4 6 (let ⟨_, _, _, _, _, e, _⟩ := u.2; e ▸ rfl) (by decide) (by decide) nofun fun _ => rfl]
theorem evShut {x : Step} (h : Ev E v x step c m) : Ev E v (shutOf x) (maybe (table (maybe fp))) (.comp (tagIs 5) c) (m + 30 + 1) := h.comp fun w u => by
  cases x
  exacts [evTagIs 5 0 u.2 (by decide) (by decide) nofun fun _ => rfl, evTagIs 5 1 u.2 (by decide) (by decide) nofun fun _ => rfl,
    evTagIs 5 2 u.2.1 (by decide) (by decide) nofun fun _ => rfl, evTagIs 5 3 u.2.1 (by decide) (by decide) nofun fun _ => rfl,
    evTagIs 5 4 u.2.1 (by decide) (by decide) nofun fun _ => rfl, evTagIs 5 5 u.2.1 (by decide) (by decide) (fun _ => ⟨_, rfl, u.2.2⟩) nofun,
    evTagIs 5 6 (let ⟨_, _, _, _, _, e, _⟩ := u.2; e ▸ rfl) (by decide) (by decide) nofun fun _ => rfl]
theorem owes_eq (y : Step) : l.owes y = (gvOf y).elim ((accOf y).elim ((shutOf y).elim 0 fun x =>
    Late.owedFifth #l.task.signers (Late.among (x · ≠ none)) l.owed) fun x => Late.owedFourth #l.task.signers (Late.among (x · ≠ none))
      (Late.owedGaps l.task.row l.picks (Late.among (x · ≠ none)) x l.owed) l.owed) fun x => Late.owedThird #l.task.signers (Late.among (x · ≠ none)) l.owed := by
  cases y
  exacts [rfl, rfl, rfl, Late.owes_gv .., Late.owes_acc .., Late.owes_shut .., rfl]
variable (k)
theorem keepers_makes : Makes k (2 ^ 14) (fun β => wl (G := G) β) (fun l => #l.task.signers) (fun _ _ => upto 128) ⟨2 ^ 28, 0, 0, 400, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · exact (Ev.wantCode (e := #x.task.signers)).upto ((card_le_card (Programs.signers_sub x.task)).trans (card_old (wl.fine h).ok))
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem owes_makes : Makes k (2 ^ 17) (fun β => _root_.Cost.both (wl (G := G) β) step) (fun x => x.1.owes x.2) (fun _ _ => vals) ⟨2 ^ 38, 0, 0, 402, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · apply ((keepers_makes k).call (x := x.1) Ev.want).keep; intro u hu
      have N {t : Val} : Ev E (pair (pair w u) t) #x.1.task.signers (upto 128) (.comp .snd .fst) 3 := ⟨_, _, rfl, hu, le_rfl⟩
      have O {t : Val} : Ev E (pair (pair w u) t) x.1.owed vals _ _ := inferInstance
      have Y : Ev E (pair w u) x.2 step _ _ := inferInstance
      beta_reduce; rw [owes_eq]
      apply evElim' inferInstance
      · apply evElim' (evAcc Y)
        · apply evElim' (evShut Y) Ev.want
          exact fun z => (evBoth N (evBoth ((ev_snd z.ok).comp (Late.among_made.spec E _ _ _)) (evBoth O evUnit))).comp (Late.owedFifth_made.spec E _ _ _)
        · intro z
          have T := (ev_snd (E := E) (v := pair w u) z.ok).comp (Late.among_made.spec E _ _ _)
          exact (evBoth N (evBoth T (evBoth ((evBoth (inferInstance : Ev E _ x.1.task.row row _ _) (evBoth (inferInstance : Ev E _ x.1.picks picking _ _)
            (evBoth T (evBoth (ev_snd z.ok) (evBoth O evUnit))))).comp (Late.owedGaps_made.spec E _ _ _ _ _)) (evBoth O evUnit)))).comp
            (Late.owedFourth_made.spec E _ _ _ _)
      · exact fun z => (evBoth N (evBoth ((ev_snd z.ok).comp (Late.among_made.spec E _ _ _)) (evBoth O evUnit))).comp (Late.owedThird_made.spec E _ _ _)
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable {k}
def triesOf (p : Option Bytes) : List ℕ := p.elim [] fun f => (List.range ((f.length - 15488) / 5377)).map fun i => (f.getD (5377 * i) 0).val
theorem triesIn_eq (y : Bytes) (p : Option Bytes) : triesIn (auxOf y p) = triesOf p := by
  have e : (auxOf y p).dropWhile (· ≠ 256) = p.elim [] fun p => 256 :: p.map (·.val) := by
    rw [auxOf, List.dropWhile_append_of_pos fun x m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; have := z.isLt; simp; omega]
    cases p <;> simp
  unfold triesIn; rw [e]; cases p with
  | none => rfl
  | some f =>
    simp only [Option.elim, List.tail_cons, List.length_map, triesOf]
    exact List.map_congr_left fun i _ => List.getD_map f 0 (·.val)
theorem triesOf_made : Made (2 ^ 11) fun g => ∀ E (z : Held (maybe noted')), Ev E z.w (Late.among (· ∈ triesOf z.a)) Late.tried g (2 ^ 30) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have A : Ev E z.w (triesOf z.a) (many (sized 10) 64) _ _ := evElim' (ev_id z.ok) evNil fun f => by
      have N : Ev E (pair z.w f.w) ((f.a.length - 15488) / 5377) (upto 64) _ _ :=
        Ev.wantCode.upto (by have := (sized_pack.1 f.ok).2; omega)
      exact (inferInstance : Ev E _ _ (many (sized _) _) _ _).as fun _ q => many_mono (fun _ _ => sized_le (by decide +kernel)) q q.1
    apply Ev.le
    · apply A.keep; intro u hu
      generalize triesOf z.a = T at hu ⊢
      have : Has _ T u := ⟨hu⟩
      exact Late.ev_among (d := fun _ => inferInstance) inferInstance
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem deposits_eq (x : Response G) : l.deposits x = if l.n = 19 ∧ l.attempts = 0 ∧ ¬ l.task.attempts = 0 then
    (sentOf x).elim x fun b => .sent { b with sum := b.sum + l.owed } else x := by
  cases x <;> simp only [Link.deposits, sentOf, Option.elim] <;> split_ifs <;> rfl
variable (k)
theorem deposits_makes : Makes k (2 ^ 13) (fun β => _root_.Cost.both (wl (G := G) β) (said (G := G))) (fun x => x.1.deposits x.2) (fun _ _ => said)
    ⟨2 ^ 32, 0, 0, 2, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have X : Ev E w x.2 said _ _ := inferInstance
    have A : Ev E w ((sentOf x.2).elim x.2 fun b => .sent { b with sum := b.sum + x.1.owed }) said _ _ := evElim' (evSent X) X fun b => by
      have B : Ev E (pair w b.w) b.a body .snd 1 := ev_snd b.ok
      have S : Ev E (pair w b.w) (b.a.sum + x.1.owed) (short (max long long)) _ _ := inferInstance
      exact (ev_fields (x := { b.a with sum := b.a.sum + x.1.owed }) (S.as fun _ q => q) (inferInstance : Ev E _ b.a.toCoordinator _ _ _) (inferInstance : Ev E _ b.a.entry _ _ _)
        (inferInstance : Ev E _ b.a.deal _ _ _) (inferInstance : Ev E _ b.a.seeds _ _ _) (inferInstance : Ev E _ b.a.covered _ _ _)).tag 1 fun _ q => ⟨rfl, q⟩
    apply Ev.le
    · exact (Ev.wantCode (e := x.1.n = 19 ∧ x.1.attempts = 0 ∧ ¬ x.1.task.attempts = 0)).branch (fun _ => test_zero)
        (fun e => evEq ((deposits_eq _).trans (if_pos e)) A) fun e => evEq ((deposits_eq _).trans (if_neg e)) X
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
variable {k}
def Owed (l l' : Link G) : Prop := ∃ a b c, l' = { l with ctx := a, owed := b, extra := c }
def oweFee (φ : Fees) (l : Link G) : ℕ := if l.n = 19 ∧ l.attempts = 0 ∧ ¬ l.task.attempts = 0 then 512 * φ.sec
  else if (l.fast ∧ l.attempts ≠ 0) ∧ ¬ l.n = l.start + 1 then φ.move / 2 else 0
theorem evSpot {x : ℕ ⊕ ℕ} (h : Ev E v x spot c m) : Ev E v (x.elim id id) cnt (.comp .snd c) (m + 1 + 1) :=
  h.comp fun u g => ⟨_, _, rfl, by have := cnt_of g.2; rw [g.1.1]; cases x <;> exact this, le_rfl⟩
theorem owing_eq {r : Broadcast G} {y p} (e : r.aux = auxOf y p) : l.owing r = if l.n = 19 ∧ l.attempts = 0 ∧ ¬ l.task.attempts = 0 then
    Hash "mask" [l.sid, maskBytes l.masked] >>= fun z => (fun x => { l with ctx := z, owed := x }) <$> down (.owed { l with ctx := z })
    else if l.fast = true ∧ ¬ l.attempts = 0 then if l.n = l.start + 1 then
      pure { l with extra := Late.owedThird #l.task.signers (Late.among (· ∈ triesOf p)) l.owed }
      else (fun y => { l with extra := l.owes y }) <$> down (.peek (l.runBelow.elim id id) r) else pure l := by
  have : Late.among (fun τ => (if τ ∈ triesOf p then some (0 : Shared.Gauss.Chal) else none) ≠ none) = Late.among (· ∈ triesOf p) := by
    congr 1; funext τ; split_ifs <;> simp [*]
  unfold Link.owing; rw [e, triesIn_eq, Late.owes_gv, this]; rfl
variable (k)
theorem owing_made : Made (2 ^ 18) fun g => ∀ E β π [Lends E G k β π] δ φ S (x : Link G × Option Bytes × Broadcast G) w y,
    _root_.Cost.both (wl β) (_root_.Cost.both (maybe noted') (common β)) x w → x.2.2.aux = auxOf y x.2.1 →
    Wt E δ β φ w S (x.1.owing x.2.2) (such (wl β) (Owed x.1)) S g ((⟨5 * 2 ^ 40, 2 ^ 6, 0, 410, 0, 0, 1, 0⟩ : Poly).at β π φ + oweFee φ x.1) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S x w y h e => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    rw [owing_eq e]
    apply wLe
    · apply wIte Ev.wantCode
      · intro p
        apply wLe (n' := (⟨2 ^ 32, 2 ^ 6, 0, 10, 0, 0, 1, 0⟩ : Poly).at β π φ + oweFee φ x.1)
        · apply wNext (wHashes (bitsWide E (by decide +kernel))); intro z
          apply wMap (wOwed (l := { x.1 with ctx := z.a }) (evTrim (mkLink (E := E) (v := pair w z.w) h.1.2)) (ev_snd z.ok))
          exact fun o => evSuch ⟨_, _, _, rfl⟩ (mkLink h.1.2)
        · rw [oweFee, if_pos p]
          exact (paid (Q := ⟨2 ^ 32, 2 ^ 6, 0, 10, 0, 512, 1, 0⟩) (φ := φ) E (by decide +kernel)).trans (by simp only [Poly.at, Poly.pure]; omega)
      intro p
      apply wIte Ev.wantCode
      swap; · exact fun _ => wLe (wPure (evSuch ⟨_, _, _, rfl⟩ Ev.want)) (Nat.le_add_right _ (oweFee φ x.1))
      intro q
      apply wIte Ev.wantCode
      · intro _
        have : Ev E w (Late.owedThird #x.1.task.signers (Late.among (· ∈ triesOf x.2.1)) x.1.owed) vals _ _ :=
          (evBoth ((keepers_makes k).call (x := x.1) Ev.want) (evBoth (call1 (f := fun p => Late.among (· ∈ triesOf p)) (triesOf_made.spec E) (Ev.want (e := x.2.1) (r := maybe noted')))
            (evBoth (inferInstance : Ev E w x.1.owed vals _ _) evUnit))).comp (Late.owedThird_made.spec E _ _ _)
        exact wLe (wPure (evSuch ⟨_, _, _, rfl⟩ (mkLink h.1.2))) (Nat.le_add_right _ (oweFee φ x.1))
      · intro u
        apply wLe (n' := (⟨5 * 2 ^ 40 - 2 ^ 20, 2 ^ 6, 0, 404, 0, 0, 0, 0⟩ : Poly).at β π φ + oweFee φ x.1)
        · apply wMap (wPeek (evSpot inferInstance) Ev.want); intro o
          exact evSuch ⟨_, _, _, rfl⟩ (mkLink (h27 := ⟨(owes_makes k).call (X := Link G × Step) (x := (x.1, o.a)) Ev.want⟩) h.1.2)
        · rw [oweFee, if_neg p, if_pos ⟨q, u⟩]; generalize φ.move / 2 = q
          simp only [Nat.add_comm _ q, Nat.add_left_comm _ q, Nat.add_assoc q]
          exact Nat.add_le_add_left (paid E (by decide +kernel)) q
    · generalize oweFee φ x.1 = q
      simp only [Nat.add_comm _ q, Nat.add_left_comm _ q, Nat.add_assoc q, max_add_add_left]
      exact Nat.add_le_add_left (paid E (by decide +kernel)) q
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Wire
