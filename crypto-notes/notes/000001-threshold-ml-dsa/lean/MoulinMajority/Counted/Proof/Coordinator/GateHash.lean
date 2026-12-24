import MoulinMajority.Counted.Proof.Coordinator.GateHashPure
import MoulinMajority.Counted.Proof.Coordinator.GateStep
import MoulinMajority.Counted.Proof.Programs.SafeBase
open Cost MoulinMajority.OnBytes
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs Function
open Cost.Data (code)
open MoulinMajority.Approvals (D Report File holding certified)
variable {G : Setup} (k : Kit G)

instance sizedOfDoes {X Y : Type} {s r} {f : X → D G Y} {r' P} {H : Does k s r f r' P} : Sized (Made.code H) s := ⟨H.choose_spec.2⟩
theorem short_big (β : ℕ) : 2 ^ 18 + 8 ≤ big β := by unfold big; omega
theorem keyHash_does : Does k (2 ^ 14) (fun β => sized β) (Report.keyHash (G := G)) (fun _ _ => hash) ⟨19 * 2 ^ 30, 0, 0, 0, 0, 0, 3, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S _ r w h => ?_, ?_⟩
  · have R := ev_id (E := E) h
    apply dLe
    · apply dNext (dMatrix (evRho R)); intro A
      apply dNext (dHashed (l := [packed (imaged A.a r.t)]) (evShort (evCell (evWide (evLabel "image") (by decide))
        (evCell (evPacked (evImage (ev_snd A.ok) (evLoad (evT R.up)))) (evNil (k := 0))))) (short_big β)); intro y
      have K : Ev E _ (List.ofFn r.rho) (sized 258) _ _ := (evRho ((R.up (w := A.w)).up (w := y.w))).as fun _ => id
      exact dHashed (l := [List.ofFn r.rho, packed r.t, y.a]) (evShort (evCell (evWide (evLabel "key") (by decide))
        (evCell (evWide K (by decide)) (evCell (evPacked (evLoad (evT R.up.up))) (evCell (evWide (ev_snd y.ok) (by decide))
          (evNil (k := 0))))))) (short_big β)
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem holding_does : Does k (2 ^ 14) (fun β => sized β) (holding (G := G)) (fun _ _ => sized 528) ⟨33 * 2 ^ 26, 1216, 0, 0, 0, 0, 1, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S _ r w h => ?_, ?_⟩
  · apply dLe
    · apply dMap (dHashed (written_made.spec E β r w L.large.1 L.large.2.2 h) (by unfold big; omega)); intro y
      have A : Ev E (pair w y.w) (255 : Fin 256) (sized 9) _ _ := (ev_num 255 9).fin rfl
      have B := ev_snd (E := E) (v := w) y.ok
      exact (Ev.wantCode (e := (255 : Fin 256) :: y.a)).as fun _ g => sized_le (by decide) g
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ex_h {E δ β φ t} {y : Bytes} (e : 2 ^ 20 ≤ β) (h : (code y).size ≤ β + 2 ^ 14) :
    Cost.Ex E δ (low (G := G) β φ) (pair t (code y)) (call (ByteMove.ora (.h y))) out256'
           (.comp .ask (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) .snd)))) (β + 2 ^ 15 + φ.ora) := by
  have A := (evTag (E := E) 0).two ((evTag 0).two ((evTag 0).two (ev_snd (v := t) (r := fun _ u => u = code y) (x := ()) rfl)))
  refine (Safe.asked (J := low β φ) (x := .ora (.h y)) (s := β + 2 ^ 14 + 10) (f := φ.ora + 70) A ?_).mono (fun o u g => ⟨g.1, g.1 ▸ Small.out (α := Fin 256 → Fin 256) o⟩) (by simp only [Nat.size_zero]; omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
  refine ⟨⟨_, rfl, ⟨rfl, ?_⟩, by simp [Val.fst, ByteMove.isOra]⟩, ?_, le_rfl⟩ <;>
    simp only [code, Val.size, Nat.size_zero, big] at * <;> omega
theorem certified_does : Does k (3 * 2 ^ 16) (fun β => sized β) (certified (G := G)) (fun _ _ => sized 2) ⟨17 * 2 ^ 32, 1504, 0, 0, 0, 0, 6, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S _ f w h => ?_, ?_⟩
  · have F := (ev_id (E := E) h).as (Sub.out (r' := Cost.both (sized β) (sized β)) f)
    have l := L.large
    apply dLe
    · apply dNext ((holding_does k).call F.first); intro m
      apply dNext (dMatrix (evRho F.first.up)); intro A
      rw [verify_lifted]
      have R := (F.first.up (w := m.w)).up (w := A.w)
      have K : Ev E _ (⟨f.1.rho, A.a, high f.1.t⟩ : PK) pkey _ _ := (evBoth (evRho R) (evBoth
        ((ev_snd A.ok).comp fun u g => loadMat_made.spec E A.a u g.1) ((evLoad (evT R)).comp (Cost.high_made.spec E _)))).as fun _ => id
      apply dNext (dLifted (Box.exVerify (B := β + 2 ^ 14) (f := β + 2 ^ 15 + φ.ora + 7)
        (H := Box.via_hash (evTag 0) le_rfl fun t _ y => ex_h l.1) (h := K) (h' := (ev_snd m.ok).up) (h'' := F.second.up.up)
        (l := ⟨by omega⟩))); intro ok
      exact dPure ((((R.up (w := ok.w)).comp fun u => reads_made.spec E β f.1 u l.2.2).andThen fun _ => ev_snd ok.ok).bool (by simp))
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance {β π φ n} : Pay β π φ (β - n) ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ := ⟨fun _ _ => by simp [Poly.at, Poly.pure]⟩
theorem evForged {E v c c' c'' m m' m'' a β} {n : ℕ} {y : Bytes} {σ : Sig} (h : Ev E v n (sized a) c m) (h' : Ev E v y (sized 528) c' m')
    (h'' : Ev E v σ (sized a) c'' m'') (e : (code n).size + (code σ).size + 600 ≤ β) :
    Ev E v (Win.forged n y σ) (sized β) (.pair (.num 0) (.pair c (.pair c' c''))) (1 + (m + (m' + m'' + 1) + 1) + 1) :=
  ((evTag 0).two (h.two (h'.two h''))).as fun _ ⟨_, _, e0, e1, _, _, e2, ⟨e3, _⟩, _, _, e4, ⟨e5, l⟩, e6, _⟩ => by
    subst e0 e1 e2 e3 e4 e5 e6
    exact ⟨rfl, by simp only [Val.size, Nat.size_zero] at *; omega⟩
theorem tested_does : Does k (2 ^ 19) (fun β => sized (β - 2 ^ 20)) (tested (G := G))
    (fun β _ => Cost.both (sized 2) (sized β)) ⟨55 * 2 ^ 31, 2752, 0, 0, 0, 0, 13, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ S _ x w h => ?_, ?_⟩
  · have le : β - 2 ^ 20 ≤ β := Nat.sub_le ..
    have part {X Y : Type} [Data X] [Data Y] {v c m} {z : X × Y} (h : Ev E v z (sized (β - 2 ^ 20)) c m) :=
      h.as (Sub.out (r' := Cost.both (sized (β - 2 ^ 20)) (sized (β - 2 ^ 20))) z)
    have side {X Y : Type} [Data X] [Data Y] {v c m} {z : X ⊕ Y} (h : Ev E v z (sized (β - 2 ^ 20)) c m) :=
      h.as (Sub.out (r' := either (sized (β - 2 ^ 20)) (sized (β - 2 ^ 20))) z)
    apply dLe
    · apply St.caseSum (fun x => steps (tested x)) (side (ev_id h))
      · intro z
        exact dPure (evBoth inferInstance (evWide (ev_snd z.ok) le))
      intro z
      apply St.caseSum (fun y => steps (tested (.inr y))) (side (ev_snd z.ok))
      · intro o
        have O := part (ev_snd (E := E) (v := pair w z.w) o.ok)
        have F := part O.second
        have s : (code o.a).size ≤ β - 2 ^ 20 := o.ok.1 ▸ o.ok.2
        apply dNext ((certified_does k).call (evWide O.second le)); intro ok
        apply dNext ((holding_does k).call (evWide F.first.up le)); intro m
        refine dPure (evBoth (ev_snd ok.ok).up (evForged O.first.up.up (ev_snd m.ok) F.second.up.up ?_))
        change (code o.a.1).size + ((code o.a.2.1).size + (code o.a.2.2).size + 1) + 1 ≤ _ at s
        omega
      · intro o
        have O := part (ev_snd (E := E) (v := pair w z.w) o.ok)
        have R := part O.second
        have F := part R.second
        have s : (code o.a).size ≤ β - 2 ^ 20 := o.ok.1 ▸ o.ok.2
        apply dNext ((certified_does k).call (evWide R.second le)); intro ok
        apply dNext ((keyHash_does k).call (evWide F.first.up le)); intro x₁
        apply dNext ((keyHash_does k).call (evWide R.first.up.up le)); intro x₂
        apply dNext ((holding_does k).call (evWide F.first.up.up.up le)); intro m
        have T : Ev E _ (ok.a = true) (sized 2) _ _ := ((((ev_snd (v := pair (pair w z.w) o.w) ok.ok).up (w := x₁.w)).up (w := x₂.w)).up (w := m.w)).as fun _ u =>
          ⟨u.1.trans (code_bool _), u.2⟩
        refine dPure (evBoth ((T.andThen fun _ => (evSame (evOld F.first.up.up.up.up) (evNameAt (h := R.first.up.up.up.up))).andThen
          fun _ => evSame (ev_snd x₁.ok).up.up (ev_snd x₂.ok).up).bool (by simp))
          (evForged O.first.up.up.up.up (ev_snd m.ok) F.second.up.up.up.up ?_))
        change (code o.a.1).size + ((code o.a.2.1).size + ((code o.a.2.2.1).size + (code o.a.2.2.2).size + 1) + 1) + 1 ≤ _ at s
        omega
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Gate
