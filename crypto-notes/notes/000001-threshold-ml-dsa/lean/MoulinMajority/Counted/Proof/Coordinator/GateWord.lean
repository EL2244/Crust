import MoulinMajority.Counted.Proof.Coordinator.GateOwn
open Cost MoulinMajority.Approvals
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs Function
open Cost.Data (code)
open MoulinMajority.Approvals (D Report File Grant Trace hashed holding certified ownRecord labelOf titleOf pass starting respond)
variable {G : Setup} {E : Library} {δ : ENNReal} {φ : Fees} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b j m n n' n'' s β π : ℕ}
  {S S' : _root_.Cost.Rep (Approvals.Hosts G)}
variable {k : Kit G} {s s₁ s₂ : Approvals.Hosts G}

theorem logsUp (h : Ev E v s (stands k β a b) c m) : Ev E v s (logs β (a + 1)) (.comp .fst c) (m + 2) :=
  (evLogs h).as fun _ u => u.mono a.le_succ
theorem grownUp (h : Ev E v s (stands k β a b) c m) : Grown (b + 1) s := let ⟨_, _, _, u, _⟩ := h.out; u.2.2.mono b.le_succ
theorem evState (h : Ev E v s₁ (logs β a) c m) (h' : Ev E v s₂ (tabs k β) c' n) (g : Grown b s)
    (e : ∀ w, logs β a s₁ w → logs β a s w := by exact fun _ => id) (e' : ∀ w, tabs k β s₂ w → tabs k β s w := by exact fun _ => id) :
    Ev E v s (stands k β a b) (.pair c c') (m + n + 1) := evStands (h.as e) (h'.as e') g
theorem evGrant {h : Party G} {joins x new apart}
    (H : Ev E v (h, joins, x, new, apart) (_root_.Cost.both seat (_root_.Cost.both (sized 2) (_root_.Cost.both report (_root_.Cost.both hash (sized 2))))) c m) :
    Ev E v (⟨h, joins, x, new, apart⟩ : Grant G) grant c m := H.as fun _ => id
theorem evLabelOf {y : Bytes} (h : Ev E v y (sized a) c m) : Ev E v (labelOf y) (sized (8 * 32 + 2)) (.comp (.comp (ap .add (ap .low .fst cutAt)
    (ap .shl (.num 1) cutAt)) (.pair (.comp (ap .shr .fst cutAt) (.pair .id (ap .sub (ap .shr (_root_.Cost.span .id) (.num 3)) (.num 96)))) (.num 32))) c)
    (m + (16 * a + 32 * wd a + 400) + 1) := h.comp fun w u => by
  have := ev_id (E := E) u
  refine Ev.le (inferInstance : Ev E w ((y.drop (y.length - 96)).take 32) (sized (8 * 32 + 2)) _ _) ?_
  simp only [show wd 96 = 8 by rw [wd_eq]; decide, show wd 32 = 7 by rw [wd_eq]; decide]; omega
theorem evTitleOf {y : Bytes} (h : Ev E v y (sized a) c m) : Ev E v (titleOf y) (sized a)
    (.comp (.comp (ap .shr .fst cutAt) (.pair .id (ap .sub (ap .shr (_root_.Cost.span .id) (.num 3)) (.num 64)))) c)
    (m + (8 * a + 16 * wd a + 200) + 1) := h.comp fun w u => by
  have := ev_id (E := E) u
  refine Ev.le (inferInstance : Ev E w (y.drop (y.length - 64)) (sized a) _ _) ?_
  simp only [show wd 64 = 8 by rw [wd_eq]; decide]; omega
variable (k)
theorem key_moves : Moves k (2 ^ 17) (fun β => sized β) (fun β j _ => stands k β j j) (fun x : Party G × Bytes => (OperatorCall.key x.1 x.2).answer k) any
    ⟨45 * 2 ^ 12, 608, 0, 0, 0, 0, 1, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only at h ⊢
    have : Has _ x w := ⟨h⟩
    apply dLe
    · apply dNext ((roster_does k).call got); intro y
      apply dGet; intro s
      apply dNeed (evMissing (evReadAt (ev_snd s.ok) gotCode (evLong (a := 520) got))); intro _
      apply dModify; intro z
      have Z := evPinned (E := E) (v := pair (pair w y.w) s.w) z.ok
      exact evState (logsUp Z) ((grant_makes k).call (evSuch (evBoth ((only_makes k).call (evOn Z (x := (x.1, y.a))
        (evBoth gotCode.party got))) (evBoth (evGrant (evBoth gotCode.party (evBoth evYes (evBoth (blank_made.spec E _)
        (evBoth got (ev_true trivial)))))) (evLong (evNumber 1)))) trivial)) (grownUp Z :)
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem approve_moves : Moves k (2 ^ 19) (fun β => sized β) (fun β j _ => stands k β j j) (fun x : Party G × File × Bytes => (OperatorCall.approve x.1 x.2.1 x.2.2).answer k) any
    ⟨27 * 2 ^ 32, 1600, 0, 0, 0, 0, 12, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only at h ⊢
    have : Has _ x w := ⟨h⟩
    apply dLe
    · apply dNext ((certified_does k).call got); intro y
      apply dNeed (evAnd (evNot (evMarked gotCode)) (evIs gotCode)); intro _
      apply dNext (dOwn (a := j) (b := j) (evBoth gotCode.party got)); intro e
      apply dModify; intro z
      have Z := ev_snd (E := E) (v := pair (pair w y.w) e.w) z.ok
      exact evState (logsUp Z) ((approve_makes k).call (evOn Z (evBoth gotCode.party (evBoth (evName got) got)))) (grownUp Z :)
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem vouch_moves : Moves k (2 ^ 17) (fun β => sized β) (fun β j _ => stands k β j j) (fun x : Party G × Report => (OperatorCall.vouch x.1 x.2).answer k) any
    ⟨21 * 2 ^ 31, 1312, 0, 0, 0, 0, 7, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only at h ⊢
    have : Has _ x w := ⟨h⟩
    apply dLe
    · apply dNext (dOwn (a := j) (b := j) (evBoth gotCode.party got)); intro e
      apply dNext ((holding_does k).call got); intro y
      apply dModify; intro z
      have Z := ev_snd (E := E) (v := pair (pair w e.w) y.w) z.ok
      exact evState (logVouched (evLogs Z) (x := (e.a.1, x.2)) (evBoth got (evReport (slim_of_reads e.ok.2) gotCode)))
        ((approve_makes k).call (evOn Z (evBoth gotCode.party (evBoth (evName got) (evLong (a := 528) got))))) (grownUp Z :)
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem withdraw_moves : Moves k 2000 (fun β => sized β) (fun β j _ => stands k β j j) (fun x : Party G × Bytes => (OperatorCall.withdraw x.1 x.2).answer k) any
    ⟨33 * 2 ^ 11, 66, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only at h ⊢
    have : Has _ x w := ⟨h⟩
    apply dLe
    · apply dModify; intro z
      have Z := ev_snd (E := E) (v := w) z.ok
      exact evState (logsUp Z) ((withdraw_makes k).call (evOn Z (x := x) (evBoth gotCode.party got))) (grownUp Z :)
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem restart_moves : Moves k 2000 (fun β => sized β) (fun β j _ => stands k β j j) (fun x : Party G => (OperatorCall.restart x).answer k) any
    ⟨4224, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only at h ⊢
    have : Has _ x w := ⟨h⟩
    apply dLe
    · apply dModify; intro z
      have Z := ev_snd (E := E) (v := w) z.ok
      exact evState (logsUp Z) ((restart_makes k).call (evOn Z gotCode.party)) ⟨by simpa using (grownUp Z).1, fun τ u =>
        let ⟨y, p, e⟩ := List.mem_map.1 u; e ▸ (grownUp Z).2 y p⟩
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def granting (x : Grant G × ℕ) : D G Unit := modify fun s => { s with grants := .replicate x.2 x.1 ++ s.grants }
theorem granting_moves : Moves k 2000 (fun β => _root_.Cost.both grant (sized β)) (fun β j _ => stands k β j j) granting any
    ⟨33 * 2 ^ 11, 4, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only at h ⊢
    have : Has _ x w := ⟨h⟩
    apply dLe
    · apply dModify; intro z
      have Z := ev_snd (E := E) (v := w) z.ok
      exact evState (logsUp Z) ((grant_makes k).call (evOn Z (ev_id h).up)) (grownUp Z :)
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem hand_moves : Moves k (2 ^ 19) (fun β => sized β) (fun β j _ => stands k β j j) (fun x : Party G × Bool × File × Bytes × Bytes × ℕ => (OperatorCall.reshare x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2).answer k) any
    ⟨27 * 2 ^ 32, 2816, 0, 0, 0, 0, 14, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only at h ⊢
    have : Has _ x w := ⟨h⟩
    apply dLe
    · apply dNext ((roster_does k).call got); intro y
      apply dNext (dCertified got); intro ok
      apply dNext ((roster_does k).call got); intro y'
      apply dNeed (evAnd (evIs gotCode) (evAnd (evSame (rosterOf gotCode) gotCode)
        (evSame (evTitleOf gotCode) (evTitleOf gotCode)))); intro g
      apply dLet (x := labelOf x.2.2.2.1 ≠ labelOf x.2.2.2.2.1) (evNot (evSame (evLabelOf gotCode) (evLabelOf gotCode))); intro d q
      dsimp only; rw [← q]
      apply dIte (evIs gotCode)
      · intro t; apply dGet; intro s
        apply dNeed (evMissing (evReadAt (ev_snd s.ok) gotCode (evLong (a := 520) got))); intro _
        have e := find_eq (L := s.a.grants) (h := x.1) (joins := true) (name := x.2.2.1.1.name) (new := y.a)
        have R := slim_of_reads (ok.ok.2 g.1)
        apply dCases (evFound (ev_snd s.ok) (h := x.1) (x := x.2.2.1.1.name) (y := y.a) (evBoth gotCode.party
          (evBoth (nameOf got) (evBoth (evLong (a := 520) got) evYes))))
        · intro q; rw [e, q]
          apply dAs (granting (⟨x.1, x.2.1, x.2.2.1.1, y.a, d.a⟩, x.2.2.2.2.2)); · rfl
          apply (granting_moves k).call hj
          · exact (evBoth (evGrant (evBoth gotCode.party
            (evBoth (gotCode.tight (Small.out _)) (evBoth (evReport R gotCode) (evBoth got got))))) got)
          · exact fun _ _ u => And.left u
        intro u q; rw [e, q]
        apply dNext ((keyHash_does k).call (evFiled got)); intro p
        apply dNext ((keyHash_does k).call got); intro p'
        apply dNeed (evAnd (evSame (rosterOf (flat got)) (rosterOf gotCode)) (evSame gotCode gotCode)); intro _
        apply dAs (granting (⟨x.1, x.2.1, x.2.2.1.1, y.a, d.a⟩, x.2.2.2.2.2)); · rfl
        apply (granting_moves k).call hj
        · exact (evBoth (evGrant (evBoth gotCode.party
            (evBoth (gotCode.tight (Small.out _)) (evBoth (evReport R gotCode) (evBoth got got))))) got)
        · exact fun _ _ u => And.left u
      · intro t; apply dNext (dMap (dOwn (a := j) (b := j) (evBoth gotCode.party got)) fun e => (ev_snd e.ok.1).second); intro u
        apply dAs (granting (⟨x.1, x.2.1, u.a, y.a, d.a⟩, x.2.2.2.2.2)); · rfl
        apply (granting_moves k).call hj
        · exact (evBoth (evGrant (evBoth gotCode.party
            (evBoth (gotCode.tight (Small.out _)) (evBoth got (evBoth got got))))) got)
        · exact fun _ _ => id
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

def moved {X : Type} [Data X] (f : X → ByteMove G) (β : ℕ) : _root_.Cost.Rep X := such (sized β) fun x => (code (f x)).size ≤ β
theorem dPass {_ : Data X} {x : ByteMove G} {y : X} {f : x.Reply → Option Bytes} (t : ℕ) (h : Ev E v y (sized a) c n)
    (e : code x = pair (num t) (code y)) (l : (code x).size ≤ β) (o : x.isOra = false)
    (hf : ∀ z w, realReply x z w → outcome any back ((f z).elim (.error ()) .ok) w) (ht : t < 16 := by decide) :
    Dt E δ β φ v S (Approvals.pass x f) back S (askCode .id (.pair (.num 2) (.pair (.num t) c))) (n + β + φ.move + 130) :=
  dLe (dMove (h.tag t fun u p => ⟨by rw [e, p.1], by rw [p.1, ← e]; exact l⟩) o hf) (by have := Nat.size_le.2 (show t < 2 ^ 4 from ht); omega)
end MoulinMajority.Counted.Cheaters.Gate
