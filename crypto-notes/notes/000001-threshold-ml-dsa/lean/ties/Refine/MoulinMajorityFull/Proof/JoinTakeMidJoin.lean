import Refine.MoulinMajorityFull.Proof.JoinTakeArc
import Refine.MoulinMajorityFull.Proof.JoinTakeMid
import Refine.MoulinMajorityFull.Proof.JoinTakePre
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {β γ δ : Type} (k : Kit G) (X : Tables) (ch : Pick)

def isMake : MoulinMajority.Task G → Bool | .keygen _ => true | _ => false

def midHere (n : ℕ) (x : Cut G) (r : Broadcast G) (H : Here G) (named : List (Party G × PairStreams × PairStreams)) (d : List Pair) (wd : Vals) : Here G :=
  let l := H.l; let t := l.task
  let nm : Party G → Option (PairStreams × PairStreams) := if n = 0 then fun j => named.lookup j else H.streams
  let hd : Bool → Party G → Vals := t.receives n H.received (l.received x)
  let dt : ℕ → Pair := if n = 1 then fun c => d.getD c 0 else H.dither
  let tk : ℕ := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range l.live).countP fun n => (y 0 n).1 = 1
  { H with l := { l with taken := tk }, streams := nm, received := hd, dither := dt, wide := wd, past := r :: H.past }

theorem mid_plain (l : Link G) (H : Here G) (n : ℕ) (x : Cut G) (r : Broadcast G)
    (κv : List (Party G × PairStreams × PairStreams) → List Pair → Vals → Low G γ) (κL : Here G → Run G δ) (H₀ : Here G)
    (b : GameState G × Safe G × KemState G) (f : Feed) (L : Line) (hn : l.n = n + 1) (hS : Same l H.l)
    (hsec : Secrets b.2.1 l H) (hnd : (l.task.partyList ++ l.task.receiverList).Nodup) (hnw : ¬ (n = 22 ∧ isMake H.l.task = true)) :
    ∃ named d, runC ch (vaultH k X ch) (stepIn l κv) b f = runC ch (vaultH k X ch) (κv named d 0) b f ∧
      next X (Run.prog (takeMid n x r H κL) H₀) L = next X (Run.prog (κL (midHere n x r H named d H.wide)) (midHere n x r H named d H.wide)) L := by
  have hkey : ∀ j ∈ (l.task.partyList ++ l.task.receiverList).erase l.party, b.2.1.pairs.getD (l.keys j) [] = H.keys j := fun j hj =>
    (hsec.keys j (List.mem_of_mem_erase hj) ((hnd.mem_erase_iff).1 hj).1 (Or.inl (by omega))).1
  have hrun : ∀ j ∈ (l.task.partyList ++ l.task.receiverList).erase l.party, j ∈ l.task.partners l.party → b.2.1.names.getD (l.runs j) [] = H.runs j :=
    fun j _ hp => hsec.runs (by omega) j hp
  obtain ⟨named, hn1, hn2⟩ := named_alike (k := k) (ch := ch) (f := f) (L := L) l H n hn hS hkey hrun
  obtain ⟨d, hd1, hd2⟩ := dither_alike (k := k) (X := X) (ch := ch) (f := f) (L := L) l H n hn hS hsec.seeds
  refine ⟨named, d, ?_, ?_⟩
  · have hw : ¬ (l.n = 23 ∧ isMake l.task = true ∧ ¬ false = true) :=
      fun h => hnw ⟨by omega, by rw [← hS.t]; exact h.2.1⟩
    unfold stepIn
    dsimp only
    rw [Msg.runC_bind, hn1]; dsimp only
    by_cases h2 : l.n = 2 ∧ ¬ false = true
    · rw [if_pos h2] at hd1 ⊢
      dsimp only at hd1
      rw [Msg.runC_bind, hd1]; dsimp only
      show runC ch (vaultH k X ch) (if l.n = 23 ∧ isMake l.task = true ∧ ¬ false = true then
        (safely .wideMask >>= fun v => κv named d v) else (pure 0 >>= fun v => κv named d v)) b f = _
      rw [if_neg hw]; rfl
    · rw [if_neg h2] at hd1 ⊢
      rw [Msg.runC_bind, hd1]; dsimp only
      show runC ch (vaultH k X ch) (if l.n = 23 ∧ isMake l.task = true ∧ ¬ false = true then
        (safely .wideMask >>= fun v => κv named d v) else (pure 0 >>= fun v => κv named d v)) b f = _
      rw [if_neg hw]; rfl
  · unfold takeMid
    dsimp only
    rw [next_run_bind_ok X (endsR_lift hn2), next_run_bind_ok X (endsR_lift hd2)]
    have hC : ∀ (c : Prop) [Decidable c], ¬ c → ∀ p : Prg Vals, EndsP X (if c then p else pure H.wide) L (.ok H.wide) L :=
      fun c _ hc p => by rw [if_neg hc]; exact endsP_pure _ _
    rw [next_run_bind_ok X (endsR_lift (hC _ ?hw _))]
    · rw [next_run_bind_ok X (endsR_set _ _ L)]; rfl
    · intro hc; exact hnw ⟨hc.1, hc.2⟩

def wideW (s : Safe G) (v : Sixty') : Vals :=
  wideOf fun j => X.fn (.g (label "draw") (encode [(srcW X s v).read 0 64, text "wide", le 2 j]))

theorem mid_wide_vault (l : Link G) (κv : List (Party G × PairStreams × PairStreams) → List Pair → Vals → Low G γ)
    (b : GameState G × Safe G × KemState G) (f : Feed) (v : Sixty') (u : List Sixty') (hn : l.n = 23) (hmk : isMake l.task = true)
    (hf : f.u = v :: u) :
    runC ch (vaultH k X ch) (stepIn l κv) b f =
      runC ch (vaultH k X ch) (κv [] [] (wideW X b.2.1 v)) (b.1, wideSafe X b.2.1 v, b.2.2) ⟨u, f.i⟩ := by
  unfold stepIn
  dsimp only
  have h1 : (((l.task.partyList ++ l.task.receiverList).erase l.party).filter fun j => l.n = 1 ∧ (¬ false ∨ j ∈ G.corrupt ∨ j ∈ l.apart)) = [] :=
    List.filter_eq_nil_iff.2 fun j _ => by simp [hn]
  rw [h1]
  show runC ch (vaultH k X ch) (if l.n = 2 ∧ ¬ false = true then _ else
    (pure [] >>= fun d => if l.n = 23 ∧ isMake l.task = true ∧ ¬ false = true then
      (safely .wideMask >>= fun v => κv [] d v) else (pure 0 >>= fun v => κv [] d v))) b f = _
  simp only [hn, hmk, ↓reduceIte, Bool.false_eq_true, not_false_eq_true, and_true, and_self, Nat.reduceEqDiff]
  show runC ch (vaultH k X ch) (safely .wideMask >>= fun v => κv [] [] v) b f = _
  rw [Msg.runC_bind, runC_safely, safeAt_wide k X ch b.2 f v u hf]
  rfl

theorem hCpos {α : Type} {L L' : Line} (c : Prop) {d : Decidable c} (p q : Prg α) (e : Except Halt α) (hc : c)
    (hp : EndsP X p L e L') : EndsP X (@ite _ c d p q) L e L' := by rw [if_pos hc]; exact hp
theorem fresh_line {pu : ℕ} (L : Line) (h : Host) (hL : L.past = [] ∧ L.host = some h ∧ L.stopped = false) :
    L.fresh pu = (some (.fresh (h.aim pu).fresh.1),
      { L with host := some (h.aim pu).fresh.2, made := L.made ++ [.fresh (h.aim pu).fresh.1] }) := by
  obtain ⟨h1, h2, h3⟩ := hL
  unfold Line.fresh Line.onHost
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
theorem filled_line (L : Line) (h : Host) (e : Bool) (hL : L.past = [] ∧ L.host = some h ∧ L.stopped = false) :
    L.filled e = (some (.sound (if e then h.fail else h).sound),
      { L with host := some (if e then h.fail else h), made := L.made ++ [.sound (if e then h.fail else h).sound] }) := by
  obtain ⟨h1, h2, h3⟩ := hL
  unfold Line.filled Line.onHost
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
end Refine.MoulinMajorityFull
