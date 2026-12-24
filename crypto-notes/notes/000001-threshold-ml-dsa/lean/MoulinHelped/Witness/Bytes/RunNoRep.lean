import MoulinHelped.Witness.OnBytes.RunBytesKey
open MoulinMajority
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open MoulinHelped.ByteMove.Run (Sit)
open MoulinHelped.ByteMove.Run.OnBytes (Script tK)
open MoulinHelped.Witness (servedLog)

variable {α β : Type}
def NR (fin : β → ℕ → Prop) : PostCommit ByteMove.Run.Tri β → ℕ → Prop
  | .done b, n => fin b n
  | .fail, _ => True
  | .send _ k, n => ∀ r l, NR fin (k r l) (n + 1)
  | .ask x k, n => (∀ key, x = .report key → 9 ≤ n) ∧ ∀ y, NR fin (k y) n

theorem nr_bind {fin : β → ℕ → Prop} {p : PostCommit ByteMove.Run.Tri α} {f : α → PostCommit ByteMove.Run.Tri β} :
    ∀ {n}, NR (fun a m => NR fin (f a) m) p n → NR fin (p >>= f) n := by
  show ∀ {n}, NR _ p n → NR fin (p.bind f) n
  induction p with
  | done a => exact id
  | fail => exact fun _ => trivial
  | send m k ih => exact fun h r l => ih r l (h r l)
  | ask x k ih => exact fun h => ⟨h.1, fun y => ih y (h.2 y)⟩
theorem nr_fitted {fin : (ℕ → Vals) → ℕ → Prop} {n S d l} (h : ∀ v, fin v n) :
    NR fin (fitted (G := ByteMove.Run.Tri) (O := OutputShares) (Q := Ask) (R := Ask.Ans) S d l) n := by
  unfold fitted; cases fit ByteMove.Run.Tri.point S d l
  exacts [trivial, h _]
variable {fin : β → ℕ → Prop}
theorem nr_flight {fin : Broadcast ByteMove.Run.Tri × (Sit → Vals) → ℕ → Prop} {n : ℕ} {m : Outgoing ByteMove.Run.Tri OutputShares}
    (h : ∀ r l, fin (r, l) (n + 1)) : NR fin (exchange (Q := Ask) (R := Ask.Ans) m) n := fun r l => h r l
theorem nr_listing {fin : (Sit → Vals) → ℕ → Prop} {n : ℕ} {i : Sit} {s e : Finset Sit} {x : OutputShares → Vals} {step : Step}
    (h : ∀ l, fin l (n + 1)) : NR fin (listing (G := ByteMove.Run.Tri) (Q := Ask) (R := Ask.Ans) i s e x step) n :=
  fun _ l => h l
theorem nr_require {c : Prop} {f : Unit → PostCommit ByteMove.Run.Tri β} {n : ℕ} (h : NR fin (f ()) n) :
    NR fin (require c >>= f) n := by
  unfold require; split_ifs
  exacts [h, trivial]
theorem nr_ask {x : Ask} {fin : x.Ans → ℕ → Prop} {n : ℕ} (hx : ∀ key, x ≠ .report key) (h : ∀ y, fin y n) :
    NR fin (ask (G := ByteMove.Run.Tri) x) n := ⟨fun key e => absurd e (hx key), h⟩
theorem nr_report {key : KeyInfo} {fin : Unit → ℕ → Prop} {n : ℕ} (hn : 9 ≤ n) (h : ∀ y, fin y n) :
    NR fin (ask (G := ByteMove.Run.Tri) (.report key)) n := ⟨fun _ _ => hn, h⟩
theorem nr_opened {fin : Vals → ℕ → Prop} {n : ℕ} {t : Task ByteMove.Run.Tri} {i : Sit} {x : OutputShares → Vals} {step : Step}
    (h : ∀ v, fin v (n + 1)) : NR fin (openChecked t i x step) n := by
  unfold openChecked
  exact nr_bind (nr_listing fun l => nr_bind (nr_fitted fun c => h (c 0)))
theorem nr_spread {fin : Vals × Vals → ℕ → Prop} {n : ℕ} {t : Task ByteMove.Run.Tri} {i : Sit} {nn : ℕ × ℕ} {x more : OutputShares → Vals}
    {step : Step} (h : ∀ v, fin v (n + 2)) : NR fin (openBatched t i nn x more step) n := by
  unfold openBatched
  exact nr_bind (nr_flight fun _ l => nr_bind (nr_fitted fun own => nr_bind (nr_listing fun l' =>
    nr_bind (nr_fitted fun c => h _))))
theorem nr_tagTest {t : Task ByteMove.Run.Tri} {i : Sit} {of n' : ℕ} {x : OutputShares → Vals} {s : Vals} {more : Check.Kp × Kq → OutputShares → Vals}
    {fin : Unit → ℕ → Prop} {n : ℕ} (h : ∀ u, fin u (n + 4)) : NR fin (tagTest t i of n' x s more) n := by
  unfold tagTest
  refine nr_bind (nr_bind (nr_listing fun l => nr_bind (nr_fitted fun c => ?_)))
  refine nr_bind (nr_bind (nr_listing fun l => nr_bind (nr_fitted fun c => ?_)))
  refine nr_bind (nr_bind (nr_listing fun l => nr_bind (nr_fitted fun c => ?_)))
  refine nr_bind (nr_bind (nr_listing fun l => nr_bind (nr_fitted fun c => ?_)))
  show NR fin (require (wide (c 0) = 0)) _
  unfold require
  split_ifs
  exacts [h (), trivial]
theorem nr_keying (j : Sit) (rid : Dig) :
    NR (fun _ _ => True) ((fun _ => (none : Option ReadyBatch)) <$> keygenFinish tK j rid 0 0) 0 := by
  refine nr_bind ?_
  unfold keygenFinish
  refine nr_bind (nr_flight fun r _ => ?_)
  refine nr_bind (nr_opened fun ω => ?_)
  dsimp only
  refine nr_bind (nr_ask (fun _ => nofun) fun A => ?_)
  refine nr_bind (nr_ask (fun _ => nofun) fun w => ?_)
  refine nr_bind (nr_spread fun v => ?_)
  refine nr_require (nr_require ?_)
  refine nr_bind (nr_tagTest fun _ => ?_)
  unfold storing
  exact nr_bind (nr_ask (fun _ => nofun) fun _ => nr_bind (nr_flight fun _ _ => nr_report (by omega) fun _ => trivial))

theorem nr_served (g : Oracles) {fin : β → ℕ → Prop} (p : PostCommit ByteMove.Run.Tri β) :
    ∀ {n}, n ≤ 8 → NR fin p n → (∀ key, Ask.report key ∉ (servedLog g p).1) ∧ NR fin (servedLog g p).2 n := by
  induction p with
  | done b => intro n _ h; exact ⟨fun _ m => (nomatch m), h⟩
  | fail => intro n _ h; exact ⟨fun _ m => (nomatch m), h⟩
  | send m k ih => intro n _ h; exact ⟨fun _ m => (nomatch m), h⟩
  | ask x k ih =>
    intro n hn h
    cases x with
    | matrix rho =>
      obtain ⟨a, b⟩ := ih _ hn (h.2 _)
      exact ⟨fun key m => (List.mem_cons.1 m).elim (fun e => nomatch e) (a key), b⟩
    | weights rid ω =>
      obtain ⟨a, b⟩ := ih _ hn (h.2 _)
      exact ⟨fun key m => (List.mem_cons.1 m).elim (fun e => nomatch e) (a key), b⟩
    | store key sh =>
      obtain ⟨a, b⟩ := ih _ hn (h.2 _)
      exact ⟨fun key m => (List.mem_cons.1 m).elim (fun e => nomatch e) (a key), b⟩
    | report key => exact absurd (h.1 key rfl) (by omega)
    | spend key A m => exact ⟨fun _ m => (nomatch m), h⟩
    | offsets r A mu wt => exact ⟨fun _ m => (nomatch m), h⟩

theorem nr_script (S : Script) (ok : S.Ok) : ∀ n ≤ 8, ∀ (j : Sit) key, Ask.report key ∉ S.A n j := by
  intro n hn j
  have main : ∀ n ≤ 8, (∀ key, Ask.report key ∉ S.A n j) ∧ NR (fun _ _ => True) (S.q n j) n := by
    intro n
    induction n with
    | zero =>
      intro _
      have e := ok.enter j
      have := nr_served S.g _ (by omega) (nr_keying j S.rid)
      rw [e] at this
      exact this
    | succ n ih =>
      intro hn
      obtain ⟨-, hq⟩ := ih (by omega)
      obtain ⟨m, k, e, -⟩ := ok.flies n (by omega) j
      obtain ⟨-, sv⟩ := ok.late n (by omega) j m k e
      rw [e] at hq
      have := nr_served S.g _ hn (hq (S.got (23 + n)) (if m.spread then (S.mine (23 + n) j).received false else (S.got (23 + n)).list))
      rw [sv] at this
      exact this
  exact (main n hn).1
end MoulinHelped.OnBytes.Witness
