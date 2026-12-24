import Refine.MoulinMajorityFull.Proof.JoinPlanPackedEnds
import Refine.MoulinMajorityFull.Proof.StartSeamK
open MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type}

theorem lastAt_helper (S : Finset (Party G)) (key : KeyInfo) (sz : Size) (hk : sz.slots ≠ 0) (i : Party G) (n : ℕ) (hn : n ≠ 17) :
    LastAt (.batch S key sz) i n = false := by
  obtain ⟨K', k, w⟩ := sz
  simp only at hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold LastAt
  rcases Nat.lt_or_ge n 18 with h | h
  · interval_cases n <;> simp_all [Task.rounds, Task.slots]
  · rw [List.getD_eq_default _ _ (by simp [Task.rounds]; omega)]; rfl

section
variable (X : Tables)
def TurnH (X : Tables) (view : β → Ending) (d : Duty G) (t : MoulinMajority.Task G) (I : RunOf G → Cont G β → Prop) (r : RunOf G) (k : Cont G β)
    (common private' : Bytes) (φ : ℕ) (h : Host) : Prop :=
  let r' := r.heard X common private'
  let on (p : Bytes) (h : Host) := next X (k (some (common, p, φ))) (stepLine h)
  let sends (h : Host) := ∃ m k' l', on private' h = .wait (some m) k' l'
  match on private' h with
  | .wait m k' l' => I (r'.kept t (m.getD [])) k' ∧ ¬ r.Final ∧ (m.getD []).length ≠ 1 ∧
      (r.kind = 5 ∨ r.Stores ∨ r.Wide → m.getD [] ≠ []) ∧ ∃ h₁, l'.host = some h₁ ∧
      if r.Stores then h.fault 2 = true ∧ Wrote X d r' h h₁ else if r.Wide then h.Gives ∧ h₁ = (h.aim 3).fresh.2 else h₁ = h
  | .done (.ok (v, H')) l' => l'.host = some h ∧ (view v).shown.length ≠ 1 ∧ (r.Tested → r.Fit t common private') ∧
      match view v with
      | .report b => r.Reports ∧ b = r'.report.write
      | .ready y _ => r.kind = 2 ∧ r.round = readyAt ∧ H'.l.sid = r'.sid ∧ (∀ τ, 32 ≤ τ → y.image τ = none) ∧ r.Readied t H' y
      | .reshared _ => r.kind = 3 ∧ r.round = resharedAt ∨ r.kind = 2 ∧ t.slots ≠ 0 ∧ r.party ∉ t.signers ∧ r.round + 1 = packedPassAt
      | .online m => r.kind = 5 ∧ (r.round = 3 ∧ m = none ∨ r.round = 5)
  | .done (.error .fail) l' => l'.host = some h ∧ l'.left = none ∧ (Viewed X (k (some (common, private', φ))) (stepLine h) →
      (r.Tested → ¬ r.Fit t common private') ∧ (r.Reports → ∃ p v l'', on p h = .done (.ok v) l''))
  | .done (.error .complaint) l' => l'.host = some h ∧ (r.kind = 2 ∨ r.kind = 5) ∧ ∃ b, l'.left = some (some [b])
  | .done (.error .source) l' => r.Wide ∧ ¬ (h.Gives ∧ h.Draws X) ∧ (∀ h', h'.Gives → h'.Draws X → sends h') ∧
      ∃ h₁, l'.host = some h₁ ∧ h₁.sound = false ∧ h₁.files = h.files ∧ h₁.seed = h.seed
  | .done (.error .disk) l' => r.Stores ∧ (¬ h.Refuses r.storedUnder → h.fault 2 = false ∧ sends { h with fault := fun _ => true } ∧
      ∃ h₁, l'.host = some h₁ ∧ Wrote X d r' h h₁)
  | _ => False

def AfterH (view : β → Ending) (d : Duty G) (t : MoulinMajority.Task G) (I : RunOf G → Cont G β → Prop) (r : RunOf G) (c p : Bytes)
    (on : Host → Next (Except Halt (β × Here G))) (h : Host) : Prop :=
  let r' := r.heard X c p
  let sends (h : Host) := ∃ m k' l', on h = .wait (some m) k' l'
  match on h with
  | .wait m k' l' => I (r'.kept t (m.getD [])) k' ∧ ¬ r.Final ∧ (m.getD []).length ≠ 1 ∧
      (r.kind = 5 ∨ r.Stores ∨ r.Wide → m.getD [] ≠ []) ∧ ∃ h₁, l'.host = some h₁ ∧
      if r.Stores then h.fault 2 = true ∧ Wrote X d r' h h₁ else if r.Wide then h.Gives ∧ h₁ = (h.aim 3).fresh.2 else h₁ = h
  | .done (.ok (v, H')) l' => l'.host = some h ∧ (view v).shown.length ≠ 1 ∧ (r.Tested → r.Fit t c p) ∧
      match view v with
      | .report b => r.Reports ∧ b = r'.report.write
      | .ready y _ => r.kind = 2 ∧ r.round = readyAt ∧ H'.l.sid = r'.sid ∧ (∀ τ, 32 ≤ τ → y.image τ = none) ∧ r.Readied t H' y
      | .reshared _ => r.kind = 3 ∧ r.round = resharedAt ∨ r.kind = 2 ∧ t.slots ≠ 0 ∧ r.party ∉ t.signers ∧ r.round + 1 = packedPassAt
      | .online m => r.kind = 5 ∧ (r.round = 3 ∧ m = none ∨ r.round = 5)
  | .done (.error .fail) l' => l'.host = some h ∧ l'.left = none ∧ (r.Tested → ¬ r.Fit t c p) ∧ ¬ r.Reports
  | .done (.error .source) l' => r.Wide ∧ ¬ (h.Gives ∧ h.Draws X) ∧ (∀ h', h'.Gives → h'.Draws X → sends h') ∧
      ∃ h₁, l'.host = some h₁ ∧ h₁.sound = false ∧ h₁.files = h.files ∧ h₁.seed = h.seed
  | .done (.error .disk) l' => r.Stores ∧ (¬ h.Refuses r.storedUnder → h.fault 2 = false ∧ sends { h with fault := fun _ => true } ∧
      ∃ h₁, l'.host = some h₁ ∧ Wrote X d r' h h₁)
  | _ => False

end

variable {X : Tables} {K : Kem} {t : MoulinMajority.Task G} {r : RunOf G} {H : Here G} {c p : Bytes} {x : Cut G}
theorem turnH_of {view : β → Ending} {d I} {k : Cont G β} {φ} {go : Broadcast G × (Party G → Vals) → Run G β} (hS : Stands t r H) (ok : t.Ok)
    (hk : ∀ p, k (some (c, p, φ)) = Run.prog (Here.take K c p >>= go) H)
    (t2 : r.Tested → ∀ x, Cuts X H c p x → ¬ headT2 X c H x)
    (last : r.Reports → H.lists = false ∧ ∃ w A B, H.l.fields = [.echo w A B])
    (after : ∀ p x, Cuts X H c p x → ¬ headT2 X c H x → ∀ h : Host, h.sound = true → AfterH X view d t I r c p
      (fun h => next X (Run.prog (Here.takeTail K (landing X H c x) >>= go) (headed X H c x)) (stepLine h)) h)
    (h : Host) (hs : h.sound = true) : TurnH X view d t I r k c p φ h := by
  have pass (p x) (hc : Cuts X H c p x) (h : Host) : next X (k (some (c, p, φ))) (stepLine h) =
      next X (Run.prog (headRest c H x (badOf X H.l H x) >>= fun y => Here.takeTail K y >>= go) H) (stepLine h) := by
    rw [hk]
    rcases tests_cases (X := X) (c := c) (p := p) K hS.bare go (stepLine h) with ⟨-, -, no⟩ | ⟨x', hc', e⟩
    · exact absurd hc (no x)
    · obtain rfl := Option.some.inj (hc.1.symm.trans hc'.1); exact e
  have good (p x) (hc : Cuts X H c p x) (a : ¬ headT2 X c H x)
      (b : ((H.echo.erase H.l.party).filter (· ∈ badOf X H.l H x)).min = none) (h : Host) : next X (k (some (c, p, φ))) (stepLine h) =
      next X (Run.prog (Here.takeTail K (landing X H c x) >>= go) (headed X H c x)) (stepLine h) :=
    (pass p x hc h).trans (head_ok X c H x _ _ _ _ _ _ (headOut_ok X c H x _ _ a b))
  have kinds : (H.l.task.attempts = 0 → ¬ r.Tested) ∧ (H.l.task.attempts ≠ 0 → r.kind = 2 ∨ r.kind = 5) := by
    have := hS.kind
    rw [hS.task]
    unfold RunOf.Tested
    cases t with
    | keygen => exact ⟨fun _ => by dsimp only at this; omega, fun z => absurd rfl z⟩
    | batch S key n =>
      obtain ⟨K, k, w⟩ := n
      exact ⟨fun z => by have : 4 ≤ K := ok.2.2.2.1; have : K = 0 := z; omega, fun _ => this⟩
    | reshare => exact ⟨fun _ => by dsimp only at this; split at this <;> omega, fun z => absurd rfl z⟩
  have lists (R : r.Reports) (x) : ¬ headT2 X c H x := fun u => absurd ((last R).1.symm.trans u.1) nofun
  unfold TurnH
  dsimp only
  rcases tests_cases (X := X) (c := c) (p := p) K hS.bare go (stepLine h) with ⟨e, no, -⟩ | ⟨x, hc, -⟩
  · rw [← hk] at e no
    rw [e]; exact ⟨rfl, rfl, fun v => absurd v no⟩
  by_cases a : headT2 X c H x
  · rw [pass p x hc h, head_err X c H x _ _ _ _ _ (headOut_t2 X c H x _ _ a)]
    exact ⟨rfl, rfl, fun _ => ⟨fun T => absurd a (t2 T x hc), fun R => absurd a (lists R x)⟩⟩
  rcases b : ((H.echo.erase H.l.party).filter (· ∈ badOf X H.l H x)).min with _ | j
  · have := after p x hc a h hs
    simp only [AfterH, ← good p x hc a b] at this
    rcases e : next X (k (some (c, p, φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | _ | _ | _ <;>
      rw [e] at this <;> first | exact this | exact this.elim | skip
    exact ⟨this.1, this.2.1, fun _ => ⟨this.2.2.1, fun R => absurd R this.2.2.2⟩⟩
  have o := headOut_t4 X c H x _ (stepLine h) j a b
  by_cases z : H.l.task.attempts = 0
  · rw [if_pos z] at o
    rw [pass p x hc h, head_err X c H x _ _ _ _ _ o]
    refine ⟨rfl, rfl, fun _ => ⟨fun T => absurd T (kinds.1 z), fun R => ?_⟩⟩
    obtain ⟨w, A, B, hf⟩ := (last R).2
    obtain ⟨p', x', hc', -, none⟩ := retag hc hf
    have := after p' x' hc' (lists R x') h hs
    simp only [AfterH, ← good p' x' hc' (lists R x') (by rw [none]; simp; rfl)] at this
    refine ⟨p', ?_⟩
    rcases e : next X (k (some (c, p', φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | v, l'⟩ | _ | _ | _ <;> rw [e] at this
    · exact absurd R this.2.2.2
    · exact this.elim
    · exact this.elim
    · have := this.1; unfold RunOf.Reports RunOf.Wide storesAt wideAt at *; split at R <;> omega
    · have := this.1; unfold RunOf.Reports RunOf.Stores at *; omega
    · exact ⟨_, _, rfl⟩
    · exact absurd (.inl R) this.2.1
    all_goals exact this.elim
  · rw [if_neg z] at o
    rw [pass p x hc h, head_err X c H x _ _ _ _ _ o]
    exact ⟨rfl, kinds.2 z, _, rfl⟩

variable {view : β → Ending} {d : Duty G} {I : RunOf G → Cont G β → Prop} {k : Cont G β}
theorem TurnH.all {φ : ℕ} {h : Host} (T : TurnH X view d t I r k c p φ h) (hp : r.passed = false) (hr : r.round ≠ readyAt) :
    TurnAll X view d t I r k c p φ h := by
  unfold TurnH at T; unfold TurnAll
  dsimp only at T ⊢
  simp only [hp, Bool.false_eq_true, if_false]
  rcases e : next X (k (some (c, p, φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | ⟨m, k', l'⟩ <;>
    rw [e] at T <;> try exact T
  obtain ⟨t1, t2, t3, t4⟩ := T
  refine ⟨t1, t2, t3, ?_⟩
  generalize view v = w at t4 ⊢
  cases w with
  | ready y _ => exact absurd t4.2.1 hr
  | _ => exact t4

theorem lastAt_helper_17 (S : Finset (Party G)) (key : KeyInfo) (sz : Size) (hk : sz.slots ≠ 0) (i : Party G)
    (hh : i ∉ (Task.batch S key sz : MoulinMajority.Task G).signers) : LastAt (.batch S key sz) i 17 = true := by
  have hw : i ∉ holders (Task.batch S key sz : MoulinMajority.Task G) true := by simpa [holders] using hh
  obtain ⟨K', k, w⟩ := sz
  simp only at hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold LastAt
  simp [Task.rounds, hw, Task.slots]

theorem endsIn_party_helper (t : MoulinMajority.Task G) (i : Party G) (hk : t.slots ≠ 0) (hh : i ∉ t.signers) :
    EndsIn (fun _ : PrepResult G => False) (t.plan.party t i) := by
  unfold Plan.party
  refine endsIn_bind _ _ fun _ => ?_
  rw [if_pos hk]
  unfold engine
  refine endsIn_bind _ _ fun _ => endsIn_bind _ _ fun x => ?_
  obtain ⟨r, _⟩ := x
  refine endsIn_bind _ _ fun _ => endsIn_bind _ _ fun y => ?_
  obtain ⟨ends, l, u⟩ := y
  refine endsIn_bind _ _ fun _ => endsIn_bind _ _ fun _ => ?_
  simp only [require, hh, if_false]
  trivial

theorem early_last (hS : Stands t r H) (k5 : r.kind ≠ 5) {H'}
    (hK : Kept (landing X H c x) (headed X H c x) H') (L : Line) (F : PreCommit G (PrepResult G)) (d : Duty G) (key : KeyInfo)
    (hl : LastAt t r.party (H.l.n + 1) = true) (hnd : ∀ κ, F ≠ .done κ) :
    next X (Run.prog (early K F >>= batchRestK K d key) H') L = .done (.error .fail) L ∨
    ∃ m H'', next X (Run.prog (early K F >>= batchRestK K d key) H') L = .done (.ok (.last m, H'')) L ∧ m.length ≠ 1 := by
  have run := hS.run k5
  cases F with
  | done κ => exact absurd rfl (hnd κ)
  | fail => exact .inl rfl
  | ask y => exact y.elim
  | send s k =>
    have en : H'.l.n = H.l.n + 1 := by rw [hK.1]; rfl
    obtain ⟨m, hm, h1, -⟩ := message_ends (X := X) (H := H'.staged s.step) (s.body H'.own) (hK.2.2.1.trans hS.bare)
      fun _ => ⟨by show H'.l.n ≠ 0; omega, hK.2.1 ▸ run.2.2.2.2⟩
    rw [Refused.early_send, LawfulMonad.bind_assoc, next_run_bind_ok X (endsR_get H' L), LawfulMonad.bind_assoc, round_next _ (hm L)]
    split
    · refine .inr ⟨m, sentAt H' (s.body H'.own) s.echo s.lists s.spread s.step, ?_, h1⟩
      rw [show Here.onward _ (.last m) >>= batchRestK K d key = batchRestK K d key (.last m) from LawfulMonad.pure_bind ..]
      rfl
    · next hc =>
      exfalso
      rw [lastOf_eq (l := (H'.staged s.step).l) (by show H'.l.attempts = 0; rw [hK.1]; exact run.1)] at hc
      change ¬ LastAt H'.l.task H'.l.party H'.l.n = true at hc
      rw [show H'.l.task = t by rw [hK.1]; exact hS.task, show H'.l.party = r.party by rw [hK.1]; exact hS.party, en] at hc
      exact hc hl

end Refine.MoulinMajorityFull.Send
