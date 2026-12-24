import Refine.MoulinMajorityFull.Proof.JoinPlanBase
import Refine.MoulinMajorityFull.Proof.JoinPlanSignsA
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} {X : Tables} {K : Kem}

structure Flying (t : MoulinMajority.Task G) (i : Party G) (κ tr f : ℕ) (H : Here G) : Prop where
  (task : H.l.task = t) (party : H.l.party = i) (bare : H.bare = false) (attempts : H.l.attempts = tr)
  (kind : κ = 2 ∧ tr = 0 ∧ H.l.n = f ∧ 17 ≤ f ∧ (∀ y ∈ H.seeds, y.length = 64) ∨ κ = 5 ∧ tr ≠ 0 ∧ H.l.n = H.l.start + f)
def Waits (Q : γ → Prop) (t : MoulinMajority.Task G) (i : Party G) (κ tr f : ℕ) (H : Here G) (kf : Broadcast G → (Party G → Vals) → PostCommit G γ) : Prop :=
  f ≤ (if κ = 2 then 19 else 5) ∧
  (tested κ f → H.spread = false ∧ cut (spanAt t κ f H.l.live tr) (H.l.last.entry i) = H.l.last.entry i) ∧
  ∀ r l, Goes Q t i κ tr f H.l.live (Fitted t l) (kf r l)
def fieldAt (t : MoulinMajority.Task G) (κ tr f lv tk : ℕ) : MoulinMajority.Field G := let S := t.partyList
  if κ = 2 then (if f = 17 then .batched "load" (false, 2816) else .echo "loaded" S S [(false, t.groups 2816)]) else
  match f with
  | 0 => .echo "sign" S S | 1 => .batched "w" (true, 1536 * tr) | 2 => .echo "w listed" S S [(true, t.groups (1536 * tr))]
  | 3 => .echo "gv" S S [(false, lv)] | 4 => .echo "acc" S S [(false, lv)] | _ => .toCoordinator S [(true, 1280 * tk)]
variable {S : Finset (Party G)} {key : KeyInfo} {n : ℕ} {i : Party G} {κ tr f : ℕ} {H : Here G}
theorem Flying.fields (h : Flying (.batch S key n) i κ tr f H) (hf : f ≤ if κ = 2 then 18 else 5) :
    H.l.fields = [fieldAt (.batch S key n) κ tr f H.l.live H.l.taken] := by
  unfold Link.fields fieldAt
  rcases h.kind with ⟨rfl, rfl, e, lo, -⟩ | ⟨rfl, ne, e⟩
  · rw [if_pos h.attempts, h.task, e]
    simp only [if_true] at hf ⊢
    interval_cases f <;> rfl
  · rw [if_neg (h.attempts ▸ ne), h.task, h.attempts, e, Nat.add_sub_cancel_left]
    simp only [show ¬ (5 = 2) by decide, if_false] at hf ⊢
    interval_cases f <;> rfl
theorem staged_live (s : Step) : (H.staged s).l.live = liveAfter H.l.live s := by cases s <;> rfl

def Ran (Q : γ → Prop) (X : Tables) (K : Kem) (d : Duty G) (keep : OutputShares) (t : MoulinMajority.Task G) (i : Party G) (κ tr f : ℕ) (ok : Prop) (H : Here G) (L : Line) :
    Next (Except Halt (Last γ × Here G)) → Prop
  | .wait m k' l' => l' = L ∧ f < (if κ = 2 then 19 else 5) ∧ (m.getD []).length ≠ 1 ∧ m.getD [] ≠ [] ∧ ∃ H₂ kf,
      (∀ c p φ, k' (some (c, p, φ)) = Run.prog (Here.take K c p >>= fun y => late K keep (serve d keep) (kf y.1 y.2) >>= pure) H₂) ∧
      H₂.l = { H.l with live := H₂.l.live, taken := H₂.l.taken, last := H₂.l.last, picks := H₂.l.picks } ∧ H₂.seeds = H.seeds ∧
      H₂.bare = H.bare ∧
      (κ = 5 ∧ f = 3 → H₂.l.live = liveOf t i (m.getD [])) ∧ (¬ (κ = 5 ∧ f = 3) → H₂.l.live = H.l.live) ∧ Waits Q t i κ tr (f + 1) H₂ kf
  | .done (.ok (v, H')) l' => l' = L ∧ (H'.l.sid = H.l.sid ∧ H'.l.task = H.l.task ∧ H'.l.party = H.l.party ∧ H'.l.n = H.l.n) ∧ ok ∧ tested κ f ∧
      ((∃ b, v = .done b ∧ Q b) ∨ κ = 5 ∧ f = 5 ∧ ∃ m, v = .last m ∧ m.length ≠ 1)
  | .done (.error .fail) l' => l' = L ∧ (tested κ f → ¬ ok)
  | _ => False
theorem ran (hG : G.Ok) (ht : (Task.batch S key n : MoulinMajority.Task G).Ok) (hi : i ∈ S) (d : Duty G) (keep : OutputShares) {ok : Prop} {Q : γ → Prop}
    (h : Flying (.batch S key n) i κ tr f H) (L : Line) (F : PostCommit G γ) (g : Goes Q (.batch S key n) i κ tr f H.l.live ok F) :
    Ran Q X K d keep (.batch S key n) i κ tr f ok H L (next X (Run.prog (late K keep (serve d keep) F >>= pure) H) L) := by
  induction F with
  | done b => exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, g.2.1, g.1, .inl ⟨b, rfl, g.2.2⟩⟩
  | fail => exact ⟨rfl, g⟩
  | ask x k ih =>
    have hx : ∀ key sh, x ≠ .store key sh := by rintro _ _ rfl; exact g
    obtain ⟨y, e, hy⟩ := serve_some (X := X) d keep x hx H L
    have : late K keep (serve d keep) (.ask x k) >>= (pure : Last γ → Run G (Last γ)) =
        serve d keep x >>= fun y => late K keep (serve d keep) (k y) >>= pure := LawfulMonad.bind_assoc ..
    rw [this, next_run_bind_ok X e]
    refine ih y ?_
    cases x <;> first | exact g y hy | exact g y | exact g.elim
  | send s k _ =>
    have h1 : Flying (.batch S key n) i κ tr f (H.staged s.step) := ⟨h.task, h.party, h.bare, h.attempts, h.kind⟩
    have mem : i ∈ (Task.batch S key n : MoulinMajority.Task G).partyList := (mem_sort _).2 hi
    have fs := h1.fields (by rcases g with ⟨rfl, rfl, -⟩ | ⟨g, -⟩; exacts [by decide, by split at g <;> simp_all <;> omega])
    obtain ⟨m, em, one, len⟩ := message_ends (X := X) (H := H.staged s.step) (s.body keep) h1.bare fun z => by
      rcases h1.kind with ⟨-, -, e, lo, sd⟩ | ⟨-, ne, -⟩
      exacts [⟨by omega, sd⟩, absurd (h1.attempts.symm.trans z) ne]
    rw [send_next keep _ s k pure H L m (em L)]
    rcases g with ⟨rfl, rfl, ok⟩ | ⟨lt, same, le, sp, g⟩
    · rw [if_pos (by
        have : tr ≠ 0 := by rcases h.kind with ⟨e, -⟩ | ⟨-, e, -⟩; exacts [by omega, e]
        simp [lastOf, fs, fieldAt, h1.attempts, this])]
      exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ok, .inr ⟨rfl, .inr rfl⟩, .inr ⟨rfl, rfl, m, rfl, one⟩⟩
    · have pos := others_pos hG ht i
      have kinds : κ = 2 ∧ (f = 17 ∨ f = 18) ∨ κ = 5 ∧ (f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4) := by
        rcases h.kind with ⟨rfl, -, -, lo, -⟩ | ⟨rfl, -⟩ <;> simp at lt <;> omega
      have sends : (H.staged s.step).l.party ∈ (fieldAt (.batch S key n) κ tr f (H.staged s.step).l.live (H.staged s.step).l.taken).senders
          (H.staged s.step).l.task := by
        rw [h1.party, h1.task]
        rcases kinds with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ <;> exact mem
      have len := len _ fs sends
      rw [h1.party, h1.task] at len
      rw [if_neg (by
          rcases kinds with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ <;> simp [lastOf, fs, fieldAt, h1.party, mem]),
        if_pos ⟨_, fs ▸ List.mem_singleton_self _, sends⟩]
      refine ⟨rfl, lt, one, fun e => ?_, _, k, fun c p φ => congrArg (Run.prog · _) (answer_some ..), rfl, rfl, rfl, ?_,
        fun a => (staged_live _).trans (same a), lt, fun a => ?_, fun r l => ?_⟩
      · have e : m.length = 0 := congrArg List.length e
        rcases kinds with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ <;>
          simp only [fieldAt, Field.targets, if_true, if_false, reduceCtorEq, Nat.reduceEqDiff] at len <;> omega
      · rintro ⟨rfl, rfl⟩
        refine (liveOf_eq _ i ?_ ?_).symm
        · exact (staged_live _).trans_le (le rfl)
        · simpa [fieldAt, Field.targets, Field.entry] using len
      · exact ⟨(sp a).1, staged_live (H := H) s.step ▸ (sp a).2 keep⟩
      · exact staged_live (H := H) s.step ▸ g r l
end Refine.MoulinMajorityFull.Send
