import Refine.MoulinMajorityFull.Proof.JoinPlanBase
import Refine.MoulinMajorityFull.Proof.JoinPlanTail
import Refine.MoulinMajorityFull.Proof.JoinSettleSend
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Core
variable {G : Setup} {β γ : Type} {X : Tables} {K : Kem}

abbrev sentAt (H : Here G) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Here G :=
  { H.staged step with l := { (H.staged step).l with last := b }, echo := echo, lists := lists, spread := spread }
set_option maxHeartbeats 1000000 in
theorem round_next {b echo lists spread step} (g : Last (Broadcast G × (Party G → Vals)) → Run G β) {H : Here G} {L : Line} {m : Bytes}
    (hm : EndsP X ((H.staged step).message b) L (.ok m) L) :
    next X (Run.prog (Here.send K b echo lists spread step >>= g) H) L =
      if lastOf (H.staged step).l = true then next X (Run.prog (g (.last m)) (sentAt H b echo lists spread step)) L
      else .wait (if (H.staged step).Sends then some m else none)
        (fun got => Run.prog (Here.answer K (step matches .commit) got >>= g) (sentAt H b echo lists spread step)) L := by
  rw [Here.send_eq]
  simp only [LawfulMonad.bind_assoc]
  rw [next_run_bind_ok X (endsR_get H L), next_run_bind_ok X (endsR_lift hm), next_run_bind_ok X (endsR_set _ _ L)]
  by_cases hc : lastOf (H.staged step).l = true
  · rw [if_pos hc, if_pos, LawfulMonad.pure_bind]
    exact hc
  · rw [if_neg hc, if_neg, LawfulMonad.bind_assoc, next_run_bind, next_trade]
    swap
    · exact hc
    dsimp only
    congr 1
    funext r
    rw [pure_bind]
    cases step <;> rcases r with _ | ⟨c, p, n⟩ <;> rfl
theorem answer_reply (lock : Bool) (c p : Bytes) (φ : ℕ) (go : Broadcast G → (Party G → Vals) → Run G (Last γ)) (rest : Last γ → Run G β) :
    (Here.answer K lock (some (c, p, φ)) >>= fun x => Here.onward go x >>= rest) =
      Here.take K c p >>= fun y => go y.1 y.2 >>= rest := by
  simp only [Here.answer, bind_map_left]; rfl
theorem link_next {L L₀ : Link G} (e : L = { L₀ with taken := L.taken }) (a b c d f) :
    ({ L with runBelow := a, live := b, taken := c, last := d, picks := f } : Link G) =
      { L₀ with runBelow := a, live := b, taken := c, last := d, picks := f } := by
  rw [e]
theorem k_zero {t : MoulinMajority.Task G} (ok : t.Ok) (z : t.attempts = 0) : t.slots = 0 := by
  rcases t with ρ | ⟨S, key, ⟨K, k, w⟩⟩ | ⟨S, key, ρ⟩
  · rfl
  · have : 4 ≤ K := ok.2.2.2.1; have : K = 0 := z; omega
  · rfl
theorem lastOf_eq {l : Link G} (z : l.attempts = 0) : lastOf l = LastAt l.task l.party l.n := by
  unfold lastOf LastAt Link.fields
  rw [if_pos z]
  exact congrArg _ (funext fun f => by cases f <;> simp [z])
theorem sends_getD {p : Prop} [Decidable p] {m : Bytes} (h : m.length ≠ 1) : ((if p then some m else none).getD []).length ≠ 1 := by
  split <;> simp [h]

def Locks : ℕ → PreCommit G γ → Prop
  | n, .send _ k => (n = 22 → ∀ r l, ∃ κ, k r l = .done κ) ∧ ∀ r l, Locks (n + 1) (k r l)
  | _, _ => True
theorem bind_done (p : PreCommit G γ) : p >>= PartySteps.done = p := by
  induction p with
  | done | fail => rfl
  | send m k ih => exact congrArg (PartySteps.send m) (funext fun r => funext (ih r))
  | ask x => exact x.elim
theorem locks_bind {δ} {p : PreCommit G δ} {f : δ → PreCommit G γ} {past live}
    (h : Fol (fun now _ _ => now.length ≠ 22) (fun _ => True) (fun _ _ => True) (fun now _ a => Locks now.length (f a))
      (p >>= PartySteps.done) past live) : Locks past.length (p >>= f) := by
  rw [bind_done] at h
  induction h with
  | done u => exact u
  | fail => trivial
  | fly u _ ih => exact ⟨(absurd · u), ih⟩
  | ask => trivial
theorem locks_engine {P : Plan} {t : MoulinMajority.Task G} {i : Party G} {Q} (deep : ∀ e live, Linking.Core.Deep Q (P.program e live) 13) : Locks 2 (P.engine t i) := by
  unfold Plan.engine
  refine ⟨nofun, fun r _ => ?_⟩
  dsimp only [PartySteps.bind]
  refine locks_bind (past := [r, r, r]) (live := 0) (fol_require fun _ => .done ?_)
  refine locks_bind (live := 0) (fol_shows (deep _ _) _ _ _ _ _ (fun now s a b _ _ => by simp at b; omega)
    fun out seen m now e _ => .done ?_)
  exact locks_bind (live := 0) (fol_check (fun _ _ _ b _ => by simp at e; omega) (fun _ _ a _ => by simp at e; omega)
    fun now' a => .done ⟨fun _ _ _ => ⟨_, rfl⟩, fun _ _ => trivial⟩)
theorem locks_make (ρ : ℕ) (i : Party G) : Locks 0 ((Task.keygen ρ : MoulinMajority.Task G).plan.party (.keygen ρ) i) := by
  unfold Plan.party
  refine ⟨nofun, fun r₁ _ => ⟨nofun, fun r₂ _ => ?_⟩⟩
  dsimp only [PartySteps.bind]
  rw [if_pos (show (Task.keygen ρ : MoulinMajority.Task G).receivers = ∅ from rfl)]
  exact locks_engine fun _ _ => deep_making ..

def EndsIn (Q : γ → Prop) : PreCommit G γ → Prop
  | .done κ => Q κ
  | .send _ k => ∀ r l, EndsIn Q (k r l)
  | _ => True
theorem endsIn_true (F : PreCommit G γ) : EndsIn (fun _ => True) F := by
  induction F with
  | send _ _ ih => exact ih
  | _ => trivial
variable (K) in
def EarlyI (t : MoulinMajority.Task G) (P : RunOf G → Prop) (Q : PrepResult G → Prop) (rest : Last (PrepResult G) → Run G β) (r : RunOf G) (k : Cont G β) : Prop :=
  ∃ (H : Here G) (kf : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (past : List (Broadcast G)),
    Stands t r H ∧ r.kind ≠ 5 ∧ P r ∧
    (∀ c p φ, k (some (c, p, φ)) = Run.prog (Here.take K c p >>= fun y => early K (kf y.1 y.2) >>= rest) H) ∧
    past.length = H.l.n ∧ H.l.n < passAt t ∧ ∀ y l, (Core.Timed t H.l.party (kf y l) (y :: past) ∧ EndsIn Q (kf y l)) ∧
      (r.kind = 1 → Locks (H.l.n + 1) (kf y l) ∧ (H.l.n = 22 → ∃ κ, kf y l = .done κ))
variable (X) in
def Seam (t : MoulinMajority.Task G) (P : RunOf G → Prop) (Q : PrepResult G → Prop) (rest : Last (PrepResult G) → Run G β) (I : RunOf G → Cont G β → Prop) : Prop :=
  ∀ r H c p x κ H' L, Stands t r H → r.kind ≠ 5 → P r → Q κ → r.round = passAt t → H.l.cut c p = some x →
    Kept (landing X H c x) (headed X H c x) H' → ∃ m k', next X (Run.prog (rest (.done κ)) H') L = .wait m k' L ∧
      I ((r.heard X c p).kept t (m.getD [])) k' ∧ (m.getD []).length ≠ 1 ∧ (r.kind = 1 → ∃ m', m = some m' ∧ m' ≠ [])
variable {t : MoulinMajority.Task G} {P : RunOf G → Prop} {Q : PrepResult G → Prop} {rest : Last (PrepResult G) → Run G β} {I : RunOf G → Cont G β → Prop}
  {r : RunOf G} {H : Here G}
theorem heard_kind (c p) : (r.heard X c p).kind = r.kind ∧ (r.heard X c p).round = r.round ∧ (r.heard X c p).party = r.party := by
  unfold RunOf.heard RunOf.keyed; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem kept_kind (m) (hpass : ¬ (t.slots ≠ 0 ∧ r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt) := by first | assumption | exact fun h => h.1 rfl) :
    (r.kept t m).kind = r.kind ∧ (r.kept t m).round = r.round + 1 ∧ (r.kept t m).party = r.party := by
  unfold RunOf.kept; split_ifs <;> first | exact ⟨rfl, rfl, rfl⟩ | exact (hpass ‹_›).elim
theorem passAt_of_k (t : MoulinMajority.Task G) (h : t.slots ≠ 0) : passAt t = 18 := by
  rcases t with ρ | ⟨S, key, ⟨K, k, w⟩⟩ | ⟨S, key, ρ⟩ <;> simp_all [Task.slots, Linking.passAt]
theorem plain_early (hS : Stands t r H) (k5 : r.kind ≠ 5) (lt : H.l.n < passAt t) :
    ¬ r.Tested ∧ ¬ r.Reports ∧ ¬ r.Final ∧ ¬ r.Stores ∧ (r.Wide ↔ H.l.n = 22 ∧ ∃ ρ, t = .keygen ρ) ∧ (r.kind = 1 ↔ ∃ ρ, t = .keygen ρ) := by
  have a := (hS.run k5).2.1; have b := hS.kind
  unfold RunOf.Final RunOf.Tested RunOf.Reports RunOf.Stores RunOf.Wide storesAt readyAt wideAt
  cases t <;> simp only [passAt, reduceCtorEq, exists_false, and_false, iff_false, Task.keygen.injEq, exists_eq', and_true, iff_true] at lt b ⊢
  · simp only [b, if_true, true_or, true_and, and_true]; omega
  · split_ifs at lt ⊢ <;> omega
  · split_ifs at b ⊢ <;> omega
theorem early_step (ok : t.Ok) (hI : ∀ r k, EarlyI K t P Q rest r k → I r k) (seam : Seam X t P Q rest I)
    (keep : ∀ r c p m, P r → r.round < passAt t → P ((r.heard X c p).kept t m))
    (last : ∀ m, rest (.last m) = lift (halt .fail) ∨ LastAt t r.party (H.l.n + 1) = false) (hS : Stands t r H) (k5 : r.kind ≠ 5) (hP : P r) {c p x} (hx : H.l.cut c p = some x) {H'}
    (hK : Kept (landing X H c x) (headed X H c x) H') (L : Line) (F : PreCommit G (PrepResult G)) {past : List (Broadcast G)}
    (len : past.length = H.l.n + 1) (timed : Core.Timed t H.l.party F past) (ends : EndsIn Q F) (lock : r.kind = 1 → Locks (H.l.n + 1) F) :
    (next X (Run.prog (early K F >>= rest) H') L = .done (.error .fail) L ∧ ∀ κ, F ≠ .done κ) ∨
    ∃ m k', next X (Run.prog (early K F >>= rest) H') L = .wait m k' L ∧ I ((r.heard X c p).kept t (m.getD [])) k' ∧
      (m.getD []).length ≠ 1 ∧ (r.kind = 1 → (∃ κ, F = .done κ) → ∃ m', m = some m' ∧ m' ≠ []) := by
  have run := hS.run k5
  cases F with
  | done κ =>
    obtain ⟨m, k', a, b, e, f⟩ := seam r H c p x κ H' L hS k5 hP ends (by have := timed.1; omega) hx hK
    exact .inr ⟨m, k', a, b, e, fun u _ => f u⟩
  | fail => exact .inl ⟨rfl, nofun⟩
  | ask y => exact y.elim
  | send s k =>
    have en : H'.l.n = H.l.n + 1 := by rw [hK.1]; rfl
    obtain ⟨m, hm, h1, -⟩ := message_ends (X := X) (H := H'.staged s.step) (s.body H'.own) (hK.2.2.1.trans hS.bare)
      fun _ => ⟨by show H'.l.n ≠ 0; omega, hK.2.1 ▸ run.2.2.2.2⟩
    rw [Refused.early_send, LawfulMonad.bind_assoc, next_run_bind_ok X (endsR_get H' L), LawfulMonad.bind_assoc, round_next _ (hm L)]
    split
    · next hc =>
      rcases last m with hl | hn
      · exact .inl ⟨by rw [show Here.onward _ (.last m) >>= rest = rest (.last m) from LawfulMonad.pure_bind .., hl]; rfl, nofun⟩
      · exfalso
        rw [lastOf_eq (l := (H'.staged s.step).l) (by show H'.l.attempts = 0; rw [hK.1]; exact run.1)] at hc
        change LastAt H'.l.task H'.l.party H'.l.n = true at hc
        rw [show H'.l.task = t by rw [hK.1]; exact hS.task, show H'.l.party = r.party by rw [hK.1]; exact hS.party, en, hn] at hc
        cases hc
    have kind := (kept_kind (t := t) (r := r.heard X c p) ((if (H'.staged s.step).Sends then some m else none).getD [])
      (hpass := fun h => by have := passAt_of_k t h.1; have := timed.1; have := run.2.1; have := (heard_kind (X := X) (r := r) c p).2.1; have := h.2.2.2.2; simp only [packedPassAt] at *; omega)).1.trans
      (heard_kind c p).1
    refine .inr ⟨_, _, rfl, hI _ _ ⟨sentAt H' (s.body H'.own) s.echo s.lists s.spread s.step, k, past, hS.next ok hx _ (link_next hK.1 ..) hK.2.1 hK.2.2.1 (absurd · k5) (hpass := fun h => by have := passAt_of_k t h.1; have := timed.1; have := run.2.1; have := h.2.2.2.2; simp only [packedPassAt] at *; omega),
      kind ▸ k5, keep _ _ _ _ hP (by have := timed.1; omega), fun c p φ => congrArg (Run.prog · _) (answer_reply ..), len.trans en.symm,
      by have := timed.1; show H'.l.n < _; omega, fun y l => ⟨⟨by show Core.Timed t H'.l.party _ _; rw [show H'.l.party = H.l.party by rw [hK.1]; rfl]; exact timed.2.2 y l,
        ends y l⟩, fun u => ?_⟩⟩, sends_getD h1, fun _ => nofun⟩
    have := lock (kind ▸ u)
    show Locks (H'.l.n + 1) _ ∧ (H'.l.n = 22 → _)
    rw [en]; exact ⟨this.2 y l, fun e => this.1 e y l⟩
theorem early_turn {view : β → Ending} {d} (ok : t.Ok) (hI : ∀ r k, EarlyI K t P Q rest r k → I r k) (seam : Seam X t P Q rest I)
    (keep : ∀ r c p m, P r → r.round < passAt t → P ((r.heard X c p).kept t m)) (last : ∀ m, rest (.last m) = lift (halt .fail) ∨ ∀ n, LastAt t r.party n = false)
    (hk0 : t.slots = 0) {k} (h : EarlyI K t P Q rest r k) (c p φ) (h₀ : Host) (hs : h₀.sound = true) : Turn X view d t I r k c p φ h₀ := by
  obtain ⟨H, kf, past, hS, k5, hP, hk, len, lt, flow⟩ := h
  obtain ⟨n1, n2, n3, n4, wide, one⟩ := plain_early hS k5 lt
  refine turn_of hS ok (fun p => hk c p φ) (absurd · n1) (absurd · n2) (fun p x hx _ h hs => ?_) h₀ hs
  have step {H'} (hK : Kept (landing X H c x) (headed X H c x) H') (L) := early_step ok hI seam keep (fun m => (last m).imp id (· _)) hS k5 hP hx.1 hK L
    (kf (commonL X H x c) (headList X c H x)) (past := _ :: past) (by simp [len]) (flow _ _).1.1 (flow _ _).1.2 fun u => ((flow _ _).2 u).1
  unfold After
  dsimp only
  by_cases w : r.Wide
  · obtain ⟨e, ρ, rfl⟩ := wide.1 w
    have tail (h : Host) (hs : h.sound = true) := tail_wide (X := X) (K := K) (H := headed X H c x) (landing X H c x) e hS.task
      (fun y => early K (kf y.1 y.2) >>= rest) h hs
    have done := ((flow (commonL X H x c) (headList X c H x)).2 w.1).2 e
    have sends (h : Host) (u : h.Gives ∧ h.Draws X) : ∃ m k' L, next X (Run.prog (Here.takeTail K (landing X H c x) >>=
        fun y => early K (kf y.1 y.2) >>= rest) (headed X H c x)) (stepLine h) = .wait (some m) k' L ∧ L.host = some (h.aim 3).fresh.2 ∧
        I ((r.heard X c p).kept (.keygen ρ) m) k' ∧ m.length ≠ 1 ∧ m ≠ [] := by
      obtain ⟨H', L, a, b, hK⟩ := (tail h u.1.1).1 u
      rcases step hK L with ⟨-, z⟩ | ⟨m, k', z1, z2, z3, z4⟩
      · exact done.elim fun κ e => absurd e (z κ)
      · obtain ⟨m', rfl, ne⟩ := z4 w.1 done
        exact ⟨m', k', L, a.trans z1, b.2.1, z2, z3, ne⟩
    by_cases u : h.Gives ∧ h.Draws X
    · obtain ⟨m, k', L, a, b, i, z, ne⟩ := sends h u
      rw [a]
      exact ⟨i, n3, z, fun _ => ne, _, b, by rw [if_neg n4, if_pos w]; exact ⟨u.1, rfl⟩⟩
    · obtain ⟨L, h₁, a, b⟩ := (tail h hs).2 u
      rw [a]
      exact ⟨w, u, fun h' g1 g2 => let ⟨m, k', L, a, _⟩ := sends h' ⟨g1, g2⟩; ⟨m, k', L, a⟩, h₁, b⟩
  have fin {H' L} (hK : Kept (landing X H c x) (headed X H c x) H') (st : Still h L)
      (e : next X (Run.prog (Here.takeTail K (landing X H c x) >>= fun y => early K (kf y.1 y.2) >>= rest) (headed X H c x)) (stepLine h) =
        next X (Run.prog (early K (kf (commonL X H x c) (headList X c H x)) >>= rest) H') L) :
      After X view d t I r c p (fun h => next X (Run.prog (Here.takeTail K (landing X H c x) >>=
        fun y => early K (kf y.1 y.2) >>= rest) (headed X H c x)) (stepLine h)) h := by
    unfold After
    dsimp only
    rw [e]
    rcases step hK L with ⟨z, -⟩ | ⟨m, k', z, z2, z3, -⟩ <;> rw [z]
    · exact ⟨st.2.1, st.2.2.2, (absurd · n1), n2⟩
    · exact ⟨z2, n3, z3, fun u => by rcases u with u | u | u <;> contradiction, h, st.2.1, by rw [if_neg n4, if_neg w]⟩
  by_cases low : H.l.n ≤ 1
  · rcases tail_first (X := X) (K := K) (H := headed X H c x) (landing X H c x) low (fun y => early K (kf y.1 y.2) >>= rest) h with
      ⟨L, a, st⟩ | ⟨H', L, a, st, hK⟩
    · rw [a]; exact ⟨st.2.1, st.2.2.2, (absurd · n1), n2⟩
    · exact fin hK st a
  · refine fin (kept_late _) ⟨rfl, rfl, rfl, rfl⟩ (next_run_bind_ok X (tail_late X K _ _ _ (hk := by rw [show (headed X H c x).l.task = t from hS.task]; exact hk0)
      (by show 2 ≤ H.l.n; omega) fun u => w (wide.2 ⟨u.1, ?_⟩)))
    have := u.2
    rw [show (headed X H c x).l.task = t from hS.task] at this
    cases t <;> simp at this ⊢

def Kind (t : MoulinMajority.Task G) (r : RunOf G) : Prop := match t with
  | .keygen _ => r.kind = 1 | .batch .. => r.kind = 2 ∨ r.kind = 5 | .reshare .. => r.kind = if r.party ∈ t.parties then 3 else 4
theorem Stands.kind' (hS : Stands t r H) : Kind t r := by have := hS.kind; cases t <;> exact this
theorem only_setup' (d : Duty G) (H : Here G) : Refused.OnlyR False (fun _ H' => H'.l = { H.l with nonce := H'.l.nonce } ∧
    H'.bare = H.bare ∧ ∀ y ∈ H'.seeds, y.length = 64) (setup K d) H := by
  have seeds (u : MoulinMajority.Stream) (n : ℕ) (f : ℕ → ℕ) : ∀ y ∈ (List.range n).map fun c => u.read (f c) 64, y.length = 64 := by
    simp [Stream.read]
  unfold setup
  apply Refused.get_bind
  refine Refused.lift_bind (Refused.any_query (q := .fresh _) id) fun u _ => ?_
  rcases u with _ | u
  · exact Refused.onlyR_halt nofun
  refine Refused.lift_bind (Refused.any_foldlM (fun _ _ => Refused.any_bind (Refused.any_need _) fun _ => Refused.any_pure _) _)
    fun ⟨_, _⟩ _ => ?_
  dsimp only
  split
  · refine Refused.lift_bind (Refused.any_query (q := .fresh _) id) fun v _ => ?_
    rcases v with _ | v
    · exact Refused.onlyP_halt nofun
    · exact Refused.onlyP_pure ⟨rfl, rfl, seeds _ _ _⟩
  · exact Refused.onlyP_pure ⟨rfl, rfl, seeds _ _ _⟩
theorem early_start (hG : G.Ok) (ht : t.Ok) (hj : r.party ∈ t.parties ∪ t.receivers) (d : Duty G) (hf : r.round = 1) (k5 : r.kind ≠ 5)
    (kind : Kind t r)
    (hP : P r) (hQ : EndsIn Q (t.plan.party t r.party)) (last : ∀ m, rest (.last m) = lift (halt .fail) ∨ LastAt t r.party 0 = false) {l m k l'}
    (e : next X (Run.prog (startRun K d rest) (Here.begin r.party t r.parts)) l = .wait m k l') : EarlyI K t P Q rest r k := by
  unfold startRun at e
  have one := Refused.Only.next X (only_setup' (K := K) d (Here.begin r.party t r.parts)) l
  rw [next_run_bind] at e
  split at e
  rotate_left
  · cases e
  · next c => exact absurd c (one.2 _ _ _)
  · cases e
  · cases e
  next _ H L c =>
  obtain ⟨a, b, seeds⟩ := one.1 _ _ c
  dsimp only at a b seeds
  have et : H.l.task = t := by rw [a]; rfl
  have es : H.l.party = r.party := by rw [a]; rfl
  have en : H.l.n = 0 := by rw [a]; rfl
  rw [next_run_bind_ok X (endsR_get H L), et, es, party_send, Refused.early_send, LawfulMonad.bind_assoc,
    next_run_bind_ok X (endsR_get H L), LawfulMonad.bind_assoc] at e
  obtain ⟨⟨v, hv, ev⟩, -⟩ := Refused.Only.ends X (Refused.any_message (s := True) (H.staged .other) {}) trivial L
  rcases v with z | msg
  · rw [Here.send_eq] at e
    simp only [LawfulMonad.bind_assoc] at e
    rw [next_run_bind_ok X (endsR_get H L), next_run_bind_err X (endsR_lift_err ev)] at e
    cases e
  rw [round_next _ ev] at e
  split at e
  · next hc =>
    rcases last msg with hl | hn
    · rw [show Here.onward _ (.last msg) >>= rest = rest (.last msg) from LawfulMonad.pure_bind .., hl] at e; cases e
    · exfalso
      rw [lastOf_eq (l := (H.staged .other).l) (by show H.l.attempts = 0; rw [a]; rfl)] at hc
      change LastAt H.l.task H.l.party H.l.n = true at hc
      rw [et, es, en, hn] at hc
      cases hc
  obtain ⟨-, rfl, -⟩ := Next.wait.inj e
  have timed := Core.timed_member hG ht hj
  rw [party_send] at timed hQ
  refine ⟨sentAt H {} ∅ false false .other, firstK t r.party, [], ⟨et, es, b, by cases t <;> exact kind, fun _ => ⟨by show H.l.attempts = 0; rw [a]; rfl, by show H.l.n + 1 = _; omega,
    by show H.l.parts = _; rw [a]; rfl, fun u => absurd en u, seeds⟩, (absurd · k5)⟩, k5, hP, fun c p φ => congrArg (Run.prog · _) (answer_reply ..), en.symm,
    by show H.l.n < _; rw [en]; exact timed.1, fun y l => ⟨⟨by show Core.Timed t H.l.party _ _; rw [es]; exact timed.2.2 y l,
      hQ y l⟩, fun u => ?_⟩⟩
  show Locks (H.l.n + 1) _ ∧ (H.l.n = 22 → _)
  rw [en]
  refine ⟨?_, nofun⟩
  cases t with
  | keygen ρ => exact (party_send _ _ ▸ locks_make ρ r.party : Locks 0 (.send _ _)).2 y l
  | batch => unfold Kind at kind; omega
  | reshare => dsimp only [Kind] at kind; split at kind <;> omega
end Refine.MoulinMajorityFull.Send
