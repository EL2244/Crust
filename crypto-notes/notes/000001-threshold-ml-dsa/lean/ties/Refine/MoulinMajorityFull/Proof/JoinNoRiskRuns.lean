import Refine.MoulinMajorityFull.Proof.JoinNoRisk
import Refine.MoulinMajorityFull.Proof.JoinOnline
import Refine.MoulinMajorityFull.Proof.StartOpen
import Refine.MoulinMajorityFull.Proof.StartOpenWire
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} (X : Tables)

def lastField (H : Here G) : MoulinMajority.Field G → Bool
  | .echo w _ to' .. => decide (H.l.party ∉ to' ∧ (H.l.task.slots = 0 ∨ w = "locked"))
  | .toCoordinator .. => decide (H.l.attempts ≠ 0)
  | _ => false

theorem sendHead_safe (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) (H : Here G)
    (hnl : ¬ ((H.staged step).l.fields.any (lastField (H.staged step))) = true) :
    SafeR (fun _ _ => False) (Here.sendHead b echo lists spread step) H := by
  unfold Here.sendHead
  refine safeR_bind (safeR_get (P := fun a H' => a = H ∧ H' = H) ⟨rfl, rfl⟩) fun a H' hh => ?_
  obtain ⟨rfl, rfl⟩ := hh
  refine safeR_bind (safeR_lift (P := fun _ H'' => True) (message_safe _ b) fun _ _ => trivial) fun m H'' _ => ?_
  refine safeR_bind (safeR_set (P := fun _ _ => True) trivial) fun _ _ _ => ?_
  split_ifs with hc <;> first | exact absurd hc hnl | exact safeR_trade _ _

theorem send_safeR {p : Role G (Here G)} (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step)
    {H : Here G} (hh : SafeR (fun _ _ => False) (p.head b echo lists spread step) H) :
    SafeR (fun _ _ => False) (p.oneRound b echo lists spread step) H := by
  unfold Role.oneRound
  exact safeR_bind hh fun _ _ f => f.elim

theorem early_send_safe (K : Kem) (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G β) (H : Here G)
    (hnl : ¬ ((H.staged s.step).l.fields.any (lastField (H.staged s.step))) = true) :
    SafeR (fun _ _ => False) (early K (.send s k)) H := by
  simp only [early, earlyP]
  refine safeR_bind (safeR_get (P := fun a H' => a = H ∧ H' = H) ⟨rfl, rfl⟩) fun a H' hh => ?_
  obtain ⟨rfl, rfl⟩ := hh
  exact safeR_bind (send_safeR _ _ _ _ _ (sendHead_safe _ _ _ _ _ _ hnl)) fun _ _ f => f.elim

private theorem first_fields_nr (t : MoulinMajority.Task G) :
    ∀ fd ∈ t.rounds.getD 0 [], (∀ n by' to' f more, fd ≠ .echo n by' to' f more) ∧ (∀ by' f, fd ≠ .toCoordinator by' f) := by
  cases t with
  | batch S key K => obtain ⟨K, k, w⟩ := K; cases k <;> simp [Task.rounds]
  | _ => simp [Task.rounds]

theorem safeR_get_eq (H : Here G) : SafeR (fun a H' => a = H ∧ H' = H) get H := safeR_get ⟨rfl, rfl⟩
theorem safeR_lift_eq {Q : α → Prop} {p : Prg α} (hp : SafeP Q p) (H : Here G) :
    SafeR (fun a H' => Q a ∧ H' = H) (lift p) H := safeR_lift hp fun _ ha => ⟨ha, rfl⟩

theorem safeR_halt_bind {P : β → Here G → Prop} {H : Here G} (h : Halt) (f : α → Run G β) :
    SafeR P (lift (halt h) >>= f) H := safeR_bind (safeR_halt (P := fun _ _ => False) h) fun _ _ f => f.elim

theorem setup_safe (K : Kem) (d : Duty G) (H : Here G) :
    SafeR (fun _ H' => H'.l = { H.l with nonce := H'.l.nonce }) (setup K d) H := by
  unfold setup
  refine safeR_bind (safeR_get_eq H) fun a H₁ hh => ?_
  obtain ⟨rfl, rfl⟩ := hh
  refine safeR_bind (safeR_lift_eq (safeP_query (q := .fresh _) trivial) _) fun u H₂ hh => ?_
  obtain ⟨-, rfl⟩ := hh
  rcases u with _ | u
  · exact safeR_halt _
  refine safeR_bind (safeR_lift_eq (safeP_foldlM (fun _ _ =>
    safeP_bind (safeP_need _ _) fun _ _ => safeP_pure trivial) _) _) fun x H₃ hh => ?_
  obtain ⟨-, rfl⟩ := hh
  rcases x with ⟨sent, pos⟩
  dsimp only
  split
  · refine safeR_bind (safeR_lift_eq (safeP_query (q := .fresh _) trivial) _) fun v H₄ hh => ?_
    obtain ⟨-, rfl⟩ := hh
    rcases v with _ | v
    · exact safeR_halt_bind _ _
    · exact safeR_bind (safeR_pure (P := fun _ H' => H' = H₄) rfl) fun _ _ h => by subst h; exact safeR_set rfl
  · exact safeR_bind (safeR_pure (P := fun _ H' => H' = H₃) rfl) fun _ _ h => by subst h; exact safeR_set rfl
theorem start_safe (K : Kem) (d : Duty G) (rest : Last (PrepResult G) → Run G β) (j : Party G) (t : MoulinMajority.Task G) (parts : List Bytes) :
    SafeR (fun _ _ => False) (startRun K d rest) (Here.begin j t parts) := by
  unfold startRun
  refine safeR_bind (setup_safe K d _) fun _ H₁ hH => ?_
  refine safeR_bind (safeR_get_eq H₁) fun a H₂ hh => ?_
  obtain ⟨ha, hH₂⟩ := hh
  subst ha hH₂
  refine safeR_bind (P := fun _ _ => False) ?_ fun _ _ f => f.elim
  rw [party_send]
  refine early_send_safe K _ _ _ fun hc => ?_
  obtain ⟨fd, hfd, hl⟩ := List.any_eq_true.1 hc
  simp only [Here.staged] at hfd hl
  rw [hH] at hfd hl
  have hfd' : fd ∈ t.rounds.getD 0 [] := hfd
  obtain ⟨he, ht⟩ := first_fields_nr t fd hfd'
  clear hH hc hfd hfd'
  cases fd with
  | echo n by' to' f more => exact absurd rfl (he n by' to' f more)
  | toCoordinator by' f => exact absurd rfl (ht by' f)
  | _ => simp [lastField] at hl

theorem start_points (K : Kem) (d : Duty G) (rest : Last (PrepResult G) → Run G β) (j : Party G) (t : MoulinMajority.Task G)
    (parts : List Bytes) (L : Line) (hL : L.past = []) (pts : List Point) :
    PointsIn X (((startRun K d rest).run (Here.begin j t parts)).run) L pts :=
  (start_safe K d rest j t parts).pointsIn X L hL pts
theorem encode_len (k : PK) : k.encode.length = 1952 := by
  (rewrite [PK.encode_fun]; beta_reduce; unfold bitPack)
  simp only [List.length_append, List.length_ofFn]
theorem take_len (o : Out) : (take 64 o).length = 64 := by
  unfold take
  simp only [List.length_take, List.length_ofFn]; rfl

theorem digest_safe (k : PK) (m : Bytes) : SafeP (fun _ => True) (digest (fun y => query (.ora (.h y))) k m) := by
  unfold digest
  refine safeP_bind (safeP_query (q := .ora (.h k.encode)) ?_) fun o _ =>
    safeP_bind (safeP_query (q := .ora (.h (take 64 o ++ m))) ?_) fun _ _ => safeP_pure trivial
  · simp only [SafeQ, Risky, encode_len]; omega
  · simp only [SafeQ, Risky, List.length_append, take_len]; omega

theorem serve_spend_safe (d : Duty G) (keep : OutputShares) (key : KeyInfo) (A : Mat) (m : Bytes) (H : Here G) :
    SafeR (fun _ H' => H' = H) (serve d keep (.spend key A m)) H := by
  simp only [serve]
  exact safeR_lift (digest_safe _ m) fun _ _ => rfl

theorem online_safe (K : Kem) (d : Duty G) (keep : OutputShares) (pool : ReadyBatch) (data : Bytes) (H : Here G)
    (hold : H.l.party ∈ H.l.task.parties) (hts : ∀ rid ts msg, decodeParts data = some [rid, ts, msg] → ts.tail ≠ []) :
    SafeR (fun _ _ => False) (onlineRun K d keep pool data) H := by
  unfold onlineRun
  refine safeR_bind (safeR_get_eq H) fun a H₁ hh => ?_
  obtain ⟨ha, hH₁⟩ := hh
  subst ha hH₁
  split
  · next rid ts msg hdec =>
    refine safeR_bind (safeR_lift_eq (safeP_need _ _) _) fun _ H₂ hh => ?_
    obtain ⟨-, hH₂⟩ := hh
    subst hH₂
    refine safeR_bind (safeR_lift_eq (safeP_map' (safeP_query (safeQ_hash _)) _) _) fun dg H₃ hh => ?_
    obtain ⟨-, hH₃⟩ := hh
    subst hH₃
    refine safeR_bind (safeR_set (P := fun _ H' => H' = _) rfl) fun _ H₄ hh => ?_
    subst hh
    obtain ⟨K', hK'⟩ : ∃ K' : (Ask.spend pool.key pool.A msg).Ans → Broadcast G → (Party G → Vals) → PostCommit G Bool,
        signingHere H₃.l.task H₃.l.party pool (ts.tail.map (·.val)) msg =
          .ask (.spend pool.key pool.A msg) (fun mu => .send { echo := H₃.l.task.parties } (K' mu)) := ⟨_, rfl⟩
    rw [hK']
    simp only [late, lateP]
    refine safeR_bind (serve_spend_safe d keep _ _ _ _) fun mu H₅ hh => ?_
    subst hh
    refine safeR_bind (send_safeR _ _ _ _ _ (sendHead_safe _ _ _ _ _ _ ?_)) fun _ _ f => f.elim
    intro hc
    have htr : ts.tail.length ≠ 0 := fun h => hts rid ts msg hdec (List.eq_nil_of_length_eq_zero h)
    obtain ⟨fd, hfd, hl⟩ := List.any_eq_true.1 hc
    have hfs : ({ H₃.l with runBelow := .inr 0, digest := dg, start := H₃.l.n, attempts := ts.tail.length, live := 0 } : Link G).fields =
        [.echo "sign" H₃.l.task.partyList H₃.l.task.partyList] := by
      simp only [Link.fields, htr, if_false, Nat.sub_self]
      rfl
    have hfd' : fd ∈ [Field.echo "sign" H₃.l.task.partyList H₃.l.task.partyList] := hfs ▸ hfd
    rw [List.mem_singleton] at hfd'
    subst hfd'
    have hs : H₃.l.party ∈ H₃.l.task.partyList := by simpa [Task.partyList] using hold
    simp only [lastField, decide_eq_true_eq] at hl
    exact absurd hs hl.1
  · exact safeR_halt _

theorem online_points (K : Kem) (d : Duty G) (keep : OutputShares) (pool : ReadyBatch) (data : Bytes) (H : Here G)
    (hold : H.l.party ∈ H.l.task.parties) (hts : ∀ rid ts msg, decodeParts data = some [rid, ts, msg] → ts.tail ≠ [])
    (L : Line) (hL : L.past = []) (pts : List Point) :
    PointsIn X (((onlineRun K d keep pool data).run H).run) L pts :=
  (online_safe K d keep pool data H hold hts).pointsIn X L hL pts

theorem online_points_of (K : Kem) (d : Duty G) (keep : OutputShares) (pool : ReadyBatch) {s : OnState G} {data : Bytes} {ts : List ℕ}
    {msg : Bytes} (H : Here G) (hW : OnlineOk s H pool data ts msg) (hold : H.l.party ∈ H.l.task.parties) (L : Line)
    (hL : L.past = []) (pts : List Point) : PointsIn X (((onlineRun K d keep pool data).run H).run) L pts := by
  refine online_points X K d keep pool data H hold (fun rid ts₂ msg₂ h => ?_) L hL pts
  obtain ⟨rid', ts', hd, -, -, hts, hne, -⟩ := hW
  rw [hd] at h
  simp only [Option.some.injEq, List.cons.injEq, and_true] at h
  obtain ⟨-, rfl, -⟩ := h
  intro hn
  rw [hn] at hts
  exact hne (by simpa using hts)
end Refine.MoulinMajorityFull
