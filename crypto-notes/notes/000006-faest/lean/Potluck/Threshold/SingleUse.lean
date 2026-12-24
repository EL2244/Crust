import Potluck.Spec.SingleUse
import Potluck.Threshold.Exec
/-! Two complete requests of a session share an honest signer, whose record gives them one digest. -/
namespace Faest
open Prog hiding pure bind
open Group
namespace Thr.Once
variable {G : Group} {S S' : Sig} {α β : Type}

theorem always_of_all {P : α → Prop} {p : Prog S α} (h : All P p) : p.Always P := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact fun r => ih r (h r)

theorem all_then {P : β → Prop} {p : Prog S α} {f : α → Prog S β} (h : ∀ a, All P (f a)) : All P (p.bind f) :=
  all_bind.2 (all_of_forall h _)

theorem all_lift {P : α → Prop} {p : Prog S α} (g : (q : S.Q) → Prog S' (S.R q)) (h : All P p) : All P (p.lift g) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => rw [lift_query]; exact all_then fun r => ih r (h r)

theorem length_le [DecidableEq α] {l l' : List α} (hn : l.Nodup) (h : ∀ a ∈ l, a ∈ l') : l.length ≤ l'.length := by
  have := lsum_le_of_subset hn h (f := fun _ => 1) fun _ _ => by decide
  rw [lsum_const, lsum_const, Rat.mul_one, Rat.mul_one] at this
  exact Rat.natCast_le_natCast.1 this

/-- Two large subsets of `u` meet outside `bad`. -/
theorem meet [DecidableEq α] {a b u bad : List α} (ha : a.Nodup) (hb : b.Nodup) (hau : ∀ i ∈ a, i ∈ u) (hbu : ∀ i ∈ b, i ∈ u)
    (h : u.length + bad.length < a.length + b.length) : ∃ i ∈ a, i ∈ b ∧ i ∉ bad := by
  refine Classical.byContradiction fun no => ?_
  have h1 := length_le (hb.filter (· ∈ a)) (l' := bad) (by grind)
  have h2 := length_le (l := a ++ b.filter fun i => !decide (i ∈ a)) (l' := u)
    (List.nodup_append.2 ⟨ha, hb.filter _, by grind⟩) (by grind)
  have h3 := (List.filter_append_perm (fun i => decide (i ∈ a)) b).length_eq
  simp only [List.length_append] at h2 h3
  omega

/-- `D` relates a message to the digests that the hash may give it. -/
structure Inv (D : Bits → G.C.Mu → Prop) (corrupt : List G.Party) (votes : List (Vote G)) : Prop where
  few : corrupt.length ≤ G.f
  valid : ∀ v ∈ votes, G.isQuorum v.req.sid v.req.Q = true ∧ D v.msg v.req.mu
  record : G.records = true → ∀ v ∈ votes, ∀ w ∈ votes, v.req.sid = w.req.sid → v.party = w.party → v.req.mu = w.req.mu

variable {D : Bits → G.C.Mu → Prop}

theorem Inv.vote {c votes} (h : Inv D c votes) {sid i Q mu msg} (hq : G.isQuorum sid Q = true) (hd : D msg mu)
    (hr : ¬(G.records && votes.any fun v => v.req.sid = sid ∧ v.party = i ∧ v.req.mu ≠ mu) = true) :
    Inv D c (⟨⟨sid, Q, mu⟩, i, msg⟩ :: votes) := by
  refine ⟨h.few, List.forall_mem_cons.2 ⟨⟨hq, hd⟩, h.valid⟩, fun e v hv w hw => ?_⟩
  have hr : ∀ v ∈ votes, v.req.sid = sid → v.party = i → v.req.mu = mu := by simpa [e] using hr
  rcases List.mem_cons.1 hv with rfl | hv <;> rcases List.mem_cons.1 hw with rfl | hw
  · exact fun _ _ => rfl
  · exact fun a b => (hr w hw a.symm b.symm).symm
  · exact hr v hv
  · exact h.record e v hv w hw

theorem inv_step (g : (q : G.C.O.Q) → Prog S (G.C.O.R q)) {k pk share keys} (hD : ∀ msg, All (D msg) ((G.C.digest pk msg).lift g))
    (q : Call G) (s : State G) (h : Inv D s.corrupt s.votes) :
    All (fun r => Inv D r.2.corrupt r.2.votes) ((G.oracles k pk share keys q s).lift g) := by
  cases q with
  | corrupt i =>
    refine all_lift g ?_
    simp only [oracles]
    split
    · exact h
    · next hi => exact ⟨Nat.lt_of_not_le fun e => hi (.inr e), h.valid, h.record⟩
  | round1 sid i Q msg =>
    simp only [oracles, bind_eq, pure_eq]
    split
    · exact h
    split
    · exact h
    next hq =>
    rw [lift_bind]
    refine (hD msg).bind fun mu hd => all_lift g ?_
    split
    · exact h
    next hr => exact all_then fun _ => all_pure.2 (h.vote (Classical.byContradiction fun e => hq (.inr (.inr e))) hd hr)
  | _ =>
    refine all_lift g ?_
    simp only [oracles, bind_eq, pure_eq]
    repeat' first
      | with_reducible exact all_pure.2 h
      | (with_reducible refine all_then fun _ => ?_)
      | split

theorem inv_play (g : (q : G.C.O.Q) → Prog S (G.C.O.R q)) (D : PK G.C.P → Bits → G.C.Mu → Prop)
    (hD : ∀ pk msg, All (D pk msg) ((G.C.digest pk msg).lift g)) (A : G.Forger) :
    All (fun r => Inv (D r.1) r.2.2.corrupt r.2.2.votes) ((G.play A).lift g) := by
  simp only [play, bind_eq, pure_eq, lift_bind, lift_pure, lift_simulate]
  refine all_then fun kp => all_then fun share => all_then fun keys => all_bind.2 ?_
  exact all_simulate (I := fun s : State G => Inv (D kp.2) s.corrupt s.votes) (inv_step g (hD kp.2)) _
    ⟨Nat.zero_le _, nofun, fun _ => nofun⟩

theorem inv_paths (A : G.Forger) : All (fun r => Inv (fun _ _ => True) r.2.2.corrupt r.2.2.votes) (G.play A) := by
  have := inv_play ask (fun _ _ _ => True) (fun _ _ => all_of_forall (fun _ => trivial) _) A
  rwa [lift_id] at this

theorem quorum_iff {sid : Sid G} {Q} : G.isQuorum sid Q = true ↔ G.t ≤ (G.members Q).length ∧ ∀ i ∈ G.members Q, i ∈ sid.signers := by
  simp [isQuorum]

theorem mem_complete {c} {votes : List (Vote G)} {r} : r ∈ G.complete c votes ↔
    (∃ v ∈ votes, v.req = r) ∧ ∀ i ∈ G.members r.Q, i ∈ c ∨ ∃ v ∈ votes, v.req = r ∧ v.party = i := by
  simp [complete]

theorem Inv.singleUse (hf : G.f < G.t) {s : State G} (h : Inv D s.corrupt s.votes) {what : Vote G → β}
    (hw : ∀ v ∈ s.votes, ∀ w ∈ s.votes, what v = what w → v.req.mu = w.req.mu) (hc : ∀ sid, G.Coordinated what s sid) :
    G.singleUse s = true := by
  refine decide_eq_true fun r hr r' hr' e => ?_
  obtain ⟨⟨v, hv, rfl⟩, cv⟩ := mem_complete.1 hr
  obtain ⟨⟨w, hw', rfl⟩, cw⟩ := mem_complete.1 hr'
  have fv : v ∈ s.votes.filter (·.req.sid = w.req.sid) := List.mem_filter.2 ⟨hv, decide_eq_true e⟩
  have fw : w ∈ s.votes.filter (·.req.sid = w.req.sid) := List.mem_filter.2 ⟨hw', decide_eq_true rfl⟩
  rcases hc w.req.sid with ha | ⟨rec, hq⟩
  · exact hw v hv w hw' (ha v fv w fw)
  have qv := quorum_iff.1 (h.valid v hv).1
  have qw := quorum_iff.1 (h.valid w hw').1
  have nd (Q) : (G.members Q).Nodup := (List.nodup_finRange _).filter _
  have few := h.few
  obtain ⟨i, iv, iw, hi⟩ : ∃ i ∈ G.members v.req.Q, i ∈ G.members w.req.Q ∧ i ∉ s.corrupt := by
    rcases hq with hb | hb
    · rw [hb v fv w fw]
      exact meet (nd _) (nd _) (fun _ => id) (fun _ => id) (by omega)
    · have := hb v fv
      have := hb w fw
      exact meet (nd _) (nd _) (e ▸ qv.2) qw.2 (by omega)
  obtain ⟨a, ha, ra, pa⟩ := (cv i iv).resolve_left hi
  obtain ⟨b, hb, rb, pb⟩ := (cw i iw).resolve_left hi
  have := h.record rec a ha b hb
  rw [ra, rb] at this
  exact this e (pa.trans pb.symm)

end Thr.Once
open Thr.Once

theorem singleUseDigests : SingleUseDigests := fun _ A hf =>
  Thr.Once.always_of_all ((inv_paths A).mono fun _ h => h.singleUse hf fun _ _ _ _ => id)

theorem singleUseMessages : SingleUseMessages := fun G A H hf =>
  Thr.Once.always_of_all ((inv_play (fun q => .pure (H q)) (fun pk msg mu => mu = Thr.val H (G.C.digest pk msg)) (fun _ _ => rfl) A).mono
    fun _ h => h.singleUse hf fun v hv w hw (e : v.msg = w.msg) => by rw [(h.valid v hv).2, (h.valid w hw).2, e])

theorem singleUseExact : SingleUseExact := fun _ A hf rec =>
  Thr.Once.always_of_all ((inv_paths A).mono fun _ h ht => h.singleUse hf (what := (·.req.mu)) (fun _ _ _ _ => id) fun sid =>
    .inr ⟨rec, .inr fun v hm => by
      obtain ⟨hv, e⟩ := List.mem_filter.1 hm
      obtain rfl := of_decide_eq_true e
      have := (quorum_iff.1 (h.valid v hv).1).1
      have := ht v hv
      omega⟩)

end Faest
