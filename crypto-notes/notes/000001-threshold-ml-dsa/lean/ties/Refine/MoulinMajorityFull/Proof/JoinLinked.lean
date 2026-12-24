import Refine.MoulinMajorityFull.Proof.JoinLinkedSeam
import Refine.MoulinMajorityFull.Proof.JoinLinkedStores
import Refine.MoulinMajorityFull.Proof.JoinLinkedTidy
import Refine.MoulinMajorityFull.Proof.JoinPlan
import Refine.MoulinMajorityFull.Proof.JoinPointsReply
import Refine.MoulinMajorityFull.Proof.JoinSettleEarly
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables) (ch : Pick)

omit X ch in
theorem Agree.lift {k : Kit G} {out out' : β → Option Bytes} {tries h M M' D D' g e} (a : Agree k out tries h M D g e)
    (ho : ∀ v, (out' v).getD [] = (out v).getD []) (hM : ∀ p, M (joined g.2.1) p → M' (joined g.2.1) p)
    (hD : ∀ v H, D (joined g.2.1) v H → D' (joined g.2.1) v H) : Agree k out' tries h M' D' g e := by
  rcases e with ⟨(_ | _ | _ | _ | _) | ⟨v, H⟩, l⟩ | ⟨m, k', l⟩ | _ | _ <;> try exact a
  · exact ⟨ho v ▸ a.1, hD _ _ a.2⟩
  · exact ⟨a.1, let ⟨p, u, v, w⟩ := a.2; ⟨p, u, hM p v, w⟩⟩

theorem coreBare_init {s : OnState G} (h : s.1.2.2 = GameState.init) : CoreBare s := by
  unfold CoreBare; rw [h]; exact ⟨⟨rfl, nofun⟩, nofun⟩
theorem coreBare_wire {s : OnState G} (h : CoreBare s) (x : ByteMove G) (f : Feed) :
    CoreBare (joined (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1) := ⟨Cored.wire_bare x _ _ f h.1, Cored.wire_tidy x _ _ f h.2⟩
theorem wire_recs (s : OnState G) (x : ByteMove G) (f : Feed) : ∃ new,
    (wireAt k X ch x s.1.1 (s.1.2.2, s.2) f).2.1.2.1.2.stored = new ++ s.1.2.2.2.stored ∧ (¬ LateReply s x → new = []) := by
  obtain ⟨new, e, -⟩ := Cored.wire_more (k := k) (X := X) (ch := ch) x s.1.1 (s.1.2.2, s.2) f
  exact ⟨new, e, fun h => List.append_left_eq_self.1 (e.symm.trans (Cored.wire_same s x f h))⟩
theorem share_grows {z z' : State G} {new} (e : z'.stored = new ++ z.stored) {t j v} (h : z.share t j = some v)
    (fresh : ∀ y ∈ new, ∀ y' ∈ z.stored, y.1 = j → y'.1 = j → y.2.1 ≠ y'.2.1) : z'.share t j = some v := by
  have key (key : KeyInfo) (h : (z.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) = some v) :
      (z'.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) = some v := by
    obtain ⟨y', hy, -⟩ := Option.map_eq_some_iff.1 h
    have m := List.find?_some hy
    simp only [decide_eq_true_eq] at m
    rw [e, List.find?_append, List.find?_eq_none.2 fun y hy' u => ?_, Option.none_or, h]
    simp only [decide_eq_true_eq] at u
    exact fresh y hy' y' (List.mem_of_find?_eq_some hy) u.1 m.1 (u.2.trans m.2.symm)
  cases t <;> simp only [State.share] at h ⊢
  · exact h
  all_goals split at h <;> rename_i c <;> simp only [c, if_true, if_false] <;> first | exact key _ h | exact h

theorem key_seam (K : Kem) (d : Duty G) (ρ : ℕ) : Seam K keyView d (.keygen ρ) 0 (keyRest K d) := Seamed.key_seam K d ρ
theorem batch_seam (K : Kem) (d : Duty G) (S key) (n : ℕ) : Seam K poolView d (.batch S key n) d.share (batchRestK K d key) :=
  Seamed.batch_seam K d S key n
theorem reshare_seam (K : Kem) (d : Duty G) (S key ρ) : Seam K keyView d (.reshare S key ρ) d.share (reshareRest K d key ρ) := Seamed.reshare_seam K d S key ρ

variable {view : β → Ending} {d : Duty G} {s : OnState G} {c : ℕ} {p : Paused G β}
theorem Joined.link {K : Kem} (h : Joined K view d s c p) : ∃ l, s.1.1.links[c]? = some l ∧ Same l p.H.l ∧ l.isOpen = true := by
  rcases h with ⟨_, _, ⟨l, _, _, _, _, a, b, m⟩, -⟩ | ⟨_, _, _, _, ⟨l, _, _, _, _, a, b, m⟩, -⟩
  exacts [⟨l, a, b, m.2.2.2.2.2.2.2.2.2.2.1⟩, ⟨l, a, b, m.2.2.2.2.2.2.2.2.1⟩]
theorem Joined.frame {K : Kem} (h : Joined K view d s c p) {s' : OnState G}
    (hE : ∀ rest, MirrorE K s c p rest → MirrorE K s' c p rest)
    (hL : ∀ (γ : Type) keep serve (fin : γ → PostCommit G (Option ReadyBatch)) rest, MirrorL K s c p keep serve fin rest →
      MirrorL K s' c p keep serve fin rest)
    (hs : ∀ v, s.1.2.2.2.share p.H.l.task p.H.l.party = some v → s'.1.2.2.2.share p.H.l.task p.H.l.party = some v) :
    Joined K view d s' c p :=
  h.imp (fun ⟨r, v, m, e, x⟩ => ⟨r, v, hE r m, hs v e, x⟩) fun ⟨γ, keep, fin, r, m, x⟩ => ⟨γ, keep, fin, r, hL _ _ _ _ _ m, x⟩
variable (hX : Fits k X) (hL : Joined k.K view d s c p) (h0 : CoreBare s) (common private' : Bytes) (n : ℕ) (h : Host) (f : Feed)
  (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3) (hcalls : h.calls + 4 < 2 ^ 64)
include hX hL h0 hH hfeed hcalls
theorem Joined.fine (hk0 : p.H.l.task.slots = 0) :
    Fine X c p common private' n h (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f) := by
  rcases hL with ⟨_, _, m, e, -, _, x, y⟩ | ⟨_, _, _, _, m, y⟩
  · exact reply_early_fine k X ch hX m x (by rw [e]; rfl) _ (fun u => (y u).1) common private' n h f hH hfeed hcalls h0.1 hk0
  · exact reply_late_fine k X ch hX m _ y.1 common private' n h f hH hk0
theorem Joined.reply (a : Option (Option Bytes)) (hk0 : p.H.l.task.slots = 0) :
    Agree k (outOf view) p.H.l.task.attempts h (fun s' p' => Joined k.K view d s' c p') (ReadyAt view c)
      (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f)
      (next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩) := by
  have ready {γ : Type} {fin : γ → PostCommit G (Option ReadyBatch)} {rest keep s' v H'} (y : EndsBy view keep fin rest)
      (e : EndsAt fin rest c keep s' v H') : ReadyAt view c s' v H' := fun z kp hz => by
    obtain ⟨e0, Hb, a, b⟩ := e
    obtain ⟨rfl, rfl, w, u, t⟩ := y.2 _ _ _ _ z kp a hz
    exact b w _ u t
  have hF := (Joined.fine k X ch hX hL h0 common private' n h f hH hfeed hcalls hk0).2
  rcases hL with ⟨rest, share, m, e, q, tail, x, y⟩ | ⟨_, keep, _, _, m, y⟩
  · refine (reply_early' k X ch hX m x (by rw [e]; rfl) _ (fun u => (y u).1) common private' n h a f hH hfeed hcalls h0.1).lift (fun _ => rfl)
      (fun p' m' => m'.imp (fun m' => ⟨rest, share, m', ?_⟩) fun ⟨keep, m'⟩ => ⟨_, keep, _, _, m', y keep⟩) fun _ _ ⟨_, u⟩ => ready (y _) u
    obtain ⟨l, _, _, _, _, hl, hS, r⟩ := m'
    obtain ⟨e1, e2, -⟩ := hF l hl r.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨new, u, v⟩ := wire_recs k X ch s (.reply c common private') f
    obtain ⟨l₀, _, _, _, _, hl₀, -, -, at', -⟩ := m
    rw [← hS.t, ← hS.party, e1, e2]
    refine ⟨share_grows u e (by rw [v fun ⟨_, _, a, b⟩ => by rw [hl₀] at a; cases a; rw [at'] at b; cases b]; nofun), q, tail, x, y⟩
  · exact (reply_late' k X ch hX m _ y.1 common private' n h a f hH hfeed hcalls).lift (fun _ => rfl)
      (fun _ m' => .inr ⟨_, keep, _, _, m', y⟩) fun _ _ u => ready y u
omit h0 hcalls in
theorem Joined.points (a : Option (Option Bytes)) : PointsIn X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩
    (wireAtT k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2 := by
  rcases hL with ⟨_, _, m, -, q, -⟩ | ⟨_, _, _, _, m, y⟩
  · exact reply_early_points_all X k ch hX m common private' n h a f hH hfeed fun e H l u => (q X e H l u).1
  · exact reply_late_points X k ch hX m _ y.1 common private' n h a f hH
omit hX hH hfeed hcalls in
theorem Joined.stores (a : Option (Option Bytes)) :
    Filed X d s (joined (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1) c p common h
      (next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩) := by
  rcases hL with ⟨_, _, m, -, q, -⟩ | ⟨_, _, _, _, m, y⟩
  exacts [Filing.early_filed common private' n h f a m q, Filing.late_filed common private' n h f a m y.1 h0.2]
end Refine.MoulinMajorityFull
