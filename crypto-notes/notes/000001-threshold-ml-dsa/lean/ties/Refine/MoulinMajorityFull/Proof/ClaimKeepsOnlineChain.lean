import Refine.MoulinMajorityFull.Proof.ClaimKeepsOnlineStartTie
import Refine.MoulinMajorityFull.Proof.JoinShort
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type} {X : Tables} {pq : QParts B W}

theorem chainTied_online (hG : G.Ok) (K : Kem) (rs : List (ℕ × Bytes × Bytes)) (os : OnState G) (r : RunOf G) (hk5 : r.kind = 5)
    (dL : Duty G) (keep : OutputShares) (pool : ReadyBatch) (o : Bytes) (H : Here G) (hto : H.l.task.Ok)
    (htries : ∀ rid ts msg, decodeParts o = some [rid, ts, msg] → ts.tail ≠ [] ∧ ts.tail.length ≤ 32)
    (rb' : B) (ts m : Bytes) (wv : W) (c' : Chain (DutyQ B W)) (hdut : c'.duty = .online rb' ts m wv)
    (R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → Last Bool × Here G → Prop)
    (hR' : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (hRv : ∀ o L b, R (.Ok o) L b → ∃ l, o = .online l ∧ onlineView b.1 = .online l)
    (hmeets : ∀ past h, ShortPast (Line.start past (some h)) →
      Meets X id endKindQ (pq.run X (.online rb' ts m wv) (Line.start past (some h))) ((onlineRun K dL keep pool o).run H)
        (Line.start past (some h)) R)
    (p' : Paused G (Last Bool)) (hat : ChainAt X ((onlineRun K dL keep pool o).run H) c' p')
    (hM : MirrorL K os r.c p' keep (serve dL keep) onlineFin pure)
    (hrisky : ∀ z ∈ pointsAsked X ((onlineRun K dL keep pool o).run H).run (Line.start c'.tape none), Risky z → ¬ Bad X z)
    (hplan : RoundPlanAll X onlineView dL H.l.task r p'.prog) (hAt : r.At H.l.task p'.H) (hlist : r.ListedAll rs H.l.task)
    (hsp : ShortPast (Line.start c'.tape none)) (hnh : ¬ Linking.Helper p'.H.l.task p'.H.l.party) :
    ChainTied pq K X rs os r c' := by
  refine ⟨Last Bool, (onlineRun K dL keep pool o).run H, p', R, onlineView, dL, H.l.task, hR', ?_, hat, ?_, fun hh => absurd hh hnh,
    hrisky, ?_, ?_, hplan, hAt, ?_, hlist, hsp, ?_, fun hk => by omega⟩
  · intro past h hsp'; rw [hdut]; exact hmeets past h hsp'
  · exact .of_joined hnh (.inr ⟨Bool, keep, onlineFin, pure, hM, Seamed.online_ends keep⟩)
  · exact noSpent_onlineRun K dL H keep pool o
  · exact short_online (K := K) hG dL hto keep pool htries
  · intro hk; rw [hk5] at hk; omega
  · intro o L b hRo; obtain ⟨l, rfl, hv⟩ := hRv o L b hRo; exact hv
theorem online_roundPlan (hG : G.Ok) (K : Kem) (dL : Duty G) (keep : OutputShares) (pool : ReadyBatch) (o : Bytes) (H : Here G)
    {S : Finset (Party G)} {key : KeyInfo} {n : ℕ} (ht : (Task.batch S key n : MoulinMajority.Task G).Ok) (r : RunOf G) (hj : r.party ∈ S)
    (hk : r.kind = 5) (hf : r.round = 1) (task : H.l.task = .batch S key n) (seat : H.l.party = r.party) (bare : H.bare = false)
    (low : 3 ≤ H.l.n) (rid ts' msg : Bytes) (hdec : decodeParts o = some [rid, ts', msg])
    (hr : rid = H.l.sid ∧ ts' = counted (ts'.tail.map (·.val))) (hrt : r.attempts = ts'.tail.length)
    (hts : ts'.tail.map (·.val) ≠ [] ∧ (ts'.tail.map (·.val)).Nodup) {L : Line} {m : Option Bytes}
    {k : Cont G (Last Bool)} {l' : Line} (e : next X (Run.prog (onlineRun K dL keep pool o) H) L = .wait m k l') :
    RoundPlan X onlineView dL (.batch S key n) r k := by
  rw [online_local X K dL keep pool o H L rid ts' msg hdec hr] at e
  exact online_plan K X dL hG ht hj hk hf keep pool msg (H := { H with l := onlineLink H.l 0 _ ts'.tail.length }) task seat bare rfl low
    ⟨by simp [onlineLink], by rw [hrt]; simp⟩ rfl hts e

theorem online_at {β γ : Type} {K : Kem} {os : OnState G} {c : ℕ} {p' : Paused G β} {keep : OutputShares}
    {serve : (x : Ask) → Run G x.Ans} {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β}
    (hM : MirrorL K os c p' keep serve fin rest) {lw : Link G} (hlink : os.1.1.links[c]? = some lw) (t : MoulinMajority.Task G) (r : RunOf G)
    (hlt : lw.task = t) (hls : lw.party = r.party) (hk : r.kind = 5) : r.At t p'.H := by
  obtain ⟨l, e, a, kf, lock, hl, hS, -⟩ := hM
  rw [hlink] at hl
  obtain rfl := Option.some_inj.mp hl
  exact ⟨hS.t.symm.trans hlt, hS.party.symm.trans hls, fun h => absurd hk h⟩

theorem EndedL.tOk {s : OnState G} {c : ℕ} {H : Here G} {keep : OutputShares} {x : Option ReadyBatch} (hE : EndedL s c H keep x) :
    H.l.task.Ok := by
  obtain ⟨l, e, a, -, hS, -, -, -, -, -, -, -, hok, -⟩ := hE
  rw [← hS.t]; exact hok
theorem EndedL.k0 {s : OnState G} {c : ℕ} {H : Here G} {keep : OutputShares} {x : Option ReadyBatch} (hE : EndedL s c H keep x) :
    H.l.task.slots = 0 := by
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk⟩ := hE
  exact hk
theorem size_of_k0 {S : Finset (Party G)} {key : KeyInfo} {Kn : Size} (ht : (Task.batch S key Kn : MoulinMajority.Task G).Ok) (hk : Kn.slots = 0) :
    Kn = { attempts := Kn.attempts } := by
  obtain ⟨K, k, w⟩ := Kn
  simp only at hk
  subst hk
  rcases ht.2.2.2.2.2.2 with ⟨-, hw⟩ | ⟨h2, -⟩
  · subst hw; rfl
  · omega
theorem attempts_short {pool : ReadyBatch} {ts : Bytes} {tsL : List ℕ} (hT : AttemptsOk pool ts tsL)
    (him : ∀ τ, 32 ≤ τ → pool.image τ = none) {o rid m : Bytes} (h2 : decodeParts o = some [rid, ts, m]) :
    ∀ rid' ts' msg', decodeParts o = some [rid', ts', msg'] → ts'.tail ≠ [] ∧ ts'.tail.length ≤ 32 := by
  intro rid' ts' msg' h'
  rw [h2] at h'
  obtain ⟨-, rfl, -⟩ : rid = rid' ∧ ts = ts' ∧ m = msg' := by simpa using h'
  obtain ⟨-, hL, hne, hpw, hin⟩ := hT
  have hlt : ∀ τ ∈ tsL, τ < 32 := fun τ hτ => by
    by_contra hc; exact hin τ hτ (him τ (by omega))
  refine ⟨fun e => hne (by rw [hL, e]; rfl), ?_⟩
  have := length_le_of_rising32 hpw hlt
  rw [hL, List.length_map] at this
  exact this
end Refine.MoulinMajorityFull
