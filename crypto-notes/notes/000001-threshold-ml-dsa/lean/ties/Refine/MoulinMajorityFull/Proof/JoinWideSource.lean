import Refine.MoulinMajorityFull.Proof.JoinLinkedSpec
import Refine.MoulinMajorityFull.Proof.JoinPlanSettle
import Refine.MoulinMajorityFull.Proof.JoinPointsLate
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlyHelp
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (k : Kit G) (X : Tables) (ch : Pick)

def Host.sourcePoint (h : Host) : Point :=
  .inr (.g (label "source") (encode [List.ofFn (h.tape 0), h.hedge, le 8 (h.aim 3).calls]))
omit k ch in
theorem lTests_pass (common private' : Bytes) (κ : Here G → Cut G → Finset (Party G) → Run G γ) (H : Here G) (L : Line)
    (hL : L.past = []) (ends : ∀ x y, cutAt H.bare H.l common private' = some x → x.listed H.l.party = some y →
      ∃ e, exec X (H.entry H.l.last y.1).run L = (.ok (.ok e), L))
    (hn : ∀ l', next X (Run.prog (lTests common private' κ) H) L ≠ .done (.error .fail) l') :
    ∃ x, cutAt H.bare H.l common private' = some x ∧
      ∀ y, x.listed H.l.party = some y → ∃ L₁, exec X (H.entry H.l.last y.1).run L = (.ok (.ok y.2), L₁) := by
  unfold lTests at hn
  rcases hc : cutAt H.bare H.l common private' with _ | x
  · refine absurd (endsR_bind_ok (endsR_get H L) ?_).2 (hn L)
    simp only [hc]; exact endsR_lift_err (endsP_halt _ _)
  refine ⟨x, rfl, fun y hy => ?_⟩
  obtain ⟨e, he⟩ := ends x y hc hy
  by_cases same : y.2 = e
  · exact ⟨L, same ▸ he⟩
  refine absurd (endsR_bind_ok (endsR_get H L) ?_).2 (hn L)
  simp only [hc, hy]
  refine endsR_bind_ok (endsR_lift ⟨he, next_of_exec X _ L _ _ hL he⟩) (endsR_bind_err (endsR_lift_err ?_))
  have := endsP_need (X := X) (y.2 = e) .fail L
  rwa [if_neg same] at this
theorem wide_source {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
    (hM : MirrorE k.K s c p rest) (common private' : Bytes) (n : ℕ) (h : Host) (a : Option (Option Bytes)) (f : Feed)
    (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3) (hwd : p.H.l.n = 22 ∧ isMake p.H.l.task = true)
    (hn : ∀ l', next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩ ≠ .done (.error .fail) l') :
    h.sourcePoint ∈ (wireAtT k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2 := by
  obtain ⟨l, e, ar, kf, lock, hl, hS, hSec, hat, ha, hEI, hwait, hEarly, hlock, hblind, hNP, hOk, hopen, htries, hbare,
    hseedlen, hseatIn, hkemT⟩ := hM
  rw [paused_reply_early k p kf lock rest hEarly common private' n, take_eq, LawfulMonad.bind_assoc, lTests_bind] at hn
  have hd := ok_disjoint l.task hOk
  have hentA : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task → Msg.Alike k X ch
      { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } } (s.1.2.2, s.2) f ⟨[], some h, [], none, a, false⟩
      (l.entry l.last fd) (p.H.entry l.last fd) := by
    intro fd hfd hse
    refine Msg.alike_entry l p.H fd hS (fun j => (hSec.sent j).1) hSec.seeds (fun h1 j hj => hSec.runs (by omega) j hj) ?_ l.last
    intro by' hb hn c hc
    subst hb
    have hr := Msg.octets_late l by' hfd hn
    exact hSec.audited (by rw [hr] at hse; simpa [Field.senders, Finset.mem_sort] using hse) c hc
  have hcx : ∀ x, cutAt p.H.bare p.H.l common private' = some x → l.cut common private' = some x := by
    intro x hc; rw [hbare, cutAt_false, ← cut_eq hS] at hc; exact hc
  obtain ⟨x, hcut, hT2⟩ := lTests_pass X common private' _ p.H _ rfl (fun x y hc hy => by
    have hy' : x.listed l.party = some y := by rw [hS.party]; exact hy
    obtain ⟨e', -, he2⟩ := hentA y.1 (listed_sends (hcx x hc) hy').1 (listed_sends (hcx x hc) hy').2
    exact ⟨e', hS.last ▸ he2⟩) hn
  have hx := hcx x hcut
  rw [wireAtT_reply k X ch c common private' s.1.1 _ f l hl]
  have hentW := wire_hent X k ch l p.H hS c common private' x hx s.1.1 (s.1.2.2, s.2) f _ hentA hT2
  have hk := cut_keys_early l p.H s.2.1 hSec hd htries common private' x hx
  have hn0 : l.n ≠ 0 := by rw [hS.n, hwd.1]; omega
  have hmk : (l.task matches .keygen _) = true := by
    have := hwd.2; rw [← hS.t] at this; unfold isMake at this; split at this <;> simp_all
  obtain ⟨v, u, hf⟩ : ∃ v u, f.u = v :: u := by
    rcases hfu : f.u with _ | ⟨v, u⟩
    · rw [hfu] at hfeed; simp at hfeed
    · exact ⟨v, u, rfl⟩
  have hv : v = h.tape 0 := by
    have := hH.reads 0 (by rw [hf]; simp); rw [hf] at this; simpa using this
  have hL1at : (linkW X l x common s.1.1 s.2.1).runBelow = .inl e := (linkW_n X l x common s.1.1 s.2.1).2.1.trans hat
  have hL1n : (linkW X l x common s.1.1 s.2.1).n = 23 := by
    rw [(linkW_n X l x common s.1.1 s.2.1).1, hS.n, hwd.1]
  have hL1t : (linkW X l x common s.1.1 s.2.1).task = l.task := (linkW_n X l x common s.1.1 s.2.1).2.2
  have hsafe : safeW k X l x common s.2.1 s.2.2 = s.2.1 := by simp [safeW, hn0]
  obtain ⟨rst, hst⟩ := step_pts k X ch (linkW X l x common s.1.1 s.2.1) (commonW X l x common s.1.1 s.2.1)
    ⟨fun _ => none, (linkW X l x common s.1.1 s.2.1).received x, ((x.ps.filter (tagFails X l p.H x)).map (·.1.2)).toFinset⟩
    e hL1at { s.1.1 with links := s.1.1.links.set c { l with isOpen := false } }
    (s.1.2.2, safeW k X l x common s.2.1 s.2.2, s.2.2) f
  refine reply_step_sub k X ch l p.H c common private' s.1.1 (s.1.2.2, s.2) f hopen x hx hentW hk
    (fun h0 => hn0 h0.1) ?_
  rw [hst, hL1n, hL1t]
  simp only [show ¬ ((23 : ℕ) = 1) from by decide, show ¬ ((23 : ℕ) = 2) from by decide, if_false, List.nil_append,
    List.mem_append]
  left
  rw [safe_wide_pts k X ch _ f v u hf, hsafe]
  split_ifs with hc2
  · refine List.mem_cons.2 (.inl ?_)
    unfold Host.sourcePoint sourcePt
    rw [hv, h.le_aim, show s.2.1.hedge.1 = h.hedge from hH.hedge.1,
      show s.2.1.hedge.2 = upTo 3 h.calls from hH.hedge.2 hfeed]
  · exact absurd ⟨trivial, hmk⟩ hc2

structure EnteredAt (f : Fault) (r : RunOf G) (h : Host) : Prop where
  (sound : h.sound = true) (lasts : 0 < h.lasts ↔ f.fails = false) (confirms : h.fault 2 = f.confirms)
  (fresh : r.Wide → ∃ i, h.tape 0 i ≠ 0) (store : r.Stores → ¬ h.Refuses r.storedUnder)
variable {k X}
theorem Joined.settles {view : β → Ending} {d t} {r : RunOf G} {p : Paused G β} {c common private' φ h out M D} {g : Moved G}
    {os : OnState G} (hL : Joined k.K view d os c p) {feed : Feed} (hH : HostIs k h p.H.l.party (os.1.2.2, os.2) feed)
    (hfeed : feed.u.length = 3)
    (hgood : ∀ z ∈ (wireAtT k X ch (.reply c common private') os.1.1 (os.1.2.2, os.2) feed).2, ¬ Bad X z)
    (ht : t.Ok) (hP : RoundPlan X view d t r p.prog) (hAt : r.At t p.H) {f : Fault} (hh : EnteredAt f r h)
    (hF : Fine X c p common private' φ h g) (hout : ∀ v, (out v).getD [] = (view v).shown)
    (hA : ∀ h' : Host, h'.seed = h.seed → h'.hedge = h.hedge → h'.calls = h.calls → h'.tape = h.tape →
      Agree k out t.attempts h' M D g (next X (p.prog (some (common, private', φ))) (stepLine h')))
    (s : St G) (hR : r.Reads s t) (j : Party G) (q : Proc G) (n : ℕ) (key : Bytes)
    (hpass : ¬ (r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt))
    (hnh : t.slots = 0 ∨ r.party ∈ t.signers := by first | assumption | exact Or.inl (by assumption) | exact Or.inr (by assumption)) :
    Settles X view d t s j q n (r.heard X common private') key h (Closed c g)
      (s.after j q f n (r.heard X common private') key common private' g.1)
      (next X (p.prog (some (common, private', φ))) (stepLine h)) := by
  refine Send.settles_of ht hP hAt ⟨hh.sound, hh.lasts, hh.confirms, fun w => (nomatch w.1), fun w => by have := w.1; simp at this⟩
    hh.store (fun l' e W => ⟨hh.fresh W, fun blank => ?_⟩) hF hout hA s hR j q n key hpass hnh
  have kind := (hP.choose_spec.2 r _ hP.choose_spec.1).1
  have k1 := W.1
  have mk : isMake p.H.l.task = true := by
    rw [hAt.1]
    cases t with
    | keygen => rfl
    | batch => dsimp only at kind; omega
    | reshare => dsimp only at kind; split at kind <;> omega
  have n22 : p.H.l.n = 22 := by have := (hAt.2.2 (by omega)).2; have := W.2; unfold wideAt at this; omega
  rcases hL with ⟨rest, -, m, -⟩ | ⟨_, _, _, _, m, -⟩
  · refine hgood _ (wide_source k X ch m common private' φ h none feed hH hfeed ⟨n22, mk⟩ fun l e' => ?_)
      ⟨label_source_ne, .inr (.inr (.inl ⟨rfl, ?_⟩))⟩
    · cases e.symm.trans e'
    · rwa [Tables.source, Msg.call_g X _ label_source_ne] at blank
  · obtain ⟨l, _, _, _, _, -, same, -, -, -, -, -, -, -, -, -, -, late, -⟩ := m
    have := late (by rw [same.t]; unfold isMake at mk; split at mk <;> simp_all)
    rw [same.n] at this; omega
end Refine.MoulinMajorityFull
