import Refine.MoulinMajorityFull.Proof.JoinPlanSignsB
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {γ : Type} {X : Tables} {K : Kem}

def Views (key : KeyInfo) (Q : γ → Prop) (κ : ℕ) (view : Last γ → Ending) : Prop :=
  (κ = 2 → ∀ b, Q b → ∃ y keep, view (.done b) = .ready y keep ∧ (∀ τ, 32 ≤ τ → y.image τ = none) ∧ y.key = key) ∧
   (κ = 5 → (∀ b, view (.done b) = .online none) ∧ ∀ m, view (.last m) = .online (some m))
def Late' (Q : γ → Prop) (X : Tables) (K : Kem) (d : Duty G) (t : MoulinMajority.Task G) (κ : ℕ) (r : RunOf G) (k : Cont G (Last γ)) : Prop :=
  ∃ keep H, ∃ kf : Broadcast G → (Party G → Vals) → PostCommit G γ,
    (∀ c p φ, k (some (c, p, φ)) = Run.prog (Here.take K c p >>= fun y => late K keep (serve d keep) (kf y.1 y.2) >>= pure) H) ∧
    Stands t r H ∧ r.party ∈ t.parties ∧ r.kind = κ ∧ (κ = 2 → 18 ≤ r.round) ∧ Waits Q t r.party κ H.l.attempts r.round H kf
variable {S : Finset (Party G)} {key : KeyInfo} {n κ : ℕ} {r : RunOf G} {H : Here G} {c p : Bytes} {x : Cut G}
theorem heard_keeps (r : RunOf G) : (r.heard X c p).kind = r.kind ∧ (r.heard X c p).round = r.round ∧
    (r.heard X c p).party = r.party := by
  unfold RunOf.heard RunOf.keyed
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem kept_keeps (r : RunOf G) (t m) (hpass : ¬ (t.slots ≠ 0 ∧ r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt) := by first | assumption | exact fun h => h.1 rfl) :
    (r.kept t m).kind = r.kind ∧ (r.kept t m).round = r.round + 1 ∧ (r.kept t m).party = r.party := by
  unfold RunOf.kept
  split_ifs
  all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact (hpass ‹_›).elim
theorem kept_pass (r : RunOf G) (t m) (h : t.slots ≠ 0 ∧ r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt) :
    r.kept t m = { r with round := packedPassAt, passed := true } := by
  have hs : ¬ r.Stores := by unfold RunOf.Stores; have := h.2.1; omega
  unfold RunOf.kept
  rw [if_neg hs, if_pos h]
theorem Stands.two (hS : Stands (.batch S key n) r H) : r.kind = 2 ∨ r.kind = 5 := hS.kind
theorem Stands.flying (hS : Stands (.batch S key n) r H) (lo : r.kind = 2 → 18 ≤ r.round) :
    Flying (.batch S key n) r.party r.kind H.l.attempts (r.round - 1) H := by
  refine ⟨hS.task, hS.party, hS.bare, rfl, ?_⟩
  rcases hS.two with e | e
  · obtain ⟨a, b, -, -, s⟩ := hS.run (by omega)
    have := lo e
    exact .inl ⟨e, a, by omega, by omega, s⟩
  · obtain ⟨a, -, b, u, v, -⟩ := hS.online e
    exact .inr ⟨e, u ▸ v, by omega⟩
theorem fit_iff (hS : Stands (.batch S key n) r H) (ht : r.Tested) (hx : H.l.cut c p = some x) :
    r.Fit (.batch S key n) c p ↔ Fitted (.batch S key n) (commonL X H x c).list := by
  have fs := (hS.flying fun e => by rcases ht with ⟨-, f⟩ | ⟨f, -⟩ <;> simp_all [readyAt]).fields
    (by rcases ht with ⟨e, f⟩ | ⟨e, f | f⟩ <;> simp [e, f, readyAt])
  have e : (probe (.batch S key n) r.party (r.round - 1) (if r.kind = 5 then r.attempts else 0) (if r.kind = 5 then r.live else 0)).fields
      = H.l.fields := by
    rw [fs]
    rcases ht with ⟨e, f⟩ | ⟨e, f⟩
    · rw [e, f]; rfl
    · obtain ⟨-, -, -, u, v, w⟩ := hS.online e
      simp only [Link.fields, probe, e, if_true, if_neg v, u]
      rcases f with f | f
      · rw [f]; rfl
      · rw [w (by omega), f]; rfl
  have e2 : (probe (.batch S key n) r.party (r.round - 1) (if r.kind = 5 then r.attempts else 0) (if r.kind = 5 then r.live else 0)).cut c p
      = H.l.cut c p := by
    unfold Link.cut; rw [e, hS.task, hS.party]; rfl
  unfold RunOf.Fit Fits' Fitted
  simp only [e2, hx, Option.mem_def, Option.some.injEq, exists_eq_left']
  rw [show (commonL X H x c).list = fun j => (x.listed j).elim 0 fun y => MoulinMajority.unpack (y.1.entry H.l.task j) y.2 from rfl, hS.task]
  rfl
variable (hG : G.Ok) (ht : (Task.batch S key n : MoulinMajority.Task G).Ok) {d : Duty G} {view : Last γ → Ending} {Q : γ → Prop}
include hG ht
theorem after_late {I : RunOf G → Cont G (Last γ) → Prop} (hI : ∀ r k, Late' Q X K d (.batch S key n) κ r k → I r k) (hv : Views key Q κ view)
    (hS : Stands (.batch S key n) r H) (hi : r.party ∈ S) (hk : r.kind = κ) (lo : κ = 2 → 17 ≤ r.round) (hx : H.l.cut c p = some x)
    {H' : Here G} (l : H'.l = { headLink X c H x with runBelow := H'.l.runBelow, taken := H'.l.taken }) (seeds : H'.seeds = H.seeds)
    (bare : H'.bare = H.bare) {keep ok} {F : PostCommit G γ} (g : Goes Q (.batch S key n) r.party κ H.l.attempts r.round H.l.live ok F)
    (hok : r.Tested → (ok ↔ r.Fit (.batch S key n) c p)) {on h L} (hL : L.host = some h ∧ L.left = none)
    (e : on h = next X (Run.prog (late K keep (serve d keep) F >>= pure) H') L) :
    After X view d (.batch S key n) I r c p on h := by
  subst hk
  have two := hS.two
  have fl : Flying (.batch S key n) r.party r.kind H.l.attempts r.round H' := by
    refine ⟨by rw [l]; exact hS.task, by rw [l]; exact hS.party, bare.trans hS.bare, by rw [l]; rfl, ?_⟩
    rcases two with e | e
    · obtain ⟨a, b, -, -, s⟩ := hS.run (by omega)
      exact .inl ⟨e, a, by rw [l]; exact b, lo e, seeds ▸ s⟩
    · obtain ⟨a, -, b, u, v, -⟩ := hS.online e
      exact .inr ⟨e, u ▸ v, by rw [l]; exact a⟩
  have lv : H'.l.live = H.l.live := by rw [l]; rfl
  have R := ran (X := X) (K := K) hG ht hi d keep fl L F (lv ▸ g)
  have ns : ¬ r.Stores := fun a => by have := a.1; omega
  have nw : ¬ r.Wide := fun a => by have := a.1; omega
  have nr : ¬ r.Reports := fun a => by have := a.1; omega
  have tt : r.Tested ↔ tested r.kind r.round := Iff.rfl
  obtain ⟨k1, k2, k3⟩ := heard_keeps (X := X) (c := c) (p := p) r
  unfold After
  rw [e]
  rcases hn : next X (Run.prog (late K keep (serve d keep) F >>= pure) H') L with ⟨(_ | _ | _ | _ | _) | ⟨v, H₃⟩, l'⟩ | ⟨m, k', l'⟩ | _ | _ <;>
    rw [hn] at R <;> try exact R.elim
  · exact ⟨R.1 ▸ hL.1, R.1 ▸ hL.2, fun a b => R.2 a ((hok a).2 b), nr⟩
  · obtain ⟨rfl, rid, ok, te, ⟨b, rfl, q⟩ | ⟨e5, f5, m, rfl, one⟩⟩ := R
    · refine ⟨hL.1, ?_, fun a => (hok a).1 ok, ?_⟩
      · rcases two with e | e
        · obtain ⟨y, _, u, -⟩ := hv.1 e b q
          rw [u]; simp [Ending.shown]
        · rw [(hv.2 e).1]; simp [Ending.shown]
      · rcases te with ⟨e, f⟩ | ⟨e, f⟩
        · obtain ⟨y, _, u, w, ky⟩ := hv.1 e b q
          rw [u]
          exact ⟨e, f, by rw [rid.1, (hS.digest ht (by omega) hx).1, l], w, rid.2.1.trans fl.task, rid.2.2.1.trans fl.party, hi,
            by rcases fl.kind with ⟨-, -, a, b, -⟩ | ⟨a, -⟩ <;> omega, fun _ _ _ a => by cases a; exact ky⟩
        · rw [(hv.2 e).1]
          exact ⟨e, f.imp_left fun f => ⟨f, rfl⟩⟩
    · dsimp only
      rw [(hv.2 e5).2]
      exact ⟨hL.1, one, fun a => (hok a).1 ok, e5, .inr f5⟩
  · obtain ⟨rfl, lt, one, ne, H₂, kf, ek, l₂, s₂, b₂, v1, v2, w⟩ := R
    obtain ⟨j1, j2, j3⟩ := kept_keeps (r.heard X c p) (.batch S key n) (m.getD [])
    refine ⟨hI _ _ ⟨keep, H₂, kf, ek, hS.next ht hx _ (by rw [l₂, l]) (s₂.trans seeds) (b₂.trans bare) fun e => ⟨fun f => v1 ⟨e, f⟩,
      fun f => (v2 (by omega)).trans lv⟩, by rw [j3, k3]; exact hi, j1.trans k1, fun e => by have := lo e; omega, ?_⟩, ?_, one, fun _ => ne, h, hL.1, by rw [if_neg ns, if_neg nw]⟩
    · rw [j2, j3, k2, k3, show H₂.l.attempts = H.l.attempts by rw [l₂, l]; rfl]; exact w
    · rintro (a | ⟨a, b⟩ | ⟨a, b⟩)
      · exact nr a
      · simp [a, b, readyAt] at lt
      · rcases two with e | e <;> simp [e, b] at lt a
theorem late_turn {I : RunOf G → Cont G (Last γ) → Prop} (hI : ∀ r k, Late' Q X K d (.batch S key n) κ r k → I r k) (hv : Views key Q κ view)
    {k} (h : Late' Q X K d (.batch S key n) κ r k) (c p φ) (h₀ : Host) (hs : h₀.sound = true) :
    Turn X view d (.batch S key n) I r k c p φ h₀ := by
  obtain ⟨keep, H, kf, ek, hS, hi, rfl, lo, le, sp, g⟩ := h
  have fl := hS.flying lo
  have two := hS.two
  have one : 1 ≤ r.round := by
    rcases two with e | e
    exacts [by have := lo e; omega, (hS.online e).2.2.1]
  have fs := fl.fields (by split at le <;> simp_all <;> omega)
  refine turn_of hS ht (fun p => ek c p φ) (fun te x hc => ?_) (fun a => by have := a.1; omega) (fun p x hc _ h _ => ?_) h₀ hs
  · obtain ⟨a, b⟩ := sp te
    have mem : H.l.party ∈ (Task.batch S key n : MoulinMajority.Task G).partyList := hS.party ▸ (mem_sort _).2 hi
    rw [← hS.party] at b
    rcases te with ⟨e, f⟩ | ⟨e, f | f⟩ <;> rw [e, f] at fs b <;>
      refine not_headT2 hc a fs (sort_nodup _ _) mem ?_ <;> simpa [Field.entry, Form.span, span, spanAt] using b
  · have n2 : 2 ≤ H.l.n := by
      rcases fl.kind with ⟨e, -, u, v, -⟩ | ⟨e, -, u⟩
      exacts [by omega, by have := (hS.online e).2.1; omega]
    have et := tail_late X K (landing X H c x) (headed X H c x) (stepLine h)
      (hk := by rw [show (headed X H c x).l.task = _ from hS.task]; rfl) n2 fun a => by
      have := a.2; rw [show (headed X H c x).l.task = _ from hS.task] at this; cases this
    refine after_late hG ht hI hv hS hi rfl (fun e => by have := lo e; omega) hc.1 (H' := lateMid _ (headed X H c x)) rfl rfl rfl
      (g (commonL X H x c) (headList X c H x)) (fun te => ?_) (L := stepLine h) ⟨rfl, rfl⟩ (next_run_bind_ok X et)
    rw [fit_iff hS te hc.1, headList, (sp te).1]; rfl
end Refine.MoulinMajorityFull.Send
