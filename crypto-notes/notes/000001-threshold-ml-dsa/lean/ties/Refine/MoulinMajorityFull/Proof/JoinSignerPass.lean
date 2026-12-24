import Refine.MoulinMajorityFull.Proof.JoinLinkedPacked
import Refine.MoulinMajorityFull.Proof.JoinPlanSettleViewPass
open Refine.MoulinMajorityFull.Send MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type}

namespace Send
variable {X : Tables}
theorem message_gives_quiet (H : Here G) (b : Message G) (bare : H.bare = false)
    (hn : H.l.attempts = 0 → H.l.n ≠ 0 ∧ ∀ f ∈ H.l.fields, ∀ s, f ≠ .octets s) :
    Gives X (H.message b) fun m => m.length ≠ 1 ∧ ∀ f, H.l.fields = [f] → H.l.party ∈ f.senders H.l.task →
      match f with
      | .echo .. => m.length = (f.entry H.l.task H.l.party).size + 32 * (f.targets H.l.task H.l.party).length
      | .batched _ z => m.length = Form.size [z] + 32 * (f.targets H.l.task H.l.party).length
      | .sum _ z => m.length = z.size
      | _ => True := by
  unfold Here.message
  refine (Gives.mapM (P := fun f y => y.length ≠ 1 ∧ match f with
      | .echo .. => y.length = (f.entry H.l.task H.l.party).size + 32 * (f.targets H.l.task H.l.party).length
      | .batched _ z => y.length = Form.size [z] + 32 * (f.targets H.l.task H.l.party).length
      | .sum _ z => y.length = z.size
      | _ => True) _ fun f hf => (entry_gives H b f).bind fun x ⟨u, v⟩ => ?_).map fun l hl => ⟨?_, fun f e s => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := fields_late H (fun z => (hn z).1) f (List.mem_filter.1 hf).1
    replace u := u a1 a2 fun ⟨s, e⟩ => absurd e ((hn (a3 ⟨s, e⟩)).2 f (List.mem_filter.1 hf).1 s)
    have tags (w : String) (y : Party G → Bytes) : Gives X ((x ++ ·.flatten) <$> (f.targets H.l.task H.l.party).mapM fun j =>
        H.tag j w H.l.party j (y j)) fun m => m.length = x.length + 32 * (f.targets H.l.task H.l.party).length :=
      (Gives.mapM (P := fun _ y => y.length = 32) _ fun j _ => (Gives.fn _).map fun _ _ => read_length ..).map fun _ h => by
        rw [List.length_append, flatten_const h]
    cases f with
    | echo => simp only [bare]; exact (tags _ _).mono fun m e => ⟨by omega, by rw [e, v]⟩
    | batched => simp only [bare]; exact (tags _ _).mono fun m e => ⟨by omega, by rw [e, v]⟩
    | _ => exact .pure ⟨u, v⟩
  · refine flatten_ne fun y m => ?_
    generalize List.filter _ _ = a at hl
    induction hl with
    | nil => cases m
    | cons u _ ih => rcases List.mem_cons.1 m with rfl | m; exacts [u.1, ih m]
  · rw [e, List.filter_cons_of_pos (by simpa using s), List.filter_nil] at hl
    cases hl with | cons u v => cases v; rw [List.flatten_singleton]; exact u.2
theorem message_ends_quiet (H : Here G) (b : Message G) (bare : H.bare = false)
    (hn : H.l.attempts = 0 → H.l.n ≠ 0 ∧ ∀ f ∈ H.l.fields, ∀ s, f ≠ .octets s) :
    ∃ m, (∀ L, EndsP X (H.message b) L (.ok m) L) ∧ m.length ≠ 1 := by
  obtain ⟨m, u, e⟩ := message_gives_quiet (X := X) H b bare hn
  exact ⟨m, e, u.1⟩
end Send

theorem after_rounds_17 {t : MoulinMajority.Task G} (hk : t.slots ≠ 0) : t.afterCommit.rounds.getD 17 [] = [.batched "load" (false, 2816)] := by
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed hk
  rfl

theorem entered_sends (H : Here G) (κ : PrepResult G) : ∃ m k, entered H κ = .send m k ∧ (m.step matches .testValue _) = false := by
  unfold entered
  rcases H.l.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> exact ⟨_, _, rfl, rfl⟩

theorem passed_late_ne_fail (K : Kem) (X : Tables) (d : Duty G) (tail : OutputShares → Last (Option ReadyBatch) → Run G β) (κ : PrepResult G)
    (H : Here G) (keep : OutputShares) (L L' : Line) (hk : H.l.task.slots ≠ 0) (hb : H.bare = false) (htr : H.l.attempts = 0) :
    next X (Run.prog (late K keep (serve d keep) (entered H.passed κ) >>= tail keep) H.passed) L ≠ .done (.error .fail) L' := by
  obtain ⟨s, k', he, hng⟩ := entered_sends H.passed κ
  have hP : H.passed =
      { H with l := { H.l with runBelow := .inr 0, task := H.l.task.afterCommit, n := 17 }, past := (Transcript.afterCommit ⟨H.l.task, H.past⟩).past } := by
    unfold Here.passed; rw [if_neg hk]
  have hfl := staged_clears H.passed s.step hng
  have hfields : (H.passed.staged s.step).l.fields = [.batched "load" (false, 2816)] := by
    rw [hfl, hP]; unfold Link.fields; simp only [htr, if_true]; exact after_rounds_17 hk
  obtain ⟨m, hm, -⟩ := message_ends_quiet (X := X) (H.passed.staged s.step) (s.body keep) (by rw [hfl, hP]; exact hb)
    (fun _ => ⟨by rw [hfl, hP]; exact (by decide : (17 : ℕ) ≠ 0), by rw [hfields]; intro f hf s'; simp at hf; subst hf; nofun⟩)
  rw [he, Refused.late_send, LawfulMonad.bind_assoc,
    round_next (K := K) (X := X) (g := fun x => Here.onward (fun r l => late K keep (serve d keep) (k' r l)) x >>= tail keep)
      (hm := hm L)]
  rw [if_neg (by unfold lastOf; rw [hfields]; simp)]
  intro e; cases e

theorem Joined.pass_view_of (k : Kit G) {X : Tables} {view : β → Ending} {d : Duty G} {s : OnState G} {c : ℕ} {p : Paused G β}
    (hJ : Joined k.K view d s c p) (hk : p.H.l.task.slots ≠ 0) (hkeep : p.H.l.party ∈ p.H.l.task.signers) (h17 : p.H.l.n = 17)
    (common private' : Bytes) (φ : ℕ) (h : Host) :
    ∀ l', next X (p.prog (some (common, private', φ))) (stepLine h) = .done (.error .fail) l' →
      ¬ Viewed X (p.prog (some (common, private', φ))) (stepLine h) := by
  rcases hJ with ⟨rest, share, hME, -, -, tail, hE, -⟩ | ⟨γ', keep, fin', rest, hML, -⟩
  swap
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hLI, -⟩ := hML; exact absurd hLI.k0 hk
  obtain ⟨l, e, a, kf, lock, hl, hS, -, -, -, hEI, -, hEarly, -, -, hNP, hOk, -, htries, hbare, -⟩ := hME
  have hlt : l.task = p.H.l.task := hS.t
  have htr0 : p.H.l.attempts = 0 := hS.attempts ▸ htries
  have ht : p.H.l.task.attempts ≠ 0 := by
    have hTok : p.H.l.task.Ok := hlt ▸ hOk
    obtain ⟨S, key, K, k', w, he⟩ := Task.packed hk
    rw [he] at hTok ⊢; have : 4 ≤ K := hTok.2.2.2.1; show K ≠ 0; omega
  have hpl := hEI.passLists hk hkeep
  refine hview_of_early' k hEarly hbare (hpl.2 (by rw [h17])) ht (by omega) (by omega) common private' φ h ?_
  intro v H' L'' hb' _ _ hte htre
  have hP := (hNP v.1 v.2).2
  have hk' : l.task.slots ≠ 0 := hlt ▸ hk
  have hw' : l.party ∈ l.task.signers := by rw [hlt, hS.party]; exact hkeep
  have hn18 : l.n + 1 = 18 := by rw [hS.n, h17]
  cases hkf : kf v.1 v.2 with
  | done κ =>
    rw [early_done_next k.K X κ rest H' (stepLine h), rest_done_next k.K X hE κ H' hte (stepLine h)]
    exact passed_late_ne_fail k.K X d tail κ H' _ _ _ (by rw [hte]; exact hk) (hb'.trans hbare) (htre.trans htr0)
  | fail => rw [hkf] at hP; exact absurd ⟨hk', hw', hn18⟩ hP
  | send s' kk => rw [hkf] at hP; have := (hP.1 hk' hw').1; omega
  | ask x _ => exact x.elim

theorem Joined.reply_pass (k : Kit G) (X : Tables) (ch : Pick) (hX : Fits k X) {view : β → Ending} {d : Duty G}
    {s : OnState G} {c : ℕ} {p : Paused G β} (hL : Joined k.K view d s c p) (h0 : CoreBare s) (common private' : Bytes)
    (n : ℕ) (h : Host) (f : Feed) (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3)
    (hcalls : h.calls + 4 < 2 ^ 64) (a : Option (Option Bytes)) (hk : p.H.l.task.slots ≠ 0)
    (hkeep : p.H.l.party ∈ p.H.l.task.signers) (h17 : p.H.l.n = 17) :
    Agree k (outOf view) p.H.l.task.attempts h (fun s' p' => Joined k.K view d s' c p' ∧ p'.H.l.task.slots = 0) (ReadyAt view c)
      (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f)
      (next X (p.prog (some (common, private', n))) ⟨[], some h, [], none, a, false⟩) := by
  have ready {γ : Type} {fin : γ → PostCommit G (Option ReadyBatch)} {rest keep s' v H'} (y : EndsBy view keep fin rest)
      (e : EndsAt fin rest c keep s' v H') : ReadyAt view c s' v H' := fun z kp hz => by
    obtain ⟨e0, Hb, a, b⟩ := e
    obtain ⟨rfl, rfl, w, u, t⟩ := y.2 _ _ _ _ z kp a hz
    exact b w _ u t
  have hF := (Joined.fineAll k X ch hX hL h0 common private' n h f hH hfeed hcalls hk).2
  rcases hL with ⟨rest, share, m, e, q, tail, x, y⟩ | ⟨_, _, _, _, m, -⟩
  · refine (reply_early' k X ch hX m x (by rw [e]; rfl) _ (fun u => (y u).1) common private' n h a f hH hfeed hcalls h0.1).lift
      (fun _ => rfl) (fun p' m' => ?_) fun _ _ ⟨_, u⟩ => ready (y _) u
    rcases m' with m' | ⟨keep, m'⟩
    · exfalso
      obtain ⟨l, _, _, _, _, hl, hS, r⟩ := m'
      obtain ⟨e2, -, ⟨e1, en⟩ | ⟨-, -, -, hright⟩⟩ := hF l hl r.2.2.2.2.2.2.2.2.2.2.1
      · have hpl := r.2.2.2.1.passLists (by rw [← hS.t, e1]; exact hk) (by rw [← hS.t, ← hS.party, e1, e2]; exact hkeep)
        have h18 : l.n = 18 := by rw [en, h17]
        rw [hS.n] at h18
        exact absurd hpl.1 (by omega)
      · simp [r.2.1] at hright
    · refine ⟨.inr ⟨_, keep, _, _, m', y keep⟩, ?_⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hLI, -⟩ := m'
      exact hLI.k0
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hLI, -⟩ := m
    exact absurd hLI.k0 hk

section
variable (k : Kit G) (X : Tables) (ch : Pick)
variable {view : β → Ending} {d : Duty G} {s : OnState G} {c : ℕ} {p : Paused G β}
variable (hX : Fits k X) (hL : Joined k.K view d s c p) (h0 : CoreBare s) (common private' : Bytes) (n : ℕ) (h : Host) (f : Feed)
  (hH : HostIs k h p.H.l.party (s.1.2.2, s.2) f) (hfeed : f.u.length = 3) (hcalls : h.calls + 4 < 2 ^ 64)
include hX hL h0 hH hfeed hcalls

set_option linter.unusedSectionVars false in
theorem Joined.pass_view (hk : p.H.l.task.slots ≠ 0) (hkeep : p.H.l.party ∈ p.H.l.task.signers) (h17 : p.H.l.n = 17) :
    ∀ l', next X (p.prog (some (common, private', n))) (stepLine h) = .done (.error .fail) l' →
      ¬ Viewed X (p.prog (some (common, private', n))) (stepLine h) :=
  Joined.pass_view_of k hL hk hkeep h17 common private' n h

theorem Joined.passes (hk : p.H.l.task.slots ≠ 0) (hkeep : p.H.l.party ∈ p.H.l.task.signers) (h17 : p.H.l.n = 17) {m q l'}
    (he : next X (p.prog (some (common, private', n))) (stepLine h) = .wait m q l') :
    ∀ l, (wireAt k X ch (.reply c common private') s.1.1 (s.1.2.2, s.2) f).2.1.1.links[c]? = some l → l.isOpen = true →
      l.task.slots = 0 := by
  intro l hl _
  have hA := Joined.reply_pass k X ch hX hL h0 common private' n h f hH hfeed hcalls none hk hkeep h17
  rw [show (⟨[], some h, [], none, none, false⟩ : Line) = stepLine h from rfl, he] at hA
  obtain ⟨-, p', -, ⟨hJ', hk0⟩, -⟩ := hA
  obtain ⟨l₁, hl₁, hS₁, -⟩ := Joined.link hJ'
  obtain rfl : l₁ = l := Option.some_inj.mp (hl₁.symm.trans hl)
  rw [hS₁.t]; exact hk0
end
end Refine.MoulinMajorityFull
