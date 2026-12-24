-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapCalmEnter`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapCalmSettle
import MoulinHelped.Adaptive.Static.Proof.Packed.UpAfter
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Up (fixed_bind fixed_pure)
open MoulinHelped.Adaptive.Brief (Box)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {C : Crowd G} {j : Party G}

theorem fill_same {t : Task G} {x y : MoulinMajority.Vals} (hj : j ∈ t.parties ∪ t.receivers) (h : j ∈ t.parties → x = y) (o : OutputShares) : fill t j x o = fill t j y o := by
  rcases t with _ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  · rfl
  · rw [h (by simpa [Task.receivers] using hj)]
  · by_cases e : j ∈ S
    · rw [h e]
    · funext n; simp only [fill, e, decide_false]; cases n <;> rfl
theorem count_firsts {α β : Type} (f : α × β → Bool) (hf : ∀ x y, x.1 = y.1 → f x = f y) : ∀ {x y : List (α × β)},
    x.map (·.1) = y.map (·.1) → x.countP f = y.countP f
  | [], [], _ => rfl
  | a :: x, b :: y, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    rw [List.countP_cons, List.countP_cons, count_firsts f hf h.2, hf a b h.1]
theorem lookup_at {α β : Type} [BEq α] [LawfulBEq α] {x : List (α × β)} (h : (x.map (·.1)).Nodup) {n : ℕ} {a : α} {b : β}
    (hn : x[n]? = some (a, b)) : x.lookup a = some b := by
  induction x generalizing n with
  | nil => cases hn
  | cons y x ih =>
    rw [List.map_cons, List.nodup_cons] at h
    cases n with
    | zero => obtain rfl := Option.some.inj hn; simp [List.lookup]
    | succ n =>
      have m : (a, b) ∈ x := List.mem_of_getElem? hn
      have ne : (a == y.1) = false := beq_eq_false_iff_ne.2 fun e => h.1 (e ▸ List.mem_map_of_mem (f := (·.1)) m)
      obtain ⟨y1, y2⟩ := y
      rw [List.lookup_cons, ne]; exact ih h.2 hn
theorem entry_steps {e : Entry G} (Y : s.Tidy g (w.crowds ds)) (hC : (w.crowds ds)[C.no]? = some C) (u : C.Under e.transcript)
    (h0 : C.at e.transcript = 0) (no : e.runNo = C.no) (of : e.keyNo = C.of) (told : e.revealed = C.told) : e.flow = C.flow g e.party e.transcript := by
  obtain ⟨-, -, h1, h4, -⟩ := Y.crowds.2 _ C hC
  have r1 : e.transcript.reply 1 = C.base.reply 1 := (u.pre.reply (by omega)).symm
  unfold Entry.flow Crowd.flow
  rw [u.t, h0, no, of, told, r1]
  rcases ht : C.t with _ | _ | _
  · rfl
  · rw [← u.pre.reply (k := 4) (by have := h4 (by rw [ht]; rfl); omega)]; rfl
  · rfl
theorem pays_at (h : w.Owes ds) {n : ℕ} {D : Due G} (hD : ds[n]? = some D) : w.Pays D := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hD
  exact (h.get lt (h.length_eq ▸ lt)).2

theorem entering_of (enters : Enters) : Entering := by
  intro G g w s ds p γ b b' a κ I F F' hG R T h
  have W := R.well
  obtain ⟨no, D, v, hD, hv, he, len, up, seat, -⟩ := enters G w ds a κ I hG W.sane W.owes R.run.1 R.run.2.1 R.run.2.2
  have nd := W.sane.passed.1
  obtain ⟨⟨I', v'⟩, hv', rfl⟩ : ∃ y, p[no]? = some y ∧ y.1 = I := by
    have := congrArg (·[no]?) T.rids
    simpa [List.getElem?_map, hv] using this
  set C := crowdAt w no D with hCd
  have hC : (w.crowds ds)[C.no]? = some C := by show (w.crowds ds)[no]? = _; rw [crowds_at, hD]; rfl
  have raw : κ.out a.party (w.own a) + Pi.single .pad (padOver a.party (a.transcript.task.padSet a.party) (w.own a).streams .online) = D.raw a.party := by
    have := congrArg Entry.out he
    simp only [World.entryAt, lookup_at nd hv, Option.getD_some] at this
    exact add_right_cancel this
  have he' : World.entryAt { w with committed := p } I' a κ = ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v' a.party⟩ := by
    have h1 := congrArg Entry.runNo he; have h2 := congrArg Entry.revealed he
    simp only [World.entryAt] at h1 h2 ⊢
    rw [T.rids, h1, h2, lookup_at (T.rids ▸ nd) hv', ← raw]
    exact congrArg (Entry.mk _ _ _ · _ _) (count_firsts _ (fun x y e => by rw [e]) (by rw [List.map_take, List.map_take, T.rids]))
  obtain ⟨len', up'⟩ := Transcript.after_step len up fun h => by have := (pays_at W.owes hD).packed h; omega
  have u : C.Under a.transcript.afterCommit := ⟨len'.ge, up'⟩
  have h0 : C.at a.transcript.afterCommit = 0 := Nat.sub_eq_zero_of_le len'.le
  have ht : a.transcript.afterCommit.task = C.t := u.t
  replace seat : a.party ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt := by rwa [← ht, Transcript.after_t, Task.after_old, Task.after_new]
  have fresh : ∀ b ∈ s.runs, b.party = a.party → b.own.1 ≠ no := by have := R.fresh; rwa [he] at this
  have key : ∀ j ∈ C.t.parties \ G.corrupt, s.share C.t j = some (D.key j) := (W.keys no D hD).1
  have hs := mem_sdiff.1 seat
  rw [he] at h
  rw [he, he', enter_eq, enter_eq, fixed_bind, fixed_bind]
  rw [enter_eq, fixed_bind] at h
  set e : Entry G := ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v a.party⟩
  set e' : Entry G := ⟨a.party, a.transcript.afterCommit, no, w.of no, D.told, D.raw a.party + v' a.party⟩
  have sh (o) : fill a.transcript.afterCommit.task a.party ((s.share a.transcript.afterCommit.task a.party).getD 0) o = fill C.t a.party (D.key a.party) o := by
    rw [ht]; exact fill_same hs.1 (fun h => by rw [key _ (mem_sdiff.2 ⟨h, hs.2⟩)]; rfl) _
  have run (x) : (less s γ).add (e'.run (less s γ) x) = less (s.add (e.run s x)) γ := by
    have := T.due no D C _ hD hC hv' a.party seat fresh
    simp only [State.add, less, List.map_append, List.map_singleton, Entry.run, lower]
    congr 6
    show fill a.transcript.afterCommit.task a.party ((s.share a.transcript.afterCommit.task a.party).getD 0) e'.out + _ = fill a.transcript.afterCommit.task a.party _ e.out + _ - γ no a.party
    rw [sh, sh, add_sub_right_comm, this]
    simp only [hCd, crowdAt, hv]; rfl
  have fl : e.flow = C.flow g a.party a.transcript.afterCommit := entry_steps W.tidy hC u h0 rfl rfl rfl
  rw [show e'.draw mute = e.draw mute from rfl, Up.mean_bind, Up.mean_bind]
  refine Up.mean_mono _ fun x hx => ?_
  obtain ⟨γ', e1, T'⟩ := settle_tied (a := e.run s x) (T.grow (grows_add rfl)) hC (add_get s (e.run s x)) rfl u seat nofun
    fun _ h2 => absurd h2 (by show ¬ C.at a.transcript.afterCommit = 2; omega)
  have e2 := fixed_settle g (fun _ => drawWideMask) (pad := fixedPad none) e.flow _ (add_get s (e.run s x))
  rw [show e'.flow = e.flow from rfl, run, less_size, e2, fixed_settle g _ _ _ (less_at (add_get s (e.run s x))), fl, Up.mean_pure,
    Up.mean_pure]
  refine (h _ _ _ ?_ T').trans_eq (congrArg F' e1.symm)
  exact (PMF.mem_support_bind_iff ..).2 ⟨x, hx, by rw [e2, fl]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
end MoulinHelped.Adaptive.Gap
