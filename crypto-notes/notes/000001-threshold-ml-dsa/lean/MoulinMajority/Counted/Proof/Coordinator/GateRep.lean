import MoulinMajority.Counted.Proof.Coordinator.GateOps
import MoulinMajority.Counted.Proof.Coordinator.GateStep
import MoulinMajority.Counted.Proof.Coordinator.LastRep
open Cost MoulinMajority.Approvals
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs Function
open Cost.Data (code)
open MoulinMajority.Approvals (Report Grant Trace)
variable {G : Setup} {E : Library} {X : Type} {v w : Val} {c c' : Code} {a b j m m' n β : ℕ}

theorem evNext (h : Ev E v n cnt c m) (e : n < 2 ^ 299) : Ev E v (n + 1) cnt (ap .add c (.num 1)) (m + 2 + 1 + (301 + 2) + 1) :=
  (inferInstance : Ev E v (n + 1) (sized _) _ _).tight (size_le_of_lt (by omega))
theorem evYes : Ev E v true (sized 2) (.num 1) 2 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
variable (k : Kit G)
theorem store_makes : Makes k 600 (fun β => such (_root_.Cost.both (tabs k β) (_root_.Cost.both (seat (G := G)) report)) fun _ => True) (fun x => { x.1 with disk := x.2 :: x.1.disk }) (fun β _ => tabs k β) ⟨2 ^ 18, 0, 0, 1, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => (x.1.1, x.1.2.1, update x.1.2.2.1 (k.host x.2.1, x.2.2.committee) (some x.2), x.1.2.2.2)) (r₁ := fun β _ => tabRep β) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second; have U := T.second.second
      apply Ev.le
      · have A := Z.first; have B := Z.second.as fun _ => report_size
        exact evBoth T.first (evBoth T.second.first (evBoth (evPut U.first (codePair (h := evHost) (h' := inferInstance)) (evSome Z)) U.second))
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · rintro β s z off cut w L q p; exact ⟨_, _, by simp only [tabParts, read_cons]; exact p, L⟩
theorem roster_makes : Makes k 600 (fun β => such (_root_.Cost.both (tabs k β) (_root_.Cost.both (sized (α := ℕ) β) hash)) fun _ => True) (fun x => { x.1 with committees := x.2 :: x.1.committees }) (fun β _ => tabs k β) ⟨2 ^ 12, 2, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => (x.1.1, x.1.2.1, x.1.2.2.1, x.2 :: x.1.2.2.2.1, x.1.2.2.2.2)) (r₁ := fun β _ => tabRep β) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second; have U := T.second.second
      apply Ev.le
      · exact evBoth T.first (evBoth T.second.first (evBoth U.first (evBoth (U.second.first.insert
          (codePair (h := Z.first) (h' := Z.second)) fun _ => List.mem_cons) U.second.second)))
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · rintro β s z off cut w L q p; exact ⟨_, _, p, L⟩
theorem push_makes : Makes k 600 (fun β => such (_root_.Cost.both (tabs k β) (trace (G := G) β)) fun x => x.2.live ∧ x.1.traces.length < 2 ^ 299) (fun x => { x.1 with traces := x.1.traces ++ [x.2] }) (fun β _ => tabs k β) ⟨2 ^ 12, 0, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun x => x.1.2.2.2.2.1 < 2 ^ 299) (g := fun x => (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1 + 1, update x.1.2.2.2.2.2.1 x.1.2.2.2.2.1 (some x.2), x.1.2.2.2.2.2.2)) (r₁ := fun β _ => tabRep β) ?_ (fun _ _ _ _ _ q => q.2) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second; have U := T.second.second
      apply Ev.le
      · have V := U.second.second
        exact evBoth T.first (evBoth T.second.first (evBoth U.first (evBoth U.second.first (evBoth (evNext V.first h.2)
          (evBoth (evPut V.second.first V.first (evSome Z)) V.second.second)))))
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · rintro β s z off cut w L q p; exact ⟨_, _, by simp only [tabParts, get_push, List.length_append]; exact p, L.push q.1⟩
theorem set_makes : Makes k 600 (fun β => such (_root_.Cost.both (tabs k β) (_root_.Cost.both (_root_.Cost.both (sized (α := ℕ) β) (trace (G := G) β)) (any (α := Trace G)))) fun x => x.1.traces[x.2.1.1]? = some x.2.2 ∧ x.2.1.2.party = x.2.2.party ∧ x.2.1.2.live = x.2.2.live) (fun x => { x.1 with traces := x.1.traces.set x.2.1.1 x.2.1.2 }) (fun β _ => tabs k β) ⟨2 ^ 12, 2, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, update x.1.2.2.2.2.2.1 x.2.1.1 (some x.2.1.2), x.1.2.2.2.2.2.2)) (r₁ := fun β _ => tabRep β) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second; have U := T.second.second
      apply Ev.le
      · have V := U.second.second
        exact evBoth T.first (evBoth T.second.first (evBoth U.first (evBoth U.second.first (evBoth V.first
          (evBoth (evPut V.second.first Z.first.first (evSome Z.first.second)) V.second.second)))))
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · rintro β s z off cut w L q p; exact ⟨_, _, by simp only [tabParts, get_set q.1, List.length_set]; exact p, L.set q.1 q.2.1 q.2.2⟩
theorem kill_makes : Makes k 600 (fun β => such (_root_.Cost.both (tabs k β) (_root_.Cost.both (sized (α := ℕ) β) (any (α := Trace G)))) fun x => x.1.traces[x.2.1]? = some x.2.2) (fun x => { x.1 with traces := x.1.traces.set x.2.1 { x.2.2 with live := false } }) (fun β _ => tabs k β) ⟨2 ^ 12, 2, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2.1, update x.1.2.2.2.2.2.2.1 x.2.1 true, x.1.2.2.2.2.2.2.2)) (r₁ := fun β _ => tabRep β) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second; have U := T.second.second
      apply Ev.le
      · have V := U.second.second
        exact evBoth T.first (evBoth T.second.first (evBoth U.first (evBoth U.second.first (evBoth V.first
          (evBoth V.second.first (evBoth (evPut V.second.second.first Z.first evYes) V.second.second.second))))))
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · rintro β s z off cut w L q ⟨p1, p2, p3, p4, p5, p6, p7⟩
    refine ⟨_, _, ⟨p1, p2, p3, p4, by simpa [tabParts] using p5, fun i => ?_, p7⟩, L.kill q⟩
    have := p6 i; have e := congrFun (get_set (τ' := { z.2 with live := false }) q) i
    simp only [tabParts, e, update_apply] at this ⊢
    split_ifs with u
    · rw [u, q] at this; exact u ▸ this
    · exact this
theorem restart_makes : Makes k 600 (fun β => such (_root_.Cost.both (tabs k β) (seat (G := G))) fun _ => True) (fun x => { x.1 with
      grants := x.1.grants.filter (·.host ≠ x.2), approved := x.1.approved.filter (·.1 ≠ x.2)
      traces := x.1.traces.map fun τ => { τ with live := τ.live && k.host τ.party ≠ x.2 } }) (fun β _ => tabs k β) ⟨2 ^ 12, 0, 0, 0, 0, 0, 0, 0⟩ := by
  refine Makes.tabs (Q' := fun _ => True) (g := fun x => (update x.1.1 x.2 fun _ _ _ => [], update x.1.2.1 x.2 fun _ _ _ => False, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1, x.1.2.2.2.2.2.1, x.1.2.2.2.2.2.2.1, update x.1.2.2.2.2.2.2.2 x.2 x.1.2.2.2.2.1)) (r₁ := fun β _ => tabRep β) ?_ (fun _ _ _ _ _ _ => trivial) ?_
  · apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
    · have X := ev_id (E := E) h.1; have T := X.first; have Z := X.second; have U := T.second.second
      apply Ev.le
      · have V := U.second.second
        exact evBoth (evPut T.first Z (evEmpty (table_zero fun _ => table_zero fun _ => table_zero fun _ => pile_nil)))
          (evBoth (evPut T.second.first Z (evEmpty (table_zero fun _ => table_zero fun _ => table_zero fun _ => no_zero)))
          (evBoth U.first (evBoth U.second.first (evBoth V.first (evBoth V.second.first (evBoth V.second.second.first
          (evPut V.second.second.second Z V.first)))))))
      · exact paid₀ E (by decide +kernel)
    · exact Sized.out.trans (by decide +kernel)
  · rintro β s z off cut w L q ⟨p1, p2, p3, p4, p5, p6, p7⟩
    refine ⟨_, _, ⟨by simp only [tabParts, grants_restart]; exact p1, by simp only [tabParts, okays_restart]; exact p2, p3, p4,
      by simpa [tabParts] using p5, fun i => ?_, p7⟩, L.restart⟩
    have := p6 i
    simp only [tabParts, List.getElem?_map] at this ⊢
    cases e : s.traces[i]? <;> rw [e] at this <;> exact this

def Grown (b : ℕ) (s : Approvals.Hosts G) : Prop := s.traces.length ≤ b ∧ ∀ τ ∈ s.traces, τ.n ≤ b
def stands (β a b : ℕ) : _root_.Cost.Rep (Approvals.Hosts G) := fun s w => logs β a s w.fst ∧ tabs k β s w.snd ∧ Grown b s
def _root_.MoulinMajority.Counted.Cheaters.kept (β j : ℕ) : _root_.Cost.Rep (Approvals.Hosts G) := stands k β j j
theorem _root_.MoulinMajority.Counted.Cheaters.kept_logs {s : Approvals.Hosts G} (h : kept k β j s w) : logs β j s w.fst := h.1
variable {k} {s s' : Approvals.Hosts G}
theorem Grown.mono (h : Grown a s) (e : a ≤ b) : Grown b s := ⟨h.1.trans e, fun τ m => (h.2 τ m).trans e⟩
instance : Blind (stands k β a b) := ⟨fun _ _ _ => id⟩
instance : _root_.Cost.Sub (stands k β a b) (stands k β (a + 1) b) := ⟨fun _ _ h => ⟨h.1.mono (by omega), h.2⟩⟩
instance : _root_.Cost.Sub (stands k β a b) (stands k β a (b + 1)) := ⟨fun _ _ h => ⟨h.1, h.2.1, h.2.2.mono (by omega)⟩⟩
instance : _root_.Cost.Sub (stands k β a b) (stands k β (a + 1) (b + 1)) := ⟨fun _ _ h => ⟨h.1.mono (by omega), h.2.1, h.2.2.mono (by omega)⟩⟩
theorem evLogs (h : Ev E v s (stands k β a b) c m) : Ev E v s (logs β a) (.comp .fst c) (m + 2) := h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
theorem evTabs (h : Ev E v s (stands k β a b) c m) : Ev E v s (tabs k β) (.comp .snd c) (m + 2) := h.comp fun _ u => ⟨_, _, rfl, u.2.1, le_rfl⟩
theorem evStands (h : Ev E v s (logs β a) c m) (h' : Ev E v s (tabs k β) c' m') (g : Grown b s) :
    Ev E v s (stands k β a b) (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p', g⟩
theorem evSuch {r : _root_.Cost.Rep X} {P : X → Prop} {x : X} (h : Ev E v x r c m) (e : P x) : Ev E v x (such r P) c m := h.as fun _ u => ⟨u, e⟩

def logCode (i : ℕ) : Code := (List.range 5).foldr
  (fun j c => .pair (if j = i then .pair .snd (.comp (placeCode j) .fst) else .comp (placeCode j) .fst) c) (.num 0)
instance {i : ℕ} : Sized (logCode i) 60 := ⟨by
  simp only [logCode, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldr]; split_ifs <;> decide⟩
theorem filed_of {r : Report} (h : report r w) : filed r w :=
  ⟨report_size h, (hash_iff.2 ⟨rfl, h.2.2.1⟩).2, (hash_iff.2 ⟨rfl, h.2.1⟩).2⟩
theorem cnt_of {i : Party G} (h : seat i w) : cnt i w := sized_le (by decide) h
variable (h : Ev E v s (logs β a) c m)
include h
theorem logRoster {x} (h' : Ev E v x (_root_.Cost.both (sized β) hash) c' m') :
    Ev E v { s with committees := x :: s.committees } (logs β (a + 1)) (.comp (logCode 0) (.pair c c')) (m + m' + 1 + 60 + 1) :=
  Ev.comp (m' := 60) (h.two h') <| by
  rintro _ ⟨_, _, rfl, ⟨_, _, _, _, _, rfl, h1, h2, h3, h4, h5⟩, p⟩
  exact ⟨_, _, rfl, ⟨_, _, _, _, _, rfl, many.cons p h1,
    h2.le (h2.1.trans a.le_succ), h3.le (h3.1.trans a.le_succ), h4.le (h4.1.trans a.le_succ), h5.le (h5.1.trans a.le_succ)⟩, by decide⟩
theorem logDisk {x} (h' : Ev E v x (_root_.Cost.both seat report) c' m') :
    Ev E v { s with disk := x :: s.disk } (logs β (a + 1)) (.comp (logCode 1) (.pair c c')) (m + m' + 1 + 60 + 1) :=
  Ev.comp (m' := 60) (h.two h') <| by
  rintro _ ⟨_, _, rfl, ⟨_, _, _, _, _, rfl, h1, h2, h3, h4, h5⟩, p⟩
  exact ⟨_, _, rfl, ⟨_, _, _, _, _, rfl,
    h1.le (h1.1.trans a.le_succ), many.cons ⟨cnt_of p.1, filed_of p.2⟩ h2, h3.le (h3.1.trans a.le_succ), h4.le (h4.1.trans a.le_succ),
    h5.le (h5.1.trans a.le_succ)⟩, by decide⟩
theorem logSpent {x} (h' : Ev E v x spending c' m') :
    Ev E v { s with spent := x :: s.spent } (logs β (a + 1)) (.comp (logCode 2) (.pair c c')) (m + m' + 1 + 60 + 1) :=
  Ev.comp (m' := 60) (h.two h') <| by
  rintro _ ⟨_, _, rfl, ⟨_, _, _, _, _, rfl, h1, h2, h3, h4, h5⟩, p⟩
  exact ⟨_, _, rfl, ⟨_, _, _, _, _, rfl,
    h1.le (h1.1.trans a.le_succ), h2.le (h2.1.trans a.le_succ), many.cons p h3, h4.le (h4.1.trans a.le_succ),
    h5.le (h5.1.trans a.le_succ)⟩, by decide⟩
theorem logOpened {x} (h' : Ev E v x (_root_.Cost.both seat (sized β)) c' m') :
    Ev E v { s with opened := x :: s.opened } (logs β (a + 1)) (.comp (logCode 3) (.pair c c')) (m + m' + 1 + 60 + 1) :=
  Ev.comp (m' := 60) (h.two h') <| by
  rintro _ ⟨_, _, rfl, ⟨_, _, _, _, _, rfl, h1, h2, h3, h4, h5⟩, p⟩
  exact ⟨_, _, rfl, ⟨_, _, _, _, _, rfl,
    h1.le (h1.1.trans a.le_succ), h2.le (h2.1.trans a.le_succ), h3.le (h3.1.trans a.le_succ), many.cons ⟨cnt_of p.1, p.2⟩ h4,
    h5.le (h5.1.trans a.le_succ)⟩, by decide⟩
theorem logVouched {x} (h' : Ev E v x (_root_.Cost.both seat report) c' m') :
    Ev E v { s with vouched := x :: s.vouched } (logs β (a + 1)) (.comp (logCode 4) (.pair c c')) (m + m' + 1 + 60 + 1) :=
  Ev.comp (m' := 60) (h.two h') <| by
  rintro _ ⟨_, _, rfl, ⟨_, _, _, _, _, rfl, h1, h2, h3, h4, h5⟩, p⟩
  exact ⟨_, _, rfl, ⟨_, _, _, _, _, rfl,
    h1.le (h1.1.trans a.le_succ), h2.le (h2.1.trans a.le_succ), h3.le (h3.1.trans a.le_succ), h4.le (h4.1.trans a.le_succ),
    many.cons ⟨cnt_of p.1, filed_of p.2⟩ h5⟩, by decide⟩
end MoulinMajority.Counted.Cheaters.Gate
